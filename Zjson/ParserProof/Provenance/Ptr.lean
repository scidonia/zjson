/-
# Logical pointer provenance

A logical pointer is the allocation identity, the allocation-relative base, and
the read index the parser presents. The pinned walk selects its read base once
(`walk.zig:787`) and never rebases it, so reading at an offset is an index shift
that leaves allocation and base unchanged.

Anchors: `walk.zig:787` (read base selection), `Zjson/Semantics/Model/Heap.lean:15`
(`Alloc`), `Zjson/Memory/Basic.lean:17` (`Loc`), `:25` (`Footprint`), `:117`
(`Footprint.mem_range_iff`).
-/
import Zjson.Semantics.Model.Heap
import Zjson.Memory.Basic

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Memory

/-- A logical pointer: the allocation it names, its base within that allocation,
and the read index. `toNat` is the offset the pointer reads. -/
structure Ptr where
  alloc : AllocId
  base : Nat
  index : Nat
deriving DecidableEq, Repr

namespace Ptr

/-- The allocation-relative offset the pointer reads. -/
def toNat (p : Ptr) : Nat := p.base + p.index

/-- The logical byte location the pointer reads. -/
def loc (p : Ptr) : Loc := ⟨p.alloc, p.toNat⟩

/-- The contiguous footprint of a `len`-byte read at the pointer. -/
def footprint (p : Ptr) (len : Nat) : Footprint := Footprint.range p.alloc p.toNat len

/-- The pointer's read offset is storage in the allocation. -/
def inBounds (p : Ptr) (a : Alloc) : Prop := p.toNat < a.extent

/-- The byte the pointer reads is initialized storage. -/
def initialized (p : Ptr) (a : Alloc) : Prop := a.readable p.toNat = true

/-- Two pointers name the same allocation and the same base. -/
def sameProvenance (p q : Ptr) : Prop := p.alloc = q.alloc ∧ p.base = q.base

/-- Reading at index `i` from the pointer: the base is kept and the index
advances. -/
def shift (p : Ptr) (i : Nat) : Ptr := { p with index := p.index + i }

end Ptr

/-- A shift keeps the allocation and the base. -/
theorem Ptr.shift_provenance (p : Ptr) (i : Nat) : (p.shift i).sameProvenance p :=
  ⟨rfl, rfl⟩
#print axioms Ptr.shift_provenance

/-- A shift adds to the read offset. -/
theorem Ptr.shift_toNat (p : Ptr) (i : Nat) : (p.shift i).toNat = p.toNat + i := by
  simp [Ptr.shift, Ptr.toNat, Nat.add_assoc]
#print axioms Ptr.shift_toNat

/-- The pointer's own location lies in every nonempty footprint at it. -/
theorem Ptr.loc_mem_footprint (p : Ptr) {len : Nat} (h : 0 < len) :
    p.loc ∈ p.footprint len := by
  rw [Ptr.footprint, Footprint.mem_range_iff]
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  show p.toNat < p.toNat + len
  exact Nat.lt_add_of_pos_right h
#print axioms Ptr.loc_mem_footprint

/-- Witness: shifting the caller's pointer by four advances the read index. -/
example : ((⟨0, 8, 0⟩ : Ptr).shift 4).toNat = 12 := by
  simp [Ptr.shift, Ptr.toNat]

/-- Witness: the shift keeps the allocation and the base. -/
example : ((⟨0, 8, 0⟩ : Ptr).shift 4).sameProvenance ⟨0, 8, 0⟩ := ⟨rfl, rfl⟩

/-- Witness: the pointer's own location is in a nonempty footprint. -/
example : (⟨0, 8, 0⟩ : Ptr).loc ∈ (⟨0, 8, 0⟩ : Ptr).footprint 4 :=
  Ptr.loc_mem_footprint _ (by omega)

/-- Negative control: index `4` is not storage in a four-byte allocation. -/
example : ¬ (⟨0, 0, 4⟩ : Ptr).inBounds ⟨4, fun _ => 0, fun _ => true⟩ := by
  simp [Ptr.inBounds, Ptr.toNat]

end Zjson.ParserProof.Provenance
