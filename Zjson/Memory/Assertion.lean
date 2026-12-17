/-
Source assertions over logical footprints: byte ranges, scalar and pointer fields,
pure facts, and separating conjunction, with their footprints and holding
conditions. The holding state is a source-level memory view; this module is
independent of the target heap and its LLVM model.
-/

import Zjson.Memory.Basic

namespace Zjson.Memory

open Zjson.Core

/-- A source-level memory view: the byte present at a location and the logical
pointer stored at a location. The pointer projection keeps a failed or unreadable
field (`none`), a field decoded as null (`some none`), and a field decoded to a
placed pointer (`some (some l)`) apart. -/
structure SourceMem where
  byte : Loc → Option UInt8
  ptr  : Loc → Option (Option Loc)

/-- A source assertion: a footprint and a condition on a source memory. -/
structure Assertion where
  fp : Footprint
  holds : SourceMem → Prop

namespace Assertion

/-- Every byte of the range is present. -/
def byteRange (id : AllocId) (off len : Nat) : Assertion where
  fp := Footprint.range id off len
  holds := fun m => ∀ k, k < len → (m.byte ⟨id, off + k⟩).isSome

/-- The field's bytes are exactly `bs`; the width is `bs.length`. -/
def scalarField (id : AllocId) (off : Nat) (bs : List UInt8) : Assertion where
  fp := Footprint.range id off bs.length
  holds := fun m => ∀ k (hk : k < bs.length), m.byte ⟨id, off + k⟩ = some (bs[k]'hk)

/-- The field's bytes were read, decoded, and denote `target`; `none` is the
decoded null and `some l` a placed pointer. A field that was not read or did not
decode does not satisfy it. The byte width is a layout parameter. -/
def pointerField (id : AllocId) (off width : Nat) (target : Option Loc) : Assertion where
  fp := Footprint.range id off width
  holds := fun m => m.ptr ⟨id, off⟩ = some target

/-- A pure fact: empty footprint, no memory requirement. -/
def pure (φ : Prop) : Assertion where
  fp := Footprint.empty
  holds := fun _ => φ

/-- Separating conjunction: the footprints are disjoint, and both hold. -/
def star (P Q : Assertion) : Assertion where
  fp := P.fp.union Q.fp
  holds := fun m => P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp

theorem byteRange_fp (id : AllocId) (off len : Nat) :
    (byteRange id off len).fp = Footprint.range id off len := by
  exact rfl

theorem scalarField_fp (id : AllocId) (off : Nat) (bs : List UInt8) :
    (scalarField id off bs).fp = Footprint.range id off bs.length := by
  exact rfl

theorem pointerField_fp (id : AllocId) (off width : Nat) (target : Option Loc) :
    (pointerField id off width target).fp = Footprint.range id off width := by
  exact rfl

theorem pure_fp (φ : Prop) : (pure φ).fp = Footprint.empty := by
  exact rfl

theorem star_fp (P Q : Assertion) : (star P Q).fp = P.fp.union Q.fp := by
  exact rfl

theorem mem_star_fp {P Q : Assertion} {l : Loc} :
    l ∈ (star P Q).fp ↔ l ∈ P.fp ∨ l ∈ Q.fp := by
  show l ∈ P.fp.union Q.fp ↔ l ∈ P.fp ∨ l ∈ Q.fp
  exact Footprint.mem_union P.fp Q.fp l

theorem star_fp_closed {P Q : Assertion} (hp : P.fp.Closed) (hq : Q.fp.Closed)
    (hd : P.fp.Disjoint Q.fp) : (star P Q).fp.Closed := by
  exact Footprint.Closed.union hp hq hd

theorem star_holds_iff {P Q : Assertion} {m : SourceMem} :
    (star P Q).holds m ↔ P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp := by
  exact Iff.rfl

theorem pure_mem (φ : Prop) (l : Loc) : l ∉ (pure φ).fp := by
  show l ∉ Footprint.empty
  exact Footprint.mem_empty l

theorem byteRange_mem_iff {id : AllocId} {off len : Nat} {l : Loc} :
    l ∈ (byteRange id off len).fp ↔
      l.alloc = id ∧ off ≤ l.off ∧ l.off < off + len := by
  exact Footprint.mem_range_iff

theorem scalarField_mem_iff {id : AllocId} {off : Nat} {bs : List UInt8} {l : Loc} :
    l ∈ (scalarField id off bs).fp ↔
      l.alloc = id ∧ off ≤ l.off ∧ l.off < off + bs.length := by
  exact Footprint.mem_range_iff

theorem pointerField_mem_iff {id : AllocId} {off width : Nat} {target : Option Loc}
    {l : Loc} :
    l ∈ (pointerField id off width target).fp ↔
      l.alloc = id ∧ off ≤ l.off ∧ l.off < off + width := by
  exact Footprint.mem_range_iff

theorem extent_byteRange (id : AllocId) (off len : Nat) :
    (byteRange id off len).fp.extent = len := by
  exact Footprint.range_extent id off len

theorem extent_scalarField (id : AllocId) (off : Nat) (bs : List UInt8) :
    (scalarField id off bs).fp.extent = bs.length := by
  exact Footprint.range_extent id off bs.length

theorem extent_pointerField (id : AllocId) (off width : Nat) (target : Option Loc) :
    (pointerField id off width target).fp.extent = width := by
  exact Footprint.range_extent id off width

theorem extent_pure (φ : Prop) : (pure φ).fp.extent = 0 := by
  exact rfl

theorem extent_star (P Q : Assertion) :
    (star P Q).fp.extent = P.fp.extent + Q.fp.extent := by
  exact Footprint.extent_union P.fp Q.fp

theorem field_aligned {off width : Nat} (h : Aligned off width) :
    Aligned (off + width) width := by
  exact Aligned.add h

theorem star_comm {P Q : Assertion} (h : P.fp.Disjoint Q.fp) :
    Footprint.Same (star P Q).fp (star Q P).fp ∧
      ∀ m : SourceMem, (star P Q).holds m ↔ (star Q P).holds m := by
  constructor
  · show Footprint.Same (P.fp.union Q.fp) (Q.fp.union P.fp)
    exact Footprint.same_union_comm P.fp Q.fp
  · intro m
    show (P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp) ↔
      (Q.holds m ∧ P.holds m ∧ Q.fp.Disjoint P.fp)
    have hd : Q.fp.Disjoint P.fp := (Footprint.disjoint_comm Q.fp P.fp).mpr h
    constructor
    · rintro ⟨hp, hq, _⟩
      exact ⟨hq, hp, hd⟩
    · rintro ⟨hq, hp, _⟩
      exact ⟨hp, hq, h⟩

end Assertion

/-! ## Non-triviality witnesses -/

private def witnessMem : SourceMem where
  byte := fun l =>
    if l.alloc = 0 ∧ l.off < 4 then some (if l.off = 0 then 42 else 0)
    else if l.alloc = 0 ∧ l.off < 16 then some 0
    else none
  ptr := fun l =>
    if l.alloc = 0 ∧ l.off = 8 then some (some ⟨1, 0⟩)
    else if l.alloc = 0 ∧ l.off = 16 then some none
    else none

example : (Assertion.byteRange 0 0 4).holds witnessMem := by
  intro k hk
  simp [witnessMem, hk]

example : (Assertion.scalarField 0 0 [42, 0, 0, 0]).holds witnessMem := by
  intro k hk
  have hk4 : k < 4 := by simpa using hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [witnessMem]

example : (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩)).holds witnessMem := by
  show witnessMem.ptr ⟨0, 8⟩ = some (some ⟨1, 0⟩)
  simp [witnessMem]

example : (Assertion.pointerField 0 16 8 none).holds witnessMem := by
  show witnessMem.ptr ⟨0, 16⟩ = some none
  simp [witnessMem]

example : ¬ (Assertion.pointerField 0 24 8 none).holds witnessMem := by
  show witnessMem.ptr ⟨0, 24⟩ ≠ some none
  simp [witnessMem]

example : (Assertion.pure True).holds witnessMem := by
  simp [Assertion.pure]

example : ((Assertion.byteRange 0 0 4).star (Assertion.byteRange 0 8 4)).holds witnessMem := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp [witnessMem, hk]
  · intro k hk
    have h4 : ¬ 8 + k < 4 := by omega
    have h16 : 8 + k < 16 := by omega
    simp [witnessMem, h4, h16]
  · decide

example : Footprint.Same ((Assertion.byteRange 0 0 4).star (Assertion.byteRange 0 8 4)).fp
    ((Assertion.byteRange 0 8 4).star (Assertion.byteRange 0 0 4)).fp := by
  intro l
  rw [Assertion.mem_star_fp, Assertion.mem_star_fp]
  exact or_comm

#print axioms SourceMem
#print axioms Assertion
#print axioms Assertion.byteRange
#print axioms Assertion.scalarField
#print axioms Assertion.pointerField
#print axioms Assertion.pure
#print axioms Assertion.star
#print axioms Assertion.byteRange_fp
#print axioms Assertion.scalarField_fp
#print axioms Assertion.pointerField_fp
#print axioms Assertion.pure_fp
#print axioms Assertion.star_fp
#print axioms Assertion.mem_star_fp
#print axioms Assertion.star_fp_closed
#print axioms Assertion.star_holds_iff
#print axioms Assertion.pure_mem
#print axioms Assertion.byteRange_mem_iff
#print axioms Assertion.scalarField_mem_iff
#print axioms Assertion.pointerField_mem_iff
#print axioms Assertion.extent_byteRange
#print axioms Assertion.extent_scalarField
#print axioms Assertion.extent_pointerField
#print axioms Assertion.extent_pure
#print axioms Assertion.extent_star
#print axioms Assertion.field_aligned
#print axioms Assertion.star_comm
#print axioms witnessMem

end Zjson.Memory
