/-
Logical byte locations and finite footprints over them: the source-level address
space that memory assertions are stated over, independent of the target machine
and its heap.
-/

import Zjson.Core.Basic

namespace Zjson.Memory

open Zjson.Core

/-- A byte offset within a logical allocation. -/
abbrev Offset := Nat

/-- A logical byte location: an allocation identity and an offset within it. -/
structure Loc where
  alloc : AllocId
  off : Offset
deriving DecidableEq, Repr

/-- A finite footprint: its locations, enumerated by a list. `Closed` records that the
enumeration lists each location once, so the footprint denotes a set and `extent` is
its cardinality. -/
structure Footprint where
  locs : List Loc
deriving DecidableEq, Repr

namespace Footprint

/-- The empty footprint. -/
def empty : Footprint := ⟨[]⟩

/-- Membership of a logical byte location in a footprint. The bound order is
container-first because the pinned `Membership` class stores `mem : γ → α → Prop`. -/
def Mem (fp : Footprint) (l : Loc) : Prop := l ∈ fp.locs

instance : Membership Loc Footprint := ⟨Footprint.Mem⟩

/-- Two footprints denote the same set of locations. -/
def Same (fp fq : Footprint) : Prop := ∀ l, l ∈ fp ↔ l ∈ fq

/-- The enumeration is duplicate-free: the footprint denotes a finite set. -/
def Closed (fp : Footprint) : Prop := fp.locs.Nodup

/-- Separation: no location belongs to both footprints. -/
def Disjoint (fp fq : Footprint) : Prop := ∀ l, l ∈ fp → l ∉ fq

/-- The union of two footprints, as the concatenation of their enumerations. -/
def union (fp fq : Footprint) : Footprint := ⟨fp.locs ++ fq.locs⟩

/-- The number of enumerated locations. For a closed footprint this is the cardinality. -/
def extent (fp : Footprint) : Nat := fp.locs.length

/-- The contiguous range of `len` locations starting at offset `off` in allocation `id`. -/
def range (id : AllocId) (off len : Nat) : Footprint :=
  ⟨(List.range len).map (fun k => Loc.mk id (off + k))⟩

/-- Computable separation test. -/
def disjointB (fp fq : Footprint) : Bool :=
  fp.locs.all (fun l => decide (l ∉ fq.locs))

end Footprint

/-- `align` divides `off`. A positive alignment and the concrete field width are layout
premises supplied by the front end; this module fixes neither. -/
def Aligned (off align : Nat) : Prop := align ∣ off

theorem Footprint.mem_def (fp : Footprint) (l : Loc) :
    l ∈ fp ↔ l ∈ fp.locs := by
  exact Iff.rfl

theorem Footprint.mem_empty (l : Loc) : l ∉ Footprint.empty := by
  simp [Footprint.mem_def, Footprint.empty]

theorem Footprint.same_refl (fp : Footprint) : Footprint.Same fp fp := by
  exact fun _ => Iff.rfl

theorem Footprint.mem_union (fp fq : Footprint) (l : Loc) :
    l ∈ fp.union fq ↔ l ∈ fp ∨ l ∈ fq := by
  simp [Footprint.mem_def, Footprint.union, List.mem_append]

theorem Footprint.same_union_comm (fp fq : Footprint) :
    Footprint.Same (fp.union fq) (fq.union fp) := by
  intro l
  rw [Footprint.mem_union, Footprint.mem_union]
  exact or_comm

theorem Footprint.disjoint_comm (fp fq : Footprint) :
    fp.Disjoint fq ↔ fq.Disjoint fp := by
  constructor
  · intro h l hl hfl
    exact h l hfl hl
  · intro h l hl hfl
    exact h l hfl hl

theorem Footprint.disjointB_eq_true {fp fq : Footprint} :
    fp.disjointB fq = true ↔ fp.Disjoint fq := by
  simp only [Footprint.disjointB, Footprint.Disjoint, Footprint.mem_def,
    List.all_eq_true, decide_eq_true_eq]

instance Footprint.instDecidableDisjoint (fp fq : Footprint) :
    Decidable (fp.Disjoint fq) :=
  decidable_of_iff (fp.disjointB fq = true) Footprint.disjointB_eq_true

theorem Footprint.closed_empty : Footprint.empty.Closed := by
  simp [Footprint.Closed, Footprint.empty]

theorem Footprint.Closed.union {fp fq : Footprint} (hp : fp.Closed) (hq : fq.Closed)
    (hd : fp.Disjoint fq) : (fp.union fq).Closed := by
  rw [Footprint.Closed, Footprint.union, List.nodup_append]
  refine ⟨hp, hq, ?_⟩
  intro a ha b hb hab
  subst hab
  exact hd a ((Footprint.mem_def fp a).mpr ha) ((Footprint.mem_def fq a).mpr hb)

theorem Footprint.mem_range_iff {id : AllocId} {off len : Nat} {l : Loc} :
    l ∈ Footprint.range id off len ↔
      l.alloc = id ∧ off ≤ l.off ∧ l.off < off + len := by
  rw [Footprint.mem_def, Footprint.range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rfl, Nat.le_add_right off k, Nat.add_lt_add_left hk off⟩
  · rintro ⟨halloc, hle, hlt⟩
    refine ⟨l.off - off, ?_, ?_⟩
    · exact Nat.sub_lt_right_of_lt_add hle
        (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (Nat.add_comm off len)))
    · cases l with
      | mk alloc off' =>
        simp only at halloc
        subst halloc
        simp [Nat.add_sub_of_le hle]

theorem Footprint.range_closed (id : AllocId) (off len : Nat) :
    (Footprint.range id off len).Closed := by
  rw [Footprint.Closed, Footprint.range]
  refine List.Pairwise.map (f := fun k => Loc.mk id (off + k))
    (S := fun x1 x2 : Loc => x1 ≠ x2) ?_ List.nodup_range
  intro a b hab hfab
  have h : off + a = off + b := by simpa using congrArg Loc.off hfab
  exact hab (Nat.add_left_cancel h)

theorem Footprint.extent_empty : Footprint.empty.extent = 0 := by
  rfl

theorem Footprint.range_extent (id : AllocId) (off len : Nat) :
    (Footprint.range id off len).extent = len := by
  simp [Footprint.extent, Footprint.range]

theorem Footprint.extent_union (fp fq : Footprint) :
    (fp.union fq).extent = fp.extent + fq.extent := by
  simp [Footprint.extent, Footprint.union]

theorem Aligned.zero (align : Nat) : Aligned 0 align := by
  exact Nat.dvd_zero align

theorem Aligned.add {off align : Nat} (h : Aligned off align) :
    Aligned (off + align) align := by
  exact Nat.dvd_add h (Nat.dvd_refl align)

theorem Aligned.mod_eq_zero {off align : Nat} (h : Aligned off align) :
    off % align = 0 := by
  exact Nat.mod_eq_zero_of_dvd h

theorem Aligned.iff_mod_eq_zero (off align : Nat) :
    Aligned off align ↔ off % align = 0 := by
  exact Nat.dvd_iff_mod_eq_zero

/-! ## Non-triviality witnesses -/

example : (⟨0, 0⟩ : Loc) ∈ Footprint.range 0 0 1 := by
  rw [Footprint.mem_range_iff]
  exact ⟨rfl, Nat.zero_le 0, by decide⟩

example : (Footprint.range 0 0 2).Disjoint (Footprint.range 0 2 2) := by
  decide

example : ¬ (Footprint.range 0 0 2).Disjoint (Footprint.range 0 1 2) := by
  decide

example : Aligned 8 4 := by
  show (4 : Nat) ∣ 8
  exact ⟨2, rfl⟩

#print axioms Offset
#print axioms Loc
#print axioms Footprint
#print axioms Footprint.empty
#print axioms Footprint.Mem
#print axioms Footprint.Same
#print axioms Footprint.Closed
#print axioms Footprint.Disjoint
#print axioms Footprint.union
#print axioms Footprint.extent
#print axioms Footprint.range
#print axioms Footprint.disjointB
#print axioms Aligned
#print axioms Footprint.mem_def
#print axioms Footprint.mem_empty
#print axioms Footprint.same_refl
#print axioms Footprint.mem_union
#print axioms Footprint.same_union_comm
#print axioms Footprint.disjoint_comm
#print axioms Footprint.disjointB_eq_true
#print axioms Footprint.instDecidableDisjoint
#print axioms Footprint.closed_empty
#print axioms Footprint.Closed.union
#print axioms Footprint.mem_range_iff
#print axioms Footprint.range_closed
#print axioms Footprint.extent_empty
#print axioms Footprint.range_extent
#print axioms Footprint.extent_union
#print axioms Aligned.zero
#print axioms Aligned.add
#print axioms Aligned.mod_eq_zero
#print axioms Aligned.iff_mod_eq_zero

end Zjson.Memory
