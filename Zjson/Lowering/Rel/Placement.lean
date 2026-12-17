/-
Placement of logical allocations into the target byte address space: the base
address of each live allocation, the byte view it presents, and the Z15 fixture
as an instance of the general placement.
-/

import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import LeanLLVM.Basic
import LeanLLVM.Memory
import Zjson.Refinement.Z15.Model

namespace Zjson.Lowering.Rel

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open LeanLLVM
open Zjson.Refinement

/-- A placement: a base address for each allocation identity, and the
allocations the placement covers. -/
structure Placement where
  base : AllocId → Nat
  live : List AllocId

namespace Placement
/-- The target address of a slice's first byte. -/
def addr (p : Placement) (s : Slice) : Nat := p.base s.alloc + s.offset

/-- The placement covers exactly the live allocations of the heap. -/
def Covers (p : Placement) (h : Heap) : Prop :=
  ∀ id, id ∈ p.live ↔ ∃ a, h.lookup id = some a

/-- Distinct live allocations occupy disjoint target byte sets. -/
def Separated (p : Placement) (h : Heap) : Prop :=
  ∀ (id id' : AllocId) (a a' : Alloc),
    id ∈ p.live → id' ∈ p.live → id ≠ id' →
    h.lookup id = some a → h.lookup id' = some a' →
    ∀ i, i < a.extent → ∀ j, j < a'.extent → p.base id + i ≠ p.base id' + j

/-- Every in-extent byte of a live allocation is readable at its placed target
address exactly when the allocation marks it initialized. -/
def Bytes (p : Placement) (h : Heap) (mem : Mem) : Prop :=
  ∀ (id : AllocId) (a : Alloc), id ∈ p.live → h.lookup id = some a →
    ∀ i, i < a.extent →
      readByte mem (p.base id + i) = if a.init i then some (a.bytes i) else none
end Placement

/-- A heap placed into target memory: covered, separated, and byte-faithful. -/
structure Placed (h : Heap) (p : Placement) (mem : Mem) : Prop where
  covers : p.Covers h
  separated : p.Separated h
  bytes : p.Bytes h mem

/-- The Z15 fixture's placement: every allocation at the fixture base, covering
allocation 0. -/
def z15Placement : Placement := ⟨fun _ => 16, [0]⟩

theorem Placement.overlap_addr {p : Placement} {s t : Slice} (ho : s.overlaps t = true) : ∃ i j, i < s.length ∧ j < t.length ∧ p.addr s + i = p.addr t + j := by
  simp only [Slice.overlaps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨hslen, htlen⟩, halloc⟩, hso⟩, hto⟩ := ho
  have hs : 0 < s.length := hslen
  have ht : 0 < t.length := htlen
  have hstop_s : s.stop = s.offset + s.length := rfl
  have hstop_t : t.stop = t.offset + t.length := rfl
  rw [hstop_t] at hso
  rw [hstop_s] at hto
  by_cases hle : s.offset ≤ t.offset
  · refine ⟨t.offset - s.offset, 0, ?_, ht, ?_⟩
    · omega
    · simp only [Placement.addr, halloc]
      omega
  · have hlt : t.offset < s.offset := by omega
    refine ⟨0, s.offset - t.offset, hs, ?_, ?_⟩
    · omega
    · simp only [Placement.addr, halloc]
      omega

theorem Placed.separated_addr {h : Heap} {p : Placement} {mem : Mem} (hp : Placed h p mem) {id id' : AllocId} {a a' : Alloc} (hid : id ∈ p.live) (hid' : id' ∈ p.live) (hne : id ≠ id') (ha : h.lookup id = some a) (ha' : h.lookup id' = some a') {i j : Nat} (hi : i < a.extent) (hj : j < a'.extent) : p.base id + i ≠ p.base id' + j :=
  hp.separated id id' a a' hid hid' hne ha ha' i hi j hj

theorem Placed.read {h : Heap} {p : Placement} {mem : Mem} (hp : Placed h p mem) {id : AllocId} {a : Alloc} (ha : h.lookup id = some a) {i : Nat} (hi : i < a.extent) (hinit : a.init i = true) : readByte mem (p.base id + i) = some (a.bytes i) := by
  have hmem : id ∈ p.live := (hp.covers id).mpr ⟨a, ha⟩
  rw [hp.bytes id a hmem ha i hi, hinit]
  rfl

private theorem Heap.lookup_setAlloc_self (h : Heap) (al : AllocId) (a : Alloc) :
    (Heap.setAlloc h al a).lookup al = some a := by
  simp [Heap.setAlloc, Heap.lookup]

private theorem Heap.lookup_setAlloc_other (h : Heap) (al al' : AllocId) (a : Alloc) (hne : al' ≠ al) :
    (Heap.setAlloc h al a).lookup al' = h.lookup al' := by
  unfold Heap.setAlloc Heap.lookup
  simp [hne]

theorem Heap.lookup_setByte_self (h : Heap) (al : AllocId) (k : Nat) (v : UInt8) (a : Alloc)
    (ha : h.lookup al = some a) :
    (Heap.setByte h al k v).lookup al = some (a.setByte k v) := by
  unfold Heap.setByte
  rw [ha]
  exact Heap.lookup_setAlloc_self h al _

private theorem Heap.lookup_setByte_other (h : Heap) (al al' : AllocId) (k : Nat) (v : UInt8)
    (hne : al' ≠ al) :
    (Heap.setByte h al k v).lookup al' = h.lookup al' := by
  unfold Heap.setByte
  split
  · rfl
  · exact Heap.lookup_setAlloc_other h al al' _ hne

private theorem Alloc.setByte_extent (a : Alloc) (k : Nat) (v : UInt8) :
    (a.setByte k v).extent = a.extent := rfl

private theorem Heap.lookup_setByte_cases (h : Heap) (al : AllocId) (k : Nat) (v : UInt8) :
    ∀ {x : AllocId} {ba : Alloc}, (Heap.setByte h al k v).lookup x = some ba →
      (x = al ∧ ∃ a, h.lookup al = some a ∧ ba = a.setByte k v) ∨
      (x ≠ al ∧ h.lookup x = some ba) := by
  intro x ba hx
  by_cases hxa : x = al
  · subst hxa
    unfold Heap.setByte at hx
    split at hx
    · rename_i hnone
      rw [hnone] at hx
      cases hx
    · rename_i a ha
      rw [Heap.lookup_setAlloc_self] at hx
      cases hx
      exact Or.inl ⟨rfl, a, ha, rfl⟩
  · rw [Heap.lookup_setByte_other h al x k v hxa] at hx
    exact Or.inr ⟨hxa, hx⟩

theorem Placed.write {h : Heap} {p : Placement} {mem : Mem} (hp : Placed h p mem) {id : AllocId} {a : Alloc} (ha : h.lookup id = some a) {k : Nat} (hk : k < a.extent) (b : UInt8) : Placed (Heap.setByte h id k b) p (writeByte mem (p.base id + k) b) := by
  have hmem : id ∈ p.live := (hp.covers id).mpr ⟨a, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a0, ha0⟩ := (hp.covers x).mp hx
      by_cases hxid : x = id
      · rw [hxid]
        exact ⟨a0.setByte k b, Heap.lookup_setByte_self h id k b a0 (by rwa [hxid] at ha0)⟩
      · exact ⟨a0, by rwa [Heap.lookup_setByte_other h id x k b hxid]⟩
    · intro hx
      obtain ⟨a0, ha0⟩ := hx
      by_cases hxid : x = id
      · rw [hxid]
        exact hmem
      · have hlx : h.lookup x = some a0 := by
          rwa [Heap.lookup_setByte_other h id x k b hxid] at ha0
        exact (hp.covers x).mpr ⟨a0, hlx⟩
  · intro id' id'' a' a'' hid' hid'' hne hla hlb i hi j hj
    rcases Heap.lookup_setByte_cases h id k b hla with ⟨hid1, a1, hla1, hba⟩ | ⟨hne1, hla_old⟩
    · rcases Heap.lookup_setByte_cases h id k b hlb with ⟨hid2, a2, hlb2, hbb⟩ | ⟨hid2, hlb_old⟩
      · exfalso
        exact hne (hid1.trans hid2.symm)
      · rw [hba] at hi
        rw [hid1]
        have hmem'' : id'' ∈ p.live := (hp.covers id'').mpr ⟨a'', hlb_old⟩
        exact hp.separated id id'' a1 a'' hmem hmem'' hid2.symm hla1 hlb_old i
          (by simpa [Alloc.setByte_extent] using hi) j hj
    · rcases Heap.lookup_setByte_cases h id k b hlb with ⟨hid2, a2, hlb2, hbb⟩ | ⟨hid2, hlb_old⟩
      · rw [hbb] at hj
        rw [hid2]
        have hmem' : id' ∈ p.live := (hp.covers id').mpr ⟨a', hla_old⟩
        have hne' : id' ≠ id := fun h => hne (h.trans hid2.symm)
        exact hp.separated id' id a' a2 hmem' hmem hne' hla_old hlb2 i hi j
          (by simpa [Alloc.setByte_extent] using hj)
      · have hmem' : id' ∈ p.live := (hp.covers id').mpr ⟨a', hla_old⟩
        have hmem'' : id'' ∈ p.live := (hp.covers id'').mpr ⟨a'', hlb_old⟩
        exact hp.separated id' id'' a' a'' hmem' hmem'' hne hla_old hlb_old i hi j hj
  · intro id' a' hid' hl' j hj
    by_cases hid'eq : id' = id
    · rw [hid'eq] at hl' ⊢
      rw [Heap.lookup_setByte_self h id k b a ha] at hl'
      cases hl'
      by_cases hjk : j = k
      · subst hjk
        rw [readByte_writeByte_same]
        simp [Alloc.setByte]
      · have hne : p.base id + k ≠ p.base id + j := by
          intro hh
          exact hjk (Nat.add_left_cancel hh).symm
        rw [readByte_writeByte_other _ b hne]
        rw [hp.bytes id a hmem ha j (by simpa [Alloc.setByte_extent] using hj)]
        simp [Alloc.setByte, hjk]
    · rw [Heap.lookup_setByte_other h id id' k b hid'eq] at hl'
      have hmem' : id' ∈ p.live := (hp.covers id').mpr ⟨a', hl'⟩
      have hne : p.base id + k ≠ p.base id' + j :=
        hp.separated id id' a a' hmem hmem' (Ne.symm hid'eq) ha hl' k hk j hj
      rw [readByte_writeByte_other _ b hne]
      exact hp.bytes id' a' hmem' hl' j hj

private theorem z15Placement_covers : z15Placement.Covers Z15.z15Heap := by
  intro x
  by_cases hx : x = 0
  · subst hx
    constructor
    · intro _
      exact ⟨Z15.z15Buf, by simp [Z15.z15Heap, Heap.lookup, Heap.setAlloc]⟩
    · intro _
      simp [z15Placement]
  · constructor
    · intro hmem
      simp [z15Placement, hx] at hmem
    · intro h
      obtain ⟨a, ha⟩ := h
      simp [z15Placement, hx, Z15.z15Heap, Heap.lookup, Heap.setAlloc, Heap.empty] at ha ⊢

private theorem z15Placement_separated : z15Placement.Separated Z15.z15Heap := by
  intro id id' a a' hid hid' hne _ _ i hi j hj
  simp [z15Placement] at hid hid'
  exact absurd (hid.trans hid'.symm) hne

private theorem z15_lookup_cases {al : AllocId} {a : Alloc}
    (hl : Heap.lookup Z15.z15Heap al = some a) : al = 0 ∧ a = Z15.z15Buf := by
  simp only [Z15.z15Heap, Heap.lookup, Heap.setAlloc] at hl
  by_cases h : al = 0
  · subst h
    simp at hl
    exact ⟨rfl, hl.symm⟩
  · simp [Heap.empty, h] at hl

theorem z15_placed_of_related {mem : Mem} {p0 l0 p1 l1 : Nat} (hr : Z15.Related Z15.z15Heap mem Z15.z15Base Z15.z15Rw Z15.z15Ro p0 l0 p1 l1) : Placed Z15.z15Heap z15Placement mem := by
  obtain ⟨a0, ha0, hbytes⟩ := hr.placed
  have h0 : Heap.lookup Z15.z15Heap Z15.z15Rw.alloc = some Z15.z15Buf := by
    rw [show Z15.z15Rw.alloc = 0 from rfl]
    simp [Z15.z15Heap, Heap.lookup, Heap.setAlloc]
  rw [h0] at ha0
  have haz : a0 = Z15.z15Buf := (Option.some.inj ha0).symm
  subst haz
  refine ⟨z15Placement_covers, z15Placement_separated, ?_⟩
  intro al a hmem hl i hi
  obtain ⟨rfl, rfl⟩ := z15_lookup_cases hl
  simpa [z15Placement, Z15.z15Base] using hbytes i hi

theorem z15_related_of_placed {mem : Mem} (hp : Placed Z15.z15Heap z15Placement mem) : Z15.Related Z15.z15Heap mem Z15.z15Base Z15.z15Rw Z15.z15Ro (z15Placement.addr Z15.z15Rw) Z15.z15Rw.length (z15Placement.addr Z15.z15Ro) Z15.z15Ro.length := by
  refine ⟨?_, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨Z15.z15Buf, ?_, ?_⟩
    · rw [show Z15.z15Rw.alloc = 0 from rfl]
      simp [Z15.z15Heap, Heap.lookup, Heap.setAlloc]
    · intro i hi
      have hmem : (0 : AllocId) ∈ z15Placement.live := by simp [z15Placement]
      have := hp.bytes 0 Z15.z15Buf hmem
        (by simp [Z15.z15Heap, Heap.lookup, Heap.setAlloc]) i (by simpa [Z15.z15Buf] using hi)
      simpa [z15Placement, Z15.z15Base] using this
  · simp [Placement.addr, z15Placement, Z15.z15Rw, Z15.z15Base]
  · simp [Placement.addr, z15Placement, Z15.z15Ro, Z15.z15Base]
  · decide
  · decide

#print axioms Placement
#print axioms Placement.addr
#print axioms Placement.Covers
#print axioms Placement.Separated
#print axioms Placement.Bytes
#print axioms Placed
#print axioms z15Placement
#print axioms Placement.overlap_addr
#print axioms Placed.separated_addr
#print axioms Placed.read
#print axioms Placed.write
#print axioms Heap.lookup_setAlloc_self
#print axioms Heap.lookup_setAlloc_other
#print axioms Heap.lookup_setByte_self
#print axioms Heap.lookup_setByte_other
#print axioms Alloc.setByte_extent
#print axioms Heap.lookup_setByte_cases
#print axioms z15Placement_covers
#print axioms z15Placement_separated
#print axioms z15_lookup_cases
#print axioms z15_placed_of_related
#print axioms z15_related_of_placed

end Zjson.Lowering.Rel
