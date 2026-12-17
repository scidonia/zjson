/-
# Stage-1 entry array: the model vocabulary and its structural facts

The pinned stage-1 scan reads the document in sixty-four-byte blocks and emits,
per block, the set lanes of `stage1Word` — the entry word `entryMask64` clamped to
the document's end — at the block's base (`kernel/json/tape_flat.c:420-470`,
`kernel/json/entry.c:220-246`).  After the last real entry the C writes eight
`n` sentinels into the staging allocation (`tape_flat.c:505-506`,
`TAPE_FLAT_SENTINELS = 8` at `:64`).  This module writes that pipeline down over
the pin's own definitions (`LeanLLVM.JSON.Refinement.JsonEntSpec`): the document
bytes, the emitted positions, the padded entry array, and the cursor read the
staged dispatcher performs.

The model is total: every document and declared length, including empty,
all-whitespace, truncated and malformed documents, has an entry array of exactly
`n + 8` slots.  Only the first eight trailing slots are the pinned sentinel
guarantee; the remaining slots are `PhasePre.epLen`'s allocation slack filled with
`n` as a valid inhabitant.
The `positionsOf` bounds and the clamp lane/set-lane lemmas follow the 
proofs in `LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean` (post-pin source 
tree `/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors 
`positionsOf_mem_bounds`, `positionsOf_pairwise_local`, `getLsbD_and_limMask_any`, and 
`setLanes_and_limMask_any`; the pin's `JsonEntSpec` definitions are unchanged and no 
post-pin module is imported.

The compiled C loop's universal identification with `stage1Words`
(`kEntryWords = stage1Words`) is not proved in this repository; this module takes
the pin's `entryMask64`, `stage1Word`, and `positionsOf` as the stage-1 rule, and
the C anchors above are its provenance.
-/
import LeanLLVM.JSON.Refinement.JsonEntSpec

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ## The model -/

/-- The model's document bytes: the first `n` logical bytes as `UInt8`. -/
def docU8 (doc : List Nat) (n : Nat) : List UInt8 := (doc.take n).map UInt8.ofNat

/-- The pinned stage-1 staging: the set lanes of each block's `stage1Word`, in
block order, at the block's base. -/
def stage1Positions (bs : List UInt8) : List Nat :=
  ((List.range (blocksOf bs.length)).map
    (fun i => positionsOf (stage1Word bs i) (64 * i))).flatten

/-- The model entry array: the real positions, then `n` in every slot up to
`n + 8` (the eight pinned sentinel slots plus the staging allocation's slack). -/
def entryArrayOf (bs : List UInt8) (n : Nat) : List Nat :=
  stage1Positions bs ++ List.replicate (n + 8 - (stage1Positions bs).length) n

/-- The document's entry array. -/
def entryArray (doc : List Nat) (n : Nat) : List Nat := entryArrayOf (docU8 doc n) n

/-- Read the entry array at a cursor, defaulting to the document end. -/
def epAt (ep : List Nat) (n k : Nat) : Nat := ep.getD k n

/-- The staged dispatcher's staging link: exactly the guard `parseValueAtCore`
tests before it dispatches to `valueAtToken`. -/
def StagingLink (n : Nat) (ep : List Nat) (k : Nat) : Prop :=
  k + 1 < ep.length ∧ ep.getD (k + 1) 0 ≤ n ∧
    (ep.getD k 0 < ep.getD (k + 1) 0 ∨ n ≤ ep.getD k 0)

/-! ## The position list and its bounds -/

theorem positionsOf_lt (m : BitVec 64) (base : Nat) {q : Nat}
    (h : q ∈ positionsOf m base) : base ≤ q ∧ q < base + 64 := by
  unfold positionsOf at h
  rw [List.mem_map] at h
  obtain ⟨k, hk, rfl⟩ := h
  have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
  omega
#print axioms positionsOf_lt

theorem positionsOf_pairwise (m : BitVec 64) (base : Nat) :
    (positionsOf m base).Pairwise (· < ·) := by
  unfold positionsOf
  exact List.Pairwise.map (fun k : Nat => base + k) (fun a b h => by omega)
    (BitLanes.setLanes_pairwise m)
#print axioms positionsOf_pairwise

/-- The clamp's lane, without a bound on the clamp. -/
theorem getLsbD_and_limMask_any (m : BitVec 64) (lim k : Nat) (hk : k < 64) :
    (m &&& limMask lim).getLsbD k = (m.getLsbD k && decide (k < lim)) := by
  by_cases hlim : lim < 64
  · rw [BitVec.getLsbD_and, limMask_getLsbD lim k (by omega) hk]
  · have hsame : limMask lim = limMask 64 := by
      unfold limMask
      rw [ite_eq_right hlim, ite_eq_right (by omega : ¬ (64 : Nat) < 64)]
    rw [hsame, BitVec.getLsbD_and, limMask_getLsbD 64 k (by omega) hk,
      decide_eq_true hk, decide_eq_true (by omega : k < lim)]
#print axioms getLsbD_and_limMask_any

/-- The clamp's set lanes, without a bound on the clamp. -/
theorem setLanes_and_limMask_any (m : BitVec 64) (lim : Nat) :
    BitLanes.setLanes (m &&& limMask lim) = (BitLanes.setLanes m).filter (· < lim) := by
  by_cases hlim : lim < 64
  · unfold BitLanes.setLanes
    rw [List.filter_filter]
    apply List.filter_congr
    intro k hk
    have hk64 : k < 64 := List.mem_range.mp hk
    rw [BitVec.getLsbD_and, limMask_getLsbD lim k (by omega) hk64, Bool.and_comm]
  · have hsame : limMask lim = limMask 64 := by
      unfold limMask
      rw [ite_eq_right hlim, ite_eq_right (by omega : ¬ (64 : Nat) < 64)]
    rw [hsame]
    unfold BitLanes.setLanes
    rw [List.filter_filter]
    apply List.filter_congr
    intro k hk
    have hk64 : k < 64 := List.mem_range.mp hk
    rw [BitVec.getLsbD_and, limMask_getLsbD 64 k (by omega) hk64,
      decide_eq_true hk64, decide_eq_true (by omega : k < lim), Bool.and_comm]
#print axioms setLanes_and_limMask_any

/-- A strictly increasing list of naturals below `n` has at most `n` entries. -/
theorem length_le_of_pairwise_lt {l : List Nat} {n : Nat}
    (hp : l.Pairwise (· < ·)) (h : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have hnodup : l.Nodup := hp.imp (fun {_ _} hlt => by omega)
  have hsub : l ⊆ List.range n := fun x hx => List.mem_range.mpr (h x hx)
  have hle := hnodup.length_le_of_subset hsub
  rwa [List.length_range] at hle
#print axioms length_le_of_pairwise_lt

theorem stage1Positions_lt (bs : List UInt8) {p : Nat}
    (h : p ∈ stage1Positions bs) : p < bs.length := by
  unfold stage1Positions at h
  rw [List.mem_flatten] at h
  obtain ⟨l, hl, hpl⟩ := h
  rw [List.mem_map] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  rw [List.mem_range] at hi
  rw [positionsOf, List.mem_map] at hpl
  obtain ⟨k, hk, rfl⟩ := hpl
  have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
  have hstage : (stage1Word bs i).getLsbD k = true := (BitLanes.mem_setLanes.mp hk).2
  have hset : BitLanes.setLanes (stage1Word bs i) =
      (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) (stage1PrevS bs i))).filter
        (· < bs.length - 64 * i) := by
    unfold stage1Word
    exact setLanes_and_limMask_any _ _
  have hkf : k ∈ (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i)
      (blockHi (padded bs) i) (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))
      (stage1PrevS bs i))).filter (· < bs.length - 64 * i) := by
    rw [← hset]
    exact hk
  rw [List.mem_filter] at hkf
  have hklim : k < bs.length - 64 * i := by simpa using hkf.2
  omega
#print axioms stage1Positions_lt

/-- The document's own bytes fit the declared length. -/
theorem docU8_length_le (doc : List Nat) (n : Nat) : (docU8 doc n).length ≤ n := by
  unfold docU8
  rw [List.length_map, List.length_take]
  omega
#print axioms docU8_length_le

/-- Every staged position of the document lies below the declared length. -/
theorem stage1Positions_docU8_lt (doc : List Nat) (n : Nat) {p : Nat}
    (h : p ∈ stage1Positions (docU8 doc n)) : p < n := by
  have hb := docU8_length_le doc n
  have := stage1Positions_lt (docU8 doc n) h
  omega
#print axioms stage1Positions_docU8_lt

theorem stage1Positions_pairwise (bs : List UInt8) :
    (stage1Positions bs).Pairwise (· < ·) := by
  unfold stage1Positions
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    exact positionsOf_pairwise _ _
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (l := List.range (blocksOf bs.length)) ?_
      (BitLanes.range_pairwise _)
    intro i j _ _ hij x hx y hy
    have hx' := positionsOf_lt (stage1Word bs i) (64 * i) hx
    have hy' := positionsOf_lt (stage1Word bs j) (64 * j) hy
    omega
#print axioms stage1Positions_pairwise

theorem stage1Positions_nodup (bs : List UInt8) :
    (stage1Positions bs).Nodup :=
  (stage1Positions_pairwise bs).imp (fun {_ _} hlt => by omega)
#print axioms stage1Positions_nodup

theorem stage1Positions_length_le (bs : List UInt8) :
    (stage1Positions bs).length ≤ bs.length := by
  have hsub : stage1Positions bs ⊆ List.range bs.length :=
    fun x hx => List.mem_range.mpr (stage1Positions_lt bs hx)
  have hle := (stage1Positions_nodup bs).length_le_of_subset hsub
  rwa [List.length_range] at hle
#print axioms stage1Positions_length_le

/-! ## The entry array's shape -/

theorem stage1Positions_docU8_length_le (doc : List Nat) (n : Nat) :
    (stage1Positions (docU8 doc n)).length ≤ n := by
  have hsub : stage1Positions (docU8 doc n) ⊆ List.range (docU8 doc n).length :=
    fun x hx => List.mem_range.mpr (stage1Positions_lt _ hx)
  have hle := (stage1Positions_nodup _).length_le_of_subset hsub
  rw [List.length_range] at hle
  have hb := docU8_length_le doc n
  omega
#print axioms stage1Positions_docU8_length_le

theorem entryArray_length (doc : List Nat) (n : Nat) :
    (entryArray doc n).length = n + 8 := by
  unfold entryArray entryArrayOf
  rw [List.length_append, List.length_replicate]
  have hlen := stage1Positions_docU8_length_le doc n
  omega
#print axioms entryArray_length

theorem entryArray_real_lt (doc : List Nat) (n : Nat) {p : Nat}
    (h : p ∈ stage1Positions (docU8 doc n)) : p < n :=
  stage1Positions_docU8_lt doc n h
#print axioms entryArray_real_lt

theorem entryArray_getD_real (doc : List Nat) (n k : Nat)
    (hk : k < (stage1Positions (docU8 doc n)).length) :
    (entryArray doc n).getD k 0 = (stage1Positions (docU8 doc n)).getD k 0 := by
  unfold entryArray entryArrayOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
#print axioms entryArray_getD_real

theorem entryArray_sentinel (doc : List Nat) (n k : Nat)
    (hk : (stage1Positions (docU8 doc n)).length ≤ k) (hkn : k < n + 8) :
    (entryArray doc n).getD k 0 = n := by
  unfold entryArray entryArrayOf
  have hlen := stage1Positions_docU8_length_le doc n
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk,
    List.getElem?_replicate]
  rw [if_pos (by omega)]
  rfl
#print axioms entryArray_sentinel

theorem entryArray_epLen (doc : List Nat) (n : Nat) :
    n + 8 ≤ (entryArray doc n).length := by
  rw [entryArray_length]
  exact Nat.le_refl _
#print axioms entryArray_epLen

private theorem stage1Positions_getD_lt (doc : List Nat) (n k : Nat)
    (hk : k < (stage1Positions (docU8 doc n)).length) :
    (stage1Positions (docU8 doc n)).getD k 0 < n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact stage1Positions_docU8_lt doc n (List.getElem_mem hk)
#print axioms stage1Positions_getD_lt

theorem entryArray_stagingLink (doc : List Nat) (n k : Nat)
    (hk : k + 1 < (entryArray doc n).length) :
    StagingLink n (entryArray doc n) k := by
  have hLlen := stage1Positions_docU8_length_le doc n
  have hlen := entryArray_length doc n
  have hk8 : k + 1 < n + 8 := by omega
  refine ⟨hk, ?_, ?_⟩
  · by_cases hk1 : k + 1 < (stage1Positions (docU8 doc n)).length
    · rw [entryArray_getD_real doc n (k + 1) hk1]
      exact Nat.le_of_lt (stage1Positions_getD_lt doc n (k + 1) hk1)
    · rw [entryArray_sentinel doc n (k + 1) (by omega) hk8]
      exact Nat.le_refl n
  · by_cases hkL : k < (stage1Positions (docU8 doc n)).length
    · by_cases hk1 : k + 1 < (stage1Positions (docU8 doc n)).length
      · left
        rw [entryArray_getD_real doc n k hkL,
          entryArray_getD_real doc n (k + 1) hk1]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkL, List.getElem?_eq_getElem hk1]
        exact List.Pairwise.rel_getElem_of_lt hkL hk1 (stage1Positions_pairwise _) (by omega)
      · left
        rw [entryArray_getD_real doc n k hkL,
          entryArray_sentinel doc n (k + 1) (by omega) hk8]
        exact stage1Positions_getD_lt doc n k hkL
    · right
      rw [entryArray_sentinel doc n k (by omega) (by omega)]
      exact Nat.le_refl n
#print axioms entryArray_stagingLink

end Zjson.ParserProof.Stage1
