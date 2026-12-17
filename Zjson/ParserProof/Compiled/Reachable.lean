/-
# Reachability of the canonical ABI state on the covered domain

The canonical state (`Compiled.stageABI`) encodes the model's document, its
staging allocation and its cursor. This module lifts the stage-1 producer facts
to the covered predicate and proves that the encoding's own bounds are
*derived*: the covered length is within `Limits.default.maxInput`, the real
entry count `realCount` is at most that length, every producer slot is at most
`n` (so every entry fits a `uint32_t`), the allocation is the real positions
followed by the sentinel tail, and the root cursor is the model's whitespace
skip from `0`.

`stateRel_stage` is the headline: for a covered entry and any cursor from `0`
to the real count, the canonical state satisfies `ABIWellFormed` and
`StateRel`. `stateRel_exists` is the cursor-free existence form. Neither adds a
byte-width, entry-width, alignment or readability hypothesis beyond
`CoveredPre`: the byte bound is the `CoveredPre` conjunct itself, and the entry
width, count bound, allocation shape, alignment and readability are discharged
in the proof.

`StateRel` bounds its word equality by `nep = realCount`, not by the
allocation's `n + 8` slots: the C walk consumes `ep[0..nep)` and never reads the
sentinels, and the allocation's tail is a producer fact (`covered_realCount`).
-/
import Zjson.ParserProof.Compiled.Encode
import Zjson.ParserProof.ReferenceFull.Staging

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.Compiled

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Stage1

/-! ## Producer slot bounds -/

/-- Every slot of the producer array is at most `n`: real slots lie below it,
the sentinel slots equal it, and the past-the-end default is `0`. -/
theorem entryArray_getD_le (doc : List Nat) (n : Nat) (j : Nat) :
    (entryArray doc n).getD j 0 ≤ n := by
  unfold entryArray entryArrayOf
  by_cases hj : j < (stage1Positions (docU8 doc n)).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    exact Nat.le_of_lt (stage1Positions_docU8_lt doc n (List.getElem_mem hj))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_gt hj),
      List.getElem?_replicate]
    have hle := stage1Positions_docU8_length_le doc n
    by_cases hjn : j < n + 8
    · rw [if_pos (by omega)]
      exact Nat.le_refl n
    · rw [if_neg (by omega)]
      exact Nat.zero_le n

/-- Every entry of the pinned producer array fits a `uint32_t`, for an arbitrary
index. -/
theorem entry_lt_two_pow {doc : List Nat} {n : Nat} {ep : List Nat}
    (hspec : ep = entryArray doc n) (hn : n ≤ 2 ^ 20) (j : Nat) :
    ep.getD j 0 < 2 ^ 32 := by
  subst hspec
  have h1 := entryArray_getD_le doc n j
  have h2 : n < 2 ^ 32 := Nat.lt_of_le_of_lt hn (by decide)
  omega

/-! ## Covered bounds -/

/-- The covered length is within the pinned `maxInput`, the real entry count is
at most the length, and the canonical state's four in-scope words fit their
`uint64_t` arguments. -/
theorem covered_bounds {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    (k : Nat) :
    i.base.n ≤ 2 ^ 20 ∧
      realCount s.doc i.base.n ≤ i.base.n ∧
      (stageABI i s k).b < 2 ^ 64 ∧
      (stageABI i s k).n < 2 ^ 64 ∧
      (stageABI i s k).ep < 2 ^ 64 ∧
      (stageABI i s k).nep < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hspec, -, hmax, -, -⟩ := h
  have hn20 : i.base.n ≤ 2 ^ 20 := by
    have h1 : Limits.default.maxInput = 1048576 := rfl
    have h2 : (1048576 : Nat) = 2 ^ 20 := by decide
    omega
  have hrc : realCount s.doc i.base.n ≤ i.base.n := stage1Positions_docU8_length_le _ _
  refine ⟨hn20, hrc, ?_, ?_, ?_, ?_⟩
  · show docBase < 2 ^ 64
    decide
  · show i.base.n < 2 ^ 64
    exact Nat.lt_of_le_of_lt hn20 (by decide)
  · show epBase < 2 ^ 64
    decide
  · show realCount s.doc i.base.n < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.le_trans hrc hn20) (by decide)

/-- The count and allocation facts: the count is at most the length; the
allocation is the real positions followed by the sentinel tail; the counted
prefix is the document's positions, strictly increasing and inside the
document; and every slot from the count to the allocation's end is the
sentinel `n` (in particular the end cursor's read is `n`). -/
theorem covered_realCount {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    realCount s.doc i.base.n ≤ i.base.n ∧
      i.base.ep.length = i.base.n + 8 ∧
      i.base.ep.take (realCount s.doc i.base.n) = stage1Positions (docU8 s.doc i.base.n) ∧
      (∀ j, j < realCount s.doc i.base.n → i.base.ep.getD j 0 < i.base.n) ∧
      (∀ j k, j < k → k < realCount s.doc i.base.n →
        i.base.ep.getD j 0 < i.base.ep.getD k 0) ∧
      (∀ j, realCount s.doc i.base.n ≤ j → j < i.base.ep.length →
        i.base.ep.getD j 0 = i.base.n) := by
  obtain ⟨-, -, -, -, -, hspec, -, -, -, -⟩ := h
  have hrc : realCount s.doc i.base.n ≤ i.base.n := stage1Positions_docU8_length_le _ _
  have hpos : ∀ j (hj : j < (stage1Positions (docU8 s.doc i.base.n)).length),
      (stage1Positions (docU8 s.doc i.base.n)).getD j 0 =
        (stage1Positions (docU8 s.doc i.base.n))[j] := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  refine ⟨hrc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hspec, entryArray_length]
  · rw [hspec]
    show (entryArray s.doc i.base.n).take (stage1Positions (docU8 s.doc i.base.n)).length =
      stage1Positions (docU8 s.doc i.base.n)
    unfold entryArray entryArrayOf
    rw [List.take_left]
  · intro j hj
    rw [hspec]
    have hjL : j < (stage1Positions (docU8 s.doc i.base.n)).length := by
      simpa [realCount] using hj
    rw [entryArray_getD_real s.doc i.base.n j hjL, hpos j hjL]
    exact stage1Positions_docU8_lt s.doc i.base.n (List.getElem_mem hjL)
  · intro j k hjk hk
    rw [hspec]
    have hkL : k < (stage1Positions (docU8 s.doc i.base.n)).length := by
      simpa [realCount] using hk
    have hjL : j < (stage1Positions (docU8 s.doc i.base.n)).length := Nat.lt_trans hjk hkL
    rw [entryArray_getD_real s.doc i.base.n j hjL,
      entryArray_getD_real s.doc i.base.n k hkL,
      hpos j hjL,
      hpos k hkL]
    exact List.Pairwise.rel_getElem_of_lt hjL hkL (stage1Positions_pairwise _) hjk
  · intro j hj hlen
    rw [hspec] at hlen ⊢
    exact entryArray_sentinel s.doc i.base.n j hj (by rwa [entryArray_length] at hlen)

/-- The model's root dispatch at the covered entry: the staging link holds at
cursor `0`, and the root entry is the whitespace skip from `0`. The empty
document is the `n = 0` case, closed by the link's right disjunct. -/
theorem covered_root {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    StagingLink i.base.n i.base.ep 0 ∧
      i.base.ep.getD 0 0 = skipFrom (ByteString.literal (docU8 s.doc i.base.n)) 0 := by
  have hlen : i.base.n ≤ s.doc.length := h.1.1.docLen
  obtain ⟨-, -, -, -, -, hspec, -, -, -, -⟩ := h
  rw [hspec]
  refine ⟨?_, ?_⟩
  · exact staging_link s.doc i.base.n 0 (by rw [entryArray_length]; omega)
  · exact staging_root_skip (doc := s.doc) (n := i.base.n) hlen

/-- Below the end cursor, the ABI word at the cursor is the model's entry at the
same index, and that entry lies inside the document. At `k = nep` no word is
claimed: the C loop does not read it. -/
theorem cursor_word {a : Stage2ABI} {i : EntryInput} {s : PhaseState}
    (h : StateRel a i s) (hk : a.k < a.nep) :
    a.mem.word32 (a.ep + 4 * a.k) = i.base.ep.getD a.k 0 ∧
      i.base.ep.getD a.k 0 < a.n := by
  obtain ⟨-, -, -, hcur, -, hword, -⟩ := h
  exact ⟨hword a.k hk, hcur.2.2 hk⟩

/-! ## The correspondence theorem -/

/-- Every covered entry and every cursor from the start to the real count has a
canonical ABI state satisfying the relation and the ABI's own preconditions. -/
theorem stateRel_stage {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k : Nat} (hk : k ≤ realCount s.doc i.base.n) :
    ABIWellFormed (stageABI i s k) ∧ StateRel (stageABI i s k) i s := by
  have hrc13 := covered_realCount (i := i) (s := s) h
  obtain ⟨-, -, -, -, -, hspec, -, hmax, -, hbytes⟩ := h
  have hn20 : i.base.n ≤ 2 ^ 20 := by
    have h1 : Limits.default.maxInput = 1048576 := rfl
    have h2 : (1048576 : Nat) = 2 ^ 20 := by decide
    omega
  have hrc : realCount s.doc i.base.n ≤ i.base.n := hrc13.1
  have heplen : i.base.ep.length = i.base.n + 8 := hrc13.2.1
  have hne : i.base.n ≤ epBase := Nat.le_trans hn20 (by decide)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show docBase < 2 ^ 64
      decide
    · show i.base.n < 2 ^ 64
      exact Nat.lt_of_le_of_lt hn20 (by decide)
    · show epBase < 2 ^ 64
      decide
    · show realCount s.doc i.base.n < 2 ^ 64
      exact Nat.lt_of_le_of_lt (Nat.le_trans hrc hn20) (by decide)
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · refine Or.inr ⟨Nat.le_refl _, ?_⟩
      show epBase + 4 * realCount s.doc i.base.n ≤ epBase + 4 * i.base.ep.length
      omega
    · exact ⟨⟨1073741824, by show epBase = 4 * 1073741824; decide⟩,
        ⟨realCount s.doc i.base.n, rfl⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · exact hrc
    · refine ⟨hk, ?_, ?_⟩
      · show k < i.base.ep.length
        omega
      · intro hklt
        have := hrc13.2.2.2.1 k hklt
        simpa [stageABI] using this
    · intro j hj
      have hj' : j < i.base.n := by simpa [stageABI] using hj
      have hb := stageMem_byte s.doc i.base.n i.base.ep j hj' (hbytes j hj')
      simpa [stageABI] using hb
    · intro j hj
      have hjrc : j < realCount s.doc i.base.n := by simpa [stageABI] using hj
      have hjle : j < i.base.ep.length := by omega
      have hb32 := entry_lt_two_pow (doc := s.doc) (n := i.base.n) (ep := i.base.ep) hspec hn20 j
      have hw := stageMem_word32 s.doc i.base.n i.base.ep j hne hjle hb32
      simpa [stageABI] using hw
    · intro j hj
      exact entry_lt_two_pow (doc := s.doc) (n := i.base.n) (ep := i.base.ep) hspec hn20 j

/-- For every covered entry an ABI state satisfying the relation exists, with no
cursor hypothesis: the root is `k = 0`. -/
theorem stateRel_exists {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    ∃ a : Stage2ABI, ABIWellFormed a ∧ StateRel a i s :=
  ⟨stageABI i s 0, stateRel_stage h (Nat.zero_le _)⟩

/-! ## Witness states -/

/-- A literal-valued ABI state, used only for `ABIWellFormed`, which does not
mention `realCount`. -/
private def abiWitness : Stage2ABI :=
  { b := docBase, n := 2, ep := epBase, nep := 2, xp := 0, nxp := 0,
    dst := 0, dstcap := 0, ndst := 0, ev := 0, evcap := 0, nev := 0, err := 0,
    k := 0, mem := stageMem [0x7B, 0x7D] 2 [0, 1] }

/-- The covered witness state: `{}` with an empty tape. -/
private def witnessState : PhaseState :=
  { doc := [0x7B, 0x7D], win := [0x7B, 0x7D], scratch := [], tape := [],
    count := 0, capacity := Limits.default.maxTokens, anyHi := false,
    error := none, refusal := none }

/-- The covered witness input: `{}` on its producer entry array. -/
private def witnessInput : EntryInput where
  cfg := cfgCovered
  base := { n := 2, ep := entryArray [0x7B, 0x7D] 2, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- The direct witness state for `StateRel`, independent of `CoveredPre`: `{}`
with a two-slot entry list. -/
private def directState : PhaseState :=
  { doc := [0x7B, 0x7D], win := [0x7B, 0x7D], scratch := [], tape := [],
    count := 0, capacity := Limits.default.maxTokens, anyHi := false,
    error := none, refusal := none }

/-- The direct witness input: `StateRel` does not require `Spec`, so the entry
list is two slots, not the allocation's `n + 8`. -/
private def directInput : EntryInput where
  cfg := cfgCovered
  base := { n := 2, ep := [0, 1], xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- The direct witness ABI state: `nep` is left as `realCount` so the witness
never reduces the producer's position list. -/
private def directABI : Stage2ABI :=
  { b := docBase, n := 2, ep := epBase, nep := realCount [0x7B, 0x7D] 2,
    xp := 0, nxp := 0, dst := 0, dstcap := 0, ndst := 0, ev := 0, evcap := 0,
    nev := 0, err := 0, k := 0, mem := stageMem [0x7B, 0x7D] 2 [0, 1] }

/-! ## Witnesses -/

/-- `{}` on its producer entry array is covered. -/
theorem coveredPre_object : CoveredPre witnessInput witnessState := by
  have hpre : walkContract.pre witnessInput witnessState := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · change 2 + 8 ≤ (entryArray [0x7B, 0x7D] 2).length
      rw [entryArray_length]
      omega
    · with_unfolding_all decide
    · with_unfolding_all decide
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · intro j hj
    have hn : witnessInput.base.n = 2 := rfl
    rw [hn] at hj
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> decide

example : (entryArray [0x7B, 0x7D] 2).getD 7 0 ≤ 2 := by decide
example : (entryArray [0x7B, 0x7D] 2).getD 0 0 = 0 := by decide
example : (entryArray [0x7B, 0x7D] 2).getD 3 0 < 2 ^ 32 := by decide

example : ABIWellFormed abiWitness := by
  unfold ABIWellFormed abiWitness stageMem Region.within Region.end Region.aligned
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact ⟨⟨1073741824, by decide⟩, ⟨2, by decide⟩⟩

example : StateRel directABI directInput directState := by
  have hrc : directABI.nep ≤ directABI.n := by
    show realCount [0x7B, 0x7D] 2 ≤ 2
    exact stage1Positions_docU8_length_le _ _
  refine ⟨rfl, rfl, hrc, ?_, ?_, ?_, ?_⟩
  · refine ⟨Nat.zero_le _, by decide, ?_⟩
    intro _; decide
  · intro j hj
    have hj01 : j = 0 ∨ j = 1 := by
      have hj2 : j < 2 := by simpa [directABI] using hj
      omega
    rcases hj01 with rfl | rfl <;> decide
  · intro j hj
    have hj2 : j < 2 := by
      have h1 : j < directABI.nep := hj
      have h2 : directABI.nep ≤ 2 := by simpa [directABI] using hrc
      omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> decide
  · intro j hj
    have hj2 : j < 2 := by
      have h1 : j < directABI.nep := hj
      have h2 : directABI.nep ≤ 2 := by simpa [directABI] using hrc
      omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> decide

example := covered_bounds coveredPre_object (k := 0)

example := covered_bounds coveredPre_empty (k := 0)

example := covered_realCount coveredPre_object

example := covered_realCount coveredPre_empty

example := covered_root coveredPre_object

example := covered_root coveredPre_empty

example := cursor_word
  (a := stageABI witnessInput witnessState 0) (i := witnessInput) (s := witnessState)
  (stateRel_stage coveredPre_object (k := 0) (hk := Nat.zero_le _)).2
  (by decide)

example := stateRel_stage coveredPre_object (k := 0) (hk := Nat.zero_le _)

example := stateRel_stage coveredPre_empty (k := 0) (hk := Nat.zero_le _)

example := stateRel_exists coveredPre_object

example := stateRel_exists coveredPre_empty

/-! ## Printed assumptions -/

#check @stateRel_stage
#check @stateRel_exists

#print axioms entryArray_getD_le
#print axioms entry_lt_two_pow
#print axioms covered_bounds
#print axioms covered_realCount
#print axioms covered_root
#print axioms cursor_word
#print axioms stateRel_stage
#print axioms stateRel_exists
#print axioms coveredPre_object

end Zjson.ParserProof.Compiled
