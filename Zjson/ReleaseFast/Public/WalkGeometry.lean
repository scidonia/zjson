/-
# Real-position geometry for the pinned walk

The successor lemmas the coverage and simulation inductions read: the classifier
carry at a real entry whose byte is not the opening quote is outside a string
(`outside_of_not_quote`, with the real-position premise), a guarded opening quote
is followed by an inside closing quote (`succ_inside_of_guarded`), and the entry
after a real closing quote is outside (`outside_succ_of_inside`). Sentinel slots
have byte `0` and are never guarded, so no lemma quantifies over an unreachable
entry. The carry-false propagation lemma supplies the no-entry gaps.
-/
import Zjson.ReleaseFast.Public.WalkFacts
import Zjson.ReleaseFast.Public.WalkRepair

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body

theorem alignCarry_inside_zero (bs : List UInt8) : (alignCarry bs 0).inside = false := by
  unfold alignCarry classCarryAt
  rfl

theorem stage1Pos_getD_le (bs : List UInt8) (k : Nat) :
    (stage1Positions bs).getD k bs.length ≤ bs.length := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < (stage1Positions bs).length
  · rw [List.getElem?_eq_getElem hk]
    exact Nat.le_of_lt (stage1Positions_lt bs (List.getElem_mem hk))
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    exact Nat.le_refl _

theorem exists_entry_of_inside {bs : List UInt8} :
    ∀ j, j ≤ bs.length → (alignCarry bs j).inside = true →
      ∃ r, r < j ∧ docEntry bs r = true := by
  intro j
  induction j with
  | zero => intro _ h; simp [alignCarry, classCarryAt] at h
  | succ j ih =>
      intro hj h
      have hjlt : j < bs.length := by omega
      rw [alignCarry_succ bs hjlt] at h
      have hins : inStringAfter (alignCarry bs j) (alignByte bs j) = true := by
        simpa [classStep] using h
      by_cases hini : (alignCarry bs j).inside = true
      · obtain ⟨r, hr, he⟩ := ih (by omega) hini
        exact ⟨r, by omega, he⟩
      · have hfalse : (alignCarry bs j).inside = false := by
          cases hv : (alignCarry bs j).inside <;> simp_all
        have huch : isUnescapedQuote (alignCarry bs j) (alignByte bs j) = true := by
          simpa [inStringAfter, hfalse] using hins
        refine ⟨j, by omega, ?_⟩
        simp [docEntry, huch]

theorem first_pos_no_entry {bs : List UInt8} :
    ∀ r, r < (stage1Positions bs).getD 0 bs.length → docEntry bs r = false := by
  intro r hr
  rw [stage1Positions_eq_filter] at hr
  cases hL : (List.range bs.length).filter (docEntry bs) with
  | nil =>
      by_cases h : docEntry bs r = true
      · have hmem : r ∈ (List.range bs.length).filter (docEntry bs) := by
          rw [List.mem_filter]
          exact ⟨List.mem_range.mpr (by simpa [hL] using hr), h⟩
        rw [hL] at hmem
        simp at hmem
      · simpa using h
  | cons a t =>
      have hra : r < a := by simpa [hL] using hr
      by_cases h : docEntry bs r = true
      · have ha : a < bs.length := by
          have ha' : a ∈ (List.range bs.length).filter (docEntry bs) := by
            rw [hL]; exact List.mem_cons_self ..
          rw [List.mem_filter, List.mem_range] at ha'
          exact ha'.1
        have hmem : r ∈ a :: t := by
          rw [← hL, List.mem_filter]
          exact ⟨List.mem_range.mpr (by omega), h⟩
        have hpair := stage1Positions_pairwise bs
        rw [stage1Positions_eq_filter, hL] at hpair
        rw [List.pairwise_cons] at hpair
        rcases List.mem_cons.mp hmem with rfl | hrt
        · omega
        · have := hpair.1 r hrt
          omega
      · simpa using h

theorem alignCarry_inside_false_of_no_entry {bs : List UInt8} {q j : Nat}
    (hqj : q ≤ j) (hjn : j ≤ bs.length)
    (hq : (alignCarry bs q).inside = false)
    (hnone : ∀ r, q ≤ r → r < j → docEntry bs r = false) :
    (alignCarry bs j).inside = false := by
  have hmain : ∀ d j, j - q = d → q ≤ j → j ≤ bs.length →
      (alignCarry bs q).inside = false →
      (∀ r, q ≤ r → r < j → docEntry bs r = false) →
      (alignCarry bs j).inside = false := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hd hqj hjn hq hnone
      by_cases hdj : j = q
      · rw [hdj]; exact hq
      · have hqlt : q < j := by omega
        have hj1 : j - 1 < bs.length := by omega
        have hstep : alignCarry bs j = classStep (alignCarry bs (j - 1)) (alignByte bs (j - 1)) := by
          rw [← show j - 1 + 1 = j from by omega]
          exact alignCarry_succ bs (j := j - 1) hj1
        rw [hstep]
        have hprev : (alignCarry bs (j - 1)).inside = false := by
          refine ih (j - 1 - q) (by omega) (j - 1) rfl (by omega) (by omega) hq ?_
          intro r hr hrj
          exact hnone r hr (by omega)
        have hentry := hnone (j - 1) (by omega) (by omega)
        have huch : isUnescapedQuote (alignCarry bs (j - 1)) (alignByte bs (j - 1)) = false := by
          have h := hentry
          simp only [docEntry, Bool.or_eq_false_iff] at h
          exact h.1.1
        simp [classStep, inStringAfter, huch, hprev]
  exact hmain (j - q) j rfl hqj hjn hq hnone

theorem outside_zero {st : Staged} (hwf : StagedWellFormed st) : StagedOutside st 0 := by
  obtain ⟨hdoc, hep, -⟩ := hwf
  unfold StagedOutside StagedBodyQuote
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  have hq : ModelFull.epAt (stagedBase st) 0 =
      (stage1Positions (docU8 st.doc st.n)).getD 0 st.n := by
    rw [modelEpAt_eq_stage1_epAt]
    rw [show Stage1.epAt st.ep st.n 0 = Stage1.epAt (entryArray st.doc st.n) st.n 0 from by rw [hep]]
    exact entryArray_epAt_eq_stage1 st.doc st.n 0 hdoc
  rw [hq]
  apply alignCarry_inside_false_of_no_entry (q := 0) (bs := docU8 st.doc st.n)
  · exact Nat.zero_le _
  · simpa [hlen] using stage1Pos_getD_le (docU8 st.doc st.n) 0
  · exact alignCarry_inside_zero _
  · intro r _ hr
    exact first_pos_no_entry r (by rw [hlen]; exact hr)

theorem real_mem {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n) :
    StagedBodyQuote st j ∈ stage1Positions (docU8 st.doc st.n) := by
  have hq := stagedQuote_eq_stage1 hwf j
  rw [hq] at hreal ⊢
  rw [List.getD_eq_getElem?_getD] at hreal ⊢
  by_cases hj : j < (stage1Positions (docU8 st.doc st.n)).length
  · rw [List.getElem?_eq_getElem hj] at hreal ⊢
    exact List.getElem_mem hj
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none] at hreal
    omega

theorem real_docEntry {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n) :
    docEntry (docU8 st.doc st.n) (StagedBodyQuote st j) = true :=
  (stage1Positions_mem_iff _ _).mp (real_mem hwf hreal) |>.2

theorem outside_of_not_quote_real {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n)
    (hq : st.doc.getD (StagedBodyQuote st j) 0 ≠ 0x22) : StagedOutside st j := by
  unfold StagedOutside
  by_cases h : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).inside = false
  · exact h
  · have hins : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).inside = true := by
      cases hv : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).inside <;> simp_all
    have huchar := docEntry_inside_true_implies_quote (bs := docU8 st.doc st.n)
      (j := StagedBodyQuote st j) hins (real_docEntry hwf hreal)
    have hqband : (IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) &&
        !(alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).oddRun) = true := by
      simpa [alignByte, isUnescapedQuote] using huchar
    have hqb : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true :=
      (Bool.and_eq_true_iff.mp hqband).1
    exact absurd ((isQuoteB_stagedQuote_iff hwf j).mp hqb) hq



/-- The request's name for the real-position form: a real entry whose byte is
not the opening quote is outside a string. -/
theorem outside_of_not_quote {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n)
    (hq : st.doc.getD (StagedBodyQuote st j) 0 ≠ 0x22) : StagedOutside st j :=
  outside_of_not_quote_real hwf hreal hq

theorem stage1_real_succ {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n) :
    j < (stage1Positions (docU8 st.doc st.n)).length := by
  have hmem := real_mem hwf hreal
  by_cases h : j < (stage1Positions (docU8 st.doc st.n)).length
  · exact h
  · have hge : (stage1Positions (docU8 st.doc st.n)).length ≤ j := Nat.le_of_not_lt h
    have hq := stagedQuote_eq_stage1 hwf j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hq
    simp at hq
    omega

theorem stagedQuote_getElem {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hj : j < (stage1Positions (docU8 st.doc st.n)).length) :
    (stage1Positions (docU8 st.doc st.n))[j]'hj = StagedBodyQuote st j := by
  have hq := stagedQuote_eq_stage1 hwf j
  rw [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem stagedQuote_getD_len {st : Staged} (hwf : StagedWellFormed st) (k : Nat) :
    StagedBodyQuote st k =
      (stage1Positions (docU8 st.doc st.n)).getD k (docU8 st.doc st.n).length := by
  have hdoc := hwf.1
  rw [stagedQuote_eq_stage1 hwf k]
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n (by omega)
  rw [hlen]

theorem stagedQuote_sentinel {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hge : (stage1Positions (docU8 st.doc st.n)).length ≤ j) :
    StagedBodyQuote st j = st.n := by
  rw [stagedQuote_eq_stage1 hwf j, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hge]
  rfl

theorem stagedClose_eq_nextEntry {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n) :
    StagedBodyClose st j =
      firstEntryFrom (docU8 st.doc st.n) (StagedBodyQuote st j + 1) := by
  have hdoc := hwf.1
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n (by omega)
  have hL := stage1_real_succ hwf hreal
  have hp := stagedQuote_getElem hwf hL
  have hsucc := stage1Positions_succ_eq_nextEntryAfter (docU8 st.doc st.n) j hL
  rw [hp] at hsucc
  rw [stagedClose_eq_stage1 hwf j]
  have hdef : (stage1Positions (docU8 st.doc st.n)).getD (j + 1) st.n =
      (stage1Positions (docU8 st.doc st.n)).getD (j + 1) (docU8 st.doc st.n).length := by
    rw [hlen]
  rw [hdef, hsucc]
  rfl

theorem guarded_unescaped {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hg : StagedGuarded st j) :
    isUnescapedQuote (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j))
      (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true := by
  have hdoc := hwf.1
  have hep := hwf.2.1
  have hbytes := hwf.2.2
  have hjlen := hg.1
  have hout := hg.2.1
  have hquote := hg.2.2
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  have hle : StagedBodyQuote st j ≤ st.n := by
    rw [stagedQuote_eq_stage1 hwf j]
    exact stagedPos_getD_le hwf j
  have hreal : StagedBodyQuote st j < st.n := by
    by_cases h : StagedBodyQuote st j < st.n
    · exact h
    · have heq : StagedBodyQuote st j = st.n := by omega
      have hzero : st.doc.getD st.n 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [heq, hzero] at hquote
      exact absurd hquote (by decide)
  have hp : StagedBodyQuote st j < (docU8 st.doc st.n).length := by rw [hlen]; exact hreal
  have hquoteB : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true :=
    (isQuoteB_stagedQuote_iff hwf j).mpr hquote
  by_cases hpos : StagedBodyQuote st j = 0
  · have hzero : alignCarry (docU8 st.doc st.n) 0 = (⟨false, false⟩ : ClassState) := by
      unfold alignCarry classCarryAt
      rfl
    rw [hpos] at hquoteB ⊢
    simp [isUnescapedQuote, hquoteB, hzero]
  · have hpos' : 0 < StagedBodyQuote st j := by omega
    have huchar := docEntry_quote_outside_unescaped (bs := docU8 st.doc st.n)
      hpos' hp (by simpa [alignByte] using hquoteB) hout (real_docEntry hwf hreal)
    simpa [alignByte] using huchar

theorem succ_inside_of_guarded {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hg : StagedGuarded st j) :
    (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st (j + 1))).inside = true := by
  have hdoc := hwf.1
  have hep := hwf.2.1
  have hbytes := hwf.2.2
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  have hjlen := hg.1
  have hout := hg.2.1
  have hquote := hg.2.2
  have hle : StagedBodyQuote st j ≤ st.n := by
    rw [stagedQuote_eq_stage1 hwf j]
    exact stagedPos_getD_le hwf j
  have hreal : StagedBodyQuote st j < st.n := by
    by_cases h : StagedBodyQuote st j < st.n
    · exact h
    · have heq : StagedBodyQuote st j = st.n := by omega
      have hzero : st.doc.getD st.n 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [heq, hzero] at hquote
      exact absurd hquote (by decide)
  have hL := stage1_real_succ hwf hreal
  have hp := stagedQuote_getElem hwf hL
  have hquoteB : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true :=
    (isQuoteB_stagedQuote_iff hwf j).mpr hquote
  have hres := entryArray_succ_of_quoteOpen st.doc st.n j (StagedBodyQuote st j)
    (by omega) hL hp hquoteB hout
  simp only at hres
  obtain ⟨-, hnone, hqcase⟩ := hres
  have hqpos : Stage1.epAt (entryArray st.doc st.n) st.n (j + 1) =
      StagedBodyQuote st (j + 1) := by
    rw [entryArray_epAt_eq_stage1 st.doc st.n (j + 1) hdoc,
      stagedQuote_eq_stage1 hwf (j + 1)]
  rw [hqpos] at hqcase hnone
  rcases hqcase with hq | hinfo
  · have hstate : alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j + 1) =
        (⟨true, false⟩ : ClassState) := by
      rw [alignCarry_succ (docU8 st.doc st.n) (by rw [hlen]; exact hreal)]
      exact classStep_quoteOpen_state hquoteB hout (guarded_unescaped hwf hg)
    rw [hq]
    apply alignCarry_inside_true_of_no_entry (q := StagedBodyQuote st j + 1)
      (j := st.n) (by omega) (by rw [hlen]; exact Nat.le_refl _)
    · rw [hstate]
    · intro r hr hrn
      exact hnone r (by omega) (by rwa [hq])
  · obtain ⟨-, -, hins⟩ := hinfo
    exact hins


theorem outside_succ_of_close_state {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n)
    (hstate : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j + 1)).inside = false) :
    StagedOutside st (j + 1) := by
  have hdoc := hwf.1
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  have hcloseEq := stagedClose_eq_nextEntry hwf hreal
  have hle : StagedBodyQuote st j + 1 ≤ StagedBodyClose st j := by
    rw [hcloseEq]
    exact firstEntryFrom_ge (docU8 st.doc st.n) (StagedBodyQuote st j + 1)
  have hqle : StagedBodyClose st j ≤ (docU8 st.doc st.n).length := by
    rw [hcloseEq]
    exact firstEntryFrom_le (docU8 st.doc st.n) (StagedBodyQuote st j + 1)
      (by rw [hlen]; omega)
  have hnone : ∀ r, StagedBodyQuote st j + 1 ≤ r → r < StagedBodyClose st j →
      docEntry (docU8 st.doc st.n) r = false := by
    intro r hr hrj
    rw [hcloseEq] at hrj
    exact firstEntryFrom_none_before (docU8 st.doc st.n) (StagedBodyQuote st j + 1)
      (by omega) hr hrj
  have hinside := alignCarry_inside_false_of_no_entry
    (q := StagedBodyQuote st j + 1) (j := StagedBodyClose st j)
    hle hqle hstate hnone
  unfold StagedOutside
  change (alignCarry (docU8 st.doc st.n) (StagedBodyClose st j)).inside = false
  exact hinside

theorem outside_succ_of_inside {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hreal : StagedBodyQuote st j < st.n)
    (hins : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).inside = true)
    (hquote : st.doc.getD (StagedBodyQuote st j) 0 = 0x22) :
    StagedOutside st (j + 1) := by
  have hdoc := hwf.1
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  have hentry := real_docEntry hwf hreal
  have hquoteB : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true :=
    (isQuoteB_stagedQuote_iff hwf j).mpr hquote
  have huchar := docEntry_inside_true_implies_quote (bs := docU8 st.doc st.n)
    (j := StagedBodyQuote st j) hins hentry
  have huch : isUnescapedQuote (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j))
      (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true := by
    simpa [alignByte] using huchar
  have hstate : alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j + 1) =
      (⟨false, false⟩ : ClassState) := by
    rw [alignCarry_succ (docU8 st.doc st.n) (by rw [hlen]; exact hreal)]
    exact classStep_quoteClose_initial hquoteB hins huch
  exact outside_succ_of_close_state hwf hreal (by rw [hstate])

theorem outside_succ_of_outside_nonquote {st : Staged} (hwf : StagedWellFormed st) {j : Nat}
    (hout : StagedOutside st j)
    (hq : st.doc.getD (StagedBodyQuote st j) 0 ≠ 0x22) :
    StagedOutside st (j + 1) := by
  have hdoc := hwf.1
  have hn : st.n ≤ st.doc.length := by omega
  have hlen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n hn
  unfold StagedOutside at hout
  by_cases hjL : j < (stage1Positions (docU8 st.doc st.n)).length
  · have hreal : StagedBodyQuote st j < st.n := by
      rw [stagedQuote_eq_stage1 hwf j]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
      exact stage1Positions_docU8_lt st.doc st.n (List.getElem_mem hjL)
    have hnotquote : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = false := by
      cases hv : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) with
      | false => rfl
      | true => exact absurd ((isQuoteB_stagedQuote_iff hwf j).mp hv) hq
    have huch : isUnescapedQuote (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j))
        (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = false := by
      simp [isUnescapedQuote, hnotquote]
    have hstate : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j + 1)).inside = false := by
      rw [alignCarry_succ (docU8 st.doc st.n) (by rw [hlen]; exact hreal)]
      simp [classStep, inStringAfter, huch, hout]
    exact outside_succ_of_close_state hwf hreal hstate
  · have hge : (stage1Positions (docU8 st.doc st.n)).length ≤ j := Nat.le_of_not_lt hjL
    have hval := stagedQuote_sentinel hwf hge
    have hval1 := stagedQuote_sentinel hwf
      (show (stage1Positions (docU8 st.doc st.n)).length ≤ j + 1 by omega)
    unfold StagedOutside
    rw [hval1]
    rw [hval] at hout
    exact hout


#print axioms outside_zero
#print axioms outside_of_not_quote
#print axioms outside_of_not_quote_real
#print axioms alignCarry_inside_false_of_no_entry
#print axioms succ_inside_of_guarded
#print axioms outside_succ_of_inside
#print axioms outside_succ_of_outside_nonquote

end Zjson.ReleaseFast.Public


