/-
# Stage-1 successors: the next entry at a boundary

The pinned stream's next entry after a real position is the first document byte
at or after the following index that satisfies the entry predicate, and the
reference's cursor there is `skipFrom`.  This module proves the boundary cases
the walk consumes: a delimiter and a closing quote resume after an initial
classifier state, so the next entry is `skipFrom (p + 1)`; and the successor of
the stream's `k`-th entry is the stream's next entry.

The scalar run's successor and the opening-quote span are the companions in
`ScalarSuccessor.lean` and `QuoteOpen.lean`.
The first-entry search, the filter-after lemma and the boundary proofs follow
`LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean` (post-pin source tree
`/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors `firstFrom`/`firstFrom_*` at
`:1104`-`:1210`, `epAt_succ_eq_nextEntryAfter` at `:1685`, `firstEntryFrom_of_initial_after` at
`:1730`, and `nextEntryAfter_eq_skipFrom_of_delim`/`_of_quoteClose` at `:1938`/`:1954`, with
names adapted (`entryPositions`→`stage1Positions`, `entryAt`→`docEntry`, `scalarAt`→
`docScalar`); the stream and document corollaries are local. No post-pin module is imported.
-/
import Zjson.ParserProof.Stage1.Filter

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ## The first entry at or after an index -/

/-- The first entry at or after `i`; the document's length when there is none. -/
def firstEntryFrom (bs : List UInt8) (i : Nat) : Nat :=
  i + ((List.range (bs.length - i)).filter (fun t => docEntry bs (i + t))).headD
        (bs.length - i)

/-- The first entry after `p`. -/
def nextEntryAfter (bs : List UInt8) (p : Nat) : Nat := firstEntryFrom bs (p + 1)

private def firstFrom (P : Nat → Bool) (n i : Nat) : Nat :=
  i + ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)

private theorem firstFrom_ge (P : Nat → Bool) (n i : Nat) : i ≤ firstFrom P n i := by
  unfold firstFrom
  omega
#print axioms firstFrom_ge

private theorem firstFrom_le (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i ≤ n := by
  unfold firstFrom
  have h := headD_filter_range_le (P := fun t => P (i + t)) (n := n - i)
  omega
#print axioms firstFrom_le

private theorem firstFrom_none_before (P : Nat → Bool) (n i : Nat) (_hi : i ≤ n)
    {j : Nat} (hij : i ≤ j) (hjl : j < firstFrom P n i) : P j = false := by
  unfold firstFrom at hjl
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  have hidx : j - i <
      ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i) := by omega
  have h := hspec.2 (j - i) hidx
  rwa [show i + (j - i) = j from by omega] at h
#print axioms firstFrom_none_before

private theorem firstFrom_stop (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i = n ∨ P (firstFrom P n i) = true := by
  unfold firstFrom
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  rcases hspec.1 with h | ⟨_, hP⟩
  · left
    rw [h]
    omega
  · right
    exact hP
#print axioms firstFrom_stop

private theorem drop_succ_filter_gt : ∀ (l : List Nat),
    List.Pairwise (fun x y => x < y) l →
    ∀ k p, l[k]? = some p →
      l.drop (k + 1) = l.filter (fun x => decide (p < x))
  | [], hpw, k, p, hp => by simp at hp
  | a :: t, hpw, k, p, hp => by
      obtain ⟨halt, hpwt⟩ := List.pairwise_cons.mp hpw
      cases k with
      | zero =>
          have hap : a = p := by simpa using hp
          subst p
          show t = (a :: t).filter (fun x => decide (a < x))
          rw [List.filter_cons_of_neg (by simp)]
          exact (List.filter_eq_self.mpr (fun x hx => decide_eq_true (halt x hx))).symm
      | succ j =>
          have htj : t[j]? = some p := by simpa using hp
          have hat : a < p := by
            have hmem : p ∈ t := List.mem_of_getElem? htj
            exact halt p hmem
          show t.drop (j + 1) = (a :: t).filter (fun x => decide (p < x))
          rw [List.filter_cons_of_neg (p := fun x => decide (p < x)) (a := a)]
          · exact drop_succ_filter_gt t hpwt j p htj
          · rw [decide_eq_false (show ¬ p < a from by omega)]
            simp
#print axioms drop_succ_filter_gt

private theorem getD_headD_drop (l : List Nat) (k d : Nat) :
    l.getD k d = (l.drop k).headD d := by
  rw [List.getD_eq_getElem?_getD]
  have hget : l[k]? = (l.drop k)[0]? := by
    rw [List.getElem?_drop]
    congr 1
  rw [hget]
  cases h : l.drop k with
  | nil => rfl
  | cons a t => rfl
#print axioms getD_headD_drop

private theorem filter_first_of_lt {P : Nat → Bool} {p j n : Nat}
    (_hpj : p < j) (hjn : j < n) (hP : P j = true)
    (hnone : ∀ q, p < q → q < j → P q = false)
    (hpfalse : ∀ q, q ≤ p → P q = false) :
    ((List.range n).filter P).headD n = j := by
  have hsplit : List.range n =
      List.range (j + 1) ++ List.map (fun t => (j + 1) + t) (List.range (n - (j + 1))) := by
    rw [← List.range_add]
    congr 1
    omega
  rw [hsplit, List.filter_append]
  have hleft : (List.range (j + 1)).filter P = [j] := by
    rw [List.range_succ, List.filter_append]
    have hz : (List.range j).filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hPq
      rw [List.mem_range] at hq
      by_cases hqp : q ≤ p
      · have hf := hpfalse q hqp; rw [hf] at hPq; simp at hPq
      · have hf := hnone q (by omega) hq; rw [hf] at hPq; simp at hPq
    rw [hz, List.nil_append, List.filter_cons_of_pos hP]
    simp
  rw [hleft]
  simp [List.headD]
#print axioms filter_first_of_lt

private theorem filter_first_none {P : Nat → Bool} {p n : Nat}
    (hnone : ∀ q, p < q → q < n → P q = false)
    (hpfalse : ∀ q, q ≤ p → P q = false) :
    ((List.range n).filter P).headD n = n := by
  have hnil : (List.range n).filter P = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq hPq
    rw [List.mem_range] at hq
    by_cases hqp : q ≤ p
    · have hf := hpfalse q hqp; rw [hf] at hPq; simp at hPq
    · have hf := hnone q (by omega) hq; rw [hf] at hPq; simp at hPq
  rw [hnil]
  rfl
#print axioms filter_first_none

private theorem firstFrom_eq_of (P : Nat → Bool) (n i t : Nat)
    (hin : i ≤ t) (htn : t ≤ n)
    (hnone : ∀ q, i ≤ q → q < t → P q = false)
    (hstop : t = n ∨ P t = true) : firstFrom P n i = t := by
  unfold firstFrom
  by_cases hti : t = i
  · subst t
    by_cases hin_eq : i = n
    · subst i
      rw [Nat.sub_self]
      simp
    · have hP : P i = true := by
        rcases hstop with h | h
        · omega
        · exact h
      have hm0 : 0 < n - i := by omega
      have hz := headD_filter_range_zero (P := fun s => P (i + s)) hm0
        (by simpa using hP)
      rw [hz]
      omega
  · have hit : i < t := by omega
    have hP0 : P (i + 0) = false := by
      simpa using hnone i (by omega) hit
    by_cases htn' : t = n
    · have hnil : (List.range (n - i)).filter (fun s => P (i + s)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs
        rw [List.mem_range] at hs
        rw [hnone (i + s) (by omega) (by omega)]
        simp
      rw [hnil]
      simp [List.headD]
      omega
    · have htlt : t < n := by omega
      have hjt : t - i < n - i := by omega
      have hj0 : 0 < t - i := by omega
      have hPt : P (i + (t - i)) = true := by
        rcases hstop with h | h
        · omega
        · rwa [show i + (t - i) = t from by omega]
      have hfalse : ∀ q, 0 < q → q < t - i → P (i + q) = false := by
        intro q _ hq
        exact hnone (i + q) (by omega) (by omega)
      have hres := filter_first_of_lt (P := fun s => P (i + s)) (p := 0)
        (j := t - i) (n := n - i) hj0 hjt hPt hfalse (fun q hq => by
          have hq0 : q = 0 := by omega
          subst hq0
          exact hP0)
      rw [hres]
      omega
#print axioms firstFrom_eq_of

theorem firstEntryFrom_ge (bs : List UInt8) (i : Nat) :
    i ≤ firstEntryFrom bs i := firstFrom_ge (docEntry bs) bs.length i
#print axioms firstEntryFrom_ge

theorem firstEntryFrom_le (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length) :
    firstEntryFrom bs i ≤ bs.length := firstFrom_le (docEntry bs) bs.length i hi
#print axioms firstEntryFrom_le

theorem firstEntryFrom_none_before (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length)
    {j : Nat} (hij : i ≤ j) (hjl : j < firstEntryFrom bs i) : docEntry bs j = false :=
  firstFrom_none_before (docEntry bs) bs.length i hi hij hjl
#print axioms firstEntryFrom_none_before

theorem firstEntryFrom_stop (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length) :
    firstEntryFrom bs i = bs.length ∨ docEntry bs (firstEntryFrom bs i) = true :=
  firstFrom_stop (docEntry bs) bs.length i hi
#print axioms firstEntryFrom_stop

theorem firstEntryFrom_eq_of (bs : List UInt8) {i t : Nat}
    (hit : i ≤ t) (htn : t ≤ bs.length)
    (hnone : ∀ j, i ≤ j → j < t → docEntry bs j = false)
    (hstop : t = bs.length ∨ docEntry bs t = true) : firstEntryFrom bs i = t :=
  firstFrom_eq_of (docEntry bs) bs.length i t hit htn hnone hstop
#print axioms firstEntryFrom_eq_of

theorem firstEntryFrom_length (bs : List UInt8) :
    firstEntryFrom bs bs.length = bs.length :=
  firstEntryFrom_eq_of bs (i := bs.length) (t := bs.length) (by omega) (by omega)
    (fun j hj hlt => by omega) (Or.inl rfl)
#print axioms firstEntryFrom_length

theorem skipFromL_gt_of_space {bs : List UInt8} {i : Nat} (hi : i < bs.length)
    (h : IsSpaceB (bs.getD i 0) = true) : i < skipFromL bs i := by
  by_cases hlt : i < skipFromL bs i
  · exact hlt
  · exfalso
    have heq : skipFromL bs i = i := by
      have := skipFromL_ge bs i
      omega
    have hstop := skipFromL_stop (bs := bs) (i := i) (by omega) (by rw [heq]; exact hi)
    rw [heq] at hstop
    rw [h] at hstop
    simp at hstop
#print axioms skipFromL_gt_of_space

/-! ## The first entry after an initial-state boundary -/

theorem firstEntryFrom_of_initial_after (bs : List UInt8) {p : Nat}
    (hpn : p < bs.length)
    (hstate : alignCarry bs (p + 1) = ⟨false, false⟩)
    (hprevscalar : docScalar bs p = false) :
    firstEntryFrom bs (p + 1) = skipFrom (ByteString.literal bs) (p + 1) := by
  have ht_le : p + 1 ≤ bs.length := by omega
  have ht_ge : p + 1 ≤ skipFromL bs (p + 1) := skipFromL_ge bs (p + 1)
  have ht_le_n : skipFromL bs (p + 1) ≤ bs.length := skipFromL_le ht_le
  have hstate_t : alignCarry bs (skipFromL bs (p + 1)) = ⟨false, false⟩ := by
    exact alignCarry_initial_of_spaces (bs := bs) (i := p + 1)
      (j := skipFromL bs (p + 1)) (by omega) hstate
      (fun q hq hqt => by
        have := skipFromL_spaces (bs := bs) (i := p + 1) hq hqt
        rw [alignByte, padded_getD_eq (by omega)]
        exact this)
  have hnone : ∀ q, p + 1 ≤ q → q < skipFromL bs (p + 1) → docEntry bs q = false := by
    intro q hpq hqt
    have hqlt : q < bs.length := by omega
    have hsp := skipFromL_spaces hpq hqt
    have hsp' : IsSpaceB (alignByte bs q) = true := by
      rw [alignByte, padded_getD_eq hqlt]; exact hsp
    exact docEntry_eq_false_of_space hsp'
  rw [skipFrom_literal_eq]
  refine firstEntryFrom_eq_of bs (i := p + 1) (t := skipFromL bs (p + 1))
    ht_ge ht_le_n hnone ?_
  rcases skipFromL_stop_or ht_le with htn | ⟨htlt, hstop⟩
  · exact Or.inl htn
  · have hprev : docScalar bs (skipFromL bs (p + 1) - 1) = false := by
      by_cases ht1 : skipFromL bs (p + 1) = p + 1
      · have hpt : skipFromL bs (p + 1) - 1 = p := by omega
        rwa [hpt]
      · have hge : p + 1 ≤ skipFromL bs (p + 1) - 1 := by omega
        have hlt' : skipFromL bs (p + 1) - 1 < skipFromL bs (p + 1) := by omega
        have hsp := skipFromL_spaces hge hlt'
        have hsp' : IsSpaceB (alignByte bs (skipFromL bs (p + 1) - 1)) = true := by
          rw [alignByte, padded_getD_eq (by omega)]; exact hsp
        exact docScalar_eq_false_of_space hsp'
    have htentry : docEntry bs (skipFromL bs (p + 1)) = true := by
      have hpos : 0 < skipFromL bs (p + 1) := by omega
      have hns : IsSpaceB (alignByte bs (skipFromL bs (p + 1))) = false := by
        rw [alignByte, padded_getD_eq (by omega)]; exact hstop
      exact docEntry_of_initial hpos hstate_t hns hprev
    exact Or.inr htentry
#print axioms firstEntryFrom_of_initial_after

/-! ## The byte classes at one position -/

theorem classStep_oddRun_eq_false_of_not_backslash {st : ClassState} {b : UInt8}
    (h : IsBackslashB b = false) :
    (classStep st b).oddRun = false := by
  simp [classStep, h]
#print axioms classStep_oddRun_eq_false_of_not_backslash

theorem classStep_oddRun_true_imp_backslash {st : ClassState} {b : UInt8}
    (h : (classStep st b).oddRun = true) :
    IsBackslashB b = true := by
  by_cases hb : IsBackslashB b = true
  · exact hb
  · have hbf : IsBackslashB b = false := by
      cases hv : IsBackslashB b with
      | true => exact absurd hv hb
      | false => rfl
    have hf : (classStep st b).oddRun = false :=
      classStep_oddRun_eq_false_of_not_backslash hbf
    rw [hf] at h
    simp at h
#print axioms classStep_oddRun_true_imp_backslash

theorem classStep_delim_initial {st : ClassState} {b : UInt8}
    (hd : IsDelimB b = true) (hins : inStringAfter st b = false) :
    classStep st b = ⟨false, false⟩ := by
  have hbs := isBackslashB_false_of_delim hd
  simp [classStep, hins, hbs]
#print axioms classStep_delim_initial

theorem classStep_quoteClose_initial {st : ClassState} {b : UInt8}
    (hq : IsQuoteB b = true) (hins : st.inside = true)
    (huch : isUnescapedQuote st b = true) :
    classStep st b = ⟨false, false⟩ := by
  have hbs := isBackslashB_false_of_quote hq
  have hodd : st.oddRun = false := by
    cases hh : st.oddRun with
    | false => rfl
    | true =>
        have := huch
        simp [isUnescapedQuote, hq, hh] at this
  have hinsa : inStringAfter st b = false := by
    simp [inStringAfter, isUnescapedQuote, hq, hins, hodd]
  simp [classStep, hinsa, hbs]
#print axioms classStep_quoteClose_initial

theorem classStep_space_initial {st : ClassState} {b : UInt8}
    (h : IsSpaceB b = true) (hins : st.inside = false) :
    classStep st b = ⟨false, false⟩ := by
  have hq := isQuoteB_false_of_space h
  have hbs := isBackslashB_false_of_space h
  have hinsa : inStringAfter st b = false := by
    simp [inStringAfter, isUnescapedQuote, hq, hins]
  simp [classStep, hinsa, hbs]
#print axioms classStep_space_initial

theorem docScalar_true_components {bs : List UInt8} {j : Nat} (h : docScalar bs j = true) :
    isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = false ∧
    IsDelimB ((padded bs)[j]?.getD 0) = false ∧
    inStringAfter (alignCarry bs j) ((padded bs)[j]?.getD 0) = false ∧
    IsSpaceB ((padded bs)[j]?.getD 0) = false := by
  have hh := h
  simp [docScalar, alignByte] at hh
  exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩
#print axioms docScalar_true_components

theorem docEntry_false_of_scalar_true {bs : List UInt8} {q : Nat} (hpos : 0 < q)
    (hsc : docScalar bs q = true) (hprev : docScalar bs (q - 1) = true) :
    docEntry bs q = false := by
  obtain ⟨hA, hB, hC, hD⟩ := docScalar_true_components hsc
  have hif : (if q = 0 then false else docScalar bs (q - 1)) = true := by
    simp [show q ≠ 0 from by omega, hprev]
  simp [docEntry, alignByte, hA, hB, hC, hif]
#print axioms docEntry_false_of_scalar_true

theorem docScalar_false_of_delim {bs : List UInt8} {p : Nat}
    (hd : IsDelimB (alignByte bs p) = true) :
    docScalar bs p = false := by
  have hd' : IsDelimB ((padded bs)[p]?.getD 0) = true := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using hd
  simp [docScalar, alignByte, isUnescapedQuote, inStringAfter, hd']
#print axioms docScalar_false_of_delim

theorem inStringAfter_false_of_delim_entry {bs : List UInt8} {p : Nat}
    (hd : IsDelimB (alignByte bs p) = true)
    (hentry : docEntry bs p = true) :
    inStringAfter (alignCarry bs p) ((padded bs).getD p 0) = false := by
  have hd' : IsDelimB ((padded bs)[p]?.getD 0) = true := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using hd
  have hq : IsQuoteB ((padded bs)[p]?.getD 0) = false := isQuoteB_false_of_delim hd'
  have hsc : docScalar bs p = false := docScalar_false_of_delim hd
  have hinsa' : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
    have hval : docEntry bs p =
        !(inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0)) := by
      simp [docEntry, alignByte, isUnescapedQuote, hq, hd', hsc]
    rw [hval] at hentry
    cases hin : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) with
    | false => rfl
    | true => rw [hin] at hentry; simp at hentry
  simpa [List.getD_eq_getElem?_getD] using hinsa'
#print axioms inStringAfter_false_of_delim_entry

theorem docEntry_quote_inside_unescaped {bs : List UInt8} {p : Nat}
    (hq : IsQuoteB ((padded bs).getD p 0) = true)
    (hins : (alignCarry bs p).inside = true) (hentry : docEntry bs p = true) :
    isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
  have hq' : IsQuoteB ((padded bs)[p]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using hq
  have hgoal : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true →
      isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
    intro hh
    simpa [List.getD_eq_getElem?_getD] using hh
  apply hgoal
  by_cases hA : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true
  · exact hA
  · exfalso
    have hAf : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
      cases hv : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = true := by
      simp [inStringAfter, hAf, hins]
    have hsc : docScalar bs p = false := by
      simp [docScalar, alignByte, hAf, hinsa]
    have hd : IsDelimB ((padded bs)[p]?.getD 0) = false := isDelimB_false_of_quote hq'
    have hfalse : docEntry bs p = false := by
      simp [docEntry, alignByte, hAf, hd, hinsa, hsc]
    rw [hfalse] at hentry
    simp at hentry
#print axioms docEntry_quote_inside_unescaped

theorem alignCarry_inside_false_of_scalar_prev {bs : List UInt8} {r : Nat}
    (hrpos : 0 < r) (hrn : r < bs.length) (hsc : docScalar bs (r - 1) = true) :
    (alignCarry bs r).inside = false := by
  obtain ⟨_, _, hC, _⟩ := docScalar_true_components hsc
  have hstep : alignCarry bs r =
      classStep (alignCarry bs (r - 1)) ((padded bs).getD (r - 1) 0) := by
    rw [← show r - 1 + 1 = r from by omega]
    exact alignCarry_succ bs (j := r - 1) (by omega)
  rw [hstep]
  simpa [classStep] using hC
#print axioms alignCarry_inside_false_of_scalar_prev

theorem alignByte_zero_of_ge {bs : List UInt8} {j : Nat} (hj : bs.length ≤ j) :
    alignByte bs j = 0 := by
  unfold alignByte padded
  rw [List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_right (by omega : ¬ j < bs.length), List.getElem?_replicate]
  by_cases h : j - bs.length < 64 * blocksOf bs.length - bs.length <;> simp [h]
#print axioms alignByte_zero_of_ge

/-! ## The boundary targets -/

theorem nextEntryAfter_eq_skipFrom_of_delim (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : docEntry bs p = true)
    (hdelim : IsDelimB (alignByte bs p) = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (p + 1) := by
  have hdelim' : IsDelimB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hdelim
  have hsc : docScalar bs p = false := docScalar_false_of_delim hdelim'
  have hinsa : inStringAfter (alignCarry bs p) ((padded bs).getD p 0) = false :=
    inStringAfter_false_of_delim_entry hdelim' hentry
  have hstate : alignCarry bs (p + 1) = ⟨false, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_delim_initial hdelim' hinsa
  unfold nextEntryAfter
  rw [firstEntryFrom_of_initial_after bs hp hstate hsc, skipFrom_literal_eq]
#print axioms nextEntryAfter_eq_skipFrom_of_delim

theorem nextEntryAfter_eq_skipFrom_of_quoteClose (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : docEntry bs p = true)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (hinside : (alignCarry bs p).inside = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (p + 1) := by
  have hquote' : IsQuoteB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hquote
  have huch := docEntry_quote_inside_unescaped hquote' hinside hentry
  have huch' : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true := by
    simpa [alignByte] using huch
  have hsc : docScalar bs p = false := by
    simp [docScalar, huch']
  have hstate : alignCarry bs (p + 1) = ⟨false, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_quoteClose_initial hquote' hinside huch
  unfold nextEntryAfter
  rw [firstEntryFrom_of_initial_after bs hp hstate hsc, skipFrom_literal_eq]
#print axioms nextEntryAfter_eq_skipFrom_of_quoteClose

/-! ## The stream's successor -/

theorem stage1Positions_lt_mem (bs : List UInt8) :
    ∀ x ∈ stage1Positions bs, x < bs.length :=
  fun _ hx => stage1Positions_lt bs hx
#print axioms stage1Positions_lt_mem

private theorem epAt_eq_default_iff {ep : List Nat} {n k : Nat}
    (hall : ∀ x ∈ ep, x < n) : epAt ep n k = n ↔ ep.length ≤ k := by
  unfold epAt
  constructor
  · intro h
    by_cases hk : ep.length ≤ k
    · exact hk
    · exfalso
      have hlt : k < ep.length := by omega
      have hsome : ep[k]? = some ep[k] := List.getElem?_eq_getElem hlt
      rw [List.getD_eq_getElem?_getD, hsome] at h
      simp at h
      have hmem : ep[k] ∈ ep := List.getElem_mem hlt
      have hlt' := hall (ep[k]) hmem
      omega
  · intro hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    rfl
#print axioms epAt_eq_default_iff

private theorem index_lt_of_epAt_lt {bs : List UInt8} {k p : Nat}
    (hp : epAt (stage1Positions bs) bs.length k = p) (hpn : p < bs.length) :
    k < (stage1Positions bs).length := by
  by_cases hk : k < (stage1Positions bs).length
  · exact hk
  · exfalso
    have hge : (stage1Positions bs).length ≤ k := by omega
    unfold epAt at hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hp
    simp at hp
    omega
#print axioms index_lt_of_epAt_lt

theorem epAt_of_lt_length {bs : List UInt8} {k : Nat}
    (hk : k < (stage1Positions bs).length) :
    epAt (stage1Positions bs) bs.length k = (stage1Positions bs)[k]'hk := by
  unfold epAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl
#print axioms epAt_of_lt_length

private theorem docEntry_of_epAt {bs : List UInt8} {k p : Nat}
    (hp : epAt (stage1Positions bs) bs.length k = p) (hpn : p < bs.length) :
    docEntry bs p = true := by
  have hk := index_lt_of_epAt_lt hp hpn
  have hval : (stage1Positions bs)[k]'hk = p := by
    rw [← epAt_of_lt_length (bs := bs) hk]
    exact hp
  have hmem : p ∈ stage1Positions bs := by
    rw [← hval]
    exact List.getElem_mem hk
  exact ((stage1Positions_mem_iff bs p).mp hmem).2
#print axioms docEntry_of_epAt


private theorem epAt_succ_eq_filter_after {ep : List Nat} {P : Nat → Bool} {n k p : Nat}
    (hf : ep = (List.range n).filter P) (hp : epAt ep n k = p) (hpn : p < n) :
    epAt ep n (k + 1) =
      ((List.range n).filter (fun j => decide (p < j) && P j)).headD n := by
  unfold epAt at hp ⊢
  have hklt : k < ep.length := by
    by_cases h : k < ep.length
    · exact h
    · have hle : ep.length ≤ k := by omega
      have hd : ep.getD k n = n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
        rfl
      rw [hd] at hp
      omega
  have hsome : ep[k]? = some p := by
    rw [List.getD_eq_getElem?_getD] at hp
    cases h : ep[k]? with
    | none =>
        rw [h] at hp
        simp at hp
        omega
    | some x =>
        rw [h] at hp
        simp at hp
        exact congrArg some hp
  have hpw : List.Pairwise (fun x y => x < y) ep := by
    rw [hf]
    exact List.Pairwise.filter P (range_pairwise_lt n)
  have hdrop : ep.drop (k + 1) = ep.filter (fun x => decide (p < x)) :=
    drop_succ_filter_gt ep hpw k p hsome
  have hff : ep.filter (fun x => decide (p < x)) =
      (List.range n).filter (fun j => decide (p < j) && P j) := by
    rw [hf, List.filter_filter]
  rw [getD_headD_drop, hdrop, hff]
#print axioms epAt_succ_eq_filter_after
theorem epAt_succ_eq_nextEntryAfter (bs : List UInt8) (k : Nat)
    (hk : k < (stage1Positions bs).length) :
    epAt (stage1Positions bs) bs.length (k + 1) =
      nextEntryAfter bs (epAt (stage1Positions bs) bs.length k) := by
  have hpval := epAt_of_lt_length hk
  have hmem : (stage1Positions bs)[k]'hk ∈ stage1Positions bs := List.getElem_mem hk
  have hpn : epAt (stage1Positions bs) bs.length k < bs.length := by
    rw [hpval]
    exact stage1Positions_lt bs hmem
  have hbridge := epAt_succ_eq_filter_after (ep := stage1Positions bs) (P := docEntry bs)
    (n := bs.length) (k := k) (p := epAt (stage1Positions bs) bs.length k)
    (stage1Positions_eq_filter bs) rfl hpn
  rw [hbridge]
  unfold nextEntryAfter
  generalize hq : ((List.range bs.length).filter
    (fun j => decide (epAt (stage1Positions bs) bs.length k < j) && docEntry bs j)).headD
      bs.length = q
  have hspec := headD_filter_range_spec_or
    (P := fun j => decide (epAt (stage1Positions bs) bs.length k < j) && docEntry bs j)
    (n := bs.length) (m := q) hq.symm
  have hfe : firstEntryFrom bs (epAt (stage1Positions bs) bs.length k + 1) = q := by
    refine firstEntryFrom_eq_of bs (i := epAt (stage1Positions bs) bs.length k + 1) (t := q)
      ?_ ?_ ?_ ?_
    · rcases hspec.1 with h | ⟨hlt, hP⟩
      · rw [h]; omega
      · have hdec : decide (epAt (stage1Positions bs) bs.length k < q) = true :=
          (Bool.and_eq_true_iff.mp hP).1
        have hlt' : epAt (stage1Positions bs) bs.length k < q := of_decide_eq_true hdec
        omega
    · rcases hspec.1 with h | ⟨hlt, _⟩
      · rw [h]; omega
      · omega
    · intro j hij hjq
      have hfalse := hspec.2 j hjq
      have hdec : decide (epAt (stage1Positions bs) bs.length k < j) = true :=
        decide_eq_true (by omega)
      rw [hdec] at hfalse
      simpa using hfalse
    · rcases hspec.1 with h | ⟨_, hP⟩
      · exact Or.inl h
      · exact Or.inr (Bool.and_eq_true_iff.mp hP).2
  exact hfe.symm
#print axioms epAt_succ_eq_nextEntryAfter


theorem stage1Positions_succ_eq_nextEntryAfter (bs : List UInt8) (k : Nat)
    (hk : k < (stage1Positions bs).length) :
    (stage1Positions bs).getD (k + 1) bs.length
      = nextEntryAfter bs ((stage1Positions bs)[k]'hk) := by
  have h := epAt_succ_eq_nextEntryAfter bs k hk
  have hkval : epAt (stage1Positions bs) bs.length k = (stage1Positions bs)[k]'hk :=
    epAt_of_lt_length (bs := bs) hk
  calc (stage1Positions bs).getD (k + 1) bs.length
      = epAt (stage1Positions bs) bs.length (k + 1) := rfl
    _ = nextEntryAfter bs (epAt (stage1Positions bs) bs.length k) := h
    _ = nextEntryAfter bs ((stage1Positions bs)[k]'hk) := by rw [hkval]
#print axioms stage1Positions_succ_eq_nextEntryAfter

theorem stage1Positions_succ_of_delim (bs : List UInt8) (k p : Nat)
    (hk : k < (stage1Positions bs).length)
    (hp : (stage1Positions bs)[k]'hk = p)
    (hdelim : IsDelimB (alignByte bs p) = true) :
    (stage1Positions bs).getD (k + 1) bs.length
      = skipFrom (ByteString.literal bs) (p + 1) := by
  have hmem : p ∈ stage1Positions bs := by
    rw [← hp]
    exact List.getElem_mem hk
  have hpn : p < bs.length := stage1Positions_lt bs hmem
  have hentry : docEntry bs p = true :=
    (stage1Positions_mem_iff bs p).mp hmem |>.2
  have hnext := stage1Positions_succ_eq_nextEntryAfter bs k hk
  rw [hnext, hp]
  exact nextEntryAfter_eq_skipFrom_of_delim bs p hpn hentry hdelim
#print axioms stage1Positions_succ_of_delim

theorem stage1Positions_succ_of_quoteClose (bs : List UInt8) (k p : Nat)
    (hk : k < (stage1Positions bs).length)
    (hp : (stage1Positions bs)[k]'hk = p)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (hinside : (alignCarry bs p).inside = true) :
    (stage1Positions bs).getD (k + 1) bs.length
      = skipFrom (ByteString.literal bs) (p + 1) := by
  have hmem : p ∈ stage1Positions bs := by
    rw [← hp]
    exact List.getElem_mem hk
  have hpn : p < bs.length := stage1Positions_lt bs hmem
  have hentry : docEntry bs p = true :=
    (stage1Positions_mem_iff bs p).mp hmem |>.2
  have hnext := stage1Positions_succ_eq_nextEntryAfter bs k hk
  rw [hnext, hp]
  exact nextEntryAfter_eq_skipFrom_of_quoteClose bs p hpn hentry hquote hinside
#print axioms stage1Positions_succ_of_quoteClose

/-! ## The document-level corollaries -/

theorem docU8_length_eq (doc : List Nat) (n : Nat) (hlen : n ≤ doc.length) :
    (docU8 doc n).length = n := by
  unfold docU8
  rw [List.length_map, List.length_take, Nat.min_eq_left hlen]
#print axioms docU8_length_eq

theorem entryArray_sentinel_default (doc : List Nat) (n k d : Nat)
    (hk : (stage1Positions (docU8 doc n)).length ≤ k) (hkn : k < n + 8) :
    (entryArray doc n).getD k d = n := by
  unfold entryArray entryArrayOf
  have hlen := stage1Positions_docU8_length_le doc n
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk,
    List.getElem?_replicate]
  rw [if_pos (by omega)]
  rfl
#print axioms entryArray_sentinel_default

theorem entryArray_epAt_eq_getD_length (doc : List Nat) (n k : Nat)
    (hlen : n ≤ doc.length) (hk : k < n + 8) :
    epAt (entryArray doc n) n k =
      (stage1Positions (docU8 doc n)).getD k (docU8 doc n).length := by
  have hbs := docU8_length_eq doc n hlen
  have hLlen := stage1Positions_docU8_length_le doc n
  unfold epAt
  by_cases hkL : k < (stage1Positions (docU8 doc n)).length
  · have hkE : k < (entryArray doc n).length := by
      rw [entryArray_length]; omega
    have hreal : (entryArray doc n).getD k 0 =
        (stage1Positions (docU8 doc n)).getD k 0 := entryArray_getD_real doc n k hkL
    have h1 : (entryArray doc n).getD k n = (entryArray doc n).getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkE]
      rfl
    have h2 : (stage1Positions (docU8 doc n)).getD k (docU8 doc n).length =
        (stage1Positions (docU8 doc n)).getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkL]
      rfl
    rw [h1, hreal, h2]
  · have hge : (stage1Positions (docU8 doc n)).length ≤ k := by omega
    rw [entryArray_sentinel_default doc n k n hge hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    exact hbs.symm
#print axioms entryArray_epAt_eq_getD_length

theorem entryArray_succ_of_delim (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hdelim : IsDelimB (alignByte (docU8 doc n) p) = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n)) (p + 1) := by
  have hbs := docU8_length_eq doc n hlen
  have hk8 : k + 1 < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  rw [entryArray_epAt_eq_getD_length doc n (k + 1) hlen hk8, hbs]
  simpa [hbs] using stage1Positions_succ_of_delim (docU8 doc n) k p hk hp hdelim
#print axioms entryArray_succ_of_delim

theorem entryArray_succ_of_quoteClose (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hquote : IsQuoteB (alignByte (docU8 doc n) p) = true)
    (hinside : (alignCarry (docU8 doc n) p).inside = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n)) (p + 1) := by
  have hbs := docU8_length_eq doc n hlen
  have hk8 : k + 1 < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  rw [entryArray_epAt_eq_getD_length doc n (k + 1) hlen hk8, hbs]
  simpa [hbs] using stage1Positions_succ_of_quoteClose (docU8 doc n) k p hk hp hquote hinside
#print axioms entryArray_succ_of_quoteClose

end Zjson.ParserProof.Stage1
