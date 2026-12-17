/-
# Stage-1 opening quote: the span to the close

An opening quote's next entry is the string's close (or the document's end),
and no position inside the string body is an entry.  This is the honest scoped
statement: it proves the close index and the absence of body entries; it does
not prove the body is valid JSON, nor the escape or surrogate classes (those
belong to the string-body and walk items).

The stuttered case is the one the walk's string phase consumes: the closing
quote is itself an entry, and the classifier carry there is inside the string.
The opening-quote span follows `LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean`
(post-pin source tree `/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors
`alignCarry_inside_true_of_no_entry` at `:1395`, `entryAt_inside_true_implies_quote` at `:1404`,
`entryAt_quote_outside_unescaped` at `:1467`, and `nextEntryAfter_eq_of_quoteOpen` at `:1985`,
with names adapted (`entryAt`→`docEntry`, `scalarAt`→`docScalar`); the document corollary is
local. No post-pin module is imported.
-/
import Zjson.ParserProof.Stage1.Successors

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

theorem eq_quote_of_isQuoteB {b : UInt8} (h : IsQuoteB b = true) : b = 0x22 := by
  rw [IsQuoteB] at h
  exact of_decide_eq_true h
#print axioms eq_quote_of_isQuoteB

/-- Inside a string, the only way a byte can be an entry is an unescaped
quote — the closing quote. -/
theorem docEntry_inside_true_implies_quote {bs : List UInt8} {j : Nat}
    (hins : (alignCarry bs j).inside = true) (h : docEntry bs j = true) :
    isUnescapedQuote (alignCarry bs j) ((padded bs).getD j 0) = true := by
  have hgoal : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = true →
      isUnescapedQuote (alignCarry bs j) ((padded bs).getD j 0) = true := by
    intro hh
    simpa [List.getD_eq_getElem?_getD] using hh
  apply hgoal
  by_cases hA : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = true
  · exact hA
  · exfalso
    have hAf : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = false := by
      cases hv : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs j) ((padded bs)[j]?.getD 0) = true := by
      simp [inStringAfter, hAf, hins]
    have hsc : docScalar bs j = false := by
      simp [docScalar, alignByte, hAf, hinsa]
    have hfalse : docEntry bs j = false := by
      simp [docEntry, alignByte, hAf, hinsa, hsc]
    rw [hfalse] at h
    simp at h
#print axioms docEntry_inside_true_implies_quote

theorem classStep_quoteOpen_state {st : ClassState} {b : UInt8}
    (hq : IsQuoteB b = true) (hins : st.inside = false)
    (huch : isUnescapedQuote st b = true) :
    classStep st b = ⟨true, false⟩ := by
  have hbs := isBackslashB_false_of_quote hq
  have hodd : st.oddRun = false := by
    cases hh : st.oddRun with
    | false => rfl
    | true =>
        have := huch
        simp [isUnescapedQuote, hq, hh] at this
  simp [classStep, inStringAfter, isUnescapedQuote, hq, hins, hodd, hbs]
#print axioms classStep_quoteOpen_state

/-- Outside a string, an entry quote is unescaped. -/
theorem docEntry_quote_outside_unescaped {bs : List UInt8} {p : Nat} (hpos : 0 < p)
    (hpn : p < bs.length)
    (hq : IsQuoteB ((padded bs).getD p 0) = true)
    (hins : (alignCarry bs p).inside = false)
    (hentry : docEntry bs p = true) :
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
    have hd : IsDelimB ((padded bs)[p]?.getD 0) = false := isDelimB_false_of_quote hq'
    have hsp : IsSpaceB ((padded bs)[p]?.getD 0) = false := isSpaceB_false_of_quote hq'
    have hinsa : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
      simp [inStringAfter, hAf, hins]
    have hoddp : (alignCarry bs p).oddRun = true := by
      cases hh : (alignCarry bs p).oddRun with
      | false =>
          have htrue : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true := by
            simp [isUnescapedQuote, hq', hh]
          rw [htrue] at hAf
          simp at hAf
      | true => rfl
    have hsc : docScalar bs p = true := by
      simp [docScalar, alignByte, isUnescapedQuote, inStringAfter, hq', hoddp, hins, hd, hsp]
    have hval : docEntry bs p =
        !(if p = 0 then false else docScalar bs (p - 1)) := by
      simp [docEntry, alignByte, isUnescapedQuote, hq', hoddp, hd, hinsa, hsc]
    rw [hval] at hentry
    have hE : (if p = 0 then false else docScalar bs (p - 1)) = false := by
      cases hv : (if p = 0 then false else docScalar bs (p - 1)) with
      | false => rfl
      | true => rw [hv] at hentry; simp at hentry
    have hspfalse : docScalar bs (p - 1) = false := by
      simpa [show ¬ p = 0 from by omega] using hE
    have hstep : alignCarry bs p =
        classStep (alignCarry bs (p - 1)) ((padded bs).getD (p - 1) 0) := by
      rw [← show p - 1 + 1 = p from by omega]
      exact alignCarry_succ bs (j := p - 1) (by omega)
    rw [hstep] at hoddp
    have hbs_prev : IsBackslashB ((padded bs).getD (p - 1) 0) = true := by
      by_cases hb : IsBackslashB ((padded bs).getD (p - 1) 0) = true
      · exact hb
      · have hbf : IsBackslashB ((padded bs).getD (p - 1) 0) = false := by
          cases hv : IsBackslashB ((padded bs).getD (p - 1) 0) <;> simp_all
        have hoddclass :
            (classStep (alignCarry bs (p - 1)) ((padded bs).getD (p - 1) 0)).oddRun = false :=
          classStep_oddRun_eq_false_of_not_backslash hbf
        rw [hoddclass] at hoddp
        simp at hoddp
    have hbs_prev' : IsBackslashB ((padded bs)[p - 1]?.getD 0) = true := by
      simpa [List.getD_eq_getElem?_getD] using hbs_prev
    have hinside_prev : (alignCarry bs (p - 1)).inside = false := by
      have hthis := hins
      rw [hstep] at hthis
      simpa [classStep, inStringAfter, isUnescapedQuote,
        isQuoteB_false_of_backslash hbs_prev'] using hthis
    have hqprev : IsQuoteB ((padded bs)[p - 1]?.getD 0) = false :=
      isQuoteB_false_of_backslash hbs_prev'
    have hdprev : IsDelimB ((padded bs)[p - 1]?.getD 0) = false :=
      isDelimB_false_of_backslash hbs_prev'
    have hsdprev : IsSpaceB ((padded bs)[p - 1]?.getD 0) = false :=
      isSpaceB_false_of_backslash hbs_prev'
    have hinsa_prev : inStringAfter (alignCarry bs (p - 1)) ((padded bs)[p - 1]?.getD 0) = false := by
      simp [inStringAfter, isUnescapedQuote, hqprev, hinside_prev]
    have hsc_prev : docScalar bs (p - 1) = true := by
      simp [docScalar, alignByte, isUnescapedQuote, hqprev, hdprev, hinsa_prev, hsdprev]
    rw [hsc_prev] at hspfalse
    simp at hspfalse
#print axioms docEntry_quote_outside_unescaped

/-! ## The carry stays inside until an entry -/

theorem alignCarry_inside_true_of_no_entry_go (bs : List UInt8) :
    ∀ (q d : Nat), q + d ≤ bs.length →
      (alignCarry bs q).inside = true →
      (∀ r, q ≤ r → r < q + d → docEntry bs r = false) →
      (alignCarry bs (q + d)).inside = true := by
  intro q d
  induction d with
  | zero => intro _ h _; simpa using h
  | succ d ih =>
      intro hlen hq hnone
      have hprev : (alignCarry bs (q + d)).inside = true :=
        ih (by omega) hq (fun r hr hrd => hnone r hr (by omega))
      have hlt : q + d < bs.length := by omega
      have hstep := alignCarry_succ bs (j := q + d) hlt
      have hentry := hnone (q + d) (by omega) (by omega)
      have hA : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) = false := by
        by_cases hh : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) = true
        · have hent : docEntry bs (q + d) = true := by simp [docEntry, alignByte, hh]
          rw [hent] at hentry
          simp at hentry
        · cases hv : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) <;>
            simp_all
      have hinsa : (classStep (alignCarry bs (q + d)) ((padded bs).getD (q + d) 0)).inside = true := by
        simp [classStep, inStringAfter, hA, hprev]
      rw [show q + (d + 1) = q + d + 1 from by omega, hstep]
      exact hinsa
#print axioms alignCarry_inside_true_of_no_entry_go

theorem alignCarry_inside_true_of_no_entry {bs : List UInt8} {q j : Nat}
    (hqj : q ≤ j) (hjn : j ≤ bs.length)
    (hq : (alignCarry bs q).inside = true)
    (hnone : ∀ r, q ≤ r → r < j → docEntry bs r = false) :
    (alignCarry bs j).inside = true := by
  have h := alignCarry_inside_true_of_no_entry_go bs q (j - q) (by omega) hq
    (fun r hr hrd => hnone r hr (by omega))
  rwa [show q + (j - q) = j from by omega] at h
#print axioms alignCarry_inside_true_of_no_entry

/-! ## The opening quote's span -/

theorem nextEntryAfter_eq_of_quoteOpen (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : docEntry bs p = true)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    let q := nextEntryAfter bs p;
    p < q ∧
      (∀ j, p < j → j < q → docEntry bs j = false) ∧
      (q = bs.length ∨
        (IsQuoteB (alignByte bs q) = true ∧ docEntry bs q = true ∧
          (alignCarry bs q).inside = true)) := by
  have hquote' : IsQuoteB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hquote
  have huch : isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
    by_cases hp0 : p = 0
    · subst hp0
      have hstate0 : alignCarry bs 0 = (⟨false, false⟩ : ClassState) := rfl
      rw [hstate0]
      simpa only [isUnescapedQuote, Bool.not_false, Bool.and_true] using hquote'
    · exact docEntry_quote_outside_unescaped (by omega) hp hquote' houtside hentry
  have hstate : alignCarry bs (p + 1) = ⟨true, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_quoteOpen_state hquote' houtside huch
  have hnext : nextEntryAfter bs p = firstEntryFrom bs (p + 1) := rfl
  rw [hnext]
  refine ⟨?_, ?_, ?_⟩
  · have := firstEntryFrom_ge bs (p + 1)
    omega
  · intro j hpj hjq
    exact firstEntryFrom_none_before bs (p + 1) (by omega) (by omega) hjq
  · by_cases hq : firstEntryFrom bs (p + 1) = bs.length
    · exact Or.inl hq
    · have hstop : docEntry bs (firstEntryFrom bs (p + 1)) = true := by
        rcases firstEntryFrom_stop bs (p + 1) (by omega) with h | h
        · exact absurd h hq
        · exact h
      have hins_p1 : (alignCarry bs (p + 1)).inside = true := by
        rw [hstate]
      have hinsq : (alignCarry bs (firstEntryFrom bs (p + 1))).inside = true := by
        apply alignCarry_inside_true_of_no_entry (q := p + 1)
          (j := firstEntryFrom bs (p + 1))
          (by have := firstEntryFrom_ge bs (p + 1); omega)
          (firstEntryFrom_le bs (p + 1) (by omega)) hins_p1
        intro r hr hrj
        exact firstEntryFrom_none_before bs (p + 1) (by omega) hr hrj
      have huchar := docEntry_inside_true_implies_quote hinsq hstop
      have hqb : IsQuoteB ((padded bs).getD (firstEntryFrom bs (p + 1)) 0) = true := by
        have hh := huchar
        rw [isUnescapedQuote, Bool.and_eq_true_iff] at hh
        exact hh.1
      exact Or.inr ⟨by simpa [alignByte] using hqb, hstop, hinsq⟩
#print axioms nextEntryAfter_eq_of_quoteOpen

theorem stage1Positions_succ_of_quoteOpen (bs : List UInt8) (k p : Nat)
    (hk : k < (stage1Positions bs).length)
    (hp : (stage1Positions bs)[k]'hk = p)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    let q := (stage1Positions bs).getD (k + 1) bs.length;
    p < q ∧
      (∀ j, p < j → j < q → docEntry bs j = false) ∧
      (q = bs.length ∨
        (IsQuoteB (alignByte bs q) = true ∧ docEntry bs q = true ∧
          (alignCarry bs q).inside = true)) := by
  have hmem : p ∈ stage1Positions bs := by
    rw [← hp]
    exact List.getElem_mem hk
  have hpn : p < bs.length := stage1Positions_lt bs hmem
  have hentry : docEntry bs p = true :=
    (stage1Positions_mem_iff bs p).mp hmem |>.2
  have hnext := stage1Positions_succ_eq_nextEntryAfter bs k hk
  have hres := nextEntryAfter_eq_of_quoteOpen bs p hpn hentry hquote houtside
  rw [hnext, hp]
  exact hres
#print axioms stage1Positions_succ_of_quoteOpen

/-! ## The document-level corollary -/

theorem entryArray_succ_of_quoteOpen (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hquote : IsQuoteB (alignByte (docU8 doc n) p) = true)
    (houtside : (alignCarry (docU8 doc n) p).inside = false) :
    let q := epAt (entryArray doc n) n (k + 1);
    p < q ∧
      (∀ j, p < j → j < q → docEntry (docU8 doc n) j = false) ∧
      (q = n ∨
        (IsQuoteB (alignByte (docU8 doc n) q) = true ∧
          docEntry (docU8 doc n) q = true ∧
          (alignCarry (docU8 doc n) q).inside = true)) := by
  have hbs := docU8_length_eq doc n hlen
  have hk8 : k + 1 < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  have hq := entryArray_epAt_eq_getD_length doc n (k + 1) hlen hk8
  rw [hq, hbs]
  simpa [hbs] using stage1Positions_succ_of_quoteOpen (docU8 doc n) k p hk hp hquote houtside
#print axioms entryArray_succ_of_quoteOpen

end Zjson.ParserProof.Stage1
