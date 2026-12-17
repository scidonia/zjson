/-
# Exact rejection diagnostics on the token-aligned domain

The root theorem: on `TokenAligned`, a model rejection's reason and offset agree
with the pinned reference through `pinErrorFull`. The proof consumes the six
strengthened simulation relations (`DiagOK`), the body-span domain, and the
no-scalar-overrun condition; the named non-claims below record the rows outside
the domain.

No exact-diagnostic claim is made outside `TokenAligned`: the unterminated
body family, the scalar overrun family, the offset-displaced number rows, the
close-row family, and the raw/non-ASCII body rows are either excluded by the
domain predicates or recorded as named divergences.
-/
import Zjson.ParserProof.ReferenceFull.Agreement
import Zjson.ParserProof.ReferenceFull.DiagLemmas

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.Diagnostics

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ReferenceFull

/-! ## The root exactness theorem -/

/-- On the token-aligned domain a model rejection's reason and offset are the
reference rejection's, through the public pin map. -/
theorem exact_rejection {i : EntryInput} {s : PhaseState}
    (h : TokenAligned i s)
    (hinv : (walkFull i s).res = .invalid) :
    ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e) ∧
      pinErrorFull s.doc i.base.n (.invalid e) = (walkFull i s).state.error := by
  obtain ⟨hpre, hns, hspans, hexact⟩ := h
  have hbody : BodyOracle i s := bodyOracle_of_bodySpansExact hpre hspans
  have hrec : rootValueInput i =
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ :
        ValueInput) := by
    unfold rootValueInput
    rw [epAt_root hpre]
  have hsim : ValueAgrees i s (machineFuel i.base)
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ :
        ValueInput) Limits.default.maxDepth :=
    valueAt_sim (machineFuel i.base) i s
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ :
        ValueInput) Limits.default.maxDepth
      (simInv_of_coveredPre hpre) hbody rfl
      (machineFuel_ge_valueFuelAt i.base 0) (Nat.zero_le _) rfl (Nat.le_refl 1)
      (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
          exact (epAt_root hpre).symm)
      rfl
      (by rw [← epAt_root hpre]; exact alignCarry_root hpre)
      (by rw [hpre.1.2.2.1]; exact Nat.one_pos)
  rw [walkFull_root_eq hpre] at hinv
  rw [hrec] at hinv
  generalize hV : ModelFull.valueAtFull (machineFuel i.base)
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ :
        ValueInput) s = r
  rw [hV] at hinv
  unfold ValueAgrees at hsim
  rw [hV] at hsim
  have hwalk : walkFull i s = rootCheck i s r := by
    rw [walkFull_root_eq hpre, hrec, hV]
  cases r with
  | mk st' ks res =>
    by_cases hres : res = .ok
    · subst hres
      obtain ⟨pv, hvalw, hstep, htape, hcnt, hcntle, hexit⟩ := hsim
      have ht : ModelFull.epAt i.base ks < i.base.n := by
        unfold rootCheck at hinv
        rw [if_pos rfl] at hinv
        by_cases ht : ModelFull.epAt i.base ks < i.base.n
        · exact ht
        · rw [if_neg ht] at hinv
          exact absurd hinv (by simp [okOut])
      have hrootDef : rootCheck i s ⟨st', ks, .ok⟩ =
          invOut st' ks .trailingData (ModelFull.epAt i.base ks) := by
        unfold rootCheck
        rw [if_pos rfl, if_pos ht]
      have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
          Limits.default.maxDepth = .done pv := by
        simpa [refBytes_eq_docBytes] using hvalw
      have hbom : HasBOMB (docBytes s i.base.n) = false :=
        hasBOMB_false_of_parseValue_done (bs := docBytes s i.base.n)
          (d := Limits.default.maxDepth) hvalD
      have htrail : skipFrom (refBytes i s) pv.next < i.base.n := by
        rw [← hexit]
        exact ht
      have hparse := parseBytes_trailingData_of_value_done (i := i) (s := s) hpre
        (pv := pv) hvalw htrail hbom
      refine ⟨.trailingData (skipFrom (refBytes i s) pv.next), hparse, ?_⟩
      rw [hwalk, hrootDef, hexit]
      rfl
    · have hres' : res = .invalid := by
        unfold rootCheck at hinv
        rw [if_neg (by simpa using hres)] at hinv
        exact hinv
      subst hres'
      have herr : (walkFull i s).state.error = st'.error := by
        rw [hwalk]
        unfold rootCheck
        rw [if_neg (by simp)]
      rcases hsim with ⟨e, hfail, hdiag⟩ |
        ⟨pv, hdone, hnextLt, hnextTok, hsc, hstart, hscNext⟩
      · have hlen : (docBytes s i.base.n).length = i.base.n :=
          refBytes_length_of_le (coveredPre_docLen hpre)
        have hnm : i.base.n ≤ Limits.default.maxInput := hpre.2.2.2.2.2.2.2.1
        have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
            Limits.default.maxDepth = .fail (.invalid e) := by
          simpa [refBytes_eq_docBytes] using hfail
        have hparse : parseBytes Limits.default (docBytes s i.base.n) =
            .error (.invalid e) := by
          unfold parseBytes
          rw [if_neg (by rw [hlen]; omega)]
          by_cases hbom : HasBOMB (docBytes s i.base.n) = true
          · rw [if_pos hbom]
            exfalso
            have hbyte : parseBytes Limits.default (docBytes s i.base.n) =
                .error (.invalid .byteOrderMark) := by
              unfold parseBytes
              rw [if_neg (by rw [hlen]; omega), if_pos hbom]
            exact (by simpa [ExactRowClass] using hexact (.invalid .byteOrderMark) hbyte)
          · rw [if_neg hbom]
            cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
                Limits.default.maxDepth with
            | done pv =>
                rw [hv] at hvalD
                cases hvalD
            | fail e' =>
                rw [hv] at hvalD
                cases hvalD
                rfl
        refine ⟨e, hparse, ?_⟩
        rw [herr]
        exact hdiag hspans (hexact (.invalid e) hparse)
      · have hep : i.base.ep = entryArray s.doc i.base.n := hpre.2.2.2.2.2.1
        have heplen : i.base.ep.length = i.base.n + 8 := coveredPre_epLen hpre
        have hnextLt' : pv.next < ModelFull.epAt i.base 1 := hnextLt
        have hk0 : (entryArray s.doc i.base.n).getD 0 0 =
            skipFrom (refBytes i s) 0 := by
          have h0 : ModelFull.epAt i.base 0 = i.base.ep.getD 0 0 := by
            unfold ModelFull.epAt
            rw [if_pos (by rw [heplen]; omega)]
          rw [← epAt_root hpre, h0, hep]
        have hk0lt : 0 < (entryArray s.doc i.base.n).length := by
          rw [entryArray_length]
          omega
        have htok_ge : skipFrom (refBytes i s) 0 ≤
            tokenEnd s.doc i.base.n (skipFrom (refBytes i s) 0) := by
          unfold tokenEnd
          dsimp only
          by_cases hc1 : s.doc.getD (skipFrom (refBytes i s) 0) 0 = 0x74
          · rw [if_pos hc1]
            omega
          · rw [if_neg hc1]
            by_cases hc2 : s.doc.getD (skipFrom (refBytes i s) 0) 0 = 0x66
            · rw [if_pos hc2]
              omega
            · rw [if_neg hc2]
              by_cases hc3 : s.doc.getD (skipFrom (refBytes i s) 0) 0 = 0x6E
              · rw [if_pos hc3]
                omega
              · rw [if_neg hc3]
                unfold Zjson.ParserProof.ReferenceFull.numRunStop
                omega
        have hle1 : ModelFull.epAt i.base 1 ≤ i.base.n := epAt_le_n hep 1
        have hpn : skipFrom (refBytes i s) 0 < i.base.n := by
          rw [← hnextTok] at htok_ge
          omega
        have hlt : pv.next < (entryArray s.doc i.base.n).getD (0 + 1) 0 := by
          have h1 : ModelFull.epAt i.base 1 = i.base.ep.getD 1 0 := by
            unfold ModelFull.epAt
            rw [if_pos (by rw [heplen]; omega)]
          rw [← hep, ← h1]
          exact hnextLt'
        exact (noScalarOverrun_prefix_absurd (doc := s.doc) (n := i.base.n) (k := 0)
          (p := skipFrom (refBytes i s) 0) (pvNext := pv.next)
          hns hk0 hk0lt hpn hsc hstart hnextTok hscNext hlt).elim

/-- The reason/offset corollary: the model error is exactly the pinned pair of a
reference `Reject`. -/
theorem exact_rejection_reason_offset {i : EntryInput} {s : PhaseState}
    (h : TokenAligned i s)
    (hinv : (walkFull i s).res = .invalid) :
    ∃ reason off,
      (walkFull i s).state.error = some ⟨.invalid, reason, off⟩ ∧
        ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e) ∧
          pinErrorFull s.doc i.base.n (.invalid e) = some ⟨.invalid, reason, off⟩ := by
  obtain ⟨reason, off, hrej⟩ := walk_invalid_reject i s hinv
  obtain ⟨e, hparse, hpin⟩ := exact_rejection h hinv
  exact ⟨reason, off, hrej.1, e, hparse, by rw [hpin, hrej.1]⟩

/-! ## Named non-claims -/

/-- The canonical exact-domain state: the producer entry array, the covered
configuration, the reference defaults, an empty tape and no error. -/
def exactState (doc : List Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The canonical exact-domain input for a document of logical length `n`. -/
def exactInput (doc : List Nat) (n : Nat) : EntryInput where
  cfg := cfgCovered
  base := { n := n, ep := entryArray doc n, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- An unterminated string whose body scan refuses with an exact row: the model
reports `unexpectedEnd 0` without scanning the body, the reference reports
`controlCharacter 1`. This is outside `TokenAligned` (no closed span) and no
exact claim is made here. -/
def docQuoteCtl : List Nat := [0x22, 0x01]

theorem quoteCtl_model :
    (walkFull (exactInput docQuoteCtl 2) (exactState docQuoteCtl)).state.error =
      some ⟨.invalid, .unexpectedEnd, 0⟩ := by
  with_unfolding_all rfl

theorem quoteCtl_ref :
    parseBytes Limits.default (docBytes (exactState docQuoteCtl) 2) =
      .error (.invalid (.controlCharacter 1)) := by
  with_unfolding_all rfl

theorem quoteCtl_not_tokenAligned :
    ¬ TokenAligned (exactInput docQuoteCtl 2) (exactState docQuoteCtl) := by
  intro h
  obtain ⟨-, -, hspans, -⟩ := h
  have hk : 0 < (exactInput docQuoteCtl 2).base.ep.length := by decide +kernel
  have hlt : ModelFull.epAt (exactInput docQuoteCtl 2).base 0 < 2 := by decide +kernel
  have hout : (alignCarry (docU8 (exactState docQuoteCtl).doc 2)
      (ModelFull.epAt (exactInput docQuoteCtl 2).base 0)).inside = false := by
    decide +kernel
  have hbyte : (exactState docQuoteCtl).doc.getD
      (ModelFull.epAt (exactInput docQuoteCtl 2).base 0) 0 = 0x22 := by
    decide +kernel
  obtain ⟨hspan, -⟩ := hspans 0 hk hlt hout hbyte
  have hq : ModelFull.epAt (exactInput docQuoteCtl 2).base 0 = 0 := by
    decide +kernel
  have hcl : ModelFull.epAt (exactInput docQuoteCtl 2).base (0 + 1) = 2 := by
    decide +kernel
  rw [hq, hcl] at hspan
  exact absurd hspan.2.2.1 (by decide +kernel)

/-! ## Non-triviality witnesses -/

/-- `1 2`: both sides reject as `trailingData 2`; the document is
`TokenAligned`. -/
def docTrailing : List Nat := [0x31, 0x20, 0x32]

theorem trailing_model :
    (walkFull (exactInput docTrailing 3) (exactState docTrailing)).res = .invalid ∧
    (walkFull (exactInput docTrailing 3) (exactState docTrailing)).state.error =
      some ⟨.invalid, .trailingData, 2⟩ := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

theorem trailing_ref :
    parseBytes Limits.default (docBytes (exactState docTrailing) 3) =
      .error (.invalid (.trailingData 2)) := by
  with_unfolding_all rfl

private theorem trailing_pre :
    Zjson.ParserProof.ReferenceFull.CoveredPre
      (exactInput docTrailing 3) (exactState docTrailing) := by
  refine coveredPre_entryArray (doc := docTrailing) (n := 3) (s := exactState docTrailing)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : docTrailing.length = 3 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, hk => omega

private theorem trailing_noScalarOverrun : NoScalarOverrun docTrailing 3 := by
  intro p k c hp hk hklt hsc hpbyte hclass
  have hcheck : (List.range 3).all (fun p => (List.range 11).all (fun k =>
      decide (docScalar (docU8 docTrailing 3) p = true →
        (entryArray docTrailing 3).getD k 0 = p →
        (entryArray docTrailing 3).getD (k + 1) 0 =
          skipFrom (bytesOf (docTrailing.take 3)) (tokenEnd docTrailing 3 p)))) = true := by
    decide +kernel
  have hp3 : p < 3 := hp
  have hk11 : k < 11 := by
    have hlen : (entryArray docTrailing 3).length = 11 := by decide +kernel
    omega
  have hpk := (List.all_eq_true.mp hcheck) p (List.mem_range.mpr hp3)
  have hkf := (List.all_eq_true.mp hpk) k (List.mem_range.mpr hk11)
  exact of_decide_eq_true hkf hsc hk

private theorem trailing_bodySpans :
    BodySpansExact (exactInput docTrailing 3) (exactState docTrailing) := by
  intro k hk hlt hout hbyte
  exact absurd hbyte (getD_ne_quote_of_all (doc := docTrailing) (by decide) _)

private theorem trailing_exactRows :
    ∀ e, parseBytes Limits.default (docBytes (exactState docTrailing) 3) = .error e →
      ExactRowClass e := by
  intro e he
  rw [trailing_ref] at he
  cases he
  trivial

theorem trailing_tokenAligned :
    TokenAligned (exactInput docTrailing 3) (exactState docTrailing) :=
  ⟨trailing_pre, trailing_noScalarOverrun, trailing_bodySpans, trailing_exactRows⟩

/-- `[tru ]`: a nested bad literal; both sides reject as `badLiteral` with the
pinned first-difference offset `4`. -/
def docBadLitArr : List Nat := [0x5B, 0x74, 0x72, 0x75, 0x20, 0x5D]

theorem badLitArr_model :
    (walkFull (exactInput docBadLitArr 6) (exactState docBadLitArr)).res = .invalid ∧
    (walkFull (exactInput docBadLitArr 6) (exactState docBadLitArr)).state.error =
      some ⟨.invalid, .badLiteral, 4⟩ := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

theorem badLitArr_ref :
    parseBytes Limits.default (docBytes (exactState docBadLitArr) 6) =
      .error (.invalid (.badLiteral 1 (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) := by
  with_unfolding_all rfl

private theorem badLitArr_pre :
    Zjson.ParserProof.ReferenceFull.CoveredPre
      (exactInput docBadLitArr 6) (exactState docBadLitArr) := by
  refine coveredPre_entryArray (doc := docBadLitArr) (n := 6) (s := exactState docBadLitArr)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : docBadLitArr.length = 6 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | k + 6, hk => omega

private theorem badLitArr_noScalarOverrun : NoScalarOverrun docBadLitArr 6 := by
  intro p k c hp hk hklt hsc hpbyte hclass
  have hcheck : (List.range 6).all (fun p => (List.range 14).all (fun k =>
      decide (docScalar (docU8 docBadLitArr 6) p = true →
        (entryArray docBadLitArr 6).getD k 0 = p →
        (entryArray docBadLitArr 6).getD (k + 1) 0 =
          skipFrom (bytesOf (docBadLitArr.take 6)) (tokenEnd docBadLitArr 6 p)))) = true := by
    decide +kernel
  have hp6 : p < 6 := hp
  have hk14 : k < 14 := by
    have hlen : (entryArray docBadLitArr 6).length = 14 := by decide +kernel
    omega
  have hpk := (List.all_eq_true.mp hcheck) p (List.mem_range.mpr hp6)
  have hkf := (List.all_eq_true.mp hpk) k (List.mem_range.mpr hk14)
  exact of_decide_eq_true hkf hsc hk

private theorem badLitArr_bodySpans :
    BodySpansExact (exactInput docBadLitArr 6) (exactState docBadLitArr) := by
  intro k hk hlt hout hbyte
  exact absurd hbyte (getD_ne_quote_of_all (doc := docBadLitArr) (by decide) _)

private theorem badLitArr_exactRows :
    ∀ e, parseBytes Limits.default (docBytes (exactState docBadLitArr) 6) = .error e →
      ExactRowClass e := by
  intro e he
  rw [badLitArr_ref] at he
  cases he
  trivial

theorem badLitArr_tokenAligned :
    TokenAligned (exactInput docBadLitArr 6) (exactState docBadLitArr) :=
  ⟨badLitArr_pre, badLitArr_noScalarOverrun, badLitArr_bodySpans, badLitArr_exactRows⟩

/-- `"` + 0x01 + `"`: a closed ASCII body whose control byte is exact on both
sides (`controlCharacter 1`). -/
def docBodyCtl : List Nat := [0x22, 0x01, 0x22]

theorem bodyCtl_model :
    (walkFull (exactInput docBodyCtl 3) (exactState docBodyCtl)).res = .invalid ∧
    (walkFull (exactInput docBodyCtl 3) (exactState docBodyCtl)).state.error =
      some ⟨.invalid, .controlCharacter, 1⟩ := by
  repeat' apply And.intro
  all_goals with_unfolding_all rfl

theorem bodyCtl_ref :
    parseBytes Limits.default (docBytes (exactState docBodyCtl) 3) =
      .error (.invalid (.controlCharacter 1)) := by
  with_unfolding_all rfl

private theorem bodyCtl_pre :
    Zjson.ParserProof.ReferenceFull.CoveredPre
      (exactInput docBodyCtl 3) (exactState docBodyCtl) := by
  refine coveredPre_entryArray (doc := docBodyCtl) (n := 3) (s := exactState docBodyCtl)
    (by decide) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl
  intro j hj
  have hl : docBodyCtl.length = 3 := rfl
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, hk => omega

private theorem bodyCtl_noScalarOverrun : NoScalarOverrun docBodyCtl 3 := by
  intro p k c hp hk hklt hsc hpbyte hclass
  have hp3 : p < 3 := hp
  have hfalse : docScalar (docU8 docBodyCtl 3) p = false := by
    match p, hp3 with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel
    | 2, _ => decide +kernel
    | k + 3, hk => omega
  rw [hfalse] at hsc
  cases hsc

private theorem bodyCtl_bodySpans :
    BodySpansExact (exactInput docBodyCtl 3) (exactState docBodyCtl) := by
  intro k hk hlt hout hbyte
  have hlen : (exactInput docBodyCtl 3).base.ep.length = 11 := by decide +kernel
  rw [hlen] at hk
  match k, hk with
  | 0, _ =>
      have h0 : StringBody.SpanOk docBodyCtl 3 0
          (ModelFull.epAt (exactInput docBodyCtl 3).base 1) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · intro j hj
          exact getD_lt_256_of_all (doc := docBodyCtl) (by decide) hj
        · intro j hj
          have hcl : ModelFull.epAt (exactInput docBodyCtl 3).base 1 = 2 := by
            decide +kernel
          rw [hcl] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          decide +kernel
      have h1 : StringBody.WellFormedEscapes docBodyCtl 0
          (ModelFull.epAt (exactInput docBodyCtl 3).base 1) := by
        unfold StringBody.WellFormedEscapes
        have hbl : StringBody.bodyList docBodyCtl 0
            (ModelFull.epAt (exactInput docBodyCtl 3).base 1) = [0x01] := by
          decide +kernel
        rw [hbl]
        trivial
      exact ⟨h0, h1⟩
  | 1, _ =>
      have hinside :
          (alignCarry (docU8 (exactState docBodyCtl).doc (exactInput docBodyCtl 3).base.n)
            (ModelFull.epAt (exactInput docBodyCtl 3).base 1)).inside = true := by
        decide +kernel
      rw [hinside] at hout
      cases hout
  | 2, _ => exfalso; revert hlt; decide +kernel
  | 3, _ => exfalso; revert hlt; decide +kernel
  | 4, _ => exfalso; revert hlt; decide +kernel
  | 5, _ => exfalso; revert hlt; decide +kernel
  | 6, _ => exfalso; revert hlt; decide +kernel
  | 7, _ => exfalso; revert hlt; decide +kernel
  | 8, _ => exfalso; revert hlt; decide +kernel
  | 9, _ => exfalso; revert hlt; decide +kernel
  | 10, _ => exfalso; revert hlt; decide +kernel
  | k + 11, hk => omega

private theorem bodyCtl_exactRows :
    ∀ e, parseBytes Limits.default (docBytes (exactState docBodyCtl) 3) = .error e →
      ExactRowClass e := by
  intro e he
  rw [bodyCtl_ref] at he
  cases he
  trivial

theorem bodyCtl_tokenAligned :
    TokenAligned (exactInput docBodyCtl 3) (exactState docBodyCtl) :=
  ⟨bodyCtl_pre, bodyCtl_noScalarOverrun, bodyCtl_bodySpans, bodyCtl_exactRows⟩

/-! ## Axiom census -/

#print axioms exact_rejection
#print axioms exact_rejection_reason_offset
#print axioms quoteCtl_model
#print axioms quoteCtl_ref
#print axioms quoteCtl_not_tokenAligned
#print axioms trailing_model
#print axioms trailing_ref
#print axioms trailing_tokenAligned
#print axioms badLitArr_model
#print axioms badLitArr_ref
#print axioms badLitArr_tokenAligned
#print axioms bodyCtl_model
#print axioms bodyCtl_ref
#print axioms bodyCtl_tokenAligned

end Zjson.ParserProof.Diagnostics
