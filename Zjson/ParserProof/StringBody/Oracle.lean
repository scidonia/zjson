/-
# Body oracle contract

The public shape of the body decision the validator offers: the oracle's result
and interface, the exact per-span contract, the verdict contract, and the
concrete oracle backed by `spanAt` and `bodyVerdict`. The exact contract is
proved on the span domain with well-formed escapes; the verdict contract holds
on the whole span domain. The gap between them is the divergent refusal pair
family of `RefusalShape.lean`.
-/
import Zjson.ParserProof.StringBody.RefusalShape
import LeanLLVM.JSON.Scan

namespace Zjson.ParserProof.StringBody

open LeanLLVM.JSON
open Zjson.ParserProof.Core

/-- The body oracle's result: an accepted body names the stop position, a
refused one names the public load reason and its document-absolute offset. -/
inductive BodyResult where
  | ok (stop : Nat)
  | reject (reason : LoadsReason) (off : Nat)
deriving Repr, DecidableEq

/-- A body oracle answers a document, its opening quote and the phase input
length with one result. -/
structure BodyOracle where
  scan : List Nat → Nat → Nat → BodyResult

-- `bodyErr` is F2's definition (`Verdict.lean`), imported; its six rows are
-- exactly `pinErrorFull ∘ rejectOf` on the body constructors.

/-- The exact contract: the oracle's answer is the reference scan's answer, with
the refusal pair read through `bodyErr`. -/
def BodyContractAt (doc : List Nat) (n quote : Nat) (o : BodyOracle) : Prop :=
  match scanCharsEnd (docView doc n) (quote + 1) 0 with
  | .ok res => o.scan doc quote n = BodyResult.ok res.2.val
  | .error e =>
      o.scan doc quote n =
        BodyResult.reject (bodyErr doc n e quote).1 (bodyErr doc n e quote).2

/-- The verdict contract: on acceptance the oracle's stop is the reference
scan's stop; on refusal it only has to report some refusal. -/
def BodyVerdictAt (doc : List Nat) (n quote : Nat) (o : BodyOracle) : Prop :=
  match scanCharsEnd (docView doc n) (quote + 1) 0 with
  | .ok res => o.scan doc quote n = BodyResult.ok res.2.val
  | .error _ => ∃ reason off, o.scan doc quote n = BodyResult.reject reason off

/-- The pinned validator's answer on a span: acceptance just past the closing
quote, or the refusal's public pair. -/
def validateOracleAt (doc : List Nat) (n quote close : Nat) : BodyResult :=
  match bodyVerdict doc quote close with
  | none => .ok (close + 1)
  | some (r, off) => .reject r.toLoadsReason off

/-- The concrete body oracle. -/
def validateOracle : BodyOracle :=
  ⟨fun doc quote n =>
    match spanAt doc n quote with
    | some close => validateOracleAt doc n quote close
    | none => .reject .unexpectedEnd quote⟩

/-- The exact contract implies the verdict contract, whichever way the
reference scan ends. -/
theorem bodyContractAt_implies_verdictAt {doc n quote} {o : BodyOracle} :
    BodyContractAt doc n quote o → BodyVerdictAt doc n quote o := by
  intro h
  unfold BodyContractAt at h
  unfold BodyVerdictAt
  revert h
  cases hsc : scanCharsEnd (docView doc n) (quote + 1) 0 with
  | ok res =>
      intro h
      exact h
  | error e =>
      intro h
      exact ⟨(bodyErr doc n e quote).1, (bodyErr doc n e quote).2, h⟩

/-- The concrete oracle meets the verdict contract on every span. -/
theorem validateOracle_verdictContract
    {doc : List Nat} {n quote close : Nat} (h : SpanOk doc n quote close) :
    BodyVerdictAt doc n quote validateOracle := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  have hscan : validateOracle.scan doc quote n = validateOracleAt doc n quote close := by
    simp [validateOracle, hspanAt]
  unfold BodyVerdictAt
  rw [hscan]
  cases hbv : bodyVerdict doc quote close with
  | none =>
      obtain ⟨cs, stop, hsc, hstop⟩ :=
        (bodyVerdict_accept_iff_scanCharsEnd hS).mp hbv
      rw [hsc]
      simp [validateOracleAt, hbv, hstop]
  | some p =>
      obtain ⟨r, off⟩ := p
      have hne : bodyVerdict doc quote close ≠ none := by
        rw [hbv]
        intro hc
        cases hc
      obtain ⟨e, hsc⟩ := (bodyVerdict_reject_iff_scanCharsEnd_error hS).mp hne
      rw [hsc]
      refine ⟨r.toLoadsReason, off, ?_⟩
      simp only [validateOracleAt, hbv]

/-- The concrete oracle meets the exact contract on the well-formed subdomain. -/
theorem validateOracle_bodyContractAt
    {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) (hwf : WellFormedEscapes doc quote close) :
    BodyContractAt doc n quote validateOracle := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  have hscan : validateOracle.scan doc quote n = validateOracleAt doc n quote close := by
    simp [validateOracle, hspanAt]
  unfold BodyContractAt
  rw [hscan]
  cases hbv : bodyVerdict doc quote close with
  | none =>
      obtain ⟨cs, stop, hsc, hstop⟩ :=
        (bodyVerdict_accept_iff_scanCharsEnd hS).mp hbv
      rw [hsc]
      simp [validateOracleAt, hbv, hstop]
  | some p =>
      obtain ⟨r, off⟩ := p
      have hne : bodyVerdict doc quote close ≠ none := by
        rw [hbv]
        intro hc
        cases hc
      obtain ⟨e, hsc⟩ := (bodyVerdict_reject_iff_scanCharsEnd_error hS).mp hne
      obtain ⟨e', hsc', hreason, hoff⟩ := bodyVerdict_refusal_shape hS hwf hbv
      have hee : e' = e := by
        rw [hsc] at hsc'
        injection hsc' with h
        exact h.symm
      rw [hee] at hreason hoff
      rw [hsc]
      simp only [validateOracleAt, hbv]
      rw [hreason, hoff]

/-! ## Kernel-checked witnesses -/

private theorem spanOkW1 :
    SpanOk [0x22, 0x61, 0x5C, 0x71, 0x22] 5 0 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

example : BodyContractAt [0x22, 0x61, 0x5C, 0x71, 0x22] 5 0 validateOracle :=
  validateOracle_bodyContractAt spanOkW1
    (by simp [WellFormedEscapes, bodyList, wfBody, isEscByte])

example : BodyContractAt [0x22, 0x61, 0x62] 3 0 validateOracle := by
  have hm :
      (match scanCharsEnd (docView [0x22, 0x61, 0x62] 3) 1 0 with
        | .error e => some e
        | .ok _ => none) = some .ended := by
    decide
  have hsc : scanCharsEnd (docView [0x22, 0x61, 0x62] 3) 1 0 = .error .ended := by
    cases h : scanCharsEnd (docView [0x22, 0x61, 0x62] 3) 1 0 with
    | error e =>
        rw [h] at hm
        simp only [Option.some.injEq] at hm
        rw [hm]
    | ok r =>
        rw [h] at hm
        simp at hm
  have hspanNone : spanAt [0x22, 0x61, 0x62] 3 0 = none := by decide
  unfold BodyContractAt
  rw [hsc]
  simp [validateOracle, hspanNone, bodyErr]

private theorem spanOkW3 :
    SpanOk [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8 0 7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem bodyVerdictW3 :
    bodyVerdict [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 7 =
      some (.badEscape, 1) := by
  decide

example : ¬ BodyContractAt [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8 0
    validateOracle := by
  obtain ⟨-, hsc, herr, -⟩ :=
    divergence_uchar_badHex (doc := [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22])
      (n := 8) (quote := 0) (close := 7) (h0 := 0x31) (h1 := 0x32) (h2 := 0x47)
      (h3 := 0x34) (rest := []) spanOkW3 (by decide) (by decide)
  have hspan7 : spanAt [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8 0 = some 7 :=
    by decide
  have hv :
      validateOracle.scan [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 8 =
        BodyResult.reject .badEscape 1 := by
    simp [validateOracle, validateOracleAt, hspan7, bodyVerdictW3, BodyReject.toLoadsReason]
  intro h
  simp only [BodyContractAt, hsc] at h
  rw [herr] at h
  rw [hv] at h
  exact absurd h (by decide)

example : BodyVerdictAt [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8 0
    validateOracle := by
  obtain ⟨-, hsc, -, -⟩ :=
    divergence_uchar_badHex (doc := [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22])
      (n := 8) (quote := 0) (close := 7) (h0 := 0x31) (h1 := 0x32) (h2 := 0x47)
      (h3 := 0x34) (rest := []) spanOkW3 (by decide) (by decide)
  have hspan7 : spanAt [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8 0 = some 7 :=
    by decide
  have hv :
      validateOracle.scan [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 8 =
        BodyResult.reject .badEscape 1 := by
    simp [validateOracle, validateOracleAt, hspan7, bodyVerdictW3, BodyReject.toLoadsReason]
  unfold BodyVerdictAt
  rw [hsc]
  exact ⟨.badEscape, 1, hv⟩

#print axioms bodyContractAt_implies_verdictAt
#print axioms validateOracle_verdictContract
#print axioms validateOracle_bodyContractAt

end Zjson.ParserProof.StringBody
