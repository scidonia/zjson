/-
# Raw body oracle in T5's shapes

The raw-byte body decision offered in the shapes the full-domain agreement
already uses: `RawBodyVerdictAt` is `ReferenceFull.BodyVerdictAt` over the raw
verdict, and `rawValidateOracle` is a `StringBody.BodyOracle` backed by
`spanAt` and `rawVerdict`.

On every `RawSpanOk` span the raw oracle meets `StringBody.BodyVerdictAt`, and
T5's model-based `ReferenceFull.BodyVerdictAt` holds on every **accepted** raw
body: the model verdict is the validator's (the mapped model equality), the
validator accepts, and the reference scan accepts with stop `close + 1`.

The tape model still accepts the refusal classes the reference refuses, because
`ModelFull.bodyVerdict` treats every ordinary byte at or above `0x20` as an
ordinary body byte. The witnesses below record that limitation at the raw
surrogate, raw noncharacter and lone-continuation documents; the accepted class
is covered generally by `model_bodyVerdictAt_of_rawSpanOk_accept`.
-/
import Zjson.ParserProof.StringBytes.RawModel
import Zjson.ParserProof.StringBytes.RawBridge
import Zjson.ParserProof.StringBody.Oracle
import Zjson.ParserProof.ReferenceFull.BodyBridge

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.StringBody

/-- The raw-domain body relation, in the exact shape of
`ReferenceFull.BodyVerdictAt`, over the raw decision. -/
def RawBodyVerdictAt (doc : List Nat) (n quote close : Nat) : Prop :=
  if close < n then
    match scanCharsEnd (docView doc n) (quote + 1) 0 with
    | .ok (_, stop) => rawVerdict doc quote close = none ∧ stop.val = close + 1
    | .error _ => ∃ r off, rawVerdict doc quote close = some (r, off)
  else
    ∃ e, scanCharsEnd (docView doc n) (quote + 1) 0 = .error e

theorem rawBodyVerdictAt_of_rawSpanOk {doc : List Nat} {n quote close : Nat}
    (h : RawSpanOk doc n quote close) : RawBodyVerdictAt doc n quote close := by
  have hacc := rawVerdict_accept_iff_scanCharsEnd h
  have hrej := rawVerdict_reject_iff_scanCharsEnd_error h
  obtain ⟨-, -, hclosen, -, -⟩ := h
  have hnone_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        rawVerdict doc quote close = none := by
    intro cs stop hsc
    by_cases hnv : rawVerdict doc quote close = none
    · exact hnv
    · obtain ⟨e, he⟩ := hrej.mp hnv
      rw [hsc] at he
      cases he
  have hstop_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        stop.val = close + 1 := by
    intro cs stop hsc
    obtain ⟨cs', stop', hsc', hstop'⟩ := hacc.mp (hnone_of_ok cs stop hsc)
    rw [hsc] at hsc'
    cases hsc'
    exact hstop'
  unfold RawBodyVerdictAt
  rw [if_pos hclosen]
  cases hsc : scanCharsEnd (docView doc n) (quote + 1) 0 with
  | ok p =>
      obtain ⟨cs, stop⟩ := p
      exact ⟨hnone_of_ok cs stop hsc, hstop_of_ok cs stop hsc⟩
  | error e =>
      have hne : rawVerdict doc quote close ≠ none := hrej.mpr ⟨e, hsc⟩
      cases hr : rawVerdict doc quote close with
      | none => exact absurd hr hne
      | some x =>
          obtain ⟨r, o⟩ := x
          exact ⟨r, o, rfl⟩

def rawValidateOracleAt (doc : List Nat) (n quote close : Nat) : BodyResult :=
  match rawVerdict doc quote close with
  | none => .ok (close + 1)
  | some (r, off) => .reject r.toLoadsReason off

def rawValidateOracle : BodyOracle :=
  ⟨fun doc quote n =>
    match spanAt doc n quote with
    | some close => rawValidateOracleAt doc n quote close
    | none => .reject .unexpectedEnd quote⟩

theorem rawValidateOracle_verdictContract {doc : List Nat} {n quote close : Nat}
    (h : RawSpanOk doc n quote close) :
    BodyVerdictAt doc n quote rawValidateOracle := by
  have hacc := rawVerdict_accept_iff_scanCharsEnd h
  have hrej := rawVerdict_reject_iff_scanCharsEnd_error h
  obtain ⟨hspan, -, hclosen, -, -⟩ := h
  have horacle : rawValidateOracle.scan doc quote n =
      rawValidateOracleAt doc n quote close := by
    unfold rawValidateOracle
    simp [hspan]
  have hnone_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        rawVerdict doc quote close = none := by
    intro cs stop hsc
    by_cases hnv : rawVerdict doc quote close = none
    · exact hnv
    · obtain ⟨e, he⟩ := hrej.mp hnv
      rw [hsc] at he
      cases he
  have hstop_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        stop.val = close + 1 := by
    intro cs stop hsc
    obtain ⟨cs', stop', hsc', hstop'⟩ := hacc.mp (hnone_of_ok cs stop hsc)
    rw [hsc] at hsc'
    cases hsc'
    exact hstop'
  unfold BodyVerdictAt
  cases hsc : scanCharsEnd (docView doc n) (quote + 1) 0 with
  | ok p =>
      obtain ⟨cs, stop⟩ := p
      have hnv := hnone_of_ok cs stop hsc
      have hst := hstop_of_ok cs stop hsc
      rw [horacle]
      simp [rawValidateOracleAt, hnv, hst]
  | error e =>
      have hne : rawVerdict doc quote close ≠ none := hrej.mpr ⟨e, hsc⟩
      rw [horacle]
      unfold rawValidateOracleAt
      cases hr : rawVerdict doc quote close with
      | none => exact absurd hr hne
      | some x =>
          obtain ⟨r, o⟩ := x
          exact ⟨r.toLoadsReason, o, rfl⟩

/-- T5's model-based body relation holds on **every** accepted raw body: the
model verdict is the validator's (the mapped model equality), the validator
accepts, and the reference scan accepts with stop `close + 1`. -/
theorem model_bodyVerdictAt_of_rawSpanOk_accept
    {doc : List Nat} {n quote close : Nat}
    (h : RawSpanOk doc n quote close)
    (hacc : rawVerdict doc quote close = none) :
    Zjson.ParserProof.ReferenceFull.BodyVerdictAt doc n quote close := by
  have hclosen : close < n := h.2.2.1
  have hraw : rawVerdictFrom (bodyList doc quote close) (quote + 1) = none := hacc
  have hvn : bodyVerdict doc quote close = none :=
    bodyVerdictFrom_none_of_rawVerdictFrom_none _ _ hraw
  have hmn : Zjson.ParserProof.ModelFull.bodyVerdict doc quote close = none :=
    (model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk h).mpr hvn
  obtain ⟨cs, stop, hsc, hstop⟩ := (rawVerdict_accept_iff_scanCharsEnd h).mp hacc
  unfold Zjson.ParserProof.ReferenceFull.BodyVerdictAt
  rw [if_pos hclosen]
  change (match scanCharsEnd (docView doc n) (quote + 1) 0 with
    | Except.ok (_, stop) =>
        Zjson.ParserProof.ModelFull.bodyVerdict doc quote close = none ∧
          stop.val = close + 1
    | Except.error _ =>
        ∃ reason off,
          Zjson.ParserProof.ModelFull.bodyVerdict doc quote close =
            some (reason, off))
  rw [hsc]
  exact ⟨hmn, hstop⟩

/-- The tape model accepts a raw surrogate document the reference refuses. -/
theorem model_accepts_raw_surrogate :
    Zjson.ParserProof.ModelFull.bodyVerdict
        [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 = none ∧
    scanCharsEnd (docView [0x22, 0xED, 0xA0, 0x80, 0x22] 5) 1 0 =
      .error (.badUTF8 0) :=
  ⟨by decide +kernel, by with_unfolding_all rfl⟩

theorem model_bodyVerdictAt_false_raw_surrogate :
    ¬ Zjson.ParserProof.ReferenceFull.BodyVerdictAt
        [0x22, 0xED, 0xA0, 0x80, 0x22] 5 0 4 := by
  have hscan : scanCharsEnd
      (Zjson.ParserProof.ReferenceFull.docView
        [0x22, 0xED, 0xA0, 0x80, 0x22] 5) (0 + 1) 0 =
      .error (.badUTF8 0) := by with_unfolding_all rfl
  have hnone : Zjson.ParserProof.ModelFull.bodyVerdict
      [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 = none := by
    decide +kernel
  unfold Zjson.ParserProof.ReferenceFull.BodyVerdictAt
  rw [if_pos (by decide : 4 < 5), hscan]
  simp only [hnone]
  simp

/-- The tape model accepts a raw noncharacter document the reference refuses. -/
theorem model_accepts_raw_noncharacter :
    Zjson.ParserProof.ModelFull.bodyVerdict
        [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = none ∧
    scanCharsEnd (docView [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5) 1 0 =
      .error (.noncharacter 0) :=
  ⟨by decide +kernel, by with_unfolding_all rfl⟩

theorem model_bodyVerdictAt_false_raw_noncharacter :
    ¬ Zjson.ParserProof.ReferenceFull.BodyVerdictAt
        [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5 0 4 := by
  have hscan : scanCharsEnd
      (Zjson.ParserProof.ReferenceFull.docView
        [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5) (0 + 1) 0 =
      .error (.noncharacter 0) := by with_unfolding_all rfl
  have hnone : Zjson.ParserProof.ModelFull.bodyVerdict
      [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = none := by
    decide +kernel
  unfold Zjson.ParserProof.ReferenceFull.BodyVerdictAt
  rw [if_pos (by decide : 4 < 5), hscan]
  simp only [hnone]
  simp

theorem model_bodyVerdictAt_false_lone_continuation :
    ¬ Zjson.ParserProof.ReferenceFull.BodyVerdictAt [0x22, 0x80, 0x22] 3 0 2 := by
  simpa [Zjson.ParserProof.ReferenceFull.bodyRefuteDoc] using
    Zjson.ParserProof.ReferenceFull.bodyRefute_verdict_false

theorem rawOracle_rejects_raw_surrogate :
    rawVerdict [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 = some (.badUTF8, 1) ∧
    RawReject.toLoadsReason .badUTF8 = .badEscape := by
  refine ⟨?_, rfl⟩
  show rawVerdictFrom [0xED, 0xA0, 0x80] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 1)
    (by decide) (by decide)]

example : Zjson.ParserProof.ReferenceFull.BodyVerdictAt [0x22, 0xC3, 0xA9, 0x22] 4 0 3 := by
  apply model_bodyVerdictAt_of_rawSpanOk_accept
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 => omega
  · show rawVerdictFrom [0xC3, 0xA9] 1 = none
    rw [rawVerdictFrom_utf8_ok (b := 0xC3) (rest := [0xA9]) (p := 1)
      (cp := 0xE9) (w := 2) (by decide) (by decide) (by decide)]
    simp

#print axioms rawBodyVerdictAt_of_rawSpanOk
#print axioms rawValidateOracle_verdictContract
#print axioms model_bodyVerdictAt_of_rawSpanOk_accept
#print axioms model_accepts_raw_surrogate
#print axioms model_bodyVerdictAt_false_raw_surrogate
#print axioms model_accepts_raw_noncharacter
#print axioms model_bodyVerdictAt_false_raw_noncharacter
#print axioms model_bodyVerdictAt_false_lone_continuation
#print axioms rawOracle_rejects_raw_surrogate

end Zjson.ParserProof.StringBytes
