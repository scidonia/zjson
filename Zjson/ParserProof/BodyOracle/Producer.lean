/-
# The body-oracle producer and its raw boundary

`RawBodySpan doc n quote close` is the admitted string-body class: a raw-byte
span (`RawSpanOk`) whose raw scan accepts (`rawVerdict doc quote close = none`).
On a raw span the acceptance conjunct is exactly the reference scanner accepting
(`scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .ok (cs, stop)` with
`stop.val = close + 1`), so the class excludes every body the raw decision
refuses: a raw surrogate encoding is `badUTF8`, a raw noncharacter (`U+FFFE`) is
`noncharacter`, invalid UTF-8 is `badUTF8`, a control byte is
`controlCharacter`, and a bad escape is `badEscape`.

`bodyOracle_of_rawBodySpan` produces `ReferenceFull.BodyOracle i s` from one
`RawBodySpan` per string-opening entry, under exactly `BodyOracle`'s binders:
the stage-1 quote-open carry is outside the string and the entry byte is the
opening quote. It is never unconditional; `not_bodyOracle_of_not_bodyVerdictAt`
refutes `BodyOracle` from a single entry whose span direction the reference body
relation does not realize.

The boundary is exhibited on two five-byte documents whose opening entry is a
raw span the raw scan refuses: the raw surrogate `[0x22, 0xED, 0xA0, 0x80, 0x22]`
and the raw noncharacter `[0x22, 0xEF, 0xBF, 0xBE, 0x22]`. Both are `RawSpanOk`
and outside `RawBodySpan`, and neither produces `BodyOracle` for its explicit
`Stage1.entryArray`/`ReferenceFull.cfgCovered` input. The class is inhabited by
the ASCII body `"abc"` and the raw non-ASCII body `"é"` (`[0xC3, 0xA9]`), on
which the producer is instantiated.
-/
import Zjson.ParserProof.StringBytes.RawOracle
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.Stage1.Defs

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.BodyOracle

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.StringBytes

/-- The admitted string-body class: a raw-byte span whose raw scan accepts.

`RawSpanOk` supplies the delimiter scan (`spanAt doc n quote = some close`), the
opening quote, `close < n ≤ doc.length` and the below-`256` byte bound; the
second conjunct is the raw decision accepting the body. On a `RawSpanOk` span
this is exactly the reference scanner accepting with stop `close + 1`
(`rawBodySpan_iff_scanCharsEnd`).

Member bodies therefore lie outside every class the raw scan refuses: a raw
surrogate encoding is `badUTF8`, a raw noncharacter is `noncharacter`, invalid
UTF-8 is `badUTF8`, a control byte is `controlCharacter`, and a bad escape is
`badEscape`. The surrogate and noncharacter documents below are such spans:
`RawSpanOk` holds and the raw verdict refuses, so they are outside this class
and `BodyOracle` cannot be produced on them. -/
def RawBodySpan (doc : List Nat) (n quote close : Nat) : Prop :=
  RawSpanOk doc n quote close ∧ rawVerdict doc quote close = none

/-- The admitted class in the reference scanner's terms: a raw span whose
`scanCharsEnd` accepts the body and stops one past the closing quote. -/
theorem rawBodySpan_iff_scanCharsEnd {doc : List Nat} {n quote close : Nat} :
    RawBodySpan doc n quote close ↔
      RawSpanOk doc n quote close ∧
        ∃ cs stop, scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 =
            .ok (cs, stop) ∧
          stop.val = close + 1 := by
  unfold RawBodySpan
  constructor
  · rintro ⟨hspan, hnone⟩
    exact ⟨hspan, (rawVerdict_accept_iff_scanCharsEnd hspan).mp hnone⟩
  · rintro ⟨hspan, hacc⟩
    exact ⟨hspan, (rawVerdict_accept_iff_scanCharsEnd hspan).mpr hacc⟩

/-- **The producer.** If every string-opening entry has an admitted raw body
span — `RawSpanOk` at `(epAt k, epAt (k+1))` whose `rawVerdict` accepts — then
the model's body hypothesis holds.

The hypothesis is per entry and uses exactly `BodyOracle`'s binders: the stage-1
quote-open carry is outside the string, and the document byte at the entry is
the opening quote. It is never unconditional; `not_bodyOracle_of_not_bodyVerdictAt`
is the complementary refutation. -/
theorem bodyOracle_of_rawBodySpan {i : EntryInput} {s : PhaseState}
    (h : ∀ k, k < i.base.ep.length →
      (Stage1.alignCarry (Stage1.docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
      s.doc.getD (ModelFull.epAt i.base k) 0 = 0x22 →
      RawBodySpan s.doc i.base.n (ModelFull.epAt i.base k) (ModelFull.epAt i.base (k + 1))) :
    ReferenceFull.BodyOracle i s := by
  intro k hk hcarry hquote
  exact model_bodyVerdictAt_of_rawSpanOk_accept (h k hk hcarry hquote).1
    (h k hk hcarry hquote).2

/-- **The boundary, abstract form.** An opening entry whose span direction the
reference body relation does not realize refutes `BodyOracle` outright. -/
theorem not_bodyOracle_of_not_bodyVerdictAt {i : EntryInput} {s : PhaseState} {k : Nat}
    (hk : k < i.base.ep.length)
    (hcarry : (Stage1.alignCarry (Stage1.docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false)
    (hquote : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x22)
    (hverdict : ¬ ReferenceFull.BodyVerdictAt s.doc i.base.n
      (ModelFull.epAt i.base k) (ModelFull.epAt i.base (k + 1))) :
    ¬ ReferenceFull.BodyOracle i s :=
  fun hb => hverdict (hb k hk hcarry hquote)

/-- The raw surrogate document `"\xED\xA0\x80"`. -/
def surrogateDoc : List Nat := [0x22, 0xED, 0xA0, 0x80, 0x22]

/-- The concrete state carrying the surrogate document. -/
def surrogateState : PhaseState :=
  { doc := surrogateDoc, win := surrogateDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The parser input for the surrogate document: the producer entry array at
`n = 5` and the covered policy configuration. -/
def surrogateInput : EntryInput where
  cfg := ReferenceFull.cfgCovered
  base := { n := 5, ep := Stage1.entryArray surrogateDoc 5, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- The surrogate span is an accepted raw span at `(0, 4)`: the delimiter scan
finds the closing quote, and every first-`5` byte is below `256`. -/
theorem rawSpanOk_surrogate : RawSpanOk surrogateDoc 5 0 4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

/-- The raw scan refuses the surrogate body as invalid UTF-8 at index 1 (the
pinned refusal class for an RFC 3629 surrogate). -/
theorem rawVerdict_surrogate : rawVerdict surrogateDoc 0 4 = some (.badUTF8, 1) :=
  rawOracle_rejects_raw_surrogate.1

/-- The surrogate span is outside the admitted class: the raw scan refuses its
body, so the class's acceptance conjunct fails. -/
theorem not_rawBodySpan_surrogate : ¬ RawBodySpan surrogateDoc 5 0 4 := by
  intro h
  have hnone := h.2
  rw [rawVerdict_surrogate] at hnone
  exact absurd hnone (by simp)

/-- **The boundary, concrete.** On the surrogate document the opening entry is a
raw span with a refusing scan, and `BodyOracle` fails. -/
theorem surrogate_not_bodyOracle :
    ¬ ReferenceFull.BodyOracle surrogateInput surrogateState := by
  refine not_bodyOracle_of_not_bodyVerdictAt
    (i := surrogateInput) (s := surrogateState) (k := 0) ?_ ?_ ?_ ?_
  · change 0 < (Stage1.entryArray surrogateDoc 5).length
    rw [Stage1.entryArray_length]
    omega
  · with_unfolding_all decide
  · with_unfolding_all decide
  · have h0 : ModelFull.epAt surrogateInput.base 0 = 0 := by with_unfolding_all rfl
    have h1 : ModelFull.epAt surrogateInput.base 1 = 4 := by with_unfolding_all rfl
    rw [h0, h1]
    exact model_bodyVerdictAt_false_raw_surrogate

/-- The raw noncharacter document `"\xEF\xBF\xBE"` (U+FFFE). -/
def noncharacterDoc : List Nat := [0x22, 0xEF, 0xBF, 0xBE, 0x22]

/-- The concrete state carrying the noncharacter document. -/
def noncharacterState : PhaseState :=
  { doc := noncharacterDoc, win := noncharacterDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The parser input for the noncharacter document: the producer entry array at
`n = 5` and the covered policy configuration. -/
def noncharacterInput : EntryInput where
  cfg := ReferenceFull.cfgCovered
  base := { n := 5, ep := Stage1.entryArray noncharacterDoc 5, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- The noncharacter span is an accepted raw span at `(0, 4)`. -/
theorem rawSpanOk_noncharacter : RawSpanOk noncharacterDoc 5 0 4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

/-- The raw scan refuses the noncharacter body as `noncharacter` at index 1. -/
theorem rawVerdict_noncharacter :
    rawVerdict noncharacterDoc 0 4 = some (.noncharacter, 1) := by
  show rawVerdictFrom [0xEF, 0xBF, 0xBE] 1 = some (.noncharacter, 1)
  rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xBF, 0xBE]) (p := 1)
    (cp := 0xFFFE) (w := 3) (by decide) (by decide) (by decide)]

/-- The noncharacter span is outside the admitted class. -/
theorem not_rawBodySpan_noncharacter : ¬ RawBodySpan noncharacterDoc 5 0 4 := by
  intro h
  have hnone := h.2
  rw [rawVerdict_noncharacter] at hnone
  exact absurd hnone (by simp)

/-- **The boundary, concrete.** On the noncharacter document the opening entry
is a raw span with a refusing scan, and `BodyOracle` fails. -/
theorem noncharacter_not_bodyOracle :
    ¬ ReferenceFull.BodyOracle noncharacterInput noncharacterState := by
  refine not_bodyOracle_of_not_bodyVerdictAt
    (i := noncharacterInput) (s := noncharacterState) (k := 0) ?_ ?_ ?_ ?_
  · change 0 < (Stage1.entryArray noncharacterDoc 5).length
    rw [Stage1.entryArray_length]
    omega
  · with_unfolding_all decide
  · with_unfolding_all decide
  · have h0 : ModelFull.epAt noncharacterInput.base 0 = 0 := by with_unfolding_all rfl
    have h1 : ModelFull.epAt noncharacterInput.base 1 = 4 := by with_unfolding_all rfl
    rw [h0, h1]
    exact model_bodyVerdictAt_false_raw_noncharacter

/-- The raw UTF-8 body `"é"` (`[0xC3, 0xA9]`) is admitted: the span is raw ok and
the raw scan accepts — the extension ASCII `StringBody.SpanOk` cannot cover. -/
theorem rawBodySpan_utf8 : RawBodySpan [0x22, 0xC3, 0xA9, 0x22] 4 0 3 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro j hj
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

def witnessDoc : List Nat := [0x22, 0x61, 0x62, 0x63, 0x22]
def witnessState : PhaseState :=
  { doc := witnessDoc, win := witnessDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }
def witnessInput : EntryInput where
  cfg := ReferenceFull.cfgCovered
  base := { n := 5, ep := Stage1.entryArray witnessDoc 5, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

def utf8Doc : List Nat := [0x22, 0xC3, 0xA9, 0x22]
def utf8State : PhaseState :=
  { doc := utf8Doc, win := utf8Doc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }
def utf8Input : EntryInput where
  cfg := ReferenceFull.cfgCovered
  base := { n := 4, ep := [0, 3], xp := [], nxp := 0, depthLimit := Limits.default.maxDepth }

/-- The ASCII body `"abc"` is admitted. -/
theorem rawBodySpan_abc : RawBodySpan [0x22, 0x61, 0x62, 0x63, 0x22] 5 0 4 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  · show rawVerdictFrom [0x61, 0x62, 0x63] 1 = none
    rw [rawVerdictFrom_ascii 0x61 [0x62, 0x63] 1 (by decide) (by decide) (by decide),
      rawVerdictFrom_ascii 0x62 [0x63] 2 (by decide) (by decide) (by decide),
      rawVerdictFrom_ascii 0x63 [] 3 (by decide) (by decide) (by decide)]
    simp

-- The producer on `"abc"` with the producer entry array.
example : ReferenceFull.BodyOracle witnessInput witnessState := by
  apply bodyOracle_of_rawBodySpan
  intro k hk hcarry hquote
  have h0 : ModelFull.epAt witnessInput.base 0 = 0 := by with_unfolding_all rfl
  have h1 : ModelFull.epAt witnessInput.base 1 = 4 := by with_unfolding_all rfl
  match k with
  | 0 => rw [h0, h1]; exact rawBodySpan_abc
  | 1 => exact absurd hcarry (by with_unfolding_all decide)
  | k + 2 =>
    have hpos : (Stage1.stage1Positions (Stage1.docU8 witnessDoc 5)).length = 2 := by
      with_unfolding_all decide
    have hep : ModelFull.epAt witnessInput.base (k + 2) = 5 := by
      by_cases hlt : k + 2 < witnessInput.base.ep.length
      · rw [ModelFull.epAt_of_lt hlt]
        change (Stage1.entryArray witnessDoc 5).getD (k + 2) 0 = 5
        have hkn : k + 2 < 5 + 8 := by
          have h := hlt
          change k + 2 < (Stage1.entryArray witnessDoc 5).length at h
          rw [Stage1.entryArray_length] at h
          exact h
        exact Stage1.entryArray_sentinel witnessDoc 5 (k + 2) (by omega) hkn
      · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
        rfl
    exact absurd hquote (by rw [hep]; with_unfolding_all decide)

-- The producer on raw `"é"` with `ep = [0, 3]`, `n = 4`.
example : ReferenceFull.BodyOracle utf8Input utf8State := by
  apply bodyOracle_of_rawBodySpan
  intro k hk hcarry hquote
  have h0 : ModelFull.epAt utf8Input.base 0 = 0 := by with_unfolding_all rfl
  have h1 : ModelFull.epAt utf8Input.base 1 = 3 := by with_unfolding_all rfl
  match k with
  | 0 => rw [h0, h1]; exact rawBodySpan_utf8
  | 1 => exact absurd hcarry (by with_unfolding_all decide)
  | k + 2 =>
    have hsmall : k + 2 < 2 := by simpa [utf8Input] using hk
    omega

end Zjson.ParserProof.BodyOracle

#print axioms Zjson.ParserProof.BodyOracle.RawBodySpan
#print axioms Zjson.ParserProof.BodyOracle.rawBodySpan_iff_scanCharsEnd
#print axioms Zjson.ParserProof.BodyOracle.bodyOracle_of_rawBodySpan
#print axioms Zjson.ParserProof.BodyOracle.not_bodyOracle_of_not_bodyVerdictAt
#print axioms Zjson.ParserProof.BodyOracle.surrogateDoc
#print axioms Zjson.ParserProof.BodyOracle.surrogateState
#print axioms Zjson.ParserProof.BodyOracle.surrogateInput
#print axioms Zjson.ParserProof.BodyOracle.rawSpanOk_surrogate
#print axioms Zjson.ParserProof.BodyOracle.rawVerdict_surrogate
#print axioms Zjson.ParserProof.BodyOracle.not_rawBodySpan_surrogate
#print axioms Zjson.ParserProof.BodyOracle.surrogate_not_bodyOracle
#print axioms Zjson.ParserProof.BodyOracle.noncharacterDoc
#print axioms Zjson.ParserProof.BodyOracle.noncharacterState
#print axioms Zjson.ParserProof.BodyOracle.noncharacterInput
#print axioms Zjson.ParserProof.BodyOracle.rawSpanOk_noncharacter
#print axioms Zjson.ParserProof.BodyOracle.rawVerdict_noncharacter
#print axioms Zjson.ParserProof.BodyOracle.not_rawBodySpan_noncharacter
#print axioms Zjson.ParserProof.BodyOracle.noncharacter_not_bodyOracle
#print axioms Zjson.ParserProof.BodyOracle.rawBodySpan_utf8
#print axioms Zjson.ParserProof.BodyOracle.witnessDoc
#print axioms Zjson.ParserProof.BodyOracle.witnessState
#print axioms Zjson.ParserProof.BodyOracle.witnessInput
#print axioms Zjson.ParserProof.BodyOracle.utf8Doc
#print axioms Zjson.ParserProof.BodyOracle.utf8State
#print axioms Zjson.ParserProof.BodyOracle.utf8Input
#print axioms Zjson.ParserProof.BodyOracle.rawBodySpan_abc
