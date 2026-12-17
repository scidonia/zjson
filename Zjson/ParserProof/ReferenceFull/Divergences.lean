/-
# Named divergences on the staged domain

The fuel bound is `ModelFull.machineFuel`; this module defines no local bound.
Non-ASCII string bodies are outside `StringBody.SpanOk` and are not covered.
The body oracle is the named conditional; no full UTF-8 agreement is claimed.
Module note: 17 named rows, no omissions:
`divergence_scalar_literal_overrun`, `divergence_scalar_number_overrun`,
`divergence_empty`, `divergence_whitespace`,
`divergence_badNumber_leading_zero`, `divergence_badNumber_bare_minus`,
`divergence_badNumber_trailing_dot`, `divergence_missing_close_array`,
`divergence_missing_comma_array`, `divergence_missing_comma_object`,
`displaced_badHex`, `displaced_highBadLow`, `divergence_unterminated_body`,
`divergence_truncated_u` (`"\u"`), `accept_string_abc`, `accept_array_one`,
`accept_object_one`. The 129-open document is no longer a divergence: it now
matches the reference's limit rejection (`Refutations.fuel_fixed_129_limit`).
The public outcome is the class; reasons and offsets are diagnostic
(`Parse.lean`'s `Reject` header). Each row below is a diagnostic disagreement
witness: it records the model's outcome and the reference's outcome as concrete
values in the same public class. These rows do not claim reason/offset
agreement; exact diagnostics are not claimed.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ReferenceFull.Refutations

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Further witnesses -/

def docMinus : List Nat := [0x2D]
def docOneDot : List Nat := [0x31, 0x2E]
def docArrGap : List Nat := [0x5B, 0x31, 0x20, 0x32, 0x5D]
def docObjGap : List Nat :=
  [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x20, 0x22, 0x62, 0x22, 0x3A, 0x32, 0x7D]
def docBadHex : List Nat := [0x22, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22]
def docHighBadLow : List Nat :=
  [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22]
def docUnderBad : List Nat := [0x22, 0x5C, 0x71]
def docUnderU : List Nat := [0x22, 0x5C, 0x75, 0x22]
def docAbc : List Nat := [0x22, 0x61, 0x62, 0x63, 0x22]
def docOneArr : List Nat := [0x5B, 0x31, 0x5D]
def docObjOne : List Nat := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]

/-! ## 1. Scalar-run overrun -/

/-- `truex`: model `badLiteral 4`, reference `trailingData 4`. -/
theorem divergence_scalar_literal_overrun :
    (walkFull (refInput [0x74, 0x72, 0x75, 0x65, 0x78] 5)
      (refState [0x74, 0x72, 0x75, 0x65, 0x78])).state.error =
      some ⟨.invalid, .badLiteral, 4⟩ ∧
    parseBytes Limits.default (bytesOf [0x74, 0x72, 0x75, 0x65, 0x78]) =
      .error (.invalid (.trailingData 4)) :=
  truex_errors_differ

/-- `1x`: model `badNumber 1`, reference `trailingData 1`. -/
theorem divergence_scalar_number_overrun :
    (walkFull (refInput [0x31, 0x78] 2) (refState [0x31, 0x78])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    parseBytes Limits.default (bytesOf [0x31, 0x78]) =
      .error (.invalid (.trailingData 1)) :=
  oneX_errors_differ

/-! ## 2. End of input -/

/-- Empty input: model `unexpectedByte 0`, reference `unexpectedEnd 0`. -/
theorem divergence_empty :
    (walkFull (refInput [] 0) (refState [])).state.error =
      some ⟨.invalid, .unexpectedByte, 0⟩ ∧
    parseBytes Limits.default (bytesOf []) =
      .error (.invalid (.unexpectedEnd 0)) :=
  empty_errors_differ

/-- Whitespace only: model `unexpectedByte 2`, reference `unexpectedEnd 2`. -/
theorem divergence_whitespace :
    (walkFull (refInput [0x20, 0x20] 2) (refState [0x20, 0x20])).state.error =
      some ⟨.invalid, .unexpectedByte, 2⟩ ∧
    parseBytes Limits.default (bytesOf [0x20, 0x20]) =
      .error (.invalid (.unexpectedEnd 2)) :=
  whitespace_errors_differ

/-! ## 3. Number offsets -/

/-- `01`: model `badNumber 1`, reference `badNumber 0`. -/
theorem divergence_badNumber_leading_zero :
    (walkFull (refInput [0x30, 0x31] 2) (refState [0x30, 0x31])).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    parseBytes Limits.default (bytesOf [0x30, 0x31]) =
      .error (.invalid (.badNumber 0)) :=
  zeroOne_offsets_differ

/-- `-`: model `badNumber 1`, reference `badNumber 0`. -/
theorem divergence_badNumber_bare_minus :
    (walkFull (refInput docMinus 1) (refState docMinus)).state.error =
      some ⟨.invalid, .badNumber, 1⟩ ∧
    parseBytes Limits.default (bytesOf docMinus) =
      .error (.invalid (.badNumber 0)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-- `1.`: model `badNumber 2`, reference `badNumber 0`. -/
theorem divergence_badNumber_trailing_dot :
    (walkFull (refInput docOneDot 2) (refState docOneDot)).state.error =
      some ⟨.invalid, .badNumber, 2⟩ ∧
    parseBytes Limits.default (bytesOf docOneDot) =
      .error (.invalid (.badNumber 0)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-! ## 4. Missing close -/

/-- `[1`: model `expectedComma 2`, reference `expectedCloseBracket 2`. -/
theorem divergence_missing_close_array :
    (walkFull (refInput [0x5B, 0x31] 2) (refState [0x5B, 0x31])).state.error =
      some ⟨.invalid, .expectedComma, 2⟩ ∧
    parseBytes Limits.default (bytesOf [0x5B, 0x31]) =
      .error (.invalid (.expectedCloseBracket 2)) :=
  arrayClose_errors_differ

/-- `[1 2]`: model `expectedComma 3`, reference `expectedCloseBracket 3`. -/
theorem divergence_missing_comma_array :
    (walkFull (refInput docArrGap 5) (refState docArrGap)).state.error =
      some ⟨.invalid, .expectedComma, 3⟩ ∧
    parseBytes Limits.default (bytesOf docArrGap) =
      .error (.invalid (.expectedCloseBracket 3)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-- `{"a":1 "b":2}`: model `expectedComma 7`, reference `expectedCloseBrace 7`. -/
theorem divergence_missing_comma_object :
    (walkFull (refInput docObjGap 13) (refState docObjGap)).state.error =
      some ⟨.invalid, .expectedComma, 7⟩ ∧
    parseBytes Limits.default (bytesOf docObjGap) =
      .error (.invalid (.expectedCloseBrace 7)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-! ## 5. Displaced body rows -/

/-- `"\uZZZZ"`: model `badEscape 1`, reference `badEscape 3` (`q` vs `q + 2`). -/
theorem displaced_badHex :
    (walkFull (refInput docBadHex 8) (refState docBadHex)).state.error =
      some ⟨.invalid, .badEscape, 1⟩ ∧
    parseBytes Limits.default (bytesOf docBadHex) =
      .error (.invalid (.badEscape 3)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-- `"\uD800\uZZZZ"`: model `unpairedSurrogate 1`, reference `badEscape 9`
(`q` vs `q + 8`). -/
theorem displaced_highBadLow :
    (walkFull (refInput docHighBadLow 14) (refState docHighBadLow)).state.error =
      some ⟨.invalid, .unpairedSurrogate, 1⟩ ∧
    parseBytes Limits.default (bytesOf docHighBadLow) =
      .error (.invalid (.badEscape 9)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-- `"\q`: the close is at the end, and the model reports `unexpectedEnd 0`
without scanning the body, while the reference scan reports the earlier
`badEscape 1`. This is the third displaced row. -/
theorem divergence_unterminated_body :
    (walkFull (refInput docUnderBad 3) (refState docUnderBad)).state.error =
      some ⟨.invalid, .unexpectedEnd, 0⟩ ∧
    parseBytes Limits.default (bytesOf docUnderBad) =
      .error (.invalid (.badEscape 1)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-- `"\u"`: the model names a bad escape at `1`, the reference ends while
reading the missing hex digits and reports `unterminatedString 0` (the public
`unexpectedEnd 0`). This is the truncated-`\u` displaced row. -/
theorem divergence_truncated_u :
    (walkFull (refInput docUnderU 4) (refState docUnderU)).state.error =
      some ⟨.invalid, .badEscape, 1⟩ ∧
    parseBytes Limits.default (bytesOf docUnderU) =
      .error (.invalid (.unterminatedString 0)) := by
  constructor
  · with_unfolding_all rfl
  · with_unfolding_all rfl

/-! ## 6. Fuel exhaustion -/

/-! ## Acceptance witnesses (the domain is not all-divergent) -/

/-- `"abc"`: both sides accept. -/
theorem accept_string_abc :
    (walkFull (refInput docAbc 5) (refState docAbc)).res = .ok ∧
    (walkFull (refInput docAbc 5) (refState docAbc)).state.tape =
      [packedWord TAG_STRING 0 5] ∧
    parseBytes Limits.default (bytesOf docAbc) =
      .ok ⟨bytesOf docAbc, [Token.string ⟨0, 5⟩]⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `[1]`: both sides accept. -/
theorem accept_array_one :
    (walkFull (refInput docOneArr 3) (refState docOneArr)).res = .ok ∧
    parseBytes Limits.default (bytesOf docOneArr) =
      .ok ⟨bytesOf docOneArr,
        [Token.punct Punct.openBracket ⟨0, 1⟩, Token.number ⟨1, 2⟩,
         Token.punct Punct.closeBracket ⟨2, 3⟩]⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

/-- `{"a":1}`: both sides accept. -/
theorem accept_object_one :
    (walkFull (refInput docObjOne 7) (refState docObjOne)).res = .ok ∧
    parseBytes Limits.default (bytesOf docObjOne) =
      .ok ⟨bytesOf docObjOne,
        [Token.punct Punct.openBrace ⟨0, 1⟩, Token.string ⟨1, 4⟩,
         Token.punct Punct.colon ⟨4, 5⟩, Token.number ⟨5, 6⟩,
         Token.punct Punct.closeBrace ⟨6, 7⟩]⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

#print axioms divergence_scalar_literal_overrun
#print axioms divergence_scalar_number_overrun
#print axioms divergence_empty
#print axioms divergence_whitespace
#print axioms divergence_badNumber_leading_zero
#print axioms divergence_badNumber_bare_minus
#print axioms divergence_badNumber_trailing_dot
#print axioms divergence_missing_close_array
#print axioms divergence_missing_comma_array
#print axioms divergence_missing_comma_object
#print axioms displaced_badHex
#print axioms displaced_highBadLow
#print axioms divergence_unterminated_body
#print axioms divergence_truncated_u
#print axioms accept_string_abc
#print axioms accept_array_one
#print axioms accept_object_one

end Zjson.ParserProof.ReferenceFull
