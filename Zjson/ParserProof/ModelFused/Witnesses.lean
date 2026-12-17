/-
# Non-triviality witnesses

The closed witnesses listed for L1-01…L1-14, plus the concrete instances that
show each statement's hypothesis is satisfiable.  The trailing block records the
`#print axioms` line of every named witness; the accepted answer is a subset of
`propext`, `Classical.choice`, `Quot.sound`.
-/
import Zjson.ParserProof.ModelFused.Entry
import Zjson.JsonCodec.Decode

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString
open Zjson.ParserProof.StringBytes

/-- The value of a successful `Step (Parsed src)`, for computable witnesses. -/
def Step.doneValue? {src : Nat} : Step (Parsed src) → Option Value
  | .done p => some p.value
  | _ => none

/-- The cursor after a successful `Step (Parsed src)`. -/
def Step.doneNext? {src : Nat} : Step (Parsed src) → Option Nat
  | .done p => some p.next
  | _ => none

/-- The code points of a successful string decode. -/
def Step.listValue? : Step (List Nat) → Option (List Nat)
  | .done cs => some cs
  | _ => none

/-! ## L1-01 — vocabulary types -/

theorem w01_reason_ne : RefusalReason.byteOrderMark ≠ RefusalReason.noncharacter := by
  decide +kernel

theorem w01_status_ok : (Outcome.ok .null).statusCode = 0 := rfl

/-! ## L1-02 — ABI projections -/

theorem w02_reject_nc : RefusalReason.noncharacter.rejectCode = 9 := rfl

theorem w02_reject_bom : RefusalReason.byteOrderMark.rejectCode = 16 := rfl

theorem w02_status_depth : (Outcome.depthExceeded 0).statusCode = 3 := rfl

theorem w02_value_build : (Outcome.buildFailed .null).value? = none := rfl

/-! ## L1-03 — constants and budget -/

theorem w03_max : maxDepth = 1024 := rfl

theorem w03_tiny : tinyBound = 64 := rfl

theorem w03_fuel : docFuel (ByteString.empty) = 2 := by
  decide +kernel

/-! ## L1-04 — run-end table and one UTF-8 step -/

theorem w04_runend_quote : isRunEnd 0x22 = true := by
  decide +kernel

theorem w04_runend_high : isRunEnd 0x80 = false := by
  decide +kernel

theorem w04_utf8_three :
    utf8Step (ByteString.literal [0xEF, 0xB7, 0x90]) 0 3 = some (0xFDD0, 3) := by
  decide +kernel

theorem w04_utf8_short : utf8Step (ByteString.literal [0xC3]) 0 1 = none := by
  decide +kernel

/-! ## L1-05 — close scan and whole-document UTF-8 -/

theorem w05_close :
    findClose (ByteString.literal [0x22, 0x61, 0x5C, 0x22, 0x62, 0x22]) 0 = some 5 := by
  decide +kernel

theorem w05_no_close : findClose (ByteString.literal [0x22, 0x61]) 0 = none := by
  decide +kernel

theorem w05_utf8_ok : strictUtf8 (ByteString.literal [0xC3, 0xA9]) = true := by
  decide +kernel

theorem w05_utf8_bad : strictUtf8 (ByteString.literal [0xFF]) = false := by
  decide +kernel

/-! ## L1-06 — body decode and policy scan -/

theorem w06_decode_body :
    decodeBody (ByteString.literal [0x22, 0x61, 0x22]) 1 2 = some [0x61] := by
  decide +kernel

theorem w06_body_nc :
    bodyNonchar (ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]) 1 4 = some 1 := by
  decide +kernel

theorem w06_body_none :
    bodyNonchar (ByteString.literal [0x22, 0x61, 0x22]) 1 2 = none := by
  decide +kernel

/-! ## L1-07 — number leaf -/

theorem w07_leading_zero :
    numberAt (ByteString.literal [0x30, 0x31]) 0 = .bad ⟨.badNumber, 1⟩ := rfl

theorem w07_frac_missing :
    numberAt (ByteString.literal [0x31, 0x2E]) 0 = .bad ⟨.badNumber, 2⟩ := by
  decide +kernel

theorem w07_minus_end :
    numberAt (ByteString.literal [0x2D]) 0 = .bad ⟨.badNumber, 1⟩ := rfl

theorem w07_exp_ok :
    (numberAt (ByteString.literal [0x31, 0x65, 0x32]) 0).doneValue? =
        some (.number (ByteString.literal [0x31, 0x65, 0x32])) ∧
      (numberAt (ByteString.literal [0x31, 0x65, 0x32]) 0).doneNext? = some 3 := by
  decide +kernel

/-! ## L1-08 — string leaf -/

theorem w08_simple :
    (stringAt (ByteString.literal [0x22, 0x61, 0x22]) 0).doneValue? =
        some (.string [0x61]) ∧
      (stringAt (ByteString.literal [0x22, 0x61, 0x22]) 0).doneNext? = some 3 := by
  decide +kernel

theorem w08_bad_escape :
    stringAt (ByteString.literal [0x22, 0x5C, 0x71, 0x22]) 0 =
      .bad ⟨.badEscape, 1⟩ := by
  decide +kernel

theorem w08_unpaired :
    stringAt (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) 0 =
      .bad ⟨.unpairedSurrogate, 1⟩ := by
  decide +kernel

theorem w08_noncharacter_escape :
    stringAt (ByteString.literal [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22]) 0 =
      .bad ⟨.noncharacter, 1⟩ := by
  decide +kernel

theorem w08_bad_utf8 :
    stringAt (ByteString.literal [0x22, 0xC3, 0x22]) 0 = .bad ⟨.badUtf8, 3⟩ := by
  decide +kernel

theorem w08_raw_noncharacter :
    stringAt (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 0 =
      .bad ⟨.noncharacter, 1⟩ := by
  decide +kernel

theorem w08_control_escape :
    (stringAt (ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x30, 0x31, 0x22]) 0).doneValue? =
        some (.string [1]) ∧
      (stringAt (ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x30, 0x31, 0x22]) 0).doneNext? =
        some 8 := by
  decide +kernel

/-! ## L1-09 — exact-form pre-scan -/

theorem w09_empty_array :
    exactForm (ByteString.literal [0x20, 0x5B, 0x5D, 0x20]) = some (.array []) := by
  decide +kernel

theorem w09_true :
    exactForm (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = some (.bool true) := by
  decide +kernel

theorem w09_spaced_array :
    exactForm (ByteString.literal [0x20, 0x5B, 0x20, 0x5D, 0x20]) = none := by
  decide +kernel

theorem w09_too_long :
    exactForm (ByteString.literal (List.replicate 74 0x20 ++ [0x74, 0x72, 0x75, 0x65])) =
      none := by
  decide +kernel

/-! ## L1-10 — tiny model -/

theorem w10_empty :
    tinyAccept (ByteString.literal [0x5B, 0x5D]) = some (.array []) := by
  decide +kernel

theorem w10_pair :
    tinyAccept (ByteString.literal [0x5B, 0x31, 0x2C, 0x32, 0x5D]) =
      some (.array [.number (ByteString.literal [0x31]),
        .number (ByteString.literal [0x32])]) := by
  decide +kernel

theorem w10_big_exp :
    tinyAccept (ByteString.literal [0x31, 0x65, 0x34, 0x30, 0x30]) = none := by
  decide +kernel

theorem w10_escape :
    tinyAccept (ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) = none := by
  decide +kernel

theorem w10_leading_zero :
    tinyAccept (ByteString.literal [0x30, 0x31]) = none := by
  decide +kernel

/-! ## L1-11 — fused value recursion -/

theorem w11_one :
    (parseValue (ByteString.literal [0x5B, 0x31, 0x5D]) 0 0 5).doneValue? =
        some (.array [.number (ByteString.literal [0x31])]) ∧
      (parseValue (ByteString.literal [0x5B, 0x31, 0x5D]) 0 0 5).doneNext? = some 3 := by
  decide +kernel

theorem w11_trailing_comma :
    parseValue (ByteString.literal [0x5B, 0x31, 0x2C, 0x5D]) 0 0 6 =
      .bad ⟨.unexpectedByte, 3⟩ := by
  decide +kernel

theorem w11_no_close :
    parseValue (ByteString.literal [0x5B, 0x31]) 0 0 4 =
      .bad ⟨.expectedComma, 2⟩ := by
  decide +kernel

theorem w11_colon :
    parseValue (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x20, 0x31, 0x7D]) 0 0 10 =
      .bad ⟨.expectedColon, 5⟩ := by
  decide +kernel

/-! ## L1-12 — refusal resolution and fused entry -/

theorem w12_empty :
    fusedParse (ByteString.literal [0x5B, 0x5D]) = .ok (.array []) := by
  decide +kernel

theorem w12_leading_zero :
    fusedParse (ByteString.literal [0x30, 0x31]) = .invalid ⟨.badNumber, 1⟩ := by
  decide +kernel

theorem w12_utf8_override :
    fusedParse (ByteString.literal [0x5B, 0x5D, 0xFF]) =
      .invalid ⟨.badUtf8, 3⟩ := by
  decide +kernel

theorem w12_big_exp :
    fusedParse (ByteString.literal [0x31, 0x65, 0x34, 0x30, 0x30]) =
      .ok (.number (ByteString.literal [0x31, 0x65, 0x34, 0x30, 0x30])) := by
  decide +kernel

/-! ## L1-13 — entry composition -/

theorem w13_bom :
    entry (ByteString.literal [0xEF, 0xBB, 0xBF, 0x5B, 0x5D]) =
      .invalid ⟨.byteOrderMark, 0⟩ := by
  decide +kernel

theorem w13_bom_fused :
    fusedParse (ByteString.literal [0xEF, 0xBB, 0xBF, 0x5B, 0x5D]) =
      .invalid ⟨.unexpectedByte, 0⟩ := by
  decide +kernel

theorem w13_spaced :
    entry (ByteString.literal [0x20, 0x5B, 0x20, 0x5D, 0x20]) = .ok (.array []) := by
  decide +kernel

theorem w13_escape :
    entry (ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) =
      .ok (.string [0x61, 0x0A, 0x62]) := by
  decide +kernel

/-! ## L1-14 — depth boundary documents -/

theorem w14_zero : Value.depth (nestedArray 0) = 1 := rfl

theorem w14_two : Value.depth (nestedArray 2) = 3 := rfl

/-! ## Statement non-vacuity -/

theorem w15_utf8_step :
    utf8Step (ByteString.literal [0xC3, 0xA9]) 0 2 = some (0xE9, 2) := by
  decide +kernel

theorem w15_decode_body :
    decodeBody (ByteString.literal [0x22, 0x61, 0x22]) 1 2 = some [0x61] := by
  decide +kernel

theorem w15_body_nonchar :
    bodyNonchar (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 = some 1 := by
  decide +kernel

theorem w16_decode_escaped :
    (decodeEscaped (ByteString.literal [0x22, 0x61, 0x22]) 0 1 2).listValue? =
      some [0x61] := by
  decide +kernel

theorem w16_strchars :
    StrChars .strict (0x61 +: (0x22 +: ByteString.empty)) [0x61] ByteString.empty := by
  apply StrChars.cons
  · apply StrChar.unescaped
    · exact Utf8Char.one (by decide)
    · decide
    · decide
    · decide
    · decide
  · exact StrChars.nil

theorem w17_accept :
    fusedParse (ByteString.literal [0x5B, 0x31, 0x5D]) =
      .ok (.array [.number (ByteString.literal [0x31])]) := by
  decide +kernel

theorem w18_pair :
    fusedParse (ByteString.literal [0x5B, 0x31, 0x2C, 0x32, 0x5D]) =
      .ok (.array [.number (ByteString.literal [0x31]),
        .number (ByteString.literal [0x32])]) := by
  decide +kernel

theorem w19_invalid :
    fusedParse (ByteString.literal [0x30, 0x31]) = .invalid ⟨.badNumber, 1⟩ := by
  decide +kernel

theorem w20_literal_offset :
    fusedParse (ByteString.literal [0x74, 0x72, 0x75]) =
      .invalid ⟨.badLiteral, 3⟩ := by
  decide +kernel

theorem w20_unterminated :
    fusedParse (ByteString.literal [0x22, 0x61]) = .invalid ⟨.unexpectedEnd, 0⟩ := by
  decide +kernel

theorem w21_utf8_override :
    fusedParse (ByteString.literal [0x5B, 0x5D, 0xFF]) =
      .invalid ⟨.badUtf8, 3⟩ := by
  decide +kernel

theorem w22_exact :
    exactForm (ByteString.literal [0x5B, 0x5D]) = some (.array []) := by
  decide +kernel

theorem w22_tiny :
    tinyAccept (ByteString.literal [0x5B, 0x31, 0x2C, 0x32, 0x5D]) =
      some (.array [.number (ByteString.literal [0x31]),
        .number (ByteString.literal [0x32])]) := by
  decide +kernel

theorem w23_eq_fused :
    entry (ByteString.literal [0x5B, 0x31, 0x5D]) =
      fusedParse (ByteString.literal [0x5B, 0x31, 0x5D]) := by
  decide +kernel

theorem w23_range_build :
    entry (ByteString.literal [0x5B, 0x5D]) ≠ .buildFailed (.array []) := by
  decide +kernel

theorem w23_range_no_memory :
    entry (ByteString.literal [0x5B, 0x5D]) ≠ .noMemory := by
  decide +kernel

theorem w23_range_bad_tape :
    entry (ByteString.literal [0x5B, 0x5D]) ≠ .badTape := by
  decide +kernel

theorem w24_no_bad_tape :
    fusedParse (ByteString.literal [0x5B, 0x5D]) ≠ .badTape := by
  decide +kernel

theorem w24_no_build :
    fusedParse (ByteString.literal [0x5B, 0x5D]) ≠ .buildFailed (.array []) := by
  decide +kernel

theorem w24_no_memory :
    fusedParse (ByteString.literal [0x5B, 0x5D]) ≠ .noMemory := by
  decide +kernel

theorem w25_zero :
    fusedParse (nestedDoc 0) = .ok (.array []) := by
  decide +kernel

theorem w25_one :
    fusedParse (nestedDoc 1) = .ok (.array [.array []]) := by
  decide +kernel

theorem w26_decode_bom :
    Zjson.JsonCodec.decode (ByteString.literal [0xEF, 0xBB, 0xBF]) = none :=
  Zjson.JsonCodec.witness_decode_bom

theorem w26_entry_not_ok :
    ∀ v : Value, entry (ByteString.literal [0x30, 0x31]) ≠ .ok v := by
  intro v h
  have hbad : entry (ByteString.literal [0x30, 0x31]) = .invalid ⟨.badNumber, 1⟩ := by
    decide +kernel
  rw [hbad] at h
  cases h

end Zjson.ParserProof.ModelFused

#print axioms Zjson.ParserProof.ModelFused.w01_reason_ne
#print axioms Zjson.ParserProof.ModelFused.w01_status_ok
#print axioms Zjson.ParserProof.ModelFused.w02_reject_nc
#print axioms Zjson.ParserProof.ModelFused.w02_reject_bom
#print axioms Zjson.ParserProof.ModelFused.w02_status_depth
#print axioms Zjson.ParserProof.ModelFused.w02_value_build
#print axioms Zjson.ParserProof.ModelFused.w03_max
#print axioms Zjson.ParserProof.ModelFused.w03_tiny
#print axioms Zjson.ParserProof.ModelFused.w03_fuel
#print axioms Zjson.ParserProof.ModelFused.w04_runend_quote
#print axioms Zjson.ParserProof.ModelFused.w04_runend_high
#print axioms Zjson.ParserProof.ModelFused.w04_utf8_three
#print axioms Zjson.ParserProof.ModelFused.w04_utf8_short
#print axioms Zjson.ParserProof.ModelFused.w05_close
#print axioms Zjson.ParserProof.ModelFused.w05_no_close
#print axioms Zjson.ParserProof.ModelFused.w05_utf8_ok
#print axioms Zjson.ParserProof.ModelFused.w05_utf8_bad
#print axioms Zjson.ParserProof.ModelFused.w06_decode_body
#print axioms Zjson.ParserProof.ModelFused.w06_body_nc
#print axioms Zjson.ParserProof.ModelFused.w06_body_none
#print axioms Zjson.ParserProof.ModelFused.w07_leading_zero
#print axioms Zjson.ParserProof.ModelFused.w07_frac_missing
#print axioms Zjson.ParserProof.ModelFused.w07_minus_end
#print axioms Zjson.ParserProof.ModelFused.w07_exp_ok
#print axioms Zjson.ParserProof.ModelFused.w08_simple
#print axioms Zjson.ParserProof.ModelFused.w08_bad_escape
#print axioms Zjson.ParserProof.ModelFused.w08_unpaired
#print axioms Zjson.ParserProof.ModelFused.w08_noncharacter_escape
#print axioms Zjson.ParserProof.ModelFused.w08_bad_utf8
#print axioms Zjson.ParserProof.ModelFused.w08_raw_noncharacter
#print axioms Zjson.ParserProof.ModelFused.w08_control_escape
#print axioms Zjson.ParserProof.ModelFused.w09_empty_array
#print axioms Zjson.ParserProof.ModelFused.w09_true
#print axioms Zjson.ParserProof.ModelFused.w09_spaced_array
#print axioms Zjson.ParserProof.ModelFused.w09_too_long
#print axioms Zjson.ParserProof.ModelFused.w10_empty
#print axioms Zjson.ParserProof.ModelFused.w10_pair
#print axioms Zjson.ParserProof.ModelFused.w10_big_exp
#print axioms Zjson.ParserProof.ModelFused.w10_escape
#print axioms Zjson.ParserProof.ModelFused.w10_leading_zero
#print axioms Zjson.ParserProof.ModelFused.w11_one
#print axioms Zjson.ParserProof.ModelFused.w11_trailing_comma
#print axioms Zjson.ParserProof.ModelFused.w11_no_close
#print axioms Zjson.ParserProof.ModelFused.w11_colon
#print axioms Zjson.ParserProof.ModelFused.w12_empty
#print axioms Zjson.ParserProof.ModelFused.w12_leading_zero
#print axioms Zjson.ParserProof.ModelFused.w12_utf8_override
#print axioms Zjson.ParserProof.ModelFused.w12_big_exp
#print axioms Zjson.ParserProof.ModelFused.w13_bom
#print axioms Zjson.ParserProof.ModelFused.w13_bom_fused
#print axioms Zjson.ParserProof.ModelFused.w13_spaced
#print axioms Zjson.ParserProof.ModelFused.w13_escape
#print axioms Zjson.ParserProof.ModelFused.w14_zero
#print axioms Zjson.ParserProof.ModelFused.w14_two
#print axioms Zjson.ParserProof.ModelFused.w15_utf8_step
#print axioms Zjson.ParserProof.ModelFused.w15_decode_body
#print axioms Zjson.ParserProof.ModelFused.w15_body_nonchar
#print axioms Zjson.ParserProof.ModelFused.w16_decode_escaped
#print axioms Zjson.ParserProof.ModelFused.w16_strchars
#print axioms Zjson.ParserProof.ModelFused.w17_accept
#print axioms Zjson.ParserProof.ModelFused.w18_pair
#print axioms Zjson.ParserProof.ModelFused.w19_invalid
#print axioms Zjson.ParserProof.ModelFused.w20_literal_offset
#print axioms Zjson.ParserProof.ModelFused.w20_unterminated
#print axioms Zjson.ParserProof.ModelFused.w21_utf8_override
#print axioms Zjson.ParserProof.ModelFused.w22_exact
#print axioms Zjson.ParserProof.ModelFused.w22_tiny
#print axioms Zjson.ParserProof.ModelFused.w23_eq_fused
#print axioms Zjson.ParserProof.ModelFused.w23_range_build
#print axioms Zjson.ParserProof.ModelFused.w23_range_no_memory
#print axioms Zjson.ParserProof.ModelFused.w23_range_bad_tape
#print axioms Zjson.ParserProof.ModelFused.w24_no_bad_tape
#print axioms Zjson.ParserProof.ModelFused.w24_no_build
#print axioms Zjson.ParserProof.ModelFused.w24_no_memory
#print axioms Zjson.ParserProof.ModelFused.w25_zero
#print axioms Zjson.ParserProof.ModelFused.w25_one
#print axioms Zjson.ParserProof.ModelFused.w26_decode_bom
#print axioms Zjson.ParserProof.ModelFused.w26_entry_not_ok
