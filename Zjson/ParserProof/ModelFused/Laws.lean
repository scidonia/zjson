/-
# L2 target aliases

The fused parser's soundness, completeness, refusal, limit and reference laws.
This file instantiates the shared leaf and core contracts once, declares the 19
target aliases whose names are not already declared by a slice, and re-exports
the 10 targets proved in their slice modules.

The kernel evidence is the `#print axioms` block at the end; every target must
depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/
import Zjson.ParserProof.ModelFused.Statements
import Zjson.ParserProof.ModelFused.LeafContracts
import Zjson.ParserProof.ModelFused.CoreContracts
import Zjson.ParserProof.ModelFused.Utf8Laws
import Zjson.ParserProof.ModelFused.Utf8Bridge
import Zjson.ParserProof.ModelFused.NumberLaws
import Zjson.ParserProof.ModelFused.StringLaws
import Zjson.ParserProof.ModelFused.BoundsLaws
import Zjson.ParserProof.ModelFused.DecodeLaws
import Zjson.ParserProof.ModelFused.FuelLaws
import Zjson.ParserProof.ModelFused.SoundLaws
import Zjson.ParserProof.ModelFused.CompleteLaws
import Zjson.ParserProof.ModelFused.SiteLaws
import Zjson.ParserProof.ModelFused.ExactLaws
import Zjson.ParserProof.ModelFused.TinyLaws
import Zjson.ParserProof.ModelFused.DepthLaws
import Zjson.ParserProof.ModelFused.ReferenceLaws

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Leaf bundles -/

/-- The three soundness leaves, instantiated at the document. -/
theorem leavesSound (bs : Bytes) : LeavesSound bs :=
  ⟨literalSound_holds bs, numberSound_holds bs, stringSound_holds bs⟩

/-- The three completeness leaves, instantiated at the document. -/
theorem leavesComplete (bs : Bytes) : LeavesComplete bs :=
  ⟨literalComplete_holds bs, numberComplete_holds bs, stringComplete_holds bs⟩

/-! ## Core contracts -/

theorem fusedSound : FusedSound :=
  fun bs => fusedParse_sound_leaves bs (leavesSound bs)

theorem fusedComplete : FusedComplete :=
  fun bs _v htext hdepth =>
    fusedParse_complete_leaves (bs := bs) (leavesComplete bs) htext hdepth

theorem fusedText : FusedText :=
  fun bs v htext =>
    fusedParse_text_of_leaves (bs := bs) (v := v) (leavesComplete bs) htext

theorem referenceBounds : ReferenceBounds :=
  fun bs v h =>
    ⟨validDocument_depth_le_holds bs v h, validDocument_tokenCount_le_holds bs v h⟩

theorem decodeIff : DecodeIff :=
  decode_iff_validDocument_of_bounds referenceBounds

theorem strictUtf8Iff : StrictUtf8Iff := strictUtf8_iff_holds

theorem fusedExact : ExactSound := exactForm_sound_of fusedComplete

theorem fusedTiny : TinySound := tiny_sound_of fusedComplete

theorem fuelAdequate : fuel_adequate := fuel_adequate_holds

/-! ## The 29 targets -/

theorem utf8Step_spec_holds : utf8Step_spec := utf8Step_spec_fixed

theorem decodeBody_spec_holds : decodeBody_spec := decodeBody_spec_fixed

theorem parse_sound_holds : parse_sound := fusedSound

theorem parse_complete_holds : parse_complete := fusedComplete

theorem parse_invalid_no_text_holds : parse_invalid_no_text :=
  parse_invalid_no_text_of fusedText

theorem parse_depth_sound_holds : parse_depth_sound :=
  parse_depth_sound_of fusedComplete

theorem parse_utf8_precedence_holds : parse_utf8_precedence :=
  parse_utf8_precedence_of strictUtf8Iff

theorem exactForm_sound_holds : exactForm_sound := fusedExact

theorem tiny_sound_holds : tiny_sound := fusedTiny

theorem entry_bom_holds : entry_bom := entry_bom_of

theorem entry_eq_fused_holds : entry_eq_fused :=
  entry_eq_fused_of fusedExact fusedTiny

theorem entry_range_holds : entry_range :=
  entry_range_of fuelAdequate

theorem depth_boundary_holds : depth_boundary :=
  depth_boundary_of fusedComplete

theorem decode_iff_validDocument_holds : decode_iff_validDocument := decodeIff

theorem fused_vs_reference_holds : fused_vs_reference :=
  fused_vs_reference_of fusedSound fusedComplete decodeIff

theorem entry_vs_reference_holds : entry_vs_reference :=
  entry_vs_reference_of fusedSound fusedComplete decodeIff fusedExact fusedTiny

theorem entry_not_ok_iff_holds : entry_not_ok_iff :=
  entry_not_ok_iff_of fusedSound fusedComplete decodeIff fusedExact fusedTiny

theorem deep_text_depth_holds : deep_text_depth :=
  deep_text_depth_of fusedSound fusedText decodeIff

/-- The 29th target: the full refusal classification.  The whole-document UTF-8
check is the only source of `badUtf8` and overrides every parse refusal; every
other reason carries an in-document offset at which that reason's own site
condition holds. -/
theorem refusal_classification_holds : refusal_classification :=
  refusal_classification_of strictUtf8Iff

/-- The 29th target's observable-pair classification, as the corollary of the full
one. -/
theorem refusal_classification_observable_holds : refusal_classification_observable := by
  refine ⟨?_, refusal_classification_holds.2.1, refusal_classification_holds.2.2⟩
  intro bs r h
  obtain ⟨h1, h2, h3, h4, h5, _, _, _, _, _, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs r h
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Per-reason sites -/

/-- A literal refusal keeps a matching literal prefix and its breaking byte. -/
theorem badLiteralSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.badLiteral, off⟩) : BadLiteralSite bs off := by
  obtain ⟨_, _, _, _, _, _, _, hlit, _, _, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.badLiteral, off⟩ h
  exact hlit rfl

/-- A number refusal names the document's end, a byte that is not a digit, or the
digit that follows the lexeme's leading zero. -/
theorem badNumberSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.badNumber, off⟩) : BadNumberSite bs off := by
  obtain ⟨_, _, _, _, _, _, _, _, hnum, _, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.badNumber, off⟩ h
  exact hnum rfl

/-- An escape refusal names a backslash and the escape it could not read. -/
theorem badEscapeSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.badEscape, off⟩) : BadEscapeSite bs off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hesc, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.badEscape, off⟩ h
  exact hesc rfl

/-- A noncharacter refusal names the body window or the escaped code point. -/
theorem noncharSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.noncharacter, off⟩) : NoncharSite bs off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnc, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.noncharacter, off⟩ h
  exact hnc rfl

/-- An unpaired-surrogate refusal names the lone or unmatched unit. -/
theorem surrogateSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.unpairedSurrogate, off⟩) : SurrogateSite bs off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsur, _⟩ :=
    refusal_classification_holds.1 bs ⟨.unpairedSurrogate, off⟩ h
  exact hsur rfl

/-- A control-character refusal names the byte below `0x20`. -/
theorem controlCharSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.controlCharacter, off⟩) :
    ∃ b : UInt8, bs[off]? = some b ∧ b < 0x20 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hctl, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.controlCharacter, off⟩ h
  exact hctl rfl

/-- An unexpected-byte refusal names a non-quote byte (or the document's end). -/
theorem unexpectedByteSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.unexpectedByte, off⟩) :
    bs[off]? = none ∨ ∃ b : UInt8, bs[off]? = some b ∧ b ≠ 0x22 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hub⟩ :=
    refusal_classification_holds.1 bs ⟨.unexpectedByte, off⟩ h
  exact hub rfl

/-- A missing-colon refusal names a byte that is not a colon. -/
theorem expectedColonSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.expectedColon, off⟩) : bs[off]? ≠ some 0x3A := by
  obtain ⟨_, _, _, _, _, hcol, _, _, _, _, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.expectedColon, off⟩ h
  exact hcol rfl

/-- A missing-comma refusal names a byte that is not a comma. -/
theorem expectedCommaSite_of_refusal (bs : Bytes) (off : Nat)
    (h : fusedParse bs = .invalid ⟨.expectedComma, off⟩) : bs[off]? ≠ some 0x2C := by
  obtain ⟨_, _, _, _, _, _, hcom, _, _, _, _, _, _, _⟩ :=
    refusal_classification_holds.1 bs ⟨.expectedComma, off⟩ h
  exact hcom rfl

/-! ## Concrete witnesses -/

/-- `tr` ends inside the literal `true`: the literal site's absent-byte arm. -/
theorem siteWitnessLiteralMid :
    fusedParse (ByteString.literal [0x74, 0x72]) = .invalid ⟨.badLiteral, 2⟩ := by
  decide +kernel

theorem siteWitnessLiteralMid_site :
    BadLiteralSite (ByteString.literal [0x74, 0x72]) 2 :=
  badLiteralSite_of_refusal _ 2 siteWitnessLiteralMid

/-- `01` is refused at the digit after the lexeme's leading zero. -/
theorem siteWitnessPositiveLeadingZero :
    fusedParse (ByteString.literal [0x30, 0x31]) = .invalid ⟨.badNumber, 1⟩ := by
  decide +kernel

theorem siteWitnessPositiveLeadingZero_site :
    BadNumberSite (ByteString.literal [0x30, 0x31]) 1 :=
  badNumberSite_of_refusal _ 1 siteWitnessPositiveLeadingZero

/-- `"\q"` is a failed short escape at its backslash. -/
theorem siteWitnessBadEscapeShort :
    fusedParse (ByteString.literal [0x22, 0x5C, 0x71, 0x22]) =
      .invalid ⟨.badEscape, 1⟩ := by
  decide +kernel

theorem siteWitnessBadEscapeShort_site :
    BadEscapeSite (ByteString.literal [0x22, 0x5C, 0x71, 0x22]) 1 :=
  badEscapeSite_of_refusal _ 1 siteWitnessBadEscapeShort

/-- `"\uZZZZ"` is a `\u` escape whose hex run contains a non-hex digit. -/
theorem siteWitnessBadEscapeHex :
    fusedParse (ByteString.literal [0x22, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22]) =
      .invalid ⟨.badEscape, 1⟩ := by
  decide +kernel

theorem siteWitnessBadEscapeHex_site :
    BadEscapeSite (ByteString.literal [0x22, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22]) 1 :=
  badEscapeSite_of_refusal _ 1 siteWitnessBadEscapeHex

/-- A raw `0x01` in a string is a control-character refusal at its byte. -/
theorem siteWitnessControl :
    fusedParse (ByteString.literal [0x22, 0x01, 0x22]) =
      .invalid ⟨.controlCharacter, 1⟩ := by
  decide +kernel

theorem siteWitnessControl_site :
    ∃ b : UInt8, (ByteString.literal [0x22, 0x01, 0x22])[1]? = some b ∧ b < 0x20 :=
  controlCharSite_of_refusal _ 1 siteWitnessControl

/-- A raw U+FDD0 in a string is a noncharacter refused at its first byte. -/
theorem siteWitnessRawNonchar :
    fusedParse (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) =
      .invalid ⟨.noncharacter, 1⟩ := by
  decide +kernel

theorem siteWitnessRawNonchar_site :
    NoncharSite (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 :=
  noncharSite_of_refusal _ 1 siteWitnessRawNonchar

/-- `"\uFDD0"` is an escaped noncharacter refused at its backslash. -/
theorem siteWitnessEscapedNonchar :
    fusedParse (ByteString.literal [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22]) =
      .invalid ⟨.noncharacter, 1⟩ := by
  decide +kernel

theorem siteWitnessEscapedNonchar_site :
    NoncharSite (ByteString.literal [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22]) 1 :=
  noncharSite_of_refusal _ 1 siteWitnessEscapedNonchar

/-- A lone low surrogate `"\uDC00"` is an unpaired-surrogate refusal. -/
theorem siteWitnessLoneLow :
    fusedParse (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30, 0x22]) =
      .invalid ⟨.unpairedSurrogate, 1⟩ := by
  decide +kernel

theorem siteWitnessLoneLow_site :
    SurrogateSite (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30, 0x22]) 1 :=
  surrogateSite_of_refusal _ 1 siteWitnessLoneLow

/-- `"\uD800"` ends after its high surrogate: no low escape follows the quote. -/
theorem siteWitnessHighNoLow :
    fusedParse (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) =
      .invalid ⟨.unpairedSurrogate, 1⟩ := by
  decide +kernel

theorem siteWitnessHighNoLow_site :
    SurrogateSite (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) 1 :=
  surrogateSite_of_refusal _ 1 siteWitnessHighNoLow

/-- `"\uD800\uZ"` has a low escape whose hex run is not hex. -/
theorem siteWitnessLowNotHex :
    fusedParse
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x22]) =
      .invalid ⟨.unpairedSurrogate, 1⟩ := by
  decide +kernel

theorem siteWitnessLowNotHex_site :
    SurrogateSite
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x5A, 0x22]) 1 :=
  surrogateSite_of_refusal _ 1 siteWitnessLowNotHex

/-- `{"a" 1}` misses the colon after its key. -/
theorem siteWitnessNoColon :
    fusedParse (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x31, 0x7D]) =
      .invalid ⟨.expectedColon, 4⟩ := by
  decide +kernel

theorem siteWitnessNoColon_site :
    (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x31, 0x7D])[4]? ≠ some 0x3A :=
  expectedColonSite_of_refusal _ 4 siteWitnessNoColon

/-- `[1 2]` misses the comma between its elements. -/
theorem siteWitnessNoComma :
    fusedParse (ByteString.literal [0x5B, 0x31, 0x20, 0x32, 0x5D]) =
      .invalid ⟨.expectedComma, 3⟩ := by
  decide +kernel

theorem siteWitnessNoComma_site :
    (ByteString.literal [0x5B, 0x31, 0x20, 0x32, 0x5D])[3]? ≠ some 0x2C :=
  expectedCommaSite_of_refusal _ 3 siteWitnessNoComma

/-- A lone `]` is an unexpected byte at the document's start. -/
theorem siteWitnessUnexpectedByte :
    fusedParse (ByteString.literal [0x5D]) = .invalid ⟨.unexpectedByte, 0⟩ := by
  decide +kernel

theorem siteWitnessUnexpectedByte_site :
    (ByteString.literal [0x5D])[0]? = none ∨
      ∃ b : UInt8, (ByteString.literal [0x5D])[0]? = some b ∧ b ≠ 0x22 :=
  unexpectedByteSite_of_refusal _ 0 siteWitnessUnexpectedByte

/-- `truX` breaks the literal `true` at its fourth byte: the mismatch arm. -/
theorem siteWitnessLiteralMismatch :
    fusedParse (ByteString.literal [0x74, 0x72, 0x75, 0x58]) =
      .invalid ⟨.badLiteral, 3⟩ := by
  decide +kernel

theorem siteWitnessLiteralMismatch_site :
    BadLiteralSite (ByteString.literal [0x74, 0x72, 0x75, 0x58]) 3 :=
  badLiteralSite_of_refusal _ 3 siteWitnessLiteralMismatch

/-- `trueX` matches the whole word, but `X` is not a token-run end. -/
theorem siteWitnessLiteralRunEnd :
    fusedParse (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x58]) =
      .invalid ⟨.badLiteral, 4⟩ := by
  decide +kernel

theorem siteWitnessLiteralRunEnd_site :
    BadLiteralSite (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x58]) 4 :=
  badLiteralSite_of_refusal _ 4 siteWitnessLiteralRunEnd

/-- `-01` is refused at the digit after the lexeme's leading zero. -/
theorem siteWitnessNegativeLeadingZero :
    fusedParse (ByteString.literal [0x2D, 0x30, 0x31]) =
      .invalid ⟨.badNumber, 2⟩ := by
  decide +kernel

theorem siteWitnessNegativeLeadingZero_site :
    BadNumberSite (ByteString.literal [0x2D, 0x30, 0x31]) 2 :=
  badNumberSite_of_refusal _ 2 siteWitnessNegativeLeadingZero

/-- `"\uD800\u0041"` has a low escape, but its unit is not a low surrogate. -/
theorem siteWitnessLowNotLowSurrogate :
    fusedParse
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x30,
          0x30, 0x34, 0x31, 0x22]) =
      .invalid ⟨.unpairedSurrogate, 1⟩ := by
  decide +kernel

theorem siteWitnessLowNotLowSurrogate_site :
    SurrogateSite
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x30,
          0x30, 0x34, 0x31, 0x22]) 1 :=
  surrogateSite_of_refusal _ 1 siteWitnessLowNotLowSurrogate

/-- The surrogate pair `"\uD83F\uDFFE"` is the noncharacter U+1FFFE. -/
theorem siteWitnessPairNonchar :
    fusedParse
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x46, 0x5C, 0x75, 0x44,
          0x46, 0x46, 0x45, 0x22]) =
      .invalid ⟨.noncharacter, 1⟩ := by
  decide +kernel

theorem siteWitnessPairNonchar_site :
    NoncharSite
        (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x46, 0x5C, 0x75, 0x44,
          0x46, 0x46, 0x45, 0x22]) 1 :=
  noncharSite_of_refusal _ 1 siteWitnessPairNonchar

/-- The empty document has no value byte: the absent arm. -/
theorem siteWitnessEmpty :
    fusedParse (ByteString.literal []) = .invalid ⟨.unexpectedByte, 0⟩ := by
  decide +kernel

theorem siteWitnessEmpty_site :
    (ByteString.literal [])[0]? = none ∨
      ∃ b : UInt8, (ByteString.literal [])[0]? = some b ∧ b ≠ 0x22 :=
  unexpectedByteSite_of_refusal _ 0 siteWitnessEmpty

/-- `1.` ends inside a fraction: the absent-byte number arm. -/
theorem siteWitnessNumberAbsent :
    fusedParse (ByteString.literal [0x31, 0x2E]) = .invalid ⟨.badNumber, 2⟩ := by
  decide +kernel

theorem siteWitnessNumberAbsent_site :
    BadNumberSite (ByteString.literal [0x31, 0x2E]) 2 :=
  badNumberSite_of_refusal _ 2 siteWitnessNumberAbsent

/-- `1x` ends its digit run at a non-digit byte: the non-digit arm. -/
theorem siteWitnessNumberNonDigit :
    fusedParse (ByteString.literal [0x31, 0x78]) = .invalid ⟨.badNumber, 1⟩ := by
  decide +kernel

theorem siteWitnessNumberNonDigit_site :
    BadNumberSite (ByteString.literal [0x31, 0x78]) 1 :=
  badNumberSite_of_refusal _ 1 siteWitnessNumberNonDigit

end Zjson.ParserProof.ModelFused

#print axioms Zjson.ParserProof.ModelFused.utf8Step_spec_holds
#print axioms Zjson.ParserProof.ModelFused.strictUtf8_iff_holds
#print axioms Zjson.ParserProof.ModelFused.decodeBody_spec_holds
#print axioms Zjson.ParserProof.ModelFused.bodyNonchar_spec_holds
#print axioms Zjson.ParserProof.ModelFused.decodeEscaped_spec_holds
#print axioms Zjson.ParserProof.ModelFused.parse_sound_holds
#print axioms Zjson.ParserProof.ModelFused.parse_complete_holds
#print axioms Zjson.ParserProof.ModelFused.parse_invalid_no_text_holds
#print axioms Zjson.ParserProof.ModelFused.parse_depth_sound_holds
#print axioms Zjson.ParserProof.ModelFused.parse_refusal_offset_bound_holds
#print axioms Zjson.ParserProof.ModelFused.parse_depth_offset_site_holds
#print axioms Zjson.ParserProof.ModelFused.parse_unexpected_end_site_holds
#print axioms Zjson.ParserProof.ModelFused.parse_utf8_precedence_holds
#print axioms Zjson.ParserProof.ModelFused.exactForm_sound_holds
#print axioms Zjson.ParserProof.ModelFused.tiny_sound_holds
#print axioms Zjson.ParserProof.ModelFused.entry_bom_holds
#print axioms Zjson.ParserProof.ModelFused.entry_eq_fused_holds
#print axioms Zjson.ParserProof.ModelFused.entry_range_holds
#print axioms Zjson.ParserProof.ModelFused.fuel_adequate_holds
#print axioms Zjson.ParserProof.ModelFused.fused_range_holds
#print axioms Zjson.ParserProof.ModelFused.depth_boundary_holds
#print axioms Zjson.ParserProof.ModelFused.decode_iff_validDocument_holds
#print axioms Zjson.ParserProof.ModelFused.fused_vs_reference_holds
#print axioms Zjson.ParserProof.ModelFused.entry_vs_reference_holds
#print axioms Zjson.ParserProof.ModelFused.entry_not_ok_iff_holds
#print axioms Zjson.ParserProof.ModelFused.deep_text_depth_holds
#print axioms Zjson.ParserProof.ModelFused.validDocument_depth_le_holds
#print axioms Zjson.ParserProof.ModelFused.validDocument_tokenCount_le_holds
#print axioms Zjson.ParserProof.ModelFused.refusal_classification_holds
#print axioms Zjson.ParserProof.ModelFused.refusal_classification_observable_holds
#print axioms Zjson.ParserProof.ModelFused.badLiteralSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.badNumberSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.badEscapeSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.noncharSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.surrogateSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.controlCharSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.unexpectedByteSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.expectedColonSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.expectedCommaSite_of_refusal
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralMid
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralMid_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessPositiveLeadingZero
#print axioms Zjson.ParserProof.ModelFused.siteWitnessPositiveLeadingZero_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessBadEscapeShort
#print axioms Zjson.ParserProof.ModelFused.siteWitnessBadEscapeShort_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessBadEscapeHex
#print axioms Zjson.ParserProof.ModelFused.siteWitnessBadEscapeHex_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessControl
#print axioms Zjson.ParserProof.ModelFused.siteWitnessControl_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessRawNonchar
#print axioms Zjson.ParserProof.ModelFused.siteWitnessRawNonchar_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessEscapedNonchar
#print axioms Zjson.ParserProof.ModelFused.siteWitnessEscapedNonchar_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLoneLow
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLoneLow_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessHighNoLow
#print axioms Zjson.ParserProof.ModelFused.siteWitnessHighNoLow_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLowNotHex
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLowNotHex_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNoColon
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNoColon_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNoComma
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNoComma_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessUnexpectedByte
#print axioms Zjson.ParserProof.ModelFused.siteWitnessUnexpectedByte_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralMismatch
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralMismatch_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralRunEnd
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLiteralRunEnd_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNegativeLeadingZero
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNegativeLeadingZero_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLowNotLowSurrogate
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLowNotLowSurrogate_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessPairNonchar
#print axioms Zjson.ParserProof.ModelFused.siteWitnessPairNonchar_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessEmpty
#print axioms Zjson.ParserProof.ModelFused.siteWitnessEmpty_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNumberAbsent
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNumberAbsent_site
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNumberNonDigit
#print axioms Zjson.ParserProof.ModelFused.siteWitnessNumberNonDigit_site
