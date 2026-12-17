/-
# Semantic string-body validator

This module transcribes the pinned `llzig_validate_body` decision procedure
(`kernel/json/zig/c_helpers.c:143-228`) as a total computable function over the
body byte list, and states the bridge lemmas that connect its escape-byte, hex
and noncharacter tests to the reference scanner's predicates.

The body offsets are document-absolute (the scan starts at `quote + 1`), and the
branch order follows the pinned C: control byte, missing escape byte, simple
escape, `\u` window, hex refusal, high surrogates with their joined-low window,
lone low surrogates, noncharacters, and the ordinary-byte advance. A non-simple,
non-`u` escape byte is a bad escape at the backslash, which is the pinned C's
`b + 6 > len`/`c1 != 'u'` row; the plan's printed definition left that else
branch implicit and could not elaborate.

`wfBody`/`WellFormedEscapes` is placed here because it consumes `hex4Nat`: it
excludes exactly the malformed-`\u` and short joined-low windows where the pinned
validator's reported pair differs from the reference's own pair. Two rows are
encoded explicitly:
* a backslash at the end of the closed body (`0x5C :: []`) is malformed
  (`False`): the C reports badEscape while the reference consumes the closing
  quote as an escaped byte and ends the input (`unexpectedEnd`);
* a high surrogate followed by `\u` and four valid hex digits that are not a
  low surrogate is a well-formed refusal row (`True`): the C and the reference
  both report unpairedSurrogate at the escape; the plan's sketch omitted the
  low-surrogate test before the noncharacter re-check.
The bad-low-hex joined window stays malformed (`False`): the C reports
unpairedSurrogate, the reference reports badEscape.
-/
import Zjson.ParserProof.StringBody.Domains
import Zjson.Externs.Contracts
import Zjson.ParserProof.Core.State

namespace Zjson.ParserProof.StringBody

open LeanLLVM.JSON
open Zjson.ParserProof.Core

/-- The refusal reasons a string body can report, in the pinned C's vocabulary. -/
inductive BodyReject where
  | badEscape
  | unpairedSurrogate
  | controlCharacter
  | noncharacter
deriving Repr, DecidableEq

/-- The load reason a body refusal reports. -/
def BodyReject.toLoadsReason : BodyReject → LoadsReason
  | .badEscape => .badEscape
  | .unpairedSurrogate => .unpairedSurrogate
  | .controlCharacter => .controlCharacter
  | .noncharacter => .noncharacter

/-- The C `reason` code of a body refusal. -/
def BodyReject.toCInt (r : BodyReject) : Nat := r.toLoadsReason.toCInt

/-- One hex digit's value: `0x30..0x39`, `0x41..0x46`, `0x61..0x66`. -/
def hexVal (b : Nat) : Option Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then some (b - 0x30)
  else if 0x41 ≤ b ∧ b ≤ 0x46 then some (b - 0x41 + 10)
  else if 0x61 ≤ b ∧ b ≤ 0x66 then some (b - 0x61 + 10)
  else none

/-- Four hex digits' code unit. -/
def hex4Nat (a b c d : Nat) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some x, some y, some z, some w =>
      some (x * 0x1000 + y * 0x100 + z * 0x10 + w)
  | _, _, _, _ => none

/-- The pinned body validator over the body byte list, with document-absolute
offsets. -/
def bodyVerdictFrom : List Nat → Nat → Option (BodyReject × Nat)
  | [], _ => none
  | b :: rest, pos =>
      if b < 0x20 then some (.controlCharacter, pos)
      else if b = 0x5C then
        match rest with
        | [] => some (.badEscape, pos)
        | e :: rest1 =>
            if isEscByte e then bodyVerdictFrom rest1 (pos + 2)
            else if e = 0x75 then
              match rest1 with
              | h0 :: h1 :: h2 :: h3 :: rest2 =>
                  match hex4Nat h0 h1 h2 h3 with
                  | none => some (.badEscape, pos)
                  | some c =>
                      if 0xD800 ≤ c ∧ c ≤ 0xDBFF then
                        match rest2 with
                        | 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 =>
                            match hex4Nat l0 l1 l2 l3 with
                            | some lo =>
                                if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
                                  let cp := 0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)
                                  if IsNoncharacter cp then some (.noncharacter, pos)
                                  else bodyVerdictFrom rest3 (pos + 12)
                                else some (.unpairedSurrogate, pos)
                            | none => some (.unpairedSurrogate, pos)
                        | _ => some (.unpairedSurrogate, pos)
                      else if 0xDC00 ≤ c ∧ c ≤ 0xDFFF then some (.unpairedSurrogate, pos)
                      else if IsNoncharacter c then some (.noncharacter, pos)
                      else bodyVerdictFrom rest2 (pos + 6)
              | _ => some (.badEscape, pos)
            else some (.badEscape, pos)
      else bodyVerdictFrom rest (pos + 1)

/-- The pinned validator's verdict on a span. -/
def bodyVerdict (doc : List Nat) (quote close : Nat) : Option (BodyReject × Nat) :=
  bodyVerdictFrom (bodyList doc quote close) (quote + 1)

/-- The public refusal pair of a scan error at the opening quote `quote`: the six
rows of `rejectOf` (`Parse.lean:138-144`), with `ended` reported as
`unexpectedEnd` at the quote and every other row's offset made document-absolute
(`quote + 1 + k`). `doc` and `n` are carried so the signature matches the oracle
contract's refusal map. -/
def bodyErr (doc : List Nat) (n : Nat) (e : ScanError) (pos : Nat) :
    LoadsReason × Nat :=
  match e with
  | .ended => (.unexpectedEnd, pos)
  | .badEscape k => (.badEscape, pos + 1 + k)
  | .badUTF8 k => (.badEscape, pos + 1 + k)
  | .controlCharacter k => (.controlCharacter, pos + 1 + k)
  | .unpairedSurrogate k => (.unpairedSurrogate, pos + 1 + k)
  | .noncharacter k => (.noncharacter, pos + 1 + k)

/-- Syntactic escape well-formedness of a body: exactly the malformed-`\u` and
short joined-low windows are excluded, so on this domain the validator's refusal
reason and offset agree with the reference scanner's public pair. -/
def wfBody : List Nat → Prop
  | [] => True
  | b :: rest =>
      if b < 0x20 then True
      else if b = 0x5C then
        match rest with
        | [] => False
        | e :: rest1 =>
            if isEscByte e then wfBody rest1
            else if e = 0x75 then
              match rest1 with
              | h0 :: h1 :: h2 :: h3 :: rest2 =>
                  match hex4Nat h0 h1 h2 h3 with
                  | none => False
                  | some c =>
                      if 0xD800 ≤ c ∧ c ≤ 0xDBFF then
                        match rest2 with
                        | 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 =>
                            match hex4Nat l0 l1 l2 l3 with
                            | some lo =>
                                if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
                                  let cp := 0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)
                                  if IsNoncharacter cp then True else wfBody rest3
                                else True
                            | none => False
                        | 0x5C :: 0x75 :: _ => False
                        | _ => True
                      else if 0xDC00 ≤ c ∧ c ≤ 0xDFFF then True
                      else if IsNoncharacter c then True
                      else wfBody rest2
              | _ => False
            else True
      else wfBody rest

/-- The span's body has no malformed escape window. -/
def WellFormedEscapes (doc : List Nat) (quote close : Nat) : Prop :=
  wfBody (bodyList doc quote close)

/-! ## Bridge lemmas -/

/-- On the ASCII domain the simple-escape test is the reference `EscVal` test. -/
theorem escVal_iff {b : Nat} (hb : b < 0x80) :
    (isEscByte b = true ↔ ∃ c, EscVal (UInt8.ofNat b) = some c) := by
  have hcheck : (List.range 128).all (fun x =>
      decide (isEscByte x = true ↔ EscVal (UInt8.ofNat x) ≠ none)) = true := by
    decide
  have hall : ∀ x ∈ List.range 128,
      (isEscByte x = true ↔ EscVal (UInt8.ofNat x) ≠ none) := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hcheck x hx)
  rw [hall b (List.mem_range.mpr hb)]
  constructor
  · intro hne
    cases hx : EscVal (UInt8.ofNat b) with
    | none => exact absurd hx hne
    | some c => exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩ hnone
    rw [hnone] at hc
    cases hc

/-- A hex-digit value from `hexVal` is below 16. -/
private theorem hexVal_lt {b x : Nat} (h : hexVal b = some x) : x < 16 := by
  unfold hexVal at h
  by_cases h1 : 0x30 ≤ b ∧ b ≤ 0x39
  · rw [if_pos h1] at h
    obtain ⟨h1a, h1b⟩ := h1
    injection h with hx
    omega
  · rw [if_neg h1] at h
    by_cases h2 : 0x41 ≤ b ∧ b ≤ 0x46
    · rw [if_pos h2] at h
      obtain ⟨h2a, h2b⟩ := h2
      injection h with hx
      omega
    · rw [if_neg h2] at h
      by_cases h3 : 0x61 ≤ b ∧ b ≤ 0x66
      · rw [if_pos h3] at h
        obtain ⟨h3a, h3b⟩ := h3
        injection h with hx
        omega
      · rw [if_neg h3] at h
        simp at h

/-- On the ASCII domain the Nat hex-digit test is the reference `HexVal` test. -/
theorem hexVal_iff {b x : Nat} (hb : b < 0x80) :
    hexVal b = some x ↔ HexVal (UInt8.ofNat b) = some x := by
  have hcheck : (List.range 128).all (fun b' =>
      (List.range 16).all (fun x' =>
        decide (hexVal b' = some x' ↔ HexVal (UInt8.ofNat b') = some x'))) = true := by
    decide
  have hall : ∀ b' ∈ List.range 128, ∀ x' ∈ List.range 16,
      (hexVal b' = some x' ↔ HexVal (UInt8.ofNat b') = some x') := by
    intro b' hb' x' hx'
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hcheck b' hb') x' hx')
  by_cases hx : x < 16
  · exact hall b (List.mem_range.mpr hb) x (List.mem_range.mpr hx)
  · constructor
    · intro h
      have := hexVal_lt h
      omega
    · intro h
      have := hexVal_le (b := UInt8.ofNat b) (v := x) h
      omega

/-- On the ASCII domain the Nat hex-digit function equals the reference one. -/
private theorem hexVal_eq {b : Nat} (hb : b < 0x80) :
    hexVal b = HexVal (UInt8.ofNat b) := by
  cases h : hexVal b with
  | none =>
      cases hh : HexVal (UInt8.ofNat b) with
      | none => rfl
      | some x => exact absurd ((hexVal_iff hb).mpr hh) (by rw [h]; simp)
  | some x => exact ((hexVal_iff hb).mp h).symm

/-- On the ASCII domain the Nat four-digit hex value is the reference one. -/
theorem hex4Nat_iff {a b c d n : Nat}
    (h : ∀ x, x ∈ [a, b, c, d] → x < 0x80) :
    hex4Nat a b c d = some n ↔
      Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) = some n := by
  have ha : a < 0x80 := h a (by simp)
  have hb : b < 0x80 := h b (by simp)
  have hc : c < 0x80 := h c (by simp)
  have hd : d < 0x80 := h d (by simp)
  unfold hex4Nat Hex4
  rw [hexVal_eq ha, hexVal_eq hb, hexVal_eq hc, hexVal_eq hd]
  exact Iff.rfl

/-- The noncharacter predicate is the explicit code-point disjunction. -/
theorem isNoncharacter_iff (n : Nat) :
    IsNoncharacter n = true ↔
      (0xFDD0 ≤ n ∧ n ≤ 0xFDEF) ∨ n % 0x10000 = 0xFFFE ∨ n % 0x10000 = 0xFFFF := by
  unfold IsNoncharacter
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- An ASCII byte is an allowed string character. -/
theorem charAllowed_of_ascii {b : UInt8} (hb : b < 0x80) : CharAllowed b.toNat := by
  have h80 : (0x80 : UInt8).toNat = 0x80 := by decide
  have hlt : b.toNat < 0x80 := by
    have h' := (UInt8.lt_iff_toNat_lt (a := b) (b := 0x80)).mp hb
    rw [h80] at h'
    exact h'
  unfold CharAllowed IsScalar
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro hc
    omega
  · have hmod : b.toNat % 0x10000 = b.toNat := Nat.mod_eq_of_lt (by omega)
    have e1 : decide (0xFDD0 ≤ b.toNat) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    have e2 : decide (b.toNat % 0x10000 = 0xFFFE) = false := by
      rw [hmod]
      exact decide_eq_false_iff_not.mpr (by omega)
    have e3 : decide (b.toNat % 0x10000 = 0xFFFF) = false := by
      rw [hmod]
      exact decide_eq_false_iff_not.mpr (by omega)
    simp [IsNoncharacter, e1, e2, e3]
    constructor <;> omega

/-! ## Reduction equations -/

/-- A control byte refuses at its own position. -/
theorem bodyVerdictFrom_control (b : Nat) (rest : List Nat) (pos : Nat)
    (hb : b < 0x20) :
    bodyVerdictFrom (b :: rest) pos = some (.controlCharacter, pos) := by
  unfold bodyVerdictFrom
  simp [hb]

/-- Any other byte advances one. -/
theorem bodyVerdictFrom_ascii (b : Nat) (rest : List Nat) (pos : Nat)
    (hge : ¬ b < 0x20) (hne : b ≠ 0x5C) :
    bodyVerdictFrom (b :: rest) pos = bodyVerdictFrom rest (pos + 1) := by
  generalize hR : bodyVerdictFrom rest (pos + 1) = R
  unfold bodyVerdictFrom
  simp [hge, hne]
  exact hR

/-- A simple escape advances two. -/
theorem bodyVerdictFrom_simple (e : Nat) (rest1 : List Nat) (pos : Nat)
    (he : isEscByte e = true) :
    bodyVerdictFrom (0x5C :: e :: rest1) pos = bodyVerdictFrom rest1 (pos + 2) := by
  generalize hR : bodyVerdictFrom rest1 (pos + 2) = R
  unfold bodyVerdictFrom
  simp [he]
  exact hR

/-- A non-simple, non-`u` escape byte is a bad escape at the backslash. -/
theorem bodyVerdictFrom_escape_bad (e : Nat) (rest1 : List Nat) (pos : Nat)
    (he : isEscByte e = false) (hu : e ≠ 0x75) :
    bodyVerdictFrom (0x5C :: e :: rest1) pos = some (.badEscape, pos) := by
  unfold bodyVerdictFrom
  simp [he, hu]

/-- A `\u` escape whose page is an allowed scalar advances six. -/
theorem bodyVerdictFrom_uchar {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnon : IsNoncharacter c = false) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      bodyVerdictFrom rest2 (pos + 6) := by
  generalize hR : bodyVerdictFrom rest2 (pos + 6) = R
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hlo, hnon]
  exact hR

/-- A `\u` escape with a bad hex digit is a bad escape at the backslash. -/
theorem bodyVerdictFrom_uchar_badHex {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = none) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.badEscape, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx]

/-- A lone low surrogate refuses at the backslash. -/
theorem bodyVerdictFrom_uchar_low {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.unpairedSurrogate, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hlo]

/-- A `\u` escape whose window does not fit the span is a bad escape. -/
theorem bodyVerdictFrom_uchar_ended (l : List Nat) (pos : Nat) (hl : l.length < 4) :
    bodyVerdictFrom (0x5C :: 0x75 :: l) pos = some (.badEscape, pos) := by
  cases l with
  | nil => unfold bodyVerdictFrom; simp [isEscByte]
  | cons a l1 =>
      cases l1 with
      | nil => unfold bodyVerdictFrom; simp [isEscByte]
      | cons b l2 =>
          cases l2 with
          | nil => unfold bodyVerdictFrom; simp [isEscByte]
          | cons c l3 =>
              cases l3 with
              | nil => unfold bodyVerdictFrom; simp [isEscByte]
              | cons d l4 => exact absurd hl (by simp only [List.length_cons]; omega)

/-- A joined surrogate pair whose code point is allowed advances twelve. -/
theorem bodyVerdictFrom_pair {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnon : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = false) :
    bodyVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      bodyVerdictFrom rest3 (pos + 12) := by
  generalize hR : bodyVerdictFrom rest3 (pos + 12) = R
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo, hnon]
  exact hR

/-- A joined surrogate pair whose code point is a noncharacter refuses. -/
theorem bodyVerdictFrom_pair_noncharacter {h0 h1 h2 h3 l0 l1 l2 l3 : Nat}
    {rest3 : List Nat} {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnon : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = true) :
    bodyVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.noncharacter, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo, hnon]

/-- A joined window with bad low hex refuses as an unpaired surrogate. -/
theorem bodyVerdictFrom_pair_badHex {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = none) :
    bodyVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.unpairedSurrogate, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hy]

/-- A joined window whose low value is not a low surrogate refuses as an
unpaired surrogate. -/
theorem bodyVerdictFrom_pair_badLow {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {pos hi lo : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : ¬ (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)) :
    bodyVerdictFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
      some (.unpairedSurrogate, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hy, hlo]

/-- A high surrogate without a following escape refuses as an unpaired
surrogate. -/
theorem bodyVerdictFrom_pair_noEscape {h0 h1 h2 h3 : Nat} {pos hi : Nat}
    (z0 : Nat) (zs : List Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hz : z0 ≠ 0x5C) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: z0 :: zs) pos =
      some (.unpairedSurrogate, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hz]

/-- A high surrogate followed by `\` but not `u` refuses as an unpaired
surrogate. -/
theorem bodyVerdictFrom_pair_noU {h0 h1 h2 h3 : Nat} {pos hi : Nat}
    (z1 : Nat) (zs : List Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hz : z1 ≠ 0x75) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: 0x5C :: z1 :: zs) pos =
      some (.unpairedSurrogate, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hz]

/-- A joined window that does not fit the span refuses as an unpaired
surrogate. -/
theorem bodyVerdictFrom_pair_ended (h0 h1 h2 h3 : Nat) (l : List Nat) (pos hi : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hl : l.length < 4) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: 0x5C :: 0x75 :: l) pos =
      some (.unpairedSurrogate, pos) := by
  cases l with
  | nil => unfold bodyVerdictFrom; simp [isEscByte, hx, hhi]
  | cons a l1 =>
      cases l1 with
      | nil => unfold bodyVerdictFrom; simp [isEscByte, hx, hhi]
      | cons b l2 =>
          cases l2 with
          | nil => unfold bodyVerdictFrom; simp [isEscByte, hx, hhi]
          | cons c l3 =>
              cases l3 with
              | nil => unfold bodyVerdictFrom; simp [isEscByte, hx, hhi]
              | cons d l4 => exact absurd hl (by simp only [List.length_cons]; omega)

/-- An allowed non-surrogate scalar that is a noncharacter refuses at the
backslash. -/
theorem bodyVerdictFrom_noncharacter {h0 h1 h2 h3 : Nat} {rest2 : List Nat}
    {pos c : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnon : IsNoncharacter c = true) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
      some (.noncharacter, pos) := by
  unfold bodyVerdictFrom
  simp [isEscByte, hx, hhi, hlo, hnon]

/-- A high-surrogate window that does not have the pair shape is a lone surrogate. -/
theorem bodyVerdictFrom_pair_fail {h0 h1 h2 h3 hi : Nat} {rest2 : List Nat} {p : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hfail : ∀ l0 l1 l2 l3 rest3, rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) p =
      some (.unpairedSurrogate, p) := by
  cases rest2 with
  | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
  | cons z0 r1 => cases r1 with
    | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
    | cons z1 r2 => cases r2 with
      | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
      | cons z2 r3 => cases r3 with
        | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
        | cons z3 r4 => cases r4 with
          | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
          | cons z4 r5 => cases r5 with
            | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
            | cons z5 r6 =>
                by_cases hz0 : z0 = 0x5C
                · subst hz0
                  by_cases hz1 : z1 = 0x75
                  · subst hz1
                    exact absurd rfl (hfail z2 z3 z4 z5 r6)
                  · simp [bodyVerdictFrom, isEscByte, hx, hhi, hz1]
                · simp [bodyVerdictFrom, isEscByte, hx, hhi, hz0]

/-! ## Concrete witnesses -/

example : bodyVerdict [0x22, 0x61, 0x62, 0x63, 0x22] 0 4 = none := by decide

example : bodyVerdict [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 =
    some (.badEscape, 2) := by decide

example : bodyVerdict [0x22, 0x61, 0x01, 0x62, 0x22] 0 4 =
    some (.controlCharacter, 2) := by decide

example : bodyVerdict [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] 0 7 =
    some (.unpairedSurrogate, 1) := by decide

example : bodyVerdict [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x45, 0x22] 0 7 =
    some (.noncharacter, 1) := by decide

example : bodyVerdict
    [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
      0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22] 0 13 = none := by decide

#print axioms escVal_iff
#print axioms hexVal_iff
#print axioms hex4Nat_iff
#print axioms isNoncharacter_iff
#print axioms charAllowed_of_ascii
#print axioms bodyVerdictFrom_control
#print axioms bodyVerdictFrom_ascii
#print axioms bodyVerdictFrom_simple
#print axioms bodyVerdictFrom_escape_bad
#print axioms bodyVerdictFrom_uchar
#print axioms bodyVerdictFrom_uchar_badHex
#print axioms bodyVerdictFrom_uchar_low
#print axioms bodyVerdictFrom_uchar_ended
#print axioms bodyVerdictFrom_pair
#print axioms bodyVerdictFrom_pair_noncharacter
#print axioms bodyVerdictFrom_pair_badHex
#print axioms bodyVerdictFrom_pair_badLow
#print axioms bodyVerdictFrom_pair_noEscape
#print axioms bodyVerdictFrom_pair_noU
#print axioms bodyVerdictFrom_pair_ended
#print axioms bodyVerdictFrom_noncharacter
#print axioms bodyVerdictFrom_pair_fail
