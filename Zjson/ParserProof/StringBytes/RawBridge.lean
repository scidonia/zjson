/-
# Raw decision ↔ reference scanner

The raw-body decision of `RawVerdict` accepts exactly when the pinned
`scanCharsFrom` accepts the body closed by `0x22`, and an accepting scan stops
after that quote. The body is walked as complete units: no raw quote, and every
backslash has its following byte inside the body (`BodyShape`). No ASCII bound
is used: `rawUnit` decodes each byte at or above `0x80` as one RFC 3629 unit,
and the scanner's `scanCharsFrom_utf8_*` reduction lemmas give the same code
point. A refused unit — a bad lead, a bad continuation, or a unit cut short by
the body's end — is a scanner error, which is the acceptance-class agreement;
the two sides' exact reasons and offsets are not claimed.

The scanner bridge is `rawVerdict_scanChars_aux`, and the span-level
accept/stop/refusal trichotomy follows its T13 counterpart structure with
`RawSpanOk` in place of `SpanOk`.
-/
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.StringBytes.RawVerdict
import Zjson.ParserProof.StringBody.ScanBridge
import LeanLLVM.JSON.Scan

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Reference
open Zjson.ParserProof.StringBody

/-! ## Byte-view helpers

`ScanBridge`'s `bytesOf_body_*` helpers and the literal-byte equations are
private there; the raw escape arms use them unchanged, so they are re-declared
here under the same statements. -/

private theorem ofNat_22 : UInt8.ofNat 0x22 = (0x22 : UInt8) := by decide
private theorem ofNat_5C : UInt8.ofNat 0x5C = (0x5C : UInt8) := by decide
private theorem ofNat_75 : UInt8.ofNat 0x75 = (0x75 : UInt8) := by decide
private theorem ofNat_e0 : UInt8.ofNat 0xE0 = (0xE0 : UInt8) := by decide
private theorem ofNat_ed : UInt8.ofNat 0xED = (0xED : UInt8) := by decide
private theorem ofNat_f0 : UInt8.ofNat 0xF0 = (0xF0 : UInt8) := by decide
private theorem ofNat_f4 : UInt8.ofNat 0xF4 = (0xF4 : UInt8) := by decide

private theorem bytesOf_body_one (b : Nat) (rest tail : List Nat) :
    bytesOf ((b :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat b +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_two (a b : Nat) (rest tail : List Nat) :
    bytesOf ((a :: b :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat a +: UInt8.ofNat b +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_three (a b c : Nat) (rest tail : List Nat) :
    bytesOf ((a :: b :: c :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat a +: UInt8.ofNat b +: UInt8.ofNat c +:
        bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_four (a b c d : Nat) (rest tail : List Nat) :
    bytesOf ((a :: b :: c :: d :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat a +: UInt8.ofNat b +: UInt8.ofNat c +: UInt8.ofNat d +:
        bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_esc (rest tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: rest) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

private theorem bytesOf_body_u (h0 h1 h2 h3 : Nat) (rest tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +: UInt8.ofNat h2 +:
        UInt8.ofNat h3 +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

private theorem bytesOf_body_pair (h0 h1 h2 h3 l0 l1 l2 l3 : Nat)
    (rest3 tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
        0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +: UInt8.ofNat h2 +:
        UInt8.ofNat h3 +: (0x5C : UInt8) +: 0x75 +: UInt8.ofNat l0 +:
        UInt8.ofNat l1 +: UInt8.ofNat l2 +: UInt8.ofNat l3 +:
        bytesOf (rest3 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

/-! ## Byte-level alignment over the full byte domain

The T13 alignment lemmas are stated on the ASCII domain. The raw escape arms
may read bytes at or above `0x7F`, so the correspondence is restated for every
byte below `256`; each is a `decide` over the closed byte set. -/

/-- A non-simple byte has no reference `EscVal`, at any byte value. -/
private theorem escVal_none_raw {b : Nat} (hb : b < 256) (h : isEscByte b = false) :
    EscVal (UInt8.ofNat b) = none := by
  have hcheck : (List.range 256).all (fun x =>
      decide (isEscByte x = false → EscVal (UInt8.ofNat x) = none)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck b (List.mem_range.mpr hb)) h

/-- A simple escape byte has a reference `EscVal`. -/
private theorem escVal_some_of_isEscByte {b : Nat} (_hb : b < 256)
    (h : isEscByte b = true) :
    ∃ c, EscVal (UInt8.ofNat b) = some c := by
  have hb80 : b < 0x80 := by
    have h' := h
    simp only [isEscByte, Bool.or_eq_true, decide_eq_true_eq] at h'
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' <;> omega
  exact (escVal_iff hb80).mp h

/-- The Nat hex-digit function is the reference one on every byte. -/
private theorem hexVal_eq_raw {b : Nat} (hb : b < 256) :
    hexVal b = HexVal (UInt8.ofNat b) := by
  have hcheck : (List.range 256).all (fun x =>
      decide (hexVal x = HexVal (UInt8.ofNat x))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck b (List.mem_range.mpr hb))

/-- The Nat four-digit hex value is the reference one on every byte. -/
private theorem hex4Nat_eq_raw {a b c d : Nat}
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    hex4Nat a b c d =
      Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) := by
  unfold hex4Nat Hex4
  rw [hexVal_eq_raw ha, hexVal_eq_raw hb, hexVal_eq_raw hc, hexVal_eq_raw hd]
  rfl

/-- A refused Nat four-digit value is a refused reference one. -/
private theorem hex4Nat_none_raw {a b c d : Nat}
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (hx : hex4Nat a b c d = none) :
    Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) = none := by
  rw [← hex4Nat_eq_raw ha hb hc hd]
  exact hx

/-- An accepted Nat four-digit value is the accepted reference one. -/
private theorem hex4Nat_some_raw {a b c d n : Nat}
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (hx : hex4Nat a b c d = some n) :
    Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) = some n := by
  rw [← hex4Nat_eq_raw ha hb hc hd]
  exact hx

/-! ## The scanner's unit reductions

Each accepting RFC 3629 branch of `rawUnit` has the scanner's own code-point
formula. These lemmas put the unit's bytes in front of the remaining subject,
so the raw decision's recursion and the scanner's continuation agree. -/

private theorem rawUnit_scan_two {b b1 : Nat} {rest1 tail : List Nat} {off : Nat}
    (hb : b < 256) (h1 : b1 < 256)
    (hbr : 0xC2 ≤ b ∧ b ≤ 0xDF) (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((b :: b1 :: rest1) ++ 0x22 :: tail)) =
      scanCons off (off + 2) ((b - 0xC0) * 0x40 + (b1 - 0x80))
        (bytesOf (rest1 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_two]
  rw [scanCharsFrom_utf8_two off (UInt8.ofNat b) (UInt8.ofNat b1)
    (bytesOf (rest1 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat hb, ofNat_toNat h1]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xC2 : UInt8).toNat = 0xC2 := by decide
    rw [hc]; exact hbr.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xDF : UInt8).toNat = 0xDF := by decide
    rw [hc]; exact hbr.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2

private theorem rawUnit_scan_e0 {b1 b2 : Nat} {rest2 tail : List Nat} {off : Nat}
    (h1 : b1 < 256) (h2 : b2 < 256)
    (h1r : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((0xE0 :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
      scanCons off (off + 3) ((b1 - 0x80) * 0x40 + (b2 - 0x80))
        (bytesOf (rest2 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_three, ofNat_e0]
  rw [scanCharsFrom_utf8_e0 off (UInt8.ofNat b1) (UInt8.ofNat b2)
    (bytesOf (rest2 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat h1, ofNat_toNat h2]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xA0 : UInt8).toNat = 0xA0 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2

private theorem rawUnit_scan_e1ec {b b1 b2 : Nat} {rest2 tail : List Nat} {off : Nat}
    (hb : b < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (hbr : 0xE1 ≤ b ∧ b ≤ 0xEC)
    (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((b :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
      scanCons off (off + 3)
        ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80))
        (bytesOf (rest2 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_three]
  rw [scanCharsFrom_utf8_e1ec off (UInt8.ofNat b) (UInt8.ofNat b1) (UInt8.ofNat b2)
    (bytesOf (rest2 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat hb, ofNat_toNat h1, ofNat_toNat h2]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xE1 : UInt8).toNat = 0xE1 := by decide
    rw [hc]; exact hbr.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xEC : UInt8).toNat = 0xEC := by decide
    rw [hc]; exact hbr.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2

private theorem rawUnit_scan_ed {b1 b2 : Nat} {rest2 tail : List Nat} {off : Nat}
    (h1 : b1 < 256) (h2 : b2 < 256)
    (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0x9F) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((0xED :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
      scanCons off (off + 3) (0xD000 + (b1 - 0x80) * 0x40 + (b2 - 0x80))
        (bytesOf (rest2 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_three, ofNat_ed]
  rw [scanCharsFrom_utf8_ed off (UInt8.ofNat b1) (UInt8.ofNat b2)
    (bytesOf (rest2 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat h1, ofNat_toNat h2]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x9F : UInt8).toNat = 0x9F := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2

private theorem rawUnit_scan_eeef {b b1 b2 : Nat} {rest2 tail : List Nat} {off : Nat}
    (hb : b < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (hbr : 0xEE ≤ b ∧ b ≤ 0xEF)
    (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((b :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
      scanCons off (off + 3)
        ((b - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80))
        (bytesOf (rest2 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_three]
  rw [scanCharsFrom_utf8_eeef off (UInt8.ofNat b) (UInt8.ofNat b1) (UInt8.ofNat b2)
    (bytesOf (rest2 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat hb, ofNat_toNat h1, ofNat_toNat h2]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xEE : UInt8).toNat = 0xEE := by decide
    rw [hc]; exact hbr.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xEF : UInt8).toNat = 0xEF := by decide
    rw [hc]; exact hbr.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2

private theorem rawUnit_scan_f0 {b1 b2 b3 : Nat} {rest3 tail : List Nat} {off : Nat}
    (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h1r : 0x90 ≤ b1 ∧ b1 ≤ 0xBF) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3r : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((0xF0 :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
      scanCons off (off + 4)
        ((b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80))
        (bytesOf (rest3 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_four, ofNat_f0]
  rw [scanCharsFrom_utf8_f0 off (UInt8.ofNat b1) (UInt8.ofNat b2) (UInt8.ofNat b3)
    (bytesOf (rest3 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat h1, ofNat_toNat h2, ofNat_toNat h3]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x90 : UInt8).toNat = 0x90 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h3r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h3r.2

private theorem rawUnit_scan_f1f3 {b b1 b2 b3 : Nat} {rest3 tail : List Nat} {off : Nat}
    (hb : b < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (hbr : 0xF1 ≤ b ∧ b ≤ 0xF3)
    (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0xBF) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3r : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((b :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
      scanCons off (off + 4)
        ((b - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
          (b2 - 0x80) * 0x40 + (b3 - 0x80))
        (bytesOf (rest3 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_four]
  rw [scanCharsFrom_utf8_f1f3 off (UInt8.ofNat b) (UInt8.ofNat b1) (UInt8.ofNat b2)
    (UInt8.ofNat b3) (bytesOf (rest3 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat hb, ofNat_toNat h1, ofNat_toNat h2, ofNat_toNat h3]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xF1 : UInt8).toNat = 0xF1 := by decide
    rw [hc]; exact hbr.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat hb]
    have hc : (0xF3 : UInt8).toNat = 0xF3 := by decide
    rw [hc]; exact hbr.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h3r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h3r.2

private theorem rawUnit_scan_f4 {b1 b2 b3 : Nat} {rest3 tail : List Nat} {off : Nat}
    (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h1r : 0x80 ≤ b1 ∧ b1 ≤ 0x8F) (h2r : 0x80 ≤ b2 ∧ b2 ≤ 0xBF)
    (h3r : 0x80 ≤ b3 ∧ b3 ≤ 0xBF) :
    scanCharsFrom off (bytesOf ((0xF4 :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
      scanCons off (off + 4)
        (0x100000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80))
        (bytesOf (rest3 ++ 0x22 :: tail)) := by
  rw [bytesOf_body_four, ofNat_f4]
  rw [scanCharsFrom_utf8_f4 off (UInt8.ofNat b1) (UInt8.ofNat b2) (UInt8.ofNat b3)
    (bytesOf (rest3 ++ 0x22 :: tail))]
  · simp only [ofNat_toNat h1, ofNat_toNat h2, ofNat_toNat h3]
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h1r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h1]
    have hc : (0x8F : UInt8).toNat = 0x8F := by decide
    rw [hc]; exact h1r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h2r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h2]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h2r.2
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0x80 : UInt8).toNat = 0x80 := by decide
    rw [hc]; exact h3r.1
  · rw [UInt8.le_iff_toNat_le, ofNat_toNat h3]
    have hc : (0xBF : UInt8).toNat = 0xBF := by decide
    rw [hc]; exact h3r.2
/-! ## The refused-unit split

A refused raw unit is a scanner error: a wrong lead is `badUTF8` at the unit's
start, a wrong continuation is `badUTF8`, and a unit cut short by the body's end
is `.ended` or `badUTF8` depending on how many bytes follow the lead. Both are
errors, which is all the acceptance bridge needs. -/

/-- A Nat comparison of two bytes is the corresponding `UInt8` comparison. -/
private theorem u8_le_nat {a b : Nat} (ha : a < 256) (hb : b < 256) (h : a ≤ b) :
    UInt8.ofNat a ≤ UInt8.ofNat b := by
  rw [UInt8.le_iff_toNat_le, ofNat_toNat ha, ofNat_toNat hb]
  exact h

/-- A refused raw unit makes the scanner reject the body. The lead and every
following body byte are below `256`, so the byte view preserves their values. -/
private theorem rawUnit_bad_scan_error {b : Nat} {rest tail : List Nat} {off : Nat}
    (hb : ¬ b < 0x80) (hbyte : b < 256)
    (hrest : ∀ j, j < rest.length → rest.getD j 0 < 256)
    (hu : rawUnit b rest = .bad) :
    ∃ e : ScanError,
      scanCharsFrom off (bytesOf (b :: rest ++ 0x22 :: tail)) = .error e := by
  by_cases htwo : 0xC2 ≤ b ∧ b ≤ 0xDF
  · -- two-byte lead
    have hblead : UInt8.ofNat 0xC2 ≤ UInt8.ofNat b := u8_le_nat (by decide) hbyte htwo.1
    have hbhi : UInt8.ofNat b ≤ UInt8.ofNat 0xDF := u8_le_nat hbyte (by decide) htwo.2
    rcases rest with _ | ⟨b1, rest1⟩
    · refine ⟨.badUTF8 off, ?_⟩
      rw [show ([b] ++ 0x22 :: tail) = b :: 0x22 :: tail by simp]
      rw [bytesOf_cons, bytesOf_cons, ofNat_22]
      exact scanCharsFrom_utf8_two_bad off (UInt8.ofNat b) 0x22 (bytesOf tail)
        hblead hbhi (by simp)
    · by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0xBF
      · have hok := rawUnit_two (rest := rest1) htwo hc
        rw [hok] at hu
        exact absurd hu (by simp)
      · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
        refine ⟨.badUTF8 off, ?_⟩
        rw [bytesOf_body_two b b1 rest1 tail]
        exact scanCharsFrom_utf8_two_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
          (bytesOf (rest1 ++ 0x22 :: tail)) hblead hbhi (by
            rw [ofNat_toNat hb1]; exact hc)
  · by_cases he0 : b = 0xE0
    · subst he0
      rcases rest with _ | ⟨b1, r⟩
      · rcases tail with _ | ⟨t, ts⟩
        · refine ⟨.ended, ?_⟩
          simpa [bytesOf_cons, bytesOf_nil, ofNat_e0] using
            scanCharsFrom_utf8_e0_ended off (bytesOf [0x22])
              (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
        · refine ⟨.badUTF8 off, ?_⟩
          simpa [bytesOf_cons, bytesOf_nil, ofNat_e0, ofNat_22] using
            scanCharsFrom_utf8_e0_bad off 0x22 (UInt8.ofNat t) (bytesOf ts) (by simp)
      · rcases r with _ | ⟨b2, rest2⟩
        · refine ⟨.badUTF8 off, ?_⟩
          simpa [bytesOf_cons, bytesOf_nil, ofNat_e0, ofNat_22] using
            scanCharsFrom_utf8_e0_bad off (UInt8.ofNat b1) 0x22 (bytesOf tail) (by simp)
        · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
          have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
          by_cases hc : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
          · rcases hc with ⟨h1a, h1b, h2a, h2b⟩
            have hok := rawUnit_e0 (rest := rest2) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
            rw [hok] at hu
            exact absurd hu (by simp)
          · refine ⟨.badUTF8 off, ?_⟩
            simpa [bytesOf_cons, ofNat_e0] using
              scanCharsFrom_utf8_e0_bad off (UInt8.ofNat b1) (UInt8.ofNat b2)
                (bytesOf (rest2 ++ 0x22 :: tail)) (by
                  rw [ofNat_toNat hb1, ofNat_toNat hb2]; exact hc)
    · by_cases h31 : 0xE1 ≤ b ∧ b ≤ 0xEC
      · have hblead1 : UInt8.ofNat 0xE1 ≤ UInt8.ofNat b := u8_le_nat (by decide) hbyte h31.1
        have hblead2 : UInt8.ofNat b ≤ UInt8.ofNat 0xEC := u8_le_nat hbyte (by decide) h31.2
        rcases rest with _ | ⟨b1, r⟩
        · rcases tail with _ | ⟨t, ts⟩
          · refine ⟨.ended, ?_⟩
            simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
              scanCharsFrom_utf8_e1ec_ended off (UInt8.ofNat b) (bytesOf [0x22])
                hblead1 hblead2 (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
          · refine ⟨.badUTF8 off, ?_⟩
            simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
              scanCharsFrom_utf8_e1ec_bad off (UInt8.ofNat b) 0x22 (UInt8.ofNat t)
                (bytesOf ts) hblead1 hblead2 (by simp)
        · rcases r with _ | ⟨b2, rest2⟩
          · refine ⟨.badUTF8 off, ?_⟩
            simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
              scanCharsFrom_utf8_e1ec_bad off (UInt8.ofNat b) (UInt8.ofNat b1) 0x22
                (bytesOf tail) hblead1 hblead2 (by simp)
          · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
            have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
            by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
            · rcases hc with ⟨h1a, h1b, h2a, h2b⟩
              have hok := rawUnit_e1ec (rest := rest2) h31 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
              rw [hok] at hu
              exact absurd hu (by simp)
            · refine ⟨.badUTF8 off, ?_⟩
              simpa [bytesOf_cons] using
                scanCharsFrom_utf8_e1ec_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
                  (UInt8.ofNat b2) (bytesOf (rest2 ++ 0x22 :: tail)) hblead1 hblead2 (by
                    rw [ofNat_toNat hb1, ofNat_toNat hb2]; exact hc)
      · by_cases hed : b = 0xED
        · subst hed
          rcases rest with _ | ⟨b1, r⟩
          · rcases tail with _ | ⟨t, ts⟩
            · refine ⟨.ended, ?_⟩
              simpa [bytesOf_cons, bytesOf_nil, ofNat_ed] using
                scanCharsFrom_utf8_ed_ended off (bytesOf [0x22])
                  (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
            · refine ⟨.badUTF8 off, ?_⟩
              simpa [bytesOf_cons, bytesOf_nil, ofNat_ed, ofNat_22] using
                scanCharsFrom_utf8_ed_bad off 0x22 (UInt8.ofNat t) (bytesOf ts) (by simp)
          · rcases r with _ | ⟨b2, rest2⟩
            · refine ⟨.badUTF8 off, ?_⟩
              simpa [bytesOf_cons, bytesOf_nil, ofNat_ed, ofNat_22] using
                scanCharsFrom_utf8_ed_bad off (UInt8.ofNat b1) 0x22 (bytesOf tail) (by simp)
            · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
              have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
              by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · rcases hc with ⟨h1a, h1b, h2a, h2b⟩
                have hok := rawUnit_ed (rest := rest2) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                rw [hok] at hu
                exact absurd hu (by simp)
              · refine ⟨.badUTF8 off, ?_⟩
                simpa [bytesOf_cons, ofNat_ed] using
                  scanCharsFrom_utf8_ed_bad off (UInt8.ofNat b1) (UInt8.ofNat b2)
                    (bytesOf (rest2 ++ 0x22 :: tail)) (by
                      rw [ofNat_toNat hb1, ofNat_toNat hb2]; exact hc)
        · by_cases h33 : 0xEE ≤ b ∧ b ≤ 0xEF
          · have hblead1 : UInt8.ofNat 0xEE ≤ UInt8.ofNat b := u8_le_nat (by decide) hbyte h33.1
            have hblead2 : UInt8.ofNat b ≤ UInt8.ofNat 0xEF := u8_le_nat hbyte (by decide) h33.2
            rcases rest with _ | ⟨b1, r⟩
            · rcases tail with _ | ⟨t, ts⟩
              · refine ⟨.ended, ?_⟩
                simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                  scanCharsFrom_utf8_eeef_ended off (UInt8.ofNat b) (bytesOf [0x22])
                    hblead1 hblead2 (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
              · refine ⟨.badUTF8 off, ?_⟩
                simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                  scanCharsFrom_utf8_eeef_bad off (UInt8.ofNat b) 0x22 (UInt8.ofNat t)
                    (bytesOf ts) hblead1 hblead2 (by simp)
            · rcases r with _ | ⟨b2, rest2⟩
              · refine ⟨.badUTF8 off, ?_⟩
                simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                  scanCharsFrom_utf8_eeef_bad off (UInt8.ofNat b) (UInt8.ofNat b1) 0x22
                    (bytesOf tail) hblead1 hblead2 (by simp)
              · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
                have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
                by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF
                · rcases hc with ⟨h1a, h1b, h2a, h2b⟩
                  have hok := rawUnit_eeef (rest := rest2) h33 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
                  rw [hok] at hu
                  exact absurd hu (by simp)
                · refine ⟨.badUTF8 off, ?_⟩
                  simpa [bytesOf_cons] using
                    scanCharsFrom_utf8_eeef_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
                      (UInt8.ofNat b2) (bytesOf (rest2 ++ 0x22 :: tail)) hblead1 hblead2 (by
                        rw [ofNat_toNat hb1, ofNat_toNat hb2]; exact hc)
          · by_cases hf0 : b = 0xF0
            · subst hf0
              rcases rest with _ | ⟨b1, r⟩
              · rcases tail with _ | ⟨t, ts⟩
                · refine ⟨.ended, ?_⟩
                  simpa [bytesOf_cons, bytesOf_nil, ofNat_f0] using
                    scanCharsFrom_utf8_f0_ended off (bytesOf [0x22])
                      (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                · rcases ts with _ | ⟨t2, ts2⟩
                  · refine ⟨.ended, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_f0, ofNat_22] using
                      scanCharsFrom_utf8_f0_ended off (bytesOf [0x22, t])
                        (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                  · refine ⟨.badUTF8 off, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_f0, ofNat_22] using
                      scanCharsFrom_utf8_f0_bad off 0x22 (UInt8.ofNat t) (UInt8.ofNat t2)
                        (bytesOf ts2) (by simp)
              · rcases r with _ | ⟨b2, r2⟩
                · rcases tail with _ | ⟨t, ts⟩
                  · refine ⟨.ended, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_f0, ofNat_22] using
                      scanCharsFrom_utf8_f0_ended off (bytesOf [b1, 0x22])
                        (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                  · refine ⟨.badUTF8 off, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_f0, ofNat_22] using
                      scanCharsFrom_utf8_f0_bad off (UInt8.ofNat b1) 0x22 (UInt8.ofNat t)
                        (bytesOf ts) (by simp)
                · rcases r2 with _ | ⟨b3, rest3⟩
                  · refine ⟨.badUTF8 off, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_f0, ofNat_22] using
                      scanCharsFrom_utf8_f0_bad off (UInt8.ofNat b1) (UInt8.ofNat b2) 0x22
                        (bytesOf tail) (by simp)
                  · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
                    have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
                    have hb3 : b3 < 256 := by simpa using hrest 2 (by simp)
                    by_cases hc : 0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                        0x80 ≤ b3 ∧ b3 ≤ 0xBF
                    · rcases hc with ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩
                      have hok := rawUnit_f0 (rest := rest3) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
                      rw [hok] at hu
                      exact absurd hu (by simp)
                    · refine ⟨.badUTF8 off, ?_⟩
                      simpa [bytesOf_cons, ofNat_f0] using
                        scanCharsFrom_utf8_f0_bad off (UInt8.ofNat b1) (UInt8.ofNat b2)
                          (UInt8.ofNat b3) (bytesOf (rest3 ++ 0x22 :: tail)) (by
                            rw [ofNat_toNat hb1, ofNat_toNat hb2, ofNat_toNat hb3]; exact hc)
            · by_cases h41 : 0xF1 ≤ b ∧ b ≤ 0xF3
              · have hblead1 : UInt8.ofNat 0xF1 ≤ UInt8.ofNat b :=
                  u8_le_nat (by decide) hbyte h41.1
                have hblead2 : UInt8.ofNat b ≤ UInt8.ofNat 0xF3 :=
                  u8_le_nat hbyte (by decide) h41.2
                rcases rest with _ | ⟨b1, r⟩
                · rcases tail with _ | ⟨t, ts⟩
                  · refine ⟨.ended, ?_⟩
                    simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                      scanCharsFrom_utf8_f1f3_ended off (UInt8.ofNat b) (bytesOf [0x22])
                        hblead1 hblead2 (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                  · rcases ts with _ | ⟨t2, ts2⟩
                    · refine ⟨.ended, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                        scanCharsFrom_utf8_f1f3_ended off (UInt8.ofNat b)
                          (bytesOf [0x22, t]) hblead1 hblead2
                          (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                    · refine ⟨.badUTF8 off, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                        scanCharsFrom_utf8_f1f3_bad off (UInt8.ofNat b) 0x22
                          (UInt8.ofNat t) (UInt8.ofNat t2) (bytesOf ts2)
                          hblead1 hblead2 (by simp)
                · rcases r with _ | ⟨b2, r2⟩
                  · rcases tail with _ | ⟨t, ts⟩
                    · refine ⟨.ended, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                        scanCharsFrom_utf8_f1f3_ended off (UInt8.ofNat b)
                          (bytesOf [b1, 0x22]) hblead1 hblead2
                          (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                    · refine ⟨.badUTF8 off, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                        scanCharsFrom_utf8_f1f3_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
                          0x22 (UInt8.ofNat t) (bytesOf ts) hblead1 hblead2 (by simp)
                  · rcases r2 with _ | ⟨b3, rest3⟩
                    · refine ⟨.badUTF8 off, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_22] using
                        scanCharsFrom_utf8_f1f3_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
                          (UInt8.ofNat b2) 0x22 (bytesOf tail) hblead1 hblead2 (by simp)
                    · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
                      have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
                      have hb3 : b3 < 256 := by simpa using hrest 2 (by simp)
                      by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                          0x80 ≤ b3 ∧ b3 ≤ 0xBF
                      · rcases hc with ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩
                        have hok := rawUnit_f1f3 (rest := rest3) h41 ⟨h1a, h1b⟩
                          ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
                        rw [hok] at hu
                        exact absurd hu (by simp)
                      · refine ⟨.badUTF8 off, ?_⟩
                        simpa [bytesOf_cons] using
                          scanCharsFrom_utf8_f1f3_bad off (UInt8.ofNat b) (UInt8.ofNat b1)
                            (UInt8.ofNat b2) (UInt8.ofNat b3)
                            (bytesOf (rest3 ++ 0x22 :: tail)) hblead1 hblead2 (by
                              rw [ofNat_toNat hb1, ofNat_toNat hb2, ofNat_toNat hb3]; exact hc)
              · by_cases hf4 : b = 0xF4
                · subst hf4
                  rcases rest with _ | ⟨b1, r⟩
                  · rcases tail with _ | ⟨t, ts⟩
                    · refine ⟨.ended, ?_⟩
                      simpa [bytesOf_cons, bytesOf_nil, ofNat_f4] using
                        scanCharsFrom_utf8_f4_ended off (bytesOf [0x22])
                          (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                    · rcases ts with _ | ⟨t2, ts2⟩
                      · refine ⟨.ended, ?_⟩
                        simpa [bytesOf_cons, bytesOf_nil, ofNat_f4, ofNat_22] using
                          scanCharsFrom_utf8_f4_ended off (bytesOf [0x22, t])
                            (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                      · refine ⟨.badUTF8 off, ?_⟩
                        simpa [bytesOf_cons, bytesOf_nil, ofNat_f4, ofNat_22] using
                          scanCharsFrom_utf8_f4_bad off 0x22 (UInt8.ofNat t) (UInt8.ofNat t2)
                            (bytesOf ts2) (by simp)
                  · rcases r with _ | ⟨b2, r2⟩
                    · rcases tail with _ | ⟨t, ts⟩
                      · refine ⟨.ended, ?_⟩
                        simpa [bytesOf_cons, bytesOf_nil, ofNat_f4, ofNat_22] using
                          scanCharsFrom_utf8_f4_ended off (bytesOf [b1, 0x22])
                            (by rw [Zjson.ParserProof.StringBody.bytesOf_length]; simp)
                      · refine ⟨.badUTF8 off, ?_⟩
                        simpa [bytesOf_cons, bytesOf_nil, ofNat_f4, ofNat_22] using
                          scanCharsFrom_utf8_f4_bad off (UInt8.ofNat b1) 0x22 (UInt8.ofNat t)
                            (bytesOf ts) (by simp)
                    · rcases r2 with _ | ⟨b3, rest3⟩
                      · refine ⟨.badUTF8 off, ?_⟩
                        simpa [bytesOf_cons, bytesOf_nil, ofNat_f4, ofNat_22] using
                          scanCharsFrom_utf8_f4_bad off (UInt8.ofNat b1) (UInt8.ofNat b2) 0x22
                            (bytesOf tail) (by simp)
                      · have hb1 : b1 < 256 := by simpa using hrest 0 (by simp)
                        have hb2 : b2 < 256 := by simpa using hrest 1 (by simp)
                        have hb3 : b3 < 256 := by simpa using hrest 2 (by simp)
                        by_cases hc : 0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                            0x80 ≤ b3 ∧ b3 ≤ 0xBF
                        · rcases hc with ⟨h1a, h1b, h2a, h2b, h3a, h3b⟩
                          have hok := rawUnit_f4 (rest := rest3) ⟨h1a, h1b⟩
                            ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
                          rw [hok] at hu
                          exact absurd hu (by simp)
                        · refine ⟨.badUTF8 off, ?_⟩
                          simpa [bytesOf_cons, ofNat_f4] using
                            scanCharsFrom_utf8_f4_bad off (UInt8.ofNat b1) (UInt8.ofNat b2)
                              (UInt8.ofNat b3) (bytesOf (rest3 ++ 0x22 :: tail)) (by
                                rw [ofNat_toNat hb1, ofNat_toNat hb2, ofNat_toNat hb3]; exact hc)
                · -- lead outside every accepting range
                  have hge : 0x80 ≤ (UInt8.ofNat b).toNat := by
                    rw [ofNat_toNat hbyte]; omega
                  have hbadlead : ¬ (0xC2 ≤ (UInt8.ofNat b).toNat ∧
                      (UInt8.ofNat b).toNat ≤ 0xF4) := by
                    rw [ofNat_toNat hbyte]
                    rintro ⟨hlo, hhi⟩
                    have hle1 : ¬ b ≤ 0xDF := fun h => htwo ⟨hlo, h⟩
                    have hge1 : 0xE0 ≤ b := by omega
                    have hneE0 : b ≠ 0xE0 := he0
                    have hge2 : 0xE1 ≤ b := by omega
                    have hle2 : ¬ b ≤ 0xEC := fun h => h31 ⟨hge2, h⟩
                    have hge3 : 0xED ≤ b := by omega
                    have hneED : b ≠ 0xED := hed
                    have hge4 : 0xEE ≤ b := by omega
                    have hle4 : ¬ b ≤ 0xEF := fun h => h33 ⟨hge4, h⟩
                    have hge5 : 0xF0 ≤ b := by omega
                    have hneF0 : b ≠ 0xF0 := hf0
                    have hge6 : 0xF1 ≤ b := by omega
                    have hle6 : ¬ b ≤ 0xF3 := fun h => h41 ⟨hge6, h⟩
                    have hge7 : 0xF4 ≤ b := by omega
                    have heqF4 : b = 0xF4 := by omega
                    exact hf4 heqF4
                  refine ⟨.badUTF8 off, ?_⟩
                  rw [List.cons_append, bytesOf_cons]
                  exact scanCharsFrom_utf8_lead off (UInt8.ofNat b)
                    (bytesOf (rest ++ 0x22 :: tail)) hge hbadlead

/-- A high-surrogate window that is not joined makes the scanner reject the
raw body (the reference form requires an ASCII body; the raw form only needs
byte values below `256`). -/
private theorem scanCharsFrom_pair_fail_raw (off : Nat) (h0 h1 h2 h3 : UInt8)
    (hi : Nat)
    (hx : Hex4 h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (rest2 tail : List Nat)
    (hbound : ∀ j, j < rest2.length → rest2.getD j 0 < 256)
    (hfail : ∀ l0 l1 l2 l3 rest3,
      rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    ∃ e : ScanError,
      scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
        bytesOf (rest2 ++ 0x22 :: tail)) = .error e := by
  cases rest2 with
  | nil =>
      simp only [List.nil_append, bytesOf_cons]
      rw [ofNat_22]
      exact ⟨_, scanCharsFrom_pair_noEscape off h0 h1 h2 h3 (0x22) (bytesOf tail) hi hx hhi
        (by decide)⟩
  | cons z0 r1 =>
      by_cases hz0 : z0 = 0x5C
      · subst hz0
        cases r1 with
        | nil =>
            simp only [List.cons_append, List.nil_append, bytesOf_cons]
            rw [ofNat_5C, ofNat_22]
            exact ⟨_, scanCharsFrom_pair_noU off h0 h1 h2 h3 (0x22) (bytesOf tail) hi hx hhi
              (by decide)⟩
        | cons z1 r2 =>
            by_cases hz1 : z1 = 0x75
            · subst hz1
              simp only [List.cons_append, bytesOf_cons]
              rw [ofNat_5C, ofNat_75]
              cases r2 with
              | nil =>
                  exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [] tail (by simp)
              | cons l0 r2' =>
                  cases r2' with
                  | nil =>
                      exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [l0] tail
                        (by simp)
                  | cons l1 r2'' =>
                      cases r2'' with
                      | nil =>
                          exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [l0, l1] tail
                            (by simp)
                      | cons l2 r2''' =>
                          cases r2''' with
                          | nil =>
                              exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi
                                [l0, l1, l2] tail (by simp)
                          | cons l3 r2'''' =>
                              exact absurd rfl (hfail l0 l1 l2 l3 r2'''')
            · have hz1' : UInt8.ofNat z1 ≠ (0x75 : UInt8) := by
                simpa using ofNat_ne (hbound 1 (by simp only [List.length_cons]; omega))
                  (by decide) hz1
              simp only [List.cons_append, bytesOf_cons]
              rw [ofNat_5C]
              exact ⟨_, scanCharsFrom_pair_noU off h0 h1 h2 h3 (UInt8.ofNat z1)
                (bytesOf (r2 ++ 0x22 :: tail)) hi hx hhi hz1'⟩
      · have hz0' : UInt8.ofNat z0 ≠ (0x5C : UInt8) := by
          simpa using ofNat_ne (hbound 0 (by simp only [List.length_cons]; omega))
            (by decide) hz0
        simp only [List.cons_append, bytesOf_cons]
        exact ⟨_, scanCharsFrom_pair_noEscape off h0 h1 h2 h3 (UInt8.ofNat z0)
          (bytesOf (r1 ++ 0x22 :: tail)) hi hx hhi hz0'⟩

/-- An accepting unit with an allowed code point transports the scanner bridge
through the step's `scanCons`. -/
private theorem rawStep_clean {bodyList suffix : List Nat} {tail : List Nat}
    {p off pw ow cp : Nat}
    (hnc : IsNoncharacter cp = false)
    (hvb : rawVerdictFrom bodyList p = rawVerdictFrom suffix pw)
    (hscan : scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) =
      scanCons off ow cp (bytesOf (suffix ++ 0x22 :: tail)))
    (ihsuf : (rawVerdictFrom suffix pw = none ↔
        ∃ cs, scanCharsFrom ow (bytesOf (suffix ++ 0x22 :: tail)) =
          .ok (cs, bytesOf tail)) ∧
      (∀ (cs : List Nat) (rest : Bytes),
        scanCharsFrom ow (bytesOf (suffix ++ 0x22 :: tail)) = .ok (cs, rest) →
          rest = bytesOf tail)) :
    (rawVerdictFrom bodyList p = none ↔
        ∃ cs, scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) =
          .ok (cs, bytesOf tail)) ∧
      (∀ (cs : List Nat) (rest : Bytes),
        scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) = .ok (cs, rest) →
          rest = bytesOf tail) := by
  constructor
  · constructor
    · intro hb
      rw [hvb] at hb
      obtain ⟨cs, hcs⟩ := ihsuf.1.mp hb
      rw [hscan]
      simp only [scanCons]
      exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
    · rintro ⟨cs, hcs⟩
      rw [hscan] at hcs
      simp only [scanCons] at hcs
      obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
      rw [hvb]
      exact ihsuf.1.mpr ⟨cs', hcs'⟩
  · intro cs rest h
    rw [hscan] at h
    simp only [scanCons] at h
    obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
    exact ihsuf.2 cs' rest hcs'

/-- An accepting unit whose code point is a noncharacter refuses on both sides. -/
private theorem rawStep_noncharacter {bodyList suffix : List Nat} {tail : List Nat}
    {p off ow cp : Nat}
    (hnc : IsNoncharacter cp = true)
    (hvb : rawVerdictFrom bodyList p = some (.noncharacter, p))
    (hscan : scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) =
      scanCons off ow cp (bytesOf (suffix ++ 0x22 :: tail))) :
    (rawVerdictFrom bodyList p = none ↔
        ∃ cs, scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) =
          .ok (cs, bytesOf tail)) ∧
      (∀ (cs : List Nat) (rest : Bytes),
        scanCharsFrom off (bytesOf (bodyList ++ 0x22 :: tail)) = .ok (cs, rest) →
          rest = bytesOf tail) := by
  constructor
  · constructor
    · intro hb
      rw [hvb] at hb
      simp at hb
    · rintro ⟨cs, hcs⟩
      rw [hscan] at hcs
      simp only [scanCons] at hcs
      rw [okCons_nc hnc] at hcs
      simp at hcs
  · intro cs rest h
    rw [hscan] at h
    simp only [scanCons] at h
    rw [okCons_nc hnc] at h
    simp at h

theorem rawVerdict_scanChars_aux :
    ∀ (n : Nat) (body : List Nat), body.length = n →
      ∀ (tail : List Nat) (p off : Nat),
        (∀ j, j < body.length → body.getD j 0 < 256) →
        BodyShape body →
        (rawVerdictFrom body p = none ↔
          ∃ cs : List Nat,
            scanCharsFrom off (bytesOf (body ++ 0x22 :: tail)) = .ok (cs, bytesOf tail)) ∧
        (∀ (cs : List Nat) (rest : Bytes),
          scanCharsFrom off (bytesOf (body ++ 0x22 :: tail)) = .ok (cs, rest) →
            rest = bytesOf tail) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro body hlen tail p off hbody hshape
    cases body with
    | nil =>
        constructor
        · constructor
          · intro _
            exact ⟨[], by
              rw [List.nil_append, bytesOf_cons, ofNat_22]
              exact scanCharsFrom_quote off (bytesOf tail)⟩
          · rintro ⟨cs, _⟩
            exact rawVerdictFrom_nil p
        · intro cs rest h
          rw [List.nil_append, bytesOf_cons, ofNat_22, scanCharsFrom_quote] at h
          injection h with hpair
          injection hpair with _ hrest
          exact hrest.symm
    | cons hd tl =>
        by_cases hq : hd = 0x22
        · subst hq
          exact (BodyShape_quote hshape).elim
        · by_cases hs : hd = 0x5C
          · subst hs
            cases tl with
            | nil => exact (BodyShape_dangling hshape).elim
            | cons e r1 =>
                have hshape_r1 : BodyShape r1 := BodyShape_escape hshape
                have hbody_r1 : ∀ j, j < r1.length → r1.getD j 0 < 256 := by
                  intro j hj
                  have := hbody (j + 2) (by simp only [List.length_cons]; omega)
                  simpa using this
                have hlt_r1 : r1.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                cases hes : isEscByte e with
                | true =>
                    have he256 : e < 256 := by
                      have := hbody 1 (by simp only [List.length_cons]; omega)
                      simpa using this
                    obtain ⟨c, hv⟩ := escVal_some_of_isEscByte he256 hes
                    have hnc : IsNoncharacter c = false := escVal_noncharacter hv
                    have ih_r1 := ih r1.length hlt_r1 r1 rfl tail (p + 2) (off + 2)
                      hbody_r1 hshape_r1
                    constructor
                    · constructor
                      · intro hb
                        rw [rawVerdictFrom_simple e r1 p hes] at hb
                        obtain ⟨cs, hcs⟩ := (ih_r1.1).mp hb
                        rw [bytesOf_body_two, ofNat_5C]
                        rw [scanCharsFrom_escape off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) c hv]
                        exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                      · rintro ⟨cs, hcs⟩
                        rw [bytesOf_body_two, ofNat_5C] at hcs
                        rw [scanCharsFrom_escape off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) c hv] at hcs
                        obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                        rw [rawVerdictFrom_simple e r1 p hes]
                        exact (ih_r1.1).mpr ⟨cs', hcs'⟩
                    · intro cs rest h
                      rw [bytesOf_body_two, ofNat_5C] at h
                      rw [scanCharsFrom_escape off (UInt8.ofNat e)
                        (bytesOf (r1 ++ 0x22 :: tail)) c hv] at h
                      obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                      exact ih_r1.2 cs' rest hcs'
                | false =>
                    have he256 : e < 256 := by
                      have := hbody 1 (by simp only [List.length_cons]; omega)
                      simpa using this
                    by_cases heu : e = 0x75
                    · subst heu
                      cases r1 with
                      | nil =>
                          obtain ⟨err, herr⟩ := scanCharsFrom_uchar_short off [] tail (by simp)
                          constructor
                          · constructor
                            · intro hb
                              rw [rawVerdictFrom_uchar_ended [] p (by simp)] at hb
                              exact absurd hb (by simp)
                            · rintro ⟨cs, hcs⟩
                              rw [bytesOf_body_esc] at hcs
                              exact absurd hcs (by rw [herr]; simp)
                          · intro cs rest h
                            rw [bytesOf_body_esc] at h
                            exact absurd h (by rw [herr]; simp)
                      | cons h0 r1' =>
                        cases r1' with
                        | nil =>
                            obtain ⟨err, herr⟩ :=
                              scanCharsFrom_uchar_short off [h0] tail (by simp)
                            constructor
                            · constructor
                              · intro hb
                                rw [rawVerdictFrom_uchar_ended [h0] p (by simp)] at hb
                                exact absurd hb (by simp)
                              · rintro ⟨cs, hcs⟩
                                rw [bytesOf_body_esc] at hcs
                                exact absurd hcs (by rw [herr]; simp)
                            · intro cs rest h
                              rw [bytesOf_body_esc] at h
                              exact absurd h (by rw [herr]; simp)
                        | cons h1 r1'' =>
                          cases r1'' with
                          | nil =>
                              obtain ⟨err, herr⟩ :=
                                scanCharsFrom_uchar_short off [h0, h1] tail (by simp)
                              constructor
                              · constructor
                                · intro hb
                                  rw [rawVerdictFrom_uchar_ended [h0, h1] p (by simp)] at hb
                                  exact absurd hb (by simp)
                                · rintro ⟨cs, hcs⟩
                                  rw [bytesOf_body_esc] at hcs
                                  exact absurd hcs (by rw [herr]; simp)
                              · intro cs rest h
                                rw [bytesOf_body_esc] at h
                                exact absurd h (by rw [herr]; simp)
                          | cons h2 r1''' =>
                            cases r1''' with
                            | nil =>
                                obtain ⟨err, herr⟩ :=
                                  scanCharsFrom_uchar_short off [h0, h1, h2] tail (by simp)
                                constructor
                                · constructor
                                  · intro hb
                                    rw [rawVerdictFrom_uchar_ended [h0, h1, h2] p
                                      (by simp)] at hb
                                    exact absurd hb (by simp)
                                  · rintro ⟨cs, hcs⟩
                                    rw [bytesOf_body_esc] at hcs
                                    exact absurd hcs (by rw [herr]; simp)
                                · intro cs rest h
                                  rw [bytesOf_body_esc] at h
                                  exact absurd h (by rw [herr]; simp)
                            | cons h3 rest2 =>
                                have hb2 : h0 < 256 := by
                                  have := hbody 2 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb3 : h1 < 256 := by
                                  have := hbody 3 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb4 : h2 < 256 := by
                                  have := hbody 4 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb5 : h3 < 256 := by
                                  have := hbody 5 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hbody_rest2 : ∀ j, j < rest2.length →
                                    rest2.getD j 0 < 256 := by
                                  intro j hj
                                  have := hbody (j + 6) (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hlt_rest2 : rest2.length < n := by
                                  simp only [List.length_cons] at hlen ⊢
                                  omega
                                cases hxc : hex4Nat h0 h1 h2 h3 with
                                | none =>
                                    have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1)
                                        (UInt8.ofNat h2) (UInt8.ofNat h3) = none :=
                                      hex4Nat_none_raw hb2 hb3 hb4 hb5 hxc
                                    constructor
                                    · constructor
                                      · intro hb
                                        rw [rawVerdictFrom_uchar_badHex hxc] at hb
                                        exact absurd hb (by simp)
                                      · rintro ⟨cs, hcs⟩
                                        rw [bytesOf_body_u] at hcs
                                        rw [scanCharsFrom_uchar_badHex off (UInt8.ofNat h0)
                                          (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                          (bytesOf (rest2 ++ 0x22 :: tail)) hxU] at hcs
                                        exact absurd hcs (by simp)
                                    · intro cs rest h
                                      rw [bytesOf_body_u] at h
                                      rw [scanCharsFrom_uchar_badHex off (UInt8.ofNat h0)
                                        (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                        (bytesOf (rest2 ++ 0x22 :: tail)) hxU] at h
                                      exact absurd h (by simp)
                                | some c =>
                                    have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1)
                                        (UInt8.ofNat h2) (UInt8.ofNat h3) = some c :=
                                      hex4Nat_some_raw hb2 hb3 hb4 hb5 hxc
                                    have hshape_rest2 : BodyShape rest2 := by
                                      obtain ⟨⟨ha22, ha5C⟩, ⟨hb22', hb5C⟩,
                                        ⟨hc22, hc5C⟩, ⟨hd22, hd5C⟩⟩ :=
                                        hex4Nat_digit_ne hxc
                                      exact BodyShape_skip4 hshape_r1 ha22 ha5C hb22' hb5C
                                        hc22 hc5C hd22 hd5C
                                    by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                                    · by_cases hshape2 : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                        rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                      · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hshape2
                                        have hl8 : l0 < 256 := by
                                          have := hbody 8 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl9 : l1 < 256 := by
                                          have := hbody 9 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl10 : l2 < 256 := by
                                          have := hbody 10 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl11 : l3 < 256 := by
                                          have := hbody 11 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hbody_rest3 : ∀ j, j < rest3.length →
                                            rest3.getD j 0 < 256 := by
                                          intro j hj
                                          have := hbody (j + 12)
                                            (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hlt_rest3 : rest3.length < n := by
                                          simp only [List.length_cons] at hlen ⊢
                                          omega
                                        cases hy4 : hex4Nat l0 l1 l2 l3 with
                                        | none =>
                                            have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                (UInt8.ofNat l2) (UInt8.ofNat l3) = none :=
                                              hex4Nat_none_raw hl8 hl9 hl10 hl11 hy4
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [rawVerdictFrom_pair_badHex hxc hhi hy4] at hb
                                                exact absurd hb (by simp)
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_pair] at hcs
                                                rw [scanCharsFrom_pair_badHex off
                                                  (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                  (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                  (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                  (bytesOf (rest3 ++ 0x22 :: tail)) c
                                                  hxU hhi hyU] at hcs
                                                exact absurd hcs (by simp)
                                            · intro cs rest h
                                              rw [bytesOf_body_pair] at h
                                              rw [scanCharsFrom_pair_badHex off
                                                (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                (bytesOf (rest3 ++ 0x22 :: tail)) c
                                                hxU hhi hyU] at h
                                              exact absurd h (by simp)
                                        | some lo =>
                                            by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                            · have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3) = some lo :=
                                                hex4Nat_some_raw hl8 hl9 hl10 hl11 hy4
                                              cases hnc : IsNoncharacter
                                                  (0x10000 + (c - 0xD800) * 0x400 +
                                                    (lo - 0xDC00)) with
                                              | true =>
                                                  constructor
                                                  · constructor
                                                    · intro hb
                                                      rw [rawVerdictFrom_pair_noncharacter hxc hhi
                                                        hy4 hlo hnc] at hb
                                                      exact absurd hb (by simp)
                                                    · rintro ⟨cs, hcs⟩
                                                      rw [bytesOf_body_pair] at hcs
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo] at hcs
                                                      simp only [scanCons] at hcs
                                                      rw [okCons_nc hnc] at hcs
                                                      exact absurd hcs (by simp)
                                                  · intro cs rest h
                                                    rw [bytesOf_body_pair] at h
                                                    rw [scanCharsFrom_pair off
                                                      (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                      (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                      (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                      (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                      (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                      (by decide) hxU hyU hhi hlo] at h
                                                    simp only [scanCons] at h
                                                    rw [okCons_nc hnc] at h
                                                    exact absurd h (by simp)
                                              | false =>
                                                  have ih_r3 := ih rest3.length hlt_rest3 rest3
                                                    rfl tail (p + 12) (off + 12) hbody_rest3
                                                    (by
                                                      obtain ⟨⟨ha22, ha5C⟩, ⟨hb22', hb5C⟩,
                                                        ⟨hc22, hc5C⟩, ⟨hd22, hd5C⟩⟩ :=
                                                        hex4Nat_digit_ne hy4
                                                      exact BodyShape_skip4
                                                        (BodyShape_escape hshape_rest2)
                                                        ha22 ha5C hb22' hb5C hc22 hc5C
                                                        hd22 hd5C)
                                                  constructor
                                                  · constructor
                                                    · intro hb
                                                      rw [rawVerdictFrom_pair hxc hhi hy4 hlo
                                                        hnc] at hb
                                                      obtain ⟨cs, hcs⟩ := (ih_r3.1).mp hb
                                                      rw [bytesOf_body_pair]
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo]
                                                      exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                                                    · rintro ⟨cs, hcs⟩
                                                      rw [bytesOf_body_pair] at hcs
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo] at hcs
                                                      obtain ⟨cs', hcs'⟩ :=
                                                        (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                                                      rw [rawVerdictFrom_pair hxc hhi hy4 hlo
                                                        hnc]
                                                      exact (ih_r3.1).mpr ⟨cs', hcs'⟩
                                                  · intro cs rest h
                                                    rw [bytesOf_body_pair] at h
                                                    rw [scanCharsFrom_pair off
                                                      (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                      (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                      (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                      (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                      (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                      (by decide) hxU hyU hhi hlo] at h
                                                    obtain ⟨cs', hcs'⟩ :=
                                                      (okCons_ok_iff hnc (fin := rest)).mp
                                                        ⟨cs, h⟩
                                                    exact ih_r3.2 cs' rest hcs'
                                            · have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3) = some lo :=
                                                hex4Nat_some_raw hl8 hl9 hl10 hl11 hy4
                                              constructor
                                              · constructor
                                                · intro hb
                                                  rw [rawVerdictFrom_pair_badLow hxc hhi hy4
                                                    hlo] at hb
                                                  exact absurd hb (by simp)
                                                · rintro ⟨cs, hcs⟩
                                                  rw [bytesOf_body_pair] at hcs
                                                  rw [scanCharsFrom_pair_badLow off
                                                    (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                    (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                    (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                    (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                    (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                    hxU hhi hyU hlo] at hcs
                                                  exact absurd hcs (by simp)
                                              · intro cs rest h
                                                rw [bytesOf_body_pair] at h
                                                rw [scanCharsFrom_pair_badLow off
                                                  (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                  (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                  (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                  (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                  hxU hhi hyU hlo] at h
                                                exact absurd h (by simp)
                                      · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                            rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                          fun l0 l1 l2 l3 rest3 heq =>
                                            hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩
                                        have hbv := rawVerdictFrom_pair_fail (p := p) hxc hhi hfail
                                        obtain ⟨err, herr⟩ := scanCharsFrom_pair_fail_raw off
                                          (UInt8.ofNat h0) (UInt8.ofNat h1) (UInt8.ofNat h2)
                                          (UInt8.ofNat h3) c hxU hhi rest2 tail hbody_rest2 hfail
                                        constructor
                                        · constructor
                                          · intro hb
                                            rw [hbv] at hb
                                            exact absurd hb (by simp)
                                          · rintro ⟨cs, hcs⟩
                                            rw [bytesOf_body_u] at hcs
                                            exact absurd hcs (by rw [herr]; simp)
                                        · intro cs rest h
                                          rw [bytesOf_body_u] at h
                                          exact absurd h (by rw [herr]; simp)
                                    · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                      · constructor
                                        · constructor
                                          · intro hb
                                            rw [rawVerdictFrom_uchar_low hxc hhi hlo] at hb
                                            exact absurd hb (by simp)
                                          · rintro ⟨cs, hcs⟩
                                            rw [bytesOf_body_u] at hcs
                                            rw [scanCharsFrom_uchar_low off (UInt8.ofNat h0)
                                              (UInt8.ofNat h1) (UInt8.ofNat h2)
                                              (UInt8.ofNat h3)
                                              (bytesOf (rest2 ++ 0x22 :: tail)) c hxU hlo] at hcs
                                            exact absurd hcs (by simp)
                                        · intro cs rest h
                                          rw [bytesOf_body_u] at h
                                          rw [scanCharsFrom_uchar_low off (UInt8.ofNat h0)
                                            (UInt8.ofNat h1) (UInt8.ofNat h2)
                                            (UInt8.ofNat h3)
                                            (bytesOf (rest2 ++ 0x22 :: tail)) c hxU hlo] at h
                                          exact absurd h (by simp)
                                      · cases hnc : IsNoncharacter c with
                                        | true =>
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [rawVerdictFrom_noncharacter hxc hhi hlo
                                                  hnc] at hb
                                                exact absurd hb (by simp)
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_u] at hcs
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo] at hcs
                                                simp only [scanCons] at hcs
                                                rw [okCons_nc hnc] at hcs
                                                exact absurd hcs (by simp)
                                            · intro cs rest h
                                              rw [bytesOf_body_u] at h
                                              rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                (UInt8.ofNat h3)
                                                (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                (by decide) hxU hhi hlo] at h
                                              simp only [scanCons] at h
                                              rw [okCons_nc hnc] at h
                                              exact absurd h (by simp)
                                        | false =>
                                            have ih_r2 := ih rest2.length hlt_rest2 rest2 rfl
                                              tail (p + 6) (off + 6) hbody_rest2 hshape_rest2
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [rawVerdictFrom_uchar hxc hhi hlo hnc] at hb
                                                obtain ⟨cs, hcs⟩ := (ih_r2.1).mp hb
                                                rw [bytesOf_body_u]
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo]
                                                exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_u] at hcs
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo] at hcs
                                                obtain ⟨cs', hcs'⟩ :=
                                                  (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                                                rw [rawVerdictFrom_uchar hxc hhi hlo hnc]
                                                exact (ih_r2.1).mpr ⟨cs', hcs'⟩
                                            · intro cs rest h
                                              rw [bytesOf_body_u] at h
                                              rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                (UInt8.ofNat h3)
                                                (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                (by decide) hxU hhi hlo] at h
                                              obtain ⟨cs', hcs'⟩ :=
                                                (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                                              exact ih_r2.2 cs' rest hcs'
                    · have he256 : e < 256 := by
                        have := hbody 1 (by simp only [List.length_cons]; omega)
                        simpa using this
                      have hesc := escVal_none_raw he256 hes
                      have hene : UInt8.ofNat e ≠ (0x75 : UInt8) := by
                        intro hh
                        apply heu
                        have := (ofNat_eq_toNat (b := e) (x := (0x75 : UInt8))
                          (by omega)).mp hh
                        simpa using this
                      constructor
                      · constructor
                        · intro hb
                          rw [rawVerdictFrom_escape_bad e r1 p hes heu] at hb
                          exact absurd hb (by simp)
                        · rintro ⟨cs, hcs⟩
                          rw [bytesOf_body_two, ofNat_5C] at hcs
                          rw [scanCharsFrom_escape_bad off (UInt8.ofNat e)
                            (bytesOf (r1 ++ 0x22 :: tail)) hesc hene] at hcs
                          exact absurd hcs (by simp)
                      · intro cs rest h
                        rw [bytesOf_body_two, ofNat_5C] at h
                        rw [scanCharsFrom_escape_bad off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) hesc hene] at h
                        exact absurd h (by simp)
          · by_cases hlt20 : hd < 0x20
            · constructor
              · constructor
                · intro hb
                  rw [rawVerdictFrom_control hd tl p hlt20] at hb
                  exact absurd hb (by simp)
                · rintro ⟨cs, hcs⟩
                  rw [bytesOf_body_one] at hcs
                  rw [scanCharsFrom_control off (UInt8.ofNat hd)
                    (bytesOf (tl ++ 0x22 :: tail))
                    (by rw [ofNat_toNat (by omega)]; omega)
                    (by rw [ofNat_toNat (by omega)]; omega)] at hcs
                  exact absurd hcs (by simp)
              · intro cs rest h
                rw [bytesOf_body_one] at h
                rw [scanCharsFrom_control off (UInt8.ofNat hd)
                  (bytesOf (tl ++ 0x22 :: tail))
                  (by rw [ofNat_toNat (by omega)]; omega)
                  (by rw [ofNat_toNat (by omega)]; omega)] at h
                exact absurd h (by simp)
            · by_cases hlt80 : hd < 0x80
              · have hshape_tl : BodyShape tl := BodyShape_ordinary hshape hq hs
                have hbody_tl : ∀ j, j < tl.length → tl.getD j 0 < 256 := by
                  intro j hj
                  have := hbody (j + 1) (by simp only [List.length_cons]; omega)
                  simpa using this
                have hlt_tl : tl.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have ih_tl := ih tl.length hlt_tl tl rfl tail (p + 1) (off + 1) hbody_tl
                  hshape_tl
                have hnc : IsNoncharacter hd = false := noncharacter_of_lt hlt80
                have hq' : UInt8.ofNat hd ≠ (0x22 : UInt8) := by
                  intro hh
                  apply hq
                  have := (ofNat_eq_toNat (b := hd) (x := (0x22 : UInt8))
                    (by omega)).mp hh
                  simpa using this
                have hs' : UInt8.ofNat hd ≠ (0x5C : UInt8) := by
                  intro hh
                  apply hs
                  have := (ofNat_eq_toNat (b := hd) (x := (0x5C : UInt8))
                    (by omega)).mp hh
                  simpa using this
                constructor
                · constructor
                  · intro hb
                    rw [rawVerdictFrom_ascii hd tl p hlt20 hs hlt80] at hb
                    obtain ⟨cs, hcs⟩ := (ih_tl.1).mp hb
                    rw [bytesOf_body_one]
                    rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                      (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                      (ofNat_lt_80 hlt80)
                      (by rw [ofNat_toNat (by omega)]; omega)]
                    rw [ofNat_toNat (by omega)]
                    exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                  · rintro ⟨cs, hcs⟩
                    rw [bytesOf_body_one] at hcs
                    rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                      (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                      (ofNat_lt_80 hlt80)
                      (by rw [ofNat_toNat (by omega)]; omega)] at hcs
                    rw [ofNat_toNat (by omega)] at hcs
                    obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                    rw [rawVerdictFrom_ascii hd tl p hlt20 hs hlt80]
                    exact (ih_tl.1).mpr ⟨cs', hcs'⟩
                · intro cs rest h
                  rw [bytesOf_body_one] at h
                  rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                    (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                    (ofNat_lt_80 hlt80)
                    (by rw [ofNat_toNat (by omega)]; omega)] at h
                  rw [ofNat_toNat (by omega)] at h
                  obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                  exact ih_tl.2 cs' rest hcs'
              · -- a non-ASCII lead is one complete RFC 3629 unit
                have hd256 : hd < 256 := by
                  have := hbody 0 (by simp only [List.length_cons]; omega)
                  simpa using this
                have hshape_tl : BodyShape tl :=
                  BodyShape_ordinary hshape (by omega) (by omega)
                have hrest_tl : ∀ j, j < tl.length → tl.getD j 0 < 256 := by
                  intro j hj
                  have := hbody (j + 1) (by simp only [List.length_cons]; omega)
                  simpa using this
                cases hu : rawUnit hd tl with
                | bad =>
                    obtain ⟨e, he⟩ := rawUnit_bad_scan_error hlt80 hd256 hrest_tl hu
                    constructor
                    · constructor
                      · intro hb
                        rw [rawVerdictFrom_badUTF8 hlt80 hu] at hb
                        simp at hb
                      · rintro ⟨cs, hcs⟩
                        rw [he] at hcs
                        simp at hcs
                    · intro cs rest h
                      rw [he] at h
                      simp at h
                | ok cp w =>
                    have hw := rawUnit_ok_width hlt80 hu
                    rcases hw with ⟨hw2, hw4⟩
                    have hwcases : w = 2 ∨ w = 3 ∨ w = 4 := by omega
                    rcases hwcases with rfl | rfl | rfl
                    · -- width 2
                      obtain ⟨b1, rest1, rfl, hbr1, hbr2, h1a, h1b, hcp⟩ :=
                        rawUnit_ok_two_shape hlt80 hu
                      have hb1 : b1 < 256 := by simpa using hrest_tl 0 (by simp)
                      have hbody_r1 : ∀ j, j < rest1.length → rest1.getD j 0 < 256 := by
                        intro j hj
                        have := hrest_tl (j + 1) (by simp only [List.length_cons]; omega)
                        simpa using this
                      have hlt_r1 : rest1.length < n := by
                        simp only [List.length_cons] at hlen ⊢
                        omega
                      have hshape_r1 : BodyShape rest1 :=
                        BodyShape_ordinary hshape_tl (by omega) (by omega)
                      have ih_r1 := ih rest1.length hlt_r1 rest1 rfl tail (p + 2) (off + 2)
                        hbody_r1 hshape_r1
                      have hscan : scanCharsFrom off
                          (bytesOf ((hd :: b1 :: rest1) ++ 0x22 :: tail)) =
                          scanCons off (off + 2) cp (bytesOf (rest1 ++ 0x22 :: tail)) := by
                        rw [rawUnit_scan_two (b := hd) (b1 := b1) (rest1 := rest1)
                          (tail := tail) (off := off) hd256 hb1 ⟨hbr1, hbr2⟩ ⟨h1a, h1b⟩]
                        rw [← hcp]
                      cases hnc : IsNoncharacter cp with
                      | true =>
                          exact rawStep_noncharacter hnc
                            (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                      | false =>
                          exact rawStep_clean hnc
                            (by simpa using (rawVerdictFrom_utf8_ok (b := hd) (cp := cp)
                              (w := 2) (rest := b1 :: rest1) (p := p) hlt80 hu hnc))
                            hscan ih_r1
                    · -- width 3
                      rcases rawUnit_ok_three_shape hlt80 hu with
                        ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                        ⟨hbr1, hbr2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                        ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
                        ⟨hbr1, hbr2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
                      · -- E0
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hbody_r2 : ∀ j, j < rest2.length → rest2.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 2) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r2 : rest2.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r2 : BodyShape rest2 :=
                          BodyShape_ordinary (BodyShape_ordinary hshape_tl
                            (by omega) (by omega)) (by omega) (by omega)
                        have ih_r2 := ih rest2.length hlt_r2 rest2 rfl tail (p + 3) (off + 3)
                          hbody_r2 hshape_r2
                        have hscan : scanCharsFrom off
                            (bytesOf ((0xE0 :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
                            scanCons off (off + 3) cp (bytesOf (rest2 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_e0 (b1 := b1) (b2 := b2) (rest2 := rest2)
                            (tail := tail) (off := off) hb1 hb2 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := 0xE0) (cp := cp)
                                (w := 3) (rest := b1 :: b2 :: rest2) (p := p) hlt80 hu hnc))
                              hscan ih_r2
                      · -- E1..EC
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hbody_r2 : ∀ j, j < rest2.length → rest2.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 2) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r2 : rest2.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r2 : BodyShape rest2 :=
                          BodyShape_ordinary (BodyShape_ordinary hshape_tl
                            (by omega) (by omega)) (by omega) (by omega)
                        have ih_r2 := ih rest2.length hlt_r2 rest2 rfl tail (p + 3) (off + 3)
                          hbody_r2 hshape_r2
                        have hscan : scanCharsFrom off
                            (bytesOf ((hd :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
                            scanCons off (off + 3) cp (bytesOf (rest2 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_e1ec (b := hd) (b1 := b1) (b2 := b2)
                          (rest2 := rest2) (tail := tail) (off := off) hd256 hb1 hb2
                          ⟨hbr1, hbr2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := hd) (cp := cp)
                                (w := 3) (rest := b1 :: b2 :: rest2) (p := p) hlt80 hu hnc))
                              hscan ih_r2
                      · -- ED
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hbody_r2 : ∀ j, j < rest2.length → rest2.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 2) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r2 : rest2.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r2 : BodyShape rest2 :=
                          BodyShape_ordinary (BodyShape_ordinary hshape_tl
                            (by omega) (by omega)) (by omega) (by omega)
                        have ih_r2 := ih rest2.length hlt_r2 rest2 rfl tail (p + 3) (off + 3)
                          hbody_r2 hshape_r2
                        have hscan : scanCharsFrom off
                            (bytesOf ((0xED :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
                            scanCons off (off + 3) cp (bytesOf (rest2 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_ed (b1 := b1) (b2 := b2) (rest2 := rest2)
                            (tail := tail) (off := off) hb1 hb2 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := 0xED) (cp := cp)
                                (w := 3) (rest := b1 :: b2 :: rest2) (p := p) hlt80 hu hnc))
                              hscan ih_r2
                      · -- EE..EF
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hbody_r2 : ∀ j, j < rest2.length → rest2.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 2) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r2 : rest2.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r2 : BodyShape rest2 :=
                          BodyShape_ordinary (BodyShape_ordinary hshape_tl
                            (by omega) (by omega)) (by omega) (by omega)
                        have ih_r2 := ih rest2.length hlt_r2 rest2 rfl tail (p + 3) (off + 3)
                          hbody_r2 hshape_r2
                        have hscan : scanCharsFrom off
                            (bytesOf ((hd :: b1 :: b2 :: rest2) ++ 0x22 :: tail)) =
                            scanCons off (off + 3) cp (bytesOf (rest2 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_eeef (b := hd) (b1 := b1) (b2 := b2)
                          (rest2 := rest2) (tail := tail) (off := off) hd256 hb1 hb2
                          ⟨hbr1, hbr2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := hd) (cp := cp)
                                (w := 3) (rest := b1 :: b2 :: rest2) (p := p) hlt80 hu hnc))
                              hscan ih_r2
                    · -- width 4
                      rcases rawUnit_ok_four_shape hlt80 hu with
                        ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                        ⟨hbr1, hbr2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
                        ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
                      · -- F0
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hb3 : b3 < 256 := by
                          simpa using hrest_tl 2 (by simp only [List.length_cons]; omega)
                        have hbody_r3 : ∀ j, j < rest3.length → rest3.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 3) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r3 : rest3.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r3 : BodyShape rest3 :=
                          BodyShape_ordinary (BodyShape_ordinary (BodyShape_ordinary
                            hshape_tl (by omega) (by omega)) (by omega) (by omega))
                            (by omega) (by omega)
                        have ih_r3 := ih rest3.length hlt_r3 rest3 rfl tail (p + 4) (off + 4)
                          hbody_r3 hshape_r3
                        have hscan : scanCharsFrom off
                            (bytesOf ((0xF0 :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
                            scanCons off (off + 4) cp (bytesOf (rest3 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_f0 (b1 := b1) (b2 := b2) (b3 := b3)
                          (rest3 := rest3) (tail := tail) (off := off) hb1 hb2 hb3
                          ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := 0xF0) (cp := cp)
                                (w := 4) (rest := b1 :: b2 :: b3 :: rest3) (p := p) hlt80 hu hnc))
                              hscan ih_r3
                      · -- F1..F3
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hb3 : b3 < 256 := by
                          simpa using hrest_tl 2 (by simp only [List.length_cons]; omega)
                        have hbody_r3 : ∀ j, j < rest3.length → rest3.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 3) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r3 : rest3.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r3 : BodyShape rest3 :=
                          BodyShape_ordinary (BodyShape_ordinary (BodyShape_ordinary
                            hshape_tl (by omega) (by omega)) (by omega) (by omega))
                            (by omega) (by omega)
                        have ih_r3 := ih rest3.length hlt_r3 rest3 rfl tail (p + 4) (off + 4)
                          hbody_r3 hshape_r3
                        have hscan : scanCharsFrom off
                            (bytesOf ((hd :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
                            scanCons off (off + 4) cp (bytesOf (rest3 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_f1f3 (b := hd) (b1 := b1) (b2 := b2) (b3 := b3)
                          (rest3 := rest3) (tail := tail) (off := off) hd256 hb1 hb2 hb3
                          ⟨hbr1, hbr2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := hd) (cp := cp)
                                (w := 4) (rest := b1 :: b2 :: b3 :: rest3) (p := p) hlt80 hu hnc))
                              hscan ih_r3
                      · -- F4
                        have hb1 : b1 < 256 := by
                          simpa using hrest_tl 0 (by simp only [List.length_cons]; omega)
                        have hb2 : b2 < 256 := by
                          simpa using hrest_tl 1 (by simp only [List.length_cons]; omega)
                        have hb3 : b3 < 256 := by
                          simpa using hrest_tl 2 (by simp only [List.length_cons]; omega)
                        have hbody_r3 : ∀ j, j < rest3.length → rest3.getD j 0 < 256 := by
                          intro j hj
                          have := hrest_tl (j + 3) (by simp only [List.length_cons]; omega)
                          simpa using this
                        have hlt_r3 : rest3.length < n := by
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        have hshape_r3 : BodyShape rest3 :=
                          BodyShape_ordinary (BodyShape_ordinary (BodyShape_ordinary
                            hshape_tl (by omega) (by omega)) (by omega) (by omega))
                            (by omega) (by omega)
                        have ih_r3 := ih rest3.length hlt_r3 rest3 rfl tail (p + 4) (off + 4)
                          hbody_r3 hshape_r3
                        have hscan : scanCharsFrom off
                            (bytesOf ((0xF4 :: b1 :: b2 :: b3 :: rest3) ++ 0x22 :: tail)) =
                            scanCons off (off + 4) cp (bytesOf (rest3 ++ 0x22 :: tail)) := by
                          rw [rawUnit_scan_f4 (b1 := b1) (b2 := b2) (b3 := b3)
                          (rest3 := rest3) (tail := tail) (off := off) hb1 hb2 hb3
                          ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]
                          rw [← hcp]
                        cases hnc : IsNoncharacter cp with
                        | true =>
                            exact rawStep_noncharacter hnc
                              (rawVerdictFrom_utf8_noncharacter hlt80 hu hnc) hscan
                        | false =>
                            exact rawStep_clean hnc
                              (by simpa using (rawVerdictFrom_utf8_ok (b := 0xF4) (cp := cp)
                                (w := 4) (rest := b1 :: b2 :: b3 :: rest3) (p := p) hlt80 hu hnc))
                              hscan ih_r3
/-! ## The span-level F4 theorems -/

/-- On a raw span, the raw decision accepts exactly when the scanner accepts. -/
theorem rawVerdict_scanCharsFrom_span {doc : List Nat} {n quote close : Nat}
    (h : RawSpanOk doc n quote close) :
    rawVerdict doc quote close = none ↔
      ∃ cs : List Nat,
        scanCharsFrom 0 ((docView doc n).drop (quote + 1)) =
          .ok (cs, (docView doc n).drop (close + 1)) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hbytes⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdoclen : close < doc.length := by omega
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  have hL : (docView doc n).drop (quote + 1) =
      bytesOf (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop, hdecomp]
  have hR : (docView doc n).drop (close + 1) =
      bytesOf ((doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop]
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hspanEq : spanFrom (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1))
      (quote + 1) = some ((quote + 1) + (bodyList doc quote close).length) := by
    have hsa := hspanAt
    unfold spanAt at hsa
    have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
        (doc.take n).drop (quote + 1) := by
      rw [List.drop_take]
    rw [htake, hdecomp] at hsa
    have hsum : (quote + 1) + (close - (quote + 1)) = close := by omega
    rw [hbodyLen, hsum]
    exact hsa
  have hbody : ∀ j, j < (bodyList doc quote close).length →
      (bodyList doc quote close).getD j 0 < 256 := by
    intro j hj
    rw [bodyList_getD (by omega)]
    exact hbytes _ (by omega)
  have hshape := bodyShape_of_span (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) hspanEq
  have hcore := rawVerdict_scanChars_aux (bodyList doc quote close).length
    (bodyList doc quote close) rfl ((doc.take n).drop (close + 1)) (quote + 1) 0 hbody hshape
  show rawVerdictFrom (bodyList doc quote close) (quote + 1) = none ↔
    ∃ cs, scanCharsFrom 0 ((docView doc n).drop (quote + 1)) =
      .ok (cs, (docView doc n).drop (close + 1))
  rw [hL, hR]
  exact hcore.1

/-- Any accepting scan on a raw span stops after the closing quote. -/
theorem rawVerdict_scanCharsFrom_span_stop {doc : List Nat} {n quote close : Nat}
    (h : RawSpanOk doc n quote close) :
    ∀ (cs : List Nat) (rest : Bytes),
      scanCharsFrom 0 ((docView doc n).drop (quote + 1)) = .ok (cs, rest) →
        rest = (docView doc n).drop (close + 1) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hbytes⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdoclen : close < doc.length := by omega
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  have hL : (docView doc n).drop (quote + 1) =
      bytesOf (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop, hdecomp]
  have hR : (docView doc n).drop (close + 1) =
      bytesOf ((doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop]
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hspanEq : spanFrom (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1))
      (quote + 1) = some ((quote + 1) + (bodyList doc quote close).length) := by
    have hsa := hspanAt
    unfold spanAt at hsa
    have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
        (doc.take n).drop (quote + 1) := by
      rw [List.drop_take]
    rw [htake, hdecomp] at hsa
    have hsum : (quote + 1) + (close - (quote + 1)) = close := by omega
    rw [hbodyLen, hsum]
    exact hsa
  have hbody : ∀ j, j < (bodyList doc quote close).length →
      (bodyList doc quote close).getD j 0 < 256 := by
    intro j hj
    rw [bodyList_getD (by omega)]
    exact hbytes _ (by omega)
  have hshape := bodyShape_of_span (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) hspanEq
  have hcore := rawVerdict_scanChars_aux (bodyList doc quote close).length
    (bodyList doc quote close) rfl ((doc.take n).drop (close + 1)) (quote + 1) 0 hbody hshape
  intro cs rest hcs
  rw [hR]
  rw [hL] at hcs
  exact hcore.2 cs rest hcs

/-- On a raw span, acceptance is `scanCharsEnd` accepting with the closing stop. -/
theorem rawVerdict_accept_iff_scanCharsEnd
    {doc : List Nat} {n quote close : Nat} (h : RawSpanOk doc n quote close) :
    rawVerdict doc quote close = none ↔
      ∃ cs stop,
        scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) ∧
          stop.val = close + 1 := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hbytes⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hcore := rawVerdict_scanCharsFrom_span hS
  have hstop := rawVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  constructor
  · intro hb
    obtain ⟨cs, hcs⟩ := hcore.mp hb
    obtain ⟨stop, hsc, hdrop⟩ := scanCharsEnd_ok_of_scanCharsFrom
      (bs := docView doc n) (i := quote + 1) (off := 0) (cs := cs) hcs
    exact ⟨cs, stop, hsc, drop_index_eq stop.property (by omega) hdrop⟩
  · rintro ⟨cs, stop, hsc, hstopv⟩
    apply hcore.mpr
    refine ⟨cs, ?_⟩
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    rw [hstopv] at hdrop
    rw [hdrop]
    exact hfrom

/-- On a raw span, acceptance is exactly the strict-character relation. -/
theorem rawVerdict_accept_iff_StrChars
    {doc : List Nat} {n quote close : Nat} (h : RawSpanOk doc n quote close) :
    rawVerdict doc quote close = none ↔
      ∃ cs : List Nat,
        StrChars .strict ((docView doc n).drop (quote + 1)) cs
          ((docView doc n).drop (close + 1)) := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hbytes⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hb := rawVerdict_accept_iff_scanCharsEnd hS
  have hstop := rawVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  constructor
  · intro haccept
    obtain ⟨cs, stop, hsc, hstopv⟩ := hb.mp haccept
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    rw [hstopv] at hdrop
    have hchars : scanChars ((docView doc n).drop (quote + 1)) =
        .ok (cs, (docView doc n).drop (close + 1)) := by
      rw [scanChars_eq]
      rw [hdrop]
      exact hfrom
    exact ⟨cs, (scanChars_iff _ _ _).mp hchars⟩
  · rintro ⟨cs, hchars⟩
    have hsc : scanChars ((docView doc n).drop (quote + 1)) =
        .ok (cs, (docView doc n).drop (close + 1)) :=
      (scanChars_iff _ _ _).mpr hchars
    rw [scanChars_eq] at hsc
    obtain ⟨stop, hscEnd, hdrop⟩ := scanCharsEnd_ok_of_scanCharsFrom
      (bs := docView doc n) (i := quote + 1) (off := 0) (cs := cs) hsc
    apply hb.mpr
    refine ⟨cs, stop, hscEnd, ?_⟩
    exact drop_index_eq stop.property (by omega) hdrop

/-- On a raw span, refusal is exactly the scanner reporting an error. -/
theorem rawVerdict_reject_iff_scanCharsEnd_error
    {doc : List Nat} {n quote close : Nat} (h : RawSpanOk doc n quote close) :
    rawVerdict doc quote close ≠ none ↔
      ∃ e : ScanError, scanCharsEnd (docView doc n) (quote + 1) 0 = .error e := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hbytes⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hb := rawVerdict_accept_iff_scanCharsEnd hS
  have hstop := rawVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  have hOkStop : ∀ (cs : List Nat) (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) → stop.val = close + 1 := by
    intro cs stop hsc
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    have hrest : rest = (docView doc n).drop (close + 1) := hstop cs rest hfrom
    rw [hrest] at hdrop
    exact drop_index_eq stop.property (by omega) hdrop
  constructor
  · intro hne
    cases hsc : scanCharsEnd (docView doc n) (quote + 1) 0 with
    | error e => exact ⟨e, rfl⟩
    | ok p =>
        obtain ⟨cs, stop⟩ := p
        exact absurd (hb.mpr ⟨cs, stop, hsc, hOkStop cs stop hsc⟩) hne
  · rintro ⟨e, he⟩ hbv
    obtain ⟨cs, stop, hsc, hstopv⟩ := hb.mp hbv
    rw [hsc] at he
    exact absurd he (by simp)

/-! ## Kernel-checked witness rows -/

-- Accepting raw bodies: the raw verdict accepts, and the scanner accepts at the
-- closing stop.
example : rawVerdict [0x22, 0xC3, 0xA9, 0x22] 0 3 = none := by
  show rawVerdictFrom [0xC3, 0xA9] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xC3) (rest := [0xA9]) (p := 1)
    (cp := 0xE9) (w := 2) (by decide) (by decide) (by decide)]
  simp
example : (scanCharsEnd (docView [0x22, 0xC3, 0xA9, 0x22] 4) 1 0).isOk = true := by
  decide +kernel
example : (match scanCharsEnd (docView [0x22, 0xC3, 0xA9, 0x22] 4) 1 0 with
    | .ok (_, stop) => stop.val
    | .error _ => 0) = 4 := by decide +kernel

example : rawVerdict [0x22, 0xE2, 0x82, 0xAC, 0x22] 0 4 = none := by
  show rawVerdictFrom [0xE2, 0x82, 0xAC] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xE2) (rest := [0x82, 0xAC]) (p := 1)
    (cp := 0x20AC) (w := 3) (by decide) (by decide) (by decide)]
  simp
example : (scanCharsEnd (docView [0x22, 0xE2, 0x82, 0xAC, 0x22] 5) 1 0).isOk = true := by
  decide +kernel
example : (match scanCharsEnd (docView [0x22, 0xE2, 0x82, 0xAC, 0x22] 5) 1 0 with
    | .ok (_, stop) => stop.val
    | .error _ => 0) = 5 := by decide +kernel

example : rawVerdict [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 0 5 = none := by
  show rawVerdictFrom [0xF0, 0x9F, 0x98, 0x80] 1 = none
  rw [rawVerdictFrom_utf8_ok (b := 0xF0) (rest := [0x9F, 0x98, 0x80]) (p := 1)
    (cp := 0x1F600) (w := 4) (by decide) (by decide) (by decide)]
  simp
example : (scanCharsEnd (docView [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 6) 1 0).isOk =
    true := by decide +kernel
example : (match scanCharsEnd (docView [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 6) 1 0 with
    | .ok (_, stop) => stop.val
    | .error _ => 0) = 6 := by decide +kernel

example : rawVerdict [0x22, 0x61, 0x62, 0x63, 0x22] 0 4 = none := by
  show rawVerdictFrom [0x61, 0x62, 0x63] 1 = none
  rw [rawVerdictFrom_ascii 0x61 [0x62, 0x63] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_ascii 0x62 [0x63] 2 (by decide) (by decide) (by decide),
    rawVerdictFrom_ascii 0x63 [] 3 (by decide) (by decide) (by decide)]
  simp
example : (scanCharsEnd (docView [0x22, 0x61, 0x62, 0x63, 0x22] 5) 1 0).isOk = true := by
  decide +kernel
example : (match scanCharsEnd (docView [0x22, 0x61, 0x62, 0x63, 0x22] 5) 1 0 with
    | .ok (_, stop) => stop.val
    | .error _ => 0) = 5 := by decide +kernel

-- Bad UTF-8: lone continuation, bad continuation, raw surrogate.
example : rawVerdict [0x22, 0x80, 0x22] 0 2 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0x80] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0x80) (rest := []) (p := 1)
    (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0x80, 0x22] 3) 1 0 = .error (.badUTF8 0) := by
  with_unfolding_all rfl
example : rawVerdict [0x22, 0xC3, 0x28, 0x22] 0 3 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0xC3, 0x28] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0xC3) (rest := [0x28]) (p := 1)
    (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0xC3, 0x28, 0x22] 4) 1 0 = .error (.badUTF8 0) := by
  with_unfolding_all rfl
example : rawVerdict [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 = some (.badUTF8, 1) := by
  show rawVerdictFrom [0xED, 0xA0, 0x80] 1 = some (.badUTF8, 1)
  rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 1)
    (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0xED, 0xA0, 0x80, 0x22] 5) 1 0 =
    .error (.badUTF8 0) := by
  with_unfolding_all rfl

-- Raw noncharacter U+FFFE.
example : rawVerdict [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 = some (.noncharacter, 1) := by
  show rawVerdictFrom [0xEF, 0xBF, 0xBE] 1 = some (.noncharacter, 1)
  rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xBF, 0xBE]) (p := 1)
    (cp := 0xFFFE) (w := 3) (by decide) (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5) 1 0 =
    .error (.noncharacter 0) := by
  with_unfolding_all rfl

-- W8/W10/W11/W12: raw verdicts and exact scanner equations.
example : rawVerdict [0x22, 0xEF, 0xB7, 0x90, 0x22] 0 4 = some (.noncharacter, 1) := by
  show rawVerdictFrom [0xEF, 0xB7, 0x90] 1 = some (.noncharacter, 1)
  rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xB7, 0x90]) (p := 1)
    (cp := 0xFDD0) (w := 3) (by decide) (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0xEF, 0xB7, 0x90, 0x22] 5) 1 0 =
    .error (.noncharacter 0) := by
  with_unfolding_all rfl

example : rawVerdict [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x45, 0x22] 0 7 =
    some (.noncharacter, 1) := by
  show rawVerdictFrom [0x5C, 0x75, 0x46, 0x46, 0x46, 0x45] 1 =
    some (.noncharacter, 1)
  rw [rawVerdictFrom_noncharacter (h0 := 0x46) (h1 := 0x46) (h2 := 0x46) (h3 := 0x45)
    (rest2 := []) (pos := 1) (c := 0xFFFE) (by decide) (by decide) (by decide)
    (by decide)]
example : scanCharsEnd (docView [0x22, 0x5C, 0x75, 0x46, 0x46, 0x46, 0x45, 0x22] 8) 1 0 =
    .error (.noncharacter 0) := by
  with_unfolding_all rfl

example : rawVerdict [0x22, 0x61, 0x01, 0x62, 0x22] 0 4 =
    some (.controlCharacter, 2) := by
  show rawVerdictFrom [0x61, 0x01, 0x62] 1 = some (.controlCharacter, 2)
  rw [rawVerdictFrom_ascii 0x61 [0x01, 0x62] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_control 0x01 [0x62] 2 (by decide)]
example : scanCharsEnd (docView [0x22, 0x61, 0x01, 0x62, 0x22] 5) 1 0 =
    .error (.controlCharacter 1) := by
  with_unfolding_all rfl

example : rawVerdict [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 =
    some (.badEscape, 2) := by
  show rawVerdictFrom [0x61, 0x5C, 0x71] 1 = some (.badEscape, 2)
  rw [rawVerdictFrom_ascii 0x61 [0x5C, 0x71] 1 (by decide) (by decide) (by decide),
    rawVerdictFrom_escape_bad 0x71 [] 2 (by decide) (by decide)]
example : scanCharsEnd (docView [0x22, 0x61, 0x5C, 0x71, 0x22] 5) 1 0 =
    .error (.badEscape 1) := by
  with_unfolding_all rfl

-- StrChars witnesses transported through `rawVerdict_accept_iff_StrChars`.

example : ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0xC3, 0xA9, 0x22] 4).drop 1) cs
      ((docView [0x22, 0xC3, 0xA9, 0x22] 4).drop 4) := by
  have hspan : RawSpanOk [0x22, 0xC3, 0xA9, 0x22] 4 0 3 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 => omega
  exact (rawVerdict_accept_iff_StrChars hspan).mp (by
    show rawVerdictFrom [0xC3, 0xA9] 1 = none
    rw [rawVerdictFrom_utf8_ok (b := 0xC3) (rest := [0xA9]) (p := 1)
      (cp := 0xE9) (w := 2) (by decide) (by decide) (by decide)]
    simp)

example : ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0xE2, 0x82, 0xAC, 0x22] 5).drop 1) cs
      ((docView [0x22, 0xE2, 0x82, 0xAC, 0x22] 5).drop 5) := by
  have hspan : RawSpanOk [0x22, 0xE2, 0x82, 0xAC, 0x22] 5 0 4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  exact (rawVerdict_accept_iff_StrChars hspan).mp (by
    show rawVerdictFrom [0xE2, 0x82, 0xAC] 1 = none
    rw [rawVerdictFrom_utf8_ok (b := 0xE2) (rest := [0x82, 0xAC]) (p := 1)
      (cp := 0x20AC) (w := 3) (by decide) (by decide) (by decide)]
    simp)

example : ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 6).drop 1) cs
      ((docView [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 6).drop 6) := by
  have hspan : RawSpanOk [0x22, 0xF0, 0x9F, 0x98, 0x80, 0x22] 6 0 5 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | k + 6 => omega
  exact (rawVerdict_accept_iff_StrChars hspan).mp (by
    show rawVerdictFrom [0xF0, 0x9F, 0x98, 0x80] 1 = none
    rw [rawVerdictFrom_utf8_ok (b := 0xF0) (rest := [0x9F, 0x98, 0x80]) (p := 1)
      (cp := 0x1F600) (w := 4) (by decide) (by decide) (by decide)]
    simp)

example : ¬ ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0x80, 0x22] 3).drop 1) cs
      ((docView [0x22, 0x80, 0x22] 3).drop 3) := by
  have hspan : RawSpanOk [0x22, 0x80, 0x22] 3 0 2 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 => omega
  rintro ⟨cs, hchars⟩
  have hne : rawVerdict [0x22, 0x80, 0x22] 0 2 ≠ none := by
    show rawVerdictFrom [0x80] 1 ≠ none
    rw [rawVerdictFrom_badUTF8 (b := 0x80) (rest := []) (p := 1)
      (by decide) (by decide)]
    simp
  exact hne ((rawVerdict_accept_iff_StrChars hspan).mpr ⟨cs, hchars⟩)

example : ¬ ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0xED, 0xA0, 0x80, 0x22] 5).drop 1) cs
      ((docView [0x22, 0xED, 0xA0, 0x80, 0x22] 5).drop 5) := by
  have hspan : RawSpanOk [0x22, 0xED, 0xA0, 0x80, 0x22] 5 0 4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  rintro ⟨cs, hchars⟩
  have hne : rawVerdict [0x22, 0xED, 0xA0, 0x80, 0x22] 0 4 ≠ none := by
    show rawVerdictFrom [0xED, 0xA0, 0x80] 1 ≠ none
    rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 1)
      (by decide) (by decide)]
    simp
  exact hne ((rawVerdict_accept_iff_StrChars hspan).mpr ⟨cs, hchars⟩)

example : ¬ ∃ cs : List Nat,
    StrChars .strict ((docView [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5).drop 1) cs
      ((docView [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5).drop 5) := by
  have hspan : RawSpanOk [0x22, 0xEF, 0xBF, 0xBE, 0x22] 5 0 4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  rintro ⟨cs, hchars⟩
  have hne : rawVerdict [0x22, 0xEF, 0xBF, 0xBE, 0x22] 0 4 ≠ none := by
    show rawVerdictFrom [0xEF, 0xBF, 0xBE] 1 ≠ none
    rw [rawVerdictFrom_utf8_noncharacter (b := 0xEF) (rest := [0xBF, 0xBE]) (p := 1)
      (cp := 0xFFFE) (w := 3) (by decide) (by decide) (by decide)]
    simp
  exact hne ((rawVerdict_accept_iff_StrChars hspan).mpr ⟨cs, hchars⟩)

#print axioms rawVerdict_scanChars_aux
#print axioms rawVerdict_scanCharsFrom_span
#print axioms rawVerdict_scanCharsFrom_span_stop
#print axioms rawVerdict_accept_iff_scanCharsEnd
#print axioms rawVerdict_accept_iff_StrChars
#print axioms rawVerdict_reject_iff_scanCharsEnd_error

#print axioms rawUnit_ok_cases
#print axioms rawVerdictFrom_nil
#print axioms mapReject_none
#print axioms mapReject_some
#print axioms ofBody_badEscape
#print axioms ofBody_unpairedSurrogate
#print axioms ofBody_controlCharacter
#print axioms ofBody_noncharacter
#print axioms isEscByte_75

end Zjson.ParserProof.StringBytes
