/-
Complete source-level model, interface and denotation statements for the fused
parser's number path (`python/src/zigolean_fused_ext.zig:1093-1384`):

* the `ParserNumberEffects` interface abstracts the DOM numeric/lexeme
  constructors (`newSigned`, `newUnsigned`, `newFloat`, `newBigInt`,
  `newFloatLexeme`) and `Fused.pushBuilt`, with a specification replacing the
  concrete constructor/push contracts;
* `FastNumber`, `digitRun`, `digitValue`, `pow10u`, `pow10`,
  `fastNumberAtSource` and `parseNumberGeneralSource` mirror the source
  branches: 8-byte little-endian digit windows, the 18/19-digit overflow
  accounting, the single-digit and 15-digit fraction paths, exponent parsing
  with the `e < 100000` / `exp_big` cap, the 23-entry IEEE-754 `pow10` table
  from `SourceFormsClosures`, and the exact `bad_number` refusal offsets;
* `fastNumberAtSource` and `parseNumberGeneralSource` are parametrized by
  `leanFloatOps` and linked to the named X3 compiler boundary
  `FloatX3CompilerBoundary leanFloatOps`;
* `parseNumberSource` dispatches the fast result to signed/floating
  construction or the general path and pushes the constructed object through
  `ParserNumberEffects.pushBuilt`;
* `ParseNumberOutcomeDenotes` relates the parser outcome to the
  `ModelFused.numberAt` step and the constructed DOM value.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.ParserSourceCursorAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserDocumentMem
import Zjson.ParserProof.FusedRefinement.ParserScratchPayload
import Zjson.ParserProof.ModelFused.Numbers
import Zjson.ParserProof.ModelFused.NumberLaws
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.BuilderLexemeContracts
import Zjson.MemoryBridge.BuilderByteSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Init.Data.Nat.Bitwise.Lemmas
import Zjson.Theory.ZigSubset.SourceClosure.DigitOps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.Theory.ZigSubset.Encoder
open Zjson.ParserProof.ModelFused

/-! ## Source pins -/

/-- Exact pin and slice-text membership for one of the number helper rows in
`ParserHelperSourcePins`. -/
def ParserNumberSourcePinExact (symbol : String) (startLine endLine : Nat) : Prop :=
  (∃ pin : ParserHelperSourcePin,
    pin ∈ parserHelperSourcePins ∧
      pin.symbol = symbol ∧
      pin.path = "python/src/zigolean_fused_ext.zig" ∧
      pin.startLine = startLine ∧ pin.endLine = endLine ∧
      pin.fileLines = 1749 ∧
      pin.sliceSha256.length = 64 ∧ pin.fileSha256.length = 64) ∧
  (∃ (path text : String),
    (symbol, path, startLine, endLine, text) ∈ parserHelperSourceSliceTexts ∧
      path = "python/src/zigolean_fused_ext.zig" ∧ text ≠ "")

set_option maxRecDepth 100000 in
private theorem parserHelperSourceSliceTexts_nonempty :
    parserHelperSourceSliceTexts.all
      (fun t : String × String × Nat × Nat × String =>
        decide (t.2.2.2.2 ≠ "")) = true := by
  decide

theorem parserNumberFastNumber_pin :
    ParserNumberSourcePinExact "Parser.FastNumber" 1093 1098 := by
  refine ⟨?_, ?_⟩
  · refine ⟨parserHelperSourcePins[5]'(by decide), ?_⟩
    decide
  · have hlt : 5 < parserHelperSourceSliceTexts.length := by decide
    let e : String × String × Nat × Nat × String :=
      parserHelperSourceSliceTexts[5]'hlt
    have hmem : e ∈ parserHelperSourceSliceTexts := List.getElem_mem hlt
    have htuple : ("Parser.FastNumber", "python/src/zigolean_fused_ext.zig",
        1093, 1098, e.2.2.2.2) = e := rfl
    refine ⟨"python/src/zigolean_fused_ext.zig", e.2.2.2.2, ?_, rfl, ?_⟩
    · rw [htuple]
      exact hmem
    · exact of_decide_eq_true
        (List.all_eq_true.mp parserHelperSourceSliceTexts_nonempty e hmem)

theorem parserNumberFastNumberAt_pin :
    ParserNumberSourcePinExact "Parser.fastNumberAt" 1104 1213 := by
  refine ⟨?_, ?_⟩
  · refine ⟨parserHelperSourcePins[6]'(by decide), ?_⟩
    decide
  · have hlt : 6 < parserHelperSourceSliceTexts.length := by decide
    let e : String × String × Nat × Nat × String :=
      parserHelperSourceSliceTexts[6]'hlt
    have hmem : e ∈ parserHelperSourceSliceTexts := List.getElem_mem hlt
    have htuple : ("Parser.fastNumberAt", "python/src/zigolean_fused_ext.zig",
        1104, 1213, e.2.2.2.2) = e := rfl
    refine ⟨"python/src/zigolean_fused_ext.zig", e.2.2.2.2, ?_, rfl, ?_⟩
    · rw [htuple]
      exact hmem
    · exact of_decide_eq_true
        (List.all_eq_true.mp parserHelperSourceSliceTexts_nonempty e hmem)

theorem parserNumberParseNumber_pin :
    ParserNumberSourcePinExact "Parser.parseNumber" 1215 1231 := by
  refine ⟨?_, ?_⟩
  · refine ⟨parserHelperSourcePins[7]'(by decide), ?_⟩
    decide
  · have hlt : 7 < parserHelperSourceSliceTexts.length := by decide
    let e : String × String × Nat × Nat × String :=
      parserHelperSourceSliceTexts[7]'hlt
    have hmem : e ∈ parserHelperSourceSliceTexts := List.getElem_mem hlt
    have htuple : ("Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
        1215, 1231, e.2.2.2.2) = e := rfl
    refine ⟨"python/src/zigolean_fused_ext.zig", e.2.2.2.2, ?_, rfl, ?_⟩
    · rw [htuple]
      exact hmem
    · exact of_decide_eq_true
        (List.all_eq_true.mp parserHelperSourceSliceTexts_nonempty e hmem)

theorem parserNumberParseNumberGeneral_pin :
    ParserNumberSourcePinExact "Parser.parseNumberGeneral" 1233 1384 := by
  refine ⟨?_, ?_⟩
  · refine ⟨parserHelperSourcePins[8]'(by decide), ?_⟩
    decide
  · have hlt : 8 < parserHelperSourceSliceTexts.length := by decide
    let e : String × String × Nat × Nat × String :=
      parserHelperSourceSliceTexts[8]'hlt
    have hmem : e ∈ parserHelperSourceSliceTexts := List.getElem_mem hlt
    have htuple : ("Parser.parseNumberGeneral", "python/src/zigolean_fused_ext.zig",
        1233, 1384, e.2.2.2.2) = e := rfl
    refine ⟨"python/src/zigolean_fused_ext.zig", e.2.2.2.2, ?_, rfl, ?_⟩
    · rw [htuple]
      exact hmem
    · exact of_decide_eq_true
        (List.all_eq_true.mp parserHelperSourceSliceTexts_nonempty e hmem)

theorem parserNumberSourcePins_exact :
    parserHelperSourcePins.length = 9 ∧
    parserHelperSourceSliceTexts.length = 9 ∧
    ParserNumberSourcePinExact "Parser.FastNumber" 1093 1098 ∧
    ParserNumberSourcePinExact "Parser.fastNumberAt" 1104 1213 ∧
    ParserNumberSourcePinExact "Parser.parseNumber" 1215 1231 ∧
    ParserNumberSourcePinExact "Parser.parseNumberGeneral" 1233 1384 := by
  exact ⟨by decide, by decide, parserNumberFastNumber_pin,
    parserNumberFastNumberAt_pin, parserNumberParseNumber_pin,
    parserNumberParseNumberGeneral_pin⟩

/-! ## Number tables -/

/-- The source `pow10u` table (`python/src/zigolean_fused_ext.zig:177`). -/
def pow10uTable : List Nat :=
  [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000]

def pow10u (k : Nat) : Nat := pow10uTable.getD k 0

/-- The 23-entry source `pow10` f64 table, tied to the pinned source-denoted
table in `SourceFormsClosures`. -/
def pow10 (k : Nat) : Float := pow10FusedFloats.getD k 0

/-- The bits of the `pow10` table entry against `pow10FusedBits`. -/
def pow10Bits (k : Nat) : UInt64 :=
  UInt64.ofNat (pow10FusedBits.getD k 0)

theorem parserNumberPow10Table_binding :
    pow10FusedBits.length = 23 ∧
    pow10FusedFloats.length = 23 ∧
    pow10FusedFloats = pow10FusedBits.map
      (fun bits => Float.ofBits (UInt64.ofNat bits)) ∧
    (∀ k : Nat, k < 23 → pow10 k = pow10FusedFloats.getD k 0) ∧
    (∀ k : Nat, k < 23 →
      pow10 k = Float.ofBits (UInt64.ofNat (pow10FusedBits.getD k 0))) := by
  have hieee := pow10Fused_bits_are_ieee
  refine ⟨hieee.2.1, hieee.1, hieee.2.2, ?_, ?_⟩
  · intro k _hk
    rfl
  · intro k hk
    have hk' : k < pow10FusedBits.length := by
      rw [hieee.2.1]
      exact hk
    unfold pow10 List.getD
    rw [hieee.2.2, List.getElem?_map, List.getElem?_eq_getElem hk']
    rfl

theorem parserNumberPow10SourceTable_denotation :
    (evalItemVal [] pow10FusedInitItem).bind CVal.toTableVal? =
      some pow10FusedTable.value := by
  exact pow10Fused_source_init_denotation

/-! ## Source digit-window helpers -/

def u64Max : Nat := 2 ^ 64 - 1

def parserNumberByte (d : Bytes) (i : Nat) : UInt8 :=
  (d[i]?).getD 0

/-- The source `DigitRun` record (`x` holding `v - '0'` per byte, `len`
counting leading digits). -/
structure DigitRun where
  x : UInt64
  len : Nat
deriving Repr

/-- The source `digitRun` word scan, reusing the source-encoded model in
`SourceClosure.DigitOps` (`digitRunX`, `digitRunH`, `digitRunLen`). -/
def digitRun (v : UInt64) : DigitRun :=
  { x := UInt64.ofNat (digitRunX v.toNat), len := digitRunLen v.toNat }

/-- The source `digitValue` bit-trick conversion, reusing the source-encoded
model in `SourceClosure.DigitOps` (`digitValueModel`). -/
def digitValue (x : UInt64) (len : Nat) : UInt64 :=
  UInt64.ofNat (digitValueModel x.toNat len)

/-- The semantic decimal value of the first `len` bytes at `i`. -/
def digitWindowValue (d : Bytes) (i len : Nat) : Nat :=
  (List.range len).foldl
    (fun acc k => acc * 10 + ((parserNumberByte d (i + k)).toNat - 0x30)) 0

/-- The little-endian eight-byte word load from the document. -/
def loadU64LE (d : Bytes) (i : Nat) : UInt64 :=
  let sum := (List.range 8).foldl
    (fun acc k =>
      acc + ((parserNumberByte d (i + k)).toNat) * 2 ^ (8 * k)) 0
  UInt64.ofNat (sum % 2 ^ 64)

private theorem digitWindowValue_succ (d : Bytes) (i len : Nat) :
    digitWindowValue d i (len + 1) =
      digitWindowValue d i len * 10 +
        ((parserNumberByte d (i + len)).toNat - 0x30) := by
  unfold digitWindowValue
  change (List.range (Nat.succ len)).foldl
      (fun acc k => acc * 10 + ((parserNumberByte d (i + k)).toNat - 0x30)) 0 =
    (List.range len).foldl
      (fun acc k => acc * 10 + ((parserNumberByte d (i + k)).toNat - 0x30)) 0 * 10 +
        ((parserNumberByte d (i + len)).toNat - 0x30)
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem nat_add_mul256_mod_2_56 (d q : Nat) (hd : d < 256) :
    (d + 256 * q) % 2 ^ 64 = d + 256 * (q % 2 ^ 56) := by
  have h64 : 2 ^ 64 = 256 * 2 ^ 56 := by decide
  rw [h64]
  have hstep : d + 256 * q =
      d + 256 * (2 ^ 56 * (q / 2 ^ 56) + q % 2 ^ 56) := by
    rw [Nat.div_add_mod q (2 ^ 56)]
  rw [hstep]
  have hrearr :
      d + 256 * (2 ^ 56 * (q / 2 ^ 56) + q % 2 ^ 56) =
        (d + 256 * (q % 2 ^ 56)) + (256 * 2 ^ 56) * (q / 2 ^ 56) := by
    omega
  rw [hrearr]
  rw [Nat.add_mul_mod_self_left (d + 256 * (q % 2 ^ 56))
    (256 * 2 ^ 56) (q / 2 ^ 56)]
  apply Nat.mod_eq_of_lt
  have hmod : q % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt q (by decide)
  omega

private theorem digitRunX_low_byte_mod_digit {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunX (b + 256 * w) % 256 = b - 0x30 := by
  unfold digitRunX
  have hC : 0x3030303030303030 =
      0x30 + 256 * 0x30303030303030 := by decide
  have hC7 : 0x30303030303030 < 2 ^ 56 := by decide
  have h64 : 2 ^ 64 = 256 * 2 ^ 56 := by decide
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  rw [hC]
  have hrew :
      b + 256 * w + 2 ^ 64 - (0x30 + 256 * 0x30303030303030) =
        (b - 0x30) + 256 * (w + 2 ^ 56 - 0x30303030303030) := by
    omega
  rw [hrew]
  rw [Nat.add_mul_mod_self_left (b - 0x30) 256
    (w + 2 ^ 56 - 0x30303030303030)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem digitRunX_byte_digit {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunX (b + 256 * w) =
      (b - 0x30) + 256 * (digitRunX w % 2 ^ 56) := by
  have hC : 0x3030303030303030 =
      0x30 + 256 * 0x30303030303030 := by decide
  have hC7 : 0x30303030303030 < 2 ^ 56 := by decide
  have h64 : 2 ^ 64 = 256 * 2 ^ 56 := by decide
  have hd : b - 0x30 < 256 := by omega
  have hlhs : (b + 256 * w + 2 ^ 64 - 0x3030303030303030) % 2 ^ 64 =
      (b - 0x30) + 256 * ((w + 2 ^ 56 - 0x30303030303030) % 2 ^ 56) := by
    rw [hC, h64]
    have hrew : b + 256 * w + 256 * 2 ^ 56 -
        (0x30 + 256 * 0x30303030303030) =
        (b - 0x30) + 256 * (w + 2 ^ 56 - 0x30303030303030) := by
      omega
    rw [hrew]
    have hlemma := nat_add_mul256_mod_2_56 (b - 0x30)
      (w + 2 ^ 56 - 0x30303030303030) hd
    rw [h64] at hlemma
    exact hlemma
  have hqmod : digitRunX w % 2 ^ 56 =
      (w + 2 ^ 56 - 0x30303030303030) % 2 ^ 56 := by
    unfold digitRunX
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
    rw [hC, h64]
    have hsub : w + 256 * 2 ^ 56 - (0x30 + 256 * 0x30303030303030) =
        (w + 2 ^ 56 - 0x30303030303030) + 2 ^ 56 * 207 := by
      omega
    rw [hsub]
    rw [Nat.add_mul_mod_self_left (w + 2 ^ 56 - 0x30303030303030)
      (2 ^ 56) 207]
  calc
    digitRunX (b + 256 * w)
      = (b + 256 * w + 2 ^ 64 - 0x3030303030303030) % 2 ^ 64 := rfl
    _ = (b - 0x30) + 256 * ((w + 2 ^ 56 - 0x30303030303030) % 2 ^ 56) := hlhs
    _ = (b - 0x30) + 256 * (digitRunX w % 2 ^ 56) := by rw [hqmod]

private def digitRunH56 (y : Nat) : Nat :=
  ((y ||| ((y + 0x06060606060606) % 2 ^ 56)) &&& 0xF0F0F0F0F0F0F0)

private theorem digitRunH_digit_div {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunH (b + 256 * w) / 256 =
      digitRunH56 (digitRunX w % 2 ^ 56) := by
  unfold digitRunH digitRunH56
  rw [digitRunX_byte_digit hb0 hb1]
  generalize hdEq : b - 0x30 = d
  generalize hYEq : digitRunX w % 2 ^ 56 = Y
  have hd : d < 250 := by omega
  have hK : 0x0606060606060606 = 6 + 256 * 0x06060606060606 := by decide
  have hM : 0xF0F0F0F0F0F0F0F0 = 0xF0 + 256 * 0xF0F0F0F0F0F0F0 := by decide
  change (((d + 256 * Y) |||
      ((d + 256 * Y + 0x0606060606060606) % 2 ^ 64)) &&&
      0xF0F0F0F0F0F0F0F0) / (2 ^ 8) =
    ((Y ||| ((Y + 0x06060606060606) % 2 ^ 56)) &&&
      0xF0F0F0F0F0F0F0)
  rw [Nat.and_div_two_pow, Nat.or_div_two_pow]
  have h1 : (d + 256 * Y) / 2 ^ 8 = Y := by
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    rw [Nat.add_mul_div_left d Y (by decide : 0 < 256)]
    rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_add Y
  have h2 : ((d + 256 * Y + 0x0606060606060606) % 2 ^ 64) / 2 ^ 8 =
      (Y + 0x06060606060606) % 2 ^ 56 := by
    rw [hK]
    have hA : d + 256 * Y + (6 + 256 * 0x06060606060606) =
        (d + 6) + 256 * (Y + 0x06060606060606) := by omega
    rw [hA]
    have hmod := nat_add_mul256_mod_2_56 (d + 6)
      (Y + 0x06060606060606) (by omega)
    rw [hmod]
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    rw [Nat.add_mul_div_left (d + 6)
      ((Y + 0x06060606060606) % 2 ^ 56) (by decide : 0 < 256)]
    rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_add _
  have h3 : (0xF0F0F0F0F0F0F0F0 : Nat) / 2 ^ 8 = 0xF0F0F0F0F0F0F0 := by
    decide
  rw [h1, h2, h3]

private theorem digitRunH_digit_low_zero {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunH (b + 256 * w) % 256 = 0 := by
  unfold digitRunH
  rw [digitRunX_byte_digit hb0 hb1]
  generalize hdEq : b - 0x30 = d
  generalize hYEq : digitRunX w % 2 ^ 56 = Y
  have hd : d ≤ 9 := by omega
  have hK : 0x0606060606060606 = 6 + 256 * 0x06060606060606 := by decide
  change ((d + 256 * Y |||
      ((d + 256 * Y + 0x0606060606060606) % 2 ^ 64)) &&&
      0xF0F0F0F0F0F0F0F0) % (2 ^ 8) = 0
  rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow]
  have h1 : (d + 256 * Y) % 2 ^ 8 = d := by
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    rw [Nat.add_mul_mod_self_left d 256 Y]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((d + 256 * Y + 0x0606060606060606) % 2 ^ 64) % 2 ^ 8 =
      d + 6 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
    rw [hK]
    have hsum : d + 256 * Y + (6 + 256 * 0x06060606060606) =
        (d + 6) + 256 * (Y + 0x06060606060606) := by omega
    rw [hsum, show (2 : Nat) ^ 8 = 256 by decide]
    rw [Nat.add_mul_mod_self_left (d + 6) 256 (Y + 0x06060606060606)]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (0xF0F0F0F0F0F0F0F0 : Nat) % 2 ^ 8 = 0xF0 := by decide
  rw [h1, h2, h3]
  have hall : (List.range 10).all
      (fun n => (((n ||| (n + 6)) &&& 0xF0) == 0)) = true := by decide
  have hdm : d ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp hall d hdm
  simpa using hb

private theorem digitRunH_eq_256_H56 {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunH (b + 256 * w) =
      256 * digitRunH56 (digitRunX w % 2 ^ 56) := by
  have h0 := @digitRunH_digit_low_zero b w hb0 hb1
  have hdiv := @digitRunH_digit_div b w hb0 hb1
  have hdm := (Nat.div_add_mod (digitRunH (b + 256 * w)) 256).symm
  rwa [hdiv, h0, Nat.add_zero] at hdm

private theorem pow_two_dvd_of_ctzNatAux_ge (n fuel k : Nat)
    (hk : k ≤ fuel)
    (hge : k ≤ Zjson.Theory.ZigSubset.ctzNatAux n fuel) :
    2 ^ k ∣ n := by
  induction k generalizing n fuel with
  | zero => exact ⟨n, (Nat.one_mul n).symm⟩
  | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hodd : ¬ n % 2 = 1 := by
            intro h1
            rw [Zjson.Theory.ZigSubset.ctzNatAux, if_pos h1] at hge
            omega
          have hmod : n % 2 = 0 := by
            have hm := Nat.mod_two_eq_zero_or_one n
            omega
          have hle' : k ≤ fuel := by omega
          have hge' : k ≤
              Zjson.Theory.ZigSubset.ctzNatAux (n / 2) fuel := by
            rw [Zjson.Theory.ZigSubset.ctzNatAux, if_neg hodd] at hge
            omega
          have hdiv := ih (n / 2) fuel hle' hge'
          have hdec := Nat.div_add_mod n 2
          rw [hmod, Nat.add_zero] at hdec
          rcases hdiv with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [show 2 ^ (k + 1) = 2 * 2 ^ k by
            rw [Nat.pow_succ, Nat.mul_comm]]
          calc
            n = 2 * (n / 2) := hdec.symm
            _ = 2 * (2 ^ k * q) := by rw [hq]
            _ = (2 * 2 ^ k) * q := by rw [Nat.mul_assoc]

private theorem ctzNatAux_lt_eight_of_mod_ne {n : Nat}
    (hmod : n % 256 ≠ 0) :
    Zjson.Theory.ZigSubset.ctzNatAux n 64 < 8 := by
  have hnot : ¬ 8 ≤ Zjson.Theory.ZigSubset.ctzNatAux n 64 := by
    intro hge
    have hdvd := pow_two_dvd_of_ctzNatAux_ge n 64 8 (by omega) hge
    rcases hdvd with ⟨q, hq⟩
    have hzero : n % 256 = 0 := by
      rw [hq]
      rw [show (2 ^ 8 : Nat) = 256 by decide]
      exact Nat.mul_mod_right 256 q
    exact hmod hzero
  omega

private theorem digitRunLen_eq_zero_of_H_mod_ne {n : Nat}
    (hmod : digitRunH n % 256 ≠ 0) :
    Zjson.Theory.ZigSubset.SourceClosure.digitRunLen n = 0 := by
  unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
  have hH : digitRunH n ≠ 0 := by
    intro h0
    rw [h0] at hmod
    simp at hmod
  rw [if_neg hH]
  have hlt := ctzNatAux_lt_eight_of_mod_ne hmod
  rw [Nat.div_eq_of_lt hlt]

private theorem digitRunX_eq_add_sub {w : Nat}
    (hw : w < 0x3030303030303030) :
    digitRunX w = w + (2 ^ 64 - 0x3030303030303030) := by
  unfold digitRunX
  have hlt : w + 2 ^ 64 - 0x3030303030303030 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem digitRunX_high_div_ge {w : Nat} (hw : w < 2 ^ 56) :
    0xCF ≤ digitRunX w / 2 ^ 56 := by
  have hD : 2 ^ 64 - 0x3030303030303030 = 0xCFCFCFCFCFCFCFD0 := by decide
  have hsplit : (0xCFCFCFCFCFCFCFD0 : Nat) =
      0xCFCFCFCFCFCFD0 + 2 ^ 56 * 0xCF := by decide
  have hwC : w < 0x3030303030303030 := by omega
  rw [digitRunX_eq_add_sub hwC, hD, hsplit]
  have hrearr : w + (0xCFCFCFCFCFCFD0 + 2 ^ 56 * 0xCF) =
      (0xCFCFCFCFCFCFD0 + w) + 2 ^ 56 * 0xCF := by omega
  rw [hrearr]
  rw [Nat.add_mul_div_left (0xCFCFCFCFCFCFD0 + w) 0xCF
    (by decide : 0 < 2 ^ 56)]
  omega

private theorem ctzNatAux_two_mul (n fuel : Nat) :
    Zjson.Theory.ZigSubset.ctzNatAux (2 * n) (fuel + 1) =
      1 + Zjson.Theory.ZigSubset.ctzNatAux n fuel := by
  have hne : ¬ (2 * n) % 2 = 1 := by omega
  rw [Zjson.Theory.ZigSubset.ctzNatAux, if_neg hne]
  have hdiv : (2 * n) / 2 = n := by
    rw [show 2 * n = 0 + 2 * n by omega]
    rw [Nat.add_mul_div_left 0 n (by decide : 0 < 2)]
    rw [Nat.zero_div, Nat.zero_add]
  rw [hdiv]

private theorem ctzNatAux_pow_two_mul (n k fuel : Nat) :
    Zjson.Theory.ZigSubset.ctzNatAux (2 ^ k * n) (k + fuel) =
      k + Zjson.Theory.ZigSubset.ctzNatAux n fuel := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show 2 ^ (k + 1) * n = 2 * (2 ^ k * n) by
        rw [Nat.pow_succ]
        ac_rfl]
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega]
      rw [ctzNatAux_two_mul (2 ^ k * n) (k + fuel)]
      rw [ih]
      omega

private theorem digitRunH_mod_2_56 (w : Nat) :
    digitRunH w % 2 ^ 56 =
      digitRunH56 (digitRunX w % 2 ^ 56) := by
  unfold digitRunH digitRunH56
  rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  rw [Nat.add_mod]

private theorem two_pow_eight_mul (k : Nat) :
    2 ^ (8 * k) = 256 ^ k := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private def windowNat (d : Bytes) (i n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc k => acc + (parserNumberByte d (i + k)).toNat * 256 ^ k) 0

private theorem loadU64LE_toNat (d : Bytes) (i : Nat) :
    (loadU64LE d i).toNat = windowNat d i 8 % 2 ^ 64 := by
  unfold loadU64LE windowNat
  simp [two_pow_eight_mul, UInt64.ofNat_toNat]

private theorem list_foldl_pointwise {α : Type} (l : List α) (a : Nat)
    (f g : Nat → α → Nat)
    (h : ∀ acc x, f acc x = g acc x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h a x]
      exact ih (g a x)

private theorem list_foldl_congr_of_mem {α : Type} (l : List α) (a : Nat)
    (f g : Nat → α → Nat)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h a x (by simp)]
      exact ih (g a x) (by
        intro acc y hy
        exact h acc y (by simp [hy]))

private theorem foldl_add_scale (b : Nat → Nat) (n a : Nat) :
    (List.range n).foldl
        (fun acc k => acc + b k * 256 ^ (k + 1)) a =
      a + 256 * ((List.range n).foldl
        (fun acc k => acc + b k * 256 ^ k) 0) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih]
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hterm : b n * 256 ^ (n + 1) = 256 * (b n * 256 ^ n) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hterm, Nat.mul_add]
      ac_rfl

private theorem windowNat_step (d : Bytes) (i n : Nat) :
    windowNat d i (n + 1) =
      (parserNumberByte d i).toNat + 256 * windowNat d (i + 1) n := by
  unfold windowNat
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.pow_zero,
    Nat.mul_one, Nat.add_zero]
  have hscale := foldl_add_scale
    (fun k => (parserNumberByte d (i + (k + 1))).toNat) n
    (parserNumberByte d i).toNat
  rw [hscale]
  congr 1
  congr 1
  apply list_foldl_pointwise
  intro acc k
  have hidx : i + (k + 1) = (i + 1) + k := by omega
  rw [hidx]

private theorem windowNat_lt (d : Bytes) (i n : Nat) :
    windowNat d i n < 2 ^ (8 * n) := by
  induction n generalizing i with
  | zero => simp [windowNat]
  | succ n ih =>
      rw [windowNat_step]
      have hb : (parserNumberByte d i).toNat < 256 :=
        (parserNumberByte d i).toNat_lt
      have hw := ih (i + 1)
      have hm := Nat.mul_lt_mul_of_pos_left hw (by decide : 0 < 256)
      have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add,
          show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_comm]
      rw [hpow]
      omega

private theorem windowNat_byte_aux (d : Bytes) (i n k : Nat) (hk : k < n) :
    (windowNat d i n / 256 ^ k) % 256 =
      (parserNumberByte d (i + k)).toNat := by
  induction k generalizing i n with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          rw [windowNat_step]
          rw [Nat.pow_zero, Nat.div_one]
          have hb : (parserNumberByte d i).toNat < 256 :=
            (parserNumberByte d i).toNat_lt
          rw [Nat.add_mul_mod_self_left (parserNumberByte d i).toNat 256
            (windowNat d (i + 1) n)]
          exact Nat.mod_eq_of_lt hb
  | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
          have hk' : k < n := by omega
          rw [windowNat_step]
          have hb : (parserNumberByte d i).toNat < 256 :=
            (parserNumberByte d i).toNat_lt
          have hdiv : ((parserNumberByte d i).toNat +
              256 * windowNat d (i + 1) n) / 256 ^ (k + 1) =
              windowNat d (i + 1) n / 256 ^ k := by
            rw [show 256 ^ (k + 1) = 256 * 256 ^ k by
              rw [Nat.pow_succ, Nat.mul_comm]]
            rw [← Nat.div_div_eq_div_mul]
            have h1 : ((parserNumberByte d i).toNat +
                256 * windowNat d (i + 1) n) / 256 =
                windowNat d (i + 1) n := by
              rw [Nat.add_mul_div_left (parserNumberByte d i).toNat
                (windowNat d (i + 1) n) (by decide : 0 < 256)]
              rw [Nat.div_eq_of_lt hb]
              exact Nat.zero_add _
            rw [h1]
          rw [hdiv]
          have hrec := ih (i + 1) n hk'
          have hidx : i + (k + 1) = (i + 1) + k := by omega
          rw [hidx]
          exact hrec

private theorem loadU64LE_byte (d : Bytes) (i k : Nat) (hk : k < 8) :
    ((loadU64LE d i).toNat / 256 ^ k) % 256 =
      (parserNumberByte d (i + k)).toNat := by
  rw [loadU64LE_toNat]
  have hlt : windowNat d i 8 < 2 ^ 64 := by
    have h := windowNat_lt d i 8
    rwa [show 8 * 8 = 64 by decide] at h
  rw [Nat.mod_eq_of_lt hlt]
  exact windowNat_byte_aux d i 8 k hk

private theorem digitRunH_lt_two_pow (v : Nat) : digitRunH v < 2 ^ 64 := by
  unfold digitRunH
  have hX : digitRunX v < 2 ^ 64 := by
    unfold digitRunX
    exact Nat.mod_lt _ (by decide)
  have hY : (digitRunX v + 0x0606060606060606) % 2 ^ 64 < 2 ^ 64 :=
    Nat.mod_lt _ (by decide)
  have hOr : (digitRunX v |||
      ((digitRunX v + 0x0606060606060606) % 2 ^ 64)) < 2 ^ 64 :=
    Nat.or_lt_two_pow hX hY
  exact and_lt_two_pow 64 _ _ hOr (by decide)

private theorem add_sub_add_right_nat (a b c : Nat) :
    (a + c) - (b + c) = a - b := by omega

private theorem digitRunX_low_byte (b w : Nat) (hb : b < 256) :
    digitRunX (b + 256 * w) % 256 = (b + 208) % 256 := by
  unfold digitRunX
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  have hC : 0x3030303030303030 = 0x30 + 256 * 0x30303030303030 := by decide
  have h64 : 2 ^ 64 = 256 * 2 ^ 56 := by decide
  rw [hC, h64]
  let Q : Nat := w + 2 ^ 56 - 0x30303030303030
  have hC7 : 0x30303030303030 ≤ 2 ^ 56 := by decide
  have hQeq : Q = w + (2 ^ 56 - 0x30303030303030) := by
    dsimp [Q]
    exact Nat.add_sub_assoc hC7 w
  have hrew : b + 256 * w + 256 * 2 ^ 56 -
      (0x30 + 256 * 0x30303030303030) = b + 256 * Q - 0x30 := by
    rw [hQeq]
    have hmul : 256 * 2 ^ 56 =
        256 * (2 ^ 56 - 0x30303030303030) +
          256 * 0x30303030303030 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hC7]
    rw [hmul, Nat.mul_add]
    have hreorder : b + 256 * w +
        (256 * (2 ^ 56 - 0x30303030303030) +
          256 * 0x30303030303030) =
        (b + (256 * w + 256 * (2 ^ 56 - 0x30303030303030))) +
          256 * 0x30303030303030 := by
      ac_rfl
    rw [hreorder]
    exact add_sub_add_right_nat
      (b + (256 * w + 256 * (2 ^ 56 - 0x30303030303030)))
      0x30 (256 * 0x30303030303030)
  rw [hrew]
  by_cases hb30 : 0x30 ≤ b
  · have hsub : b + 256 * Q - 0x30 = (b - 0x30) + 256 * Q := by omega
    rw [hsub, Nat.add_mul_mod_self_left]
    have hmod : (b + 208) % 256 = b - 0x30 := by
      rw [show b + 208 = (b - 0x30) + 256 * 1 by omega,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hmod.symm
  · have hQpos : 1 ≤ Q := by
      have hlt : 0x30303030303030 < 2 ^ 56 := by decide
      have hpos : 1 ≤ 2 ^ 56 - 0x30303030303030 :=
        Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
      rw [hQeq]
      omega
    have hsub : b + 256 * Q - 0x30 =
        (b + 208) + 256 * (Q - 1) := by omega
    rw [hsub, Nat.add_mul_mod_self_left]

private theorem digitRunH_low_byte (b w : Nat) (hb : b < 256) :
    digitRunH (b + 256 * w) % 256 =
      ((((b + 208) % 256) ||| (((b + 208) % 256 + 6) % 256)) &&& 0xF0) := by
  unfold digitRunH
  rw [show (256 : Nat) = 2 ^ 8 by decide]
  rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow]
  have hX : digitRunX (b + 256 * w) % 2 ^ 8 = (b + 208) % 2 ^ 8 := by
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact digitRunX_low_byte b w hb
  have hXK : ((digitRunX (b + 256 * w) + 0x0606060606060606) % 2 ^ 64) %
        2 ^ 8 = (((b + 208) % 2 ^ 8 + 6) % 2 ^ 8) := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
    rw [Nat.add_mod]
    rw [show (0x0606060606060606 : Nat) % 2 ^ 8 = 6 by decide]
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    rw [digitRunX_low_byte b w hb]
  rw [hX, hXK]

set_option maxRecDepth 100000 in
private theorem lowmask_eq_zero_iff (x : Nat) (hx : x < 256) :
    (((x ||| ((x + 6) % 256)) &&& 0xF0) = 0) ↔ x ≤ 9 := by
  have hall : (List.range 256).all (fun n =>
      decide ((((n ||| ((n + 6) % 256)) &&& 0xF0) = 0) ↔ n ≤ 9)) = true := by
    decide
  have hmem : x ∈ List.range 256 := List.mem_range.mpr hx
  have h := List.all_eq_true.mp hall x hmem
  exact of_decide_eq_true h

private theorem digitRunH_low_byte_eq_zero_iff (b w : Nat) (hb : b < 256) :
    digitRunH (b + 256 * w) % 256 = 0 ↔ 0x30 ≤ b ∧ b ≤ 0x39 := by
  rw [digitRunH_low_byte b w hb]
  have hx : ((b + 208) % 256) < 256 := Nat.mod_lt _ (by decide)
  rw [lowmask_eq_zero_iff _ hx]
  have hmod : (b + 208) % 256 =
      if b < 48 then b + 208 else b - 48 := by
    by_cases h48 : b < 48
    · rw [if_pos h48]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg h48]
      rw [show b + 208 = (b - 48) + 256 * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  by_cases h48 : b < 48
  · rw [if_pos h48]
    constructor <;> intro h <;> omega
  · rw [if_neg h48]
    constructor <;> intro h <;> omega

private theorem digitRunH_step_digit {b w : Nat}
    (hb0 : 0x30 ≤ b) (hb1 : b ≤ 0x39) :
    digitRunH (b + 256 * w) = 256 * (digitRunH w % 2 ^ 56) := by
  rw [digitRunH_eq_256_H56 hb0 hb1, ← digitRunH_mod_2_56 w]

private theorem digitRunH_prefix_formula (v j : Nat) (hj : j ≤ 8)
    (hdig : ∀ k : Nat, k < j →
      0x30 ≤ (v / 256 ^ k) % 256 ∧ (v / 256 ^ k) % 256 ≤ 0x39) :
    digitRunH v =
      256 ^ j * (digitRunH (v / 256 ^ j) % 2 ^ (64 - 8 * j)) := by
  induction j generalizing v with
  | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.div_one]
      rw [Nat.mod_eq_of_lt (digitRunH_lt_two_pow v)]
  | succ j ih =>
      let b := v % 256
      let w := v / 256
      have hdm := Nat.div_add_mod v 256
      have hv : v = b + 256 * w := by
        dsimp [b, w]
        omega
      have hbdig : 0x30 ≤ b ∧ b ≤ 0x39 := by
        have h := hdig 0 (by omega)
        simpa [b] using h
      have hstep : digitRunH v = 256 * (digitRunH w % 2 ^ 56) := by
        rw [hv]
        exact digitRunH_step_digit hbdig.1 hbdig.2
      have hdigw : ∀ k : Nat, k < j →
          0x30 ≤ (w / 256 ^ k) % 256 ∧ (w / 256 ^ k) % 256 ≤ 0x39 := by
        intro k hk
        have h := hdig (k + 1) (by omega)
        have hq : w / 256 ^ k = v / 256 ^ (k + 1) := by
          dsimp [w]
          rw [Nat.div_div_eq_div_mul]
          rw [show 256 * 256 ^ k = 256 ^ (k + 1) by
            rw [Nat.pow_succ, Nat.mul_comm]]
        rwa [hq]
      have hih := ih w (by omega) hdigw
      rw [hstep, hih]
      let Q := digitRunH (w / 256 ^ j) % 2 ^ (64 - 8 * j)
      change 256 * ((256 ^ j * Q) % 2 ^ 56) =
        256 ^ (j + 1) *
          (digitRunH (v / 256 ^ (j + 1)) % 2 ^ (64 - 8 * (j + 1)))
      have hpow256 : (2 : Nat) ^ 56 = 256 ^ 7 := by
        rw [show (56 : Nat) = 8 * 7 by decide, two_pow_eight_mul 7]
      have hden : 256 ^ (7 - j) * 256 ^ j = 256 ^ 7 := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hmodmul : (256 ^ j * Q) % 2 ^ 56 =
          256 ^ j * (Q % 256 ^ (7 - j)) := by
        rw [Nat.mul_comm (256 ^ j) Q, hpow256, ← hden,
          Nat.mul_mod_mul_right (256 ^ j) Q (256 ^ (7 - j)),
          Nat.mul_comm (Q % 256 ^ (7 - j)) (256 ^ j)]
      have hwq : w / 256 ^ j = v / 256 ^ (j + 1) := by
        dsimp [w]
        rw [Nat.div_div_eq_div_mul]
        rw [show 256 * 256 ^ j = 256 ^ (j + 1) by
          rw [Nat.pow_succ, Nat.mul_comm]]
      have hdvd : 2 ^ (8 * (7 - j)) ∣ 2 ^ (64 - 8 * j) := by
        apply Nat.pow_dvd_pow 2
        omega
      have hQmod : Q % 256 ^ (7 - j) =
          digitRunH (v / 256 ^ (j + 1)) % 2 ^ (64 - 8 * (j + 1)) := by
        dsimp [Q]
        rw [hwq]
        have hpow1 : 256 ^ (7 - j) = 2 ^ (8 * (7 - j)) :=
          (two_pow_eight_mul (7 - j)).symm
        have hpow2 : 2 ^ (64 - 8 * (j + 1)) = 2 ^ (8 * (7 - j)) := by
          congr 1
          omega
        rw [hpow1, hpow2]
        exact Nat.mod_mod_of_dvd _ hdvd
      rw [hmodmul, hQmod]
      have hpow : 256 ^ (j + 1) = 256 * 256 ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      ac_rfl

private theorem packedPrefix_step (v j : Nat) :
    (List.range (j + 1)).foldl
        (fun acc k => acc + (((v / 256 ^ k) % 256) - 0x30) * 256 ^ k) 0 =
      ((v % 256) - 0x30) +
        256 * ((List.range j).foldl
          (fun acc k => acc + (((v / 256) / 256 ^ k % 256) - 0x30) *
            256 ^ k) 0) := by
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.pow_zero,
    Nat.mul_one, Nat.add_zero, Nat.div_one, Nat.succ_eq_add_one]
  have hscale := foldl_add_scale
    (fun k => (((v / 256 ^ (k + 1)) % 256) - 0x30)) j ((v % 256) - 0x30)
  rw [hscale]
  congr 1
  congr 1
  apply list_foldl_pointwise
  intro acc k
  have hq : (v / 256 ^ (k + 1)) % 256 = ((v / 256) / 256 ^ k) % 256 := by
    rw [Nat.div_div_eq_div_mul]
    rw [show 256 * 256 ^ k = 256 ^ (k + 1) by
      rw [Nat.pow_succ, Nat.mul_comm]]
  rw [hq]

private theorem nat_add_mul256_mod_pow (d q j : Nat) (hd : d < 256) :
    (d + 256 * q) % 256 ^ (j + 1) =
      d + 256 * (q % 256 ^ j) := by
  have hpow : 256 ^ (j + 1) = 256 * 256 ^ j := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hstep : q = 256 ^ j * (q / 256 ^ j) + q % 256 ^ j :=
    (Nat.div_add_mod q (256 ^ j)).symm
  rw [hpow]
  have hrearr : d + 256 * q =
      (d + 256 * (q % 256 ^ j)) +
        (256 * 256 ^ j) * (q / 256 ^ j) := by
    calc d + 256 * q
      = d + 256 * (256 ^ j * (q / 256 ^ j) + q % 256 ^ j) :=
          congrArg (fun x => d + 256 * x) hstep
      _ = d + (256 * (256 ^ j * (q / 256 ^ j)) +
            256 * (q % 256 ^ j)) := by
          rw [Nat.mul_add]
      _ = d + (256 * (q % 256 ^ j) +
            (256 * 256 ^ j) * (q / 256 ^ j)) := by
          rw [← Nat.mul_assoc 256 (256 ^ j) (q / 256 ^ j)]
          ac_rfl
      _ = (d + 256 * (q % 256 ^ j)) +
            (256 * 256 ^ j) * (q / 256 ^ j) := by
          rw [← Nat.add_assoc]
  rw [hrearr, Nat.add_mul_mod_self_left (d + 256 * (q % 256 ^ j))
    (256 * 256 ^ j) (q / 256 ^ j)]
  apply Nat.mod_eq_of_lt
  have hmod : q % 256 ^ j < 256 ^ j :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hlt := Nat.mul_lt_mul_of_pos_left hmod (by decide : 0 < 256)
  omega

private def wordByte (v k : Nat) : Nat := (v / 256 ^ k) % 256

private def packN (a : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc + a k * 256 ^ k) 0

private theorem packN_step (a : Nat → Nat) (n : Nat) :
    packN a (n + 1) = a 0 + 256 * packN (fun k => a (k + 1)) n := by
  unfold packN
  rw [List.range_succ_eq_map]
  simp only [List.foldl_cons, List.foldl_map, Nat.zero_add, Nat.pow_zero,
    Nat.mul_one, Nat.add_zero, Nat.succ_eq_add_one]
  have hscale := foldl_add_scale (fun k => a (k + 1)) n (a 0)
  rw [hscale]

private theorem packN_lt (a : Nat → Nat) (ha : ∀ k, a k < 256) (n : Nat) :
    packN a n < 2 ^ (8 * n) := by
  induction n generalizing a with
  | zero => simp [packN]
  | succ n ih =>
      rw [packN_step]
      have h0 : a 0 < 256 := ha 0
      have hih := ih (fun k => a (k + 1)) (fun k => ha (k + 1))
      have hm := Nat.mul_lt_mul_of_pos_left hih (by decide : 0 < 256)
      have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add,
          show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_comm]
      rw [hpow]
      omega

private theorem packN_testBit (a : Nat → Nat) (ha : ∀ k, a k < 256)
    (n k : Nat) :
    ∀ r : Nat, k < n → r < 8 →
      Nat.testBit (packN a n) (8 * k + r) = Nat.testBit (a k) r := by
  intro r
  induction k generalizing a n with
  | zero =>
      intro hk hr
      cases n with
      | zero => omega
      | succ n =>
          rw [packN_step]
          have h0 : a 0 < 2 ^ 8 := by
            have := ha 0
            rw [show (2 : Nat) ^ 8 = 256 by decide]
            exact this
          rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.add_comm]
          rw [Nat.testBit_two_pow_mul_add (packN (fun k => a (k + 1)) n)
            h0 (8 * 0 + r)]
          simp [Nat.zero_mul, Nat.zero_add, hr]
  | succ k ih =>
      intro hk hr
      cases n with
      | zero => omega
      | succ n =>
          rw [packN_step]
          have h0 : a 0 < 2 ^ 8 := by
            have := ha 0
            rw [show (2 : Nat) ^ 8 = 256 by decide]
            exact this
          rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.add_comm]
          rw [Nat.testBit_two_pow_mul_add (packN (fun k => a (k + 1)) n)
            h0 (8 * (k + 1) + r)]
          rw [if_neg (by omega)]
          rw [show 8 * (k + 1) + r - 8 = 8 * k + r by omega]
          exact ih (fun k => a (k + 1)) (fun j => ha (j + 1)) n
            (by omega) hr

private theorem packN_and (a b : Nat → Nat) (ha : ∀ k, a k < 256)
    (hb : ∀ k, b k < 256) (n : Nat) :
    packN a n &&& packN b n = packN (fun k => a k &&& b k) n := by
  have hab : ∀ k, (a k &&& b k) < 256 := by
    intro k
    have ha8 : a k < 2 ^ 8 := by
      have := ha k
      rwa [show (2 : Nat) ^ 8 = 256 by decide]
    have hb8 : b k < 2 ^ 8 := by
      have := hb k
      rwa [show (2 : Nat) ^ 8 = 256 by decide]
    have h := and_lt_two_pow 8 (a k) (b k) ha8 hb8
    rwa [show (2 : Nat) ^ 8 = 256 by decide] at h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 8 * n
  · have hk : i / 8 < n := by
      apply Nat.div_lt_of_lt_mul
      exact hi
    have hrm : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hdecomp : i = 8 * (i / 8) + i % 8 := by
      exact (Nat.div_add_mod i 8).symm
    rw [hdecomp]
    rw [packN_testBit a ha n (i / 8) (i % 8) hk hrm,
      packN_testBit b hb n (i / 8) (i % 8) hk hrm,
      packN_testBit (fun k => a k &&& b k) hab n (i / 8) (i % 8) hk hrm]
    rw [Nat.testBit_and]
  · have hi' : 8 * n ≤ i := by omega
    have hA : packN a n < 2 ^ i :=
      Nat.lt_of_lt_of_le (packN_lt a ha n)
        (Nat.pow_le_pow_right (by decide) hi')
    have hB : packN b n < 2 ^ i :=
      Nat.lt_of_lt_of_le (packN_lt b hb n)
        (Nat.pow_le_pow_right (by decide) hi')
    have hAB : packN (fun k => a k &&& b k) n < 2 ^ i :=
      Nat.lt_of_lt_of_le (packN_lt (fun k => a k &&& b k) hab n)
        (Nat.pow_le_pow_right (by decide) hi')
    rw [Nat.testBit_lt_two_pow hA, Nat.testBit_lt_two_pow hB,
      Nat.testBit_lt_two_pow hAB]
    rfl

private theorem testBit_div_two_pow (n k i : Nat) :
    (n / 2 ^ k).testBit i = n.testBit (i + k) := by
  induction k generalizing n i with
  | zero => simp
  | succ k ih =>
      have hdiv : n / 2 ^ (k + 1) = (n / 2) / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv, ih (n / 2) i]
      rw [show i + (k + 1) = (i + k) + 1 by omega, Nat.testBit_succ]

private theorem packN_add (a b : Nat → Nat) (n : Nat) :
    packN a n + packN b n = packN (fun k => a k + b k) n := by
  induction n generalizing a b with
  | zero => simp [packN]
  | succ n ih =>
      rw [packN_step a n, packN_step b n,
        packN_step (fun k => a k + b k) n]
      rw [← ih (fun k => a (k + 1)) (fun k => b (k + 1))]
      rw [Nat.mul_add]
      ac_rfl

private theorem packN_mul_left (c : Nat) (a : Nat → Nat) (n : Nat) :
    c * packN a n = packN (fun k => c * a k) n := by
  induction n generalizing a with
  | zero => simp [packN]
  | succ n ih =>
      rw [packN_step a n, packN_step (fun k => c * a k) n]
      rw [Nat.mul_add]
      rw [show c * (256 * packN (fun k => a (k + 1)) n) =
        256 * (c * packN (fun k => a (k + 1)) n) by ac_rfl]
      rw [ih (fun k => a (k + 1))]

private theorem packN_div256 (a : Nat → Nat) (ha : ∀ k, a k < 256) (n : Nat) :
    packN a (n + 1) / 256 = packN (fun k => a (k + 1)) n := by
  rw [packN_step]
  rw [Nat.add_mul_div_left (a 0) (packN (fun k => a (k + 1)) n)
    (by decide : 0 < 256)]
  rw [Nat.div_eq_of_lt (ha 0), Nat.zero_add]

private theorem packN_succ (a : Nat → Nat) (n : Nat) :
    packN a (n + 1) = packN a n + a n * 256 ^ n := by
  unfold packN
  change (List.range (Nat.succ n)).foldl
      (fun acc k => acc + a k * 256 ^ k) 0 =
    (List.range n).foldl (fun acc k => acc + a k * 256 ^ k) 0 +
      a n * 256 ^ n
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem packN_pad_seven (a : Nat → Nat) :
    packN (fun k => if k < 7 then a k else 0) 8 = packN a 7 := by
  let f : Nat → Nat := fun k => if k < 7 then a k else 0
  change packN f 8 = packN a 7
  have hf7 : f 7 = 0 := by simp [f]
  have hf6 : f 6 = a 6 := by simp [f]
  have h6 : packN f 6 = packN a 6 := by
    unfold packN
    apply list_foldl_congr_of_mem
    intro acc k hk
    have hk6 : k < 6 := List.mem_range.mp hk
    have hk7 : k < 7 := by omega
    dsimp [f]
    rw [if_pos hk7]
  rw [show (8 : Nat) = 7 + 1 by decide, packN_succ f 7, hf7, Nat.zero_mul,
    Nat.add_zero, show (7 : Nat) = 6 + 1 by decide, packN_succ f 6, hf6,
    packN_succ a 6, h6]

private theorem packN_div16 (a : Nat → Nat) (ha : ∀ k, a k < 256) :
    packN a 8 / 2 ^ 16 =
      packN (fun k => if k < 6 then a (k + 2) else 0) 8 := by
  let rest := packN (fun k => a (k + 2)) 6
  have hsplit : packN a 8 =
      a 0 + 256 * (a 1 + 256 * rest) := by
    rw [show (8 : Nat) = 7 + 1 by decide, packN_step a 7,
      packN_step (fun k => a (k + 1)) 6]
  rw [hsplit, show (2 : Nat) ^ 16 = 256 * 256 by decide,
    ← Nat.div_div_eq_div_mul]
  have d1 : (a 0 + 256 * (a 1 + 256 * rest)) / 256 =
      a 1 + 256 * rest := by
    rw [Nat.add_mul_div_left (a 0) (a 1 + 256 * rest)
      (by decide : 0 < 256)]
    rw [Nat.div_eq_of_lt (ha 0), Nat.zero_add]
  rw [d1]
  have d2 : (a 1 + 256 * rest) / 256 = rest := by
    rw [Nat.add_mul_div_left (a 1) rest (by decide : 0 < 256)]
    rw [Nat.div_eq_of_lt (ha 1), Nat.zero_add]
  rw [d2]
  have hpad : packN (fun k => if k < 6 then a (k + 2) else 0) 8 =
      packN (fun k => a (k + 2)) 6 := by
    let f : Nat → Nat := fun k => if k < 6 then a (k + 2) else 0
    let g : Nat → Nat := fun k => a (k + 2)
    change packN f 8 = packN g 6
    have hf7 : f 7 = 0 := by simp [f]
    have hf6 : f 6 = 0 := by simp [f]
    have h6 : packN f 6 = packN g 6 := by
      unfold packN
      apply list_foldl_congr_of_mem
      intro acc k hk
      have hk6 : k < 6 := List.mem_range.mp hk
      dsimp [f, g]
      rw [if_pos hk6]
    rw [show (8 : Nat) = 7 + 1 by decide, packN_succ f 7, hf7, Nat.zero_mul,
      Nat.add_zero, show (7 : Nat) = 6 + 1 by decide, packN_succ f 6, hf6,
      Nat.zero_mul, Nat.add_zero, h6]
  rw [hpad]

private theorem shift_packN (a : Nat → Nat) (n p : Nat) :
    256 ^ p * packN a n =
      packN (fun k => if k < p then 0 else a (k - p)) (n + p) := by
  induction p generalizing a n with
  | zero => simp
  | succ p ih =>
      have hih := ih a n
      let c : Nat → Nat := fun k =>
        if k = 0 then 0 else
          (fun j => if j < p then 0 else a (j - p)) (k - 1)
      have hstep : packN c (n + p + 1) =
          256 * packN (fun k => if k < p then 0 else a (k - p)) (n + p) := by
        rw [show n + p + 1 = (n + p) + 1 by omega,
          packN_step c (n + p)]
        have hc0 : c 0 = 0 := by simp [c]
        rw [hc0, Nat.zero_add]
        congr 1
      calc
        256 ^ (p + 1) * packN a n
          = 256 * (256 ^ p * packN a n) := by
              rw [Nat.pow_succ]
              ac_rfl
        _ = 256 * packN (fun k => if k < p then 0 else a (k - p)) (n + p) := by
              rw [hih]
        _ = packN c (n + p + 1) := hstep.symm
        _ = packN (fun k => if k < p + 1 then 0 else a (k - (p + 1)))
              (n + (p + 1)) := by
              have hidx : n + p + 1 = n + (p + 1) := by omega
              rw [hidx]
              congr 1
              funext k
              by_cases hk0 : k = 0
              · subst k
                simp [c]
              · have hkpos : 0 < k := by omega
                dsimp [c]
                rw [if_neg (by omega : ¬ k = 0)]
                have hcond : k - 1 < p ↔ k < p + 1 := by omega
                by_cases hc : k - 1 < p
                · have hc2 : k < p + 1 := hcond.mp hc
                  rw [if_pos hc, if_pos hc2]
                · have hc2 : ¬ k < p + 1 := fun h => hc (hcond.mpr h)
                  rw [if_neg hc, if_neg hc2]
                  congr 1
                  omega

private def maskSel (k : Nat) : Nat :=
  if k = 0 ∨ k = 4 then 255 else 0

private theorem maskSel_lt (k : Nat) : maskSel k < 256 := by
  unfold maskSel
  split <;> decide

private theorem maskSel_eight : packN maskSel 8 = 0x000000FF000000FF := by
  decide

private theorem and255_of_lt {x : Nat} (hx : x < 256) : x &&& 255 = x := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ 8 = 256 by decide]
  exact Nat.mod_eq_of_lt hx

private theorem packN_maskSel_eight (a : Nat → Nat) (ha : ∀ k, a k < 256) :
    packN (fun k => a k &&& maskSel k) 8 = a 0 + a 4 * 2 ^ 32 := by
  let f : Nat → Nat := fun k => a k &&& maskSel k
  change packN f 8 = a 0 + a 4 * 2 ^ 32
  have hf0 : f 0 = a 0 := by
    show a 0 &&& maskSel 0 = a 0
    rw [show maskSel 0 = 255 by decide, and255_of_lt (ha 0)]
  have hf1 : f 1 = 0 := by
    show a 1 &&& maskSel 1 = 0
    rw [show maskSel 1 = 0 by decide, Nat.and_zero]
  have hf2 : f 2 = 0 := by
    show a 2 &&& maskSel 2 = 0
    rw [show maskSel 2 = 0 by decide, Nat.and_zero]
  have hf3 : f 3 = 0 := by
    show a 3 &&& maskSel 3 = 0
    rw [show maskSel 3 = 0 by decide, Nat.and_zero]
  have hf4 : f 4 = a 4 := by
    show a 4 &&& maskSel 4 = a 4
    rw [show maskSel 4 = 255 by decide, and255_of_lt (ha 4)]
  have hf5 : f 5 = 0 := by
    show a 5 &&& maskSel 5 = 0
    rw [show maskSel 5 = 0 by decide, Nat.and_zero]
  have hf6 : f 6 = 0 := by
    show a 6 &&& maskSel 6 = 0
    rw [show maskSel 6 = 0 by decide, Nat.and_zero]
  have hf7 : f 7 = 0 := by
    show a 7 &&& maskSel 7 = 0
    rw [show maskSel 7 = 0 by decide, Nat.and_zero]
  rw [show (8 : Nat) = 7 + 1 by decide, packN_succ f 7, hf7, Nat.zero_mul,
    Nat.add_zero, show (7 : Nat) = 6 + 1 by decide, packN_succ f 6, hf6,
    Nat.zero_mul, Nat.add_zero, show (6 : Nat) = 5 + 1 by decide,
    packN_succ f 5, hf5, Nat.zero_mul, Nat.add_zero,
    show (5 : Nat) = 4 + 1 by decide, packN_succ f 4, hf4,
    show (4 : Nat) = 3 + 1 by decide, packN_succ f 3, hf3, Nat.zero_mul,
    Nat.add_zero, show (3 : Nat) = 2 + 1 by decide, packN_succ f 2, hf2,
    Nat.zero_mul, Nat.add_zero, show (2 : Nat) = 1 + 1 by decide,
    packN_succ f 1, hf1, Nat.zero_mul, Nat.add_zero,
    show (1 : Nat) = 0 + 1 by decide, packN_succ f 0, hf0]
  rw [show packN f 0 = 0 from rfl, Nat.zero_add,
    show (256 : Nat) ^ 0 = 1 by decide, Nat.mul_one,
    show (256 : Nat) ^ 4 = 2 ^ 32 by decide]

private theorem packN_mask1 (a : Nat → Nat) (ha : ∀ k, a k < 256) :
    packN a 8 &&& 0x000000FF000000FF = a 0 + a 4 * 2 ^ 32 := by
  rw [show (0x000000FF000000FF : Nat) = packN maskSel 8 from maskSel_eight]
  rw [packN_and a maskSel ha maskSel_lt 8]
  exact packN_maskSel_eight a ha

private theorem packN_shift16_mask (a : Nat → Nat) (ha : ∀ k, a k < 256) :
    ((packN a 8 / 2 ^ 16) &&& 0x000000FF000000FF) =
      a 2 + a 6 * 2 ^ 32 := by
  rw [packN_div16 a ha]
  let s : Nat → Nat := fun k => if k < 6 then a (k + 2) else 0
  have hs : ∀ k, s k < 256 := by
    intro k
    dsimp [s]
    by_cases hk : k < 6
    · rw [if_pos hk]
      exact ha (k + 2)
    · rw [if_neg hk]
      decide
  have h := packN_mask1 s hs
  have hs0 : s 0 = a 2 := by simp [s]
  have hs4 : s 4 = a 6 := by simp [s]
  simpa [s, hs0, hs4] using h

private theorem digitValueT_byte_arith (a0 a2 a4 a6 : Nat)
    (h0 : a0 ≤ 99) (h2 : a2 ≤ 99) (h4 : a4 ≤ 99) (h6 : a6 ≤ 99) :
    (((((a0 + a4 * 2 ^ 32) * 0x000F424000000064) % 2 ^ 64 +
        (((a2 + a6 * 2 ^ 32) * 0x0000271000000001) % 2 ^ 64)) % 2 ^ 64)
      >>> 32) =
      a0 * 1000000 + a4 * 100 + a2 * 10000 + a6 := by
  have hC1 : (0x000F424000000064 : Nat) = 100 + 1000000 * 2 ^ 32 := by decide
  have hC2 : (0x0000271000000001 : Nat) = 1 + 10000 * 2 ^ 32 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hp1 : (a0 + a4 * 2 ^ 32) * (100 + 1000000 * 2 ^ 32) =
      (a0 * 100 + (a4 * 100 + a0 * 1000000) * 2 ^ 32) +
        2 ^ 64 * (a4 * 1000000) := by
    rw [hpow64]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  have hp2 : (a2 + a6 * 2 ^ 32) * (1 + 10000 * 2 ^ 32) =
      (a2 + (a2 * 10000 + a6) * 2 ^ 32) +
        2 ^ 64 * (a6 * 10000) := by
    rw [hpow64]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]
    ac_rfl
  let X1 := a0 * 100 + (a4 * 100 + a0 * 1000000) * 2 ^ 32
  let X2 := a2 + (a2 * 10000 + a6) * 2 ^ 32
  have hX1lt : X1 < 2 ^ 64 := by
    have hhi : a4 * 100 + a0 * 1000000 < 2 ^ 32 := by omega
    have hmul : (a4 * 100 + a0 * 1000000) * 2 ^ 32 <
        2 ^ 32 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_pos_right hhi (by decide : 0 < 2 ^ 32)
    have hlo : a0 * 100 < 2 ^ 32 := by omega
    have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  have hX2lt : X2 < 2 ^ 64 := by
    have hhi : a2 * 10000 + a6 < 2 ^ 32 := by omega
    have hmul : (a2 * 10000 + a6) * 2 ^ 32 <
        2 ^ 32 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_pos_right hhi (by decide : 0 < 2 ^ 32)
    have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  have hX1mod : ((a0 + a4 * 2 ^ 32) * 0x000F424000000064) % 2 ^ 64 = X1 := by
    rw [hC1, hp1]
    rw [Nat.add_mul_mod_self_left X1 (2 ^ 64) (a4 * 1000000)]
    exact Nat.mod_eq_of_lt hX1lt
  have hX2mod : ((a2 + a6 * 2 ^ 32) * 0x0000271000000001) % 2 ^ 64 = X2 := by
    rw [hC2, hp2]
    rw [Nat.add_mul_mod_self_left X2 (2 ^ 64) (a6 * 10000)]
    exact Nat.mod_eq_of_lt hX2lt
  let H := a0 * 1000000 + a4 * 100 + a2 * 10000 + a6
  let L := a0 * 100 + a2
  have hsum : X1 + X2 = L + H * 2 ^ 32 := by
    dsimp [X1, X2, L, H]
    simp only [Nat.add_mul]
    ac_rfl
  have hLlt : L < 2 ^ 32 := by dsimp [L]; omega
  have hHlt : H < 2 ^ 32 := by dsimp [H]; omega
  have hsumlt : L + H * 2 ^ 32 < 2 ^ 64 := by
    have hmul : H * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_pos_right hHlt (by decide : 0 < 2 ^ 32)
    have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  rw [hX1mod, hX2mod, hsum, Nat.mod_eq_of_lt hsumlt,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.add_comm L (H * 2 ^ 32), Nat.mul_comm H (2 ^ 32)]
  rw [Nat.mul_add_div (by decide : 0 < 2 ^ 32)]
  rw [Nat.div_eq_of_lt hLlt, Nat.add_zero]

private theorem digitValueModel_eq_mod (x len : Nat) (hlen : len ≤ 8) :
    digitValueModel x len = digitValueModel (x % 2 ^ (8 * len)) len := by
  have hkeep : digitValueKeep len = 2 ^ (8 * len) - 1 := by
    unfold digitValueKeep
    by_cases h8 : len = 8
    · subst len
      rw [if_pos rfl]
    · rw [if_neg h8]
  have hand : ∀ y : Nat, y &&& digitValueKeep len = y % 2 ^ (8 * len) := by
    intro y
    rw [hkeep, Nat.and_two_pow_sub_one_eq_mod]
  unfold digitValueModel digitValueT digitValueA digitValueM
  dsimp only
  rw [hand x, hand (x % 2 ^ (8 * len)),
    Nat.mod_mod_of_dvd _ (Nat.dvd_refl (2 ^ (8 * len)))]

private theorem digitValueModel_packN (d : Nat → Nat) (hd : ∀ k, d k ≤ 9)
    (len : Nat) (hlen : len ≤ 8) :
    digitValueModel (packN d len) len =
      (List.range len).foldl (fun acc k => acc * 10 + d k) 0 := by
  by_cases hlen0 : len = 0
  · subst len
    simp [digitValueModel, digitValueT, digitValueA, digitValueM,
      digitValueKeep, digitValueShift, packN]
  · have hlen1 : 1 ≤ len := by omega
    let p := 8 - len
    have hp : p + len = 8 := by dsimp [p]; omega
    let m : Nat → Nat := fun k => if k < p then 0 else d (k - p)
    let mn : Nat → Nat := fun k => if k < 7 then m (k + 1) else 0
    let a : Nat → Nat := fun k => 10 * m k + mn k
    have hd256 : ∀ k, d k < 256 := by
      intro k
      have := hd k
      omega
    have hP_lt : packN d len < 2 ^ (8 * len) := packN_lt d hd256 len
    have hkeep : digitValueKeep len = 2 ^ (8 * len) - 1 := by
      unfold digitValueKeep
      by_cases h8 : len = 8
      · subst len
        rw [if_pos rfl]
      · rw [if_neg h8]
    have hshift : digitValueShift len = 8 * p := by
      unfold digitValueShift
      have hlt : 8 * (8 - len) < 64 := by dsimp [p] at hp; omega
      dsimp [p]
      rw [Nat.mod_eq_of_lt hlt]
    have hPand : packN d len &&& digitValueKeep len = packN d len := by
      rw [hkeep, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hP_lt
    have hM : digitValueM (packN d len) len = packN m 8 := by
      unfold digitValueM
      rw [hPand, hshift, Nat.shiftLeft_eq, two_pow_eight_mul p]
      have hprodlt : packN d len * 256 ^ p < 2 ^ 64 := by
        have hpowadd : 2 ^ (8 * len) * 2 ^ (8 * p) = 2 ^ 64 := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have hm := Nat.mul_lt_mul_of_pos_right hP_lt (Nat.two_pow_pos (8 * p))
        rw [hpowadd] at hm
        have h2eq : 2 ^ (8 * p) = 256 ^ p := two_pow_eight_mul p
        rwa [h2eq] at hm
      rw [Nat.mod_eq_of_lt hprodlt, Nat.mul_comm (packN d len) (256 ^ p)]
      have hs := shift_packN d len p
      rw [Nat.add_comm len p, hp] at hs
      exact hs
    have hm9 : ∀ k, m k ≤ 9 := by
      intro k
      dsimp [m]
      by_cases hk : k < p
      · rw [if_pos hk]
        omega
      · rw [if_neg hk]
        exact hd (k - p)
    have hm256 : ∀ k, m k < 256 := by
      intro k
      have := hm9 k
      omega
    have hmn9 : ∀ k, mn k ≤ 9 := by
      intro k
      dsimp [mn]
      by_cases hk : k < 7
      · rw [if_pos hk]
        exact hm9 (k + 1)
      · rw [if_neg hk]
        omega
    have ha9 : ∀ k, a k ≤ 99 := by
      intro k
      dsimp [a]
      have h1 := hm9 k
      have h2 := hmn9 k
      omega
    have ha256 : ∀ k, a k < 256 := by
      intro k
      have := ha9 k
      omega
    have hDiv : packN m 8 / 256 = packN mn 8 := by
      rw [packN_div256 m hm256 7]
      have hpad := packN_pad_seven (fun k => m (k + 1))
      rw [← hpad]
    have h10 : packN m 8 * 10 = packN (fun k => 10 * m k) 8 := by
      rw [Nat.mul_comm, packN_mul_left 10 m 8]
    have hAval : digitValueA (packN d len) len = packN a 8 := by
      unfold digitValueA
      rw [hM, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by decide]
      rw [h10, hDiv, packN_add]
      have hlt64 : packN a 8 < 2 ^ 64 := by
        have hlt := packN_lt a ha256 8
        simpa [show 8 * 8 = 64 by decide] using hlt
      rw [Nat.mod_eq_of_lt hlt64]
    have hTval : digitValueT (packN d len) len =
        ((((packN a 8 &&& 0x000000FF000000FF) * 0x000F424000000064) % 2 ^ 64 +
          (((packN a 8 >>> 16) &&& 0x000000FF000000FF) *
            0x0000271000000001) % 2 ^ 64) % 2 ^ 64) := by
      unfold digitValueT
      dsimp only
      rw [hAval]
    rw [packN_mask1 a ha256,
      show (packN a 8 >>> 16) = packN a 8 / 2 ^ 16 by
        rw [Nat.shiftRight_eq_div_pow],
      packN_shift16_mask a ha256] at hTval
    unfold digitValueModel
    rw [hTval, digitValueT_byte_arith (a 0) (a 2) (a 4) (a 6)
      (by have := ha9 0; omega) (by have := ha9 2; omega)
      (by have := ha9 4; omega) (by have := ha9 6; omega)]
    have hcases : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨
        len = 5 ∨ len = 6 ∨ len = 7 ∨ len = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a, m, mn, p, List.range_succ, List.foldl_append,
        Nat.mul_add, Nat.add_mul, Nat.mul_assoc] <;>
      omega

private theorem digitRunX_prefix_packed (v j : Nat) (hj : j ≤ 8)
    (hdig : ∀ k : Nat, k < j →
      0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39) :
    digitRunX v % 256 ^ j =
      (List.range j).foldl
        (fun acc k => acc + ((wordByte v k) - 0x30) * 256 ^ k) 0 := by
  induction j generalizing v with
  | zero =>
      simp [Nat.mod_one]
  | succ j ih =>
      let b := v % 256
      let w := v / 256
      have hdm := Nat.div_add_mod v 256
      have hv : v = b + 256 * w := by
        dsimp [b, w]
        omega
      have hbdig : 0x30 ≤ b ∧ b ≤ 0x39 := by
        have h := hdig 0 (by omega)
        have hb0 : b = wordByte v 0 := by
          dsimp [b, wordByte]
          simp
        rwa [hb0]
      have hdigw : ∀ k : Nat, k < j →
          0x30 ≤ wordByte w k ∧ wordByte w k ≤ 0x39 := by
        intro k hk
        have h := hdig (k + 1) (by omega)
        have hq : wordByte w k = wordByte v (k + 1) := by
          dsimp [wordByte, w]
          rw [Nat.div_div_eq_div_mul]
          rw [show 256 * 256 ^ k = 256 ^ (k + 1) by
            rw [Nat.pow_succ, Nat.mul_comm]]
        rwa [hq]
      have hih := ih w (by omega) hdigw
      change digitRunX v % 256 ^ (j + 1) =
        (List.range (j + 1)).foldl
          (fun acc k => acc + (((v / 256 ^ k) % 256) - 0x30) * 256 ^ k) 0
      rw [packedPrefix_step v j]
      have hstep : digitRunX v =
          (b - 0x30) + 256 * (digitRunX w % 2 ^ 56) := by
        rw [hv]
        exact digitRunX_byte_digit hbdig.1 hbdig.2
      rw [hstep]
      have hdlt : b - 0x30 < 256 := by omega
      rw [nat_add_mul256_mod_pow (b - 0x30)
        (digitRunX w % 2 ^ 56) j hdlt]
      have hpowdvd : 256 ^ j ∣ 2 ^ 56 := by
        have h256 : 256 ^ j = 2 ^ (8 * j) := (two_pow_eight_mul j).symm
        rw [h256]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hmod : (digitRunX w % 2 ^ 56) % 256 ^ j =
          digitRunX w % 256 ^ j :=
        Nat.mod_mod_of_dvd _ hpowdvd
      rw [hmod]
      rw [hih]
      rfl

private theorem ctzNatAux_lt_eight_of_mod_ne_fuel (n fuel : Nat)
    (hf : 8 ≤ fuel) (hmod : n % 256 ≠ 0) :
    Zjson.Theory.ZigSubset.ctzNatAux n fuel < 8 := by
  have hnot : ¬ 8 ≤ Zjson.Theory.ZigSubset.ctzNatAux n fuel := by
    intro hge
    have hdvd := pow_two_dvd_of_ctzNatAux_ge n fuel 8 (by omega) hge
    rcases hdvd with ⟨q, hq⟩
    have hzero : n % 256 = 0 := by
      rw [hq]
      rw [show (2 ^ 8 : Nat) = 256 by decide]
      exact Nat.mul_mod_right 256 q
    exact hmod hzero
  omega

private theorem eight_mul_add_div (a c : Nat) :
    (8 * a + c) / 8 = a + c / 8 := by
  rw [Nat.add_comm (8 * a) c]
  rw [Nat.add_mul_div_left c a (by decide : 0 < 8)]
  omega

private theorem digitRunLen_prefix_nondigit (v j : Nat) (hj : j < 8)
    (hdig : ∀ k : Nat, k < j →
      0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39)
    (hnd : ¬ (0x30 ≤ wordByte v j ∧ wordByte v j ≤ 0x39)) :
    digitRunLen v = j := by
  let w := v / 256 ^ j
  let X := digitRunH w % 2 ^ (64 - 8 * j)
  have hform : digitRunH v = 256 ^ j * X := by
    have h := digitRunH_prefix_formula v j (by omega)
      (by intro k hk; simpa [wordByte] using hdig k hk)
    dsimp [X, w]
    exact h
  have hwmod : w % 256 = wordByte v j := rfl
  have hHw_low : digitRunH w % 256 ≠ 0 := by
    let b := w % 256
    let w2 := w / 256
    have hdm := Nat.div_add_mod w 256
    have hw : w = b + 256 * w2 := by dsimp [b, w2]; omega
    have hb256 : b < 256 := Nat.mod_lt _ (by decide)
    have hbnd : ¬ (0x30 ≤ b ∧ b ≤ 0x39) := by
      have hbword : b = wordByte v j := hwmod
      rwa [hbword]
    intro hzero
    have hstep : digitRunH w % 256 =
        digitRunH (b + 256 * w2) % 256 := by rw [← hw]
    have hiff := digitRunH_low_byte_eq_zero_iff b w2 hb256
    exact hbnd (hiff.mp (by rw [← hstep]; exact hzero))
  have hle : 8 ≤ 64 - 8 * j := by omega
  have hXlow : X % 256 = digitRunH w % 256 := by
    dsimp [X]
    have hpowdvd : 256 ∣ 2 ^ (64 - 8 * j) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide]
      exact Nat.pow_dvd_pow 2 hle
    exact Nat.mod_mod_of_dvd (digitRunH w) hpowdvd
  have hXne : X ≠ 0 := by
    intro hX0
    apply hHw_low
    rw [← hXlow, hX0]
  have hHne : digitRunH v ≠ 0 := by
    rw [hform]
    intro h0
    have hmul : 256 ^ j * X = 0 := h0
    exact hXne ((Nat.mul_eq_zero.mp hmul).resolve_left
      (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have hH_eq : digitRunH v = 2 ^ (8 * j) * X := by
    rw [hform, ← two_pow_eight_mul j]
  have hctz : Zjson.Theory.ZigSubset.ctzNatAux (digitRunH v) 64 =
      8 * j + Zjson.Theory.ZigSubset.ctzNatAux X (64 - 8 * j) := by
    rw [hH_eq]
    have harg : 8 * j + (64 - 8 * j) = 64 := by omega
    calc
      Zjson.Theory.ZigSubset.ctzNatAux (2 ^ (8 * j) * X) 64
          = Zjson.Theory.ZigSubset.ctzNatAux (2 ^ (8 * j) * X)
              (8 * j + (64 - 8 * j)) := by rw [harg]
      _ = 8 * j + Zjson.Theory.ZigSubset.ctzNatAux X (64 - 8 * j) :=
          ctzNatAux_pow_two_mul X (8 * j) (64 - 8 * j)
  have hc : Zjson.Theory.ZigSubset.ctzNatAux X (64 - 8 * j) < 8 :=
    ctzNatAux_lt_eight_of_mod_ne_fuel X (64 - 8 * j) hle
      (by rw [hXlow]; exact hHw_low)
  unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
  rw [if_neg hHne]
  rw [hctz]
  rw [eight_mul_add_div j _]
  rw [Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem digitRunH_zero_of_prefix8 (v : Nat)
    (hdig : ∀ k : Nat, k < 8 →
      0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39) :
    digitRunH v = 0 := by
  have h := digitRunH_prefix_formula v 8 (by omega)
    (by intro k hk; simpa [wordByte] using hdig k hk)
  rw [Nat.mod_one, Nat.mul_zero] at h
  exact h

private theorem digitRunLen_le_eight_word (v : Nat) :
    Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v ≤ 8 := by
  unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
  split
  · exact Nat.le_refl 8
  · have h := Zjson.Theory.ZigSubset.SourceClosure.ctzNatAux_le
      (Zjson.Theory.ZigSubset.SourceClosure.digitRunH v) 64
    omega

private theorem digitRunLen_spec_word (v : Nat) :
    digitRunLen v ≤ 8 ∧
    (∀ k : Nat, k < digitRunLen v →
      0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39) ∧
    (digitRunLen v < 8 →
      ¬ (0x30 ≤ wordByte v (digitRunLen v) ∧
        wordByte v (digitRunLen v) ≤ 0x39)) := by
  have hl8 : Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v ≤ 8 :=
    digitRunLen_le_eight_word v
  have hprefix : ∀ k : Nat, k ≤ digitRunLen v →
      ∀ j : Nat, j < k →
        0x30 ≤ wordByte v j ∧ wordByte v j ≤ 0x39 := by
    intro k
    induction k with
    | zero =>
        intro _ j hj
        omega
    | succ k ih =>
        intro hk j hj
        by_cases hjlt : j < k
        · exact ih (by omega) j hjlt
        · have hjk : j = k := by omega
          subst j
          by_cases hdigk : 0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39
          · exact hdigk
          · exfalso
            have hpre : ∀ l : Nat, l < k →
                0x30 ≤ wordByte v l ∧ wordByte v l ≤ 0x39 := by
              intro l hl
              exact ih (by omega) l hl
            have hlen := digitRunLen_prefix_nondigit v k (by omega) hpre hdigk
            omega
  refine ⟨hl8, ?_, ?_⟩
  · intro k hk
    exact hprefix (k + 1) (by omega) k (by omega)
  · intro hl8lt hdig
    let l := digitRunLen v
    have hl : l = digitRunLen v := rfl
    have hl8 : l < 8 := by simpa [l] using hl8lt
    have hpre : ∀ j : Nat, j < l →
        0x30 ≤ wordByte v j ∧ wordByte v j ≤ 0x39 := by
      intro j hj
      exact hprefix (digitRunLen v) (Nat.le_refl _) j (by simpa [l] using hj)
    have hdig_all : ∀ j : Nat, j < l + 1 →
        0x30 ≤ wordByte v j ∧ wordByte v j ≤ 0x39 := by
      intro j hj
      by_cases hjl : j < l
      · exact hpre j hjl
      · have hjEq : j = l := by omega
        subst j
        simpa [l] using hdig
    have hform := digitRunH_prefix_formula v (l + 1) (by omega)
      (by intro k hk; simpa [wordByte] using hdig_all k hk)
    let X := digitRunH (v / 256 ^ (l + 1)) % 2 ^ (64 - 8 * (l + 1))
    have hH : digitRunH v = 256 ^ (l + 1) * X := by
      dsimp [X]
      exact hform
    by_cases hX0 : X = 0
    · have hHzero : digitRunH v = 0 := by rw [hH, hX0, Nat.mul_zero]
      have hlen8 : digitRunLen v = 8 := by
        unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
        rw [hHzero]
        rfl
      omega
    · have hjle7 : l + 1 ≤ 7 := by
        by_cases hle : l + 1 ≤ 7
        · exact hle
        · exfalso
          have hj8 : l + 1 = 8 := by omega
          apply hX0
          dsimp [X]
          rw [hj8, show 64 - 8 * 8 = 0 by decide, Nat.pow_zero]
          exact Nat.mod_one _
      have hHne : digitRunH v ≠ 0 := by
        rw [hH]
        intro h0
        exact hX0 ((Nat.mul_eq_zero.mp h0).resolve_left
          (Nat.ne_of_gt (Nat.pow_pos (by decide))))
      have hl_eq' : digitRunLen v =
          Zjson.Theory.ZigSubset.ctzNatAux (digitRunH v) 64 / 8 := by
        unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
        rw [if_neg hHne]
      have hl_eq : l =
          Zjson.Theory.ZigSubset.ctzNatAux (digitRunH v) 64 / 8 := by
        simpa [l] using hl_eq'
      have hH_eq : digitRunH v = 2 ^ (8 * (l + 1)) * X := by
        rw [hH, ← two_pow_eight_mul (l + 1)]
      have hctz : Zjson.Theory.ZigSubset.ctzNatAux (digitRunH v) 64 =
          8 * (l + 1) +
            Zjson.Theory.ZigSubset.ctzNatAux X (64 - 8 * (l + 1)) := by
        rw [hH_eq]
        have harg : 8 * (l + 1) + (64 - 8 * (l + 1)) = 64 := by omega
        calc
          Zjson.Theory.ZigSubset.ctzNatAux (2 ^ (8 * (l + 1)) * X) 64
              = Zjson.Theory.ZigSubset.ctzNatAux
                  (2 ^ (8 * (l + 1)) * X)
                  (8 * (l + 1) + (64 - 8 * (l + 1))) := by rw [harg]
          _ = 8 * (l + 1) +
                Zjson.Theory.ZigSubset.ctzNatAux X (64 - 8 * (l + 1)) :=
              ctzNatAux_pow_two_mul X (8 * (l + 1)) (64 - 8 * (l + 1))
      rw [hctz, eight_mul_add_div] at hl_eq
      omega

theorem fastNumberAt_digitRun_windows :
    (∀ (d : Bytes) (i : Nat), i + 8 ≤ d.size →
      let dr := digitRun (loadU64LE d i)
      dr.len ≤ 8 ∧
      (∀ k : Nat, k < dr.len →
        0x30 ≤ (parserNumberByte d (i + k)).toNat ∧
          (parserNumberByte d (i + k)).toNat ≤ 0x39) ∧
      (dr.len < 8 →
        ¬ (0x30 ≤ (parserNumberByte d (i + dr.len)).toNat ∧
          (parserNumberByte d (i + dr.len)).toNat ≤ 0x39)) ∧
      (digitValue dr.x dr.len).toNat = digitWindowValue d i dr.len) ∧
    pow10uTable = [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000,
      100000000] ∧
    (∀ k : Nat, k < 9 → pow10u k = pow10uTable.getD k 0) ∧
    pow10FusedBits.length = 23 ∧
    (∀ k : Nat, k < 23 →
      pow10 k = Float.ofBits (UInt64.ofNat (pow10FusedBits.getD k 0))) := by
  have hpow := parserNumberPow10Table_binding
  refine ⟨?_, ?_, ?_, hpow.1, hpow.2.2.2.2⟩
  · intro d i hsize
    dsimp only
    let v := (loadU64LE d i).toNat
    let len := (digitRun (loadU64LE d i)).len
    let dd : Nat → Nat := fun k =>
      if 0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39
      then wordByte v k - 0x30 else 0
    have hlen_eq :
        len = Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v := rfl
    have hspec := digitRunLen_spec_word v
    have hbyte : ∀ k : Nat, k < 8 →
        wordByte v k = (parserNumberByte d (i + k)).toNat := by
      intro k hk
      dsimp [wordByte, v]
      exact loadU64LE_byte d i k hk
    have hlen_le : len ≤ 8 := by simpa [hlen_eq] using hspec.1
    have hdigall : ∀ k : Nat, k < len →
        0x30 ≤ wordByte v k ∧ wordByte v k ≤ 0x39 := by
      intro k hk
      have hk' : k < Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v := by
        simpa [hlen_eq] using hk
      exact hspec.2.1 k hk'
    have hdd9 : ∀ k, dd k ≤ 9 := by
      intro k
      dsimp [dd]
      split
      · omega
      · omega
    have hpack_eq : packN dd len =
        packN (fun k => wordByte v k - 0x30) len := by
      unfold packN
      apply list_foldl_congr_of_mem
      intro acc k hk
      have hklt : k < len := List.mem_range.mp hk
      have hdg := hdigall k hklt
      dsimp [dd]
      rw [if_pos hdg]
    have hprefix := digitRunX_prefix_packed v len (by omega)
      (by intro k hk; exact hdigall k hk)
    have hdrx : (digitRun (loadU64LE d i)).x.toNat = digitRunX v := by
      dsimp [digitRun, v]
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold digitRunX; exact Nat.mod_lt _ (by decide))
    have hmodel_lt : ∀ (x l : Nat), digitValueModel x l < 2 ^ 64 := by
      intro x l
      unfold digitValueModel digitValueT
      dsimp only
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    have hval_toNat :
        (digitValue (digitRun (loadU64LE d i)).x len).toNat =
          digitValueModel ((digitRun (loadU64LE d i)).x.toNat) len := by
      unfold digitValue
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hmodel_lt _ _)]
    have hval_eq_model :
        digitValueModel ((digitRun (loadU64LE d i)).x.toNat) len =
          digitValueModel (packN dd len) len := by
      rw [hdrx, digitValueModel_eq_mod (digitRunX v) len (by omega)]
      rw [two_pow_eight_mul len, hprefix]
      have hfold_pack : (List.foldl
          (fun acc k => acc + (wordByte v k - 0x30) * 256 ^ k) 0
          (List.range len)) = packN dd len := by
        rw [hpack_eq]
        unfold packN
        rfl
      rw [hfold_pack]
    have hfold :
        (List.range len).foldl (fun acc k => acc * 10 + dd k) 0 =
          digitWindowValue d i len := by
      unfold digitWindowValue
      apply list_foldl_congr_of_mem
      intro acc k hk
      have hklt : k < len := List.mem_range.mp hk
      have hdg := hdigall k hklt
      have hb := hbyte k (by omega)
      dsimp [dd]
      rw [if_pos hdg, hb]
    refine ⟨hlen_le, ?_, ?_, ?_⟩
    · intro k hk
      have hk8 : k < 8 := by omega
      have hb := hbyte k hk8
      have hd := hdigall k hk
      simpa [hb] using hd
    · intro hl8
      change ¬ (0x30 ≤ (parserNumberByte d (i + len)).toNat ∧
        (parserNumberByte d (i + len)).toNat ≤ 0x39)
      have hlenlt : Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v < 8 := by
        rw [← hlen_eq]
        exact hl8
      have hstop := hspec.2.2 hlenlt
      have hk8 : len < 8 := hl8
      have hb := hbyte len hk8
      have hstop' : ¬ (0x30 ≤ wordByte v len ∧ wordByte v len ≤ 0x39) := by
        simpa [hlen_eq] using hstop
      simpa [hb] using hstop'
    · change (digitValue (digitRun (loadU64LE d i)).x len).toNat =
        digitWindowValue d i len
      rw [hval_toNat, hval_eq_model,
        digitValueModel_packN dd hdd9 len (by omega), hfold]
  · rfl
  · intro k _hk
    rfl

/-! ## `Parser.FastNumber` and `Parser.fastNumberAt` model -/

inductive FastNumberKind where
  | none
  | integer
  | floating
deriving Repr, DecidableEq

/-- The source `FastNumber` result record. -/
structure FastNumber where
  kind : FastNumberKind
  endIdx : Nat
  ival : Int
  fval : Float
deriving Repr

/-- One past the last byte of the scanned number lexeme. -/
def FastNumber.end (r : FastNumber) : Nat := r.endIdx

def FastNumber.none : FastNumber :=
  { kind := .none, endIdx := 0, ival := 0, fval := 0 }

private def fastNumberScalarAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, i, mant, nd => some (mant, nd, i)
  | fuel + 1, i, mant, nd =>
      if i < n then
        let ch := parserNumberByte d i
        if ModelFused.isDigit ch then
          if nd ≥ 18 then none
          else
            fastNumberScalarAux d n fuel (i + 1)
              (mant * 10 + (ch.toNat - 0x30)) (nd + 1)
        else some (mant, nd, i)
      else some (mant, nd, i)

def fastNumberScalarLoop (d : Bytes) (n i mant nd : Nat) :
    Option (Nat × Nat × Nat) :=
  fastNumberScalarAux d n (n + 1) i mant nd

private def fastNumberMoreAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, i, mant, nd => some (mant, nd, i)
  | fuel + 1, i, mant, nd =>
      if i + 8 ≤ n then
        let dr := digitRun (loadU64LE d i)
        if dr.len = 0 then some (mant, nd, i)
        else if nd + dr.len > 18 then none
        else
          let mant' := mant * pow10u dr.len +
            (digitValue dr.x dr.len).toNat
          let nd' := nd + dr.len
          let i' := i + dr.len
          if dr.len < 8 then some (mant', nd', i')
          else fastNumberMoreAux d n fuel i' mant' nd'
      else fastNumberScalarLoop d n i mant nd

def fastNumberMoreLoop (d : Bytes) (n i mant nd : Nat) :
    Option (Nat × Nat × Nat) :=
  fastNumberMoreAux d n (n + 1) i mant nd

private def fastNumberFracAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, i, mant, nd, frac => some (i, mant, nd, frac)
  | fuel + 1, i, mant, nd, frac =>
      if i < n then
        let ch := parserNumberByte d i
        if ModelFused.isDigit ch then
          if nd ≥ 15 then none
          else
            fastNumberFracAux d n fuel (i + 1)
              (mant * 10 + (ch.toNat - 0x30)) (nd + 1) (frac + 1)
        else some (i, mant, nd, frac)
      else some (i, mant, nd, frac)

def fastNumberFracLoop (d : Bytes) (n i mant nd frac : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  fastNumberFracAux d n (n + 1) i mant nd frac

private def fastNumberFinishFloating (ops : FloatPrimitiveOps) (neg : Bool)
    (mant frac single i : Nat) : FastNumber :=
  let v0 : Float := ops.ofUInt64 (UInt64.ofNat mant)
  let v : Float :=
    if frac = 1 then
      if single = 0 then v0
      else if single = 5 then ops.add v0 0.5
      else
        ops.div
          (ops.ofUInt64 (UInt64.ofNat (mant * 10 + single))) 10.0
    else
      if frac ≠ 0 then ops.div v0 (pow10 frac) else v0
  let vf : Float := if neg then -v else v
  { kind := .floating, endIdx := i, ival := 0, fval := vf }

private def fastNumberFinish (ops : FloatPrimitiveOps) (d : Bytes) (n : Nat)
    (neg : Bool) (mant nd i : Nat) : FastNumber :=
  if i < n ∧ parserNumberByte d i = 0x2E then
    let i1 := i + 1
    if i1 ≥ n ∨ ModelFused.isDigit (parserNumberByte d i1) = false then
      FastNumber.none
    else if nd ≥ 15 then FastNumber.none
    else
      let dg0 := (parserNumberByte d i1).toNat - 0x30
      if i1 + 1 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false then
        let tailI := i1 + 1
        let tail := if tailI < n then parserNumberByte d tailI else 0
        if tail = 0x65 ∨ tail = 0x45 then FastNumber.none
        else if tailI < n ∧ ModelFused.isRunEnd tail = false then
          FastNumber.none
        else fastNumberFinishFloating ops neg mant 1 dg0 tailI
      else
        match fastNumberFracLoop d n i1 mant nd 0 with
        | none => FastNumber.none
        | some p =>
            let tailI := p.1
            let tail := if tailI < n then parserNumberByte d tailI else 0
            if tail = 0x65 ∨ tail = 0x45 then FastNumber.none
            else if tailI < n ∧ ModelFused.isRunEnd tail = false then
              FastNumber.none
            else
              fastNumberFinishFloating ops neg p.2.1 p.2.2.2 0 tailI
  else
    let tail := if i < n then parserNumberByte d i else 0
    if tail = 0x65 ∨ tail = 0x45 then FastNumber.none
    else if i < n ∧ ModelFused.isRunEnd tail = false then FastNumber.none
    else
      { kind := .integer, endIdx := i,
        ival := if neg then -Int.ofNat mant else Int.ofNat mant, fval := 0 }

def fastNumberAtWithOps (ops : FloatPrimitiveOps) (d : Bytes)
    (n start : Nat) : FastNumber :=
  let neg := parserNumberByte d start = 0x2D
  let i0 := if neg then start + 1 else start
  if i0 ≥ n then FastNumber.none
  else
    let c0 := parserNumberByte d i0
    if c0 > 0x39 then FastNumber.none
    else if c0 = 0x30 then
      let i1 := i0 + 1
      if i1 < n ∧ ModelFused.isDigit (parserNumberByte d i1) then
        FastNumber.none
      else fastNumberFinish ops d n neg 0 1 i1
    else if c0 ≥ 0x31 then
      let res : Option (Nat × Nat × Nat) :=
        if i0 + 8 ≤ n then
          let dr := digitRun (loadU64LE d i0)
          let mant := (digitValue dr.x dr.len).toNat
          let nd := dr.len
          let i := i0 + dr.len
          if dr.len = 8 then fastNumberMoreLoop d n i mant nd
          else some (mant, nd, i)
        else fastNumberScalarLoop d n i0 0 0
      match res with
      | none => FastNumber.none
      | some p => fastNumberFinish ops d n neg p.1 p.2.1 p.2.2
    else FastNumber.none

/-- The source `Parser.fastNumberAt` model over the X3 primitive record. -/
def fastNumberAtSource (d : Bytes) (n start : Nat) : FastNumber :=
  fastNumberAtWithOps leanFloatOps d n start

/-- The document-length model of `fastNumberAtSource`. -/
def fastNumberAtModel (d : Bytes) (start : Nat) : FastNumber :=
  fastNumberAtSource d d.size start

/-- The float bits named by a fast floating result under the X3 primitive
record. -/
def fastNumberBitsUnderX3 (ops : FloatPrimitiveOps) (d : Bytes)
    (start stop : Nat) : UInt64 :=
  let r := fastNumberAtWithOps ops d d.size start
  if r.kind = .floating ∧ r.end = stop then Float.toBits r.fval else 0

theorem fastNumberAtSource_denotation {d : Bytes} {n start : Nat}
    (hn : n = d.size) (hstart : start < n) :
    fastNumberAtSource d n start = fastNumberAtModel d start ∧
    FloatX3CompilerBoundary leanFloatOps ∧
    (∀ r : FastNumber, fastNumberAtSource d n start = r →
      r.kind = .integer → r.end ≤ n) ∧
    (∀ r : FastNumber, fastNumberAtSource d n start = r →
      r.kind = .floating → r.end ≤ n) ∧
    (∀ r : FastNumber, fastNumberAtSource d n start = r →
      r.kind = .floating →
      r.fval =
        Float.ofBits (fastNumberBitsUnderX3 leanFloatOps d start r.end) ∧
        ZigF64Lowering leanFloatOps) := by
  have hDigitRunLen_le : ∀ v : Nat,
      Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v ≤ 8 := by
    intro v
    unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
    split
    · exact Nat.le_refl 8
    · have h := ctzNatAux_le
        (Zjson.Theory.ZigSubset.SourceClosure.digitRunH v) 64
      omega
  have hScalar : ∀ (fuel i mant nd : Nat), i ≤ n →
      ∀ p : Nat × Nat × Nat,
        fastNumberScalarAux d n fuel i mant nd = some p →
          i ≤ p.2.2 ∧ p.2.2 ≤ n := by
    intro fuel
    induction fuel with
    | zero =>
        intro i mant nd hi p hp
        simp only [fastNumberScalarAux] at hp
        injection hp with hpEq
        rw [← hpEq]
        exact ⟨Nat.le_refl i, hi⟩
    | succ fuel ih =>
        intro i mant nd hi p hp
        unfold fastNumberScalarAux at hp
        try dsimp only at hp
        split at hp
        · rename_i hlt
          split at hp
          · rename_i hdig
            split at hp
            · cases hp
            · rename_i hnd
              have hrec := ih (i + 1)
                (mant * 10 + ((parserNumberByte d i).toNat - 0x30))
                (nd + 1) (by omega) p hp
              exact ⟨by omega, hrec.2⟩
          · injection hp with hpEq
            rw [← hpEq]
            exact ⟨Nat.le_refl i, hi⟩
        · injection hp with hpEq
          rw [← hpEq]
          exact ⟨Nat.le_refl i, hi⟩
  have hMore : ∀ (fuel i mant nd : Nat), i ≤ n →
      ∀ p : Nat × Nat × Nat,
        fastNumberMoreAux d n fuel i mant nd = some p →
          i ≤ p.2.2 ∧ p.2.2 ≤ n := by
    intro fuel
    induction fuel with
    | zero =>
        intro i mant nd hi p hp
        simp only [fastNumberMoreAux] at hp
        injection hp with hpEq
        rw [← hpEq]
        exact ⟨Nat.le_refl i, hi⟩
    | succ fuel ih =>
        intro i mant nd hi p hp
        unfold fastNumberMoreAux at hp
        try dsimp only at hp
        split at hp
        · rename_i h8
          split at hp
          · injection hp with hpEq
            rw [← hpEq]
            exact ⟨Nat.le_refl i, hi⟩
          · rename_i hlen0
            split at hp
            · cases hp
            · rename_i hov
              have hlen' : (digitRun (loadU64LE d i)).len ≤ 8 := by
                unfold digitRun
                exact hDigitRunLen_le (loadU64LE d i).toNat
              split at hp
              · injection hp with hpEq
                rw [← hpEq]
                try dsimp only
                constructor <;> omega
              · have hi' : i + (digitRun (loadU64LE d i)).len ≤ n := by
                  omega
                have hrec := ih (i + (digitRun (loadU64LE d i)).len)
                  (mant * pow10u (digitRun (loadU64LE d i)).len +
                    (digitValue (digitRun (loadU64LE d i)).x
                      (digitRun (loadU64LE d i)).len).toNat)
                  (nd + (digitRun (loadU64LE d i)).len) hi' p hp
                exact ⟨by omega, hrec.2⟩
        · exact hScalar (n + 1) i mant nd hi p hp
  have hFrac : ∀ (fuel i mant nd frac : Nat), i ≤ n →
      ∀ p : Nat × Nat × Nat × Nat,
        fastNumberFracAux d n fuel i mant nd frac = some p →
          i ≤ p.1 ∧ p.1 ≤ n := by
    intro fuel
    induction fuel with
    | zero =>
        intro i mant nd frac hi p hp
        simp only [fastNumberFracAux] at hp
        injection hp with hpEq
        rw [← hpEq]
        exact ⟨Nat.le_refl i, hi⟩
    | succ fuel ih =>
        intro i mant nd frac hi p hp
        unfold fastNumberFracAux at hp
        try dsimp only at hp
        split at hp
        · rename_i hlt
          split at hp
          · rename_i hdig
            split at hp
            · cases hp
            · rename_i hnd
              have hrec := ih (i + 1)
                (mant * 10 + ((parserNumberByte d i).toNat - 0x30))
                (nd + 1) (frac + 1) (by omega) p hp
              exact ⟨by omega, hrec.2⟩
          · injection hp with hpEq
            rw [← hpEq]
            exact ⟨Nat.le_refl i, hi⟩
        · injection hp with hpEq
          rw [← hpEq]
          exact ⟨Nat.le_refl i, hi⟩
  have hNoneFalse : ∀ {r : FastNumber}, r = FastNumber.none →
      (r.kind = .integer ∨ r.kind = .floating) → False := by
    intro r hr hk
    rw [hr] at hk
    simpa [FastNumber.none] using hk
  have hFinish : ∀ (ops : FloatPrimitiveOps) (neg : Bool)
      (mant nd i : Nat), i ≤ n →
      ∀ r : FastNumber,
        fastNumberFinish ops d n neg mant nd i = r →
          (r.kind = .integer ∨ r.kind = .floating) → r.end ≤ n := by
    intro ops neg mant nd i hi r hr hkind
    unfold fastNumberFinish at hr
    by_cases hdot : i < n ∧ parserNumberByte d i = 0x2E
    · rw [if_pos hdot] at hr
      try dsimp only at hr
      by_cases h1 : i + 1 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i + 1)) = false
      · rw [if_pos h1] at hr
        exact (hNoneFalse hr.symm hkind).elim
      · rw [if_neg h1] at hr
        by_cases h2 : nd ≥ 15
        · rw [if_pos h2] at hr
          exact (hNoneFalse hr.symm hkind).elim
        · rw [if_neg h2] at hr
          by_cases h3 : i + 1 + 1 ≥ n ∨
              ModelFused.isDigit (parserNumberByte d (i + 1 + 1)) = false
          · rw [if_pos h3] at hr
            by_cases hlt : i + 1 + 1 < n
            · rw [if_pos hlt] at hr
              by_cases h4 : parserNumberByte d (i + 1 + 1) = 0x65 ∨
                  parserNumberByte d (i + 1 + 1) = 0x45
              · rw [if_pos h4] at hr
                exact (hNoneFalse hr.symm hkind).elim
              · rw [if_neg h4] at hr
                by_cases h5 : i + 1 + 1 < n ∧
                    ModelFused.isRunEnd (parserNumberByte d (i + 1 + 1)) = false
                · rw [if_pos h5] at hr
                  exact (hNoneFalse hr.symm hkind).elim
                · rw [if_neg h5] at hr
                  rw [← hr]
                  simp [FastNumber.end, fastNumberFinishFloating]
                  have hnotge : ¬ (i + 1 ≥ n) := fun h => h1 (Or.inl h)
                  omega
            · rw [if_neg hlt] at hr
              have hzero : ¬ ((0 : UInt8) = 0x65 ∨
                  (0 : UInt8) = 0x45) := by decide
              rw [if_neg hzero] at hr
              rw [if_neg (fun hb : i + 1 + 1 < n ∧
                  ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at hr
              rw [← hr]
              simp [FastNumber.end, fastNumberFinishFloating]
              have hnotge : ¬ (i + 1 ≥ n) := fun h => h1 (Or.inl h)
              omega
          · rw [if_neg h3] at hr
            cases hloop : fastNumberFracLoop d n (i + 1) mant nd 0 with
            | none =>
                rw [hloop] at hr
                exact (hNoneFalse hr.symm hkind).elim
            | some p =>
                rw [hloop] at hr
                try dsimp only at hr
                by_cases hlt : p.1 < n
                · rw [if_pos hlt] at hr
                  by_cases h4 : parserNumberByte d p.1 = 0x65 ∨
                      parserNumberByte d p.1 = 0x45
                  · rw [if_pos h4] at hr
                    exact (hNoneFalse hr.symm hkind).elim
                  · rw [if_neg h4] at hr
                    by_cases h5 : p.1 < n ∧
                        ModelFused.isRunEnd (parserNumberByte d p.1) = false
                    · rw [if_pos h5] at hr
                      exact (hNoneFalse hr.symm hkind).elim
                    · rw [if_neg h5] at hr
                      rw [← hr]
                      simp [FastNumber.end, fastNumberFinishFloating]
                      have hnotge : ¬ (i + 1 ≥ n) := fun h => h1 (Or.inl h)
                      have hi1le : i + 1 ≤ n := by omega
                      exact (hFrac (n + 1) (i + 1) mant nd 0 hi1le p hloop).2
                · rw [if_neg hlt] at hr
                  have hzero : ¬ ((0 : UInt8) = 0x65 ∨
                      (0 : UInt8) = 0x45) := by decide
                  rw [if_neg hzero] at hr
                  rw [if_neg (fun hb : p.1 < n ∧
                      ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at hr
                  rw [← hr]
                  simp [FastNumber.end, fastNumberFinishFloating]
                  have hnotge : ¬ (i + 1 ≥ n) := fun h => h1 (Or.inl h)
                  have hi1le : i + 1 ≤ n := by omega
                  exact (hFrac (n + 1) (i + 1) mant nd 0 hi1le p hloop).2
    · rw [if_neg hdot] at hr
      try dsimp only at hr
      by_cases hlt : i < n
      · rw [if_pos hlt] at hr
        by_cases h4 : parserNumberByte d i = 0x65 ∨
            parserNumberByte d i = 0x45
        · rw [if_pos h4] at hr
          rw [← hr] at hkind
          simp [FastNumber.none] at hkind
        · rw [if_neg h4] at hr
          by_cases h5 : i < n ∧
              ModelFused.isRunEnd (parserNumberByte d i) = false
          · rw [if_pos h5] at hr
            rw [← hr] at hkind
            simp [FastNumber.none] at hkind
          · rw [if_neg h5] at hr
            rw [← hr]
            simp [FastNumber.end]
            exact hi
      · rw [if_neg hlt] at hr
        have hzero : ¬ ((0 : UInt8) = 0x65 ∨
            (0 : UInt8) = 0x45) := by decide
        rw [if_neg hzero] at hr
        rw [if_neg (fun hb : i < n ∧
            ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at hr
        rw [← hr]
        simp [FastNumber.end]
        exact hi
  have hAt : ∀ (ops : FloatPrimitiveOps) (r : FastNumber),
      fastNumberAtWithOps ops d n start = r →
        (r.kind = .integer ∨ r.kind = .floating) → r.end ≤ n := by
    intro ops r hr hkind
    unfold fastNumberAtWithOps at hr
    try dsimp only at hr
    generalize hi0def :
      (if parserNumberByte d start = 0x2D then start + 1 else start) = i0 at hr
    split at hr
    · exact (hNoneFalse hr.symm hkind).elim
    · rename_i hge0
      have hi0lt : i0 < n := by omega
      split at hr
      · exact (hNoneFalse hr.symm hkind).elim
      · rename_i hle39
        split at hr
        · rename_i hzero
          split at hr
          · exact (hNoneFalse hr.symm hkind).elim
          · rename_i hnotdigit
            have hi1 : i0 + 1 ≤ n := by omega
            exact hFinish ops _ 0 1 (i0 + 1) hi1 r hr hkind
        · rename_i hnz
          split at hr
          · have hResBound : ∀ p : Nat × Nat × Nat,
                (if i0 + 8 ≤ n then
                  let dr := digitRun (loadU64LE d i0)
                  let mant := (digitValue dr.x dr.len).toNat
                  let nd := dr.len
                  let i := i0 + dr.len
                  if dr.len = 8 then fastNumberMoreLoop d n i mant nd
                  else some (mant, nd, i)
                else fastNumberScalarLoop d n i0 0 0) = some p →
                p.2.2 ≤ n := by
              intro p hp
              by_cases h8 : i0 + 8 ≤ n
              · rw [if_pos h8] at hp
                try dsimp only at hp
                by_cases hlen8 : (digitRun (loadU64LE d i0)).len = 8
                · rw [if_pos hlen8] at hp
                  have hlen' : (digitRun (loadU64LE d i0)).len ≤ 8 := by
                    unfold digitRun
                    exact hDigitRunLen_le (loadU64LE d i0).toNat
                  have hi' : i0 + (digitRun (loadU64LE d i0)).len ≤ n := by
                    omega
                  exact (hMore (n + 1)
                    (i0 + (digitRun (loadU64LE d i0)).len)
                    (digitValue (digitRun (loadU64LE d i0)).x
                      (digitRun (loadU64LE d i0)).len).toNat
                    (digitRun (loadU64LE d i0)).len hi' p
                    (by simpa [fastNumberMoreLoop] using hp)).2
                · rw [if_neg hlen8] at hp
                  injection hp with hpEq
                  rw [← hpEq]
                  have hlen' : (digitRun (loadU64LE d i0)).len ≤ 8 := by
                    unfold digitRun
                    exact hDigitRunLen_le (loadU64LE d i0).toNat
                  try dsimp only
                  omega
              · rw [if_neg h8] at hp
                exact (hScalar (n + 1) i0 0 0 (by omega) p hp).2
            generalize hresdef :
              (if i0 + 8 ≤ n then
                let dr := digitRun (loadU64LE d i0)
                let mant := (digitValue dr.x dr.len).toNat
                let nd := dr.len
                let i := i0 + dr.len
                if dr.len = 8 then fastNumberMoreLoop d n i mant nd
                else some (mant, nd, i)
              else fastNumberScalarLoop d n i0 0 0) = res at hr
            cases res with
            | none =>
                try dsimp only at hr
                exact (hNoneFalse hr.symm hkind).elim
            | some p =>
                try dsimp only at hr
                have hpbound : p.2.2 ≤ n := hResBound p hresdef
                exact hFinish ops _ p.1 p.2.1 p.2.2 hpbound r hr hkind
          · exact (hNoneFalse hr.symm hkind).elim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fastNumberAtSource, fastNumberAtModel, hn]
  · exact ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩
  · intro r hr hk
    exact hAt leanFloatOps r hr (Or.inl hk)
  · intro r hr hk
    exact hAt leanFloatOps r hr (Or.inr hk)
  · intro r hr hkfl
    have hEq : fastNumberAtWithOps leanFloatOps d d.size start = r := by
      simpa [fastNumberAtSource, hn] using hr
    have hbits : fastNumberBitsUnderX3 leanFloatOps d start r.end =
        Float.toBits r.fval := by
      unfold fastNumberBitsUnderX3
      rw [hEq]
      simp [hkfl]
    constructor
    · rw [hbits]
      have hfb := float_ofBits_floatBitsInt r.fval
      have hfb' : Float.ofBits (Float.toBits r.fval) = r.fval := by
        simpa [floatBitsInt, UInt64.ofNat_toNat] using hfb
      exact hfb'.symm
    · exact zigF64Lowering_lean

/-! ## `Parser.parseNumberGeneral` model -/

structure NumberGeneralDigitState where
  i : Nat
  mant : Nat
  nd : Nat
  overflow : Bool
deriving Repr

structure NumberGeneralFracState where
  i : Nat
  mant : Nat
  nd : Nat
  overflow : Bool
  frac : Nat
deriving Repr

structure NumberGeneralExpState where
  i : Nat
  exp : Int
  big : Bool
deriving Repr

private inductive WindowAuxStep where
  | done (s : NumberGeneralDigitState)
  | more (i mant nd : Nat) (ov : Bool)

private def windowAuxAdvance (d : Bytes) (n : Nat) (i mant nd : Nat)
    (ov : Bool) : WindowAuxStep :=
  if i + 8 ≤ n then
    let dr := digitRun (loadU64LE d i)
    if dr.len = 0 then
      .done { i := i, mant := mant, nd := nd, overflow := ov }
    else
      let value := (digitValue dr.x dr.len).toNat
      let p : Nat × Bool :=
        if nd = 0 then (value, ov)
        else if ov = false then
          let scale := pow10u dr.len
          if mant > (u64Max - value) / scale then (mant, true)
          else (mant * scale + value, false)
        else (mant, ov)
      let i' := i + dr.len
      let nd' := nd + dr.len
      if dr.len < 8 then
        .done { i := i', mant := p.1, nd := nd', overflow := p.2 }
      else
        .more i' p.1 nd' p.2
  else
    .done { i := i, mant := mant, nd := nd, overflow := ov }

private def parseNumberGeneralWindowAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool → NumberGeneralDigitState
  | 0, i, mant, nd, ov =>
      { i := i, mant := mant, nd := nd, overflow := ov }
  | fuel + 1, i, mant, nd, ov =>
      match windowAuxAdvance d n i mant nd ov with
      | .done s => s
      | .more i' m' nd' ov' =>
          parseNumberGeneralWindowAux d n fuel i' m' nd' ov'

def parseNumberGeneralWindowLoop (d : Bytes) (n i mant nd : Nat)
    (ov : Bool) : NumberGeneralDigitState :=
  parseNumberGeneralWindowAux d n (n + 1) i mant nd ov

private def parseNumberGeneralScalarAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool → NumberGeneralDigitState
  | 0, i, mant, nd, ov =>
      { i := i, mant := mant, nd := nd, overflow := ov }
  | fuel + 1, i, mant, nd, ov =>
      if i < n then
        let ch := parserNumberByte d i
        if ModelFused.isDigit ch then
          let dg := ch.toNat - 0x30
          let p : Nat × Bool :=
            if nd < 19 then (mant * 10 + dg, ov)
            else if ov = false then
              if mant > (u64Max - dg) / 10 then (mant, true)
              else (mant * 10 + dg, false)
            else (mant, ov)
          parseNumberGeneralScalarAux d n fuel (i + 1) p.1 (nd + 1) p.2
        else
          { i := i, mant := mant, nd := nd, overflow := ov }
      else
        { i := i, mant := mant, nd := nd, overflow := ov }

def parseNumberGeneralScalarLoop (d : Bytes) (n i mant nd : Nat)
    (ov : Bool) : NumberGeneralDigitState :=
  parseNumberGeneralScalarAux d n (n + 1) i mant nd ov

private def parseNumberGeneralFracAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool → Nat → NumberGeneralFracState
  | 0, i, mant, nd, ov, frac =>
      { i := i, mant := mant, nd := nd, overflow := ov, frac := frac }
  | fuel + 1, i, mant, nd, ov, frac =>
      if i < n then
        let ch := parserNumberByte d i
        if ModelFused.isDigit ch then
          let dg := ch.toNat - 0x30
          let p : Nat × Bool :=
            if nd < 19 then (mant * 10 + dg, ov)
            else if ov = false then
              if mant > (u64Max - dg) / 10 then (mant, true)
              else (mant * 10 + dg, false)
            else (mant, ov)
          parseNumberGeneralFracAux d n fuel (i + 1) p.1 (nd + 1) p.2
            (frac + 1)
        else
          { i := i, mant := mant, nd := nd, overflow := ov, frac := frac }
      else
        { i := i, mant := mant, nd := nd, overflow := ov, frac := frac }

def parseNumberGeneralFracLoop (d : Bytes) (n i mant nd : Nat)
    (ov : Bool) (frac : Nat) : NumberGeneralFracState :=
  parseNumberGeneralFracAux d n (n + 1) i mant nd ov frac

private def parseNumberGeneralExpAux (d : Bytes) (n : Nat) :
    Nat → Nat → Nat → Bool → NumberGeneralExpState
  | 0, i, e, big => { i := i, exp := Int.ofNat e, big := big }
  | fuel + 1, i, e, big =>
      if i < n then
        let ch := parserNumberByte d i
        if ModelFused.isDigit ch then
          if e < 100000 then
            parseNumberGeneralExpAux d n fuel (i + 1)
              (e * 10 + (ch.toNat - 0x30)) big
          else
            parseNumberGeneralExpAux d n fuel (i + 1) e true
        else
          { i := i, exp := Int.ofNat e, big := big }
      else
        { i := i, exp := Int.ofNat e, big := big }

def parseNumberGeneralExpLoop (d : Bytes) (n i e : Nat)
    (big : Bool) : NumberGeneralExpState :=
  parseNumberGeneralExpAux d n (n + 1) i e big

/-- The exact byte slice of an accepted number lexeme. -/
def parserNumberDocSlice (d : Bytes) (start stop : Nat) : List UInt8 :=
  ((d.drop start).take (stop - start)).toList

/-- The source `Parser.parseNumberGeneral` outcome: an exact `bad_number`
refusal offset, or an accepted constructor action at the cursor after the
lexeme. -/
inductive NumberGeneralResult where
  | refused (reason : Nat) (offset : Nat)
  | signed (stop : Nat) (value : Int)
  | unsigned (stop : Nat) (value : Nat)
  | float (stop : Nat) (value : Float)
  | bigint (stop : Nat) (lexeme : List UInt8)
  | floatLexeme (stop : Nat) (lexeme : List UInt8)
deriving Repr

private def parseNumberGeneralHasDot (d : Bytes) (n i1 : Nat) : Bool :=
  if i1 < n ∧ parserNumberByte d i1 = 0x2E then true else false

private def parseNumberGeneralHasExp (d : Bytes) (n i2 : Nat) : Bool :=
  if i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨
        parserNumberByte d i2 = 0x45) then true else false

private def parseNumberGeneralFracRes (d : Bytes) (n i1 mant1 nd1 : Nat)
    (ov1 : Bool) : Except Nat NumberGeneralFracState :=
  if i1 < n ∧ parserNumberByte d i1 = 0x2E then
    let iDot := i1 + 1
    if iDot ≥ n ∨
        ModelFused.isDigit (parserNumberByte d iDot) = false then
      .error iDot
    else
      .ok (parseNumberGeneralFracLoop d n iDot mant1 nd1 ov1 0)
  else
    .ok { i := i1, mant := mant1, nd := nd1, overflow := ov1, frac := 0 }

private def parseNumberGeneralExpRes (d : Bytes) (n i2 : Nat) :
    Except Nat NumberGeneralExpState :=
  if i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨
        parserNumberByte d i2 = 0x45) then
    let iE := i2 + 1
    let signStep : Int × Nat :=
      if iE < n ∧
          (parserNumberByte d iE = 0x2B ∨
            parserNumberByte d iE = 0x2D) then
        (if parserNumberByte d iE = 0x2D then (-1 : Int) else 1,
          iE + 1)
      else ((1 : Int), iE)
    let esign := signStep.1
    let iSign := signStep.2
    if iSign ≥ n ∨
        ModelFused.isDigit (parserNumberByte d iSign) = false then
      .error iSign
    else
      let eState := parseNumberGeneralExpLoop d n iSign 0 false
      let expVal : Int :=
        if eState.big then 0 else esign * eState.exp
      .ok { i := eState.i, exp := expVal, big := eState.big }
  else
    .ok { i := i2, exp := 0, big := false }

/-- The shared tail of `parseNumberGeneralSource` after the initial digit state
is produced: fraction, exponent, run-end check and construction dispatch. -/
private def parseNumberGeneralTail (d : Bytes) (n start : Nat) (neg : Bool)
    (i1 mant1 nd1 : Nat) (ov1 : Bool) : NumberGeneralResult :=
  let hasDot := parseNumberGeneralHasDot d n i1
  match parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 with
  | .error off => .refused sinkReasonBadNumber off
  | .ok st2 =>
      let i2 := st2.i
      let hasExp := parseNumberGeneralHasExp d n i2
      match parseNumberGeneralExpRes d n i2 with
      | .error off => .refused sinkReasonBadNumber off
      | .ok st3 =>
          let i3 := st3.i
          if i3 < n ∧ ModelFused.isRunEnd (parserNumberByte d i3) = false
          then .refused sinkReasonBadNumber i3
          else
            let finish := i3
            let lexeme := parserNumberDocSlice d start finish
            if hasDot || hasExp then
              let e10 : Int := st3.exp - Int.ofNat st2.frac
              if st2.overflow = false ∧ st3.big = false ∧
                  st2.nd ≤ 15 ∧ -22 ≤ e10 ∧ e10 ≤ 22 then
                let v0 : Float :=
                  leanFloatOps.ofUInt64 (UInt64.ofNat st2.mant)
                let v1 : Float :=
                  if e10 > 0 then
                    leanFloatOps.mul v0 (pow10 e10.toNat)
                  else if e10 < 0 then
                    leanFloatOps.div v0 (pow10 (-e10).toNat)
                  else v0
                let v : Float := if neg then -v1 else v1
                .float finish v
              else .floatLexeme finish lexeme
            else if st2.overflow then
              .bigint finish lexeme
            else if neg then
              if st2.mant > 2 ^ 63 then
                .bigint finish lexeme
              else if st2.mant = 2 ^ 63 then
                .signed finish (-(Int.ofNat (2 ^ 63)))
              else
                .signed finish (-(Int.ofNat st2.mant))
            else if st2.mant ≤ 2 ^ 63 - 1 then
              .signed finish (Int.ofNat st2.mant)
            else
              .unsigned finish st2.mant

/-- The source `Parser.parseNumberGeneral` grammar and construction dispatch. -/
def parseNumberGeneralSource (d : Bytes) (n start : Nat) :
    NumberGeneralResult :=
  let neg := parserNumberByte d start = 0x2D
  let i0 := if neg then start + 1 else start
  if i0 ≥ n then .refused sinkReasonBadNumber i0
  else
    let c0 := parserNumberByte d i0
    let init : Option NumberGeneralDigitState :=
      if c0 = 0x30 then
        some { i := i0 + 1, mant := 0, nd := 1, overflow := false }
      else if 0x31 ≤ c0 ∧ c0 ≤ 0x39 then
        let w := parseNumberGeneralWindowLoop d n i0 0 0 false
        let sc := parseNumberGeneralScalarLoop d n w.i w.mant w.nd w.overflow
        some sc
      else none
    match init with
    | none => .refused sinkReasonBadNumber i0
    | some st1 =>
        parseNumberGeneralTail d n start neg st1.i st1.mant st1.nd st1.overflow

/-- Postcondition of `parseNumberGeneralSource`: exact lexeme slice and
value/refusal bounds for every outcome branch. -/
def ParseNumberGeneralSourcePost (d : Bytes) (n start : Nat)
    (r : NumberGeneralResult) : Prop :=
  match r with
  | .refused reason off =>
      reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n
  | .signed stop v =>
      start < stop ∧ stop ≤ n ∧
        parserNumberDocSlice d start stop ≠ [] ∧
        -(Int.ofNat (2 ^ 63)) ≤ v ∧ v < Int.ofNat (2 ^ 63)
  | .unsigned stop v =>
      start < stop ∧ stop ≤ n ∧
        parserNumberDocSlice d start stop ≠ [] ∧
        Int.ofNat (2 ^ 63) ≤ v
  | .float stop f =>
      start < stop ∧ stop ≤ n ∧
        parserNumberDocSlice d start stop ≠ []
  | .bigint stop lex =>
      start < stop ∧ stop ≤ n ∧
        lex = parserNumberDocSlice d start stop ∧ lex ≠ []
  | .floatLexeme stop lex =>
      start < stop ∧ stop ≤ n ∧
        lex = parserNumberDocSlice d start stop ∧ lex ≠ []

private theorem parseNumberGeneralSourcePost_plain (d : Bytes) (n start : Nat) :
    ∀ {r : NumberGeneralResult},
      ParseNumberGeneralSourcePost d n start r →
      (match r with
       | .refused reason off =>
           reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n
       | .signed stop v =>
           stop ≤ n ∧ -(Int.ofNat (2 ^ 63)) ≤ v ∧ v < Int.ofNat (2 ^ 63)
       | .unsigned stop v => stop ≤ n ∧ Int.ofNat (2 ^ 63) ≤ v
       | .float stop f => stop ≤ n
       | .bigint stop lex => stop ≤ n ∧ lex = parserNumberDocSlice d start stop
       | .floatLexeme stop lex =>
           stop ≤ n ∧ lex = parserNumberDocSlice d start stop) := by
  intro r h
  cases r with
  | refused reason off => exact h
  | signed stop v => exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | unsigned stop v => exact ⟨h.2.1, h.2.2.2⟩
  | float stop f => exact h.2.1
  | bigint stop lex => exact ⟨h.2.1, h.2.2.1⟩
  | floatLexeme stop lex => exact ⟨h.2.1, h.2.2.1⟩

private theorem digitRunLen_le_eight (v : Nat) :
    Zjson.Theory.ZigSubset.SourceClosure.digitRunLen v ≤ 8 := by
  unfold Zjson.Theory.ZigSubset.SourceClosure.digitRunLen
  split
  · exact Nat.le_refl 8
  · have h := Zjson.Theory.ZigSubset.SourceClosure.ctzNatAux_le
      (Zjson.Theory.ZigSubset.SourceClosure.digitRunH v) 64
    omega

private theorem parseNumberGeneralScalarAux_bounds (d : Bytes) (n : Nat) :
    ∀ fuel i mant nd ov, i ≤ n ->
      i ≤ (parseNumberGeneralScalarAux d n fuel i mant nd ov).i ∧
      (parseNumberGeneralScalarAux d n fuel i mant nd ov).i ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro i mant nd ov hi
    exact ⟨Nat.le_refl i, hi⟩
  | succ fuel ih =>
    intro i mant nd ov hi
    unfold parseNumberGeneralScalarAux
    by_cases hlt : i < n
    · rw [if_pos hlt]
      dsimp only
      by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
      · rw [if_pos hdig]
        refine ⟨?_, ?_⟩
        · exact Nat.le_trans (show i ≤ i + 1 from by omega)
            (ih (i + 1) _ (nd + 1) _ (by omega)).1
        · exact (ih (i + 1) _ (nd + 1) _ (by omega)).2
      · rw [if_neg hdig]
        exact ⟨Nat.le_refl i, hi⟩
    · rw [if_neg hlt]
      exact ⟨Nat.le_refl i, hi⟩

private theorem parseNumberGeneralScalarAux_progress (d : Bytes) (n : Nat) :
    ∀ fuel i mant nd ov, 0 < fuel -> i < n ->
      ModelFused.isDigit (parserNumberByte d i) = true ->
      i < (parseNumberGeneralScalarAux d n fuel i mant nd ov).i := by
  intro fuel
  cases fuel with
  | zero =>
    intro i mant nd ov h0 hlt hdig
    omega
  | succ fuel =>
    intro i mant nd ov _ hlt hdig
    unfold parseNumberGeneralScalarAux
    rw [if_pos hlt]
    dsimp only
    rw [if_pos hdig]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (parseNumberGeneralScalarAux_bounds d n fuel (i + 1) _ (nd + 1) _
        (by omega)).1

private theorem parseNumberGeneralFracAux_bounds (d : Bytes) (n : Nat) :
    ∀ fuel i mant nd ov frac, i ≤ n ->
      i ≤ (parseNumberGeneralFracAux d n fuel i mant nd ov frac).i ∧
      (parseNumberGeneralFracAux d n fuel i mant nd ov frac).i ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro i mant nd ov frac hi
    exact ⟨Nat.le_refl i, hi⟩
  | succ fuel ih =>
    intro i mant nd ov frac hi
    unfold parseNumberGeneralFracAux
    by_cases hlt : i < n
    · rw [if_pos hlt]
      dsimp only
      by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
      · rw [if_pos hdig]
        refine ⟨?_, ?_⟩
        · exact Nat.le_trans (show i ≤ i + 1 from by omega)
            (ih (i + 1) _ (nd + 1) _ (frac + 1) (by omega)).1
        · exact (ih (i + 1) _ (nd + 1) _ (frac + 1) (by omega)).2
      · rw [if_neg hdig]
        exact ⟨Nat.le_refl i, hi⟩
    · rw [if_neg hlt]
      exact ⟨Nat.le_refl i, hi⟩

private theorem windowAux_succ (d : Bytes) (n fuel i mant nd : Nat) (ov : Bool) :
    parseNumberGeneralWindowAux d n (fuel + 1) i mant nd ov =
      (match windowAuxAdvance d n i mant nd ov with
       | .done s => s
       | .more i' m' nd' ov' =>
           parseNumberGeneralWindowAux d n fuel i' m' nd' ov') := by rfl

private theorem windowAuxAdvance_bounds (d : Bytes) (n i mant nd : Nat)
    (ov : Bool) (hi : i ≤ n) :
    match windowAuxAdvance d n i mant nd ov with
    | .done s => i ≤ s.i ∧ s.i ≤ n
    | .more i' _ _ _ => i < i' ∧ i' ≤ n := by
  unfold windowAuxAdvance
  dsimp only
  by_cases h8 : i + 8 ≤ n
  · rw [if_pos h8]
    try dsimp only
    by_cases hlen0 : (digitRun (loadU64LE d i)).len = 0
    · rw [if_pos hlen0]
      exact ⟨Nat.le_refl i, hi⟩
    · rw [if_neg hlen0]
      have hlen_le : (digitRun (loadU64LE d i)).len ≤ 8 :=
        digitRunLen_le_eight _
      by_cases hlt8 : (digitRun (loadU64LE d i)).len < 8
      · rw [if_pos hlt8]
        dsimp only
        have hlen7 : (digitRun (loadU64LE d i)).len ≤ 7 :=
          Nat.le_of_lt_succ hlt8
        have h7n : i + 7 ≤ n :=
          Nat.le_trans (Nat.add_le_add_left (by decide : (7 : Nat) ≤ 8) i)
            h8
        constructor
        · exact Nat.le_add_right i _
        · exact Nat.le_trans (Nat.add_le_add_left hlen7 i) h7n
      · rw [if_neg hlt8]
        dsimp only
        have hlen8 : (digitRun (loadU64LE d i)).len = 8 :=
          Nat.le_antisymm hlen_le (Nat.le_of_not_lt hlt8)
        constructor
        · rw [hlen8]
          omega
        · rw [hlen8]
          exact h8
  · rw [if_neg h8]
    exact ⟨Nat.le_refl i, hi⟩

private theorem parseNumberGeneralWindowAux_bounds (d : Bytes) (n : Nat) :
    ∀ fuel i mant nd ov, i ≤ n ->
      i ≤ (parseNumberGeneralWindowAux d n fuel i mant nd ov).i ∧
      (parseNumberGeneralWindowAux d n fuel i mant nd ov).i ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov hi
      exact ⟨Nat.le_refl i, hi⟩
  | succ fuel ih =>
      intro i mant nd ov hi
      rw [windowAux_succ]
      have hb := windowAuxAdvance_bounds d n i mant nd ov hi
      cases hadv : windowAuxAdvance d n i mant nd ov with
      | done s =>
          rw [hadv] at hb
          exact hb
      | more i' m' nd' ov' =>
          rw [hadv] at hb
          have hrec := ih i' m' nd' ov' hb.2
          exact ⟨Nat.le_trans (Nat.le_of_lt hb.1) hrec.1, hrec.2⟩

private theorem parseNumberGeneralExpAux_bounds (d : Bytes) (n : Nat) :
    ∀ fuel i e big, i ≤ n ->
      i ≤ (parseNumberGeneralExpAux d n fuel i e big).i ∧
      (parseNumberGeneralExpAux d n fuel i e big).i ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro i e big hi
    exact ⟨Nat.le_refl i, hi⟩
  | succ fuel ih =>
    intro i e big hi
    unfold parseNumberGeneralExpAux
    by_cases hlt : i < n
    · rw [if_pos hlt]
      dsimp only
      by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
      · rw [if_pos hdig]
        by_cases he : e < 100000
        · rw [if_pos he]
          refine ⟨?_, ?_⟩
          · exact Nat.le_trans (show i ≤ i + 1 from by omega)
              (ih (i + 1) _ big (by omega)).1
          · exact (ih (i + 1) _ big (by omega)).2
        · rw [if_neg he]
          refine ⟨?_, ?_⟩
          · exact Nat.le_trans (show i ≤ i + 1 from by omega)
              (ih (i + 1) _ true (by omega)).1
          · exact (ih (i + 1) _ true (by omega)).2
      · rw [if_neg hdig]
        exact ⟨Nat.le_refl i, hi⟩
    · rw [if_neg hlt]
      exact ⟨Nat.le_refl i, hi⟩

private theorem parseNumberGeneralFracRes_error (d : Bytes) (n start i1 mant1 nd1 : Nat)
    (ov1 : Bool) (off : Nat)
    (hstart : start ≤ i1) (hi1n : i1 ≤ n)
    (h : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = .error off) :
    start ≤ off ∧ off ≤ n := by
  unfold parseNumberGeneralFracRes at h
  by_cases hdot : i1 < n ∧ parserNumberByte d i1 = 0x2E
  · rw [if_pos hdot] at h
    try dsimp only at h
    by_cases herr : i1 + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false
    · rw [if_pos herr] at h
      try dsimp only at h
      have hoff : i1 + 1 = off := by injection h
      omega
    · rw [if_neg herr] at h
      try dsimp only at h
      cases h
  · rw [if_neg hdot] at h
    try dsimp only at h
    cases h

private theorem parseNumberGeneralFracRes_ok (d : Bytes) (n start i1 mant1 nd1 : Nat)
    (ov1 : Bool) (st2 : NumberGeneralFracState)
    (hstart : start ≤ i1) (hi1n : i1 ≤ n)
    (h : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = .ok st2) :
    i1 ≤ st2.i ∧ st2.i ≤ n := by
  unfold parseNumberGeneralFracRes at h
  by_cases hdot : i1 < n ∧ parserNumberByte d i1 = 0x2E
  · rw [if_pos hdot] at h
    try dsimp only at h
    by_cases herr : i1 + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false
    · rw [if_pos herr] at h
      cases h
    · rw [if_neg herr] at h
      try dsimp only at h
      have hst2Loop :
          parseNumberGeneralFracLoop d n (i1 + 1) mant1 nd1 ov1 0 = st2 := by
        injection h
      have hst2 :
          parseNumberGeneralFracAux d n (n + 1) (i1 + 1) mant1 nd1 ov1 0 = st2 := by
        simpa [parseNumberGeneralFracLoop] using hst2Loop
      have hb := parseNumberGeneralFracAux_bounds d n (n + 1) (i1 + 1)
        mant1 nd1 ov1 0 (by omega)
      rw [hst2] at hb
      omega
  · rw [if_neg hdot] at h
    try dsimp only at h
    have hst2 :
        ({ i := i1, mant := mant1, nd := nd1, overflow := ov1,
            frac := 0 } : NumberGeneralFracState) = st2 := by
      injection h
    subst st2
    exact ⟨Nat.le_refl i1, hi1n⟩

private theorem parseNumberGeneralExpRes_error (d : Bytes) (n start i2 : Nat) (off : Nat)
    (hstart : start ≤ i2) (hi2n : i2 ≤ n)
    (h : parseNumberGeneralExpRes d n i2 = .error off) :
    start ≤ off ∧ off ≤ n := by
  unfold parseNumberGeneralExpRes at h
  by_cases hcond : i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨ parserNumberByte d i2 = 0x45)
  · rw [if_pos hcond] at h
    try dsimp only at h
    by_cases hsign : i2 + 1 < n ∧
        (parserNumberByte d (i2 + 1) = 0x2B ∨
          parserNumberByte d (i2 + 1) = 0x2D)
    · rw [if_pos hsign] at h
      try dsimp only at h
      by_cases herr : i2 + 2 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i2 + 2)) = false
      · rw [if_pos herr] at h
        try dsimp only at h
        have hoff : i2 + 2 = off := by injection h
        omega
      · rw [if_neg herr] at h
        try dsimp only at h
        cases h
    · rw [if_neg hsign] at h
      try dsimp only at h
      by_cases herr : i2 + 1 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i2 + 1)) = false
      · rw [if_pos herr] at h
        try dsimp only at h
        have hoff : i2 + 1 = off := by injection h
        omega
      · rw [if_neg herr] at h
        try dsimp only at h
        cases h
  · rw [if_neg hcond] at h
    try dsimp only at h
    cases h

private theorem parseNumberGeneralExpRes_ok (d : Bytes) (n start i2 : Nat)
    (st3 : NumberGeneralExpState)
    (hstart : start ≤ i2) (hi2n : i2 ≤ n)
    (h : parseNumberGeneralExpRes d n i2 = .ok st3) :
    i2 ≤ st3.i ∧ st3.i ≤ n := by
  unfold parseNumberGeneralExpRes at h
  by_cases hcond : i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨ parserNumberByte d i2 = 0x45)
  · rw [if_pos hcond] at h
    try dsimp only at h
    by_cases hsign : i2 + 1 < n ∧
        (parserNumberByte d (i2 + 1) = 0x2B ∨
          parserNumberByte d (i2 + 1) = 0x2D)
    · rw [if_pos hsign] at h
      try dsimp only at h
      by_cases herr : i2 + 2 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i2 + 2)) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        try dsimp only at h
        have hst3 :
            ({ i := (parseNumberGeneralExpLoop d n (i2 + 2) 0 false).i,
                exp := if (parseNumberGeneralExpLoop d n (i2 + 2) 0 false).big
                  then 0
                  else (if parserNumberByte d (i2 + 1) = 0x2D then (-1 : Int)
                    else 1) *
                    (parseNumberGeneralExpLoop d n (i2 + 2) 0 false).exp,
                big := (parseNumberGeneralExpLoop d n (i2 + 2) 0 false).big } :
                NumberGeneralExpState) = st3 := by
          injection h
        have hb := parseNumberGeneralExpAux_bounds d n (n + 1) (i2 + 2)
          0 false (by omega)
        subst st3
        dsimp only
        rw [show parseNumberGeneralExpLoop d n (i2 + 2) 0 false =
          parseNumberGeneralExpAux d n (n + 1) (i2 + 2) 0 false from rfl]
        omega
    · rw [if_neg hsign] at h
      try dsimp only at h
      by_cases herr : i2 + 1 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i2 + 1)) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        try dsimp only at h
        have hst3 :
            ({ i := (parseNumberGeneralExpLoop d n (i2 + 1) 0 false).i,
                exp := if (parseNumberGeneralExpLoop d n (i2 + 1) 0 false).big
                  then 0
                  else (1 : Int) *
                    (parseNumberGeneralExpLoop d n (i2 + 1) 0 false).exp,
                big := (parseNumberGeneralExpLoop d n (i2 + 1) 0 false).big } :
                NumberGeneralExpState) = st3 := by
          injection h
        have hb := parseNumberGeneralExpAux_bounds d n (n + 1) (i2 + 1)
          0 false (by omega)
        subst st3
        dsimp only
        rw [show parseNumberGeneralExpLoop d n (i2 + 1) 0 false =
          parseNumberGeneralExpAux d n (n + 1) (i2 + 1) 0 false from rfl]
        omega
  · rw [if_neg hcond] at h
    try dsimp only at h
    have hst3 :
        ({ i := i2, exp := 0, big := false } : NumberGeneralExpState) = st3 := by
      injection h
    subst st3
    exact ⟨Nat.le_refl i2, hi2n⟩

private theorem parserNumberDocSlice_ne_nil (d : Bytes) {start stop : Nat}
    (hstart : start < stop) (hstop : stop ≤ d.size) :
    parserNumberDocSlice d start stop ≠ [] := by
  intro hnil
  have hempty : (d.drop start).take (stop - start) = ByteString.empty := by
    apply ByteString.eq_of_toList_eq
    simpa [parserNumberDocSlice, ByteString.toList_empty] using hnil
  have hj : stop ≤ d.length := by
    rw [ByteString.length_eq_size]
    exact hstop
  have heq := ModelFused.take_eq_empty_length (bs := d) (m := start) (j := stop)
    (Nat.le_of_lt hstart) hj hempty
  omega

private theorem parseNumberGeneralTail_post (d : Bytes) (n start : Nat) (neg : Bool)
    (i1 mant1 nd1 : Nat) (ov1 : Bool) (hn : n = d.size)
    (hstart_lt : start < i1) (hi1n : i1 ≤ n) :
    ∀ r : NumberGeneralResult,
      parseNumberGeneralTail d n start neg i1 mant1 nd1 ov1 = r →
        ParseNumberGeneralSourcePost d n start r := by
  intro r h
  unfold parseNumberGeneralTail at h
  simp only [parseNumberGeneralHasDot, parseNumberGeneralHasExp] at h
  generalize hfr : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = fr at h
  cases fr with
  | error off =>
      try dsimp only at h
      have hb := parseNumberGeneralFracRes_error d n start i1 mant1 nd1 ov1 off
        (by omega) hi1n hfr
      rw [← h]
      exact ⟨rfl, hb.1, hb.2⟩
  | ok st2 =>
      try dsimp only at h
      have hb2 := parseNumberGeneralFracRes_ok d n start i1 mant1 nd1 ov1 st2
        (by omega) hi1n hfr
      have hstart_st2 : start < st2.i := Nat.lt_of_lt_of_le hstart_lt hb2.1
      generalize hexp : parseNumberGeneralExpRes d n st2.i = ex at h
      cases ex with
      | error off =>
          try dsimp only at h
          have hbe := parseNumberGeneralExpRes_error d n start st2.i off
            (Nat.le_of_lt hstart_st2) hb2.2 hexp
          rw [← h]
          exact ⟨rfl, hbe.1, hbe.2⟩
      | ok st3 =>
          try dsimp only at h
          have hb3 := parseNumberGeneralExpRes_ok d n start st2.i st3
            (Nat.le_of_lt hstart_st2) hb2.2 hexp
          have hstart_st3 : start < st3.i := Nat.lt_of_lt_of_le hstart_st2 hb3.1
          have hstopd : st3.i ≤ d.size := by
            rw [← hn]
            exact hb3.2
          have hne := parserNumberDocSlice_ne_nil d hstart_st3 hstopd
          by_cases hrend : st3.i < n ∧
              ModelFused.isRunEnd (parserNumberByte d st3.i) = false
          · rw [if_pos hrend] at h
            try dsimp only at h
            rw [← h]
            exact ⟨rfl, by omega, by omega⟩
          · rw [if_neg hrend] at h
            try dsimp only at h
            by_cases hdot : i1 < n ∧ parserNumberByte d i1 = 0x2E
            · simp only [if_pos hdot, Bool.true_or, if_true] at h
              try dsimp only at h
              by_cases hfinite : st2.overflow = false ∧ st3.big = false ∧
                  st2.nd ≤ 15 ∧
                  (-22 : Int) ≤ st3.exp - Int.ofNat st2.frac ∧
                  st3.exp - Int.ofNat st2.frac ≤ 22
              · rw [if_pos hfinite] at h
                try dsimp only at h
                rw [← h]
                exact ⟨hstart_st3, hb3.2, hne⟩
              · rw [if_neg hfinite] at h
                try dsimp only at h
                rw [← h]
                exact ⟨hstart_st3, hb3.2, rfl, hne⟩
            · simp only [if_neg hdot, Bool.false_or] at h
              try dsimp only at h
              by_cases hexpcond : st2.i < n ∧
                  (parserNumberByte d st2.i = 0x65 ∨
                    parserNumberByte d st2.i = 0x45)
              · simp only [if_pos hexpcond, Bool.true_or, if_true] at h
                try dsimp only at h
                by_cases hfinite : st2.overflow = false ∧ st3.big = false ∧
                    st2.nd ≤ 15 ∧
                    (-22 : Int) ≤ st3.exp - Int.ofNat st2.frac ∧
                    st3.exp - Int.ofNat st2.frac ≤ 22
                · rw [if_pos hfinite] at h
                  try dsimp only at h
                  rw [← h]
                  exact ⟨hstart_st3, hb3.2, hne⟩
                · rw [if_neg hfinite] at h
                  try dsimp only at h
                  rw [← h]
                  exact ⟨hstart_st3, hb3.2, rfl, hne⟩
              · simp only [if_neg hexpcond, Bool.false_or, if_false] at h
                try dsimp only at h
                cases hov : st2.overflow with
                | true =>
                    rw [hov] at h
                    try dsimp only at h
                    rw [← h]
                    exact ⟨hstart_st3, hb3.2, rfl, hne⟩
                | false =>
                    rw [hov] at h
                    try dsimp only at h
                    cases neg with
                    | false =>
                        by_cases hmle : st2.mant ≤ 2 ^ 63 - 1
                        · rw [if_pos hmle] at h
                          try dsimp only at h
                          rw [← h]
                          refine ⟨hstart_st3, hb3.2, hne, ?_, ?_⟩
                          · have hnonneg : (0 : Int) ≤ Int.ofNat st2.mant :=
                              Int.natCast_nonneg _
                            have hpos : (0 : Int) ≤ Int.ofNat (2 ^ 63) :=
                              Int.natCast_nonneg _
                            omega
                          · have hlt : st2.mant < 2 ^ 63 := by omega
                            exact Int.ofNat_lt.mpr hlt
                        · rw [if_neg hmle] at h
                          try dsimp only at h
                          rw [← h]
                          refine ⟨hstart_st3, hb3.2, hne, ?_⟩
                          · have hge : 2 ^ 63 ≤ st2.mant := by omega
                            exact Int.ofNat_le.mpr hge
                    | true =>
                        by_cases hgt : st2.mant > 2 ^ 63
                        · rw [if_pos hgt] at h
                          try dsimp only at h
                          rw [← h]
                          exact ⟨hstart_st3, hb3.2, rfl, hne⟩
                        · rw [if_neg hgt] at h
                          try dsimp only at h
                          by_cases heq : st2.mant = 2 ^ 63
                          · rw [if_pos heq] at h
                            try dsimp only at h
                            rw [← h]
                            refine ⟨hstart_st3, hb3.2, hne, ?_, ?_⟩
                            · omega
                            · have hpos : (0 : Int) < Int.ofNat (2 ^ 63) :=
                                Int.natCast_pos.mpr (by decide)
                              omega
                          · rw [if_neg heq] at h
                            try dsimp only at h
                            rw [← h]
                            refine ⟨hstart_st3, hb3.2, hne, ?_, ?_⟩
                            · have hlt : st2.mant < 2 ^ 63 := by omega
                              have hak : Int.ofNat st2.mant ≤
                                  Int.ofNat (2 ^ 63) :=
                                Int.ofNat_le.mpr (Nat.le_of_lt hlt)
                              omega
                            · have hnonpos : -(Int.ofNat st2.mant) ≤ 0 :=
                                Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
                              have hpos : (0 : Int) < Int.ofNat (2 ^ 63) :=
                                Int.natCast_pos.mpr (by decide)
                              omega

theorem parseNumberGeneralSource_denotation {d : Bytes} {n start : Nat}
    (hn : n = d.size) (hstart : start < n)
    (r : NumberGeneralResult)
    (h : parseNumberGeneralSource d n start = r) :
    ParseNumberGeneralSourcePost d n start r ∧
    FloatX3CompilerBoundary leanFloatOps ∧
    (match r with
     | .refused reason off =>
         reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n
     | .signed stop v =>
         stop ≤ n ∧ -(Int.ofNat (2 ^ 63)) ≤ v ∧ v < Int.ofNat (2 ^ 63)
     | .unsigned stop v => stop ≤ n ∧ Int.ofNat (2 ^ 63) ≤ v
     | .float stop f => stop ≤ n
     | .bigint stop lex => stop ≤ n ∧ lex = parserNumberDocSlice d start stop
     | .floatLexeme stop lex =>
         stop ≤ n ∧ lex = parserNumberDocSlice d start stop) := by
  have hboundary : FloatX3CompilerBoundary leanFloatOps :=
    ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩
  have hpost : ParseNumberGeneralSourcePost d n start r := by
    unfold parseNumberGeneralSource at h
    try dsimp only at h
    generalize hi0def :
      (if parserNumberByte d start = 0x2D then start + 1 else start) = i0 at h
    have hi0_lower : start ≤ i0 := by
      rw [← hi0def]
      split <;> omega
    have hi0_upper : i0 ≤ start + 1 := by
      rw [← hi0def]
      split <;> omega
    by_cases hge : i0 ≥ n
    · rw [if_pos hge] at h
      try dsimp only at h
      rw [← h]
      exact ⟨rfl, hi0_lower, by omega⟩
    · have hi0lt : i0 < n := by omega
      rw [if_neg hge] at h
      try dsimp only at h
      by_cases hc0 : parserNumberByte d i0 = 0x30
      · rw [if_pos hc0] at h
        try dsimp only at h
        let st1 : NumberGeneralDigitState :=
          { i := i0 + 1, mant := 0, nd := 1, overflow := false }
        have htail : parseNumberGeneralTail d n start
            (parserNumberByte d start = 0x2D)
            st1.i st1.mant st1.nd st1.overflow = r := by
          simpa [st1] using h
        exact parseNumberGeneralTail_post d n start
          (parserNumberByte d start = 0x2D)
          st1.i st1.mant st1.nd st1.overflow hn
          (by dsimp [st1]; omega) (by dsimp [st1]; omega) r htail
      · rw [if_neg hc0] at h
        by_cases hc1 : 0x31 ≤ parserNumberByte d i0 ∧
            parserNumberByte d i0 ≤ 0x39
        · rw [if_pos hc1] at h
          try dsimp only at h
          let w := parseNumberGeneralWindowLoop d n i0 0 0 false
          let sc := parseNumberGeneralScalarLoop d n w.i w.mant w.nd w.overflow
          have hwb : i0 ≤ w.i ∧ w.i ≤ n := by
            dsimp [w]
            simpa [parseNumberGeneralWindowLoop] using
              parseNumberGeneralWindowAux_bounds d n (n + 1) i0 0 0 false
                (by omega)
          have hscb : w.i ≤ sc.i ∧ sc.i ≤ n := by
            dsimp [sc]
            simpa [parseNumberGeneralScalarLoop] using
              parseNumberGeneralScalarAux_bounds d n (n + 1)
                w.i w.mant w.nd w.overflow hwb.2
          have hc1n : 0x31 ≤ (parserNumberByte d i0).toNat ∧
              (parserNumberByte d i0).toNat ≤ 0x39 := by
            constructor
            · exact UInt8.le_iff_toNat_le.mp hc1.1
            · exact UInt8.le_iff_toNat_le.mp hc1.2
          have hdig : ModelFused.isDigit (parserNumberByte d i0) = true := by
            have h30 : (0x30 : UInt8) ≤ parserNumberByte d i0 := by
              rw [UInt8.le_iff_toNat_le,
                show (0x30 : UInt8).toNat = 48 from rfl]
              exact Nat.le_trans (by decide : 48 ≤ 49) hc1n.1
            unfold ModelFused.isDigit
            rw [decide_eq_true_eq.mpr h30, decide_eq_true_eq.mpr hc1.2]
            rfl
          have hscprog : i0 < sc.i := by
            by_cases hwgt : i0 < w.i
            · omega
            · have hweq : w.i = i0 := by omega
              have hprog := parseNumberGeneralScalarAux_progress d n (n + 1)
                w.i w.mant w.nd w.overflow (by omega)
                (by rw [hweq]; exact hi0lt)
                (by simpa [hweq] using hdig)
              have hprog' : w.i < sc.i := by
                simpa [sc, parseNumberGeneralScalarLoop] using hprog
              omega
          let st1 : NumberGeneralDigitState :=
            { i := sc.i, mant := sc.mant, nd := sc.nd, overflow := sc.overflow }
          have htail : parseNumberGeneralTail d n start
              (parserNumberByte d start = 0x2D)
              st1.i st1.mant st1.nd st1.overflow = r := by
            simpa [st1, w, sc] using h
          exact parseNumberGeneralTail_post d n start
            (parserNumberByte d start = 0x2D)
            st1.i st1.mant st1.nd st1.overflow hn
            (by dsimp [st1]; omega)
            (by dsimp [st1]; exact hscb.2) r htail
        · rw [if_neg hc1] at h
          try dsimp only at h
          rw [← h]
          exact ⟨rfl, hi0_lower, by omega⟩
  refine ⟨hpost, hboundary, ?_⟩
  cases r with
  | refused reason off => exact hpost
  | signed stop v => exact ⟨hpost.2.1, hpost.2.2.2.1, hpost.2.2.2.2⟩
  | unsigned stop v => exact ⟨hpost.2.1, hpost.2.2.2⟩
  | float stop f => exact hpost.2.1
  | bigint stop lex => exact ⟨hpost.2.1, hpost.2.2.1⟩
  | floatLexeme stop lex => exact ⟨hpost.2.1, hpost.2.2.1⟩

/-! ## Parser number effect interface -/

structure ParserNumberEffects (S : Singletons) where
  A : AllocOp
  E : Env
  newSigned : ParserState → Int → Except Fail (ParserState × ObjId)
  newUnsigned : ParserState → Nat → Except Fail (ParserState × ObjId)
  newFloat : ParserState → UInt64 → Except Fail (ParserState × ObjId)
  newBigInt : ParserState → List UInt8 → Except Fail (ParserState × ObjId)
  newFloatLexeme : ParserState → List UInt8 → Except Fail (ParserState × ObjId)
  pushBuilt : ParserState → Except Fail ObjId → ParserState × Except Fail Unit

/-- Existing heap lookups and payload objects are preserved across an operation. -/
def ParserHeapPreserved (s t : Invocation) : Prop :=
  ∀ (x : ObjId) (c : HeapObject), s.heap.lookup x = some c ->
    ∃ c' : HeapObject, t.heap.lookup x = some c' ∧ c'.obj = c.obj

/-- Existing heap objects other than `o` are preserved. -/
def ParserHeapPreservedExcept (o : ObjId) (s t : Invocation) : Prop :=
  ∀ (x : ObjId) (c : HeapObject), x ≠ o -> s.heap.lookup x = some c ->
    ∃ c' : HeapObject, t.heap.lookup x = some c' ∧ c'.obj = c.obj

/-- Owned occurrence counts are preserved across an operation. -/
def ParserOwnedPreserved (s t : Invocation) : Prop :=
  ∀ x : ObjId, t.owned.occurs x = s.owned.occurs x

/-- Owned occurrence counts except for `o` are preserved. -/
def ParserOwnedPreservedExcept (o : ObjId) (s t : Invocation) : Prop :=
  ∀ x : ObjId, x ≠ o -> t.owned.occurs x = s.owned.occurs x

/-- Parser-level lifted conclusion of `newSigned_denotation_multiSafe`. -/
def ParserNewSignedOk (S : Singletons) (E : Env) (s s' : ParserState)
    (o : ObjId) (v : Int) : Prop :=
  newSignedDenotes E s.snk.base.refs.inv v (.newRef o) s'.snk.base.refs.inv ∧
  Invocation.MultiSafe S s'.snk.base.refs.inv ∧
  CellIs s'.snk.base.refs.inv o (.int (PyLong.ofInt v)) ∧
  s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned ∧
  o ∉ s'.snk.base.refs.inv.errRefs ∧
  s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o ∧
  o ∉ s'.keyCache.ids ∧
  ParserInv S s' ∧
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
  o ∉ s.snk.base.refs.inv.heap.objects ∧
  ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv

/-- Parser-level lifted conclusion of `newUnsigned_denotation_multiSafe`. -/
def ParserNewUnsignedOk (S : Singletons) (E : Env) (s s' : ParserState)
    (o : ObjId) (v : Nat) : Prop :=
  newUnsignedDenotes E s.snk.base.refs.inv (Int.ofNat v) (.newRef o)
      s'.snk.base.refs.inv ∧
  Invocation.MultiSafe S s'.snk.base.refs.inv ∧
  CellIs s'.snk.base.refs.inv o (.int (PyLong.ofNat v)) ∧
  s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned ∧
  o ∉ s'.snk.base.refs.inv.errRefs ∧
  s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o ∧
  o ∉ s'.keyCache.ids ∧
  ParserInv S s' ∧
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
  o ∉ s.snk.base.refs.inv.heap.objects ∧
  ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv

/-- Parser-level lifted conclusion of `newFloat_denotation_multiSafe`. -/
def ParserNewFloatOk (S : Singletons) (E : Env) (s s' : ParserState)
    (o : ObjId) (bits : UInt64) : Prop :=
  newFloatDenotes E s.snk.base.refs.inv (Int.ofNat bits.toNat) (.newRef o)
      s'.snk.base.refs.inv ∧
  Invocation.MultiSafe S s'.snk.base.refs.inv ∧
  CellIs s'.snk.base.refs.inv o (.float (Float.ofBits bits)) ∧
  (∃ c : HeapObject,
    s'.snk.base.refs.inv.heap.lookup o = some c ∧
      c.obj = .float (Float.ofBits bits)) ∧
  s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned ∧
  o ∉ s'.snk.base.refs.inv.errRefs ∧
  s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o ∧
  o ∉ s'.keyCache.ids ∧
  ParserInv S s' ∧
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
  o ∉ s.snk.base.refs.inv.heap.objects ∧
  ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv

/-- Parser-level lifted conclusion of `newBigInt_contract` /
`newBigInt_source_contract` over the copied decimal lexeme bytes: the
source byte contract's exact `parseDecimalLong (bytes ++ [0])` construction or
error branches, without the scratch/doc-pointer parameters that the
parser-state interface abstracts. -/
def ParserBigIntDenotes (E : Env) (s : Invocation) (bytes : List UInt8)
    (res : Except Fail ObjId) (t : Invocation) : Prop :=
  match res with
  | .ok o =>
      ∃ v, parseDecimalLong (bytes ++ [0]) = .ok v ∧
        t = s.alloc o (.int (PyLong.ofInt v)) ∧
        t.owned = o :: s.owned ∧
        (PyLong.ofInt v).wellFormed
  | .error .noMemory => t = s
  | .error .pyError =>
      t.owned = s.owned ∧
        ((parseDecimalLong (bytes ++ [0]) = .digitLimit ∧
            t = s.raise ⟨.value, "digit limit", none, none⟩) ∨
         (parseDecimalLong (bytes ++ [0]) = .invalid ∧
            t = s.raise ⟨.value, "invalid", none, none⟩))
  | .error _ => False

/-- Parser-level lifted conclusion of `newFloatLexeme_contract` /
`newFloatLexeme_source_contract` over the copied decimal lexeme bytes. -/
def ParserFloatLexemeDenotes (E : Env) (s : Invocation)
    (bytes : List UInt8) (res : Except Fail ObjId) (t : Invocation) : Prop :=
  match res with
  | .ok o =>
      ∃ f : Float, floatOfDecimalBytes (bytes ++ [0]) = some f ∧
        t = s.alloc o (.float f) ∧ t.owned = o :: s.owned
  | .error .noMemory => t = s
  | .error .pyError =>
      t.owned = s.owned ∧
        ((∃ e, t = s.raise e ∧ e = ⟨.value, "invalid", none, none⟩ ∧
            floatOfDecimalBytes (bytes ++ [0]) = none) ∨
         (∃ eD f, s.err = some eD ∧
            floatOfDecimalBytes (bytes ++ [0]) = some f ∧ t = s) ∨
         (∃ eF f, t = s.raise eF ∧ eF = ⟨.memory, "float", none, none⟩ ∧
            floatOfDecimalBytes (bytes ++ [0]) = some f))
  | .error _ => False

def ParserNewBigIntOk (S : Singletons) (E : Env) (s s' : ParserState)
    (bytes : List UInt8) (o : ObjId) : Prop :=
  ParserBigIntDenotes E s.snk.base.refs.inv bytes (.ok o)
      s'.snk.base.refs.inv ∧
  Invocation.MultiSafe S s'.snk.base.refs.inv ∧
  (∃ v, parseDecimalLong (bytes ++ [0]) = .ok v ∧
    CellIs s'.snk.base.refs.inv o (.int (PyLong.ofInt v)) ∧
    s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
  o ∉ s'.snk.base.refs.inv.errRefs ∧
  s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o ∧
  o ∉ s'.keyCache.ids ∧
  ParserInv S s' ∧
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
  o ∉ s.snk.base.refs.inv.heap.objects ∧
  ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv

def ParserNewFloatLexemeOk (S : Singletons) (E : Env) (s s' : ParserState)
    (bytes : List UInt8) (o : ObjId) : Prop :=
  ParserFloatLexemeDenotes E s.snk.base.refs.inv bytes (.ok o)
      s'.snk.base.refs.inv ∧
  Invocation.MultiSafe S s'.snk.base.refs.inv ∧
  (∃ f : Float, floatOfDecimalBytes (bytes ++ [0]) = some f ∧
    CellIs s'.snk.base.refs.inv o (.float f) ∧
    s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
  o ∉ s'.snk.base.refs.inv.errRefs ∧
  s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o ∧
  o ∉ s'.keyCache.ids ∧
  ParserInv S s' ∧
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
  o ∉ s.snk.base.refs.inv.heap.objects ∧
  ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv

/-- Specification of a number-effect realization: constructors produce the
closed source denotations, preserve `ParserInv` and the constructor call
frame, and `pushBuilt` has the closed `sinkPushBuiltCallInv` source contract
including the deferred-failure placeholder. -/
structure ParserNumberEffects.Spec (S : Singletons)
    (e : ParserNumberEffects S) : Prop where
  alloc_admissible : e.A.Admissible
  env_layout : e.E.layout.sequence.Assumptions ∧
    e.E.layout.unicode.Assumptions
  newSigned_ok : ∀ {s s' : ParserState} {o : ObjId} {v : Int},
    ParserInv S s →
    e.newSigned s v = .ok (s', o) →
      ParserNewSignedOk S e.E s s' o v
  newSigned_err : ∀ {s : ParserState} {v : Int} {f : Fail},
    ParserInv S s →
    e.newSigned s v = .error f → f = .pyError
  newUnsigned_ok : ∀ {s s' : ParserState} {o : ObjId} {v : Nat},
    ParserInv S s →
    e.newUnsigned s v = .ok (s', o) →
      ParserNewUnsignedOk S e.E s s' o v
  newUnsigned_err : ∀ {s : ParserState} {v : Nat} {f : Fail},
    ParserInv S s →
    e.newUnsigned s v = .error f → f = .pyError
  newFloat_ok : ∀ {s s' : ParserState} {o : ObjId} {bits : UInt64},
    ParserInv S s →
    e.newFloat s bits = .ok (s', o) →
      ParserNewFloatOk S e.E s s' o bits
  newFloat_err : ∀ {s : ParserState} {bits : UInt64} {f : Fail},
    ParserInv S s →
    e.newFloat s bits = .error f → f = .pyError
  newBigInt_ok : ∀ {s s' : ParserState} {o : ObjId}
      {bytes : List UInt8},
    ParserInv S s →
    e.newBigInt s bytes = .ok (s', o) →
      ParserNewBigIntOk S e.E s s' bytes o
  newBigInt_err : ∀ {s : ParserState} {bytes : List UInt8} {f : Fail},
    ParserInv S s →
    e.newBigInt s bytes = .error f → f = .pyError ∨ f = .noMemory
  newFloatLexeme_ok : ∀ {s s' : ParserState} {o : ObjId}
      {bytes : List UInt8},
    ParserInv S s →
    e.newFloatLexeme s bytes = .ok (s', o) →
      ParserNewFloatLexemeOk S e.E s s' bytes o
  newFloatLexeme_err : ∀ {s : ParserState} {bytes : List UInt8} {f : Fail},
    ParserInv S s →
    e.newFloatLexeme s bytes = .error f →
      f = .pyError ∨ f = .noMemory
  pushBuilt_spec : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit},
    ParserInv S s →
    (∀ o : ObjId, built = .ok o →
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids) →
    e.pushBuilt s built = (s', r) →
      ParserInv S s' ∧
      s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
      (∀ o : ObjId, built = .ok o → r = .ok () →
        s'.snk.base.frames = s.snk.base.frames ∧
        o ∉ s'.snk.base.refs.inv.errRefs ∧
        s'.snk.trackedOccurs o ≤ s'.snk.base.refs.inv.owned.occurs o ∧
        o ∉ s'.keyCache.ids ∧
        s'.snk.base.refs.inv = s.snk.base.refs.inv ∧
        ParserRootSlot s'.snk (some o) ∧
        s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [some o]) ∧
        s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then some o
           else s.snk.base.refs.root) ∧
        ParserHeapPreservedExcept o s.snk.base.refs.inv s'.snk.base.refs.inv ∧
        ParserOwnedPreservedExcept o s.snk.base.refs.inv s'.snk.base.refs.inv ∧
        s'.snk.base.keyCache = s.snk.base.keyCache ∧
        s'.snk.base.pending = s.snk.base.pending ∧
        (s.snk.base.pending ≠ none → s'.snk.base.pending ≠ none)) ∧
      (∀ f : Fail, built = .error f → r = .ok () →
        s'.snk.base.pending ≠ none ∧
        ParserRootSlot s'.snk none ∧
        s'.snk.base.frames = markLastFailed s.snk.base.frames ∧
        s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [none]) ∧
        s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then none
           else s.snk.base.refs.root) ∧
        ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv ∧
        ParserOwnedPreserved s.snk.base.refs.inv s'.snk.base.refs.inv ∧
        s'.snk.base.keyCache = s.snk.base.keyCache ∧
        (s.snk.base.pending ≠ none → s'.snk.base.pending ≠ none)) ∧
      (∀ err : Fail, r = .error err →
        err = .noMemory ∧ s'.mem = s.mem ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
        s'.snk.base.refs.root = s.snk.base.refs.root ∧
        (∀ f : Fail, built = .error f →
          ParserHeapPreserved s.snk.base.refs.inv s'.snk.base.refs.inv) ∧
        (∀ o : ObjId, built = .ok o →
          ParserHeapPreservedExcept o s.snk.base.refs.inv s'.snk.base.refs.inv) ∧
        (∀ f : Fail, built = .error f →
          ParserOwnedPreserved s.snk.base.refs.inv s'.snk.base.refs.inv) ∧
        (∀ o : ObjId, built = .ok o →
          ParserOwnedPreservedExcept o s.snk.base.refs.inv s'.snk.base.refs.inv) ∧
        s'.snk.base.keyCache = s.snk.base.keyCache)

/-! ## `Parser.parseNumber` dispatch and denotation -/

/-- Map the `Fail!void` pushBuilt result into a parser `ScanOutcome`. -/
def parserNumberPushBuiltOutcome {S : Singletons}
    (effects : ParserNumberEffects S) (s : ParserState)
    (built : Except Fail ObjId) : ScanOutcome ParserState :=
  let out := effects.pushBuilt s built
  match out.2 with
  | .ok () => .ok out.1
  | .error err => .error out.1 (ScanError.ofFail err)

def parserNumberFinishConstruction {S : Singletons}
    (effects : ParserNumberEffects S) (s : ParserState)
    (built : Except Fail (ParserState × ObjId)) :
    ScanOutcome ParserState :=
  match built with
  | .ok p => parserNumberPushBuiltOutcome effects p.1 (.ok p.2)
  | .error f => parserNumberPushBuiltOutcome effects s (.error f)

/-- The source `Parser.parseNumber` dispatch: fast integer/floating
construction or the general grammar/construction path, always through
`snk.pushBuilt`. -/
def parseNumberSource {S : Singletons} (effects : ParserNumberEffects S)
    (s : ParserState) : ScanOutcome ParserState :=
  let fnr := fastNumberAtSource s.doc s.n s.i
  match fnr.kind with
  | .integer =>
      let s1 := { s with i := fnr.end }
      parserNumberFinishConstruction effects s1
        (effects.newSigned s1 fnr.ival)
  | .floating =>
      let s1 := { s with i := fnr.end }
      parserNumberFinishConstruction effects s1
        (effects.newFloat s1 (Float.toBits fnr.fval))
  | .none =>
      match parseNumberGeneralSource s.doc s.n s.i with
      | .refused reason off =>
          let out := parserFailSource s reason off
          .error out.1 out.2
      | .signed stop v =>
          let s1 := { s with i := stop }
          parserNumberFinishConstruction effects s1
            (effects.newSigned s1 v)
      | .unsigned stop v =>
          let s1 := { s with i := stop }
          parserNumberFinishConstruction effects s1
            (effects.newUnsigned s1 v)
      | .float stop f =>
          let s1 := { s with i := stop }
          parserNumberFinishConstruction effects s1
            (effects.newFloat s1 (Float.toBits f))
      | .bigint stop lex =>
          let s1 := { s with i := stop }
          parserNumberFinishConstruction effects s1
            (effects.newBigInt s1 lex)
      | .floatLexeme stop lex =>
          let s1 := { s with i := stop }
          parserNumberFinishConstruction effects s1
            (effects.newFloatLexeme s1 lex)

/-- Public parser adapter for the concrete number-effect layer. -/
def parseNumberSourceAdapter {S : Singletons}
    (effects : ParserNumberEffects S) (s : ParserState) :
    ScanOutcome ParserState :=
  parseNumberSource effects s

/-- Exact refusal and pushed-value denotation of `parseNumberSource` against
the model number scan `ModelFused.numberAt`. -/
def ParseNumberOutcomeDenotes (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (m : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  match m, r with
  | .done p, .ok t =>
      t.i = p.next ∧
      t.sawHigh = s.sawHigh ∧
      t.keyCache = s.keyCache ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      ∃ slot : Option ObjId,
        ParserRootSlot t.snk slot ∧
          (ParserValueDenotes S t.mem t.snk slot p.value ∨
           ParserNullPlaceholder t.snk slot)
  | .done p, .error t .noMemory =>
      t.i = p.next ∧
      t.sawHigh = s.sawHigh ∧
      t.keyCache = s.keyCache ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      ParserInv S t
  | .bad rr, .error t .refused =>
      t.i = s.i ∧
      t.refusal = parserRefusalOfModel s rr ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.snk = s.snk ∧ t.mem = s.mem ∧
      t.sawHigh = s.sawHigh ∧ t.keyCache = s.keyCache ∧
      t.cacheOn = s.cacheOn
  | .depth o, .error t .refused =>
      t.i = s.i ∧
      t.refusal = parserDepthRefusalOfModel s o ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.snk = s.snk ∧ t.mem = s.mem ∧
      t.sawHigh = s.sawHigh ∧ t.keyCache = s.keyCache ∧
      t.cacheOn = s.cacheOn
  | .exhausted, .error t .refused => t = s
  | _, _ => False

private theorem parserNumberByte_eq_getElem {d : Bytes} {i : Nat}
    (hi : i < d.size) :
    parserNumberByte d i = d[i]'(by simpa [ByteString.length_eq_size] using hi) := by
  have hi' : i < d.length := by simpa [ByteString.length_eq_size] using hi
  have hd := ByteString.getElem?_eq_getElem (bs := d) hi'
  unfold parserNumberByte
  rw [hd]
  rfl

private theorem parserNumberDocSlice_eq_map (d : Bytes) {start stop : Nat}
    (hstop : stop ≤ d.size) :
    parserNumberDocSlice d start stop =
      (List.range (stop - start)).map (fun k => parserNumberByte d (start + k)) := by
  apply List.ext_getElem?
  intro k
  rw [parserNumberDocSlice, ByteString.toList_take, ByteString.toList_drop,
    List.getElem?_map]
  by_cases hk : k < stop - start
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_range hk]
    simp only [Option.map_some]
    rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_eq_getElem
      (by simpa [ByteString.length_eq_size] using (by omega : start + k < d.size)),
      parserNumberByte_eq_getElem (by omega : start + k < d.size)]
    rfl
  · have hnoneL : ((d.toList.drop start).take (stop - start))[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_take]
      omega
    have hnoneR : (List.range (stop - start))[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_range]
      omega
    rw [hnoneL, hnoneR]
    rfl

private theorem cStringBytes_append_zero_of_no_zero (l : List UInt8)
    (h : ∀ b ∈ l, b ≠ 0) : cStringBytes (l ++ [0]) = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      have hb : (b != 0) = true := by
        simpa [bne_iff_ne] using h b (by simp)
      have ht : ∀ x ∈ t, x ≠ 0 := fun x hx => h x (by simp [hx])
      have htail : cStringBytes (t ++ [0]) = t := ih ht
      show List.takeWhile (fun b => b != 0) ((b :: t) ++ [0]) = b :: t
      rw [List.cons_append, List.takeWhile_cons]
      simp only [hb, if_true]
      exact congrArg (List.cons b) (by simpa [cStringBytes] using htail)

private theorem decimalDigitsValueAux_eq_foldl (acc : Nat) (ds : List UInt8) :
    decimalDigitsValueAux acc ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons b rest ih =>
      change decimalDigitsValueAux (acc * 10 + (b.toNat - 0x30)) rest =
        List.foldl (fun a b => a * 10 + (b.toNat - 0x30))
          (acc * 10 + (b.toNat - 0x30)) rest
      exact ih (acc * 10 + (b.toNat - 0x30))

private theorem decimalDigitsValue_eq_foldl (ds : List UInt8) :
    decimalDigitsValue ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 := by
  simpa [decimalDigitsValue] using decimalDigitsValueAux_eq_foldl 0 ds

private theorem parseDecimalLong_of_digits {l : List UInt8}
    (hne : l ≠ []) (hdig : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39)
    (hlen : l.length ≤ maxDecimalDigits) :
    parseDecimalLong (l ++ [0]) =
      .ok (Int.ofNat (decimalDigitsValue l)) := by
  have hno0 : ∀ b ∈ l, b ≠ 0 := by
    intro b hb h0
    have hd := (hdig b hb).1
    rw [h0] at hd
    exact absurd hd (by decide)
  unfold parseDecimalLong
  rw [cStringBytes_append_zero_of_no_zero l hno0]
  cases l with
  | nil => exact absurd rfl hne
  | cons b rest =>
      have hb30 : 0x30 ≤ b := (hdig b (by simp)).1
      have hbnotneg : b ≠ 0x2D := by
        intro h; rw [h] at hb30; exact absurd hb30 (by decide)
      have hbnotplus : b ≠ 0x2B := by
        intro h; rw [h] at hb30; exact absurd hb30 (by decide)
      have hlen' : (b :: rest).length ≤ maxDecimalDigits := by
        simpa using hlen
      dsimp only
      rw [if_neg hbnotneg, if_neg hbnotplus]
      have hall : allDecimalDigits (b :: rest) = true := by
        rw [allDecimalDigits, List.all_eq_true]
        intro x hx
        have hd := hdig x (by simp [hx])
        unfold isDecimalDigit
        exact decide_eq_true_eq.mpr hd
      have hlen'' : rest.length + 1 ≤ maxDecimalDigits := by
        simpa using hlen'
      simp [hall, hlen'']

private theorem parseDecimalLong_neg_digits {t : List UInt8}
    (hne : t ≠ []) (hdig : ∀ b ∈ t, 0x30 ≤ b ∧ b ≤ 0x39)
    (hlen : t.length ≤ maxDecimalDigits) :
    parseDecimalLong ((0x2D :: t) ++ [0]) =
      .ok (-(Int.ofNat (decimalDigitsValue t))) := by
  cases t with
  | nil => exact absurd rfl hne
  | cons c rest =>
      have hno0 : ∀ b ∈ (0x2D :: (c :: rest)), b ≠ 0 := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · decide
        · intro h0
          have hd := (hdig b (by simp [hb'])).1
          rw [h0] at hd
          exact absurd hd (by decide)
      have hlen' : (c :: rest).length ≤ maxDecimalDigits := by
        simpa using hlen
      unfold parseDecimalLong
      rw [cStringBytes_append_zero_of_no_zero (0x2D :: (c :: rest)) hno0]
      dsimp only
      rw [if_pos rfl]
      have hall : allDecimalDigits (c :: rest) = true := by
        rw [allDecimalDigits, List.all_eq_true]
        intro x hx
        have hd := hdig x (by simp [hx])
        unfold isDecimalDigit
        exact decide_eq_true_eq.mpr hd
      have hlen'' : rest.length + 1 ≤ maxDecimalDigits := by
        simpa using hlen'
      simp [hall, hlen'']

private theorem parserNumberByte_isDigit_iff (b : UInt8) :
    ModelFused.isDigit b = true ↔ 0x30 ≤ b ∧ b ≤ 0x39 := by
  unfold ModelFused.isDigit
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · intro h
    exact ⟨decide_eq_true_eq.mpr h.1, decide_eq_true_eq.mpr h.2⟩

private theorem parserNumberDocSlice_length_eq (d : Bytes) {start stop : Nat}
    (hstop : stop ≤ d.size) :
    (parserNumberDocSlice d start stop).length = stop - start := by
  unfold parserNumberDocSlice
  rw [ByteString.toList_length]
  rw [← ByteString.length_eq_size, ByteString.length_take, ByteString.length_drop]
  have hlen : d.length = d.size := ByteString.length_eq_size d
  omega

private theorem parserNumberDocSlice_append (d : Bytes) {i0 i i' : Nat}
    (h0i : i0 ≤ i) (hii' : i ≤ i') :
    parserNumberDocSlice d i0 i' =
      parserNumberDocSlice d i0 i ++ parserNumberDocSlice d i i' := by
  unfold parserNumberDocSlice
  simp only [ByteString.toList_take, ByteString.toList_drop]
  have h1 : i - i0 + (i' - i) = i' - i0 := by omega
  rw [← h1, List.take_add]
  rw [List.drop_drop, Nat.add_sub_of_le h0i]

private theorem decimalDigits_foldl_scale (v : List UInt8) (acc : Nat) :
    v.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc =
      acc * 10 ^ v.length +
        v.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 := by
  induction v generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (acc * 10 + (b.toNat - 0x30))]
      have hrest := ih (b.toNat - 0x30)
      simp only [Nat.zero_mul, Nat.zero_add] at hrest ⊢
      rw [hrest, Nat.pow_succ]
      let dg := b.toNat - 0x30
      let P := 10 ^ rest.length
      let T := rest.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0
      show (acc * 10 + dg) * P + T = acc * (P * 10) + (dg * P + T)
      rw [Nat.add_mul, Nat.add_assoc]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm P 10]

private theorem decimalDigitsValue_append (u v : List UInt8) :
    decimalDigitsValue (u ++ v) =
      decimalDigitsValue u * 10 ^ v.length + decimalDigitsValue v := by
  rw [decimalDigitsValue_eq_foldl, decimalDigitsValue_eq_foldl,
    decimalDigitsValue_eq_foldl]
  rw [List.foldl_append]
  rw [decimalDigits_foldl_scale v]

private theorem digitWindowValue_eq_decimalDigitsValue (d : Bytes) {i len : Nat}
    (hstop : i + len ≤ d.size) :
    digitWindowValue d i len =
      decimalDigitsValue (parserNumberDocSlice d i (i + len)) := by
  unfold digitWindowValue
  rw [decimalDigitsValue_eq_foldl]
  have hsub : i + len - i = len := by omega
  rw [parserNumberDocSlice_eq_map d hstop, hsub, List.foldl_map]

private theorem pow10u_eq_pow10 (k : Nat) (hk : k ≤ 8) :
    pow10u k = 10 ^ k := by
  have hall : (List.range 9).all
      (fun j => decide (pow10uTable.getD j 0 = 10 ^ j)) = true := by decide
  have hmem : k ∈ List.range 9 := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp hall k hmem)

private theorem parserNumberByte_zero_of_size_le_pre {d : Bytes} {i : Nat}
    (h : d.size ≤ i) : parserNumberByte d i = 0 := by
  have hnone : d[i]? = none := by
    rw [← ByteString.toList_getElem?_eq_getElem?]
    rw [List.getElem?_eq_none_iff, ByteString.toList_length]
    exact h
  simp [parserNumberByte, hnone]

private theorem parserNumberDocSlice_self (d : Bytes) (i : Nat) :
    parserNumberDocSlice d i i = [] := by
  simp [parserNumberDocSlice]

private theorem parserNumberDocSlice_single (d : Bytes) {i : Nat} (hi : i < d.size) :
    parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] := by
  have hstop : i + 1 ≤ d.size := by omega
  rw [parserNumberDocSlice_eq_map d hstop]
  have hrange : List.range (i + 1 - i) = [0] := by
    rw [show i + 1 - i = 1 by omega]; rfl
  rw [hrange]
  simp

private theorem parserNumberByte_isDigit_nat_iff (b : UInt8) :
    ModelFused.isDigit b = true ↔ 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  unfold ModelFused.isDigit
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨UInt8.le_iff_toNat_le.mp (of_decide_eq_true h1),
      UInt8.le_iff_toNat_le.mp (of_decide_eq_true h2)⟩
  · intro h
    exact ⟨decide_eq_true_eq.mpr (UInt8.le_iff_toNat_le.mpr h.1),
      decide_eq_true_eq.mpr (UInt8.le_iff_toNat_le.mpr h.2)⟩

private theorem parserNumberByte_isDigit_false_of_not_bounds {b : UInt8}
    (h : ¬ (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39)) :
    ModelFused.isDigit b = false := by
  cases hb : ModelFused.isDigit b with
  | false => rfl
  | true => exfalso; exact h ((parserNumberByte_isDigit_nat_iff b).mp hb)

private theorem toList_drop_getElem? (d : Bytes) (i m : Nat) :
    ((d.drop i).toList)[m]? =
      (if h : i + m < d.size then some (parserNumberByte d (i + m)) else none) := by
  rw [ByteString.toList_drop, List.getElem?_drop]
  by_cases h : i + m < d.size
  · rw [dif_pos h]
    have hl : i + m < d.length := by simpa [ByteString.length_eq_size] using h
    rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_eq_getElem hl,
      parserNumberByte_eq_getElem h]
    rfl
  · rw [dif_neg h]
    have hL : ¬ i + m < d.length := by
      simpa [ByteString.length_eq_size] using h
    apply List.getElem?_eq_none_iff.mpr
    have hL' : ByteString.length d ≤ i + m := Nat.le_of_not_gt hL
    simpa [ByteString.length_eq_size] using hL'

private theorem digitRunLen_eq_of_prefix {l : List UInt8} {k : Nat}
    (hk : k ≤ l.length)
    (hdig : ∀ x ∈ l.take k, ModelFused.isDigit x = true)
    (hstop : ∀ b, l[k]? = some b → ModelFused.isDigit b = false) :
    ModelFused.digitRunLen l = k := by
  induction l generalizing k with
  | nil =>
      have hk0 : k = 0 := by simpa using hk
      subst k
      simp [ModelFused.digitRunLen]
  | cons b t ih =>
      cases k with
      | zero =>
          have hb : ModelFused.isDigit b = false := hstop b (by simp)
          simp [ModelFused.digitRunLen, hb]
      | succ k =>
          have hb : ModelFused.isDigit b = true := hdig b (by simp)
          simp [ModelFused.digitRunLen, hb]
          apply ih (by simpa using hk)
          · intro x hx
            apply hdig x
            simp [hx]
          · intro c hc
            apply hstop c
            simpa using hc

private theorem digitRunLen_drop_of_run {d : Bytes} {i j n : Nat}
    (hn : n = d.size) (hij : i ≤ j) (hjn : j ≤ n)
    (hdigs : ∀ k, i ≤ k → k < j → ModelFused.isDigit (parserNumberByte d k) = true)
    (hstop : j < n → ModelFused.isDigit (parserNumberByte d j) = false) :
    ModelFused.digitRunLen (d.drop i).toList = j - i := by
  let l := (d.drop i).toList
  have hlen : j - i ≤ l.length := by
    dsimp [l]
    rw [ByteString.toList_length]
    have hlenEq : (d.drop i).length = d.length - i := ByteString.length_drop d i
    have hlenSize : d.length = d.size := ByteString.length_eq_size d
    have hdropSize : (d.drop i).size = (d.drop i).length := by
      rw [ByteString.length_eq_size]
    omega
  apply digitRunLen_eq_of_prefix hlen
  · intro x hx
    rcases List.mem_iff_getElem?.mp hx with ⟨m, hm⟩
    have hmlt : m < j - i := by
      have hlenTake : m < (l.take (j - i)).length := (List.getElem?_eq_some_iff.mp hm).1
      rw [List.length_take] at hlenTake
      have hmin : min (j - i) l.length = j - i := Nat.min_eq_left hlen
      rw [hmin] at hlenTake
      exact hlenTake
    rw [List.getElem?_take_of_lt hmlt] at hm
    have hlm : l[m]? = some x := hm
    dsimp [l] at hlm
    rw [toList_drop_getElem?] at hlm
    have hlt : i + m < d.size := by omega
    rw [dif_pos hlt] at hlm
    injection hlm with hxeq
    subst x
    exact hdigs (i + m) (by omega) (by omega)
  · intro b hb
    dsimp [l] at hb
    rw [toList_drop_getElem?] at hb
    by_cases hlt : i + (j - i) < d.size
    · rw [dif_pos hlt] at hb
      have hidx : i + (j - i) = j := by omega
      rw [hidx] at hb
      injection hb with hbeq
      subst b
      exact hstop (by omega)
    · rw [dif_neg hlt] at hb
      cases hb

private theorem scalar_arith (mant dg P T : Nat) :
    (mant * 10 + dg) * P + T = mant * (P * 10) + (dg * P + T) := by
  rw [Nat.add_mul, Nat.add_assoc]
  congr 1
  rw [Nat.mul_assoc, Nat.mul_comm P 10]

private theorem decimalDigitsValue_single (b : UInt8) :
    decimalDigitsValue [b] = b.toNat - 0x30 := by
  rw [decimalDigitsValue_eq_foldl]
  simp

private theorem parseNumberGeneralScalarAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd ov, i ≤ n → n < fuel + i →
      let r := parseNumberGeneralScalarAux d n fuel i mant nd ov
      i ≤ r.i ∧ r.i ≤ n ∧
      (∀ k, i ≤ k → k < r.i →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (r.i < n → ModelFused.isDigit (parserNumberByte d r.i) = false) ∧
      r.nd = nd + (r.i - i) ∧
      (r.overflow = false →
        ov = false ∧
          r.mant = mant * 10 ^ (r.i - i) +
            decimalDigitsValue (parserNumberDocSlice d i r.i)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov hi hfuel
      omega
  | succ fuel ih =>
      intro i mant nd ov hi hfuel
      unfold parseNumberGeneralScalarAux
      by_cases hlt : i < n
      · rw [if_pos hlt]
        dsimp only
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig]
          generalize hdg : ((parserNumberByte d i).toNat - 0x30) = dg
          generalize hp :
            (if nd < 19 then (mant * 10 + dg, ov)
             else if ov = false then
               if mant > (u64Max - dg) / 10 then (mant, true)
               else (mant * 10 + dg, false)
             else (mant, ov)) = p
          have hfuel' : n < fuel + (i + 1) := by omega
          have hrec := ih (i + 1) p.1 (nd + 1) p.2 (by omega) hfuel'
          dsimp only at hrec
          rcases hrec with ⟨hlo, hhi, hdgs, hstop, hnd, hval⟩
          generalize hr : parseNumberGeneralScalarAux d n fuel (i + 1) p.1 (nd + 1) p.2 = r at hlo hhi hdgs hstop hnd hval ⊢
          refine ⟨?_, hhi, ?_, hstop, ?_, ?_⟩
          · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
          · intro k hik hkr
            by_cases hki : k = i
            · subst k; exact hdig
            · exact hdgs k (by omega) hkr
          · rw [hnd]; omega
          · intro hovR
            rcases hval hovR with ⟨hp2, hrel⟩
            have hoveq : ov = false := by
              rw [← hp] at hp2
              by_cases hnd19 : nd < 19
              · simp [hnd19] at hp2; exact hp2
              · simp only [hnd19, if_false] at hp2
                cases ov with
                | false => rfl
                | true => simp at hp2
            have hp1 : p.1 = mant * 10 + dg := by
              rw [← hp] at hp2
              rw [← hp]
              have hovf0 : ov = false := hoveq
              by_cases hnd19 : nd < 19
              · simp [hnd19]
              · simp only [hnd19, if_false, hovf0]
                simp only [Bool.false_eq_true, if_true]
                by_cases hovf : mant > (u64Max - dg) / 10
                · simp [hnd19, hoveq, hovf] at hp2
                · simp [hovf]
            refine ⟨hoveq, ?_⟩
            have hm : r.i - i = (r.i - (i + 1)) + 1 := by omega
            have hslice := parserNumberDocSlice_append d (i0 := i) (i := i + 1) (i' := r.i)
              (by omega) (by omega)
            have hsingle : parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] :=
              parserNumberDocSlice_single d (by rw [← hn]; exact hlt)
            rw [hslice, hsingle, decimalDigitsValue_append, decimalDigitsValue_single]
            rw [hdg]
            rw [hm, Nat.pow_succ]
            have hrlen : (parserNumberDocSlice d (i + 1) r.i).length = r.i - (i + 1) := by
              apply parserNumberDocSlice_length_eq d
              rw [← hn]; exact hhi
            rw [hrlen]
            rw [hrel, hp1]
            exact scalar_arith mant dg (10 ^ (r.i - (i + 1)))
              (decimalDigitsValue (parserNumberDocSlice d (i + 1) r.i))
        · rw [if_neg hdig]
          dsimp only
          have hfalse : ModelFused.isDigit (parserNumberByte d i) = false := by
            cases h : ModelFused.isDigit (parserNumberByte d i) <;> simp_all
          exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
            fun _ => hfalse, by simp, fun hov =>
              ⟨hov, by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
                parserNumberDocSlice_self]; rfl⟩⟩
      · rw [if_neg hlt]
        dsimp only
        exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
          by intro h; omega, by simp, fun hov =>
            ⟨hov, by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
              parserNumberDocSlice_self]; rfl⟩⟩

private theorem parseNumberGeneralFracAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd ov frac, i ≤ n → n < fuel + i →
      let r := parseNumberGeneralFracAux d n fuel i mant nd ov frac
      i ≤ r.i ∧ r.i ≤ n ∧
      (∀ k, i ≤ k → k < r.i →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (r.i < n → ModelFused.isDigit (parserNumberByte d r.i) = false) ∧
      r.nd = nd + (r.i - i) ∧ r.frac = frac + (r.i - i) ∧
      (r.overflow = false →
        ov = false ∧
          r.mant = mant * 10 ^ (r.i - i) +
            decimalDigitsValue (parserNumberDocSlice d i r.i)) := by
  intro fuel
  induction fuel with
  | zero => intro i mant nd ov frac hi hfuel; omega
  | succ fuel ih =>
      intro i mant nd ov frac hi hfuel
      unfold parseNumberGeneralFracAux
      by_cases hlt : i < n
      · rw [if_pos hlt]
        dsimp only
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig]
          generalize hdg : ((parserNumberByte d i).toNat - 0x30) = dg
          generalize hp :
            (if nd < 19 then (mant * 10 + dg, ov)
             else if ov = false then
               if mant > (u64Max - dg) / 10 then (mant, true)
               else (mant * 10 + dg, false)
             else (mant, ov)) = p
          have hfuel' : n < fuel + (i + 1) := by omega
          have hrec := ih (i + 1) p.1 (nd + 1) p.2 (frac + 1) (by omega) hfuel'
          dsimp only at hrec
          rcases hrec with ⟨hlo, hhi, hdgs, hstop, hnd, hfrac, hval⟩
          generalize hr : parseNumberGeneralFracAux d n fuel (i + 1) p.1 (nd + 1) p.2 (frac + 1) = r at hlo hhi hdgs hstop hnd hfrac hval ⊢
          refine ⟨?_, hhi, ?_, hstop, ?_, ?_, ?_⟩
          · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
          · intro k hik hkr
            by_cases hki : k = i
            · subst k; exact hdig
            · exact hdgs k (by omega) hkr
          · rw [hnd]; omega
          · rw [hfrac]; omega
          · intro hovR
            rcases hval hovR with ⟨hp2, hrel⟩
            have hoveq : ov = false := by
              rw [← hp] at hp2
              by_cases hnd19 : nd < 19
              · simp [hnd19] at hp2; exact hp2
              · simp only [hnd19, if_false] at hp2
                cases ov with
                | false => rfl
                | true => simp at hp2
            have hp1 : p.1 = mant * 10 + dg := by
              rw [← hp] at hp2
              rw [← hp]
              have hovf0 : ov = false := hoveq
              by_cases hnd19 : nd < 19
              · simp [hnd19]
              · simp only [hnd19, if_false, hovf0]
                simp only [Bool.false_eq_true, if_true]
                by_cases hovf : mant > (u64Max - dg) / 10
                · simp [hnd19, hoveq, hovf] at hp2
                · simp [hovf]
            refine ⟨hoveq, ?_⟩
            have hm : r.i - i = (r.i - (i + 1)) + 1 := by omega
            have hslice := parserNumberDocSlice_append d (i0 := i) (i := i + 1) (i' := r.i)
              (by omega) (by omega)
            have hsingle : parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] :=
              parserNumberDocSlice_single d (by rw [← hn]; exact hlt)
            rw [hslice, hsingle, decimalDigitsValue_append, decimalDigitsValue_single]
            rw [hdg, hm, Nat.pow_succ]
            have hrlen : (parserNumberDocSlice d (i + 1) r.i).length = r.i - (i + 1) := by
              apply parserNumberDocSlice_length_eq d
              rw [← hn]; exact hhi
            rw [hrlen, hrel, hp1]
            exact scalar_arith mant dg (10 ^ (r.i - (i + 1)))
              (decimalDigitsValue (parserNumberDocSlice d (i + 1) r.i))
        · rw [if_neg hdig]
          dsimp only
          have hfalse : ModelFused.isDigit (parserNumberByte d i) = false := by
            cases h : ModelFused.isDigit (parserNumberByte d i) <;> simp_all
          exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
            fun _ => hfalse, by simp, by simp, fun hov =>
              ⟨hov, by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
                parserNumberDocSlice_self]; rfl⟩⟩
      · rw [if_neg hlt]
        dsimp only
        exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
          by intro h; omega, by simp, by simp, fun hov =>
            ⟨hov, by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
              parserNumberDocSlice_self]; rfl⟩⟩

private theorem parseNumberGeneralExpAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i e big, i ≤ n → n < fuel + i →
      let r := parseNumberGeneralExpAux d n fuel i e big
      i ≤ r.i ∧ r.i ≤ n ∧
      (∀ k, i ≤ k → k < r.i →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (r.i < n → ModelFused.isDigit (parserNumberByte d r.i) = false) ∧
      (r.big = false →
        big = false ∧
          r.exp = Int.ofNat (e * 10 ^ (r.i - i) +
            decimalDigitsValue (parserNumberDocSlice d i r.i))) := by
  intro fuel
  induction fuel with
  | zero => intro i e big hi hfuel; omega
  | succ fuel ih =>
      intro i e big hi hfuel
      unfold parseNumberGeneralExpAux
      by_cases hlt : i < n
      · rw [if_pos hlt]
        dsimp only
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig]
          generalize hdg : ((parserNumberByte d i).toNat - 0x30) = dg
          have hfuel' : n < fuel + (i + 1) := by omega
          by_cases he : e < 100000
          · rw [if_pos he]
            have hrec := ih (i + 1) (e * 10 + dg) big (by omega) hfuel'
            dsimp only at hrec
            rcases hrec with ⟨hlo, hhi, hdgs, hstop, hval⟩
            generalize hr : parseNumberGeneralExpAux d n fuel (i + 1)
              (e * 10 + dg) big = r at hlo hhi hdgs hstop hval ⊢
            refine ⟨?_, hhi, ?_, hstop, ?_⟩
            · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
            · intro k hik hkr
              by_cases hki : k = i
              · subst k; exact hdig
              · exact hdgs k (by omega) hkr
            · intro hbigR
              rcases hval hbigR with ⟨hbig, hexp⟩
              refine ⟨hbig, ?_⟩
              have hm : r.i - i = (r.i - (i + 1)) + 1 := by omega
              have hslice := parserNumberDocSlice_append d (i0 := i) (i := i + 1) (i' := r.i)
                (by omega) (by omega)
              have hsingle : parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] :=
                parserNumberDocSlice_single d (by rw [← hn]; exact hlt)
              rw [hslice, hsingle, decimalDigitsValue_append, decimalDigitsValue_single]
              rw [hdg, hm, Nat.pow_succ]
              have hrlen : (parserNumberDocSlice d (i + 1) r.i).length = r.i - (i + 1) := by
                apply parserNumberDocSlice_length_eq d
                rw [← hn]; exact hhi
              rw [hrlen]
              rw [hexp]
              congr 1
              exact scalar_arith e dg (10 ^ (r.i - (i + 1)))
                (decimalDigitsValue (parserNumberDocSlice d (i + 1) r.i))
          · rw [if_neg he]
            have hrec := ih (i + 1) e true (by omega) hfuel'
            dsimp only at hrec
            rcases hrec with ⟨hlo, hhi, hdgs, hstop, hval⟩
            generalize hr : parseNumberGeneralExpAux d n fuel (i + 1) e true =
              r at hlo hhi hdgs hstop hval ⊢
            refine ⟨?_, hhi, ?_, hstop, ?_⟩
            · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
            · intro k hik hkr
              by_cases hki : k = i
              · subst k; exact hdig
              · exact hdgs k (by omega) hkr
            · intro hbigR
              rcases hval hbigR with ⟨hbigfalse, _⟩
              cases hbigfalse
        · rw [if_neg hdig]
          dsimp only
          have hfalse : ModelFused.isDigit (parserNumberByte d i) = false := by
            cases h : ModelFused.isDigit (parserNumberByte d i) <;> simp_all
          exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
            fun _ => hfalse, fun hbig => ⟨hbig, by
              rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
                parserNumberDocSlice_self]; rfl⟩⟩
      · rw [if_neg hlt]
        dsimp only
        exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
          by intro h; omega, fun hbig => ⟨hbig, by
            rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
              parserNumberDocSlice_self]; rfl⟩⟩

private def GenDigitInv (d : Bytes) (i0 i mant nd : Nat) (ov : Bool) : Prop :=
  i0 ≤ i ∧ i ≤ d.size ∧
  (∀ k, i0 ≤ k → k < i → ModelFused.isDigit (parserNumberByte d k) = true) ∧
  nd = i - i0 ∧
  (ov = false → mant = decimalDigitsValue (parserNumberDocSlice d i0 i))

private theorem windowChoice_snd_false_props (mant nd value len : Nat) (ov : Bool)
    (hlen : len ≤ 8) (hm0 : nd = 0 → ov = false → mant = 0) :
    (if nd = 0 then (value, ov)
     else if ov = false then
       let scale := pow10u len
       if mant > (u64Max - value) / scale then (mant, true)
       else (mant * scale + value, false)
     else (mant, ov)).snd = false →
    (if nd = 0 then (value, ov)
     else if ov = false then
       let scale := pow10u len
       if mant > (u64Max - value) / scale then (mant, true)
       else (mant * scale + value, false)
     else (mant, ov)).fst = mant * 10 ^ len + value ∧
    (nd = 0 → mant = 0) ∧ ov = false := by
  intro h2
  by_cases hnd0 : nd = 0
  · have hov : ov = false := by simpa [hnd0] using h2
    have hmant0 : mant = 0 := hm0 hnd0 hov
    refine ⟨?_, fun _ => hmant0, hov⟩
    simp [hnd0, hmant0]
  · simp only [hnd0, if_false] at h2 ⊢
    cases ov with
    | true => simp at h2
    | false =>
        simp only [Bool.false_eq_true, if_true] at h2 ⊢
        by_cases hovf : mant > (u64Max - value) / pow10u len
        · simp [hovf] at h2
        · simp only [hovf, if_false] at h2 ⊢
          rw [pow10u_eq_pow10 len hlen]
          simp

private theorem windowAuxAdvance_genInv_facts (d : Bytes) (n : Nat) (hn : n = d.size)
    {i0 i mant nd : Nat} {ov : Bool}
    (hinv : GenDigitInv d i0 i mant nd ov) :
    (∀ s : NumberGeneralDigitState,
      windowAuxAdvance d n i mant nd ov = .done s →
        GenDigitInv d i0 s.i s.mant s.nd s.overflow) ∧
    (∀ i' m' nd' ov',
      windowAuxAdvance d n i mant nd ov = .more i' m' nd' ov' →
        GenDigitInv d i0 i' m' nd' ov' ∧ i < i') := by
  rcases hinv with ⟨hi0i, hile, hdigs, hndeq, hval⟩
  have hinv' : GenDigitInv d i0 i mant nd ov := ⟨hi0i, hile, hdigs, hndeq, hval⟩
  have hstep : ∀ w : WindowAuxStep,
      windowAuxAdvance d n i mant nd ov = w →
      match w with
      | .done s => GenDigitInv d i0 s.i s.mant s.nd s.overflow
      | .more i' m' nd' ov' => GenDigitInv d i0 i' m' nd' ov' ∧ i < i' := by
    intro w hw
    unfold windowAuxAdvance at hw
    by_cases h8 : i + 8 ≤ n
    · rw [if_pos h8] at hw
      have hsize : i + 8 ≤ d.size := by rw [← hn]; exact h8
      have hdr := fastNumberAt_digitRun_windows.1 d i hsize
      dsimp only at hdr
      rcases hdr with ⟨hdr_le, hdr_digits, hdr_stop, hdr_val⟩
      by_cases hlen0 : (digitRun (loadU64LE d i)).len = 0
      · rw [if_pos hlen0] at hw
        try dsimp only at hw
        cases hw
        try dsimp only
        exact hinv'
      · rw [if_neg hlen0] at hw
        try try dsimp only at hw
        have hdigit_of_lt : ∀ k, k < (digitRun (loadU64LE d i)).len →
            ModelFused.isDigit (parserNumberByte d (i + k)) = true := by
          intro k hk
          exact (parserNumberByte_isDigit_nat_iff _).mpr (hdr_digits k hk)
        have hval_seg :
            (digitValue (digitRun (loadU64LE d i)).x
              (digitRun (loadU64LE d i)).len).toNat =
            decimalDigitsValue (parserNumberDocSlice d i
              (i + (digitRun (loadU64LE d i)).len)) := by
          rw [hdr_val]
          exact digitWindowValue_eq_decimalDigitsValue d (by omega)
        have hchoice := windowChoice_snd_false_props mant nd
          (digitValue (digitRun (loadU64LE d i)).x
            (digitRun (loadU64LE d i)).len).toNat
          (digitRun (loadU64LE d i)).len ov
          (by omega)
          (by
            intro hnd0 hov
            have h := hval hov
            have hnd0' : nd = i - i0 := hndeq
            have hieq : i = i0 := by omega
            subst hieq
            rw [parserNumberDocSlice_self] at h
            have hzero : decimalDigitsValue ([] : List UInt8) = 0 := rfl
            rw [hzero] at h
            exact h)
        have hslice_append := parserNumberDocSlice_append d (i0 := i0) (i := i)
          (i' := i + (digitRun (loadU64LE d i)).len) hi0i (by omega)
        have hval_append :
            decimalDigitsValue (parserNumberDocSlice d i0
              (i + (digitRun (loadU64LE d i)).len)) =
            decimalDigitsValue (parserNumberDocSlice d i0 i) *
              10 ^ (digitRun (loadU64LE d i)).len +
              (digitValue (digitRun (loadU64LE d i)).x
                (digitRun (loadU64LE d i)).len).toNat := by
          rw [hslice_append, decimalDigitsValue_append]
          have hlen_slice :
              (parserNumberDocSlice d i
                (i + (digitRun (loadU64LE d i)).len)).length =
                (digitRun (loadU64LE d i)).len := by
            simpa using parserNumberDocSlice_length_eq d (start := i)
              (stop := i + (digitRun (loadU64LE d i)).len) (by omega)
          rw [hlen_slice, hval_seg]
        by_cases hlt8 : (digitRun (loadU64LE d i)).len < 8
        · rw [if_pos hlt8] at hw
          try dsimp only at hw
          cases hw
          try dsimp only
          refine ⟨Nat.le_trans hi0i (by omega), by omega, ?_, ?_, ?_⟩
          · intro k hik hkr
            by_cases hki : k < i
            · exact hdigs k hik hki
            · have hkoff : k - i < (digitRun (loadU64LE d i)).len := by omega
              have hidx : i + (k - i) = k := by omega
              rw [← hidx]
              exact hdigit_of_lt (k - i) hkoff
          · have h0 : i + (digitRun (loadU64LE d i)).len - i0 =
                nd + (digitRun (loadU64LE d i)).len := by omega
            rw [h0]
          · intro hovR
            have hpp := hchoice hovR
            have hmant : mant = decimalDigitsValue (parserNumberDocSlice d i0 i) :=
              hval hpp.2.2
            rw [hpp.1, hmant, hval_append]
        · rw [if_neg hlt8] at hw
          try dsimp only at hw
          cases hw
          try dsimp only
          have hlen8 : (digitRun (loadU64LE d i)).len = 8 := by omega
          refine ⟨⟨Nat.le_trans hi0i (by omega), by omega, ?_, ?_, ?_⟩, by omega⟩
          · intro k hik hkr
            by_cases hki : k < i
            · exact hdigs k hik hki
            · have hkoff : k - i < (digitRun (loadU64LE d i)).len := by omega
              have hidx : i + (k - i) = k := by omega
              rw [← hidx]
              exact hdigit_of_lt (k - i) hkoff
          · have h0 : i + (digitRun (loadU64LE d i)).len - i0 =
                nd + (digitRun (loadU64LE d i)).len := by omega
            rw [h0]
          · intro hovR
            have hpp := hchoice hovR
            have hmant : mant = decimalDigitsValue (parserNumberDocSlice d i0 i) :=
              hval hpp.2.2
            rw [hpp.1, hmant, hval_append]
    · rw [if_neg h8] at hw
      try dsimp only at hw
      cases hw
      try dsimp only
      exact hinv'
  constructor
  · intro s hw
    have h := hstep (.done s) hw
    exact h
  · intro i' m' nd' ov' hw
    have h := hstep (.more i' m' nd' ov') hw
    exact h

private theorem windowAuxAdvance_genInv (d : Bytes) (n : Nat) (hn : n = d.size)
    {i0 i mant nd : Nat} {ov : Bool}
    (hinv : GenDigitInv d i0 i mant nd ov) :
    match windowAuxAdvance d n i mant nd ov with
    | .done s => GenDigitInv d i0 s.i s.mant s.nd s.overflow
    | .more i' m' nd' ov' => GenDigitInv d i0 i' m' nd' ov' ∧ i < i' := by
  rcases windowAuxAdvance_genInv_facts d n hn hinv with ⟨hd, hm⟩
  cases h : windowAuxAdvance d n i mant nd ov with
  | done s => exact hd s h
  | more i' m' nd' ov' => exact hm i' m' nd' ov' h

private theorem parseNumberGeneralWindowAux_genInv (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i0 i mant nd ov, GenDigitInv d i0 i mant nd ov →
      let r := parseNumberGeneralWindowAux d n fuel i mant nd ov
      GenDigitInv d i0 r.i r.mant r.nd r.overflow := by
  intro fuel
  induction fuel with
  | zero => intro i0 i mant nd ov h; exact h
  | succ fuel ih =>
      intro i0 i mant nd ov h
      rw [windowAux_succ]
      have hadv := windowAuxAdvance_genInv d n hn h
      cases hx : windowAuxAdvance d n i mant nd ov with
      | done s => rw [hx] at hadv; exact hadv
      | more i' m' nd' ov' =>
          rw [hx] at hadv
          exact ih i0 i' m' nd' ov' hadv.1

private theorem parseNumberGeneralWindowLoop_genInv (d : Bytes) (n : Nat) (hn : n = d.size)
    (i0 : Nat) (hi0 : i0 ≤ n) :
    let w := parseNumberGeneralWindowLoop d n i0 0 0 false
    i0 ≤ w.i ∧ w.i ≤ n ∧
    (∀ k, i0 ≤ k → k < w.i → ModelFused.isDigit (parserNumberByte d k) = true) ∧
    w.nd = w.i - i0 ∧
    (w.overflow = false →
      w.mant = decimalDigitsValue (parserNumberDocSlice d i0 w.i)) := by
  have hinv0 : GenDigitInv d i0 i0 0 0 false := by
    refine ⟨Nat.le_refl i0, by rw [← hn]; exact hi0, ?_, by simp, ?_⟩
    · intro k hk hlt; omega
    · intro _; rw [parserNumberDocSlice_self]; rfl
  have h := parseNumberGeneralWindowAux_genInv d n hn (n + 1) i0 i0 0 0 false hinv0
  dsimp only at h
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1, by rwa [← hn] at h2, h3, h4, h5⟩

private theorem fastNumberScalarAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd p, i ≤ n → n < fuel + i →
      fastNumberScalarAux d n fuel i mant nd = some p →
      i ≤ p.2.2 ∧ p.2.2 ≤ n ∧ p.2.1 = nd + (p.2.2 - i) ∧
      (∀ k, i ≤ k → k < p.2.2 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (p.2.2 < n → ModelFused.isDigit (parserNumberByte d p.2.2) = false) ∧
      p.1 = mant * 10 ^ (p.2.2 - i) +
        decimalDigitsValue (parserNumberDocSlice d i p.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd p hi hfuel hp
      omega
  | succ fuel ih =>
      intro i mant nd p hi hfuel hp
      unfold fastNumberScalarAux at hp
      dsimp only at hp
      by_cases hlt : i < n
      · rw [if_pos hlt] at hp
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig] at hp
          by_cases hnd18 : nd ≥ 18
          · rw [if_pos hnd18] at hp; cases hp
          · rw [if_neg hnd18] at hp
            have hfuel' : n < fuel + (i + 1) := by omega
            have hrec := ih (i + 1)
              (mant * 10 + ((parserNumberByte d i).toNat - 0x30)) (nd + 1) p
              (by omega) hfuel' hp
            rcases hrec with ⟨hlo, hhi, hnd, hdgs, hstop, hval⟩
            refine ⟨?_, hhi, ?_, ?_, hstop, ?_⟩
            · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
            · rw [hnd]; omega
            · intro k hik hkr
              by_cases hki : k = i
              · subst k; exact hdig
              · exact hdgs k (by omega) hkr
            · have hm : p.2.2 - i = (p.2.2 - (i + 1)) + 1 := by omega
              have hslice := parserNumberDocSlice_append d (i0 := i) (i := i + 1) (i' := p.2.2)
                (by omega) (by omega)
              have hsingle : parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] :=
                parserNumberDocSlice_single d (by rw [← hn]; exact hlt)
              rw [hslice, hsingle, decimalDigitsValue_append, decimalDigitsValue_single]
              rw [hm, Nat.pow_succ]
              have hrlen : (parserNumberDocSlice d (i + 1) p.2.2).length =
                  p.2.2 - (i + 1) := by
                apply parserNumberDocSlice_length_eq d
                rw [← hn]; exact hhi
              rw [hrlen, hval]
              exact scalar_arith mant ((parserNumberByte d i).toNat - 0x30)
                (10 ^ (p.2.2 - (i + 1)))
                (decimalDigitsValue (parserNumberDocSlice d (i + 1) p.2.2))
        · rw [if_neg hdig] at hp
          injection hp with hpeq
          rw [← hpeq]
          dsimp only
          have hfalse : ModelFused.isDigit (parserNumberByte d i) = false := by
            cases h : ModelFused.isDigit (parserNumberByte d i) <;> simp_all
          exact ⟨Nat.le_refl i, hi, by simp, by intro k hik hkr; omega,
            fun _ => hfalse, by rw [show i - i = 0 by omega, Nat.pow_zero,
              Nat.mul_one, parserNumberDocSlice_self]; rfl⟩
      · rw [if_neg hlt] at hp
        injection hp with hpeq
        rw [← hpeq]
        dsimp only
        exact ⟨Nat.le_refl i, hi, by simp, by intro k hik hkr; omega,
          by intro h; omega, by rw [show i - i = 0 by omega, Nat.pow_zero,
            Nat.mul_one, parserNumberDocSlice_self]; rfl⟩

private theorem fastNumberMoreAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd p, i ≤ n → n < fuel + i →
      fastNumberMoreAux d n fuel i mant nd = some p →
      i ≤ p.2.2 ∧ p.2.2 ≤ n ∧ p.2.1 = nd + (p.2.2 - i) ∧
      (∀ k, i ≤ k → k < p.2.2 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (p.2.2 < n → ModelFused.isDigit (parserNumberByte d p.2.2) = false) ∧
      p.1 = mant * 10 ^ (p.2.2 - i) +
        decimalDigitsValue (parserNumberDocSlice d i p.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd p hi hfuel hp
      omega
  | succ fuel ih =>
      intro i mant nd p hi hfuel hp
      unfold fastNumberMoreAux at hp
      dsimp only at hp
      by_cases h8 : i + 8 ≤ n
      · rw [if_pos h8] at hp
        have hsize : i + 8 ≤ d.size := by rw [← hn]; exact h8
        have hdr := fastNumberAt_digitRun_windows.1 d i hsize
        dsimp only at hdr
        rcases hdr with ⟨hdr_le, hdr_digits, hdr_stop, hdr_val⟩
        by_cases hlen0 : (digitRun (loadU64LE d i)).len = 0
        · rw [if_pos hlen0] at hp
          injection hp with hpeq
          rw [← hpeq]
          dsimp only
          refine ⟨Nat.le_refl i, hi, by simp, by intro k hik hkr; omega, ?_, ?_⟩
          · intro hltn
            have hs := hdr_stop (by omega :
              (digitRun (loadU64LE d i)).len < 8)
            have hs' : ¬ (0x30 ≤ (parserNumberByte d i).toNat ∧
                (parserNumberByte d i).toNat ≤ 0x39) := by
              simpa [hlen0] using hs
            exact parserNumberByte_isDigit_false_of_not_bounds hs'
          · rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
              parserNumberDocSlice_self]; rfl
        · rw [if_neg hlen0] at hp
          by_cases hndbig : nd + (digitRun (loadU64LE d i)).len > 18
          · rw [if_pos hndbig] at hp; cases hp
          · rw [if_neg hndbig] at hp
            try dsimp only at hp
            have hdigits_seg : ∀ k, k < (digitRun (loadU64LE d i)).len →
                ModelFused.isDigit (parserNumberByte d (i + k)) = true := by
              intro k hk
              exact (parserNumberByte_isDigit_nat_iff _).mpr (hdr_digits k hk)
            have hval_seg : (digitValue (digitRun (loadU64LE d i)).x (digitRun (loadU64LE d i)).len).toNat =
                decimalDigitsValue (parserNumberDocSlice d i (i + (digitRun (loadU64LE d i)).len)) := by
              rw [show (digitValue (digitRun (loadU64LE d i)).x (digitRun (loadU64LE d i)).len).toNat = digitWindowValue d i (digitRun (loadU64LE d i)).len
                from hdr_val]
              exact digitWindowValue_eq_decimalDigitsValue d (by omega)
            have hpow : pow10u (digitRun (loadU64LE d i)).len = 10 ^ (digitRun (loadU64LE d i)).len :=
              pow10u_eq_pow10 (digitRun (loadU64LE d i)).len (by omega)
            by_cases hlt8 : (digitRun (loadU64LE d i)).len < 8
            · rw [if_pos hlt8] at hp
              injection hp with hpeq
              rw [← hpeq]
              dsimp only
              refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
              · intro k hik hkr
                by_cases hki : k < i
                · omega
                · have hkoff : k - i < (digitRun (loadU64LE d i)).len := by omega
                  have hidx : i + (k - i) = k := by omega
                  rw [← hidx]
                  exact hdigits_seg (k - i) hkoff
              · intro hltn
                have hstop := hdr_stop hlt8
                exact parserNumberByte_isDigit_false_of_not_bounds hstop
              · rw [hpow, hval_seg, Nat.add_sub_cancel_left]
            · rw [if_neg hlt8] at hp
              have hlen8 : (digitRun (loadU64LE d i)).len = 8 := by omega
              have hfuel' : n < fuel + (i + (digitRun (loadU64LE d i)).len) := by omega
              have hrec := ih (i + (digitRun (loadU64LE d i)).len)
                (mant * pow10u (digitRun (loadU64LE d i)).len + (digitValue (digitRun (loadU64LE d i)).x (digitRun (loadU64LE d i)).len).toNat)
                (nd + (digitRun (loadU64LE d i)).len) p (by omega) hfuel' hp
              rcases hrec with ⟨hlo, hhi, hnd, hdgs, hstop, hval⟩
              refine ⟨by omega, hhi, by omega, ?_, ?_, ?_⟩
              · intro k hik hkr
                by_cases hki : k < i + (digitRun (loadU64LE d i)).len
                · by_cases hki' : k < i
                  · omega
                  · have hkoff : k - i < (digitRun (loadU64LE d i)).len := by omega
                    have hidx : i + (k - i) = k := by omega
                    rw [← hidx]
                    exact hdigits_seg (k - i) hkoff
                · exact hdgs k (by omega) hkr
              · exact hstop
              · have hslice := parserNumberDocSlice_append d (i0 := i)
                  (i := i + (digitRun (loadU64LE d i)).len) (i' := p.2.2) (by omega) (by omega)
                have hlen2 : (parserNumberDocSlice d (i + (digitRun (loadU64LE d i)).len) p.2.2).length =
                    p.2.2 - (i + (digitRun (loadU64LE d i)).len) := by
                  simpa using parserNumberDocSlice_length_eq d (start := i + (digitRun (loadU64LE d i)).len)
                    (stop := p.2.2) (by rw [← hn]; exact hhi)
                rw [hval, hslice, decimalDigitsValue_append, hlen2, ← hval_seg, hpow]
                rw [show p.2.2 - i = (digitRun (loadU64LE d i)).len + (p.2.2 - (i + (digitRun (loadU64LE d i)).len)) by omega,
                  Nat.pow_add]
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      · rw [if_neg h8] at hp
        have hs := fastNumberScalarAux_spec d n hn (n + 1) i mant nd p
          hi (by omega) (by simpa [fastNumberScalarLoop] using hp)
        exact hs

private theorem fastNumberFracAux_spec (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd frac p, i ≤ n → n < fuel + i →
      fastNumberFracAux d n fuel i mant nd frac = some p →
      i ≤ p.1 ∧ p.1 ≤ n ∧
      (∀ k, i ≤ k → k < p.1 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (p.1 < n → ModelFused.isDigit (parserNumberByte d p.1) = false) ∧
      p.2.2.2 = frac + (p.1 - i) ∧
      p.2.2.1 = nd + (p.1 - i) ∧
      p.2.1 = mant * 10 ^ (p.1 - i) +
        decimalDigitsValue (parserNumberDocSlice d i p.1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd frac p hi hfuel hp
      omega
  | succ fuel ih =>
      intro i mant nd frac p hi hfuel hp
      unfold fastNumberFracAux at hp
      dsimp only at hp
      by_cases hlt : i < n
      · rw [if_pos hlt] at hp
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig] at hp
          by_cases hnd15 : nd ≥ 15
          · rw [if_pos hnd15] at hp; cases hp
          · rw [if_neg hnd15] at hp
            have hfuel' : n < fuel + (i + 1) := by omega
            have hrec := ih (i + 1)
              (mant * 10 + ((parserNumberByte d i).toNat - 0x30))
              (nd + 1) (frac + 1) p (by omega) hfuel' hp
            rcases hrec with ⟨hlo, hhi, hdgs, hstop, hfrac, hnd, hval⟩
            refine ⟨?_, hhi, ?_, hstop, ?_, ?_, ?_⟩
            · exact Nat.le_trans (by omega : i ≤ i + 1) hlo
            · intro k hik hkr
              by_cases hki : k = i
              · subst k; exact hdig
              · exact hdgs k (by omega) hkr
            · rw [hfrac]; omega
            · rw [hnd]; omega
            · have hm : p.1 - i = (p.1 - (i + 1)) + 1 := by omega
              have hslice := parserNumberDocSlice_append d (i0 := i) (i := i + 1) (i' := p.1)
                (by omega) (by omega)
              have hsingle : parserNumberDocSlice d i (i + 1) = [parserNumberByte d i] :=
                parserNumberDocSlice_single d (by rw [← hn]; exact hlt)
              rw [hslice, hsingle, decimalDigitsValue_append, decimalDigitsValue_single]
              rw [hm, Nat.pow_succ]
              have hrlen : (parserNumberDocSlice d (i + 1) p.1).length =
                  p.1 - (i + 1) := by
                apply parserNumberDocSlice_length_eq d
                rw [← hn]; exact hhi
              rw [hrlen, hval]
              exact scalar_arith mant ((parserNumberByte d i).toNat - 0x30)
                (10 ^ (p.1 - (i + 1)))
                (decimalDigitsValue (parserNumberDocSlice d (i + 1) p.1))
        · rw [if_neg hdig] at hp
          injection hp with hpeq
          rw [← hpeq]
          dsimp only
          have hfalse : ModelFused.isDigit (parserNumberByte d i) = false := by
            cases h : ModelFused.isDigit (parserNumberByte d i) <;> simp_all
          exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
            fun _ => hfalse, by simp, by simp,
            by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
              parserNumberDocSlice_self]; rfl⟩
      · rw [if_neg hlt] at hp
        injection hp with hpeq
        rw [← hpeq]
        exact ⟨Nat.le_refl i, hi, by intro k hik hkr; omega,
          by intro h; omega, by simp, by simp,
          by rw [show i - i = 0 by omega, Nat.pow_zero, Nat.mul_one,
            parserNumberDocSlice_self]; rfl⟩

namespace FloatAlg

open Float.Model
open Float.Model.UnpackedFloat
open Float.Model.Format

private theorem targetExponent_binary64' (x : Int) :
    Format.targetExponent Format.binary64 x = max (x - 53) (-1074) := by
  unfold Format.targetExponent
  rw [show Format.binary64.mantissaBits = 53 by decide]
  rw [show Format.binary64.minExponent = -1074 by decide]
  rfl

private theorem pow5_lt_two_pow53 (k : Nat) (hk : k ≤ 22) : 5 ^ k < 2 ^ 53 := by
  have h22 : 5 ^ 22 < 2 ^ 53 := by decide
  have hle : 5 ^ k ≤ 5 ^ 22 := Nat.pow_le_pow_right (by decide) hk
  omega

private theorem log2_shiftLeft_eq' {a k : Nat} (ha : a ≠ 0) :
    (a <<< k).log2 = a.log2 + k := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm a (2^k)]
  apply (Nat.log2_eq_iff (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos k)) ha)).mpr
  constructor
  · calc 2^(a.log2 + k) = 2^a.log2 * 2^k := by rw [Nat.pow_add]
      _ ≤ a * 2^k := Nat.mul_le_mul_right _ (Nat.log2_self_le ha)
      _ = 2^k * a := by rw [Nat.mul_comm]
  · have h := Nat.lt_log2_self (n := a)
    calc 2^k * a < 2^k * 2^(a.log2+1) := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos k)
      _ = 2^(k+(a.log2+1)) := by rw [← Nat.pow_add]
      _ = 2^(a.log2+k+1) := by congr 1; omega

private theorem log2_shiftLeft_52' {m : Nat} (hm0 : 0 < m) (hm : m < 2^53) :
    (m <<< (52 - m.log2)).log2 = 52 := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  rw [log2_shiftLeft_eq' (by omega)]
  omega

private theorem repeat_shiftRightOne_exact' (a k : Nat) :
    Nat.repeat ExtendedMantissa.shiftRightOne k ⟨a * 2^k, false, false⟩
      = ⟨a, false, false⟩ := by
  induction k generalizing a with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    change ExtendedMantissa.shiftRightOne
      (Nat.repeat ExtendedMantissa.shiftRightOne k ⟨a * 2^(k+1), false, false⟩)
      = ⟨a, false, false⟩
    have hpow : a * 2^(k+1) = (2 * a) * 2^k := by
      rw [Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm]
    rw [hpow]
    rw [ih (2 * a)]
    unfold ExtendedMantissa.shiftRightOne
    have hdiv : (2 * a) / 2 = a := by omega
    have hmod : (2 * a) % 2 = 0 := by omega
    simp [hdiv, hmod]

private theorem nat_repeat_add' {α : Type} (f : α → α) (m k : Nat) (x : α) :
    Nat.repeat f (m + k) x = Nat.repeat f m (Nat.repeat f k x) := by
  induction m generalizing x with
  | zero => simp [Nat.repeat]
  | succ m ih =>
      have h1 : m + 1 + k = (m + k) + 1 := by omega
      rw [h1]
      change f (Nat.repeat f (m + k) x) =
        f (Nat.repeat f m (Nat.repeat f k x))
      rw [ih]

private theorem totalExponent_mul_two_pow' {a k : Nat} (ha : 0 < a) (e : Int) :
    Float.Model.totalExponent (a * 2 ^ k) (e - (k : Int)) =
      Float.Model.totalExponent a e := by
  unfold Float.Model.totalExponent
  have hlog : (a * 2 ^ k).log2 = a.log2 + k := by
    rw [← Nat.shiftLeft_eq]
    exact log2_shiftLeft_eq' (Nat.ne_of_gt ha)
  rw [hlog]
  omega

private theorem shiftToExponent_scale_exact' (a k : Nat) (e T : Int)
    (h : e ≤ T) :
    Float.Model.UnpackedFloat.shiftToExponent (a * 2 ^ k) (e - (k : Int))
        Float.Model.UnpackedFloat.Accuracy.exact T =
      Float.Model.UnpackedFloat.shiftToExponent a e
        Float.Model.UnpackedFloat.Accuracy.exact T := by
  unfold Float.Model.UnpackedFloat.shiftToExponent
  dsimp only
  have hTe : 0 ≤ T - e := by omega
  have hnat : (T - (e - (k : Int))).toNat = (T - e).toNat + k := by
    have hcast : T - (e - (k : Int)) = (T - e) + (k : Int) := by omega
    rw [hcast]
    exact Int.toNat_add_nat hTe k
  rw [hnat]
  have heexp : e - (k : Int) + (((T - e).toNat + k : Nat) : Int) =
      e + ((T - e).toNat : Int) := by
    have := Int.toNat_of_nonneg hTe
    omega
  rw [heexp]
  dsimp only [Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
  change (({ mantissa := a * 2 ^ k, roundBit := false, stickyBit := false } :
      Float.Model.UnpackedFloat.ExtendedMantissa) >>> ((T - e).toNat + k), _) =
    (({ mantissa := a, roundBit := false, stickyBit := false } :
      Float.Model.UnpackedFloat.ExtendedMantissa) >>> ((T - e).toNat), _)
  change (Nat.repeat Float.Model.UnpackedFloat.ExtendedMantissa.shiftRightOne
      ((T - e).toNat + k) { mantissa := a * 2 ^ k, roundBit := false, stickyBit := false },
      e + ↑(T - e).toNat) =
    (Nat.repeat Float.Model.UnpackedFloat.ExtendedMantissa.shiftRightOne
      ((T - e).toNat) { mantissa := a, roundBit := false, stickyBit := false },
      e + ↑(T - e).toNat)
  rw [nat_repeat_add']
  have hK : Nat.repeat Float.Model.UnpackedFloat.ExtendedMantissa.shiftRightOne k
      { mantissa := a * 2 ^ k, roundBit := false, stickyBit := false } =
      { mantissa := a, roundBit := false, stickyBit := false } :=
    repeat_shiftRightOne_exact' a k
  rw [hK]

private theorem roundWithAccuracy_exact_scale'
    (s : Float.Model.UnpackedFloat.Sign) (a k : Nat) (e : Int)
    (ha : 0 < a)
    (hle : e ≤ Float.Model.Format.targetExponent Float.Model.Format.binary64
      (Float.Model.totalExponent a e)) :
    Float.Model.UnpackedFloat.roundWithAccuracy Float.Model.Format.binary64
        s (a * 2 ^ k) (e - (k : Int)) Float.Model.UnpackedFloat.Accuracy.exact =
      Float.Model.UnpackedFloat.roundWithAccuracy Float.Model.Format.binary64
        s a e Float.Model.UnpackedFloat.Accuracy.exact := by
  unfold Float.Model.UnpackedFloat.roundWithAccuracy
  dsimp only
  unfold Float.Model.UnpackedFloat.shiftToTargetExponent
  dsimp only
  have htot := totalExponent_mul_two_pow' (k := k) ha e
  rw [htot]
  have hsh := shiftToExponent_scale_exact' a k e
    (Float.Model.Format.targetExponent Float.Model.Format.binary64
      (Float.Model.totalExponent a e)) hle
  rw [hsh]

private theorem model_ofNat_unpack_lt (m : Nat) (hm : m < 2^53) :
    (Float.Model.ofNat m).unpack =
      Float.Model.UnpackedFloat.ofNat Format.binary64 m := by
  unfold Float.Model.ofNat
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
    (Zjson.Python.FloatGlue.canonical_ofNat hm)

private theorem targetExponent_shifted_mul_two_pow' {m k : Nat} (hm0 : 0 < m)
    (hm : m < 2^53) (hk : k ≤ 22) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent (m * 2^k) 0) = (m.log2 : Int) + (k : Int) - 52 := by
  have hlog : (m * 2^k).log2 = m.log2 + k := by
    rw [← Nat.shiftLeft_eq]
    exact log2_shiftLeft_eq' (Nat.ne_of_gt hm0)
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm
    omega
  rw [targetExponent_binary64']
  unfold Float.Model.totalExponent
  have hlog' : ((m * 2^k).log2 : Int) = (m.log2 : Int) + (k : Int) := by
    rw [hlog]; omega
  rw [hlog']
  have harg : (m.log2 : Int) + (k : Int) + 1 + 0 - 53 =
      (m.log2 : Int) + (k : Int) - 52 := by omega
  rw [harg]
  apply Int.max_eq_left
  omega

private theorem targetExponent_canonical_mul_two_pow' {m k : Nat} (hm0 : 0 < m)
    (hm : m < 2^53) (hk : k ≤ 22) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent (m <<< (52 - m.log2))
        ((m.log2 : Int) + (k : Int) - 52))
      = (m.log2 : Int) + (k : Int) - 52 := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm
    omega
  have hlog := log2_shiftLeft_52' hm0 hm
  rw [targetExponent_binary64']
  unfold Float.Model.totalExponent
  rw [hlog]
  have harg : ((52 : Nat) : Int) + 1 + ((m.log2 : Int) + (k : Int) - 52) - 53
      = (m.log2 : Int) + (k : Int) - 52 := by omega
  rw [harg]
  apply Int.max_eq_left
  omega

private theorem unpacked_ofNat_mul_two_pow' (m k : Nat) (hm0 : 0 < m)
    (hm : m < 2^53) (hk : k ≤ 22) :
    ∃ hpos : 0 < m <<< (52 - m.log2),
      Float.Model.UnpackedFloat.ofNat Format.binary64 (m * 2 ^ k) =
        .finite .positive (m <<< (52 - m.log2))
          ((m.log2 : Int) + (k : Int) - 52) hpos := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm
    omega
  let M := m <<< (52 - m.log2)
  let E : Int := (m.log2 : Int) + (k : Int) - 52
  have hpos : 0 < M := Nat.shiftLeft_pos_iff.mpr hm0
  refine ⟨hpos, ?_⟩
  unfold Float.Model.UnpackedFloat.ofNat Float.Model.UnpackedFloat.ofInt
  unfold Float.Model.UnpackedFloat.normalize
  rw [show compare ((m * 2^k : Nat) : Int) 0 = Ordering.gt from
    Int.compare_eq_gt.mpr (by have : (0:Nat) < m*2^k := Nat.mul_pos hm0 (Nat.two_pow_pos k); omega)]
  dsimp only
  unfold Float.Model.UnpackedFloat.round
  have hnt : ((m * 2^k : Nat) : Int).toNat = m * 2^k := by omega
  rw [hnt]
  have htgt := targetExponent_shifted_mul_two_pow' hm0 hm hk
  rw [htgt]
  dsimp only
  unfold Float.Model.UnpackedFloat.decreaseExponent
  by_cases hE : 0 ≤ E
  · have hshift : (0 - E).toNat = 0 := by
      rw [show (0 : Int) - E = -E by omega]
      exact Int.toNat_eq_zero.mpr (by omega)
    rw [hshift]
    have hME : M * 2 ^ E.toNat = m * 2 ^ k := by
      dsimp [M, E] at hE ⊢
      rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      have hsub : 52 - m.log2 + E.toNat = k := by
        have := Int.toNat_of_nonneg hE
        omega
      rw [hsub]
    have hTtarget : Format.targetExponent Format.binary64
        (Float.Model.totalExponent (M * 2 ^ E.toNat) 0) = E := by
      rw [hME]
      exact targetExponent_shifted_mul_two_pow' hm0 hm hk
    have hcanon : Format.targetExponent Format.binary64
        (Float.Model.totalExponent M E) = E := by
      simpa [M, E] using targetExponent_canonical_mul_two_pow' hm0 hm hk
    have hT : E = (0 : Int) + ((E.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hE]; omega
    have hres := Zjson.Python.FloatGlue.roundWithAccuracy_shift_right .positive M E.toNat 0 E hpos
      hTtarget hT hcanon
    rw [← hME]
    exact hres
  · have hneg : E < 0 := by omega
    let K := (-E).toNat
    have hshift : (0 - E).toNat = K := by
      dsimp [K]
      rw [show (0 : Int) - E = -E by omega]
    rw [hshift]
    have hKval : K = 52 - m.log2 - k := by
      dsimp [K, E]
      have hval : -(((m.log2 : Int) + (k : Int) - 52)) =
          ((52 - m.log2 - k : Nat) : Int) := by omega
      rw [hval, Int.toNat_natCast]
    have hMK : (m * 2 ^ k) * 2 ^ K = M := by
      dsimp [M]
      rw [hKval, Nat.shiftLeft_eq]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hsum : k + (52 - m.log2 - k) = 52 - m.log2 := by omega
      rw [hsum]
    have hexp : (0 : Int) - ((K : Nat) : Int) = E := by
      rw [hKval]
      dsimp [E]
      omega
    have hTtargetM : Format.targetExponent Format.binary64
        (Float.Model.totalExponent M E) = E := by
      simpa [M, E] using targetExponent_canonical_mul_two_pow' hm0 hm hk
    change Float.Model.UnpackedFloat.roundWithAccuracy Float.Model.Format.binary64
        .positive ((m * 2 ^ k) <<< K) (0 - ((K : Nat) : Int))
        Float.Model.UnpackedFloat.Accuracy.exact =
      .finite .positive M E hpos
    rw [Nat.shiftLeft_eq, hMK, hexp]
    exact Zjson.Python.FloatGlue.roundWithAccuracy_canonical .positive M E hpos hTtargetM

private theorem pow10_unpacked_ofNat_formula' (k : Nat) (hk : k ≤ 22) :
    ∃ hpos : 0 < 5 ^ k <<< (52 - (5 ^ k).log2),
      Float.Model.UnpackedFloat.ofNat Format.binary64 (10 ^ k) =
        .finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
          (((5 ^ k).log2 : Int) + (k : Int) - 52) hpos := by
  have h5 : 5 ^ k < 2 ^ 53 := pow5_lt_two_pow53 k hk
  have hpos5 : 0 < 5 ^ k := Nat.pow_pos (by decide)
  have h10 : (10 : Nat) ^ k = 5 ^ k * 2 ^ k := by
    rw [show (10 : Nat) = 5 * 2 by decide, Nat.mul_pow]
  rw [h10]
  exact unpacked_ofNat_mul_two_pow' (5 ^ k) k hpos5 h5 hk

theorem model_ofNat_pow10_unpack (k : Nat) (hk : k ≤ 22) :
    ∃ hpos : 0 < 5 ^ k <<< (52 - (5 ^ k).log2),
      (Float.Model.ofNat (10 ^ k)).unpack =
        .finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
          (((5 ^ k).log2 : Int) + (k : Int) - 52) hpos := by
  obtain ⟨hpos, hform⟩ := pow10_unpacked_ofNat_formula' k hk
  refine ⟨hpos, ?_⟩
  have h5 : 5 ^ k < 2 ^ 53 := pow5_lt_two_pow53 k hk
  have hpos5 : 0 < 5 ^ k := Nat.pow_pos (by decide)
  have hlog : (5 ^ k <<< (52 - (5 ^ k).log2)).log2 = 52 :=
    log2_shiftLeft_52' hpos5 h5
  have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
      (.finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
        (((5 ^ k).log2 : Int) + (k : Int) - 52) hpos) := by
    left
    refine ⟨hlog, ?_, ?_⟩
    · have hL5 : ((5 ^ k).log2 : Int) ≤ 52 := by
        have := (Nat.log2_lt (n := 5 ^ k) (Nat.ne_of_gt hpos5)).mpr h5
        exact_mod_cast (by omega : (5 ^ k).log2 ≤ 52)
      have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      omega
    · have hL5 : ((5 ^ k).log2 : Int) ≤ 52 := by
        have := (Nat.log2_lt (n := 5 ^ k) (Nat.ne_of_gt hpos5)).mpr h5
        exact_mod_cast (by omega : (5 ^ k).log2 ≤ 52)
      have hk0 : (k : Int) ≤ 22 := by exact_mod_cast hk
      omega
  unfold Float.Model.ofNat
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  rw [hform]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical hcanon

private theorem mul_round_match (m k : Nat) (hm0 : 0 < m)
    (hm : m < 2^53) (hk : k ≤ 22) :
    let Lm := m.log2
    let L5 := (5 ^ k).log2
    let Mm := m <<< (52 - Lm)
    let Md := 5 ^ k <<< (52 - L5)
    let Em : Int := (Lm : Int) - 52
    let Ed : Int := (L5 : Int) + (k : Int) - 52
    Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        (Mm * Md) (Em + Ed) .exact =
      Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        ((m <<< 52) * (10 ^ k)) (-52) .exact := by
  intro Lm L5 Mm Md Em Ed
  have hLmdef : Lm = m.log2 := rfl
  have hL5def : L5 = (5 ^ k).log2 := rfl
  have hLm : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm
    omega
  have h5 := pow5_lt_two_pow53 k hk
  have hL5 : (5 ^ k).log2 ≤ 52 := by
    have := (Nat.log2_lt (n := 5 ^ k) (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))).mpr h5
    omega
  have hLm' : Lm ≤ 52 := by rw [hLmdef]; exact hLm
  have hL5' : L5 ≤ 52 := by rw [hL5def]; exact hL5
  have h10 := pow5_lt_two_pow53 k hk
  have hpow10_shift_eq : (5 ^ k) * 2 ^ k = 10 ^ k := by
    rw [show (10 : Nat) = 5 * 2 by decide, Nat.mul_pow]
  have hMm_log : Mm.log2 = 52 := by
    dsimp [Mm]; rw [hLmdef]; exact log2_shiftLeft_52' hm0 hm
  have hMd_log : Md.log2 = 52 := by
    dsimp [Md]; rw [hL5def]
    exact log2_shiftLeft_52' (Nat.pow_pos (by decide : 0 < 5)) h5
  have hMm_pos : 0 < Mm := by
    dsimp [Mm]; rw [hLmdef]; exact Nat.shiftLeft_pos_iff.mpr hm0
  have hMd_pos : 0 < Md := by
    dsimp [Md]; rw [hL5def]
    exact Nat.shiftLeft_pos_iff.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hMm_form : Mm = m * 2 ^ (52 - m.log2) := by
    dsimp [Mm]; rw [← hLmdef, Nat.shiftLeft_eq]
  have hMd_form : Md = 5 ^ k * 2 ^ (52 - (5 ^ k).log2) := by
    dsimp [Md]; rw [← hL5def, Nat.shiftLeft_eq]
  have hcanon_form : Mm * Md =
      m * 5 ^ k * 2 ^ (104 - m.log2 - (5 ^ k).log2) := by
    rw [hMm_form, hMd_form]
    have hpow : 2 ^ (52 - m.log2) * 2 ^ (52 - (5 ^ k).log2) =
        2 ^ (104 - m.log2 - (5 ^ k).log2) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc
      (m * 2 ^ (52 - m.log2)) * (5 ^ k * 2 ^ (52 - (5 ^ k).log2))
          = m * 5 ^ k * (2 ^ (52 - m.log2) * 2 ^ (52 - (5 ^ k).log2)) := by
              ac_rfl
      _ = m * 5 ^ k * 2 ^ (104 - m.log2 - (5 ^ k).log2) := by rw [hpow]
  have hraw_form : (m <<< 52) * 10 ^ k = m * 5 ^ k * 2 ^ (52 + k) := by
    rw [Nat.shiftLeft_eq, ← hpow10_shift_eq]
    calc
      (m * 2 ^ 52) * (5 ^ k * 2 ^ k)
          = m * 5 ^ k * (2 ^ 52 * 2 ^ k) := by ac_rfl
      _ = m * 5 ^ k * 2 ^ (52 + k) := by rw [← Nat.pow_add]
  let S : Nat := m.log2 + (5 ^ k).log2 + k
  let Ecan : Int := Em + Ed
  have hEcan : Ecan = (S : Int) - 104 := by
    dsimp [Ecan, Em, Ed, S]; omega
  have hraw_ne : (m <<< 52) * 10 ^ k ≠ 0 := by
    apply Nat.mul_ne_zero
    · exact Nat.ne_of_gt (Nat.shiftLeft_pos_iff.mpr hm0)
    · exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10))
  have hraw_ge : 2 ^ 52 ≤ (m <<< 52) * 10 ^ k := by
    have h1 : 2 ^ 52 ≤ m <<< 52 := by
      rw [Nat.shiftLeft_eq]
      have hm1 : 1 ≤ m := hm0
      calc 2 ^ 52 = 1 * 2 ^ 52 := by rw [Nat.one_mul]
        _ ≤ m * 2 ^ 52 := Nat.mul_le_mul_right _ hm1
    have h2 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    calc 2 ^ 52 ≤ m <<< 52 := h1
      _ ≤ (m <<< 52) * 10 ^ k := Nat.le_mul_of_pos_right _ (by omega)
  have hraw_log : 52 ≤ ((m <<< 52) * 10 ^ k).log2 :=
    (Nat.le_log2 hraw_ne).mpr hraw_ge
  have hle_raw : (-52 : Int) ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent ((m <<< 52) * 10 ^ k) (-52)) := by
    rw [targetExponent_binary64', Int.max_def]
    unfold Float.Model.totalExponent
    split <;> omega
  have hcanon_ge : 2 ^ 52 ≤ Mm * Md := by
    have h1 : 2 ^ 52 ≤ Mm := by
      have hne : Mm ≠ 0 := Nat.ne_of_gt hMm_pos
      have h := Nat.log2_self_le hne
      simpa [hMm_log] using h
    have h2 : 1 ≤ Md := by omega
    calc 2 ^ 52 ≤ Mm := h1
      _ ≤ Mm * Md := Nat.le_mul_of_pos_right _ (by omega)
  have hcanon_ne : Mm * Md ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hMm_pos) (Nat.ne_of_gt hMd_pos)
  have hcanon_log : 52 ≤ (Mm * Md).log2 :=
    (Nat.le_log2 hcanon_ne).mpr hcanon_ge
  have hle_can : Ecan ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent (Mm * Md) Ecan) := by
    rw [targetExponent_binary64', Int.max_def]
    unfold Float.Model.totalExponent
    split <;> omega
  by_cases hS : S ≤ 52
  · have hS' : m.log2 + (5 ^ k).log2 + k ≤ 52 := by simpa [S] using hS
    let K : Nat := 52 - S
    have hscale : (m <<< 52) * 10 ^ k * 2 ^ K = Mm * Md := by
      rw [hraw_form, hcanon_form]
      dsimp [K, S]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : 52 + k + (52 - (m.log2 + (5 ^ k).log2 + k)) =
          104 - m.log2 - (5 ^ k).log2 := by omega
      rw [hexp]
    have hExp : (-52 : Int) - (K : Int) = Ecan := by
      rw [hEcan]; dsimp [K, S]; omega
    have hres := roundWithAccuracy_exact_scale' .positive
      ((m <<< 52) * 10 ^ k) K (-52) (Nat.pos_of_ne_zero hraw_ne) hle_raw
    rw [hscale, hExp] at hres
    exact hres
  · have hSgt : 52 < S := by omega
    have hS' : 52 ≤ m.log2 + (5 ^ k).log2 + k := by omega
    let L : Nat := S - 52
    have hscale : Mm * Md * 2 ^ L = (m <<< 52) * 10 ^ k := by
      rw [hraw_form, hcanon_form]
      dsimp [L, S]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : 104 - m.log2 - (5 ^ k).log2 +
          (m.log2 + (5 ^ k).log2 + k - 52) = 52 + k := by omega
      rw [hexp]
    have hExp : Ecan - (L : Int) = (-52 : Int) := by
      rw [hEcan]; dsimp [L, S]; omega
    have hres := roundWithAccuracy_exact_scale' .positive
      (Mm * Md) L Ecan (Nat.pos_of_ne_zero hcanon_ne) hle_can
    rw [hscale, hExp] at hres
    exact hres.symm

private theorem model_ofScientific_positive_formula (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk : k ≤ 22) :
    Float.Model.ofScientific m (Int.ofNat k) =
      Float.Model.pack (Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        ((m <<< 52) * (10 ^ k)) (-52) .exact) := by
  unfold Float.Model.ofScientific
  congr 1
  unfold Float.Model.UnpackedFloat.ofScientific
  rw [dif_neg (by omega : ¬ m = 0)]
  have hpow11 : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
    rw [show Format.binary64.exponentBits = 11 by decide]; decide
  have hklt : ¬ (Int.ofNat k > (2 : Int) ^ Format.binary64.exponentBits) := by
    rw [hpow11]
    change ¬ ((k : Int) > 2048)
    have hk0 : (k : Int) ≤ 22 := by exact_mod_cast hk
    omega
  have hkneg : ¬ (Int.ofNat k < -((2 : Int) ^ Format.binary64.exponentBits + (m.log2 : Int))) := by
    rw [hpow11]
    change ¬ ((k : Int) < -((2048 : Int) + (m.log2 : Int)))
    have hmL : (0 : Int) ≤ (m.log2 : Int) := Int.natCast_nonneg _
    have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    omega
  have hknonneg : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
  simp only [if_neg hklt, if_neg hkneg, if_pos hknonneg]
  have hto : (Int.ofNat k).toNat = k := by simp
  have hpow : (10 : Nat) ^ (Int.ofNat k).toNat = 10 ^ k := by rw [hto]
  have hmant : m <<< Format.binary64.mantissaBits =
      (m <<< 52) * 2 := by
    rw [show Format.binary64.mantissaBits = 53 by decide]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 53 = 2 ^ 52 * 2 by decide, Nat.mul_assoc]
  have hpowExp : (10 : Nat) ^ (Int.ofNat k).toNat = 10 ^ k := hpow
  have hexp : (Format.binary64.mantissaBits : Nat) = 53 := by decide
  have hexpI : (-(Format.binary64.mantissaBits : Nat) : Int) = -53 := by decide
  change Float.Model.UnpackedFloat.mul Format.binary64
      (.finite .positive (m <<< 53) (-53) _)
      (.finite .positive (10 ^ k) 0 _) =
    Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 .positive
      ((m <<< 52) * (10 ^ k)) (-52) .exact
  have hs : Float.Model.UnpackedFloat.Sign.positive *
      Float.Model.UnpackedFloat.Sign.positive =
      Float.Model.UnpackedFloat.Sign.positive := rfl
  unfold Float.Model.UnpackedFloat.mul
  simp only [hs]
  have hm53 : m <<< 53 = (m <<< 52) * 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 53 = 2 ^ 52 * 2 by decide, Nat.mul_assoc]
  have hprod : (m <<< 53) * 10 ^ k = ((m <<< 52) * 10 ^ k) * 2 := by
    rw [hm53]
    rw [Nat.mul_assoc, Nat.mul_comm 2 (10 ^ k), ← Nat.mul_assoc]
  have hexpSum : (-53 : Int) + 0 = (-52 : Int) - 1 := by omega
  rw [hprod, hexpSum]
  have hle : (-52 : Int) ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent ((m <<< 52) * (10 ^ k)) (-52)) := by
    rw [targetExponent_binary64', Int.max_def]
    unfold Float.Model.totalExponent
    have hm52pos : 0 < m <<< 52 := Nat.shiftLeft_pos_iff.mpr hm0
    have h10pos : 0 < 10 ^ k := Nat.pow_pos (by decide)
    have hne : ((m <<< 52) * 10 ^ k) ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hm52pos) (Nat.ne_of_gt h10pos)
    have hge : 2 ^ 52 ≤ (m <<< 52) * 10 ^ k := by
      have h1 : 2 ^ 52 ≤ m <<< 52 := by
        rw [Nat.shiftLeft_eq]
        calc 2 ^ 52 = 1 * 2 ^ 52 := by rw [Nat.one_mul]
          _ ≤ m * 2 ^ 52 := Nat.mul_le_mul_right _ hm0
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h10pos)
    have hlog := (Nat.le_log2 hne).mpr hge
    split <;> omega
  have hnum : 0 < (m <<< 52) * (10 ^ k) :=
    Nat.mul_pos (Nat.shiftLeft_pos_iff.mpr hm0) (Nat.pow_pos (by decide))
  exact roundWithAccuracy_exact_scale' .positive
    ((m <<< 52) * (10 ^ k)) 1 (-52) hnum hle

theorem model_mul_pow10_eq_ofScientific (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk : k ≤ 22) :
    Float.Model.mul (Float.Model.ofNat m) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.ofScientific m (Int.ofNat k) := by
  have hk1 : k ≤ 22 := hk
  obtain ⟨hMm_pos, hMm_eq⟩ :=
    Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
  obtain ⟨hMd_pos, hMd_eq⟩ := model_ofNat_pow10_unpack k hk1
  have hA_unpack : (Float.Model.ofNat m).unpack =
      .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hMm_pos := by
    rw [model_ofNat_unpack_lt m hm]
    exact hMm_eq
  have hB_unpack : (Float.Model.ofNat (10 ^ k)).unpack =
      .finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
        (((5 ^ k).log2 : Int) + (k : Int) - 52) hMd_pos := hMd_eq
  have hMul : Float.Model.mul (Float.Model.ofNat m) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.pack (Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        ((m <<< (52 - m.log2)) * (5 ^ k <<< (52 - (5 ^ k).log2)))
        (((m.log2 : Int) - 52) + (((5 ^ k).log2 : Int) + (k : Int) - 52))
        .exact) := by
    unfold Float.Model.mul
    rw [hA_unpack, hB_unpack]
    have hs : Float.Model.UnpackedFloat.Sign.positive *
        Float.Model.UnpackedFloat.Sign.positive =
        Float.Model.UnpackedFloat.Sign.positive := rfl
    simp only [Float.Model.UnpackedFloat.mul, hs]
  have hSci := model_ofScientific_positive_formula m k hm0 hm hk1
  rw [hMul, hSci]
  have hround := mul_round_match m k hm0 hm hk1
  dsimp only at hround
  rw [hround]

end FloatAlg

namespace FloatAlg

open Float.Model
open Float.Model.UnpackedFloat
open Float.Model.Format

private theorem accuracyOfFraction_mul_right' (num den c : Nat) (hc : 0 < c) :
    Float.Model.UnpackedFloat.accuracyOfFraction (num * c) (den * c) =
      Float.Model.UnpackedFloat.accuracyOfFraction num den := by
  unfold Float.Model.UnpackedFloat.accuracyOfFraction
  by_cases hnum : num = 0
  · subst num
    simp
  · have hnumc : num * c ≠ 0 := by
      intro h
      exact hnum ((Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt hc))
    rw [if_neg hnumc, if_neg hnum]
    congr 1
    have hmul : 2 * (num * c) = (2 * num) * c := by rw [Nat.mul_assoc]
    simp only [compare, compareOfLessAndEq, hmul]
    have hltIff : (2 * num) * c < den * c ↔ 2 * num < den := by
      by_cases hlt : 2 * num < den
      · exact iff_of_true (Nat.mul_lt_mul_of_pos_right hlt hc) hlt
      · have hle : den ≤ 2 * num := Nat.le_of_not_lt hlt
        have hle' : den * c ≤ (2 * num) * c :=
          (Nat.mul_le_mul_right_iff hc).mpr hle
        exact iff_of_false (fun h => (Nat.not_lt.mpr hle') h) hlt
    by_cases hlt : 2 * num < den
    · have hltc : (2 * num) * c < den * c := hltIff.mpr hlt
      rw [if_pos hltc, if_pos hlt]
    · have hltc : ¬ (2 * num) * c < den * c := fun h =>
        hlt (hltIff.mp h)
      rw [if_neg hltc, if_neg hlt]
      by_cases heq : 2 * num = den
      · have heqc : (2 * num) * c = den * c := by rw [heq]
        rw [if_pos heqc, if_pos heq]
      · have heqc : ¬ ((2 * num) * c = den * c) := by
          intro h
          exact heq (Nat.eq_of_mul_eq_mul_right hc h)
        rw [if_neg heqc, if_neg heq]

private theorem pow10_shift_eq' (k : Nat) :
    (5 ^ k) * 2 ^ k = 10 ^ k := by
  rw [show (10 : Nat) = 5 * 2 by decide, Nat.mul_pow]

private theorem shiftLeft_shiftLeft' (n a b : Nat) :
    (n <<< a) <<< b = n <<< (a + b) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc,
    ← Nat.pow_add]

private theorem divCore_canonical_eq' (m k : Nat) (hm0 : 0 < m)
    (hm : m < 2^53) (hk : k ≤ 22) :
    let Lm := m.log2
    let L5 := (5 ^ k).log2
    let Mm := m <<< (52 - Lm)
    let Md := 5 ^ k <<< (52 - L5)
    let Em : Int := (Lm : Int) - 52
    let Ed : Int := (L5 : Int) + (k : Int) - 52
    Float.Model.UnpackedFloat.divCore Format.binary64 Mm Em Md Ed =
      Float.Model.UnpackedFloat.divCore Format.binary64 m 0 (10 ^ k) 0 := by
  intro Lm L5 Mm Md Em Ed
  have hLmdef : Lm = m.log2 := rfl
  have hL5def : L5 = (5 ^ k).log2 := rfl
  have hLm : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm
    omega
  have h5 := pow5_lt_two_pow53 k hk
  have hL5 : (5 ^ k).log2 ≤ 52 := by
    have := (Nat.log2_lt (n := 5 ^ k) (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))).mpr h5
    omega
  have hLm' : Lm ≤ 52 := by rw [hLmdef]; exact hLm
  have hL5' : L5 ≤ 52 := by rw [hL5def]; exact hL5
  let D : Nat := L5 + k
  have hDdef : D = (5 ^ k).log2 + k := rfl
  have hD_le : D ≤ 73 := by
    have hL5le : L5 ≤ 51 := by
      have h522 : 5 ^ 22 < 2 ^ 52 := by decide
      have hle5 : 5 ^ k ≤ 5 ^ 22 := Nat.pow_le_pow_right (by decide) hk
      have hlt52 : 5 ^ k < 2 ^ 52 := Nat.lt_of_le_of_lt hle5 h522
      have := (Nat.log2_lt (n := 5 ^ k) (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))).mpr hlt52
      omega
    dsimp [D]; omega
  have hDleI : (D : Int) ≤ 73 := by exact_mod_cast hD_le
  have hmLI : (0 : Int) ≤ (m.log2 : Int) := Int.natCast_nonneg _
  have hD10 : (10 ^ k).log2 = D := by
    have hpow : 5 ^ k * 2 ^ k = 5 ^ k <<< k := by rw [Nat.shiftLeft_eq]
    rw [← pow10_shift_eq' k, hpow,
      log2_shiftLeft_eq' (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))]
  have htotMm : Float.Model.totalExponent Mm Em = (m.log2 : Int) + 1 := by
    dsimp [Mm, Em]
    unfold Float.Model.totalExponent
    rw [hLmdef, log2_shiftLeft_52' hm0 hm]
    omega
  have htotMd : Float.Model.totalExponent Md Ed = (D : Int) + 1 := by
    dsimp [Md, Ed]
    unfold Float.Model.totalExponent
    rw [hL5def, log2_shiftLeft_52' (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5)))) h5]
    omega
  have htotm : Float.Model.totalExponent m 0 = (m.log2 : Int) + 1 := rfl
  have htot10 : Float.Model.totalExponent (10 ^ k) 0 = (D : Int) + 1 := by
    unfold Float.Model.totalExponent
    rw [hD10]
    omega
  let T : Int := ((m.log2 : Int) - (D : Int)) - 53
  have hem : Em - Ed = (m.log2 : Int) - (D : Int) := by
    dsimp [Em, Ed, D]
    rw [hLmdef, hL5def]
    omega
  have hdiff_ge : (-1074 : Int) ≤ ((m.log2 : Int) - (D : Int)) - 53 := by
    omega
  have hTcan : min (Em - Ed) (Format.targetExponent Format.binary64
      (Float.Model.totalExponent Mm Em - Float.Model.totalExponent Md Ed)) = T := by
    rw [htotMm, htotMd, targetExponent_binary64', Int.max_def]
    have hif : ¬ ((m.log2 : Int) + 1 - ((D : Int) + 1) - 53 ≤ -1074) := by omega
    rw [if_neg hif]
    have harg : (m.log2 : Int) + 1 - ((D : Int) + 1) - 53 = T := by
      dsimp [T]; omega
    rw [harg, hem]
    apply Int.min_eq_right
    dsimp [T]; omega
  have hTraw : min ((0 : Int) - 0) (Format.targetExponent Format.binary64
      (Float.Model.totalExponent m 0 - Float.Model.totalExponent (10 ^ k) 0)) = T := by
    rw [htotm, htot10, targetExponent_binary64', Int.max_def]
    have hif : ¬ ((m.log2 : Int) + 1 - ((D : Int) + 1) - 53 ≤ -1074) := by omega
    rw [if_neg hif]
    have harg : (m.log2 : Int) + 1 - ((D : Int) + 1) - 53 = T := by
      dsimp [T]; omega
    rw [harg]
    apply Int.min_eq_right
    have hD0 : (0 : Int) ≤ (D : Int) := Int.natCast_nonneg _
    have hLmI : (m.log2 : Int) ≤ 52 := by exact_mod_cast hLm
    dsimp [T]; omega
  have hshcan : (Em - Ed - min (Em - Ed) (Format.targetExponent Format.binary64
      (Float.Model.totalExponent Mm Em - Float.Model.totalExponent Md Ed))).toNat = 53 := by
    rw [hTcan]
    have hval : Em - Ed - T = 53 := by
      rw [hem]; dsimp [T]; omega
    rw [hval]; rfl
  have hshraw : ((0 : Int) - 0 - min ((0 : Int) - 0) (Format.targetExponent Format.binary64
      (Float.Model.totalExponent m 0 - Float.Model.totalExponent (10 ^ k) 0))).toNat =
      53 + D - m.log2 := by
    rw [hTraw]
    have hval : (0 : Int) - 0 - T = ((53 + D - m.log2 : Nat) : Int) := by
      have hle : m.log2 ≤ 53 + D := by omega
      dsimp [T]
      rw [show ((53 + D - m.log2 : Nat) : Int) = (53 : Int) + (D : Int) - (m.log2 : Int) by
        exact Int.natCast_sub hle |> fun h => by
          rw [h]; simp [Int.natCast_add, Int.natCast_sub hle]]
      omega
    rw [hval, Int.toNat_natCast]
  have hshcan' : (Em - Ed - T).toNat = 53 := by
    rw [← hTcan]; exact hshcan
  have hshraw' : ((0 : Int) - 0 - T).toNat = 53 + D - m.log2 := by
    rw [← hTraw]; exact hshraw
  unfold Float.Model.UnpackedFloat.divCore
  dsimp only
  simp only [hTcan, hshcan', hTraw, hshraw']
  have hMm_num : Mm <<< 53 = m <<< (105 - m.log2) := by
    dsimp [Mm]
    rw [hLmdef, shiftLeft_shiftLeft']
    rw [show 52 - m.log2 + 53 = 105 - m.log2 by omega]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · by_cases hD52 : D ≤ 52
    · let K := 52 - D
      have hCpos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hBrel : m <<< (105 - m.log2) =
          (m <<< (53 + D - m.log2)) * 2 ^ K := by
        rw [← Nat.shiftLeft_eq (m <<< (53 + D - m.log2)) K, shiftLeft_shiftLeft']
        rw [show 53 + D - m.log2 + K = 105 - m.log2 by dsimp [K]; omega]
      have hMdrel : Md = 10 ^ k * 2 ^ K := by
        dsimp [Md]
        rw [hL5def, Nat.shiftLeft_eq]
        rw [← pow10_shift_eq' k, Nat.mul_assoc, ← Nat.pow_add]
        rw [show k + K = 52 - (5 ^ k).log2 by dsimp [K, D, L5]; omega]
      rw [hMm_num, hBrel, hMdrel]
      exact Nat.mul_div_mul_right (m := 2 ^ K)
        (m <<< (53 + D - m.log2)) (10 ^ k) hCpos
    · let K := D - 52
      have hD52' : 52 < D := by omega
      have hCpos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hArel : m <<< (53 + D - m.log2) =
          (m <<< (105 - m.log2)) * 2 ^ K := by
        rw [← Nat.shiftLeft_eq (m <<< (105 - m.log2)) K, shiftLeft_shiftLeft']
        rw [show 105 - m.log2 + K = 53 + D - m.log2 by dsimp [K]; omega]
      have hMdrel : 10 ^ k = Md * 2 ^ K := by
        dsimp [Md]
        rw [hL5def, Nat.shiftLeft_eq, ← pow10_shift_eq' k]
        rw [Nat.mul_assoc, ← Nat.pow_add]
        exact congrArg (fun e => 5 ^ k * 2 ^ e)
          (by dsimp [K, D, L5]; omega : k = 52 - (5 ^ k).log2 + K)
      rw [hMm_num, hArel, hMdrel]
      exact (Nat.mul_div_mul_right (m := 2 ^ K)
        (m <<< (105 - m.log2)) Md hCpos).symm
  · by_cases hD52 : D ≤ 52
    · let K := 52 - D
      have hCpos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hBrel : m <<< (105 - m.log2) =
          (m <<< (53 + D - m.log2)) * 2 ^ K := by
        rw [← Nat.shiftLeft_eq (m <<< (53 + D - m.log2)) K, shiftLeft_shiftLeft']
        rw [show 53 + D - m.log2 + K = 105 - m.log2 by dsimp [K]; omega]
      have hMdrel : Md = 10 ^ k * 2 ^ K := by
        dsimp [Md]
        rw [hL5def, Nat.shiftLeft_eq]
        rw [← pow10_shift_eq' k, Nat.mul_assoc, ← Nat.pow_add]
        rw [show k + K = 52 - (5 ^ k).log2 by dsimp [K, D, L5]; omega]
      rw [hMm_num, hBrel, hMdrel]
      rw [Nat.mul_mod_mul_right]
      exact accuracyOfFraction_mul_right' _ _ _ hCpos
    · let K := D - 52
      have hCpos : 0 < 2 ^ K := Nat.two_pow_pos K
      have hArel : m <<< (53 + D - m.log2) =
          (m <<< (105 - m.log2)) * 2 ^ K := by
        rw [← Nat.shiftLeft_eq (m <<< (105 - m.log2)) K, shiftLeft_shiftLeft']
        rw [show 105 - m.log2 + K = 53 + D - m.log2 by dsimp [K]; omega]
      have hMdrel : 10 ^ k = Md * 2 ^ K := by
        dsimp [Md]
        rw [hL5def, Nat.shiftLeft_eq, ← pow10_shift_eq' k]
        rw [Nat.mul_assoc, ← Nat.pow_add]
        exact congrArg (fun e => 5 ^ k * 2 ^ e)
          (by dsimp [K, D, L5]; omega : k = 52 - (5 ^ k).log2 + K)
      rw [hMm_num, hArel, hMdrel]
      rw [Nat.mul_mod_mul_right]
      exact (accuracyOfFraction_mul_right' _ _ _ hCpos).symm

private theorem div_finite_positive_formula'
    (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int)
    (hm1 : 0 < m1) (hm2 : 0 < m2) :
    Float.Model.UnpackedFloat.div Format.binary64
        (.finite .positive m1 e1 hm1)
        (.finite .positive m2 e2 hm2) =
      Float.Model.UnpackedFloat.roundWithAccuracy Format.binary64 (.positive / .positive)
        (Float.Model.UnpackedFloat.divCore Format.binary64 m1 e1 m2 e2).1
        (Float.Model.UnpackedFloat.divCore Format.binary64 m1 e1 m2 e2).2.1
        (Float.Model.UnpackedFloat.divCore Format.binary64 m1 e1 m2 e2).2.2 := by
  unfold Float.Model.UnpackedFloat.div Float.Model.UnpackedFloat.divCore
  dsimp only <;> rfl

private theorem div_canonical_eq_div_unnormalized' (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk : k ≤ 22) :
    Float.Model.UnpackedFloat.div Format.binary64
        (.finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52)
          (Nat.shiftLeft_pos_iff.mpr hm0))
        (.finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
          (((5 ^ k).log2 : Int) + (k : Int) - 52)
          (Nat.shiftLeft_pos_iff.mpr (Nat.pow_pos (by decide : 0 < 5)))) =
      Float.Model.UnpackedFloat.div Format.binary64
        (.finite .positive m 0 hm0)
        (.finite .positive (10 ^ k) 0 (Nat.pow_pos (by decide))) := by
  have hd := divCore_canonical_eq' m k hm0 hm hk
  dsimp only at hd
  unfold Float.Model.UnpackedFloat.div
  simp only
  rw [hd]

theorem model_div_pow10_eq_ofScientific (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk1 : 1 ≤ k) (hk : k ≤ 22) :
    Float.Model.div (Float.Model.ofNat m) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.ofScientific m (-(Int.ofNat k)) := by
  have h5 : 5 ^ k < 2^53 := pow5_lt_two_pow53 k hk
  have hpos5 : 0 < 5 ^ k := Nat.pow_pos (by decide)
  obtain ⟨hMm_pos, hMm_form⟩ :=
    Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
  obtain ⟨hMd_pos, hMd_form⟩ := model_ofNat_pow10_unpack k hk
  have hA_unpack : (Float.Model.ofNat m).unpack =
      .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hMm_pos := by
    rw [model_ofNat_unpack_lt m hm]
    exact hMm_form
  have hB_unpack : (Float.Model.ofNat (10 ^ k)).unpack =
      .finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
        (((5 ^ k).log2 : Int) + (k : Int) - 52) hMd_pos := hMd_form
  have hdivCanon : Float.Model.div (Float.Model.ofNat m) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.pack (Float.Model.UnpackedFloat.div Format.binary64
        (.finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hMm_pos)
        (.finite .positive (5 ^ k <<< (52 - (5 ^ k).log2))
          (((5 ^ k).log2 : Int) + (k : Int) - 52) hMd_pos)) := by
    unfold Float.Model.div
    rw [hA_unpack, hB_unpack]
  have hraw : Float.Model.UnpackedFloat.ofScientific Format.binary64 m (-(Int.ofNat k)) =
      Float.Model.UnpackedFloat.div Format.binary64
        (.finite .positive m 0 hm0)
        (.finite .positive (10 ^ k) 0 (Nat.pow_pos (by decide))) := by
    unfold Float.Model.UnpackedFloat.ofScientific
    rw [dif_neg (by omega : ¬ m = 0)]
    have hpowExp : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]; decide
    have hguard1 : ¬ (-(Int.ofNat k) > 2 ^ Format.binary64.exponentBits) := by
      rw [hpowExp]; change ¬ (-((k : Int)) > (2048 : Int)); omega
    have hguard2 : ¬ (-(Int.ofNat k) <
        -((2 : Int) ^ Format.binary64.exponentBits + (m.log2 : Int))) := by
      rw [hpowExp]; change ¬ (-((k : Int)) < -((2048 : Int) + (m.log2 : Int)))
      have hk0 : (k : Int) ≤ 22 := by exact_mod_cast hk
      have hmL : (0 : Int) ≤ (m.log2 : Int) := Int.natCast_nonneg _
      omega
    have hnonneg : ¬ ((0 : Int) ≤ -(Int.ofNat k)) := by
      change ¬ ((0 : Int) ≤ -((k : Int)))
      have hk0 : (1 : Int) ≤ (k : Int) := by exact_mod_cast hk1
      omega
    rw [if_neg hguard1, if_neg hguard2, if_neg hnonneg]
    have hexp : (-(-(Int.ofNat k))).toNat = k := by
      have h1 : -(-(Int.ofNat k)) = (k : Int) := by
        change -(-((k : Int))) = (k : Int); omega
      rw [h1, Int.toNat_natCast]
    simp only [hexp]
  rw [hdivCanon]
  unfold Float.Model.ofScientific
  congr 1
  rw [hraw]
  rw [div_canonical_eq_div_unnormalized' m k hm0 hm hk]

end FloatAlg

namespace FloatAlg

open Float.Model
open Float.Model.UnpackedFloat
open Float.Model.Format

private theorem log2_ten_mul_bounds {m : Nat} (hm0 : 0 < m) :
    m.log2 + 3 ≤ (10 * m).log2 ∧ (10 * m).log2 ≤ m.log2 + 4 := by
  have hne : 10 * m ≠ 0 := by omega
  constructor
  · rw [Nat.le_log2 hne]
    have h1 := Nat.log2_self_le (Nat.ne_of_gt hm0)
    calc 2 ^ (m.log2 + 3) = 8 * 2 ^ m.log2 := by
          rw [Nat.pow_add, show (2:Nat)^3 = 8 by decide, Nat.mul_comm]
      _ ≤ 8 * m := Nat.mul_le_mul_left 8 h1
      _ ≤ 10 * m := Nat.mul_le_mul_right m (by decide)
  · have hpow : (2:Nat) ^ (m.log2 + 5) = 16 * 2 ^ (m.log2 + 1) := by
      rw [show m.log2 + 5 = 4 + (m.log2 + 1) by omega, Nat.pow_add,
        show (2:Nat)^4 = 16 by decide]
    have hlt : 10 * m < 2 ^ (m.log2 + 5) := by
      have h1 := Nat.lt_log2_self (n := m)
      calc 10 * m < 16 * m := by omega
        _ < 16 * 2 ^ (m.log2 + 1) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 2 ^ (m.log2 + 5) := hpow.symm
    have h := (Nat.log2_lt hne).mpr hlt
    omega

private theorem log2_five_mul_bounds {a : Nat} (ha0 : 0 < a) :
    a.log2 + 2 ≤ (5 * a).log2 ∧ (5 * a).log2 ≤ a.log2 + 3 := by
  have hne : 5 * a ≠ 0 := by omega
  constructor
  · rw [Nat.le_log2 hne]
    have h1 := Nat.log2_self_le (Nat.ne_of_gt ha0)
    calc 2 ^ (a.log2 + 2) = 4 * 2 ^ a.log2 := by
          rw [Nat.pow_add, show (2:Nat)^2 = 4 by decide, Nat.mul_comm]
      _ ≤ 4 * a := Nat.mul_le_mul_left 4 h1
      _ ≤ 5 * a := Nat.mul_le_mul_right a (by decide)
  · have hpow : (2:Nat) ^ (a.log2 + 4) = 16 * 2 ^ a.log2 := by
      rw [show a.log2 + 4 = 4 + a.log2 by omega, Nat.pow_add,
        show (2:Nat)^4 = 16 by decide]
    have hlt : 5 * a < 2 ^ (a.log2 + 4) := by
      have h1 := Nat.lt_log2_self (n := a)
      calc 5 * a < 5 * 2 ^ (a.log2 + 1) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 10 * 2 ^ a.log2 := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm (2 ^ a.log2) 2, ← Nat.mul_assoc, show (5:Nat)*2 = 10 by decide]
        _ < 16 * 2 ^ a.log2 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        _ = 2 ^ (a.log2 + 4) := hpow.symm
    have h := (Nat.log2_lt hne).mpr hlt
    omega

private theorem ofNat_canonical_target (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent (m <<< (52 - m.log2)) ((m.log2 : Int) - 52))
      = (m.log2 : Int) - 52 := by
  exact Zjson.Python.FloatGlue.targetExponent_shifted m hm0 hm

theorem model_ofScientific_mul10_neg1_eq_ofNat (m : Nat)
    (hm0 : 0 < m) (hm50 : m < 2^50) :
    Float.Model.ofScientific (10 * m) (-1) = Float.Model.ofNat m := by
  have hm53 : m < 2^53 := by omega
  have hNmPos : 0 < 10 * m := by omega
  have hNm : 10 * m ≠ 0 := Nat.ne_of_gt hNmPos
  have hMm_pos : 0 < m <<< (52 - m.log2) :=
    Nat.shiftLeft_pos_iff.mpr hm0
  have hMm_form : UnpackedFloat.ofNat Format.binary64 m =
      .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hMm_pos := by
    obtain ⟨_, h⟩ := Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm53
    exact h
  have hSci : UnpackedFloat.ofScientific Format.binary64 (10 * m) (-1) =
      UnpackedFloat.div Format.binary64
        (.finite .positive (10 * m) 0 hNmPos)
        (.finite .positive 10 0 (by decide)) := by
    unfold UnpackedFloat.ofScientific
    rw [dif_neg (by omega : ¬ (10 * m) = 0)]
    have hpowExp : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]; decide
    have hguard1 : ¬ ((-1 : Int) > 2 ^ Format.binary64.exponentBits) := by
      rw [hpowExp]; decide
    have hguard2 : ¬ ((-1 : Int) <
        -((2 : Int) ^ Format.binary64.exponentBits + (((10 * m).log2 : Int)))) := by
      rw [hpowExp]
      have h0 : (0 : Int) ≤ (((10 * m).log2 : Int)) := Int.natCast_nonneg _
      omega
    have hnonneg : ¬ ((0 : Int) ≤ (-1 : Int)) := by decide
    rw [if_neg hguard1, if_neg hguard2, if_neg hnonneg]
    have hexp : (-(-1 : Int)).toNat = 1 := by decide
    simp only [hexp, Nat.pow_one]
  have hbounds := log2_ten_mul_bounds hm0
  have hLm : m.log2 ≤ 49 := by
    have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0)).mpr hm50
    omega
  let L := (10 * m).log2
  let Lm := m.log2
  let k : Nat := 4 + Lm - L
  have hk_bounds : L = Lm + 3 ∨ L = Lm + 4 := by
    dsimp [L, Lm]; omega
  have hk_le : k ≤ 1 := by dsimp [k, L, Lm]; omega
  have hL_le : L ≤ 53 := by dsimp [L, Lm] at *; omega
  have htarget_le : L - 56 ≤ 0 := by omega
  have htarget_ge : (-1074 : Int) ≤ ((L : Int) - 56) := by
    have : (L : Int) ≤ 53 := by exact_mod_cast hL_le
    omega
  have hshift_nat : (0 - ((L : Int) - 56)).toNat = 56 - L := by
    have h : (0 : Int) - ((L : Int) - 56) = ((56 - L : Nat) : Int) := by
      have hle : L ≤ 56 := by omega
      omega
    rw [h, Int.toNat_natCast]
  have htarget_min : min ((0 : Int) - 0)
      (Format.targetExponent Format.binary64
        (Float.Model.totalExponent (10 * m) 0 - Float.Model.totalExponent 10 0))
      = (L : Int) - 56 := by
    have ht10 : Float.Model.totalExponent 10 0 = (4 : Int) := rfl
    have htN : Float.Model.totalExponent (10 * m) 0 = (L : Int) + 1 := rfl
    rw [htN, ht10, targetExponent_binary64', Int.max_def]
    have htot : (L : Int) + 1 - 4 = (L : Int) - 3 := by omega
    rw [htot]
    have hif : ¬ ((L : Int) - 3 - 53 ≤ -1074) := by omega
    rw [if_neg hif]
    have harg : (L : Int) - 3 - 53 = (L : Int) - 56 := by omega
    rw [harg]
    apply Int.min_eq_right
    have : (0 : Int) ≤ (L : Int) := Int.natCast_nonneg _
    omega
  have hdivCore : divCore Format.binary64 (10 * m) 0 10 0 =
      (m <<< (56 - L), (L : Int) - 56, .exact) := by
    unfold divCore
    dsimp only
    rw [htarget_min]
    rw [show (0 : Int) - 0 = 0 by rfl]
    rw [hshift_nat]
    have hquot : ((10 * m) <<< (56 - L)) / 10 = m <<< (56 - L) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      rw [Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (m * 2 ^ (56 - L)) (by decide : 0 < 10)
    have hmod : ((10 * m) <<< (56 - L)) % 10 = 0 := by
      rw [Nat.shiftLeft_eq, Nat.mul_assoc]
      exact Nat.mul_mod_right 10 (m * 2 ^ (56 - L))
    rw [hquot, hmod]
    simp [UnpackedFloat.accuracyOfFraction]
  have hq_scale : m <<< (56 - L) =
      (m <<< (52 - Lm)) * 2 ^ k := by
    have hexp : 52 - Lm + k = 56 - L := by dsimp [k, L, Lm]; omega
    calc
      m <<< (56 - L) = m * 2 ^ (56 - L) := Nat.shiftLeft_eq _ _
      _ = m * 2 ^ (52 - Lm + k) := by rw [hexp]
      _ = m * (2 ^ (52 - Lm) * 2 ^ k) := by rw [Nat.pow_add]
      _ = (m * 2 ^ (52 - Lm)) * 2 ^ k := by rw [Nat.mul_assoc]
      _ = (m <<< (52 - Lm)) * 2 ^ k := by rw [Nat.shiftLeft_eq]
  have hE_scale : ((L : Int) - 56) = ((Lm : Int) - 52) - (k : Int) := by
    dsimp [k, L, Lm]; omega
  have hscale : UnpackedFloat.roundWithAccuracy Format.binary64 .positive
      (m <<< (56 - L)) ((L : Int) - 56) .exact =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        (m <<< (52 - Lm)) ((Lm : Int) - 52) .exact := by
    rw [hq_scale, hE_scale]
    have hle : ((Lm : Int) - 52) ≤ Format.targetExponent Format.binary64
        (Float.Model.totalExponent (m <<< (52 - Lm)) ((Lm : Int) - 52)) := by
      dsimp [Lm]
      rw [ofNat_canonical_target m hm0 hm53]
      exact Int.le_refl _
    exact roundWithAccuracy_exact_scale' .positive
      (m <<< (52 - Lm)) k ((Lm : Int) - 52) hMm_pos hle
  have hroundCanon : UnpackedFloat.roundWithAccuracy Format.binary64 .positive
      (m <<< (52 - Lm)) ((Lm : Int) - 52) .exact =
      .finite .positive (m <<< (52 - Lm)) ((Lm : Int) - 52) hMm_pos := by
    exact Zjson.Python.FloatGlue.roundWithAccuracy_canonical .positive
      (m <<< (52 - Lm)) ((Lm : Int) - 52) hMm_pos
      (ofNat_canonical_target m hm0 hm53)
  have hDiv : UnpackedFloat.div Format.binary64
      (.finite .positive (10 * m) 0 hNmPos)
      (.finite .positive 10 0 (by decide)) =
      .finite .positive (m <<< (52 - Lm)) ((Lm : Int) - 52) hMm_pos := by
    unfold UnpackedFloat.div
    dsimp only
    have hsign : (Sign.positive / Sign.positive) = Sign.positive := rfl
    have hd : divCore Format.binary64 (10 * m) 0 10 0 =
        (m <<< (56 - L), (L : Int) - 56, .exact) := hdivCore
    rw [hd]
    exact hscale.trans hroundCanon
  have hLhs : Float.Model.ofScientific (10 * m) (-1) =
      Float.Model.pack (.finite .positive (m <<< (52 - Lm)) ((Lm : Int) - 52) hMm_pos) := by
    unfold Float.Model.ofScientific
    congr 1
    rw [hSci, hDiv]
  rw [hLhs]
  unfold Float.Model.ofNat
  rw [hMm_form]

end FloatAlg

namespace FloatAlg

open Float.Model
open Float.Model.UnpackedFloat
open Float.Model.Format

private def halfFin : UnpackedFloat :=
  .finite .positive (2^52) (-53) (by decide)

private theorem halfFin_canonical :
    Zjson.Python.FloatGlue.CanonicalBinary64 halfFin := by
  left
  refine ⟨?_, ?_, ?_⟩
  · show (2^52).log2 = 52
    exact Nat.log2_two_pow
  · decide
  · decide

theorem ofScientific_five_neg_one_eq_half :
    Float.Model.ofScientific 5 (-1) = Float.Model.pack halfFin := by
  decide

theorem half_toModel :
    (0.5 : Float).toModel = Float.Model.pack halfFin := by
  rw [show (0.5 : Float).toModel = Float.Model.ofScientific 5 (-1) by decide]
  exact ofScientific_five_neg_one_eq_half

private theorem half_unpack :
    (Float.Model.ofScientific 5 (-1)).unpack = halfFin := by
  rw [ofScientific_five_neg_one_eq_half]
  unfold Float.Model.unpack Float.Model.pack
  simp only [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical halfFin_canonical

private theorem half_canonical_target (A : Nat) (hA0 : 0 < A) (hA53 : A < 2^53) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent (A <<< (52 - A.log2)) ((A.log2 : Int) - 53))
      = (A.log2 : Int) - 53 := by
  have hlog := log2_shiftLeft_52' hA0 hA53
  unfold Format.targetExponent Float.Model.totalExponent
  rw [hlog]
  have hbias : Format.binary64.mantissaBits = 53 := by decide
  have hmin : Format.binary64.minExponent = -1074 := by decide
  rw [hbias, hmin]
  have harg : ((52 : Nat) : Int) + 1 + ((A.log2 : Int) - 53) -
      ((53 : Nat) : Int) = (A.log2 : Int) - 53 := by omega
  rw [harg]
  apply Int.max_eq_left
  have := Int.natCast_nonneg A.log2
  omega

theorem model_ofScientific_mul10plus5_neg1_eq (m : Nat)
    (hm50 : m < 2^50) :
    Float.Model.ofScientific (10 * m + 5) (-1) =
      Float.Model.pack (UnpackedFloat.finite .positive
        ((2 * m + 1) <<< (52 - (2 * m + 1).log2))
        (((2 * m + 1).log2 : Int) - 53)
        (Nat.shiftLeft_pos_iff.mpr (by omega : 0 < 2 * m + 1))) := by
  have hA0 : 0 < 2 * m + 1 := by omega
  have hA53 : 2 * m + 1 < 2^53 := by omega
  have hNpos : 0 < 10 * m + 5 := by omega
  have hNne : 10 * m + 5 ≠ 0 := Nat.ne_of_gt hNpos
  have hA_form : 10 * m + 5 = 5 * (2 * m + 1) := by omega
  have hNbounds := log2_five_mul_bounds hA0
  let L := (10 * m + 5).log2
  let La := (2 * m + 1).log2
  let k : Nat := 3 + La - L
  have hk_range : L = La + 2 ∨ L = La + 3 := by
    dsimp [L, La]
    rw [hA_form]
    omega
  have hL_le : L ≤ 53 := by
    have hlt : 10 * m + 5 < 2 ^ 54 := by omega
    have := (Nat.log2_lt (n := 10 * m + 5) hNne).mpr hlt
    dsimp [L]; omega
  have htarget_min : min ((0 : Int) - 0)
      (Format.targetExponent Format.binary64
        (Float.Model.totalExponent (10 * m + 5) 0 - Float.Model.totalExponent 10 0))
      = (L : Int) - 56 := by
    have ht10 : Float.Model.totalExponent 10 0 = (4 : Int) := rfl
    have htN : Float.Model.totalExponent (10 * m + 5) 0 = (L : Int) + 1 := rfl
    rw [htN, ht10, targetExponent_binary64', Int.max_def]
    have htot : (L : Int) + 1 - 4 = (L : Int) - 3 := by omega
    rw [htot]
    have hif : ¬ ((L : Int) - 3 - 53 ≤ -1074) := by
      have := Int.natCast_nonneg L; omega
    rw [if_neg hif]
    have harg : (L : Int) - 3 - 53 = (L : Int) - 56 := by omega
    rw [harg]
    apply Int.min_eq_right
    have : (0 : Int) ≤ (L : Int) := Int.natCast_nonneg _
    omega
  have hshift_nat : (0 - ((L : Int) - 56)).toNat = 56 - L := by
    have h : (0 : Int) - ((L : Int) - 56) = ((56 - L : Nat) : Int) := by
      have := Int.natCast_nonneg L; omega
    rw [h, Int.toNat_natCast]
  have hdivCore : divCore Format.binary64 (10 * m + 5) 0 10 0 =
      ((2 * m + 1) <<< (55 - L), (L : Int) - 56, .exact) := by
    unfold divCore
    dsimp only
    rw [htarget_min]
    rw [show (0 : Int) - 0 = 0 by rfl]
    rw [hshift_nat]
    have hquot : ((10 * m + 5) <<< (56 - L)) / 10 = (2 * m + 1) <<< (55 - L) := by
      rw [hA_form, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hsh : 5 * (2 * m + 1) * 2 ^ (56 - L) =
          10 * ((2 * m + 1) * 2 ^ (55 - L)) := by
        have hpow : 2 ^ (56 - L) = 2 * 2 ^ (55 - L) := by
          rw [show 56 - L = (55 - L) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        calc
          5 * (2 * m + 1) * (2 * 2 ^ (55 - L))
              = (5 * 2) * (2 * m + 1) * 2 ^ (55 - L) := by ac_rfl
          _ = 10 * ((2 * m + 1) * 2 ^ (55 - L)) := by
                rw [show (5:Nat)*2 = 10 by decide]; ac_rfl
      rw [hsh, Nat.mul_div_cancel_left _ (by decide : 0 < 10)]
    have hmod : ((10 * m + 5) <<< (56 - L)) % 10 = 0 := by
      rw [hA_form, Nat.shiftLeft_eq]
      have hsh : 5 * (2 * m + 1) * 2 ^ (56 - L) =
          10 * ((2 * m + 1) * 2 ^ (55 - L)) := by
        have hpow : 2 ^ (56 - L) = 2 * 2 ^ (55 - L) := by
          rw [show 56 - L = (55 - L) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        calc
          5 * (2 * m + 1) * (2 * 2 ^ (55 - L))
              = (5 * 2) * (2 * m + 1) * 2 ^ (55 - L) := by ac_rfl
          _ = 10 * ((2 * m + 1) * 2 ^ (55 - L)) := by
                rw [show (5:Nat)*2 = 10 by decide]; ac_rfl
      rw [hsh]
      exact Nat.mul_mod_right 10 _
    rw [hquot, hmod]
    simp [UnpackedFloat.accuracyOfFraction]
  have hMa_pos : 0 < (2 * m + 1) <<< (52 - (2 * m + 1).log2) :=
    Nat.shiftLeft_pos_iff.mpr hA0
  have hq_scale : (2 * m + 1) <<< (55 - L) =
      ((2 * m + 1) <<< (52 - La)) * 2 ^ k := by
    have hexp : 52 - La + k = 55 - L := by dsimp [k, L, La]; omega
    calc
      (2 * m + 1) <<< (55 - L) = (2 * m + 1) * 2 ^ (55 - L) := Nat.shiftLeft_eq _ _
      _ = (2 * m + 1) * 2 ^ (52 - La + k) := by rw [hexp]
      _ = (2 * m + 1) * (2 ^ (52 - La) * 2 ^ k) := by rw [Nat.pow_add]
      _ = ((2 * m + 1) * 2 ^ (52 - La)) * 2 ^ k := by rw [Nat.mul_assoc]
      _ = ((2 * m + 1) <<< (52 - La)) * 2 ^ k := by rw [Nat.shiftLeft_eq]
  have hE_scale : ((L : Int) - 56) = ((La : Int) - 53) - (k : Int) := by
    dsimp [k, L, La]; omega
  have hscale : UnpackedFloat.roundWithAccuracy Format.binary64 .positive
      ((2 * m + 1) <<< (55 - L)) ((L : Int) - 56) .exact =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) .exact := by
    rw [hq_scale, hE_scale]
    have hle : ((La : Int) - 53) ≤ Format.targetExponent Format.binary64
        (Float.Model.totalExponent ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53)) := by
      dsimp [La]
      rw [half_canonical_target (2 * m + 1) hA0 hA53]
      exact Int.le_refl _
    exact roundWithAccuracy_exact_scale' .positive
      ((2 * m + 1) <<< (52 - La)) k ((La : Int) - 53) hMa_pos hle
  have hroundCanon : UnpackedFloat.roundWithAccuracy Format.binary64 .positive
      ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) .exact =
      .finite .positive ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) hMa_pos := by
    exact Zjson.Python.FloatGlue.roundWithAccuracy_canonical .positive
      ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) hMa_pos
      (by dsimp [La]; rw [half_canonical_target (2 * m + 1) hA0 hA53])
  have hSci : UnpackedFloat.ofScientific Format.binary64 (10 * m + 5) (-1) =
      UnpackedFloat.div Format.binary64
        (.finite .positive (10 * m + 5) 0 hNpos)
        (.finite .positive 10 0 (by decide)) := by
    unfold UnpackedFloat.ofScientific
    rw [dif_neg (by omega : ¬ (10 * m + 5) = 0)]
    have hpowExp : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]; decide
    have hguard1 : ¬ ((-1 : Int) > 2 ^ Format.binary64.exponentBits) := by
      rw [hpowExp]; decide
    have hguard2 : ¬ ((-1 : Int) <
        -((2 : Int) ^ Format.binary64.exponentBits + (((10 * m + 5).log2 : Int)))) := by
      rw [hpowExp]
      have h0 : (0 : Int) ≤ (((10 * m + 5).log2 : Int)) := Int.natCast_nonneg _
      omega
    have hnonneg : ¬ ((0 : Int) ≤ (-1 : Int)) := by decide
    rw [if_neg hguard1, if_neg hguard2, if_neg hnonneg]
    have hexp : (-(-1 : Int)).toNat = 1 := by decide
    simp only [hexp, Nat.pow_one]
  have hDiv : UnpackedFloat.div Format.binary64
      (.finite .positive (10 * m + 5) 0 hNpos)
      (.finite .positive 10 0 (by decide)) =
      .finite .positive ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) hMa_pos := by
    unfold UnpackedFloat.div
    dsimp only
    have hd : divCore Format.binary64 (10 * m + 5) 0 10 0 =
        ((2 * m + 1) <<< (55 - L), (L : Int) - 56, .exact) := hdivCore
    rw [hd]
    exact hscale.trans hroundCanon
  have hfin : UnpackedFloat.ofScientific Format.binary64 (10 * m + 5) (-1) =
      .finite .positive ((2 * m + 1) <<< (52 - La)) ((La : Int) - 53) hMa_pos := by
    rw [hSci, hDiv]
  unfold Float.Model.ofScientific
  exact congrArg Float.Model.pack hfin

end FloatAlg

namespace FloatAlg

open Float.Model
open Float.Model.UnpackedFloat
open Float.Model.Format

private theorem unpacked_normalize_pos_eq_round (m : Nat) (hm : 0 < m) (e : Int) :
    UnpackedFloat.normalize Format.binary64 (m : Int) e .positive =
      UnpackedFloat.round Format.binary64 .positive m e := by
  unfold UnpackedFloat.normalize
  rw [show compare (m : Int) 0 = Ordering.gt from
    Int.compare_eq_gt.mpr (Int.natCast_pos.mpr hm)]
  rfl

private theorem unpacked_decreaseExponent_of_exp_le (m : Nat) (e T : Int)
    (h : e ≤ T) :
    UnpackedFloat.decreaseExponent m e T = (m, e) := by
  unfold UnpackedFloat.decreaseExponent
  have h0 : (e - T).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  rw [h0]
  simp

private theorem targetExponent_totalExponent_shifted (m : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) :
    Format.targetExponent Format.binary64
        (Float.Model.totalExponent (m <<< 52) (-53)) = (m.log2 : Int) - 53 := by
  have hshift : (m <<< 52).log2 = m.log2 + 52 := by
    exact log2_shiftLeft_eq' (a := m) (k := 52) (by omega)
  have htot : Float.Model.totalExponent (m <<< 52) (-53) = (m.log2 : Int) := by
    unfold Float.Model.totalExponent
    rw [hshift]
    simp only [Int.natCast_add]
    omega
  rw [htot, targetExponent_binary64']
  apply Int.max_eq_left
  have h0 := Int.natCast_nonneg m.log2
  omega

private theorem unpacked_round_two_mul_add_one_half (m : Nat) (hm50 : m < 2^50) :
    UnpackedFloat.round Format.binary64 .positive ((2 * m + 1) <<< 52) (-53) =
      UnpackedFloat.finite .positive
        ((2 * m + 1) <<< (52 - (2 * m + 1).log2))
        (((2 * m + 1).log2 : Int) - 53)
        (Nat.shiftLeft_pos_iff.mpr (by omega : 0 < 2 * m + 1)) := by
  have hA0 : 0 < 2 * m + 1 := by omega
  have hA53 : 2 * m + 1 < 2 ^ 53 := by omega
  have hAne : 2 * m + 1 ≠ 0 := by omega
  have hMpos : 0 < (2 * m + 1) <<< (52 - (2 * m + 1).log2) :=
    Nat.shiftLeft_pos_iff.mpr hA0
  have htot : Format.targetExponent Format.binary64
      (Float.Model.totalExponent ((2 * m + 1) <<< 52) (-53)) =
        ((2 * m + 1).log2 : Int) - 53 :=
    targetExponent_totalExponent_shifted (2 * m + 1) hA0 hA53
  have hle : (-53 : Int) ≤ ((2 * m + 1).log2 : Int) - 53 := by
    have := Int.natCast_nonneg (2 * m + 1).log2
    omega
  unfold UnpackedFloat.round
  dsimp only
  rw [htot]
  rw [unpacked_decreaseExponent_of_exp_le ((2 * m + 1) <<< 52) (-53)
      (((2 * m + 1).log2 : Int) - 53) hle]
  dsimp only
  have hMscale :
      ((2 * m + 1) <<< (52 - (2 * m + 1).log2)) * 2 ^ (2 * m + 1).log2 =
        (2 * m + 1) <<< 52 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
    have hL : (2 * m + 1).log2 ≤ 52 := by
      have := (Nat.log2_lt (n := 2 * m + 1) hAne).mpr hA53
      omega
    have hsum : 52 - (2 * m + 1).log2 + (2 * m + 1).log2 = 52 := by omega
    rw [hsum]
  have hEtarget : ((2 * m + 1).log2 : Int) - 53 ≤
      Format.targetExponent Format.binary64
        (Float.Model.totalExponent
          ((2 * m + 1) <<< (52 - (2 * m + 1).log2))
          (((2 * m + 1).log2 : Int) - 53)) := by
    rw [half_canonical_target (2 * m + 1) hA0 hA53]
    exact Int.le_refl _
  have hscale := roundWithAccuracy_exact_scale' .positive
    ((2 * m + 1) <<< (52 - (2 * m + 1).log2)) (2 * m + 1).log2
    (((2 * m + 1).log2 : Int) - 53) hMpos hEtarget
  have hEsub : (((2 * m + 1).log2 : Int) - 53) -
      (((2 * m + 1).log2 : Nat) : Int) = -53 := by omega
  rw [hMscale, hEsub] at hscale
  rw [hscale]
  exact Zjson.Python.FloatGlue.roundWithAccuracy_canonical .positive
    ((2 * m + 1) <<< (52 - (2 * m + 1).log2))
    (((2 * m + 1).log2 : Int) - 53) hMpos
    (by rw [half_canonical_target (2 * m + 1) hA0 hA53])

theorem model_add_ofNat_half_eq (m : Nat) (hm50 : m < 2^50) :
    Float.Model.add (Float.Model.ofNat m) (Float.Model.ofScientific 5 (-1)) =
      Float.Model.pack (UnpackedFloat.finite .positive
        ((2 * m + 1) <<< (52 - (2 * m + 1).log2))
        (((2 * m + 1).log2 : Int) - 53)
        (Nat.shiftLeft_pos_iff.mpr (by omega : 0 < 2 * m + 1))) := by
  have hA0 : 0 < 2 * m + 1 := by omega
  have hA53 : 2 * m + 1 < 2^53 := by omega
  by_cases hm0 : m = 0
  · subst m
    unfold Float.Model.add
    rw [model_ofNat_unpack_lt 0 (by decide),
      Zjson.Python.FloatGlue.ofNat_unpacked_zero, half_unpack]
    have hred : UnpackedFloat.add Format.binary64 (.zero .positive) halfFin = halfFin := by
      unfold halfFin
      rfl
    rw [hred]
    unfold halfFin
    rfl
  · have hm0pos : 0 < m := by omega
    have hm53 : m < 2^53 := by omega
    have hLm : m.log2 ≤ 49 := by
      have := (Nat.log2_lt (n := m) (Nat.ne_of_gt hm0pos)).mpr hm50
      omega
    obtain ⟨hMm_pos, hMm_form⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0pos hm53
    have hunpackM : (Float.Model.ofNat m).unpack =
        .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hMm_pos := by
      rw [model_ofNat_unpack_lt m hm53]
      exact hMm_form
    have hunpackH : (Float.Model.ofScientific 5 (-1)).unpack = halfFin := half_unpack
    unfold Float.Model.add
    rw [hunpackM, hunpackH]
    unfold halfFin
    unfold UnpackedFloat.add
    dsimp only
    let Lm := m.log2
    let Em : Int := (m.log2 : Int) - 52
    have hEm_ge : (-52 : Int) ≤ Em := by dsimp [Em]; have := Int.natCast_nonneg m.log2; omega
    have hmin : min Em (-53) = -53 := by
      dsimp [Em]
      apply Int.min_eq_right
      omega
    have hsh1 : (Em - (-53)).toNat = m.log2 + 1 := by
      dsimp [Em]
      have hval : ((m.log2 : Int) - 52) - (-53) = ((m.log2 + 1 : Nat) : Int) := by omega
      rw [hval, Int.toNat_natCast]
    have hsh2 : ((-53 : Int) - (-53)).toNat = 0 := by decide
    have hE1 : Em - ((m.log2 + 1 : Nat) : Int) = -53 := by
      dsimp [Em]; omega
    have hE2 : (-53 : Int) - ((0 : Nat) : Int) = -53 := by decide
    rw [hmin]
    unfold UnpackedFloat.decreaseExponent
    dsimp only
    rw [hsh1, hsh2]
    simp only [Nat.shiftLeft_zero, Int.sub_zero, Sign.apply]
    have hM1 : (m <<< (52 - m.log2)) <<< (m.log2 + 1) = m <<< 53 := by
      rw [shiftLeft_shiftLeft']
      rw [show 52 - m.log2 + (m.log2 + 1) = 53 by omega]
    rw [hM1]
    have hsum : (((m <<< 53 : Nat) : Int) + ((2^52 : Nat) : Int)) =
        (((2 * m + 1) <<< 52 : Nat) : Int) := by
      rw [← Int.natCast_add]
      have hsumNat : m <<< 53 + 2^52 = (2 * m + 1) <<< 52 := by
        simp only [Nat.shiftLeft_eq]
        calc
          m * 2 ^ 53 + 2 ^ 52 = m * (2 * 2 ^ 52) + 2 ^ 52 := by
            rw [show (2 : Nat) ^ 53 = 2 * 2 ^ 52 by decide]
          _ = (m * 2) * 2 ^ 52 + 2 ^ 52 := by rw [Nat.mul_assoc]
          _ = (m * 2 + 1) * 2 ^ 52 := by rw [Nat.add_mul, Nat.one_mul]
          _ = (2 * m + 1) * 2 ^ 52 := by rw [Nat.mul_comm m 2]
      rw [hsumNat]
    rw [hsum]
    have hsumPos : 0 < (2 * m + 1) <<< 52 :=
      Nat.shiftLeft_pos_iff.mpr (by omega : 0 < 2 * m + 1)
    have hnorm := unpacked_normalize_pos_eq_round ((2 * m + 1) <<< 52)
      hsumPos (-53)
    rw [hnorm]
    rw [unpacked_round_two_mul_add_one_half m hm50]

end FloatAlg

private theorem float_eq_of_toModel_eq {f g : Float}
    (h : f.toModel = g.toModel) : f = g := by
  cases f with
  | ofModel mf =>
      cases g with
      | ofModel mg =>
          change mf = mg at h
          exact congrArg Float.ofModel h

private theorem float_ofNat_toModel_eq_modelOfNat (m : Nat) (hm : m < 2^53) :
    (Float.ofNat m).toModel = Float.Model.ofNat m := by
  rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific m]
  unfold Float.Model.ofScientific Float.Model.ofNat
  congr 1
  exact (Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked m hm).symm

private theorem float_ofNat_eq_ofModel_modelOfNat (m : Nat) (hm : m < 2^53) :
    Float.ofNat m = Float.ofModel (Float.Model.ofNat m) := by
  apply float_eq_of_toModel_eq
  exact float_ofNat_toModel_eq_modelOfNat m hm

private theorem float_ofNat_eq_ofModel_ofScientific_zero (m : Nat) :
    Float.ofNat m = Float.ofModel (Float.Model.ofScientific m 0) := by
  apply float_eq_of_toModel_eq
  exact Zjson.Python.FloatGlue.ofNat_eq_ofScientific m

private theorem leanFloatOps_ofUInt64_ofNat_eq (m : Nat) (hm : m < 2^53) :
    leanFloatOps.ofUInt64 (UInt64.ofNat m) =
      Float.ofModel (Float.Model.ofNat m) := by
  apply float_eq_of_toModel_eq
  change (UInt64.toFloat (UInt64.ofNat m)).toModel = Float.Model.ofNat m
  have h := Zjson.Python.FloatGlue.toUInt64_toFloat_toModel_of_lt_two_pow53
    (m := m) hm
  simpa using h

set_option maxRecDepth 1000000 in
private theorem pow10_toModel_eq_ofNat (k : Nat) (hk : k < 23) :
    (pow10 k).toModel = Float.Model.ofNat (10 ^ k) := by
  have hlist : (List.range 23).all
      (fun j => decide ((pow10 j).toModel = Float.Model.ofNat (10 ^ j))) = true := by
    decide
  exact of_decide_eq_true
    (List.all_eq_true.mp hlist k (List.mem_range.mpr hk))

private theorem pow10_eq_ofModel_ofNat (k : Nat) (hk : k < 23) :
    pow10 k = Float.ofModel (Float.Model.ofNat (10 ^ k)) := by
  apply float_eq_of_toModel_eq
  exact pow10_toModel_eq_ofNat k hk

private theorem model_ofScientific_zero_eq (e : Int) :
    Float.Model.ofScientific 0 e = Float.Model.pack (.zero .positive) := by
  unfold Float.Model.ofScientific Float.Model.UnpackedFloat.ofScientific
  rw [dif_pos rfl]

private theorem model_ofNat_zero_unpack :
    (Float.Model.ofNat 0).unpack = .zero .positive := by
  have h0 : Float.Model.ofNat 0 = Float.Model.pack (.zero .positive) := by
    unfold Float.Model.ofNat
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
  rw [h0, Zjson.Python.FloatGlue.pack_zero_model]
  exact Zjson.Python.FloatGlue.unpack_zero_model

private theorem model_ofNat_zero_eq_ofScientific_zero (e : Int) :
    Float.Model.ofNat 0 = Float.Model.ofScientific 0 e := by
  have h0 : Float.Model.ofNat 0 = Float.Model.pack (.zero .positive) := by
    unfold Float.Model.ofNat
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
  rw [h0, model_ofScientific_zero_eq]

private theorem model_mul_zero_pow10_eq (k : Nat) (hk : k ≤ 22) :
    Float.Model.mul (Float.Model.ofNat 0) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.ofScientific 0 (Int.ofNat k) := by
  obtain ⟨hpos, hform⟩ := FloatAlg.model_ofNat_pow10_unpack k hk
  unfold Float.Model.mul
  rw [model_ofNat_zero_unpack, hform]
  change Float.Model.pack (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
    (Float.Model.UnpackedFloat.zero Float.Model.UnpackedFloat.Sign.positive)
    (Float.Model.UnpackedFloat.finite Float.Model.UnpackedFloat.Sign.positive
      (5 ^ k <<< (52 - (5 ^ k).log2))
      (((5 ^ k).log2 : Int) + (k : Int) - 52) hpos)) = _
  simp only [Float.Model.UnpackedFloat.mul]
  rw [model_ofScientific_zero_eq]
  rfl

private theorem model_div_zero_pow10_eq (k : Nat) (hk : k ≤ 22) :
    Float.Model.div (Float.Model.ofNat 0) (Float.Model.ofNat (10 ^ k)) =
      Float.Model.ofScientific 0 (-(Int.ofNat k)) := by
  obtain ⟨hpos, hform⟩ := FloatAlg.model_ofNat_pow10_unpack k hk
  unfold Float.Model.div
  rw [model_ofNat_zero_unpack, hform]
  change Float.Model.pack (Float.Model.UnpackedFloat.div Float.Model.Format.binary64
    (Float.Model.UnpackedFloat.zero Float.Model.UnpackedFloat.Sign.positive)
    (Float.Model.UnpackedFloat.finite Float.Model.UnpackedFloat.Sign.positive
      (5 ^ k <<< (52 - (5 ^ k).log2))
      (((5 ^ k).log2 : Int) + (k : Int) - 52) hpos)) = _
  simp only [Float.Model.UnpackedFloat.div]
  rw [model_ofScientific_zero_eq]
  rfl

private theorem float_mul_pow10_ofScientific (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk : k ≤ 22) :
    Float.mul (Float.ofNat m) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific m (Int.ofNat k)) := by
  apply float_eq_of_toModel_eq
  change Float.Model.mul (Float.ofNat m).toModel (pow10 k).toModel = _
  rw [float_ofNat_toModel_eq_modelOfNat m hm,
    pow10_toModel_eq_ofNat k (by omega)]
  exact FloatAlg.model_mul_pow10_eq_ofScientific m k hm0 hm hk

private theorem float_div_pow10_ofScientific (m k : Nat)
    (hm0 : 0 < m) (hm : m < 2^53) (hk1 : 1 ≤ k) (hk : k ≤ 22) :
    Float.div (Float.ofNat m) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific m (-(Int.ofNat k))) := by
  apply float_eq_of_toModel_eq
  change Float.Model.div (Float.ofNat m).toModel (pow10 k).toModel = _
  rw [float_ofNat_toModel_eq_modelOfNat m hm,
    pow10_toModel_eq_ofNat k (by omega)]
  exact FloatAlg.model_div_pow10_eq_ofScientific m k hm0 hm hk1 hk

private theorem float_mul_zero_pow10_eq (k : Nat) (hk : k ≤ 22) :
    Float.mul (Float.ofNat 0) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific 0 (Int.ofNat k)) := by
  apply float_eq_of_toModel_eq
  change Float.Model.mul (Float.ofNat 0).toModel (pow10 k).toModel = _
  rw [float_ofNat_toModel_eq_modelOfNat 0 (by decide),
    pow10_toModel_eq_ofNat k (by omega)]
  exact model_mul_zero_pow10_eq k hk

private theorem float_div_zero_pow10_eq (k : Nat) (hk : k ≤ 22) :
    Float.div (Float.ofNat 0) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific 0 (-(Int.ofNat k))) := by
  apply float_eq_of_toModel_eq
  change Float.Model.div (Float.ofNat 0).toModel (pow10 k).toModel = _
  rw [float_ofNat_toModel_eq_modelOfNat 0 (by decide),
    pow10_toModel_eq_ofNat k (by omega)]
  exact model_div_zero_pow10_eq k hk

/-- The source `Tiny.number` binary64 scaling (`v := mant`, then `v *= pow10[e]`
or `v /= pow10[-e]`) agrees with the exact `ofScientific` rounding model used
by `floatOfDecimalBytes` on the exact 15-digit domain. -/
theorem float_ofNat_pow10_scientific_eq (m : Nat) (e : Int)
    (hm : m < 2^53) (hlo : (-22 : Int) ≤ e) (hhi : e ≤ (22 : Int)) :
    (if e > 0 then
       some (Float.mul (Float.ofNat m) (pow10 e.toNat))
     else if e < 0 then
       some (Float.div (Float.ofNat m) (pow10 (-e).toNat))
     else some (Float.ofNat m)) =
      some (Float.ofModel (Float.Model.ofScientific m e)) := by
  by_cases hpos : e > 0
  · rw [if_pos hpos]
    have heto : (e.toNat : Int) = e := Int.toNat_of_nonneg (by omega)
    have hk22 : e.toNat ≤ 22 := Int.ofNat_le.mp (by omega)
    congr 1
    by_cases hm0 : m = 0
    · subst m
      rw [float_mul_zero_pow10_eq e.toNat hk22]
      exact congrArg (fun x : Int =>
        Float.ofModel (Float.Model.ofScientific 0 x)) heto
    · have hmp : 0 < m := Nat.pos_of_ne_zero hm0
      rw [float_mul_pow10_ofScientific m e.toNat hmp hm hk22]
      exact congrArg (fun x : Int =>
        Float.ofModel (Float.Model.ofScientific m x)) heto
  · rw [if_neg hpos]
    by_cases hneg : e < 0
    · rw [if_pos hneg]
      have hme : 0 ≤ -e := by omega
      have heto : ((-e).toNat : Int) = -e := Int.toNat_of_nonneg hme
      have hk1 : 1 ≤ (-e).toNat := Int.ofNat_le.mp (by omega)
      have hk22 : (-e).toNat ≤ 22 := Int.ofNat_le.mp (by omega)
      congr 1
      by_cases hm0 : m = 0
      · subst m
        rw [float_div_zero_pow10_eq (-e).toNat hk22]
        have heq : -((-e).toNat : Int) = e := by
          rw [heto]; omega
        exact congrArg (fun x : Int =>
          Float.ofModel (Float.Model.ofScientific 0 x)) heq
      · have hmp : 0 < m := Nat.pos_of_ne_zero hm0
        rw [float_div_pow10_ofScientific m (-e).toNat hmp hm hk1 hk22]
        have heq : -((-e).toNat : Int) = e := by
          rw [heto]; omega
        exact congrArg (fun x : Int =>
          Float.ofModel (Float.Model.ofScientific m x)) heq
    · rw [if_neg hneg]
      have he0 : e = 0 := by omega
      subst e
      exact congrArg some (float_ofNat_eq_ofModel_ofScientific_zero m)

private theorem float_ofNat_eq_ofModel_mul10_neg1 (m : Nat) (hm50 : m < 2^50) :
    Float.ofNat m = Float.ofModel (Float.Model.ofScientific (10 * m) (-1)) := by
  apply float_eq_of_toModel_eq
  rw [float_ofNat_toModel_eq_modelOfNat m (by omega)]
  by_cases hm0 : m = 0
  · subst m
    rw [model_ofNat_zero_eq_ofScientific_zero (-1)]
  · exact (FloatAlg.model_ofScientific_mul10_neg1_eq_ofNat m (by omega) hm50).symm

private theorem float_add_ofNat_half_eq (m : Nat) (hm50 : m < 2^50) :
    Float.add (Float.ofNat m) 0.5 =
      Float.ofModel (Float.Model.ofScientific (10 * m + 5) (-1)) := by
  apply float_eq_of_toModel_eq
  change Float.Model.add (Float.ofNat m).toModel (0.5 : Float).toModel = _
  rw [float_ofNat_toModel_eq_modelOfNat m (by omega),
    FloatAlg.half_toModel, ← FloatAlg.ofScientific_five_neg_one_eq_half]
  rw [FloatAlg.model_add_ofNat_half_eq m hm50,
    FloatAlg.model_ofScientific_mul10plus5_neg1_eq m hm50]

private theorem float_div_ofNat_ten_eq (N : Nat) (hN0 : 0 < N) (hN53 : N < 2^53) :
    Float.div (Float.ofNat N) 10.0 =
      Float.ofModel (Float.Model.ofScientific N (-1)) := by
  apply float_eq_of_toModel_eq
  change Float.Model.div (Float.ofNat N).toModel (10.0 : Float).toModel = _
  have hten : (10.0 : Float) = Float.ofNat 10 := by decide
  have htenModel : (10.0 : Float).toModel = Float.Model.ofNat (10 ^ 1) := by
    rw [hten, float_ofNat_toModel_eq_modelOfNat 10 (by decide)]
  rw [float_ofNat_toModel_eq_modelOfNat N hN53, htenModel]
  exact FloatAlg.model_div_pow10_eq_ofScientific N 1 hN0 hN53 (by decide) (by decide)

private theorem parserNumberDocSlice_digits_bounds (d : Bytes) {i j : Nat}
    (hstop : j ≤ d.size)
    (h : ∀ k, i ≤ k → k < j →
      ModelFused.isDigit (parserNumberByte d k) = true) :
    ∀ b ∈ parserNumberDocSlice d i j, 0x30 ≤ b ∧ b ≤ 0x39 := by
  intro b hb
  rw [parserNumberDocSlice_eq_map d hstop] at hb
  rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
  have hkr : k < j - i := List.mem_range.mp hk
  exact (parserNumberByte_isDigit_iff _).mp (h (i + k) (by omega) (by omega))

private theorem parserNumberDocSlice_head? (d : Bytes) {start stop : Nat}
    (hstart : start < stop) (hstop : stop ≤ d.size) :
    (parserNumberDocSlice d start stop).head? =
      some (parserNumberByte d start) := by
  rw [List.head?_eq_getElem?]
  rw [parserNumberDocSlice_eq_map d hstop]
  rw [List.getElem?_map]
  have hpos : 0 < stop - start := by omega
  have hidx : (List.range (stop - start))[0]? = some 0 := by
    rw [List.getElem?_range hpos]
  simp only [hidx, Option.map_some, Nat.add_zero]

private theorem parserNumberDocSlice_append_zero_of_no_zero (d : Bytes)
    {start stop : Nat} (hstop : stop ≤ d.size)
    (h : ∀ k, start ≤ k → k < stop → parserNumberByte d k ≠ 0) :
    cStringBytes (parserNumberDocSlice d start stop ++ [0]) =
      parserNumberDocSlice d start stop := by
  apply cStringBytes_append_zero_of_no_zero
  intro b hb
  rw [parserNumberDocSlice_eq_map d hstop] at hb
  rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
  have hkr : k < stop - start := List.mem_range.mp hk
  exact h (start + k) (by omega) (by omega)

private theorem decimalDigitsValueAux_scale (acc : Nat) (ds : List UInt8) :
    decimalDigitsValueAux acc ds =
      acc * 10 ^ ds.length + decimalDigitsValue ds := by
  rw [decimalDigitsValueAux_eq_foldl]
  have h1 := decimalDigits_foldl_scale ds acc
  have h2 : ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 =
      decimalDigitsValue ds := by
    rw [decimalDigitsValue_eq_foldl]
  rw [h1, h2]

private theorem decimalDigitsValue_lt_pow10 (ds : List UInt8)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    decimalDigitsValue ds < 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons b rest ih =>
      have hb := hdig b (by simp)
      have hrest : ∀ x ∈ rest, 0x30 ≤ x ∧ x ≤ 0x39 := by
        intro x hx; exact hdig x (by simp [hx])
      have ih' := ih hrest
      have hbval : b.toNat - 0x30 ≤ 9 := by
        have hupper : b.toNat ≤ 57 := by
          have := UInt8.le_iff_toNat_le.mp hb.2
          simpa using this
        omega
      have hdecomp : decimalDigitsValue (b :: rest) =
          (b.toNat - 0x30) * 10 ^ rest.length + decimalDigitsValue rest := by
        have h1 : decimalDigitsValue (b :: rest) =
            decimalDigitsValueAux (b.toNat - 0x30) rest := by
          rw [decimalDigitsValue_eq_foldl, decimalDigitsValueAux_eq_foldl,
            List.foldl_cons]
          simp only [Nat.zero_mul, Nat.zero_add]
        rw [h1, decimalDigitsValueAux_scale]
      rw [hdecomp, List.length_cons, Nat.pow_succ]
      have hPpos : 0 < 10 ^ rest.length := Nat.pow_pos (by decide)
      calc
        (b.toNat - 0x30) * 10 ^ rest.length + decimalDigitsValue rest
            ≤ 9 * 10 ^ rest.length + decimalDigitsValue rest :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hbval) _
        _ < 9 * 10 ^ rest.length + 10 ^ rest.length :=
              Nat.add_lt_add_left ih' _
        _ = (9 + 1) * 10 ^ rest.length := by rw [Nat.add_mul, Nat.one_mul]
        _ = 10 * 10 ^ rest.length := by
              rw [show (9 + 1 : Nat) = 10 by decide]
        _ = 10 ^ rest.length * 10 := Nat.mul_comm _ _

private theorem decimalDigitsValue_ge_pow10_of_first (b : UInt8) (rest : List UInt8)
    (hdig : ∀ x ∈ b :: rest, 0x30 ≤ x ∧ x ≤ 0x39)
    (hfirst : 1 ≤ b.toNat - 0x30) :
    10 ^ rest.length ≤ decimalDigitsValue (b :: rest) := by
  have hdecomp : decimalDigitsValue (b :: rest) =
      (b.toNat - 0x30) * 10 ^ rest.length + decimalDigitsValue rest := by
    have h1 : decimalDigitsValue (b :: rest) =
        decimalDigitsValueAux (b.toNat - 0x30) rest := by
      rw [decimalDigitsValue_eq_foldl, decimalDigitsValueAux_eq_foldl,
        List.foldl_cons]
      simp only [Nat.zero_mul, Nat.zero_add]
    rw [h1, decimalDigitsValueAux_scale]
  rw [hdecomp]
  have hPpos : 0 < 10 ^ rest.length := Nat.pow_pos (by decide)
  calc
    10 ^ rest.length = 1 * 10 ^ rest.length := (Nat.one_mul _).symm
    _ ≤ (b.toNat - 0x30) * 10 ^ rest.length :=
        Nat.mul_le_mul_right _ hfirst
    _ ≤ (b.toNat - 0x30) * 10 ^ rest.length +
          decimalDigitsValue rest := Nat.le_add_right _ _

private theorem takeDigitsAux_append_digits (ds rest : List UInt8)
    (acc count : Nat)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39)
    (hrest : ∀ b, rest.head? = some b → ¬ (0x30 ≤ b ∧ b ≤ 0x39)) :
    takeDigitsAux acc count (ds ++ rest) =
      (acc * 10 ^ ds.length + decimalDigitsValue ds, count + ds.length, rest) := by
  induction ds generalizing acc count with
  | nil =>
      simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.mul_one,
        Nat.add_zero]
      have hzero : decimalDigitsValue ([] : List UInt8) = 0 := rfl
      rw [hzero]
      cases rest with
      | nil => rfl
      | cons b t =>
          have hb : ¬ (0x30 ≤ b ∧ b ≤ 0x39) := hrest b rfl
          unfold takeDigitsAux
          rw [if_neg hb]
          rfl
  | cons b t ih =>
      have hb : 0x30 ≤ b ∧ b ≤ 0x39 := hdig b (by simp)
      simp only [List.cons_append, List.length_cons, takeDigitsAux]
      rw [if_pos hb]
      have ht := ih (acc * 10 + (b.toNat - 0x30)) (count + 1)
        (fun x hx => hdig x (by simp [hx]))
      rw [ht]
      have hval : decimalDigitsValue (b :: t) =
          (b.toNat - 0x30) * 10 ^ t.length + decimalDigitsValue t := by
        have h1 : decimalDigitsValue (b :: t) =
            decimalDigitsValueAux (b.toNat - 0x30) t := by
          rw [decimalDigitsValue_eq_foldl, decimalDigitsValueAux_eq_foldl,
            List.foldl_cons]
          simp only [Nat.zero_mul, Nat.zero_add]
        rw [h1, decimalDigitsValueAux_scale]
      rw [hval, Nat.pow_succ]
      apply Prod.ext
      · exact scalar_arith acc (b.toNat - 0x30) (10 ^ t.length)
          (decimalDigitsValue t)
      · apply Prod.ext
        · rw [Nat.add_assoc, Nat.add_comm 1 t.length]
        · rfl

private theorem takeDigits_append_digits (ds rest : List UInt8)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39)
    (hrest : ∀ b, rest.head? = some b → ¬ (0x30 ≤ b ∧ b ≤ 0x39)) :
    takeDigits (ds ++ rest) = (decimalDigitsValue ds, ds.length, rest) := by
  unfold takeDigits
  have h := takeDigitsAux_append_digits ds rest 0 0 hdig hrest
  simpa using h

private theorem takeDigits_docSlice_prefix (d : Bytes) {i j stop : Nat}
    (hij : i ≤ j) (hjstop : j ≤ stop) (hstop : stop ≤ d.size)
    (hdig : ∀ k, i ≤ k → k < j →
      ModelFused.isDigit (parserNumberByte d k) = true)
    (hstopdig : j < stop →
      ModelFused.isDigit (parserNumberByte d j) = false) :
    takeDigits (parserNumberDocSlice d i stop) =
      (decimalDigitsValue (parserNumberDocSlice d i j), j - i,
        parserNumberDocSlice d j stop) := by
  rw [parserNumberDocSlice_append d hij hjstop]
  have h := takeDigits_append_digits (parserNumberDocSlice d i j)
    (parserNumberDocSlice d j stop)
    (parserNumberDocSlice_digits_bounds d (by omega) hdig)
    (by
      intro b hb
      by_cases hlt : j < stop
      · have hhead := parserNumberDocSlice_head? d hlt hstop
        rw [hhead] at hb
        injection hb with hbeq
        subst b
        intro hbounds
        have htrue : ModelFused.isDigit (parserNumberByte d j) = true :=
          (parserNumberByte_isDigit_iff _).mpr hbounds
        rw [hstopdig hlt] at htrue
        cases htrue
      · have hempty : parserNumberDocSlice d j stop = [] := by
          unfold parserNumberDocSlice
          have hzero : stop - j = 0 := by omega
          simp [hzero]
        rw [hempty] at hb
        simp at hb)
  rw [h]
  rw [parserNumberDocSlice_length_eq d (by omega)]

private theorem parseDecimalExponent_digits (ds : List UInt8)
    (hne : ds ≠ []) (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    parseDecimalExponent ds = some (Int.ofNat (decimalDigitsValue ds)) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d rest =>
      have hd := hdig d (by simp)
      have hdne : d ≠ 0x2D := by
        intro h; rw [h] at hd; exact absurd hd.1 (by decide)
      have hdplus : d ≠ 0x2B := by
        intro h; rw [h] at hd; exact absurd hd.1 (by decide)
      have htake : takeDigits (d :: rest) =
          (decimalDigitsValue (d :: rest), (d :: rest).length, []) := by
        have h := takeDigits_append_digits (d :: rest) []
          (by intro b hb; exact hdig b hb)
          (by intro b hb; simp at hb)
        simpa using h
      have hlen : (d :: rest).length ≠ 0 := by simp
      unfold parseDecimalExponent
      simp [hdne, hdplus, htake, hlen]

private theorem parseDecimalExponent_plus (ds : List UInt8)
    (hne : ds ≠ []) (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    parseDecimalExponent (0x2B :: ds) =
      some (Int.ofNat (decimalDigitsValue ds)) := by
  have htake : takeDigits ds =
      (decimalDigitsValue ds, ds.length, []) := by
    have h := takeDigits_append_digits ds []
      (by intro b hb; exact hdig b hb)
      (by intro b hb; simp at hb)
    simpa using h
  have hlen : ds.length ≠ 0 := by cases ds <;> simp_all
  unfold parseDecimalExponent
  simp [htake, hlen]

private theorem parseDecimalExponent_minus (ds : List UInt8)
    (hne : ds ≠ []) (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    parseDecimalExponent (0x2D :: ds) =
      some (-Int.ofNat (decimalDigitsValue ds)) := by
  have htake : takeDigits ds =
      (decimalDigitsValue ds, ds.length, []) := by
    have h := takeDigits_append_digits ds []
      (by intro b hb; exact hdig b hb)
      (by intro b hb; simp at hb)
    simpa using h
  have hlen : ds.length ≠ 0 := by cases ds <;> simp_all
  unfold parseDecimalExponent
  simp [htake, hlen]

private theorem digit_ne_zero {b : UInt8} (h : 0x30 ≤ b ∧ b ≤ 0x39) : b ≠ 0 := by
  intro hb
  rw [hb] at h
  exact absurd h.1 (by decide)

private theorem digits_ne_zero (l : List UInt8)
    (h : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39) :
    ∀ b ∈ l, b ≠ 0 := by
  intro b hb
  exact digit_ne_zero (h b hb)

private def nfSignList (neg : Bool) : List UInt8 :=
  if neg then [0x2D] else []

private def nfFracPart (hasDot : Bool) (fracD : List UInt8) : List UInt8 :=
  if hasDot then 0x2E :: fracD else []

private def nfExpSignList (esign : Option UInt8) : List UInt8 :=
  match esign with
  | none => []
  | some c => [c]

private def nfExpPart (hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (expD : List UInt8) : List UInt8 :=
  if hasExp then eChar :: (nfExpSignList esign ++ expD) else []

private def nfRest (hasDot hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8) : List UInt8 :=
  intD ++ nfFracPart hasDot fracD ++ nfExpPart hasExp eChar esign expD

private def nfLex (neg hasDot hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8) : List UInt8 :=
  nfSignList neg ++ intD ++ nfFracPart hasDot fracD ++
    nfExpPart hasExp eChar esign expD

private def nfExpVal (hasExp : Bool) (esign : Option UInt8) (expD : List UInt8) : Int :=
  if hasExp then
    (match esign with
     | some 0x2D => (-1 : Int)
     | _ => 1) * Int.ofNat (decimalDigitsValue expD)
  else 0

private def nfMant (intD fracD : List UInt8) : Nat :=
  decimalDigitsValue intD * 10 ^ fracD.length + decimalDigitsValue fracD

private def nfE10 (hasExp : Bool) (esign : Option UInt8)
    (expD fracD : List UInt8) : Int :=
  nfExpVal hasExp esign expD - Int.ofNat fracD.length

private theorem nfSignList_nonzero (neg : Bool) :
    ∀ b ∈ nfSignList neg, b ≠ 0 := by
  cases neg with
  | false => intro b hb; simp [nfSignList] at hb
  | true => intro b hb; simp [nfSignList] at hb; subst b; decide

private theorem nfExpSignList_nonzero (esign : Option UInt8)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D) :
    ∀ b ∈ nfExpSignList esign, b ≠ 0 := by
  intro b hb
  unfold nfExpSignList at hb
  rcases hesign with h | h | h
  · rw [h] at hb; simp at hb
  · rw [h] at hb; simp at hb; subst b; decide
  · rw [h] at hb; simp at hb; subst b; decide

private theorem nfFracPart_nonzero (hasDot : Bool) (fracD : List UInt8)
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) :
    ∀ b ∈ nfFracPart hasDot fracD, b ≠ 0 := by
  intro b hb
  unfold nfFracPart at hb
  by_cases hdot : hasDot = true
  · rw [if_pos hdot] at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · decide
    · exact digits_ne_zero fracD hfrac_dig b hmem
  · have hdotf : hasDot = false := by cases hasDot <;> simp_all
    simp [hdotf] at hb

private theorem nfExpPart_nonzero (hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (expD : List UInt8)
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D) :
    ∀ b ∈ nfExpPart hasExp eChar esign expD, b ≠ 0 := by
  intro b hb
  unfold nfExpPart at hb
  by_cases hexp : hasExp = true
  · rw [if_pos hexp] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · have hc := heChar hexp
      rcases hc with h | h <;> rw [h] <;> decide
    rcases List.mem_append.mp hb with hsign | hdig
    · exact nfExpSignList_nonzero esign hesign b hsign
    · exact digits_ne_zero expD hexp_dig b hdig
  · have hexpf : hasExp = false := by cases hasExp <;> simp_all
    simp [hexpf] at hb

private theorem nfExpPart_nondigit_head (hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (expD : List UInt8)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45) :
    ∀ b, (nfExpPart hasExp eChar esign expD).head? = some b →
      ¬ (0x30 ≤ b ∧ b ≤ 0x39) := by
  intro b hb
  unfold nfExpPart at hb
  by_cases hexp : hasExp = true
  · rw [if_pos hexp] at hb
    simp only [List.head?_cons] at hb
    injection hb with hb
    subst b
    have hc := heChar hexp
    rcases hc with h | h <;> rw [h] <;> decide
  · have hexpf : hasExp = false := by cases hasExp <;> simp_all
    simp [hexpf] at hb

private theorem nfFracExp_nondigit_head (hasDot hasExp : Bool)
    (fracD expD : List UInt8) (eChar : UInt8) (esign : Option UInt8)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45) :
    ∀ b, (nfFracPart hasDot fracD ++
      nfExpPart hasExp eChar esign expD).head? = some b →
      ¬ (0x30 ≤ b ∧ b ≤ 0x39) := by
  intro b hb
  unfold nfFracPart nfExpPart at hb
  by_cases hdot : hasDot = true
  · rw [if_pos hdot] at hb
    simp only [List.cons_append, List.head?_cons] at hb
    injection hb with hb
    subst b
    decide
  · have hdotf : hasDot = false := by cases hasDot <;> simp_all
    simp only [hdotf, Bool.false_eq_true, if_false, List.nil_append] at hb
    exact nfExpPart_nondigit_head hasExp eChar esign expD heChar b hb

private theorem parseDecimalFloatList_expPart (hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (expD : List UInt8)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ [])
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) :
    (match nfExpPart hasExp eChar esign expD with
     | [] => some 0
     | 0x65 :: r => parseDecimalExponent r
     | 0x45 :: r => parseDecimalExponent r
     | _ => none) = some (nfExpVal hasExp esign expD) := by
  unfold nfExpPart nfExpVal
  by_cases hexp : hasExp = true
  · rw [if_pos hexp]
    have hc := heChar hexp
    have hne := hexp_ne hexp
    have hdig := parseDecimalExponent_digits expD hne hexp_dig
    have hplus := parseDecimalExponent_plus expD hne hexp_dig
    have hminus := parseDecimalExponent_minus expD hne hexp_dig
    rcases hc with h65 | h45
    · rw [h65]
      rcases hesign with hs | hs | hs
      · rw [hs]; simp [nfExpSignList, hdig, hexp]
      · rw [hs]; simp [nfExpSignList, hplus, hexp]
      · rw [hs]; simp [nfExpSignList, hminus, hexp]
    · rw [h45]
      rcases hesign with hs | hs | hs
      · rw [hs]; simp [nfExpSignList, hdig, hexp]
      · rw [hs]; simp [nfExpSignList, hplus, hexp]
      · rw [hs]; simp [nfExpSignList, hminus, hexp]
  · have hexpf : hasExp = false := by cases hasExp <;> simp_all
    rw [hexpf]
    simp

private theorem nfExpPart_head_ne_dot (hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (expD : List UInt8)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45) :
    ∀ b t, nfExpPart hasExp eChar esign expD = b :: t → b ≠ 0x2E := by
  intro b t hpart hEq
  subst b
  unfold nfExpPart at hpart
  by_cases hexp : hasExp = true
  · rw [if_pos hexp] at hpart
    injection hpart with hhead _
    have hc := heChar hexp
    rcases hc with h | h <;> rw [h] at hhead <;> cases hhead
  · have hexpf : hasExp = false := by cases hasExp <;> simp_all
    simp [hexpf] at hpart

private theorem literal_append_eq (a b : List UInt8) :
    ByteString.literal (a ++ b) =
      ByteString.literal a ++ ByteString.literal b := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_literal, ByteString.toList_append,
    ByteString.toList_literal, ByteString.toList_literal]

private theorem digits0_literal_of_digit_list (l : List UInt8)
    (hdig : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39) :
    Digits0 (ByteString.literal l) := by
  induction l with
  | nil => exact Digits0.nil
  | cons b rest ih =>
      have hb : IsDigitB b = true := by
        have hd := (parserNumberByte_isDigit_iff b).mpr (hdig b (by simp))
        rwa [isDigit_eq_IsDigitB] at hd
      have hrest : ∀ x ∈ rest, 0x30 ≤ x ∧ x ≤ 0x39 := by
        intro x hx; exact hdig x (by simp [hx])
      rw [ByteString.literal_cons]
      exact Digits0.more hb (ih hrest)

private theorem digits_literal_of_digit_list (l : List UInt8)
    (hne : l ≠ [])
    (hdig : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39) :
    Digits (ByteString.literal l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b rest =>
      have hb : IsDigitB b = true := by
        have hd := (parserNumberByte_isDigit_iff b).mpr (hdig b (by simp))
        rwa [isDigit_eq_IsDigitB] at hd
      have hrest : ∀ x ∈ rest, 0x30 ≤ x ∧ x ≤ 0x39 := by
        intro x hx; exact hdig x (by simp [hx])
      rw [ByteString.literal_cons]
      cases rest with
      | nil => exact Digits.one hb
      | cons c cs =>
          have hne' : ByteString.literal (c :: cs) ≠ ByteString.empty := by
            intro h
            have := congrArg (fun bs : ByteString => bs.toList) h
            simp only [ByteString.toList_literal, ByteString.toList_empty] at this
            simp at this
          exact Digits.more hb
            (digits0_to_digits (digits0_literal_of_digit_list (c :: cs) hrest) hne')

private theorem intPart_literal_of_digit_list (l : List UInt8)
    (hne : l ≠ [])
    (hdig : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39)
    (hzero : l.head? = some 0x30 → l.length = 1) :
    IntPart (ByteString.literal l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b rest =>
      have hb := hdig b (by simp)
      by_cases hb0 : b = 0x30
      · subst b
        have hlen := hzero (by simp)
        cases rest with
        | nil =>
            rw [ByteString.literal_cons]
            exact IntPart.zero
        | cons c cs => simp at hlen
      · have hb1 : (0x31 : UInt8) ≤ b := by
          by_cases hb1' : (0x31 : UInt8) ≤ b
          · exact hb1'
          · exfalso
            have hle30 : b ≤ 0x30 := by
              rw [UInt8.le_iff_toNat_le]
              have h31 : ¬ ((49 : Nat) ≤ b.toNat) := by
                intro h
                apply hb1'
                rw [UInt8.le_iff_toNat_le]
                simpa using h
              simp only [UInt8.toNat_ofNat]
              omega
            apply hb0
            apply UInt8.toNat_inj.mp
            have hge48 : 48 ≤ b.toNat := by
              have := UInt8.le_iff_toNat_le.mp hb.1
              simpa using this
            have hle48 : b.toNat ≤ 48 := by
              have := UInt8.le_iff_toNat_le.mp hle30
              simpa using this
            simp only [UInt8.toNat_ofNat]
            omega
        have hrest : ∀ x ∈ rest, 0x30 ≤ x ∧ x ≤ 0x39 := by
          intro x hx; exact hdig x (by simp [hx])
        rw [ByteString.literal_cons]
        exact IntPart.lead hb1 hb.2
          (digits0_literal_of_digit_list rest hrest)

private theorem expPart_literal_nfExpPart (hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (expD : List UInt8)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ [])
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) :
    hasExp = true →
      ExpPart (ByteString.literal (nfExpPart hasExp eChar esign expD)) := by
  intro htrue
  have hc := heChar htrue
  have hdig := digits_literal_of_digit_list expD (hexp_ne htrue) hexp_dig
  have hsign :
      ByteString.literal (nfExpSignList esign) = ByteString.empty ∨
        ByteString.literal (nfExpSignList esign) =
          (0x2B +: ByteString.empty) ∨
        ByteString.literal (nfExpSignList esign) =
          (0x2D +: ByteString.empty) := by
    rcases hesign with h | h | h
    · left; simp only [nfExpSignList, h]; rfl
    · right; left; simp only [nfExpSignList, h]; rw [ByteString.literal_cons]; rfl
    · right; right; simp only [nfExpSignList, h]; rw [ByteString.literal_cons]; rfl
  have hshape :
      ByteString.literal (nfExpPart hasExp eChar esign expD) =
        eChar +: (ByteString.literal (nfExpSignList esign) ++
          ByteString.literal expD) := by
    unfold nfExpPart
    rw [if_pos htrue, ByteString.literal_cons, literal_append_eq]
  rw [hshape]
  exact ExpPart.mk hc hsign hdig

private theorem numBody_literal_nfRest (hasDot hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (intD fracD expD : List UInt8)
    (hint : IntPart (ByteString.literal intD))
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_ne : hasDot = true → fracD ≠ [])
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ [])
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) :
    NumBody (ByteString.literal
      (nfRest hasDot hasExp eChar esign intD fracD expD)) := by
  cases hasDot with
  | false =>
      cases hasExp with
      | false =>
          have hrest : nfRest false false eChar esign intD fracD expD =
              intD := by simp [nfRest, nfFracPart, nfExpPart]
          rw [hrest]
          exact NumBody.plain hint
      | true =>
          have hexp := expPart_literal_nfExpPart true eChar esign expD
            heChar hesign hexp_ne hexp_dig rfl
          have hrest : nfRest false true eChar esign intD fracD expD =
              intD ++ nfExpPart true eChar esign expD := by
            simp [nfRest, nfFracPart]
          rw [hrest, literal_append_eq]
          exact NumBody.exp hint hexp
  | true =>
      have hfracDne := hfrac_ne rfl
      have hfrac := digits_literal_of_digit_list fracD hfracDne hfrac_dig
      cases hasExp with
      | false =>
          have hrest : nfRest true false eChar esign intD fracD expD =
              intD ++ 0x2E :: fracD := by
            simp [nfRest, nfFracPart, nfExpPart]
          rw [hrest, literal_append_eq, ByteString.literal_cons]
          exact NumBody.frac hint hfrac
      | true =>
          have hexp := expPart_literal_nfExpPart true eChar esign expD
            heChar hesign hexp_ne hexp_dig rfl
          have hrest : nfRest true true eChar esign intD fracD expD =
              (intD ++ 0x2E :: fracD) ++ nfExpPart true eChar esign expD := by
            simp [nfRest, nfFracPart]
          rw [hrest, literal_append_eq, literal_append_eq,
            ByteString.literal_cons]
          exact NumBody.fracExp hint hfrac hexp

private theorem rfcNumber_literal_nfLex (neg hasDot hasExp : Bool)
    (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8)
    (hint : IntPart (ByteString.literal intD))
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_ne : hasDot = true → fracD ≠ [])
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ [])
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) :
    RfcNumber (ByteString.literal
      (nfLex neg hasDot hasExp eChar esign intD fracD expD)) := by
  have hbody := numBody_literal_nfRest hasDot hasExp eChar esign intD fracD
    expD hint hfrac_dig hfrac_ne heChar hesign hexp_ne hexp_dig
  cases neg with
  | false =>
      have hlex : ByteString.literal
          (nfLex false hasDot hasExp eChar esign intD fracD expD) =
          ByteString.literal (nfRest hasDot hasExp eChar esign intD fracD expD) := by
        simp [nfLex, nfSignList, nfRest]
      rw [hlex]
      exact RfcNumber.pos hbody
  | true =>
      have hlex : ByteString.literal
          (nfLex true hasDot hasExp eChar esign intD fracD expD) =
          0x2D +: ByteString.literal
            (nfRest hasDot hasExp eChar esign intD fracD expD) := by
        rw [show nfLex true hasDot hasExp eChar esign intD fracD expD =
            0x2D :: (intD ++ nfFracPart hasDot fracD ++
              nfExpPart hasExp eChar esign expD) by
              simp [nfLex, nfSignList]]
        rw [ByteString.literal_cons]
        congr 1
      rw [hlex]
      exact RfcNumber.neg hbody

private theorem parseDecimalExponent_nfSign (esign : Option UInt8)
    (expD : List UInt8)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hne : expD ≠ [])
    (hdig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) :
    parseDecimalExponent (nfExpSignList esign ++ expD) =
      some (nfExpVal true esign expD) := by
  rcases hesign with h | h | h
  · subst h
    simp only [nfExpSignList, List.nil_append]
    rw [parseDecimalExponent_digits expD hne hdig]
    simp [nfExpVal]
  · subst h
    simp only [nfExpSignList, List.singleton_append]
    rw [parseDecimalExponent_plus expD hne hdig]
    simp [nfExpVal]
  · subst h
    simp only [nfExpSignList, List.singleton_append]
    rw [parseDecimalExponent_minus expD hne hdig]
    simp [nfExpVal]

private theorem decimalDigitsValue_nil :
    decimalDigitsValue ([] : List UInt8) = 0 := rfl

private theorem leanFloat_ofUInt64_ofNat_eq (m : Nat) (hm : m < 2^53) :
    leanFloatOps.ofUInt64 (UInt64.ofNat m) = Float.ofNat m := by
  rw [leanFloatOps_ofUInt64_ofNat_eq m hm,
    ← float_ofNat_eq_ofModel_modelOfNat m hm]

private theorem leanFloat_ofUInt64_scientific_zero_eq (m : Nat) (hm : m < 2^53) :
    leanFloatOps.ofUInt64 (UInt64.ofNat m) =
      Float.ofModel (Float.Model.ofScientific m 0) := by
  rw [leanFloatOps_ofUInt64_ofNat_eq m hm]
  have h1 := Zjson.Python.FloatGlue.ofNat_eq_ofScientific m
  have h2 := float_ofNat_toModel_eq_modelOfNat m hm
  have hmodeq : Float.Model.ofNat m = Float.Model.ofScientific m 0 :=
    h2.symm.trans h1
  rw [hmodeq]

private theorem float_mul_pow10_lean_eq (m k : Nat) (hm : m < 2^53)
    (hk : k ≤ 22) :
    Float.mul (leanFloatOps.ofUInt64 (UInt64.ofNat m)) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific m (Int.ofNat k)) := by
  by_cases hm0 : m = 0
  · subst m
    rw [leanFloat_ofUInt64_ofNat_eq 0 (by decide)]
    exact float_mul_zero_pow10_eq k hk
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [leanFloat_ofUInt64_ofNat_eq m hm]
    exact float_mul_pow10_ofScientific m k hpos hm hk

private theorem float_div_pow10_lean_eq (m k : Nat) (hm : m < 2^53)
    (hk1 : 1 ≤ k) (hk : k ≤ 22) :
    Float.div (leanFloatOps.ofUInt64 (UInt64.ofNat m)) (pow10 k) =
      Float.ofModel (Float.Model.ofScientific m (-(Int.ofNat k))) := by
  by_cases hm0 : m = 0
  · subst m
    rw [leanFloat_ofUInt64_ofNat_eq 0 (by decide)]
    exact float_div_zero_pow10_eq k hk
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [leanFloat_ofUInt64_ofNat_eq m hm]
    exact float_div_pow10_ofScientific m k hpos hm hk1 hk

private theorem leanFloatOps_scientific_eq (m : Nat) (e : Int)
    (hm : m < 2^53) (hlo : -22 ≤ e) (hhi : e ≤ 22) :
    (if e > 0 then
       Float.mul (leanFloatOps.ofUInt64 (UInt64.ofNat m)) (pow10 e.toNat)
     else if e < 0 then
       Float.div (leanFloatOps.ofUInt64 (UInt64.ofNat m)) (pow10 (-e).toNat)
     else leanFloatOps.ofUInt64 (UInt64.ofNat m)) =
    Float.ofModel (Float.Model.ofScientific m e) := by
  by_cases hpos : e > 0
  · rw [if_pos hpos]
    have hnneg : 0 ≤ e := by omega
    have heto : (e.toNat : Int) = e := Int.toNat_of_nonneg hnneg
    have hk22 : e.toNat ≤ 22 := by
      have : (e.toNat : Int) ≤ 22 := by omega
      exact Int.ofNat_le.mp this
    rw [float_mul_pow10_lean_eq m e.toNat hm hk22]
    exact congrArg (fun x : Int =>
      Float.ofModel (Float.Model.ofScientific m x)) heto
  · rw [if_neg hpos]
    by_cases hneg : e < 0
    · rw [if_pos hneg]
      have hme : 0 ≤ -e := by omega
      have heto : ((-e).toNat : Int) = -e := Int.toNat_of_nonneg hme
      have hk1 : 1 ≤ (-e).toNat := by
        have : (1 : Int) ≤ (-e).toNat := by omega
        exact Int.ofNat_le.mp this
      have hk22 : (-e).toNat ≤ 22 := by
        have : ((-e).toNat : Int) ≤ 22 := by omega
        exact Int.ofNat_le.mp this
      rw [float_div_pow10_lean_eq m (-e).toNat hm hk1 hk22]
      have heq : -(Int.ofNat (-e).toNat) = e := by
        have h' : Int.ofNat (-e).toNat = -e := heto
        rw [h']
        omega
      exact congrArg (fun x : Int =>
        Float.ofModel (Float.Model.ofScientific m x)) heq
    · rw [if_neg hneg]
      have he0 : e = 0 := by omega
      subst e
      exact leanFloat_ofUInt64_scientific_zero_eq m hm

private theorem fastFloat_single_lean_eq (mant dg0 : Nat)
    (hm50 : mant < 2^50) (hdg09 : dg0 ≤ 9)
    (hmNpos : dg0 ≠ 0 → dg0 ≠ 5 → 0 < mant * 10 + dg0)
    (hmN53 : dg0 ≠ 0 → dg0 ≠ 5 → mant * 10 + dg0 < 2^53) :
    (let v0 := leanFloatOps.ofUInt64 (UInt64.ofNat mant)
     if dg0 = 0 then v0
     else if dg0 = 5 then leanFloatOps.add v0 0.5
     else leanFloatOps.div
       (leanFloatOps.ofUInt64 (UInt64.ofNat (mant * 10 + dg0))) 10.0) =
    Float.ofModel (Float.Model.ofScientific (10 * mant + dg0) (-1)) := by
  let v0 := leanFloatOps.ofUInt64 (UInt64.ofNat mant)
  change (if dg0 = 0 then v0
     else if dg0 = 5 then leanFloatOps.add v0 0.5
     else leanFloatOps.div
       (leanFloatOps.ofUInt64 (UInt64.ofNat (mant * 10 + dg0))) 10.0) = _
  by_cases h0 : dg0 = 0
  · subst dg0
    simp only [if_true]
    rw [show 10 * mant + 0 = 10 * mant by omega]
    rw [← float_ofNat_eq_ofModel_mul10_neg1 mant hm50]
    exact leanFloat_ofUInt64_ofNat_eq mant (by omega)
  · rw [if_neg h0]
    by_cases h5 : dg0 = 5
    · subst dg0
      simp only [if_true]
      change Float.add v0 0.5 = _
      rw [show v0 = Float.ofNat mant from leanFloat_ofUInt64_ofNat_eq mant (by omega)]
      exact float_add_ofNat_half_eq mant hm50
    · rw [if_neg h5]
      have hNpos := hmNpos h0 h5
      have hN53 := hmN53 h0 h5
      rw [show leanFloatOps.ofUInt64 (UInt64.ofNat (mant * 10 + dg0)) =
        Float.ofNat (mant * 10 + dg0) from leanFloat_ofUInt64_ofNat_eq _ hN53]
      rw [show 10 * mant + dg0 = mant * 10 + dg0 by omega]
      exact float_div_ofNat_ten_eq (mant * 10 + dg0) hNpos hN53

private theorem fastNumberFinishFloating_single_model (neg : Bool) (mant dg0 i : Nat)
    (hm50 : mant < 2^50) (hdg09 : dg0 ≤ 9)
    (hmNpos : dg0 ≠ 0 → dg0 ≠ 5 → 0 < mant * 10 + dg0)
    (hmN53 : dg0 ≠ 0 → dg0 ≠ 5 → mant * 10 + dg0 < 2^53) :
    (fastNumberFinishFloating leanFloatOps neg mant 1 dg0 i).fval =
      (if neg then
        -(Float.ofModel (Float.Model.ofScientific (10 * mant + dg0) (-1)))
       else
        Float.ofModel (Float.Model.ofScientific (10 * mant + dg0) (-1))) := by
  unfold fastNumberFinishFloating
  dsimp only
  rw [fastFloat_single_lean_eq mant dg0 hm50 hdg09 hmNpos hmN53]
  by_cases hneg : neg <;> simp [hneg]

private theorem fastNumberFinishFloating_multi_model (neg : Bool) (mant frac i : Nat)
    (hm53 : mant < 2^53) (hf2 : 2 ≤ frac) (hf22 : frac ≤ 22) :
    (fastNumberFinishFloating leanFloatOps neg mant frac 0 i).fval =
      (if neg then
        -(Float.ofModel (Float.Model.ofScientific mant (-(Int.ofNat frac))))
       else
        Float.ofModel (Float.Model.ofScientific mant (-(Int.ofNat frac)))) := by
  unfold fastNumberFinishFloating
  dsimp only
  have hne1 : frac ≠ 1 := by omega
  have hne0 : frac ≠ 0 := by omega
  rw [if_neg hne1]
  simp only [if_pos hne0]
  have hdiv : leanFloatOps.div (leanFloatOps.ofUInt64 (UInt64.ofNat mant))
      (pow10 frac) =
      Float.ofModel (Float.Model.ofScientific mant (-(Int.ofNat frac))) :=
    float_div_pow10_lean_eq mant frac hm53 (by omega) hf22
  rw [hdiv]

private inductive FastFloatPath (ops : FloatPrimitiveOps) (d : Bytes) (n : Nat)
    (neg : Bool) (mant nd i : Nat) (r : FastNumber) : Prop where
  | single
      (hdot : i < n ∧ parserNumberByte d i = 0x2E)
      (hdig : i + 1 < n ∧
        ModelFused.isDigit (parserNumberByte d (i + 1)) = true)
      (hnd : ¬ nd ≥ 15)
      (hnext : i + 2 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i + 2)) = false)
      (hE : ¬ ((if i + 2 < n then parserNumberByte d (i + 2) else 0) = 0x65 ∨
               (if i + 2 < n then parserNumberByte d (i + 2) else 0) = 0x45))
      (hR : ¬ (i + 2 < n ∧ ModelFused.isRunEnd
               (if i + 2 < n then parserNumberByte d (i + 2) else 0) = false))
      (hr : r = fastNumberFinishFloating ops neg mant 1
              ((parserNumberByte d (i + 1)).toNat - 0x30) (i + 2)) :
      FastFloatPath ops d n neg mant nd i r
  | multi
      (hdot : i < n ∧ parserNumberByte d i = 0x2E)
      (hdig : i + 1 < n ∧
        ModelFused.isDigit (parserNumberByte d (i + 1)) = true)
      (hnd : ¬ nd ≥ 15)
      (hnext : ¬ (i + 2 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i + 2)) = false))
      (p : Nat × Nat × Nat × Nat)
      (hloop : fastNumberFracLoop d n (i + 1) mant nd 0 = some p)
      (hE : ¬ ((if p.1 < n then parserNumberByte d p.1 else 0) = 0x65 ∨
               (if p.1 < n then parserNumberByte d p.1 else 0) = 0x45))
      (hR : ¬ (p.1 < n ∧ ModelFused.isRunEnd
               (if p.1 < n then parserNumberByte d p.1 else 0) = false))
      (hr : r = fastNumberFinishFloating ops neg p.2.1 p.2.2.2 0 p.1) :
      FastFloatPath ops d n neg mant nd i r

private theorem fastNumberFinish_floating_path {ops : FloatPrimitiveOps}
    {d : Bytes} {n : Nat} {neg : Bool} {mant nd i : Nat} {r : FastNumber}
    (h : fastNumberFinish ops d n neg mant nd i = r)
    (hk : r.kind = .floating) :
    FastFloatPath ops d n neg mant nd i r := by
  unfold fastNumberFinish at h
  by_cases hdot : i < n ∧ parserNumberByte d i = 0x2E
  · rw [if_pos hdot] at h
    try dsimp only at h
    by_cases h1 : i + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i + 1)) = false
    · rw [if_pos h1] at h
      rw [← h] at hk
      simp [FastNumber.none] at hk
    · rw [if_neg h1] at h
      have hdig_lt : i + 1 < n := by
        by_cases hlt : i + 1 < n
        · exact hlt
        · exfalso
          exact h1 (Or.inl (by omega))
      have hdig_true : ModelFused.isDigit (parserNumberByte d (i + 1)) = true := by
        cases hd : ModelFused.isDigit (parserNumberByte d (i + 1)) with
        | true => rfl
        | false => exact absurd (Or.inr hd) h1
      have hdig : i + 1 < n ∧
          ModelFused.isDigit (parserNumberByte d (i + 1)) = true :=
        ⟨hdig_lt, hdig_true⟩
      by_cases h2 : nd ≥ 15
      · rw [if_pos h2] at h
        rw [← h] at hk
        simp [FastNumber.none] at hk
      · rw [if_neg h2] at h
        have hnd : ¬ nd ≥ 15 := h2
        by_cases h3 : i + 2 ≥ n ∨
            ModelFused.isDigit (parserNumberByte d (i + 2)) = false
        · rw [if_pos h3] at h
          try dsimp only at h
          by_cases hlt : i + 2 < n
          · rw [if_pos hlt] at h
            by_cases h4 : parserNumberByte d (i + 2) = 0x65 ∨
                parserNumberByte d (i + 2) = 0x45
            · rw [if_pos h4] at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
            · rw [if_neg h4] at h
              by_cases h5 : i + 2 < n ∧
                  ModelFused.isRunEnd (parserNumberByte d (i + 2)) = false
              · rw [if_pos h5] at h
                rw [← h] at hk
                simp [FastNumber.none] at hk
              · rw [if_neg h5] at h
                refine FastFloatPath.single hdot hdig hnd h3 ?_ ?_ h.symm
                · intro htailE
                  rw [if_pos hlt] at htailE
                  exact h4 htailE
                · intro htailR
                  rw [if_pos hlt] at htailR
                  exact h5 htailR
          · rw [if_neg hlt] at h
            have hzero : ¬ ((0 : UInt8) = 0x65 ∨ (0 : UInt8) = 0x45) := by
              decide
            rw [if_neg hzero] at h
            rw [if_neg (fun hb : i + 2 < n ∧
                ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at h
            refine FastFloatPath.single hdot hdig hnd h3 ?_ ?_ h.symm
            · intro htailE
              rw [if_neg hlt] at htailE
              exact hzero htailE
            · intro htailR
              exact hlt htailR.1
        · rw [if_neg h3] at h
          try dsimp only at h
          cases hloop : fastNumberFracLoop d n (i + 1) mant nd 0 with
          | none =>
              rw [hloop] at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
          | some p =>
              rw [hloop] at h
              try dsimp only at h
              by_cases hlt : p.1 < n
              · rw [if_pos hlt] at h
                by_cases h4 : parserNumberByte d p.1 = 0x65 ∨
                    parserNumberByte d p.1 = 0x45
                · rw [if_pos h4] at h
                  rw [← h] at hk
                  simp [FastNumber.none] at hk
                · rw [if_neg h4] at h
                  by_cases h5 : p.1 < n ∧
                      ModelFused.isRunEnd (parserNumberByte d p.1) = false
                  · rw [if_pos h5] at h
                    rw [← h] at hk
                    simp [FastNumber.none] at hk
                  · rw [if_neg h5] at h
                    refine FastFloatPath.multi hdot hdig hnd h3 p hloop ?_ ?_ h.symm
                    · intro htailE
                      rw [if_pos hlt] at htailE
                      exact h4 htailE
                    · intro htailR
                      rw [if_pos hlt] at htailR
                      exact h5 htailR
              · rw [if_neg hlt] at h
                have hzero : ¬ ((0 : UInt8) = 0x65 ∨ (0 : UInt8) = 0x45) := by
                  decide
                rw [if_neg hzero] at h
                rw [if_neg (fun hb : p.1 < n ∧
                    ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at h
                refine FastFloatPath.multi hdot hdig hnd h3 p hloop ?_ ?_ h.symm
                · intro htailE
                  rw [if_neg hlt] at htailE
                  exact hzero htailE
                · intro htailR
                  exact hlt htailR.1
  · rw [if_neg hdot] at h
    try dsimp only at h
    by_cases hE : (if i < n then parserNumberByte d i else 0) = 0x65 ∨
        (if i < n then parserNumberByte d i else 0) = 0x45
    · rw [if_pos hE] at h
      rw [← h] at hk
      simp [FastNumber.none] at hk
    · rw [if_neg hE] at h
      by_cases hR : i < n ∧ ModelFused.isRunEnd
          (if i < n then parserNumberByte d i else 0) = false
      · rw [if_pos hR] at h
        rw [← h] at hk
        simp [FastNumber.none] at hk
      · rw [if_neg hR] at h
        rw [← h] at hk
        simp at hk

private theorem parserNumberByte_getElem? {d : Bytes} {i : Nat} (hi : i < d.size) :
    d[i]? = some (parserNumberByte d i) := by
  have hi' : i < d.length := by simpa [ByteString.length_eq_size] using hi
  rw [parserNumberByte_eq_getElem hi]
  exact ByteString.getElem?_eq_getElem hi'

private theorem bytes_getElem?_none_of_size_le {d : Bytes} {i : Nat}
    (h : d.size ≤ i) : d[i]? = none := by
  rw [← ByteString.toList_getElem?_eq_getElem?]
  apply List.getElem?_eq_none_iff.mpr
  rw [ByteString.toList_length]
  simpa [ByteString.length_eq_size] using h

private theorem parserNumberDocSlice_prefix_sign {d : Bytes} {start i0 i : Nat}
    {neg : Bool}
    (hi0_eq : i0 =
      (if parserNumberByte d start = 0x2D then start + 1 else start))
    (hneg_eq : neg = decide (parserNumberByte d start = 0x2D))
    (hi0_ge : start ≤ i0) (hi0i : i0 ≤ i)
    (hstart_lt_size : start < d.size) :
    parserNumberDocSlice d start i =
      nfSignList neg ++ parserNumberDocSlice d i0 i := by
  by_cases hb : parserNumberByte d start = 0x2D
  · have hnegt : neg = true := by rw [hneg_eq]; simp [hb]
    have hi0eq : i0 = start + 1 := by rw [hi0_eq, if_pos hb]
    have happ := parserNumberDocSlice_append d (i0 := start)
      (i := i0) (i' := i) (by omega) (by omega)
    have hs := parserNumberDocSlice_single d (i := start) hstart_lt_size
    rw [← hi0eq] at hs
    rw [happ, hs, hb, hnegt]
    simp [nfSignList]
  · have hnegf : neg = false := by rw [hneg_eq]; simp [hb]
    have hi0eq : i0 = start := by rw [hi0_eq]; simp [hb]
    rw [hi0eq, hnegf]
    simp [nfSignList]

private theorem runEndAt_of_tail_condition {d : Bytes} {j n : Nat}
    (hn : n = d.size) (hj : j ≤ n)
    (hR : ¬ (j < n ∧ ModelFused.isRunEnd
      (if j < n then parserNumberByte d j else 0) = false)) :
    RunEndAt d j := by
  by_cases hlt : j < n
  · right
    have htail : (if j < n then parserNumberByte d j else 0) =
        parserNumberByte d j := by rw [if_pos hlt]
    rw [htail] at hR
    have htrue : ModelFused.isRunEnd (parserNumberByte d j) = true := by
      cases hb : ModelFused.isRunEnd (parserNumberByte d j) with
      | true => rfl
      | false => exact absurd ⟨hlt, hb⟩ hR
    have hlt' : j < d.size := by rw [← hn]; exact hlt
    exact ⟨parserNumberByte d j, parserNumberByte_getElem? hlt', htrue⟩
  · left
    have heq : j = d.size := by rw [← hn]; omega
    rw [heq]
    exact bytes_getElem?_none_of_size_le (Nat.le_refl d.size)

private theorem fastNumberFracAux_nd_le (d : Bytes) (n : Nat) :
    ∀ (fuel i mant nd frac : Nat) (p : Nat × Nat × Nat × Nat), nd ≤ 15 →
      fastNumberFracAux d n fuel i mant nd frac = some p →
        p.2.2.1 ≤ 15 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd frac p hnd hp
      simp only [fastNumberFracAux] at hp
      injection hp with hpe
      rw [← hpe]
      exact hnd
  | succ fuel ih =>
      intro i mant nd frac p hnd hp
      unfold fastNumberFracAux at hp
      try dsimp only at hp
      by_cases hlt : i < n
      · rw [if_pos hlt] at hp
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig] at hp
          by_cases h15 : nd ≥ 15
          · rw [if_pos h15] at hp
            cases hp
          · rw [if_neg h15] at hp
            exact ih (i + 1) _ (nd + 1) (frac + 1) p (by omega) hp
        · rw [if_neg hdig] at hp
          injection hp with hpe
          rw [← hpe]
          exact hnd
      · rw [if_neg hlt] at hp
        injection hp with hpe
        rw [← hpe]
        exact hnd

private theorem fastNumberScalarAux_nd_le (d : Bytes) (n : Nat) :
    ∀ (fuel i mant nd : Nat) (p : Nat × Nat × Nat), nd ≤ 18 →
      fastNumberScalarAux d n fuel i mant nd = some p → p.2.1 ≤ 18 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd p hnd hp
      simp only [fastNumberScalarAux] at hp
      injection hp with hpe
      rw [← hpe]
      exact hnd
  | succ fuel ih =>
      intro i mant nd p hnd hp
      unfold fastNumberScalarAux at hp
      try dsimp only at hp
      by_cases hlt : i < n
      · rw [if_pos hlt] at hp
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig] at hp
          by_cases h18 : nd ≥ 18
          · rw [if_pos h18] at hp
            cases hp
          · rw [if_neg h18] at hp
            exact ih (i + 1) _ (nd + 1) p (by omega) hp
        · rw [if_neg hdig] at hp
          injection hp with hpe
          rw [← hpe]
          exact hnd
      · rw [if_neg hlt] at hp
        injection hp with hpe
        rw [← hpe]
        exact hnd

private theorem fastNumberMoreAux_nd_le (d : Bytes) (n : Nat) :
    ∀ (fuel i mant nd : Nat) (p : Nat × Nat × Nat), nd ≤ 18 →
      fastNumberMoreAux d n fuel i mant nd = some p → p.2.1 ≤ 18 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd p hnd hp
      simp only [fastNumberMoreAux] at hp
      injection hp with hpe
      rw [← hpe]
      exact hnd
  | succ fuel ih =>
      intro i mant nd p hnd hp
      unfold fastNumberMoreAux at hp
      try dsimp only at hp
      by_cases h8 : i + 8 ≤ n
      · rw [if_pos h8] at hp
        try dsimp only at hp
        by_cases hlen0 : (digitRun (loadU64LE d i)).len = 0
        · rw [if_pos hlen0] at hp
          injection hp with hpe
          rw [← hpe]
          exact hnd
        · rw [if_neg hlen0] at hp
          by_cases hov : nd + (digitRun (loadU64LE d i)).len > 18
          · rw [if_pos hov] at hp
            cases hp
          · rw [if_neg hov] at hp
            try dsimp only at hp
            have hnd' : nd + (digitRun (loadU64LE d i)).len ≤ 18 := by omega
            by_cases hlt8 : (digitRun (loadU64LE d i)).len < 8
            · rw [if_pos hlt8] at hp
              injection hp with hpe
              rw [← hpe]
              exact hnd'
            · rw [if_neg hlt8] at hp
              exact ih _ _ _ p hnd' hp
      · rw [if_neg h8] at hp
        exact fastNumberScalarAux_nd_le d n (n + 1) i mant nd p hnd
          (by simpa [fastNumberScalarLoop] using hp)

private theorem fastNumberAtRaw_res_spec (d : Bytes) (n i0 : Nat)
    (p : Nat × Nat × Nat) (hn : n = d.size)
    (hi0 : i0 ≤ n) (hi0lt : i0 < n)
    (hd0 : ModelFused.isDigit (parserNumberByte d i0) = true)
    (hres : (if i0 + 8 ≤ n then
        let dr := digitRun (loadU64LE d i0)
        let mant := (digitValue dr.x dr.len).toNat
        let nd := dr.len
        let i := i0 + dr.len
        if dr.len = 8 then fastNumberMoreLoop d n i mant nd
        else some (mant, nd, i)
      else fastNumberScalarLoop d n i0 0 0) = some p) :
    i0 < p.2.2 ∧ p.2.2 ≤ n ∧ p.2.1 ≤ 18 ∧
    p.2.1 = p.2.2 - i0 ∧
    (∀ k, i0 ≤ k → k < p.2.2 →
      ModelFused.isDigit (parserNumberByte d k) = true) ∧
    (p.2.2 < n → ModelFused.isDigit (parserNumberByte d p.2.2) = false) ∧
    p.1 = decimalDigitsValue (parserNumberDocSlice d i0 p.2.2) := by
  by_cases h8 : i0 + 8 ≤ n
  · rw [if_pos h8] at hres
    try dsimp only at hres
    have hsize : i0 + 8 ≤ d.size := by rw [← hn]; exact h8
    have hdr := fastNumberAt_digitRun_windows.1 d i0 hsize
    rcases hdr with ⟨hdle, hddig, hdstop, hdval⟩
    let dr := digitRun (loadU64LE d i0)
    have hddig' : ∀ k, k < dr.len →
        0x30 ≤ (parserNumberByte d (i0 + k)).toNat ∧
          (parserNumberByte d (i0 + k)).toNat ≤ 0x39 := by
      intro k hk
      exact hddig k (by simpa [dr] using hk)
    have hdstop' : dr.len < 8 →
        ¬ (0x30 ≤ (parserNumberByte d (i0 + dr.len)).toNat ∧
          (parserNumberByte d (i0 + dr.len)).toNat ≤ 0x39) := by
      intro hk
      exact hdstop (by simpa [dr] using hk)
    have hdleq' : dr.len ≤ 8 := by simpa [dr] using hdle
    have hdval' : (digitValue dr.x dr.len).toNat =
        digitWindowValue d i0 dr.len := by
      simpa [dr] using hdval
    have hstopSize : i0 + dr.len ≤ d.size := by
      rw [← hn]; omega
    have hmant : (digitValue dr.x dr.len).toNat =
        decimalDigitsValue (parserNumberDocSlice d i0 (i0 + dr.len)) := by
      rw [hdval']
      exact digitWindowValue_eq_decimalDigitsValue d hstopSize
    have hres' : (if dr.len = 8 then
        fastNumberMoreLoop d n (i0 + dr.len)
          (digitValue dr.x dr.len).toNat dr.len
        else some ((digitValue dr.x dr.len).toNat, dr.len, i0 + dr.len)) =
          some p := by
      simpa [dr] using hres
    by_cases hlen8 : dr.len = 8
    · rw [if_pos hlen8] at hres'
      have hspec := fastNumberMoreAux_spec d n hn (n + 1) (i0 + dr.len)
        (digitValue dr.x dr.len).toNat dr.len p (by omega) (by omega)
        (by simpa [fastNumberMoreLoop] using hres')
      rcases hspec with ⟨hlo, hhi, hnd, hdigs, hstop, hval⟩
      have hndle := fastNumberMoreAux_nd_le d n (n + 1) (i0 + dr.len)
        (digitValue dr.x dr.len).toNat dr.len p (by omega)
        (by simpa [fastNumberMoreLoop] using hres')
      refine ⟨by omega, hhi, hndle, by omega, ?_, ?_, ?_⟩
      · intro k hik hkr
        by_cases hkbefore : k < i0 + dr.len
        · have hkoff : k - i0 < dr.len := by omega
          have hkadd : i0 + (k - i0) = k := by omega
          rw [← hkadd]
          exact (parserNumberByte_isDigit_nat_iff _).mpr (hddig' (k - i0) hkoff)
        · exact hdigs k (by omega) hkr
      · intro hltn
        exact hstop hltn
      · have hslice := parserNumberDocSlice_append d (i0 := i0)
          (i := i0 + dr.len) (i' := p.2.2) (by omega) hlo
        have hlen1 : (parserNumberDocSlice d i0 (i0 + dr.len)).length =
            dr.len := by
          rw [parserNumberDocSlice_length_eq d (by omega)]
          omega
        have hlen2 : (parserNumberDocSlice d (i0 + dr.len) p.2.2).length =
            p.2.2 - (i0 + dr.len) :=
          parserNumberDocSlice_length_eq d (by rw [← hn]; exact hhi)
        rw [hval, hmant, hslice, decimalDigitsValue_append, hlen2]
    · rw [if_neg hlen8] at hres'
      injection hres' with hpEq
      rw [← hpEq]
      dsimp only
      have hlenlt : dr.len < 8 := by omega
      have hlenpos : 0 < dr.len := by
        cases hlen0 : dr.len with
        | zero =>
            exfalso
            apply hdstop' (by omega)
            have htrue := (parserNumberByte_isDigit_nat_iff _).mp hd0
            simpa [hlen0] using htrue
        | succ k => omega
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro k hik hkr
        have hkoff : k - i0 < dr.len := by omega
        have hkadd : i0 + (k - i0) = k := by omega
        rw [← hkadd]
        exact (parserNumberByte_isDigit_nat_iff _).mpr (hddig' (k - i0) hkoff)
      · intro hltn
        have hs := hdstop' (by omega : dr.len < 8)
        cases hdig : ModelFused.isDigit
            (parserNumberByte d (i0 + dr.len)) with
        | false => rfl
        | true => exact absurd ((parserNumberByte_isDigit_nat_iff _).mp hdig) hs
      · exact hmant
  · rw [if_neg h8] at hres
    have hspec := fastNumberScalarAux_spec d n hn (n + 1) i0 0 0 p
      (by omega) (by omega) (by simpa [fastNumberScalarLoop] using hres)
    rcases hspec with ⟨hlo, hhi, hnd, hdigs, hstop, hval⟩
    have hndle := fastNumberScalarAux_nd_le d n (n + 1) i0 0 0 p
      (by decide) (by simpa [fastNumberScalarLoop] using hres)
    have hpos : i0 < p.2.2 := by
      by_cases hlt : i0 < p.2.2
      · exact hlt
      · exfalso
        have heq : p.2.2 = i0 := by omega
        have hs := hstop (by omega : p.2.2 < n)
        rw [heq, hd0] at hs
        cases hs
    refine ⟨hpos, hhi, hndle, by omega, hdigs, hstop, ?_⟩
    simpa using hval

private theorem parseDecimalFloatList_of_components
    (neg hasDot hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8)
    (hint_ne : intD ≠ [])
    (hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_nil : hasDot = false → fracD = [])
    (hfrac_ne : hasDot = true → fracD ≠ [])
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ []) :
    parseDecimalFloatList
        (nfLex neg hasDot hasExp eChar esign intD fracD expD ++ [0]) = some
      (if neg then
        -(Float.ofModel (Float.Model.ofScientific
          (nfMant intD fracD) (nfE10 hasExp esign expD fracD)))
       else
        Float.ofModel (Float.Model.ofScientific
          (nfMant intD fracD) (nfE10 hasExp esign expD fracD))) := by
  have hno0 : ∀ b ∈ nfLex neg hasDot hasExp eChar esign intD fracD expD,
      b ≠ 0 := by
    intro b hb
    unfold nfLex at hb
    simp only [List.mem_append] at hb
    rcases hb with ((hs | hi) | hf) | he
    · exact nfSignList_nonzero neg b hs
    · exact digits_ne_zero intD hint_dig b hi
    · exact nfFracPart_nonzero hasDot fracD hfrac_dig b hf
    · exact nfExpPart_nonzero hasExp eChar esign expD hexp_dig heChar hesign b he
  have hcs : cStringBytes
      (nfLex neg hasDot hasExp eChar esign intD fracD expD ++ [0]) =
      nfLex neg hasDot hasExp eChar esign intD fracD expD :=
    cStringBytes_append_zero_of_no_zero _ hno0
  have htail_non : ∀ b, (nfFracPart hasDot fracD ++
      nfExpPart hasExp eChar esign expD).head? = some b →
      ¬ (0x30 ≤ b ∧ b ≤ 0x39) :=
    nfFracExp_nondigit_head hasDot hasExp fracD expD eChar esign heChar
  have hexp_non : ∀ b, (nfExpPart hasExp eChar esign expD).head? = some b →
      ¬ (0x30 ≤ b ∧ b ≤ 0x39) :=
    nfExpPart_nondigit_head hasExp eChar esign expD heChar
  cases intD with
  | nil => exact absurd rfl hint_ne
  | cons ib irest =>
      have hib_ne : ib ≠ 0x2D := by
        have hd := (hint_dig ib (by simp)).1
        intro h; rw [h] at hd; exact absurd hd (by decide)
      have hlen : (ib :: irest).length ≠ 0 := by simp
      have htakeInt0 := takeDigits_append_digits (ib :: irest)
        (nfFracPart hasDot fracD ++ nfExpPart hasExp eChar esign expD)
        hint_dig htail_non
      have htakeInt : takeDigits (ib :: (irest ++
          (nfFracPart hasDot fracD ++
            nfExpPart hasExp eChar esign expD))) =
          (decimalDigitsValue (ib :: irest), (ib :: irest).length,
            nfFracPart hasDot fracD ++
              nfExpPart hasExp eChar esign expD) := by
        simpa [List.cons_append] using htakeInt0
      cases hasDot with
      | false =>
          have hfracD : fracD = [] := hfrac_nil rfl
          subst hfracD
          cases hasExp with
          | false =>
              have htake0 : takeDigits (ib :: irest) =
                  (decimalDigitsValue (ib :: irest), (ib :: irest).length, []) := by
                have := takeDigits_append_digits (ib :: irest) []
                  hint_dig (by intro b hb; simp at hb)
                simpa using this
              cases neg with
              | true =>
                  have hlex : nfLex true false false eChar esign
                      (ib :: irest) [] expD = 0x2D :: (ib :: irest) := by
                    simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                  unfold parseDecimalFloatList
                  rw [hcs, hlex]
                  simp [htake0, hlen, nfMant, nfE10, nfExpVal,
                    decimalDigitsValue_nil]
              | false =>
                  have hlex : nfLex false false false eChar esign
                      (ib :: irest) [] expD = ib :: irest := by
                    simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                  unfold parseDecimalFloatList
                  rw [hcs, hlex]
                  simp [hib_ne, htake0, hlen, nfMant, nfE10, nfExpVal,
                    decimalDigitsValue_nil]
          | true =>
              have hne_exp : expD ≠ [] := hexp_ne rfl
              have hparseExp := parseDecimalExponent_nfSign esign expD
                hesign hne_exp hexp_dig
              have htakeE0 := takeDigits_append_digits (ib :: irest)
                (nfExpPart true eChar esign expD) hint_dig hexp_non
              have htakeE : takeDigits (ib :: (irest ++
                  nfExpPart true eChar esign expD)) =
                  (decimalDigitsValue (ib :: irest), (ib :: irest).length,
                    nfExpPart true eChar esign expD) := by
                simpa [List.cons_append] using htakeE0
              rcases heChar rfl with h65 | h45
              · rw [h65] at htakeE
                simp only [nfExpPart, if_true] at htakeE
                cases neg with
                | true =>
                    have hlex : nfLex true false true eChar esign
                        (ib :: irest) [] expD =
                        0x2D :: ((ib :: irest) ++
                          nfExpPart true eChar esign expD) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h65]
                    simp only [List.cons_append, List.append_assoc]
                    simp [htakeE, hlen, hparseExp, nfFracPart, nfExpPart,
                      nfMant, nfE10, nfExpVal, decimalDigitsValue_nil]
                | false =>
                    have hlex : nfLex false false true eChar esign
                        (ib :: irest) [] expD =
                        (ib :: irest) ++ nfExpPart true eChar esign expD := by
                      simp [nfLex, nfSignList, nfFracPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h65]
                    simp only [List.cons_append, List.append_assoc]
                    simp [hib_ne, htakeE, hlen, hparseExp, nfFracPart,
                      nfExpPart, nfMant, nfE10, nfExpVal,
                      decimalDigitsValue_nil]
              · rw [h45] at htakeE
                simp only [nfExpPart, if_true] at htakeE
                cases neg with
                | true =>
                    have hlex : nfLex true false true eChar esign
                        (ib :: irest) [] expD =
                        0x2D :: ((ib :: irest) ++
                          nfExpPart true eChar esign expD) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h45]
                    simp only [List.cons_append, List.append_assoc]
                    simp [htakeE, hlen, hparseExp, nfFracPart, nfExpPart,
                      nfMant, nfE10, nfExpVal, decimalDigitsValue_nil]
                | false =>
                    have hlex : nfLex false false true eChar esign
                        (ib :: irest) [] expD =
                        (ib :: irest) ++ nfExpPart true eChar esign expD := by
                      simp [nfLex, nfSignList, nfFracPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h45]
                    simp only [List.cons_append, List.append_assoc]
                    simp [hib_ne, htakeE, hlen, hparseExp, nfFracPart,
                      nfExpPart, nfMant, nfE10, nfExpVal,
                      decimalDigitsValue_nil]
      | true =>
          have hfracDne : fracD ≠ [] := hfrac_ne rfl
          have hne_len : fracD.length ≠ 0 := by
            cases fracD with
            | nil => exact absurd rfl hfracDne
            | cons _ _ => simp
          cases hasExp with
          | false =>
              have hnf_exp : nfExpPart false eChar esign expD = [] := by
                simp [nfExpPart]
              have htakeF : takeDigits fracD =
                  (decimalDigitsValue fracD, fracD.length, []) := by
                have := takeDigits_append_digits fracD []
                  hfrac_dig (by intro b hb; simp at hb)
                simpa using this
              have htakeI : takeDigits (ib :: (irest ++
                  (0x2E :: fracD))) =
                  (decimalDigitsValue (ib :: irest), (ib :: irest).length,
                    0x2E :: fracD) := by
                simpa [nfFracPart, nfExpPart] using htakeInt
              cases neg with
              | true =>
                  have hlex : nfLex true true false eChar esign
                      (ib :: irest) fracD expD =
                      0x2D :: ((ib :: irest) ++ (0x2E :: fracD)) := by
                    simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                  unfold parseDecimalFloatList
                  rw [hcs, hlex]
                  simp only [List.cons_append, List.append_assoc]
                  simp [htakeI, hlen, htakeF, hne_len, nfExpVal, nfMant,
                    nfE10, decimalDigitsValue_nil]
              | false =>
                  have hlex : nfLex false true false eChar esign
                      (ib :: irest) fracD expD =
                      (ib :: irest) ++ (0x2E :: fracD) := by
                    simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                  unfold parseDecimalFloatList
                  rw [hcs, hlex]
                  simp only [List.cons_append, List.append_assoc]
                  simp [hib_ne, htakeI, hlen, htakeF, hne_len, nfExpVal,
                    nfMant, nfE10, decimalDigitsValue_nil]
          | true =>
              have hne_exp : expD ≠ [] := hexp_ne rfl
              have hparseExp := parseDecimalExponent_nfSign esign expD
                hesign hne_exp hexp_dig
              have htakeFracT : takeDigits (fracD ++
                  nfExpPart true eChar esign expD) =
                  (decimalDigitsValue fracD, fracD.length,
                    nfExpPart true eChar esign expD) :=
                takeDigits_append_digits fracD
                  (nfExpPart true eChar esign expD) hfrac_dig hexp_non
              rcases heChar rfl with h65 | h45
              · rw [h65] at htakeInt htakeFracT
                simp only [nfExpPart, if_true] at htakeFracT
                have htakeI : takeDigits (ib :: (irest ++
                    (0x2E :: (fracD ++ 0x65 :: (nfExpSignList esign ++ expD))))) =
                    (decimalDigitsValue (ib :: irest), (ib :: irest).length,
                      0x2E :: (fracD ++ 0x65 :: (nfExpSignList esign ++ expD))) := by
                  simpa [nfFracPart, nfExpPart, List.cons_append,
                    List.append_assoc] using htakeInt
                cases neg with
                | true =>
                    have hlex : nfLex true true true eChar esign
                        (ib :: irest) fracD expD =
                        0x2D :: ((ib :: irest) ++
                          ((0x2E :: fracD) ++
                            nfExpPart true eChar esign expD)) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h65]
                    simp only [List.cons_append, List.append_assoc]
                    simp [htakeI, hlen, htakeFracT, hne_len, hparseExp,
                      nfFracPart, nfExpPart, nfMant, nfE10, nfExpVal,
                      decimalDigitsValue_nil]
                | false =>
                    have hlex : nfLex false true true eChar esign
                        (ib :: irest) fracD expD =
                        (ib :: irest) ++
                          ((0x2E :: fracD) ++
                            nfExpPart true eChar esign expD) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h65]
                    simp only [List.cons_append, List.append_assoc]
                    simp [hib_ne, htakeI, hlen, htakeFracT, hne_len,
                      hparseExp, nfFracPart, nfExpPart, nfMant, nfE10,
                      nfExpVal, decimalDigitsValue_nil]
              · rw [h45] at htakeInt htakeFracT
                simp only [nfExpPart, if_true] at htakeFracT
                have htakeI : takeDigits (ib :: (irest ++
                    (0x2E :: (fracD ++ 0x45 :: (nfExpSignList esign ++ expD))))) =
                    (decimalDigitsValue (ib :: irest), (ib :: irest).length,
                      0x2E :: (fracD ++ 0x45 :: (nfExpSignList esign ++ expD))) := by
                  simpa [nfFracPart, nfExpPart, List.cons_append,
                    List.append_assoc] using htakeInt
                cases neg with
                | true =>
                    have hlex : nfLex true true true eChar esign
                        (ib :: irest) fracD expD =
                        0x2D :: ((ib :: irest) ++
                          ((0x2E :: fracD) ++
                            nfExpPart true eChar esign expD)) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h45]
                    simp only [List.cons_append, List.append_assoc]
                    simp [htakeI, hlen, htakeFracT, hne_len, hparseExp,
                      nfFracPart, nfExpPart, nfMant, nfE10, nfExpVal,
                      decimalDigitsValue_nil]
                | false =>
                    have hlex : nfLex false true true eChar esign
                        (ib :: irest) fracD expD =
                        (ib :: irest) ++
                          ((0x2E :: fracD) ++
                            nfExpPart true eChar esign expD) := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    unfold parseDecimalFloatList
                    rw [hcs, hlex, h45]
                    simp only [List.cons_append, List.append_assoc]
                    simp [hib_ne, htakeI, hlen, htakeFracT, hne_len,
                      hparseExp, nfFracPart, nfExpPart, nfMant, nfE10,
                      nfExpVal, decimalDigitsValue_nil]

private theorem numberAt_done_of_components
    {d : Bytes} {start stop : Nat}
    (hstart_le : start ≤ stop) (hstop_le : stop ≤ d.size)
    (neg hasDot hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8)
    (hslice : (d.drop start).take (stop - start) =
      ByteString.literal (nfLex neg hasDot hasExp eChar esign intD fracD expD))
    (hint : IntPart (ByteString.literal intD))
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_ne : hasDot = true → fracD ≠ [])
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hesign : esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D)
    (hexp_ne : hasExp = true → expD ≠ [])
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hrun : RunEndAt d stop) :
    ∃ p : ModelFused.Parsed start,
      ModelFused.numberAt d start = .done p ∧
      p.next = stop ∧
      p.value = .number ((d.drop start).take (stop - start)) := by
  have hrfc : RfcNumber ((d.drop start).take (stop - start)) := by
    rw [hslice]
    exact rfcNumber_literal_nfLex neg hasDot hasExp eChar esign intD fracD expD
      hint hfrac_dig hfrac_ne heChar hesign hexp_ne hexp_dig
  have hnat : NumberAt d start stop :=
    ⟨hstart_le, by simpa [NumberAt] using hrfc⟩
  have hlen : stop ≤ d.length := by
    simpa [ByteString.length_eq_size] using hstop_le
  obtain ⟨p, hp, hval, hnext⟩ :=
    ModelFused.numberAt_complete hrfc hnat rfl hlen hrun
  exact ⟨p, hp, hnext, hval⟩

private theorem fastNumberFinish_floating_denotes
    {d : Bytes} {n start : Nat} {neg : Bool} {i0 i mant nd : Nat}
    {intD : List UInt8}
    {r : FastNumber}
    (hn : n = d.size) (hstart : start < n)
    (hi0rel : parserNumberDocSlice d start i = nfSignList neg ++ intD)
    (hi_start : start < i)
    (hint_ne : intD ≠ [])
    (hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hint_zero : intD.head? = some 0x30 → intD.length = 1)
    (hint_part : IntPart (ByteString.literal intD))
    (hint_val : mant = decimalDigitsValue intD)
    (hint_len : nd = intD.length)
    (hi_le : i ≤ n)
    (hfin : fastNumberFinish leanFloatOps d n neg mant nd i = r)
    (hk : r.kind = .floating) :
    ∃ (fracD : List UInt8) (q : ModelFused.Parsed start),
      r.end > start ∧ r.end ≤ n ∧ RunEndAt d r.end ∧
      (d.drop start).take (r.end - start) ≠ ByteString.empty ∧
      fracD ≠ [] ∧ (∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (d.drop start).take (r.end - start) =
        ByteString.literal (nfLex neg true false 0x65 none intD fracD []) ∧
      r.fval = (if neg then
        -Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
          (nfE10 false none [] fracD))
       else
        Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
          (nfE10 false none [] fracD))) ∧
      floatOfDecimalBytes
        (((d.drop start).take (r.end - start)).toList ++ [0]) =
          some r.fval ∧
      ModelFused.numberAt d start = .done q ∧ q.next = r.end ∧
      q.value = .number ((d.drop start).take (r.end - start)) := by
  have hpath := fastNumberFinish_floating_path hfin hk
  cases hpath with
  | single hdot hdig hnd hnext hE hR hr =>
      let fracD := parserNumberDocSlice d (i + 1) (i + 2)
      have hi1d : i + 1 < d.size := by rw [← hn]; exact hdig.1
      have hfrac_single : fracD = [parserNumberByte d (i + 1)] :=
        parserNumberDocSlice_single d hi1d
      have hfrac_ne : fracD ≠ [] := by rw [hfrac_single]; simp
      have hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        rw [hfrac_single] at hb
        simp at hb
        subst b
        exact (parserNumberByte_isDigit_iff _).mp hdig.2
      have hfrac_len : fracD.length = 1 := by rw [hfrac_single]; rfl
      have hfrac_val : decimalDigitsValue fracD =
          (parserNumberByte d (i + 1)).toNat - 0x30 := by
        rw [hfrac_single, decimalDigitsValue_single]
      have hdot_single : parserNumberDocSlice d i (i + 1) = [0x2E] := by
        have hs := parserNumberDocSlice_single d (i := i)
          (by rw [← hn]; omega)
        rw [hdot.2] at hs
        exact hs
      have hr_end : r.end = i + 2 := by rw [hr]; rfl
      have hr_fval : r.fval =
          (fastNumberFinishFloating leanFloatOps neg mant 1
            ((parserNumberByte d (i + 1)).toNat - 0x30) (i + 2)).fval := by
        rw [hr]
      have hrendn : r.end ≤ n := by rw [hr_end]; omega
      have hrendgt : r.end > start := by rw [hr_end]; omega
      have hpar : parserNumberDocSlice d start (i + 2) =
          nfLex neg true false 0x65 none intD fracD [] := by
        have h2 := parserNumberDocSlice_append d (i0 := start)
          (i := i + 1) (i' := i + 2) (by omega) (by omega)
        have h1 := parserNumberDocSlice_append d (i0 := start)
          (i := i) (i' := i + 1) (by omega) (by omega)
        rw [h2, h1, hi0rel, hdot_single]
        simp [nfLex, nfSignList, nfFracPart, nfExpPart, fracD]
      have hslice_bytes : (d.drop start).take (r.end - start) =
          ByteString.literal
            (nfLex neg true false 0x65 none intD fracD []) := by
        have hparR : parserNumberDocSlice d start r.end =
            nfLex neg true false 0x65 none intD fracD [] := by
          rw [hr_end]; exact hpar
        have hx := (ByteString.literal_toList
          ((d.drop start).take (r.end - start))).symm
        rw [show ((d.drop start).take (r.end - start)).toList =
          parserNumberDocSlice d start r.end from rfl, hparR] at hx
        exact hx
      have hrun : RunEndAt d r.end := by
        rw [hr_end]
        exact runEndAt_of_tail_condition hn (by omega) hR
      have hnum := numberAt_done_of_components
        (d := d) (start := start) (stop := r.end) (by omega)
        (by rw [← hn]; exact hrendn) neg true false 0x65 none intD fracD []
        hslice_bytes hint_part hfrac_dig
        (by intro _; exact hfrac_ne)
        (by intro h; cases h)
        (by simp)
        (by intro h; cases h)
        (by intro b hb; simp at hb) hrun
      rcases hnum with ⟨q, hmodel, hqnext, hqval⟩
      have hnfMant : nfMant intD fracD =
          10 * mant + ((parserNumberByte d (i + 1)).toNat - 0x30) := by
        unfold nfMant
        rw [hfrac_len, hfrac_val, hint_val]
        simp
        omega
      have hnfE10 : nfE10 false none [] fracD = (-1 : Int) := by
        unfold nfE10 nfExpVal
        rw [hfrac_len]
        simp
      have hndle : nd ≤ 14 := by omega
      have hlen14 : intD.length ≤ 14 := by
        rw [← hint_len]; exact hndle
      have hmant_lt : mant < 10 ^ 14 := by
        rw [hint_val]
        have hpow := decimalDigitsValue_lt_pow10 intD hint_dig
        have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hlen14
        have h10 : (10 : Nat) ^ 14 < 2 ^ 50 := by decide
        omega
      have hm50 : mant < 2 ^ 50 := by
        have h10 : (10 : Nat) ^ 14 < 2 ^ 50 := by decide
        omega
      have hdg09 : (parserNumberByte d (i + 1)).toNat - 0x30 ≤ 9 := by
        have hb := (parserNumberByte_isDigit_nat_iff _).mp hdig.2
        omega
      have hmNpos : (parserNumberByte d (i + 1)).toNat - 0x30 ≠ 0 →
          (parserNumberByte d (i + 1)).toNat - 0x30 ≠ 5 →
          0 < mant * 10 + ((parserNumberByte d (i + 1)).toNat - 0x30) := by
        intro h0 h5
        have hpos : 0 < (parserNumberByte d (i + 1)).toNat - 0x30 :=
          Nat.pos_of_ne_zero h0
        omega
      have hmN53 : (parserNumberByte d (i + 1)).toNat - 0x30 ≠ 0 →
          (parserNumberByte d (i + 1)).toNat - 0x30 ≠ 5 →
          mant * 10 + ((parserNumberByte d (i + 1)).toNat - 0x30) < 2 ^ 53 := by
        intro _ _
        have h10 : (10 : Nat) ^ 15 < 2 ^ 53 := by decide
        omega
      have hsingle := fastNumberFinishFloating_single_model neg mant
        ((parserNumberByte d (i + 1)).toNat - 0x30) (i + 2)
        hm50 hdg09 hmNpos hmN53
      have hfval_model : r.fval =
          (if neg then
            -Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
              (nfE10 false none [] fracD))
           else
            Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
              (nfE10 false none [] fracD))) := by
        rw [hr_fval]
        rw [hnfMant, hnfE10]
        exact hsingle
      have hparseFloat := parseDecimalFloatList_of_components neg true false
        0x65 none intD fracD [] hint_ne hint_dig hfrac_dig
        (by intro b hb; simp at hb)
        (by intro h; cases h)
        (by intro _; exact hfrac_ne)
        (by intro h; cases h)
        (by simp)
        (by intro h; cases h)
      have hfloat : floatOfDecimalBytes
          (((d.drop start).take (r.end - start)).toList ++ [0]) =
          some r.fval := by
        unfold floatOfDecimalBytes
        rw [hslice_bytes, ByteString.toList_literal]
        rw [hparseFloat]
        rw [hfval_model]
      have hlex_ne : (d.drop start).take (r.end - start) ≠
          ByteString.empty := by
        have hint_pos : 0 < intD.length := by
          cases intD with
          | nil => exact absurd rfl hint_ne
          | cons _ _ => simp
        have hnf_len_pos : 0 <
            (nfLex neg true false 0x65 none intD fracD []).length := by
          simp only [nfLex, List.length_append]
          omega
        intro hempty
        have hto : ((d.drop start).take (r.end - start)).toList = [] := by
          simpa [hempty]
        have hparR : parserNumberDocSlice d start r.end =
            nfLex neg true false 0x65 none intD fracD [] := by
          rw [hr_end]; exact hpar
        rw [show ((d.drop start).take (r.end - start)).toList =
          parserNumberDocSlice d start r.end from rfl, hparR] at hto
        have hlen := congrArg List.length hto
        rw [List.length_nil] at hlen
        omega
      exact ⟨fracD, q, hrendgt, hrendn, hrun, hlex_ne, hfrac_ne, hfrac_dig,
        hslice_bytes, hfval_model, hfloat, hmodel, hqnext, hqval⟩
  | multi hdot hdig hnd hnext p hloop hE hR hr =>
      let fracD := parserNumberDocSlice d (i + 1) p.1
      have hloop_spec := fastNumberFracAux_spec d n hn (n + 1)
        (i + 1) mant nd 0 p (by omega) (by omega)
        (by simpa [fastNumberFracLoop] using hloop)
      rcases hloop_spec with ⟨hlo, hhi, hdigs, hstop, hfracspec, hndspec,
        hvalspec⟩
      have hfrac_len : fracD.length = p.1 - (i + 1) :=
        parserNumberDocSlice_length_eq d (by rw [← hn]; exact hhi)
      have hfracspec' : p.2.2.2 = p.1 - (i + 1) := by omega
      have hndspec' : p.2.2.1 = nd + (p.1 - (i + 1)) := hndspec
      have hfrac_ne : fracD ≠ [] := by
        have hpos : 0 < p.1 - (i + 1) := by
          -- at least two fraction digits are consumed
          have hi2n : i + 2 < n := by
            have := hnext
            by_cases hlt : i + 2 < n
            · exact hlt
            · exfalso
              apply hnext
              exact Or.inl (by omega)
          have hdig2 : ModelFused.isDigit (parserNumberByte d (i + 2)) = true := by
            have hnot : ¬ (i + 2 ≥ n ∨
                ModelFused.isDigit (parserNumberByte d (i + 2)) = false) := hnext
            cases hd : ModelFused.isDigit (parserNumberByte d (i + 2)) with
            | true => rfl
            | false => exact absurd (Or.inr hd) hnot
          have hp1lt : p.1 ≤ n := hhi
          have hp1ge : p.1 ≥ i + 3 := by
            by_cases hge : p.1 ≥ i + 3
            · exact hge
            · exfalso
              have hp1ltn : p.1 < n := by omega
              have hstopF := hstop hp1ltn
              have hp1le : p.1 ≤ i + 2 := by omega
              by_cases heq1 : p.1 = i + 1
              · rw [heq1] at hstopF
                rw [hdig.2] at hstopF
                cases hstopF
              · have heq2 : p.1 = i + 2 := by omega
                rw [heq2] at hstopF
                rw [hdig2] at hstopF
                cases hstopF
          omega
        have hlenpos : fracD.length ≠ 0 := by
          rw [hfrac_len]; omega
        intro hnil
        rw [hnil] at hlenpos
        simp at hlenpos
      have hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        dsimp only [fracD] at hb
        have hslice := parserNumberDocSlice_eq_map d
          (start := i + 1) (stop := p.1) (by rw [← hn]; exact hhi)
        rw [hslice] at hb
        rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
        have hkr : k < p.1 - (i + 1) := List.mem_range.mp hk
        have htrue := hdigs (i + 1 + k) (by omega) (by omega)
        exact (parserNumberByte_isDigit_iff _).mp htrue
      have hdot_single : parserNumberDocSlice d i (i + 1) = [0x2E] := by
        have hs := parserNumberDocSlice_single d (i := i)
          (by rw [← hn]; omega)
        rw [hdot.2] at hs
        exact hs
      have hr_end : r.end = p.1 := by rw [hr]; rfl
      have hr_fval : r.fval =
          (fastNumberFinishFloating leanFloatOps neg p.2.1 p.2.2.2 0 p.1).fval := by
        rw [hr]
      have hrendn : r.end ≤ n := by rw [hr_end]; exact hhi
      have hrendgt : r.end > start := by rw [hr_end]; omega
      have hpar : parserNumberDocSlice d start p.1 =
          nfLex neg true false 0x65 none intD fracD [] := by
        have h2 := parserNumberDocSlice_append d (i0 := start)
          (i := i + 1) (i' := p.1) (by omega) (by omega)
        have h1 := parserNumberDocSlice_append d (i0 := start)
          (i := i) (i' := i + 1) (by omega) (by omega)
        rw [h2, h1, hi0rel, hdot_single]
        simp [nfLex, nfSignList, nfFracPart, nfExpPart, fracD]
      have hslice_bytes : (d.drop start).take (r.end - start) =
          ByteString.literal
            (nfLex neg true false 0x65 none intD fracD []) := by
        have hparR : parserNumberDocSlice d start r.end =
            nfLex neg true false 0x65 none intD fracD [] := by
          rw [hr_end]; exact hpar
        have hx := (ByteString.literal_toList
          ((d.drop start).take (r.end - start))).symm
        rw [show ((d.drop start).take (r.end - start)).toList =
          parserNumberDocSlice d start r.end from rfl, hparR] at hx
        exact hx
      have hrun : RunEndAt d r.end := by
        have hRr := hR
        rw [← hr_end] at hRr
        exact runEndAt_of_tail_condition hn hrendn hRr
      have hnum := numberAt_done_of_components
        (d := d) (start := start) (stop := r.end) (by omega)
        (by rw [← hn]; exact hrendn) neg true false 0x65 none intD fracD []
        hslice_bytes hint_part hfrac_dig
        (by intro _; exact hfrac_ne)
        (by intro h; cases h)
        (by simp)
        (by intro h; cases h)
        (by intro b hb; simp at hb) hrun
      rcases hnum with ⟨q, hmodel, hqnext, hqval⟩
      have hfrac_len' : fracD.length = p.2.2.2 := by
        rw [hfrac_len, ← hfracspec']
      have hnfMant : nfMant intD fracD = p.2.1 := by
        unfold nfMant
        rw [← hint_val, hfrac_len]
        have hval' := hvalspec
        have hspec_clean : p.2.1 = mant * 10 ^ (p.1 - (i + 1)) +
            decimalDigitsValue (parserNumberDocSlice d (i + 1) p.1) := by
          simpa using hval'
        have hfracD_is : fracD = parserNumberDocSlice d (i + 1) p.1 := rfl
        rw [hfracD_is]
        exact hspec_clean.symm
      have hnfE10 : nfE10 false none [] fracD =
          -(Int.ofNat p.2.2.2) := by
        unfold nfE10 nfExpVal
        rw [hfrac_len']
        simp
      have hndle : nd ≤ 14 := by omega
      have hnd'_le : p.2.2.1 ≤ 15 :=
        fastNumberFracAux_nd_le d n (n + 1) (i + 1) mant nd 0 p
          (by omega) (by simpa [fastNumberFracLoop] using hloop)
      have hsum_len : intD.length + fracD.length ≤ 15 := by
        rw [← hint_len, hfrac_len', hfracspec', ← hndspec']
        exact hnd'_le
      have hmant_lt : p.2.1 < 2 ^ 53 := by
        have hconcat_dig : ∀ b ∈ intD ++ fracD, 0x30 ≤ b ∧ b ≤ 0x39 := by
          intro b hb
          rcases List.mem_append.mp hb with h | h
          · exact hint_dig b h
          · exact hfrac_dig b h
        have hpow := decimalDigitsValue_lt_pow10 (intD ++ fracD) hconcat_dig
        have hlen := List.length_append (as := intD) (bs := fracD)
        rw [hlen] at hpow
        have hle : 10 ^ (intD.length + fracD.length) ≤ 10 ^ 15 :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 10) hsum_len
        have h10 : (10 : Nat) ^ 15 < 2 ^ 53 := by decide
        have hvalConcat : decimalDigitsValue (intD ++ fracD) = p.2.1 := by
          rw [decimalDigitsValue_append, ← hint_val]
          have hlenf : fracD.length = p.1 - (i + 1) := hfrac_len
          have hval' := hvalspec
          have hspec_clean : p.2.1 = mant * 10 ^ (p.1 - (i + 1)) +
              decimalDigitsValue (parserNumberDocSlice d (i + 1) p.1) := by
            simpa using hval'
          have hfracD_is : fracD = parserNumberDocSlice d (i + 1) p.1 := rfl
          rw [hlenf, hfracD_is]
          exact hspec_clean.symm
        omega
      have hf2 : 2 ≤ p.2.2.2 := by
        -- p.1 ≥ i+3 from same argument as frac nonempty
        have hi2n : i + 2 < n := by
          by_cases hlt : i + 2 < n
          · exact hlt
          · exfalso; apply hnext; exact Or.inl (by omega)
        have hdig2 : ModelFused.isDigit (parserNumberByte d (i + 2)) = true := by
          cases hd : ModelFused.isDigit (parserNumberByte d (i + 2)) with
          | true => rfl
          | false => exact absurd (Or.inr hd) hnext
        have hp1ge : p.1 ≥ i + 3 := by
          by_cases hge : p.1 ≥ i + 3
          · exact hge
          · exfalso
            have hp1ltn : p.1 < n := by omega
            have hstopF := hstop hp1ltn
            by_cases heq1 : p.1 = i + 1
            · rw [heq1] at hstopF; rw [hdig.2] at hstopF; cases hstopF
            · have heq2 : p.1 = i + 2 := by omega
              rw [heq2] at hstopF; rw [hdig2] at hstopF; cases hstopF
        have hfracspec0 : p.2.2.2 = p.1 - (i + 1) := hfracspec'
        omega
      have hf22 : p.2.2.2 ≤ 22 := by
        have := hfrac_len'; have := hsum_len; omega
      have hmulti := fastNumberFinishFloating_multi_model neg p.2.1 p.2.2.2 p.1
        hmant_lt hf2 hf22
      have hfval_model : r.fval =
          (if neg then
            -Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
              (nfE10 false none [] fracD))
           else
            Float.ofModel (Float.Model.ofScientific (nfMant intD fracD)
              (nfE10 false none [] fracD))) := by
        rw [hr_fval]
        rw [hnfMant, hnfE10]
        exact hmulti
      have hparseFloat := parseDecimalFloatList_of_components neg true false
        0x65 none intD fracD [] hint_ne hint_dig hfrac_dig
        (by intro b hb; simp at hb)
        (by intro h; cases h)
        (by intro _; exact hfrac_ne)
        (by intro h; cases h)
        (by simp)
        (by intro h; cases h)
      have hfloat : floatOfDecimalBytes
          (((d.drop start).take (r.end - start)).toList ++ [0]) =
          some r.fval := by
        unfold floatOfDecimalBytes
        rw [hslice_bytes, ByteString.toList_literal]
        rw [hparseFloat]
        rw [hfval_model]
      have hlex_ne : (d.drop start).take (r.end - start) ≠
          ByteString.empty := by
        have hint_pos : 0 < intD.length := by
          cases intD with
          | nil => exact absurd rfl hint_ne
          | cons _ _ => simp
        have hnf_len_pos : 0 <
            (nfLex neg true false 0x65 none intD fracD []).length := by
          simp only [nfLex, List.length_append]
          omega
        intro hempty
        have hto : ((d.drop start).take (r.end - start)).toList = [] := by
          simpa [hempty]
        have hparR : parserNumberDocSlice d start r.end =
            nfLex neg true false 0x65 none intD fracD [] := by
          rw [hr_end]; exact hpar
        rw [show ((d.drop start).take (r.end - start)).toList =
          parserNumberDocSlice d start r.end from rfl, hparR] at hto
        have hlen := congrArg List.length hto
        rw [List.length_nil] at hlen
        omega
      exact ⟨fracD, q, hrendgt, hrendn, hrun, hlex_ne, hfrac_ne, hfrac_dig,
        hslice_bytes, hfval_model, hfloat, hmodel, hqnext, hqval⟩

private theorem fastNumberFinish_integer_eq {ops : FloatPrimitiveOps}
    {d : Bytes} {n : Nat} {neg : Bool} {mant nd i : Nat} {r : FastNumber}
    (h : fastNumberFinish ops d n neg mant nd i = r)
    (hk : r.kind = .integer) :
    ¬ (i < n ∧ parserNumberByte d i = 0x2E) ∧
    ¬ ((if i < n then parserNumberByte d i else 0) = 0x65 ∨
       (if i < n then parserNumberByte d i else 0) = 0x45) ∧
    ¬ (i < n ∧ ModelFused.isRunEnd
        (if i < n then parserNumberByte d i else 0) = false) ∧
    r.end = i ∧
    r.ival = (if neg then -Int.ofNat mant else Int.ofNat mant) ∧
    r.fval = 0 := by
  unfold fastNumberFinish at h
  by_cases hdot : i < n ∧ parserNumberByte d i = 0x2E
  · rw [if_pos hdot] at h
    try dsimp only at h
    exfalso
    by_cases h1 : i + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i + 1)) = false
    · rw [if_pos h1] at h
      rw [← h] at hk
      simp [FastNumber.none] at hk
    · rw [if_neg h1] at h
      by_cases h2 : nd ≥ 15
      · rw [if_pos h2] at h
        rw [← h] at hk
        simp [FastNumber.none] at hk
      · rw [if_neg h2] at h
        by_cases h3 : i + 1 + 1 ≥ n ∨
            ModelFused.isDigit (parserNumberByte d (i + 1 + 1)) = false
        · rw [if_pos h3] at h
          try dsimp only at h
          by_cases hlt : i + 1 + 1 < n
          · rw [if_pos hlt] at h
            by_cases h4 : parserNumberByte d (i + 1 + 1) = 0x65 ∨
                parserNumberByte d (i + 1 + 1) = 0x45
            · rw [if_pos h4] at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
            · rw [if_neg h4] at h
              by_cases h5 : i + 1 + 1 < n ∧
                  ModelFused.isRunEnd (parserNumberByte d (i + 1 + 1)) = false
              · rw [if_pos h5] at h
                rw [← h] at hk
                simp [FastNumber.none] at hk
              · rw [if_neg h5] at h
                rw [← h] at hk
                simp [fastNumberFinishFloating] at hk
          · rw [if_neg hlt] at h
            have hzero : ¬ ((0 : UInt8) = 0x65 ∨ (0 : UInt8) = 0x45) := by
              decide
            rw [if_neg hzero] at h
            rw [if_neg (fun hb : i + 1 + 1 < n ∧
                ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at h
            rw [← h] at hk
            simp [fastNumberFinishFloating] at hk
        · rw [if_neg h3] at h
          cases hloop : fastNumberFracLoop d n (i + 1) mant nd 0 with
          | none =>
              rw [hloop] at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
          | some p =>
              rw [hloop] at h
              try dsimp only at h
              by_cases hlt : p.1 < n
              · rw [if_pos hlt] at h
                by_cases h4 : parserNumberByte d p.1 = 0x65 ∨
                    parserNumberByte d p.1 = 0x45
                · rw [if_pos h4] at h
                  rw [← h] at hk
                  simp [FastNumber.none] at hk
                · rw [if_neg h4] at h
                  by_cases h5 : p.1 < n ∧
                      ModelFused.isRunEnd (parserNumberByte d p.1) = false
                  · rw [if_pos h5] at h
                    rw [← h] at hk
                    simp [FastNumber.none] at hk
                  · rw [if_neg h5] at h
                    rw [← h] at hk
                    simp [fastNumberFinishFloating] at hk
              · rw [if_neg hlt] at h
                have hzero : ¬ ((0 : UInt8) = 0x65 ∨ (0 : UInt8) = 0x45) := by
                  decide
                rw [if_neg hzero] at h
                rw [if_neg (fun hb : p.1 < n ∧
                    ModelFused.isRunEnd (0 : UInt8) = false => hlt hb.1)] at h
                rw [← h] at hk
                simp [fastNumberFinishFloating] at hk
  · rw [if_neg hdot] at h
    try dsimp only at h
    by_cases hE : (if i < n then parserNumberByte d i else 0) = 0x65 ∨
        (if i < n then parserNumberByte d i else 0) = 0x45
    · rw [if_pos hE] at h
      rw [← h] at hk
      simp [FastNumber.none] at hk
    · rw [if_neg hE] at h
      by_cases hR : i < n ∧ ModelFused.isRunEnd
          (if i < n then parserNumberByte d i else 0) = false
      · rw [if_pos hR] at h
        rw [← h] at hk
        simp [FastNumber.none] at hk
      · rw [if_neg hR] at h
        cases h
        exact ⟨hdot, hE, hR, rfl, rfl, rfl⟩

private theorem fastNumberAtSource_integer_denotes
    {d : Bytes} {n start : Nat} {r : FastNumber}
    (hn : n = d.size) (hstart : start < n)
    (h : fastNumberAtSource d n start = r)
    (hk : r.kind = .integer) :
    ∃ (neg : Bool) (intD : List UInt8) (p : ModelFused.Parsed start),
      r.end > start ∧ r.end ≤ n ∧
      RunEndAt d r.end ∧
      intD ≠ [] ∧
      (∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      intD.length ≤ 18 ∧
      (intD.head? = some 0x30 → intD.length = 1) ∧
      IntPart (ByteString.literal intD) ∧
      (d.drop start).take (r.end - start) =
        ByteString.literal (nfLex neg false false 0x65 none intD [] []) ∧
      r.ival = (if neg then -Int.ofNat (decimalDigitsValue intD)
                 else Int.ofNat (decimalDigitsValue intD)) ∧
      -(Int.ofNat (2 ^ 63)) ≤ r.ival ∧ r.ival < Int.ofNat (2 ^ 63) ∧
      ModelFused.numberAt d start = .done p ∧
      p.next = r.end ∧
      p.value = .number ((d.drop start).take (r.end - start)) ∧
      parseDecimalLong
        (((d.drop start).take (r.end - start)).toList ++ [0]) = .ok r.ival := by
  unfold fastNumberAtSource at h
  unfold fastNumberAtWithOps at h
  try dsimp only at h
  generalize hnegdef : decide (parserNumberByte d start = 0x2D) = neg at h
  generalize hi0def :
    (if parserNumberByte d start = 0x2D then start + 1 else start) = i0 at h
  have hi0_eq : i0 =
      (if parserNumberByte d start = 0x2D then start + 1 else start) :=
    hi0def.symm
  have hneg_eq : neg = decide (parserNumberByte d start = 0x2D) :=
    hnegdef.symm
  have hi0_ge : start ≤ i0 := by
    rw [hi0_eq]
    by_cases hb : parserNumberByte d start = 0x2D
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  have hi0_le : i0 ≤ start + 1 := by
    rw [hi0_eq]
    by_cases hb : parserNumberByte d start = 0x2D
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  have hi0d_le : i0 ≤ d.size := by
    rw [← hn]; omega
  split at h
  · rw [← h] at hk
    simp [FastNumber.none] at hk
  · rename_i hlt0
    have hi0lt : i0 < n := by omega
    split at h
    · rw [← h] at hk
      simp [FastNumber.none] at hk
    · rename_i hle39
      split at h
      · rename_i hc0zero
        split at h
        · rw [← h] at hk
          simp [FastNumber.none] at hk
        · rename_i hnotdigit
          have hfin := fastNumberFinish_integer_eq h hk
          rcases hfin with ⟨hnotdot, hE, hR, hend, hival, hfval⟩
          have hendeq : r.end = i0 + 1 := hend
          have hi1n : i0 + 1 ≤ n := by omega
          have hi0d : i0 < d.size := by rw [← hn]; exact hi0lt
          let intD := parserNumberDocSlice d i0 (i0 + 1)
          have hs1 : parserNumberDocSlice d i0 (i0 + 1) = [0x30] := by
            have hsingle := parserNumberDocSlice_single d hi0d
            rw [hc0zero] at hsingle
            exact hsingle
          have hintD_eq : intD = [0x30] := hs1
          have hint_ne : intD ≠ [] := by rw [hintD_eq]; simp
          have hint_len : intD.length = 1 := by rw [hintD_eq]; rfl
          have hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39 := by
            intro b hb; rw [hintD_eq] at hb; simp at hb
            subst b; constructor <;> decide
          have hint_zero : intD.head? = some 0x30 → intD.length = 1 :=
            fun _ => hint_len
          have hint_part : IntPart (ByteString.literal intD) :=
            intPart_literal_of_digit_list intD hint_ne hint_dig hint_zero
          have hval_dec : r.ival =
              (if neg then -Int.ofNat (decimalDigitsValue intD)
               else Int.ofNat (decimalDigitsValue intD)) := by
            rw [hival]
            have h0 : decimalDigitsValue intD = 0 := by
              rw [hintD_eq]; rfl
            rw [h0]
          have hval_zero : r.ival = 0 := by
            have h0 : decimalDigitsValue intD = 0 := by
              rw [hintD_eq]; rfl
            rw [hval_dec, h0]
            cases neg <;> simp
          have hrange : -(Int.ofNat (2 ^ 63)) ≤ r.ival ∧
              r.ival < Int.ofNat (2 ^ 63) := by
            rw [hval_zero]
            constructor
            · have hle0 : -(Int.ofNat (2 ^ 63)) ≤ 0 := by
                have hpos : (0 : Int) ≤ Int.ofNat (2 ^ 63) :=
                  Int.natCast_nonneg _
                omega
              exact hle0
            · exact Int.natCast_pos.mpr (by decide)
          have hrendn : r.end ≤ n := by omega
          have hrun : RunEndAt d r.end := by
            have hRr := hR
            rw [← hendeq] at hRr
            by_cases hlt : r.end < n
            · right
              have htail : (if r.end < n then parserNumberByte d r.end else 0) =
                  parserNumberByte d r.end := by rw [if_pos hlt]
              rw [htail] at hRr
              have htrue : ModelFused.isRunEnd (parserNumberByte d r.end) = true := by
                cases hb : ModelFused.isRunEnd (parserNumberByte d r.end) with
                | true => rfl
                | false => exact absurd ⟨hlt, hb⟩ hRr
              have hlt' : r.end < d.size := by rw [← hn]; exact hlt
              exact ⟨parserNumberByte d r.end,
                parserNumberByte_getElem? hlt', htrue⟩
            · left
              have heq : r.end = d.size := by rw [← hn]; omega
              have hnone : d[r.end]? = none := by
                rw [heq]
                exact bytes_getElem?_none_of_size_le (Nat.le_refl d.size)
              exact hnone
          have hpar : parserNumberDocSlice d start r.end =
              nfLex neg false false 0x65 none intD [] [] := by
            by_cases hb : parserNumberByte d start = 0x2D
            · have hnegt : neg = true := by rw [hneg_eq, hb]; rfl
              have hi0eq : i0 = start + 1 := by rw [hi0_eq, if_pos hb]
              have happend := parserNumberDocSlice_append d (i0 := start)
                (i := i0) (i' := r.end) (by omega) (by omega)
              have hsstart : parserNumberDocSlice d start i0 =
                  [parserNumberByte d start] := by
                have hsingle := parserNumberDocSlice_single d
                  (by rw [← hn]; exact hstart)
                have hieq : i0 = start + 1 := hi0eq
                rw [hieq]
                exact hsingle
              have hs_int : parserNumberDocSlice d i0 r.end = intD := by
                dsimp [intD]
                rw [hendeq]
              rw [happend, hsstart, hs_int, hb, hnegt]
              simp [nfLex, nfSignList, nfFracPart, nfExpPart]
            · have hnegf : neg = false := by
                rw [hneg_eq]
                simp [hb]
              have hi0eq : i0 = start := by
                rw [hi0_eq]
                simp [hb]
              have hs_int : parserNumberDocSlice d start r.end = intD := by
                dsimp [intD]
                rw [hendeq, hi0eq]
              rw [hs_int, hnegf]
              simp [nfLex, nfSignList, nfFracPart, nfExpPart]
          have hslice_bytes : (d.drop start).take (r.end - start) =
              ByteString.literal
                (nfLex neg false false 0x65 none intD [] []) := by
            have hx := (ByteString.literal_toList
              ((d.drop start).take (r.end - start))).symm
            rw [show ((d.drop start).take (r.end - start)).toList =
              parserNumberDocSlice d start r.end from rfl, hpar] at hx
            exact hx
          have hnum := numberAt_done_of_components
            (d := d) (start := start) (stop := r.end) (by omega)
            (by rw [← hn]; exact hrendn) neg false false 0x65 none intD [] []
            hslice_bytes hint_part
            (by intro b hb; simp at hb)
            (by intro h; cases h)
            (by intro h; cases h)
            (by simp)
            (by intro h; cases h)
            (by intro b hb; simp at hb) hrun
          rcases hnum with ⟨p, hmodel, hpnext, hpval⟩
          have hlong : parseDecimalLong
              (((d.drop start).take (r.end - start)).toList ++ [0]) =
              .ok r.ival := by
            have hlex_toList : ((d.drop start).take (r.end - start)).toList =
                nfLex neg false false 0x65 none intD [] [] := by
              rw [hslice_bytes, ByteString.toList_literal]
            rw [hlex_toList]
            have hlen_le : intD.length ≤ maxDecimalDigits := by
              unfold maxDecimalDigits; omega
            cases neg with
            | false =>
                have hnf : nfLex false false false 0x65 none intD [] [] =
                    intD := by
                  simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                rw [hnf, parseDecimalLong_of_digits hint_ne hint_dig hlen_le]
                rw [hval_dec]
                simp
            | true =>
                have hnf : nfLex true false false 0x65 none intD [] [] =
                    0x2D :: intD := by
                  simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                rw [hnf, parseDecimalLong_neg_digits hint_ne hint_dig hlen_le]
                rw [hval_dec]
                simp
          exact ⟨neg, intD, p, by omega, hrendn, hrun, hint_ne,
            hint_dig, by rw [hintD_eq]; decide, hint_zero, hint_part,
            hslice_bytes, hval_dec, hrange.1, hrange.2, hmodel, hpnext, hpval,
            hlong⟩
      · rename_i hnlt31
        split at h
        · rename_i hge31
          generalize hresdef :
            (if i0 + 8 ≤ n then
              let dr := digitRun (loadU64LE d i0)
              let mant := (digitValue dr.x dr.len).toNat
              let nd := dr.len
              let i := i0 + dr.len
              if dr.len = 8 then fastNumberMoreLoop d n i mant nd
              else some (mant, nd, i)
            else fastNumberScalarLoop d n i0 0 0) = res at h
          cases res with
          | none =>
              try dsimp only at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
          | some p =>
              try dsimp only at h
              have hc0_le39 : parserNumberByte d i0 ≤ 0x39 := by
                by_cases hle : parserNumberByte d i0 ≤ 0x39
                · exact hle
                · exfalso
                  apply hle39
                  show (0x39 : UInt8) < parserNumberByte d i0
                  rw [UInt8.lt_iff_toNat_lt]
                  rw [UInt8.le_iff_toNat_le] at hle
                  simpa using (show (0x39 : UInt8).toNat <
                    (parserNumberByte d i0).toNat by omega)
              have hb30 : (0x30 : UInt8) ≤ parserNumberByte d i0 := by
                rw [UInt8.le_iff_toNat_le]
                have h31' := UInt8.le_iff_toNat_le.mp hge31
                simp only [UInt8.toNat_ofNat] at h31' ⊢
                omega
              have hd0 : ModelFused.isDigit (parserNumberByte d i0) = true :=
                (parserNumberByte_isDigit_iff _).mpr ⟨hb30, hc0_le39⟩
              have hrspec := fastNumberAtRaw_res_spec d n i0 p hn
                (by omega) hi0lt hd0 (by simpa using hresdef)
              rcases hrspec with ⟨hpos, hhi, hndle, hnd, hdigs, hstop, hval⟩
              have hfin := fastNumberFinish_integer_eq h hk
              rcases hfin with ⟨hnotdot, hE, hR, hend, hival, hfval⟩
              have hendeq : r.end = p.2.2 := hend
              let intD := parserNumberDocSlice d i0 p.2.2
              have hstopSize : i0 + (p.2.2 - i0) ≤ d.size := by
                rw [show i0 + (p.2.2 - i0) = p.2.2 by omega, ← hn]; exact hhi
              have hint_len : intD.length = p.2.2 - i0 :=
                parserNumberDocSlice_length_eq d (by rw [← hn]; exact hhi)
              have hint_ne : intD ≠ [] := by
                intro hnil
                have hlen := hint_len
                rw [hnil] at hlen
                simp at hlen
                omega
              have hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39 := by
                intro b hb
                dsimp only [intD] at hb
                have hslice := parserNumberDocSlice_eq_map d
                  (start := i0) (stop := p.2.2) (by rw [← hn]; exact hhi)
                rw [hslice] at hb
                rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
                have hkr : k < p.2.2 - i0 := List.mem_range.mp hk
                have htrue := hdigs (i0 + k) (by omega) (by omega)
                exact (parserNumberByte_isDigit_iff _).mp htrue
              have hint_zero : intD.head? = some 0x30 → intD.length = 1 := by
                intro hhd
                have hhead := parserNumberDocSlice_head? d (by omega)
                  (by rw [← hn]; exact hhi)
                rw [hhead] at hhd
                have hbyte : parserNumberByte d i0 = 0x30 :=
                  Option.some.inj hhd
                have hle31 : (0x31 : UInt8) ≤ 0x30 := by
                  rw [← hbyte]; exact hge31
                exact absurd hle31 (by decide)
              have hint_zero' : intD.head? = some 0x30 → intD.length = 1 :=
                hint_zero
              have hint_part : IntPart (ByteString.literal intD) :=
                intPart_literal_of_digit_list intD hint_ne hint_dig hint_zero
              have hval_dec : r.ival =
                  (if neg then -Int.ofNat (decimalDigitsValue intD)
                   else Int.ofNat (decimalDigitsValue intD)) := by
                rw [hival, hval]
              have hpow : decimalDigitsValue intD < 10 ^ intD.length :=
                decimalDigitsValue_lt_pow10 intD hint_dig
              have hlen18 : intD.length ≤ 18 := by
                rw [hint_len]
                rw [← hnd]
                exact hndle
              have hlt63 : decimalDigitsValue intD < 2 ^ 63 := by
                have hpow10 : 10 ^ intD.length ≤ 10 ^ 18 :=
                  Nat.pow_le_pow_right (by decide) hlen18
                have hpow18 : (10 : Nat) ^ 18 < 2 ^ 63 := by decide
                omega
              have hrange : -(Int.ofNat (2 ^ 63)) ≤ r.ival ∧
                  r.ival < Int.ofNat (2 ^ 63) := by
                rw [hval_dec]
                by_cases hb : neg
                · rw [if_pos hb]
                  constructor
                  · have hmle : Int.ofNat (decimalDigitsValue intD) ≤
                        Int.ofNat (2 ^ 63) :=
                      Int.ofNat_le.mpr (Nat.le_of_lt hlt63)
                    omega
                  · have hnonneg : (0 : Int) ≤
                        Int.ofNat (decimalDigitsValue intD) :=
                      Int.natCast_nonneg _
                    have hpos2 : (0 : Int) < Int.ofNat (2 ^ 63) :=
                      Int.natCast_pos.mpr (by decide)
                    omega
                · rw [if_neg hb]
                  constructor
                  · have hzero_le : (0 : Int) ≤
                        Int.ofNat (decimalDigitsValue intD) :=
                      Int.natCast_nonneg _
                    have hneg2 : -(Int.ofNat (2 ^ 63)) ≤ 0 := by
                      have hpos : (0 : Int) ≤ Int.ofNat (2 ^ 63) :=
                        Int.natCast_nonneg _
                      omega
                    omega
                  · exact Int.ofNat_lt.mpr hlt63
              have hrendn : r.end ≤ n := by omega
              have hrun : RunEndAt d r.end := by
                have hRr := hR
                rw [← hendeq] at hRr
                by_cases hlt : r.end < n
                · right
                  have htail : (if r.end < n then parserNumberByte d r.end else 0) =
                      parserNumberByte d r.end := by rw [if_pos hlt]
                  rw [htail] at hRr
                  have htrue : ModelFused.isRunEnd (parserNumberByte d r.end) = true := by
                    cases hb : ModelFused.isRunEnd (parserNumberByte d r.end) with
                    | true => rfl
                    | false => exact absurd ⟨hlt, hb⟩ hRr
                  have hlt' : r.end < d.size := by rw [← hn]; exact hlt
                  exact ⟨parserNumberByte d r.end,
                    parserNumberByte_getElem? hlt', htrue⟩
                · left
                  have heq : r.end = d.size := by rw [← hn]; omega
                  have hnone : d[r.end]? = none := by
                    rw [heq]
                    exact bytes_getElem?_none_of_size_le (Nat.le_refl d.size)
                  exact hnone
              have hpar : parserNumberDocSlice d start r.end =
                  nfLex neg false false 0x65 none intD [] [] := by
                by_cases hb : parserNumberByte d start = 0x2D
                · have hnegt : neg = true := by rw [hneg_eq, hb]; rfl
                  have hi0eq : i0 = start + 1 := by rw [hi0_eq, if_pos hb]
                  have happend := parserNumberDocSlice_append d (i0 := start)
                    (i := i0) (i' := r.end) (by omega) (by omega)
                  have hsstart : parserNumberDocSlice d start i0 =
                      [parserNumberByte d start] := by
                    have hsingle := parserNumberDocSlice_single d
                      (by rw [← hn]; exact hstart)
                    rw [hi0eq]
                    exact hsingle
                  have hs_int : parserNumberDocSlice d i0 r.end = intD := by
                    dsimp [intD]
                    rw [hendeq]
                  rw [happend, hsstart, hs_int, hb, hnegt]
                  simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                · have hnegf : neg = false := by
                    rw [hneg_eq]
                    simp [hb]
                  have hi0eq : i0 = start := by
                    rw [hi0_eq]
                    simp [hb]
                  have hs_int : parserNumberDocSlice d start r.end = intD := by
                    dsimp [intD]
                    rw [hendeq, hi0eq]
                  rw [hs_int, hnegf]
                  simp [nfLex, nfSignList, nfFracPart, nfExpPart]
              have hslice_bytes : (d.drop start).take (r.end - start) =
                  ByteString.literal
                    (nfLex neg false false 0x65 none intD [] []) := by
                have hx := (ByteString.literal_toList
                  ((d.drop start).take (r.end - start))).symm
                rw [show ((d.drop start).take (r.end - start)).toList =
                  parserNumberDocSlice d start r.end from rfl, hpar] at hx
                exact hx
              have hnum := numberAt_done_of_components
                (d := d) (start := start) (stop := r.end) (by omega)
                (by rw [← hn]; exact hrendn) neg false false 0x65 none intD [] []
                hslice_bytes hint_part
                (by intro b hb; simp at hb)
                (by intro h; cases h)
                (by intro h; cases h)
                (by simp)
                (by intro h; cases h)
                (by intro b hb; simp at hb) hrun
              rcases hnum with ⟨q, hmodel, hqnext, hqval⟩
              have hlong : parseDecimalLong
                  (((d.drop start).take (r.end - start)).toList ++ [0]) =
                  .ok r.ival := by
                have hlex_toList : ((d.drop start).take (r.end - start)).toList =
                    nfLex neg false false 0x65 none intD [] [] := by
                  rw [hslice_bytes, ByteString.toList_literal]
                rw [hlex_toList]
                have hlen_le : intD.length ≤ maxDecimalDigits := by
                  unfold maxDecimalDigits; omega
                cases neg with
                | false =>
                    have hnf : nfLex false false false 0x65 none intD [] [] =
                        intD := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    rw [hnf, parseDecimalLong_of_digits hint_ne hint_dig hlen_le]
                    rw [hval_dec]
                    simp
                | true =>
                    have hnf : nfLex true false false 0x65 none intD [] [] =
                        0x2D :: intD := by
                      simp [nfLex, nfSignList, nfFracPart, nfExpPart]
                    rw [hnf, parseDecimalLong_neg_digits hint_ne hint_dig hlen_le]
                    rw [hval_dec]
                    simp
              exact ⟨neg, intD, q, by omega, hrendn, hrun, hint_ne,
                hint_dig, by rw [hint_len, ← hnd]; exact hndle, hint_zero',
                hint_part, hslice_bytes, hval_dec, hrange.1, hrange.2,
                hmodel, hqnext, hqval, hlong⟩
        · rw [← h] at hk
          simp [FastNumber.none] at hk

private theorem fastNumberAtSource_floating_denotes
    {d : Bytes} {n start : Nat} {r : FastNumber}
    (hn : n = d.size) (hstart : start < n)
    (h : fastNumberAtSource d n start = r)
    (hk : r.kind = .floating) :
    ∃ (intD fracD : List UInt8) (q : ModelFused.Parsed start),
      r.end > start ∧ r.end ≤ n ∧ RunEndAt d r.end ∧
      (d.drop start).take (r.end - start) ≠ ByteString.empty ∧
      floatOfDecimalBytes
        (((d.drop start).take (r.end - start)).toList ++ [0]) =
          some r.fval ∧
      ModelFused.numberAt d start = .done q ∧ q.next = r.end ∧
      q.value = .number ((d.drop start).take (r.end - start)) := by
  unfold fastNumberAtSource at h
  unfold fastNumberAtWithOps at h
  try dsimp only at h
  generalize hnegdef : decide (parserNumberByte d start = 0x2D) = neg at h
  generalize hi0def :
    (if parserNumberByte d start = 0x2D then start + 1 else start) = i0 at h
  have hi0_eq : i0 =
      (if parserNumberByte d start = 0x2D then start + 1 else start) :=
    hi0def.symm
  have hneg_eq : neg = decide (parserNumberByte d start = 0x2D) :=
    hnegdef.symm
  have hi0_ge : start ≤ i0 := by
    rw [hi0_eq]
    by_cases hb : parserNumberByte d start = 0x2D
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  have hi0d : start < d.size := by rw [← hn]; exact hstart
  split at h
  · rw [← h] at hk
    simp [FastNumber.none] at hk
  · rename_i hlt0
    have hi0lt : i0 < n := by omega
    split at h
    · rw [← h] at hk
      simp [FastNumber.none] at hk
    · rename_i hle39
      split at h
      · rename_i hc0zero
        split at h
        · rw [← h] at hk
          simp [FastNumber.none] at hk
        · rename_i hnotdigit
          let intD := parserNumberDocSlice d i0 (i0 + 1)
          have hi0d' : i0 < d.size := by rw [← hn]; exact hi0lt
          have hintD_eq : intD = [0x30] := by
            have hsingle := parserNumberDocSlice_single d (i := i0) hi0d'
            rw [hc0zero] at hsingle
            exact hsingle
          have hint_ne : intD ≠ [] := by rw [hintD_eq]; simp
          have hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39 := by
            intro b hb; rw [hintD_eq] at hb; simp at hb
            subst b; constructor <;> decide
          have hint_zero : intD.head? = some 0x30 → intD.length = 1 := by
            intro _; rw [hintD_eq]; rfl
          have hint_part : IntPart (ByteString.literal intD) :=
            intPart_literal_of_digit_list intD hint_ne hint_dig hint_zero
          have hint_val : (0 : Nat) = decimalDigitsValue intD := by
            rw [hintD_eq]; rfl
          have hint_len : (1 : Nat) = intD.length := by
            rw [hintD_eq]; rfl
          have hprefix : parserNumberDocSlice d start (i0 + 1) =
              nfSignList neg ++ intD :=
            parserNumberDocSlice_prefix_sign (d := d) (start := start)
              (i0 := i0) (i := i0 + 1) (neg := neg)
              hi0_eq hneg_eq hi0_ge (by omega) hi0d
          have hres := fastNumberFinish_floating_denotes
            (d := d) (n := n) (start := start) (neg := neg)
            (i0 := i0) (i := i0 + 1) (mant := 0) (nd := 1)
            (intD := intD) (r := r) hn hstart hprefix (by omega)
            hint_ne hint_dig hint_zero hint_part hint_val hint_len
            (by omega) h hk
          rcases hres with ⟨fracD, q, hgt, hle, hrun, hlex_ne, hfrac_ne,
            hfrac_dig, hslice_bytes, hfval_model, hfloat, hmodel,
            hqnext, hqval⟩
          exact ⟨intD, fracD, q, hgt, hle, hrun, hlex_ne, hfloat,
            hmodel, hqnext, hqval⟩
      · split at h
        · rename_i hge31
          generalize hresdef :
            (if i0 + 8 ≤ n then
              let dr := digitRun (loadU64LE d i0)
              let mant := (digitValue dr.x dr.len).toNat
              let nd := dr.len
              let i := i0 + dr.len
              if dr.len = 8 then fastNumberMoreLoop d n i mant nd
              else some (mant, nd, i)
            else fastNumberScalarLoop d n i0 0 0) = res at h
          cases res with
          | none =>
              try dsimp only at h
              rw [← h] at hk
              simp [FastNumber.none] at hk
          | some p =>
              try dsimp only at h
              have hc0_le39 : parserNumberByte d i0 ≤ 0x39 := by
                by_cases hle : parserNumberByte d i0 ≤ 0x39
                · exact hle
                · exfalso
                  apply hle39
                  show (0x39 : UInt8) < parserNumberByte d i0
                  rw [UInt8.lt_iff_toNat_lt]
                  rw [UInt8.le_iff_toNat_le] at hle
                  simpa using (show (0x39 : UInt8).toNat <
                    (parserNumberByte d i0).toNat by omega)
              have hb30 : (0x30 : UInt8) ≤ parserNumberByte d i0 := by
                rw [UInt8.le_iff_toNat_le]
                have h31' := UInt8.le_iff_toNat_le.mp hge31
                simp only [UInt8.toNat_ofNat] at h31' ⊢
                omega
              have hd0 : ModelFused.isDigit (parserNumberByte d i0) = true :=
                (parserNumberByte_isDigit_iff _).mpr ⟨hb30, hc0_le39⟩
              have hrspec := fastNumberAtRaw_res_spec d n i0 p hn
                (by omega) hi0lt hd0 (by simpa using hresdef)
              rcases hrspec with ⟨hpos, hhi, hndle, hnd, hdigs, hstop, hval⟩
              let intD := parserNumberDocSlice d i0 p.2.2
              have hint_len : p.2.1 = intD.length := by
                dsimp only [intD]
                rw [parserNumberDocSlice_length_eq d
                  (by rw [← hn]; exact hhi)]
                exact hnd
              have hint_ne : intD ≠ [] := by
                dsimp only [intD]
                exact parserNumberDocSlice_ne_nil d
                  (by omega) (by rw [← hn]; exact hhi)
              have hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39 := by
                intro b hb
                dsimp only [intD] at hb
                have hslice := parserNumberDocSlice_eq_map d
                  (start := i0) (stop := p.2.2) (by rw [← hn]; exact hhi)
                rw [hslice] at hb
                rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
                have hkr : k < p.2.2 - i0 := List.mem_range.mp hk
                have htrue := hdigs (i0 + k) (by omega) (by omega)
                exact (parserNumberByte_isDigit_iff _).mp htrue
              have hint_zero : intD.head? = some 0x30 → intD.length = 1 := by
                intro hhd
                have hhead := parserNumberDocSlice_head? d (by omega)
                  (by rw [← hn]; exact hhi)
                rw [hhead] at hhd
                have hbyte : parserNumberByte d i0 = 0x30 :=
                  Option.some.inj hhd
                have hle31 : (0x31 : UInt8) ≤ 0x30 := by
                  rw [← hbyte]; exact hge31
                exact absurd hle31 (by decide)
              have hint_part : IntPart (ByteString.literal intD) :=
                intPart_literal_of_digit_list intD hint_ne hint_dig hint_zero
              have hint_val : p.1 = decimalDigitsValue intD := hval
              have hprefix : parserNumberDocSlice d start p.2.2 =
                  nfSignList neg ++ intD :=
                parserNumberDocSlice_prefix_sign (d := d) (start := start)
                  (i0 := i0) (i := p.2.2) (neg := neg)
                  hi0_eq hneg_eq hi0_ge (by omega) hi0d
              have hres := fastNumberFinish_floating_denotes
                (d := d) (n := n) (start := start) (neg := neg)
                (i0 := i0) (i := p.2.2) (mant := p.1) (nd := p.2.1)
                (intD := intD) (r := r) hn hstart hprefix (by omega)
                hint_ne hint_dig hint_zero hint_part hint_val hint_len
                hhi h hk
              rcases hres with ⟨fracD, q, hgt, hle, hrun, hlex_ne, hfrac_ne,
                hfrac_dig, hslice_bytes, hfval_model, hfloat, hmodel,
                hqnext, hqval⟩
              exact ⟨intD, fracD, q, hgt, hle, hrun, hlex_ne, hfloat,
                hmodel, hqnext, hqval⟩
        · rw [← h] at hk
          simp [FastNumber.none] at hk

private theorem parserNumberSlice_take_eq_literal (d : Bytes) (start stop : Nat) :
    (d.drop start).take (stop - start) =
      ByteString.literal (parserNumberDocSlice d start stop) := by
  apply ByteString.eq_of_toList_eq
  simp [parserNumberDocSlice, ByteString.toList_literal]

private theorem parserNumberScalarBound (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd ov, i ≤ n → n < fuel + i →
      (ov = true →
        (parseNumberGeneralScalarAux d n fuel i mant nd ov).overflow = true) ∧
      (ov = false → mant ≤ u64Max → mant < 10 ^ nd →
        let r := parseNumberGeneralScalarAux d n fuel i mant nd ov
        r.overflow = false → r.mant ≤ u64Max ∧ r.mant < 10 ^ r.nd) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov hi hfuel
      refine ⟨?_, ?_⟩
      · intro hov
        simpa [parseNumberGeneralScalarAux] using hov
      · intro hov hm hlt
        exact fun _ => ⟨hm, hlt⟩
  | succ fuel ih =>
      intro i mant nd ov hi hfuel
      unfold parseNumberGeneralScalarAux
      by_cases hltn : i < n
      · rw [if_pos hltn]
        try dsimp only
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig]
          try dsimp only
          generalize hdg : (parserNumberByte d i).toNat - 0x30 = dg
          generalize hp :
            (if nd < 19 then (mant * 10 + dg, ov)
             else if ov = false then
               if mant > (u64Max - dg) / 10 then (mant, true)
               else (mant * 10 + dg, false)
             else (mant, ov)) = p
          have hrec := ih (i + 1) p.1 (nd + 1) p.2 (by omega) (by omega)
          constructor
          · intro hov
            have hp2 : p.2 = true := by
              rw [← hp]
              by_cases h19 : nd < 19
              · simp [h19, hov]
              · simp only [h19, if_false]
                simp [hov]
            exact hrec.1 hp2
          · intro hovf hmle hlt
            intro hrf
            have hdg9 : dg ≤ 9 := by
              have hb := (parserNumberByte_isDigit_nat_iff _).mp hdig
              omega
            have hp2f : p.2 = false := by
              by_cases hp2t : p.2 = true
              · have hout := hrec.1 hp2t
                rw [hout] at hrf
                cases hrf
              · cases h2 : p.2 with
                | false => rfl
                | true => exact absurd h2 hp2t
            have hp2fE :
                (if nd < 19 then (mant * 10 + dg, ov)
                 else if ov = false then
                   if mant > (u64Max - dg) / 10 then (mant, true)
                   else (mant * 10 + dg, false)
                 else (mant, ov)).2 = false := by
              rw [hp]
              exact hp2f
            have hp_eq : p.1 = mant * 10 + dg ∧ p.2 = false := by
              rw [← hp]
              by_cases h19 : nd < 19
              · simp [h19, hovf]
              · simp only [h19, if_false, hovf]
                by_cases hg : mant > (u64Max - dg) / 10
                · have hcontra : (true : Bool) = false := by
                    simpa [h19, if_false, hovf, if_true, hg] using hp2fE
                  simp at hcontra
                · simp [h19, hovf, hg]
            have hp1_lt : p.1 < 10 ^ (nd + 1) := by
              rw [hp_eq.1]
              calc
                mant * 10 + dg ≤ mant * 10 + 9 :=
                  Nat.add_le_add_left hdg9 _
                _ < mant * 10 + 10 := by omega
                _ = (mant + 1) * 10 := by
                  rw [Nat.add_mul, Nat.one_mul]
                _ ≤ 10 ^ nd * 10 :=
                  Nat.mul_le_mul_right 10 (Nat.succ_le_of_lt hlt)
                _ = 10 ^ (nd + 1) := by rw [Nat.pow_succ]
            have hp1_le : p.1 ≤ u64Max := by
              rw [hp_eq.1]
              by_cases h19 : nd < 19
              · have hlepow : 10 ^ (nd + 1) ≤ 10 ^ 19 :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                have hu : 10 ^ 19 ≤ u64Max := by decide
                omega
              · have hgate : ¬ mant > (u64Max - dg) / 10 := by
                  intro hg
                  have hcontra : (true : Bool) = false := by
                    simpa [h19, if_false, hovf, if_true, hg] using hp2fE
                  simp at hcontra
                have hle : mant ≤ (u64Max - dg) / 10 :=
                  Nat.le_of_not_gt hgate
                have hmul : mant * 10 ≤ ((u64Max - dg) / 10) * 10 :=
                  Nat.mul_le_mul_right 10 hle
                have hdiv : ((u64Max - dg) / 10) * 10 ≤ u64Max - dg :=
                  Nat.div_mul_le_self _ _
                have hu64 : 9 ≤ u64Max := by decide
                omega
            exact hrec.2 hp2f hp1_le hp1_lt hrf
        · rw [if_neg hdig]
          dsimp only
          exact ⟨fun hov => hov, fun _ hm hlt _ => ⟨hm, hlt⟩⟩
      · rw [if_neg hltn]
        dsimp only
        exact ⟨fun hov => hov, fun _ hm hlt _ => ⟨hm, hlt⟩⟩

private theorem parserNumberFracBound (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i mant nd ov frac, i ≤ n → n < fuel + i →
      (ov = true →
        (parseNumberGeneralFracAux d n fuel i mant nd ov frac).overflow =
          true) ∧
      (ov = false → mant ≤ u64Max → mant < 10 ^ nd →
        let r := parseNumberGeneralFracAux d n fuel i mant nd ov frac
        r.overflow = false → r.mant ≤ u64Max ∧ r.mant < 10 ^ r.nd) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov frac hi hfuel
      refine ⟨?_, ?_⟩
      · intro hov
        simpa [parseNumberGeneralFracAux] using hov
      · intro hov hm hlt
        exact fun _ => ⟨hm, hlt⟩
  | succ fuel ih =>
      intro i mant nd ov frac hi hfuel
      unfold parseNumberGeneralFracAux
      by_cases hltn : i < n
      · rw [if_pos hltn]
        try dsimp only
        by_cases hdig : ModelFused.isDigit (parserNumberByte d i)
        · rw [if_pos hdig]
          try dsimp only
          generalize hdg : (parserNumberByte d i).toNat - 0x30 = dg
          generalize hp :
            (if nd < 19 then (mant * 10 + dg, ov)
             else if ov = false then
               if mant > (u64Max - dg) / 10 then (mant, true)
               else (mant * 10 + dg, false)
             else (mant, ov)) = p
          have hrec := ih (i + 1) p.1 (nd + 1) p.2 (frac + 1)
            (by omega) (by omega)
          constructor
          · intro hov
            have hp2 : p.2 = true := by
              rw [← hp]
              by_cases h19 : nd < 19
              · simp [h19, hov]
              · simp only [h19, if_false]
                simp [hov]
            exact hrec.1 hp2
          · intro hovf hmle hlt
            intro hrf
            have hdg9 : dg ≤ 9 := by
              have hb := (parserNumberByte_isDigit_nat_iff _).mp hdig
              omega
            have hp2f : p.2 = false := by
              by_cases hp2t : p.2 = true
              · have hout := hrec.1 hp2t
                rw [hout] at hrf
                cases hrf
              · cases h2 : p.2 with
                | false => rfl
                | true => exact absurd h2 hp2t
            have hp2fE :
                (if nd < 19 then (mant * 10 + dg, ov)
                 else if ov = false then
                   if mant > (u64Max - dg) / 10 then (mant, true)
                   else (mant * 10 + dg, false)
                 else (mant, ov)).2 = false := by
              rw [hp]
              exact hp2f
            have hp_eq : p.1 = mant * 10 + dg ∧ p.2 = false := by
              rw [← hp]
              by_cases h19 : nd < 19
              · simp [h19, hovf]
              · simp only [h19, if_false, hovf]
                by_cases hg : mant > (u64Max - dg) / 10
                · have hcontra : (true : Bool) = false := by
                    simpa [h19, if_false, hovf, if_true, hg] using hp2fE
                  simp at hcontra
                · simp [h19, hovf, hg]
            have hp1_lt : p.1 < 10 ^ (nd + 1) := by
              rw [hp_eq.1]
              calc
                mant * 10 + dg ≤ mant * 10 + 9 :=
                  Nat.add_le_add_left hdg9 _
                _ < mant * 10 + 10 := by omega
                _ = (mant + 1) * 10 := by
                  rw [Nat.add_mul, Nat.one_mul]
                _ ≤ 10 ^ nd * 10 :=
                  Nat.mul_le_mul_right 10 (Nat.succ_le_of_lt hlt)
                _ = 10 ^ (nd + 1) := by rw [Nat.pow_succ]
            have hp1_le : p.1 ≤ u64Max := by
              rw [hp_eq.1]
              by_cases h19 : nd < 19
              · have hlepow : 10 ^ (nd + 1) ≤ 10 ^ 19 :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                have hu : 10 ^ 19 ≤ u64Max := by decide
                omega
              · have hgate : ¬ mant > (u64Max - dg) / 10 := by
                  intro hg
                  have hcontra : (true : Bool) = false := by
                    simpa [h19, if_false, hovf, if_true, hg] using hp2fE
                  simp at hcontra
                have hle : mant ≤ (u64Max - dg) / 10 :=
                  Nat.le_of_not_gt hgate
                have hmul : mant * 10 ≤ ((u64Max - dg) / 10) * 10 :=
                  Nat.mul_le_mul_right 10 hle
                have hdiv : ((u64Max - dg) / 10) * 10 ≤ u64Max - dg :=
                  Nat.div_mul_le_self _ _
                have hu64 : 9 ≤ u64Max := by decide
                omega
            exact hrec.2 hp2f hp1_le hp1_lt hrf
        · rw [if_neg hdig]
          dsimp only
          exact ⟨fun hov => hov, fun _ hm hlt _ => ⟨hm, hlt⟩⟩
      · rw [if_neg hltn]
        dsimp only
        exact ⟨fun hov => hov, fun _ hm hlt _ => ⟨hm, hlt⟩⟩

private theorem parserNumberGenDigitInv_lt_pow10 {d : Bytes} {i0 i mant nd : Nat}
    {ov : Bool} (h : GenDigitInv d i0 i mant nd ov) (hov : ov = false) :
    mant < 10 ^ nd := by
  rcases h with ⟨_, hstop, hdigs, hnd, hval⟩
  rw [hval hov, hnd]
  simpa [parserNumberDocSlice_length_eq d hstop] using
    decimalDigitsValue_lt_pow10 _
      (parserNumberDocSlice_digits_bounds d hstop hdigs)

private theorem parserNumberWindowAdvanceBound (d : Bytes) (n : Nat) (hn : n = d.size)
    {i0 i mant nd : Nat} {ov : Bool}
    (hinv : GenDigitInv d i0 i mant nd ov)
    (hle0 : ov = false → mant ≤ u64Max) :
    (∀ s : NumberGeneralDigitState,
      windowAuxAdvance d n i mant nd ov = .done s →
        s.overflow = false → s.mant ≤ u64Max) ∧
    (∀ i' m' nd' ov',
      windowAuxAdvance d n i mant nd ov = .more i' m' nd' ov' →
        ov' = false → m' ≤ u64Max) ∧
    (∀ s : NumberGeneralDigitState,
      windowAuxAdvance d n i mant nd ov = .done s →
        ov = true → s.overflow = true) ∧
    (∀ i' m' nd' ov',
      windowAuxAdvance d n i mant nd ov = .more i' m' nd' ov' →
        ov = true → ov' = true) := by
  have hstep : ∀ w : WindowAuxStep,
      windowAuxAdvance d n i mant nd ov = w →
      match w with
      | .done s =>
          (s.overflow = false → s.mant ≤ u64Max) ∧
            (ov = true → s.overflow = true)
      | .more _ m' _ ov' =>
          (ov' = false → m' ≤ u64Max) ∧
            (ov = true → ov' = true) := by
    intro w hw
    have hadv0 : windowAuxAdvance d n i mant nd ov = w := hw
    unfold windowAuxAdvance at hw
    dsimp only at hw
    by_cases h8 : i + 8 ≤ n
    · rw [if_pos h8] at hw
      try dsimp only at hw
      let dr := digitRun (loadU64LE d i)
      have hsize : i + 8 ≤ d.size := by rw [← hn]; exact h8
      have hdr := fastNumberAt_digitRun_windows.1 d i hsize
      dsimp only at hdr
      rcases hdr with ⟨hdle, hddig, hdstop, hdval⟩
      have hlen_le : dr.len ≤ 8 := by simpa [dr] using hdle
      have hvalue_le : (digitValue dr.x dr.len).toNat ≤ u64Max := by
        have hdigs_dr : ∀ k, k < dr.len →
            0x30 ≤ (parserNumberByte d (i + k)).toNat ∧
              (parserNumberByte d (i + k)).toNat ≤ 0x39 := by
          intro k hk
          exact hddig k (by simpa [dr] using hk)
        have hslice_stop : i + dr.len ≤ d.size := by omega
        have hslice_dig : ∀ b ∈ parserNumberDocSlice d i (i + dr.len),
            0x30 ≤ b ∧ b ≤ 0x39 := by
          intro b hb
          rw [parserNumberDocSlice_eq_map d hslice_stop] at hb
          rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
          have hkr : k < dr.len := by
            have := List.mem_range.mp hk
            simpa [dr] using this
          have htrue :
              ModelFused.isDigit (parserNumberByte d (i + k)) = true :=
            (parserNumberByte_isDigit_nat_iff _).mpr (hdigs_dr k hkr)
          exact (parserNumberByte_isDigit_iff _).mp htrue
        have hval_eq : (digitValue dr.x dr.len).toNat =
            decimalDigitsValue (parserNumberDocSlice d i (i + dr.len)) := by
          rw [show (digitValue dr.x dr.len).toNat =
            digitWindowValue d i dr.len from by simpa [dr] using hdval]
          exact digitWindowValue_eq_decimalDigitsValue d hslice_stop
        have hlt := decimalDigitsValue_lt_pow10 _ hslice_dig
        have hslice_len :
            (parserNumberDocSlice d i (i + dr.len)).length = dr.len := by
          rw [parserNumberDocSlice_length_eq d hslice_stop]
          omega
        have hlt' : decimalDigitsValue
            (parserNumberDocSlice d i (i + dr.len)) < 10 ^ dr.len := by
          simpa [hslice_len] using hlt
        have hpowle : 10 ^ dr.len ≤ 10 ^ 8 :=
          Nat.pow_le_pow_right (by decide) hlen_le
        have h10_8 : 10 ^ 8 < u64Max := by decide
        have hval_lt : (digitValue dr.x dr.len).toNat < 10 ^ 8 := by
          rw [hval_eq]
          exact Nat.lt_of_lt_of_le hlt' hpowle
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hval_lt (Nat.le_of_lt h10_8))
      by_cases hlen0 : dr.len = 0
      · rw [if_pos (by simpa [dr] using hlen0)] at hw
        try dsimp only at hw
        cases hw
        try dsimp only
        refine ⟨?_, ?_⟩
        · intro hs
          exact hle0 (by simpa using hs)
        · intro hov
          exact hov
      · rw [if_neg (by simpa [dr] using hlen0)] at hw
        try dsimp only at hw
        let value := (digitValue (digitRun (loadU64LE d i)).x
          (digitRun (loadU64LE d i)).len).toNat
        let p : Nat × Bool :=
          if nd = 0 then (value, ov)
          else if ov = false then
            if mant > (u64Max - value) /
                pow10u (digitRun (loadU64LE d i)).len then (mant, true)
            else (mant * pow10u (digitRun (loadU64LE d i)).len + value, false)
          else (mant, ov)
        change (if (digitRun (loadU64LE d i)).len < 8 then
            WindowAuxStep.done
              { i := i + (digitRun (loadU64LE d i)).len,
                mant := p.1,
                nd := nd + (digitRun (loadU64LE d i)).len,
                overflow := p.2 }
          else WindowAuxStep.more
            (i + (digitRun (loadU64LE d i)).len) p.1
            (nd + (digitRun (loadU64LE d i)).len) p.2) = w at hw
        have hp_le : p.2 = false → p.1 ≤ u64Max := by
          intro hp2f
          dsimp only [p] at hp2f ⊢
          by_cases hnd0 : nd = 0
          · simp only [hnd0, if_true] at hp2f ⊢
            exact hvalue_le
          · simp only [hnd0, if_false] at hp2f ⊢
            cases ov with
            | true => simp at hp2f
            | false =>
                simp only [Bool.false_eq_true, if_true] at hp2f ⊢
                by_cases hgate : mant > (u64Max - value) /
                    pow10u (digitRun (loadU64LE d i)).len
                · simp [hgate] at hp2f
                · simp only [hgate, if_false]
                  have hmle := hle0 rfl
                  have hgatele : mant ≤ (u64Max - value) /
                      pow10u (digitRun (loadU64LE d i)).len :=
                    Nat.le_of_not_gt hgate
                  have hmul : mant * pow10u (digitRun (loadU64LE d i)).len ≤
                      ((u64Max - value) /
                        pow10u (digitRun (loadU64LE d i)).len) *
                        pow10u (digitRun (loadU64LE d i)).len :=
                    Nat.mul_le_mul_right _ hgatele
                  have hdiv : ((u64Max - value) /
                        pow10u (digitRun (loadU64LE d i)).len) *
                        pow10u (digitRun (loadU64LE d i)).len ≤
                      u64Max - value :=
                    Nat.div_mul_le_self _ _
                  calc
                    mant * pow10u (digitRun (loadU64LE d i)).len + value
                        ≤ ((u64Max - value) /
                            pow10u (digitRun (loadU64LE d i)).len) *
                            pow10u (digitRun (loadU64LE d i)).len + value :=
                          Nat.add_le_add_right hmul _
                    _ ≤ (u64Max - value) + value :=
                          Nat.add_le_add_right hdiv _
                    _ = u64Max := Nat.sub_add_cancel hvalue_le
        have hp_mono : ov = true → p.2 = true := by
          intro hov
          dsimp only [p]
          by_cases hnd0 : nd = 0
          · simp [hnd0, hov]
          · simp only [hnd0, if_false, hov]
            simp
        by_cases hlt8 : (digitRun (loadU64LE d i)).len < 8
        · rw [if_pos hlt8] at hw
          try dsimp only at hw
          cases hw
          try dsimp only
          exact ⟨fun hs => hp_le hs, fun hov => hp_mono hov⟩
        · rw [if_neg hlt8] at hw
          try dsimp only at hw
          cases hw
          try dsimp only
          exact ⟨fun hs => hp_le hs, fun hov => hp_mono hov⟩
    · rw [if_neg h8] at hw
      try dsimp only at hw
      cases hw
      try dsimp only
      exact ⟨fun hs => hle0 (by simpa using hs), fun hov => hov⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h
    exact (hstep (.done s) h).1
  · intro i' m' nd' ov' h
    exact (hstep (.more i' m' nd' ov') h).1
  · intro s h hov
    exact (hstep (.done s) h).2 hov
  · intro i' m' nd' ov' h hov
    exact (hstep (.more i' m' nd' ov') h).2 hov

private theorem parserNumberWindowAuxMantLe (d : Bytes) (n : Nat) (hn : n = d.size) :
    ∀ fuel i0 i mant nd ov, GenDigitInv d i0 i mant nd ov → i ≤ n →
      (ov = false → mant ≤ u64Max) →
      let r := parseNumberGeneralWindowAux d n fuel i mant nd ov
      (r.overflow = false → r.mant ≤ u64Max) ∧
      (ov = true → r.overflow = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i0 i mant nd ov hinv hi hle0
      exact ⟨fun h => hle0 (by simpa [parseNumberGeneralWindowAux] using h),
        fun hov => by simpa [parseNumberGeneralWindowAux] using hov⟩
  | succ fuel ih =>
      intro i0 i mant nd ov hinv hi hle0
      rw [windowAux_succ]
      cases hadv : windowAuxAdvance d n i mant nd ov with
      | done s =>
          try dsimp only
          have hb := parserNumberWindowAdvanceBound d n hn hinv hle0
          exact ⟨fun hs => hb.1 s hadv hs,
            fun hov => hb.2.2.1 s hadv hov⟩
      | more i' m' nd' ov' =>
          try dsimp only
          have hgen := (windowAuxAdvance_genInv_facts d n hn hinv).2
            i' m' nd' ov' hadv
          have hb := parserNumberWindowAdvanceBound d n hn hinv hle0
          have hm' : ov' = false → m' ≤ u64Max := hb.2.1 i' m' nd' ov' hadv
          have hmono : ov = true → ov' = true := hb.2.2.2 i' m' nd' ov' hadv
          have hi'n : i' ≤ n := by
            rcases hgen.1 with ⟨_, hile, _, _, _⟩
            rw [← hn] at hile
            exact hile
          have hrec := ih i0 i' m' nd' ov' hgen.1 hi'n hm'
          exact ⟨hrec.1, fun hov => hrec.2 (hmono hov)⟩

private theorem parserNumberWindowLoopMantLe (d : Bytes) (n : Nat) (hn : n = d.size)
    (i0 : Nat) (hi0 : i0 ≤ n) :
    let w := parseNumberGeneralWindowLoop d n i0 0 0 false
    w.overflow = false → w.mant ≤ u64Max := by
  have hinv0 : GenDigitInv d i0 i0 0 0 false := by
    refine ⟨Nat.le_refl i0, by rw [← hn]; exact hi0, ?_, by simp, ?_⟩
    · intro k hk hlt; omega
    · intro _; rw [parserNumberDocSlice_self]; rfl
  have h := parserNumberWindowAuxMantLe d n hn (n + 1) i0 i0 0 0 false
    hinv0 (by omega) (by intro _; simp [u64Max])
  dsimp only at h
  exact h.1


private structure NewOkFull (S : Singletons) (q s' : ParserState)
    (o : ObjId) : Prop where
  inv : ParserInv S s'
  doc : s'.doc = q.doc
  n : s'.n = q.n
  i : s'.i = q.i
  refusal : s'.refusal = q.refusal
  sawHigh : s'.sawHigh = q.sawHigh
  cacheOn : s'.cacheOn = q.cacheOn
  keyCache : s'.keyCache = q.keyCache
  frames : s'.snk.base.frames = q.snk.base.frames
  stack : s'.snk.base.refs.stack = q.snk.base.refs.stack
  root : s'.snk.base.refs.root = q.snk.base.refs.root
  err : o ∉ s'.snk.base.refs.inv.errRefs
  slack : s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o
  key : o ∉ s'.keyCache.ids
  fresh : o ∉ q.snk.base.refs.inv.heap.objects
  heap : ParserHeapPreserved q.snk.base.refs.inv s'.snk.base.refs.inv
  localKC : s'.snk.base.keyCache = q.snk.base.keyCache
  pending : s'.snk.base.pending = q.snk.base.pending

private theorem newSignedOk_full {S : Singletons} {E : Env}
    {q s' : ParserState} {o : ObjId} {v : Int}
    (h : ParserNewSignedOk S E q s' o v) : NewOkFull S q s' o := by
  unfold ParserNewSignedOk at h
  rcases h with ⟨_, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh,
    hheap⟩
  exact ⟨hinv, hframe.doc_eq, hframe.n_eq, hframe.i_eq,
    hframe.refusal_eq, hframe.sawHigh_eq, hframe.cacheOn_eq,
    hframe.keyCache_eq, hframe.frames_eq, hframe.refsStack_eq,
    hframe.refsRoot_eq, herr, hslack, hkey, hfresh, hheap,
    hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newUnsignedOk_full {S : Singletons} {E : Env}
    {q s' : ParserState} {o : ObjId} {v : Nat}
    (h : ParserNewUnsignedOk S E q s' o v) : NewOkFull S q s' o := by
  unfold ParserNewUnsignedOk at h
  rcases h with ⟨_, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh,
    hheap⟩
  exact ⟨hinv, hframe.doc_eq, hframe.n_eq, hframe.i_eq,
    hframe.refusal_eq, hframe.sawHigh_eq, hframe.cacheOn_eq,
    hframe.keyCache_eq, hframe.frames_eq, hframe.refsStack_eq,
    hframe.refsRoot_eq, herr, hslack, hkey, hfresh, hheap,
    hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newFloatOk_full {S : Singletons} {E : Env}
    {q s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : ParserNewFloatOk S E q s' o bits) : NewOkFull S q s' o := by
  unfold ParserNewFloatOk at h
  rcases h with ⟨_, _, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh,
    hheap⟩
  exact ⟨hinv, hframe.doc_eq, hframe.n_eq, hframe.i_eq,
    hframe.refusal_eq, hframe.sawHigh_eq, hframe.cacheOn_eq,
    hframe.keyCache_eq, hframe.frames_eq, hframe.refsStack_eq,
    hframe.refsRoot_eq, herr, hslack, hkey, hfresh, hheap,
    hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newBigIntOk_full {S : Singletons} {E : Env}
    {q s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : ParserNewBigIntOk S E q s' bytes o) : NewOkFull S q s' o := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, _, herr, hslack, hkey, hinv, hframe, hfresh,
    hheap⟩
  exact ⟨hinv, hframe.doc_eq, hframe.n_eq, hframe.i_eq,
    hframe.refusal_eq, hframe.sawHigh_eq, hframe.cacheOn_eq,
    hframe.keyCache_eq, hframe.frames_eq, hframe.refsStack_eq,
    hframe.refsRoot_eq, herr, hslack, hkey, hfresh, hheap,
    hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newFloatLexemeOk_full {S : Singletons} {E : Env}
    {q s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : ParserNewFloatLexemeOk S E q s' bytes o) : NewOkFull S q s' o := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, _, herr, hslack, hkey, hinv, hframe, hfresh,
    hheap⟩
  exact ⟨hinv, hframe.doc_eq, hframe.n_eq, hframe.i_eq,
    hframe.refusal_eq, hframe.sawHigh_eq, hframe.cacheOn_eq,
    hframe.keyCache_eq, hframe.frames_eq, hframe.refsStack_eq,
    hframe.refsRoot_eq, herr, hslack, hkey, hfresh, hheap,
    hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newSignedOk_cell {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int}
    (h : ParserNewSignedOk S E s s' o v) :
    CellIs s'.snk.base.refs.inv o (.int (PyLong.ofInt v)) := by
  unfold ParserNewSignedOk at h
  exact h.2.2.1

private theorem newUnsignedOk_cell {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat}
    (h : ParserNewUnsignedOk S E s s' o v) :
    CellIs s'.snk.base.refs.inv o (.int (PyLong.ofNat v)) := by
  unfold ParserNewUnsignedOk at h
  exact h.2.2.1

private theorem newFloatOk_cell {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : ParserNewFloatOk S E s s' o bits) :
    CellIs s'.snk.base.refs.inv o (.float (Float.ofBits bits)) := by
  unfold ParserNewFloatOk at h
  exact h.2.2.1

private theorem newBigIntOk_denote {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : ParserNewBigIntOk S E s s' bytes o) :
    ∃ v : Int, parseDecimalLong (bytes ++ [0]) = .ok v ∧
      CellIs s'.snk.base.refs.inv o (.int (PyLong.ofInt v)) := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, hex, _, _, _, _, _, _, _⟩
  rcases hex with ⟨v, hp, hcell, _⟩
  exact ⟨v, hp, hcell⟩

private theorem newFloatLexemeOk_denote {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : ParserNewFloatLexemeOk S E s s' bytes o) :
    ∃ f : Float, floatOfDecimalBytes (bytes ++ [0]) = some f ∧
      CellIs s'.snk.base.refs.inv o (.float f) := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, hex, _, _, _, _, _, _, _⟩
  rcases hex with ⟨f, hf, hcell, _⟩
  exact ⟨f, hf, hcell⟩

private theorem parserNumberFinishConstruction_done_contract {S : Singletons}
    (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    {s q : ParserState} {stop : Nat}
    (hqdoc : q.doc = s.doc) (hqn : q.n = s.n) (hqi : q.i = stop)
    (hqsaw : q.sawHigh = s.sawHigh) (hqref : q.refusal = s.refusal)
    (hqco : q.cacheOn = s.cacheOn) (hqkc : q.keyCache = s.keyCache)
    (hgt : s.i < stop) (hle : stop ≤ s.n) (hqInv : ParserInv S q)
    {built : Except Fail (ParserState × ObjId)}
    {p : ModelFused.Parsed s.i} (hpnext : p.next = stop)
    (hok : ∀ p' : ParserState × ObjId, built = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
      ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value)
    {r : ScanOutcome ParserState}
    (hr : parserNumberFinishConstruction effects q built = r) :
    ParseNumberCallSpec S s r ∧
      ParseNumberOutcomeDenotes S s r (ModelFused.Step.done p) := by
  unfold parserNumberFinishConstruction at hr
  cases built with
  | ok p' =>
      dsimp only at hr
      obtain ⟨hfull, hval⟩ := hok p' rfl
      have hpre : ∀ o : ObjId,
          (Except.ok p'.2 : Except Fail ObjId) = .ok o →
            o ∉ p'.1.snk.base.refs.inv.errRefs ∧
            p'.1.snk.trackedOccurs o + 1 ≤
              p'.1.snk.base.refs.inv.owned.occurs o ∧
            o ∉ p'.1.keyCache.ids := by
        intro o ho
        have ho' : p'.2 = o := by injection ho
        subst ho'
        exact ⟨hfull.err, hfull.slack, hfull.key⟩
      unfold parserNumberPushBuiltOutcome at hr
      cases hpush : effects.pushBuilt p'.1 (.ok p'.2) with
      | mk sP rP =>
          rw [hpush] at hr
          dsimp only at hr
          have hb := hSpec.pushBuilt_spec hfull.inv hpre hpush
          rcases hb with ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP, hcoP,
            hkcP, hOkP, hErrBuiltP, hErrP⟩
          cases rP with
          | ok u =>
              cases u
              subst r
              have hI := hOkP p'.2 rfl rfl
              rcases hI with ⟨hFramesP, hErrO, hSlackO, hKeyO, hInvEq,
                hRootSlot, hStackP, hRootP, hHeapExcept, hOwnedExcept,
                hLocalKC, hPendEq, hPendImp⟩
              have hdocT : sP.doc = s.doc :=
                hdocP.trans (hfull.doc.trans hqdoc)
              have hnT : sP.n = s.n :=
                hnP.trans (hfull.n.trans hqn)
              have hiT : sP.i = stop :=
                hiP.trans (hfull.i.trans hqi)
              have hrefT : sP.refusal = s.refusal :=
                hrefP.trans (hfull.refusal.trans hqref)
              have hsawT : sP.sawHigh = s.sawHigh :=
                hsawP.trans (hfull.sawHigh.trans hqsaw)
              have hcoT : sP.cacheOn = s.cacheOn :=
                hcoP.trans (hfull.cacheOn.trans hqco)
              have hkcT : sP.keyCache = s.keyCache :=
                hkcP.trans (hfull.keyCache.trans hqkc)
              have hgtT : s.i < sP.i := by rw [hiT]; exact hgt
              have hleT : sP.i ≤ s.n := by rw [hiT]; exact hle
              have hsawMono : ParserSawHighMonotone s sP := by
                intro hsh; rw [hsawT]; exact hsh
              have hvalT : ParserValueDenotes S sP.mem sP.snk
                  (some p'.2) p.value := by
                refine hval.transport_heap ?_ hPendEq
                intro x c hx
                exact ⟨c, by rw [hInvEq]; exact hx, rfl⟩
              refine ⟨?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, hsawT, hkcT,
                  ⟨hinvP.dom, hinvP.dom.valid.1.1⟩⟩
                · exact ParserComposedOutcome.of_ok hdocT hnT hcoT
                    (Nat.le_of_lt hgtT) hleT hinvP hrefT hsawMono
                · intro t ht
                  injection ht with hEq
                  subst t
                  exact ⟨hgtT, hleT⟩
                · intro t e ht
                  cases ht
                · intro t ht
                  injection ht with hEq
                  subst t
                  exact hrefT
              · exact ⟨(hiT.trans hpnext.symm), hsawT, hkcT, hdocT, hnT,
                  hcoT, some p'.2, hRootSlot, Or.inl hvalT⟩
          | error err =>
              have hK := hErrP err rfl
              rcases hK with ⟨hErrEq, hMemEq, hFramesP, hStackP, hRootP,
                hHeapE, hHeapO, hOwnedE, hOwnedO, hLocalKC⟩
              subst err
              dsimp only [ScanError.ofFail] at hr
              subst r
              have hdocT : sP.doc = s.doc :=
                hdocP.trans (hfull.doc.trans hqdoc)
              have hnT : sP.n = s.n :=
                hnP.trans (hfull.n.trans hqn)
              have hiT : sP.i = stop :=
                hiP.trans (hfull.i.trans hqi)
              have hrefT : sP.refusal = s.refusal :=
                hrefP.trans (hfull.refusal.trans hqref)
              have hsawT : sP.sawHigh = s.sawHigh :=
                hsawP.trans (hfull.sawHigh.trans hqsaw)
              have hcoT : sP.cacheOn = s.cacheOn :=
                hcoP.trans (hfull.cacheOn.trans hqco)
              have hkcT : sP.keyCache = s.keyCache :=
                hkcP.trans (hfull.keyCache.trans hqkc)
              have hgtT : s.i < sP.i := by rw [hiT]; exact hgt
              have hleT : sP.i ≤ s.n := by rw [hiT]; exact hle
              have hsawMono : ParserSawHighMonotone s sP := by
                intro hsh; rw [hsawT]; exact hsh
              refine ⟨?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, hsawT, hkcT,
                  ⟨hinvP.dom, hinvP.dom.valid.1.1⟩⟩
                · exact ParserComposedOutcome.of_error
                    (e := .noMemory) (by decide) hdocT hnT hcoT
                    (Nat.le_of_lt hgtT) hleT hinvP hrefT hsawMono
                · intro t ht
                  cases ht
                · intro t e ht
                  injection ht with hEq he
                  subst t
                  exact ⟨Nat.le_of_lt hgtT, hleT⟩
                · intro t ht
                  cases ht
              · exact ⟨(hiT.trans hpnext.symm), hsawT, hkcT, hdocT, hnT,
                  hcoT, hinvP⟩
  | error f =>
      dsimp only at hr
      have hpre : ∀ o : ObjId,
          (Except.error f : Except Fail ObjId) = .ok o →
            o ∉ q.snk.base.refs.inv.errRefs ∧
            q.snk.trackedOccurs o + 1 ≤
              q.snk.base.refs.inv.owned.occurs o ∧
            o ∉ q.keyCache.ids := by
        intro o ho
        cases ho
      unfold parserNumberPushBuiltOutcome at hr
      cases hpush : effects.pushBuilt q (.error f) with
      | mk sP rP =>
          rw [hpush] at hr
          dsimp only at hr
          have hb := hSpec.pushBuilt_spec hqInv hpre hpush
          rcases hb with ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP, hcoP,
            hkcP, hOkP, hErrBuiltP, hErrP⟩
          cases rP with
          | ok u =>
              cases u
              subst r
              have hJ := hErrBuiltP f rfl rfl
              rcases hJ with ⟨hPendNE, hRootSlot, hFramesP, hStackP,
                hRootP, hHeapP, hOwnedP, hLocalKC, hPendImp⟩
              have hdocT : sP.doc = s.doc := hdocP.trans hqdoc
              have hnT : sP.n = s.n := hnP.trans hqn
              have hiT : sP.i = stop := hiP.trans hqi
              have hrefT : sP.refusal = s.refusal := hrefP.trans hqref
              have hsawT : sP.sawHigh = s.sawHigh := hsawP.trans hqsaw
              have hcoT : sP.cacheOn = s.cacheOn := hcoP.trans hqco
              have hkcT : sP.keyCache = s.keyCache := hkcP.trans hqkc
              have hgtT : s.i < sP.i := by rw [hiT]; exact hgt
              have hleT : sP.i ≤ s.n := by rw [hiT]; exact hle
              have hsawMono : ParserSawHighMonotone s sP := by
                intro hsh; rw [hsawT]; exact hsh
              refine ⟨?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, hsawT, hkcT,
                  ⟨hinvP.dom, hinvP.dom.valid.1.1⟩⟩
                · exact ParserComposedOutcome.of_ok hdocT hnT hcoT
                    (Nat.le_of_lt hgtT) hleT hinvP hrefT hsawMono
                · intro t ht
                  injection ht with hEq
                  subst t
                  exact ⟨hgtT, hleT⟩
                · intro t e ht
                  cases ht
                · intro t ht
                  injection ht with hEq
                  subst t
                  exact hrefT
              · exact ⟨(hiT.trans hpnext.symm), hsawT, hkcT, hdocT, hnT,
                  hcoT, none, hRootSlot, Or.inr ⟨rfl, hPendNE⟩⟩
          | error err =>
              have hK := hErrP err rfl
              rcases hK with ⟨hErrEq, hMemEq, hFramesP, hStackP, hRootP,
                hHeapE, hHeapO, hOwnedE, hOwnedO, hLocalKC⟩
              subst err
              dsimp only [ScanError.ofFail] at hr
              subst r
              have hdocT : sP.doc = s.doc := hdocP.trans hqdoc
              have hnT : sP.n = s.n := hnP.trans hqn
              have hiT : sP.i = stop := hiP.trans hqi
              have hrefT : sP.refusal = s.refusal := hrefP.trans hqref
              have hsawT : sP.sawHigh = s.sawHigh := hsawP.trans hqsaw
              have hcoT : sP.cacheOn = s.cacheOn := hcoP.trans hqco
              have hkcT : sP.keyCache = s.keyCache := hkcP.trans hqkc
              have hgtT : s.i < sP.i := by rw [hiT]; exact hgt
              have hleT : sP.i ≤ s.n := by rw [hiT]; exact hle
              have hsawMono : ParserSawHighMonotone s sP := by
                intro hsh; rw [hsawT]; exact hsh
              refine ⟨?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, hsawT, hkcT,
                  ⟨hinvP.dom, hinvP.dom.valid.1.1⟩⟩
                · exact ParserComposedOutcome.of_error
                    (e := .noMemory) (by decide) hdocT hnT hcoT
                    (Nat.le_of_lt hgtT) hleT hinvP hrefT hsawMono
                · intro t ht
                  cases ht
                · intro t e ht
                  injection ht with hEq he
                  subst t
                  exact ⟨Nat.le_of_lt hgtT, hleT⟩
                · intro t ht
                  cases ht
              · exact ⟨(hiT.trans hpnext.symm), hsawT, hkcT, hdocT, hnT,
                  hcoT, hinvP⟩

private def NumberGeneralInitDigits (d : Bytes) (n i0 i1 : Nat) : Prop :=
  (parserNumberByte d i0 = 0x30 ∧ i1 = i0 + 1) ∨
    ((0x31 ≤ parserNumberByte d i0 ∧ parserNumberByte d i0 ≤ 0x39) ∧
      (∀ k, i0 ≤ k → k < i1 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (i1 < n → ModelFused.isDigit (parserNumberByte d i1) = false))

private theorem parseNumberGeneralSource_initCase
    {d : Bytes} {n start : Nat} (hn : n = d.size) (hle : start ≤ n)
    {r : NumberGeneralResult}
    (h : parseNumberGeneralSource d n start = r) :
    (∃ i0 : Nat,
      i0 = (if parserNumberByte d start = 0x2D then start + 1 else start) ∧
      (i0 ≥ n ∨ (i0 < n ∧ parserNumberByte d i0 ≠ 0x30 ∧
        ¬ (0x31 ≤ parserNumberByte d i0 ∧
          parserNumberByte d i0 ≤ 0x39))) ∧
      r = NumberGeneralResult.refused sinkReasonBadNumber i0) ∨
    (∃ (neg : Bool) (i0 i1 mant1 nd1 : Nat) (ov1 : Bool),
      neg = decide (parserNumberByte d start = 0x2D) ∧
      i0 = (if parserNumberByte d start = 0x2D then start + 1 else start) ∧
      NumberGeneralInitDigits d n i0 i1 ∧
      i0 < i1 ∧ i1 ≤ n ∧
      parserNumberDocSlice d start i1 =
        nfSignList neg ++ parserNumberDocSlice d i0 i1 ∧
      (∀ k, i0 ≤ k → k < i1 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (∀ b ∈ parserNumberDocSlice d i0 i1, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      ((parserNumberDocSlice d i0 i1).head? = some 0x30 →
        (parserNumberDocSlice d i0 i1).length = 1) ∧
      IntPart (ByteString.literal (parserNumberDocSlice d i0 i1)) ∧
      (ov1 = false →
        mant1 = decimalDigitsValue (parserNumberDocSlice d i0 i1)) ∧
      (ov1 = false → mant1 ≤ u64Max) ∧
      nd1 = i1 - i0 ∧
      parseNumberGeneralTail d n start neg i1 mant1 nd1 ov1 = r) := by
  let neg : Bool := decide (parserNumberByte d start = 0x2D)
  let i0 : Nat :=
    if parserNumberByte d start = 0x2D then start + 1 else start
  have hi0_eq : i0 =
      (if parserNumberByte d start = 0x2D then start + 1 else start) := rfl
  unfold parseNumberGeneralSource at h
  try dsimp only at h
  rw [← hi0_eq] at h
  have hi0_ge : start ≤ i0 := by
    dsimp only [i0]
    by_cases hb : parserNumberByte d start = 0x2D
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  by_cases hge : i0 ≥ n
  · rw [if_pos hge] at h
    try dsimp only at h
    exact Or.inl ⟨i0, hi0_eq, Or.inl hge, h.symm⟩
  · rw [if_neg hge] at h
    try dsimp only at h
    let c0 : UInt8 := parserNumberByte d i0
    have hc0def : parserNumberByte d i0 = c0 := rfl
    rw [hc0def] at h
    have hi0lt : i0 < n := by omega
    have hi0d : i0 < d.size := by rw [← hn]; exact hi0lt
    have hstart_d : start < d.size := by rw [← hn]; omega
    by_cases hc0 : c0 = 0x30
    · rw [if_pos hc0] at h
      try dsimp only at h
      let i1 := i0 + 1
      let mant1 := 0
      let nd1 := 1
      let ov1 := false
      have hi0i1 : i0 < i1 := by omega
      have hi1n : i1 ≤ n := by omega
      have hbyte0 : parserNumberByte d i0 = 0x30 := hc0def.trans hc0
      have hdigs : ∀ k, i0 ≤ k → k < i1 →
          ModelFused.isDigit (parserNumberByte d k) = true := by
        intro k hk1 hk2
        have hkeq : k = i0 := by omega
        subst hkeq
        rw [hbyte0]; decide
      have hslice_single : parserNumberDocSlice d i0 i1 = [0x30] := by
        have hs := parserNumberDocSlice_single d (i := i0) hi0d
        simpa [i1, hbyte0] using hs
      have hslice_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        rw [hslice_single]; simp
      have hdigit_bounds : ∀ b ∈ parserNumberDocSlice d i0 i1,
          0x30 ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        rw [hslice_single] at hb
        simp at hb
        subst b
        constructor <;> decide
      have hzero : (parserNumberDocSlice d i0 i1).head? = some 0x30 →
          (parserNumberDocSlice d i0 i1).length = 1 := by
        intro _
        rw [hslice_single]
        rfl
      have hint_part : IntPart
          (ByteString.literal (parserNumberDocSlice d i0 i1)) :=
        intPart_literal_of_digit_list _ hslice_ne hdigit_bounds hzero
      have hmant : ov1 = false →
          mant1 = decimalDigitsValue (parserNumberDocSlice d i0 i1) := by
        intro _
        rw [hslice_single]
        simp [mant1, decimalDigitsValue_single]
      have hbound : ov1 = false → mant1 ≤ u64Max := by
        intro _; exact Nat.zero_le _
      have hnd : nd1 = i1 - i0 := by omega
      have hslice_sign : parserNumberDocSlice d start i1 =
          nfSignList neg ++ parserNumberDocSlice d i0 i1 :=
        parserNumberDocSlice_prefix_sign (d := d) (start := start)
          (i0 := i0) (i := i1) (neg := neg)
          hi0_eq rfl hi0_ge (by omega) hstart_d
      refine Or.inr ⟨neg, i0, i1, mant1, nd1, ov1, rfl, hi0_eq,
        Or.inl ⟨hbyte0, rfl⟩,
        hi0i1, hi1n, hslice_sign, hdigs, hdigit_bounds, hzero, hint_part,
        hmant, hbound, hnd, ?_⟩
      simpa [neg, i1, mant1, nd1, ov1] using h
    · rw [if_neg hc0] at h
      try dsimp only at h
      by_cases hdigit : 0x31 ≤ c0 ∧ c0 ≤ 0x39
      · rw [if_pos hdigit] at h
        try dsimp only at h
        let w := parseNumberGeneralWindowLoop d n i0 0 0 false
        let sc := parseNumberGeneralScalarLoop d n w.i w.mant w.nd w.overflow
        have hwfacts : i0 ≤ w.i ∧ w.i ≤ n ∧
            (∀ k, i0 ≤ k → k < w.i →
              ModelFused.isDigit (parserNumberByte d k) = true) ∧
            w.nd = w.i - i0 ∧
            (w.overflow = false →
              w.mant = decimalDigitsValue
                (parserNumberDocSlice d i0 w.i)) := by
          simpa [w] using parseNumberGeneralWindowLoop_genInv d n hn i0
            (by omega : i0 ≤ n)
        rcases hwfacts with ⟨hwi0, hwin, hwdigs, hwnd, hwmant⟩
        have hscfacts : w.i ≤ sc.i ∧ sc.i ≤ n ∧
            (∀ k, w.i ≤ k → k < sc.i →
              ModelFused.isDigit (parserNumberByte d k) = true) ∧
            (sc.i < n →
              ModelFused.isDigit (parserNumberByte d sc.i) = false) ∧
            sc.nd = w.nd + (sc.i - w.i) ∧
            (sc.overflow = false →
              w.overflow = false ∧
              sc.mant = w.mant * 10 ^ (sc.i - w.i) +
                decimalDigitsValue (parserNumberDocSlice d w.i sc.i)) := by
          have h0 := parseNumberGeneralScalarAux_spec d n hn (n + 1)
            w.i w.mant w.nd w.overflow hwin (by omega)
          simpa [sc, parseNumberGeneralScalarLoop] using h0
        rcases hscfacts with ⟨hscilo, hscin, hscdigs, hscstop, hscnd, hscmant⟩
        have hbyte_digit : ModelFused.isDigit
            (parserNumberByte d i0) = true := by
          rw [hc0def]
          refine (parserNumberByte_isDigit_iff c0).mpr ⟨?_, hdigit.2⟩
          rw [UInt8.le_iff_toNat_le] at hdigit ⊢
          simp only [UInt8.toNat_ofNat] at hdigit ⊢
          omega
        let i1 := sc.i
        let mant1 := sc.mant
        let nd1 := sc.nd
        let ov1 := sc.overflow
        have hi0i1 : i0 < i1 := by
          by_cases hwi : i0 < w.i
          · exact Nat.lt_of_lt_of_le hwi hscilo
          · have hweq : w.i = i0 := by omega
            have hwinlt : w.i < n := by omega
            have hdigwi : ModelFused.isDigit
                (parserNumberByte d w.i) = true := by
              rw [hweq]
              exact hbyte_digit
            have hprog := parseNumberGeneralScalarAux_progress d n (n + 1)
              w.i w.mant w.nd w.overflow (by omega) hwinlt hdigwi
            have hprog' : w.i < sc.i := by
              simpa [sc, parseNumberGeneralScalarLoop] using hprog
            rw [hweq] at hprog'
            simpa [i1] using hprog'
        have hi1n : i1 ≤ n := by
          dsimp [i1]; exact hscin
        have hdigs : ∀ k, i0 ≤ k → k < i1 →
            ModelFused.isDigit (parserNumberByte d k) = true := by
          intro k hk1 hk2
          dsimp [i1] at hk2
          by_cases hkw : k < w.i
          · exact hwdigs k hk1 hkw
          · exact hscdigs k (by omega) hk2
        have hstop : i1 < n →
            ModelFused.isDigit (parserNumberByte d i1) = false := by
          dsimp [i1]; exact hscstop
        have hslice_ne : parserNumberDocSlice d i0 i1 ≠ [] :=
          parserNumberDocSlice_ne_nil d hi0i1 (by rw [← hn]; exact hi1n)
        have hdigit_bounds : ∀ b ∈ parserNumberDocSlice d i0 i1,
            0x30 ≤ b ∧ b ≤ 0x39 :=
          parserNumberDocSlice_digits_bounds d (by rw [← hn]; exact hi1n)
            hdigs
        have hleft_ne : parserNumberDocSlice d i0 i1 ≠ [] := hslice_ne
        have hzero : (parserNumberDocSlice d i0 i1).head? = some 0x30 →
            (parserNumberDocSlice d i0 i1).length = 1 := by
          intro hhead
          have hhead' := parserNumberDocSlice_head? d hi0i1
            (by rw [← hn]; exact hi1n)
          rw [hhead'] at hhead
          have hbyte30 : parserNumberByte d i0 = 0x30 :=
            Option.some.inj hhead
          rw [hc0def] at hbyte30
          exact absurd hbyte30 hc0
        have hint_part : IntPart
            (ByteString.literal (parserNumberDocSlice d i0 i1)) :=
          intPart_literal_of_digit_list _ hslice_ne hdigit_bounds hzero
        have hnd : nd1 = i1 - i0 := by
          dsimp [nd1, i1]
          rw [hscnd, hwnd]
          omega
        have hslice_len_sc :
            (parserNumberDocSlice d w.i sc.i).length = sc.i - w.i := by
          apply parserNumberDocSlice_length_eq d
          rw [← hn]; exact hscin
        have hmant : ov1 = false →
            mant1 = decimalDigitsValue (parserNumberDocSlice d i0 i1) := by
          intro hov
          dsimp [ov1, mant1, i1] at hov ⊢
          rcases hscmant hov with ⟨hwovf, hmant_eq⟩
          have hwm := hwmant hwovf
          have hslice_app := parserNumberDocSlice_append d
            (i0 := i0) (i := w.i) (i' := sc.i) hwi0 hscilo
          rw [hmant_eq, hwm, hslice_app, decimalDigitsValue_append,
            hslice_len_sc]
        have hbound : ov1 = false → mant1 ≤ u64Max := by
          intro hov
          have hwovf : w.overflow = false := (hscmant hov).1
          have hwmle : w.mant ≤ u64Max := by
            have hm := parserNumberWindowLoopMantLe d n hn i0
              (by omega : i0 ≤ n)
            simpa [w] using hm hwovf
          have hgenw : GenDigitInv d i0 w.i w.mant w.nd w.overflow :=
            ⟨hwi0, by rw [← hn]; exact hwin, hwdigs, hwnd, hwmant⟩
          have hwlt : w.mant < 10 ^ w.nd :=
            parserNumberGenDigitInv_lt_pow10 hgenw hwovf
          have hscb := (parserNumberScalarBound d n hn (n + 1)
            w.i w.mant w.nd w.overflow hwin (by omega)).2
            hwovf hwmle hwlt
          have hscov : (parseNumberGeneralScalarAux d n (n + 1)
              w.i w.mant w.nd w.overflow).overflow = false := by
            simpa [ov1, sc, parseNumberGeneralScalarLoop] using hov
          have hm := (hscb hscov).1
          simpa [ov1, mant1, sc, parseNumberGeneralScalarLoop] using hm
        have hslice_sign : parserNumberDocSlice d start i1 =
            nfSignList neg ++ parserNumberDocSlice d i0 i1 :=
          parserNumberDocSlice_prefix_sign (d := d) (start := start)
            (i0 := i0) (i := i1) (neg := neg)
            hi0_eq rfl hi0_ge (by omega) hstart_d
        refine Or.inr ⟨neg, i0, i1, mant1, nd1, ov1, rfl, hi0_eq,
          Or.inr ⟨by rw [hc0def]; exact hdigit, hdigs, hstop⟩,
          hi0i1, hi1n, hslice_sign, hdigs, hdigit_bounds, hzero,
          hint_part, hmant, hbound, hnd, ?_⟩
        simpa [neg, i1, mant1, nd1, ov1, w, sc] using h
      · rw [if_neg hdigit] at h
        try dsimp only at h
        have hbyte_ne : parserNumberByte d i0 ≠ 0x30 := by
          intro hh; apply hc0; rw [hc0def] at hh; exact hh
        have hbyte_ndig : ¬ (0x31 ≤ parserNumberByte d i0 ∧
            parserNumberByte d i0 ≤ 0x39) := by
          intro hh; apply hdigit; rw [← hc0def]; exact hh
        exact Or.inl ⟨i0, hi0_eq,
          Or.inr ⟨hi0lt, hbyte_ne, hbyte_ndig⟩, h.symm⟩

private theorem numberAt_eq_finish_of_prefix
    {d : Bytes} {n start i0 i1 : Nat} {neg : Bool}
    (hn : n = d.size) (hstart : start < d.size)
    (hneg : neg = decide (parserNumberByte d start = 0x2D))
    (hi0 : i0 = (if parserNumberByte d start = 0x2D then start + 1 else start))
    (hi0i1 : i0 < i1) (hi1n : i1 ≤ n) (hstart_i1 : start < i1)
    (hdigits : NumberGeneralInitDigits d n i0 i1) :
    ModelFused.numberAt d start =
      ModelFused.numberFinish d start i1 hstart_i1 := by
  have hstartq : d[start]? = some (parserNumberByte d start) :=
    parserNumberByte_getElem? hstart
  have hi0ge : start ≤ i0 := by
    rw [hi0]
    by_cases hb : parserNumberByte d start = 0x2D
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  have hi0d : i0 < d.size := by rw [← hn]; omega
  have hdi0 : d[i0]? = some (parserNumberByte d i0) :=
    parserNumberByte_getElem? hi0d
  have hfinish_of_byte : ∀ (c0 : UInt8), (hsome : d[i0]? = some c0) →
      ModelFused.numberFirst d start i0 c0 hsome (by omega) =
        ModelFused.numberFinish d start i1 hstart_i1 := by
    intro c0 hsome
    have hsome' : some (parserNumberByte d i0) = some c0 :=
      hdi0.symm.trans hsome
    have hc0 : c0 = parserNumberByte d i0 :=
      (Option.some.inj hsome').symm
    rcases hdigits with ⟨hc30, hi1eq⟩ | ⟨hcdig, hdigs, hstop⟩
    · have hc0eq : c0 = 0x30 := by
        rw [hc0]
        exact hc30
      subst i1
      unfold ModelFused.numberFirst
      rw [if_pos hc0eq]
    · have hc0ne : c0 ≠ 0x30 := by
        intro h0
        rw [hc0] at h0
        have h31 := hcdig.1
        rw [h0] at h31
        exact absurd h31 (by decide)
      have hle : (0x31 : UInt8) ≤ c0 ∧ c0 ≤ 0x39 := by
        rw [hc0]; exact hcdig
      have hrun : ModelFused.digitRunLen (d.drop i0).toList = i1 - i0 :=
        digitRunLen_drop_of_run hn (Nat.le_of_lt hi0i1) hi1n hdigs hstop
      unfold ModelFused.numberFirst
      rw [if_neg hc0ne]
      simp only [dif_pos hle, hrun]
      have hnum : i0 + (i1 - i0) = i1 := by omega
      simp [hnum]
  by_cases hb : parserNumberByte d start = 0x2D
  · have hi0eq : i0 = start + 1 := by rw [hi0, if_pos hb]
    have hq1 : d[start + 1]? = some (parserNumberByte d i0) := by
      rw [← hi0eq]
      exact hdi0
    unfold ModelFused.numberAt
    split
    · rename_i hsome0
      split
      · rename_i hnone1
        exfalso
        rw [hq1] at hnone1
        cases hnone1
      · rename_i c0 hsome1
        have hc0 : c0 = parserNumberByte d i0 := by
          have h' : some (parserNumberByte d i0) = some c0 := by
            rw [hq1] at hsome1
            exact hsome1
          exact (Option.some.inj h').symm
        have hsomei : d[i0]? = some c0 := by
          rw [hc0]
          exact hdi0
        have hres := hfinish_of_byte c0 hsomei
        simpa [hi0eq] using hres
    · split
      · rename_i hnone0
        exfalso
        have h' : some (parserNumberByte d start) = none :=
          hstartq.symm.trans hnone0
        cases h'
      · rename_i c0 hsome0
        exfalso
        have hc0 : c0 = parserNumberByte d start := by
          have h' : some (parserNumberByte d start) = some c0 :=
            hstartq.symm.trans hsome0
          exact (Option.some.inj h').symm
        have hc02 : c0 = 0x2D := by rw [hc0, hb]
        subst c0
        simp_all
  · have hi0eq : i0 = start := by rw [hi0, if_neg hb]
    unfold ModelFused.numberAt
    split
    · rename_i hsome0
      exfalso
      have h' : parserNumberByte d start = 0x2D :=
        Option.some.inj (hstartq.symm.trans hsome0)
      exact hb h'
    · split
      · rename_i hnone
        exfalso
        have h' : some (parserNumberByte d start) = none :=
          hstartq.symm.trans hnone
        cases h'
      · rename_i c0 hsome
        try dsimp only
        have hc0 : c0 = parserNumberByte d i0 := by
          have h' : some (parserNumberByte d start) = some c0 :=
            hstartq.symm.trans hsome
          have hc0' : c0 = parserNumberByte d start :=
            (Option.some.inj h').symm
          rw [hi0eq]; exact hc0'
        have hsomei : d[i0]? = some c0 := by
          rw [hc0]
          exact hdi0
        have hres := hfinish_of_byte c0 hsomei
        simpa [hi0eq] using hres

private theorem parseNumberDigitsLength_le {l : List UInt8} {mant : Nat}
    (hne : l ≠ []) (hdig : ∀ b ∈ l, 0x30 ≤ b ∧ b ≤ 0x39)
    (hzero : l.head? = some 0x30 → l.length = 1)
    (hval : mant = decimalDigitsValue l) (hle : mant ≤ u64Max) :
    l.length ≤ maxDecimalDigits := by
  by_cases hz : l.head? = some 0x30
  · have hlen := hzero hz
    have hmd : maxDecimalDigits = 4300 := rfl
    omega
  · cases l with
    | nil => exact absurd rfl hne
    | cons b rest =>
        have hb30 : b ≠ 0x30 := by
          intro hb0
          apply hz
          simp [hb0]
        have hbd := hdig b (by simp)
        have hbd1 : 48 ≤ b.toNat := by
          have := UInt8.le_iff_toNat_le.mp hbd.1
          simpa using this
        have hbne : b.toNat ≠ 48 := by
          intro h
          apply hb30
          apply UInt8.toNat_inj.mp
          simpa using h
        have hfirst : 1 ≤ b.toNat - 0x30 := by
          omega
        have hge := decimalDigitsValue_ge_pow10_of_first b rest hdig hfirst
        have hlepow : 10 ^ rest.length ≤ mant := by
          rw [hval]
          exact hge
        have hu : u64Max < 10 ^ 20 := by decide
        have hless : rest.length < 20 := by
          by_cases hlt : rest.length < 20
          · exact hlt
          · have hge20 : 20 ≤ rest.length := by omega
            have hpow : 10 ^ 20 ≤ 10 ^ rest.length :=
              Nat.pow_le_pow_right (by decide) hge20
            omega
        have hmd : maxDecimalDigits = 4300 := rfl
        simp only [List.length_cons]
        omega

private theorem parseNumberGeneralFracRes_info
    (d : Bytes) (n : Nat) (hn : n = d.size)
    (i1 mant1 nd1 : Nat) (ov1 : Bool) (hi1n : i1 ≤ n)
    (st2 : NumberGeneralFracState)
    (h : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = .ok st2) :
    ∃ (hasDot : Bool) (fracD : List UInt8),
      hasDot = decide (i1 < n ∧ parserNumberByte d i1 = 0x2E) ∧
      fracD = parserNumberDocSlice d (i1 + 1) st2.i ∧
      i1 ≤ st2.i ∧ st2.i ≤ n ∧
      (hasDot = true → i1 < st2.i) ∧
      (hasDot = false → st2.i = i1) ∧
      (hasDot = true → ∀ k, i1 + 1 ≤ k → k < st2.i →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (hasDot = true → st2.i < n →
        ModelFused.isDigit (parserNumberByte d st2.i) = false) ∧
      (hasDot = true → fracD ≠ []) ∧
      (hasDot = false → fracD = []) ∧
      (∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      st2.nd = nd1 + fracD.length ∧
      st2.frac = fracD.length ∧
      (st2.overflow = false →
        ov1 = false ∧
        st2.mant = mant1 * 10 ^ fracD.length +
          decimalDigitsValue fracD) ∧
      parserNumberDocSlice d i1 st2.i = nfFracPart hasDot fracD := by
  unfold parseNumberGeneralFracRes at h
  by_cases hdot : i1 < n ∧ parserNumberByte d i1 = 0x2E
  · have hdotbool :
        decide (i1 < n ∧ parserNumberByte d i1 = 0x2E) = true :=
      decide_eq_true_eq.mpr hdot
    rw [if_pos hdot] at h
    try dsimp only at h
    by_cases herr : i1 + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false
    · rw [if_pos herr] at h
      cases h
    · rw [if_neg herr] at h
      try dsimp only at h
      have hdig0 :
          ModelFused.isDigit (parserNumberByte d (i1 + 1)) = true := by
        cases hb : ModelFused.isDigit (parserNumberByte d (i1 + 1)) with
        | true => rfl
        | false => exfalso; exact herr (Or.inr hb)
      have hst2eq : parseNumberGeneralFracAux d n (n + 1) (i1 + 1)
          mant1 nd1 ov1 0 = st2 := by
        have h' : parseNumberGeneralFracLoop d n (i1 + 1)
            mant1 nd1 ov1 0 = st2 := by injection h
        simpa [parseNumberGeneralFracLoop] using h'
      have h0 := parseNumberGeneralFracAux_spec d n hn (n + 1)
        (i1 + 1) mant1 nd1 ov1 0 (by omega) (by omega)
      have hfacts :
          i1 + 1 ≤ st2.i ∧ st2.i ≤ n ∧
          (∀ k, i1 + 1 ≤ k → k < st2.i →
            ModelFused.isDigit (parserNumberByte d k) = true) ∧
          (st2.i < n →
            ModelFused.isDigit (parserNumberByte d st2.i) = false) ∧
          st2.nd = nd1 + (st2.i - (i1 + 1)) ∧
          st2.frac = st2.i - (i1 + 1) ∧
          (st2.overflow = false →
            ov1 = false ∧
            st2.mant = mant1 * 10 ^ (st2.i - (i1 + 1)) +
              decimalDigitsValue
                (parserNumberDocSlice d (i1 + 1) st2.i)) := by
        simpa [hst2eq] using h0
      rcases hfacts with ⟨hlo, hhi, hdigs, hstop, hnd, hfrac, hmant⟩
      let fracD := parserNumberDocSlice d (i1 + 1) st2.i
      have hi1p1_lt : i1 + 1 < st2.i := by
        by_cases hlt : i1 + 1 < st2.i
        · exact hlt
        · exfalso
          have heq : st2.i = i1 + 1 := by omega
          have hs := hstop (by omega)
          rw [heq, hdig0] at hs
          cases hs
      have hi1i2 : i1 < st2.i := by omega
      have hfrac_ne : fracD ≠ [] := by
        apply parserNumberDocSlice_ne_nil d
        · exact hi1p1_lt
        · rw [← hn]; exact hhi
      have hfrac_len : fracD.length = st2.i - (i1 + 1) := by
        dsimp [fracD]
        apply parserNumberDocSlice_length_eq d
        rw [← hn]; exact hhi
      have hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        dsimp [fracD] at hb
        exact parserNumberDocSlice_digits_bounds d
          (by rw [← hn]; exact hhi) hdigs b hb
      have hslice : parserNumberDocSlice d i1 st2.i =
          nfFracPart true fracD := by
        have happ := parserNumberDocSlice_append d (i0 := i1) (i := i1 + 1)
          (i' := st2.i) (by omega) (by omega)
        have hsingle : parserNumberDocSlice d i1 (i1 + 1) = [0x2E] := by
          have hs := parserNumberDocSlice_single d (i := i1)
            (by rw [← hn]; exact hdot.1)
          simpa [hdot.2] using hs
        rw [happ, hsingle]
        simp [nfFracPart, fracD]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · exact true
      · exact fracD
      · exact hdotbool.symm
      · rfl
      · omega
      · exact hhi
      · intro _; exact hi1i2
      · intro hc; cases hc
      · intro _; exact hdigs
      · intro _; exact hstop
      · intro _; exact hfrac_ne
      · intro hc; cases hc
      · exact hfrac_dig
      · rw [hnd, ← hfrac_len]
      · rw [hfrac, ← hfrac_len]
      · intro hov
        rcases hmant hov with ⟨hov1, hm⟩
        exact ⟨hov1, by rw [hm, ← hfrac_len]⟩
      · exact hslice
  · have hdotbool :
        decide (i1 < n ∧ parserNumberByte d i1 = 0x2E) = false :=
      decide_eq_false_iff_not.mpr hdot
    rw [if_neg hdot] at h
    try dsimp only at h
    have hst2eq : st2 = ⟨i1, mant1, nd1, ov1, 0⟩ := by
      have h' : (⟨i1, mant1, nd1, ov1, 0⟩ :
          NumberGeneralFracState) = st2 := by injection h
      exact h'.symm
    subst st2
    let fracD := parserNumberDocSlice d (i1 + 1) i1
    have hfracD_nil : fracD = [] := by
      have hsub : i1 - (i1 + 1) = 0 := by omega
      simp [fracD, parserNumberDocSlice, hsub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact false
    · exact fracD
    · exact hdotbool.symm
    · rfl
    · exact Nat.le_refl i1
    · exact hi1n
    · intro hc; cases hc
    · intro _; rfl
    · intro hc; cases hc
    · intro hc; cases hc
    · intro hc; cases hc
    · intro _; exact hfracD_nil
    · intro b hb
      rw [hfracD_nil] at hb
      cases hb
    · simp [hfracD_nil]
    · simp [hfracD_nil]
    · intro hov
      refine ⟨hov, ?_⟩
      rw [hfracD_nil]
      simp [decimalDigitsValue_nil]
    · rw [hfracD_nil]
      simp [parserNumberDocSlice_self, nfFracPart]

private theorem parseNumberGeneralExpRes_info
    (d : Bytes) (n : Nat) (hn : n = d.size)
    (i2 : Nat) (hi2n : i2 ≤ n) (st3 : NumberGeneralExpState)
    (h : parseNumberGeneralExpRes d n i2 = .ok st3) :
    ∃ (hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
      (iSign : Nat) (expD : List UInt8),
      hasExp = decide (i2 < n ∧
        (parserNumberByte d i2 = 0x65 ∨
          parserNumberByte d i2 = 0x45)) ∧
      expD = parserNumberDocSlice d iSign st3.i ∧
      i2 ≤ st3.i ∧ st3.i ≤ n ∧
      (hasExp = true → i2 < iSign ∧ iSign < st3.i) ∧
      (hasExp = false → st3.i = i2 ∧ st3.exp = 0 ∧ st3.big = false ∧
        esign = none ∧ eChar = 0x65 ∧ iSign = i2) ∧
      (hasExp = true → eChar = parserNumberByte d i2 ∧
        (eChar = 0x65 ∨ eChar = 0x45)) ∧
      (esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D) ∧
      (hasExp = true →
        (esign = none ∧ iSign = i2 + 1 ∧
          ¬ (i2 + 1 < n ∧ (parserNumberByte d (i2 + 1) = 0x2B ∨
            parserNumberByte d (i2 + 1) = 0x2D))) ∨
        (∃ c, esign = some c ∧ iSign = i2 + 2 ∧ i2 + 1 < n ∧
          c = parserNumberByte d (i2 + 1) ∧
          (c = 0x2B ∨ c = 0x2D))) ∧
      (hasExp = true → ∀ k, iSign ≤ k → k < st3.i →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (hasExp = true → st3.i < n →
        ModelFused.isDigit (parserNumberByte d st3.i) = false) ∧
      (hasExp = true → expD ≠ []) ∧
      (hasExp = false → expD = []) ∧
      (∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (st3.big = false → st3.exp = nfExpVal hasExp esign expD) ∧
      parserNumberDocSlice d i2 st3.i = nfExpPart hasExp eChar esign expD := by
  unfold parseNumberGeneralExpRes at h
  by_cases hcond : i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨ parserNumberByte d i2 = 0x45)
  · have hcondbool : decide (i2 < n ∧
        (parserNumberByte d i2 = 0x65 ∨
          parserNumberByte d i2 = 0x45)) = true :=
      decide_eq_true_eq.mpr hcond
    rw [if_pos hcond] at h
    try dsimp only at h
    let iE := i2 + 1
    by_cases hsign : iE < n ∧
        (parserNumberByte d iE = 0x2B ∨ parserNumberByte d iE = 0x2D)
    · let signInt : Int :=
        if parserNumberByte d iE = 0x2D then (-1 : Int) else 1
      let iSign := iE + 1
      have heqsign :
          (if iE < n ∧
              (parserNumberByte d iE = 0x2B ∨
                parserNumberByte d iE = 0x2D) then
            (if parserNumberByte d iE = 0x2D then (-1 : Int) else 1,
              iE + 1)
          else ((1 : Int), iE)) = (signInt, iSign) := by
        simp [signInt, iSign, hsign]
      rw [heqsign] at h
      try dsimp only at h
      by_cases herr : iSign ≥ n ∨
          ModelFused.isDigit (parserNumberByte d iSign) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        try dsimp only at h
        have hdig0 :
            ModelFused.isDigit (parserNumberByte d iSign) = true := by
          cases hb : ModelFused.isDigit (parserNumberByte d iSign) with
          | true => rfl
          | false => exfalso; exact herr (Or.inr hb)
        let eState := parseNumberGeneralExpLoop d n iSign 0 false
        have hstate : st3 = (⟨eState.i,
            if eState.big then 0 else signInt * eState.exp,
            eState.big⟩ : NumberGeneralExpState) := by
          have h' : (⟨eState.i,
              if eState.big then 0 else signInt * eState.exp,
              eState.big⟩ : NumberGeneralExpState) = st3 := by
            injection h
          exact h'.symm
        have h0 := parseNumberGeneralExpAux_spec d n hn (n + 1)
          iSign 0 false (by omega) (by omega)
        have hspec' :
            iSign ≤ eState.i ∧ eState.i ≤ n ∧
            (∀ k, iSign ≤ k → k < eState.i →
              ModelFused.isDigit (parserNumberByte d k) = true) ∧
            (eState.i < n →
              ModelFused.isDigit (parserNumberByte d eState.i) = false) ∧
            (eState.big = false →
              eState.exp = Int.ofNat
                (decimalDigitsValue
                  (parserNumberDocSlice d iSign eState.i))) := by
          simpa [eState, parseNumberGeneralExpLoop] using h0
        rcases hspec' with ⟨hlo, hhi, hdigs, hstop, hexp⟩
        let expD := parserNumberDocSlice d iSign eState.i
        have hiSig_lt : iSign < eState.i := by
          by_cases hlt : iSign < eState.i
          · exact hlt
          · exfalso
            have heq : eState.i = iSign := by omega
            have hs := hstop (by omega)
            rw [heq, hdig0] at hs
            cases hs
        have hst3i : st3.i = eState.i := by rw [hstate]
        have hst3big : st3.big = eState.big := by rw [hstate]
        have hst3exp : st3.exp = if eState.big then 0
            else signInt * eState.exp := by rw [hstate]
        have hexp_ne : expD ≠ [] := by
          apply parserNumberDocSlice_ne_nil d
          · omega
          · rw [← hn]; exact hhi
        have hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39 := by
          intro b hb
          dsimp [expD] at hb
          exact parserNumberDocSlice_digits_bounds d
            (by rw [← hn]; exact hhi) hdigs b hb
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact true
        · exact parserNumberByte d i2
        · exact some (parserNumberByte d iE)
        · exact iSign
        · exact expD
        · exact hcondbool.symm
        · rw [hst3i]
        · rw [hst3i]; omega
        · rw [hst3i]; exact hhi
        · intro _
          constructor
          · dsimp [iSign, iE]; omega
          · rw [hst3i]; exact hiSig_lt
        · intro hc; cases hc
        · intro _
          exact ⟨rfl, hcond.2⟩
        · right
          rcases hsign.2 with hb | hb
          · left; rw [hb]
          · right; rw [hb]
        · intro _
          refine Or.inr ⟨parserNumberByte d iE, rfl, ?_, ?_, ?_, ?_⟩
          · simp [iSign, iE]
          · simpa [iE] using hsign.1
          · simp [iE]
          · exact hsign.2
        · intro _ k hk1 hk2
          rw [hst3i] at hk2
          exact hdigs k hk1 hk2
        · intro _ hlt
          rw [hst3i] at hlt ⊢
          exact hstop hlt
        · intro _; exact hexp_ne
        · intro hc; cases hc
        · exact hexp_dig
        · intro hbig
          have hbigE : eState.big = false := by
            rw [← hst3big]; exact hbig
          have hexpEq := hexp hbigE
          rw [hst3exp, if_neg (by rw [hbigE]; decide), hexpEq]
          unfold nfExpVal
          by_cases hminus : parserNumberByte d iE = 0x2D
          · have hs : signInt = -1 := by simp [signInt, hminus]
            rw [hs]
            simp [hminus]
            rfl
          · have hs : signInt = 1 := by simp [signInt, hminus]
            rw [hs]
            simp [hminus]
            rfl
        · rw [hst3i]
          have happ1 := parserNumberDocSlice_append d (i0 := i2)
            (i := i2 + 1) (i' := eState.i) (by omega) (by omega)
          have hsingle1 : parserNumberDocSlice d i2 (i2 + 1) =
              [parserNumberByte d i2] := by
            have hs := parserNumberDocSlice_single d (i := i2)
              (by rw [← hn]; exact hcond.1)
            simpa using hs
          have hdropslice : parserNumberDocSlice d (i2 + 1) eState.i =
              parserNumberDocSlice d (i2 + 1) iSign ++
                parserNumberDocSlice d iSign eState.i :=
            parserNumberDocSlice_append d (by omega) (by omega)
          have hsingle2 : parserNumberDocSlice d (i2 + 1) iSign =
              [parserNumberByte d (i2 + 1)] := by
            have hs := parserNumberDocSlice_single d (i := i2 + 1)
              (by rw [← hn]; exact hsign.1)
            simpa [iSign, iE] using hs
          rw [happ1, hsingle1, hdropslice, hsingle2]
          simp [nfExpPart, nfExpSignList, expD, iE, iSign,
            List.singleton_append]
    · let iSign := iE
      have heqsign :
          (if iE < n ∧
              (parserNumberByte d iE = 0x2B ∨
                parserNumberByte d iE = 0x2D) then
            (if parserNumberByte d iE = 0x2D then (-1 : Int) else 1,
              iE + 1)
          else ((1 : Int), iE)) = ((1 : Int), iSign) := by
        simp [iSign, hsign]
      rw [heqsign] at h
      try dsimp only at h
      by_cases herr : iSign ≥ n ∨
          ModelFused.isDigit (parserNumberByte d iSign) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        try dsimp only at h
        have hdig0 :
            ModelFused.isDigit (parserNumberByte d iSign) = true := by
          cases hb : ModelFused.isDigit (parserNumberByte d iSign) with
          | true => rfl
          | false => exfalso; exact herr (Or.inr hb)
        let eState := parseNumberGeneralExpLoop d n iSign 0 false
        have hstate : st3 = (⟨eState.i,
            if eState.big then 0 else (1 : Int) * eState.exp,
            eState.big⟩ : NumberGeneralExpState) := by
          have h' : (⟨eState.i,
              if eState.big then 0 else (1 : Int) * eState.exp,
              eState.big⟩ : NumberGeneralExpState) = st3 := by
            injection h
          exact h'.symm
        have h0 := parseNumberGeneralExpAux_spec d n hn (n + 1)
          iSign 0 false (by omega) (by omega)
        have hspec' :
            iSign ≤ eState.i ∧ eState.i ≤ n ∧
            (∀ k, iSign ≤ k → k < eState.i →
              ModelFused.isDigit (parserNumberByte d k) = true) ∧
            (eState.i < n →
              ModelFused.isDigit (parserNumberByte d eState.i) = false) ∧
            (eState.big = false →
              eState.exp = Int.ofNat
                (decimalDigitsValue
                  (parserNumberDocSlice d iSign eState.i))) := by
          simpa [eState, parseNumberGeneralExpLoop] using h0
        rcases hspec' with ⟨hlo, hhi, hdigs, hstop, hexp⟩
        let expD := parserNumberDocSlice d iSign eState.i
        have hiSig_lt : iSign < eState.i := by
          by_cases hlt : iSign < eState.i
          · exact hlt
          · exfalso
            have heq : eState.i = iSign := by omega
            have hs := hstop (by omega)
            rw [heq, hdig0] at hs
            cases hs
        have hst3i : st3.i = eState.i := by rw [hstate]
        have hst3big : st3.big = eState.big := by rw [hstate]
        have hst3exp : st3.exp = if eState.big then 0
            else (1 : Int) * eState.exp := by rw [hstate]
        have hexp_ne : expD ≠ [] := by
          apply parserNumberDocSlice_ne_nil d
          · omega
          · rw [← hn]; exact hhi
        have hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39 := by
          intro b hb
          dsimp [expD] at hb
          exact parserNumberDocSlice_digits_bounds d
            (by rw [← hn]; exact hhi) hdigs b hb
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact true
        · exact parserNumberByte d i2
        · exact none
        · exact iSign
        · exact expD
        · exact hcondbool.symm
        · rw [hst3i]
        · rw [hst3i]; omega
        · rw [hst3i]; exact hhi
        · intro _
          constructor
          · dsimp [iSign, iE]; omega
          · rw [hst3i]; exact hiSig_lt
        · intro hc; cases hc
        · intro _
          exact ⟨rfl, hcond.2⟩
        · exact Or.inl rfl
        · intro _
          refine Or.inl ⟨rfl, by simp [iSign, iE], ?_⟩
          simpa [iE] using hsign
        · intro _ k hk1 hk2
          rw [hst3i] at hk2
          exact hdigs k hk1 hk2
        · intro _ hlt
          rw [hst3i] at hlt ⊢
          exact hstop hlt
        · intro _; exact hexp_ne
        · intro hc; cases hc
        · exact hexp_dig
        · intro hbig
          have hbigE : eState.big = false := by
            rw [← hst3big]; exact hbig
          have hexpEq := hexp hbigE
          rw [hst3exp, if_neg (by rw [hbigE]; decide), hexpEq]
          simp [nfExpVal]
          rfl
        · rw [hst3i]
          have happ1 := parserNumberDocSlice_append d (i0 := i2)
            (i := i2 + 1) (i' := eState.i) (by omega) (by omega)
          have hsingle1 : parserNumberDocSlice d i2 (i2 + 1) =
              [parserNumberByte d i2] := by
            have hs := parserNumberDocSlice_single d (i := i2)
              (by rw [← hn]; exact hcond.1)
            simpa using hs
          have hiSignEq : i2 + 1 = iSign := by simp [iSign, iE]
          rw [happ1, hsingle1, hiSignEq]
          simp [nfExpPart, nfExpSignList, expD, iSign, iE]
  · have hcondbool : decide (i2 < n ∧
        (parserNumberByte d i2 = 0x65 ∨
          parserNumberByte d i2 = 0x45)) = false :=
      decide_eq_false_iff_not.mpr hcond
    rw [if_neg hcond] at h
    try dsimp only at h
    have hstate : st3 = (⟨i2, 0, false⟩ :
        NumberGeneralExpState) := by
      have h' : (⟨i2, 0, false⟩ :
          NumberGeneralExpState) = st3 := by injection h
      exact h'.symm
    subst st3
    let expD := parserNumberDocSlice d i2 i2
    have hexpD_nil : expD = [] := by
      simp [expD, parserNumberDocSlice]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact false
    · exact 0x65
    · exact none
    · exact i2
    · exact expD
    · exact hcondbool.symm
    · rw [hexpD_nil]; simp [parserNumberDocSlice_self]
    · exact Nat.le_refl i2
    · exact hi2n
    · intro hc; cases hc
    · intro _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hc; cases hc
    · exact Or.inl rfl
    · intro hc; cases hc
    · intro hc; cases hc
    · intro hc; cases hc
    · intro hc; cases hc
    · intro _; exact hexpD_nil
    · intro b hb
      rw [hexpD_nil] at hb
      cases hb
    · intro _
      simp [nfExpVal]
    · rw [hexpD_nil]
      simp [parserNumberDocSlice_self, nfExpPart]

private theorem parseNumberGeneralFracRes_error_model
    {d : Bytes} {n start i1 off : Nat} (hn : n = d.size)
    (hstart : start < i1)
    {mant1 nd1 : Nat} {ov1 : Bool}
    (h : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = .error off) :
    ModelFused.numberFinish d start i1 hstart =
      ModelFused.Step.bad ⟨.badNumber, off⟩ := by
  unfold parseNumberGeneralFracRes at h
  by_cases hdot : i1 < n ∧ parserNumberByte d i1 = 0x2E
  · rw [if_pos hdot] at h
    try dsimp only at h
    have herr : i1 + 1 ≥ n ∨
        ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false := by
      by_cases hc : i1 + 1 ≥ n ∨
          ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false
      · exact hc
      · exfalso
        rw [if_neg hc] at h
        cases h
    rw [if_pos herr] at h
    have hoff : i1 + 1 = off := by injection h
    rw [← hoff]
    have hi1d : i1 < d.size := by rw [← hn]; exact hdot.1
    have hg1 : d[i1]? = some (parserNumberByte d i1) :=
      parserNumberByte_getElem? hi1d
    unfold ModelFused.numberFinish
    rw [hg1, hdot.2]
    dsimp only
    by_cases hlt2 : i1 + 1 < n
    · have hg2 : d[i1 + 1]? = some (parserNumberByte d (i1 + 1)) := by
        apply parserNumberByte_getElem?
        rw [← hn]
        exact hlt2
      rw [hg2]
      dsimp only
      have hfalse :
          ModelFused.isDigit (parserNumberByte d (i1 + 1)) = false := by
        rcases herr with hge | hf
        · omega
        · exact hf
      simp [hfalse]
    · have hnone : d[i1 + 1]? = none :=
        bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
      rw [hnone]
      rfl
  · rw [if_neg hdot] at h
    cases h

private theorem parseNumberGeneralExpRes_error_model
    {d : Bytes} {n start i2 off : Nat} (hn : n = d.size)
    (hstart : start < i2)
    (h : parseNumberGeneralExpRes d n i2 = .error off) :
    ModelFused.numberFinishExp d start i2 hstart =
      ModelFused.Step.bad ⟨.badNumber, off⟩ := by
  unfold parseNumberGeneralExpRes at h
  by_cases hcond : i2 < n ∧
      (parserNumberByte d i2 = 0x65 ∨ parserNumberByte d i2 = 0x45)
  · rw [if_pos hcond] at h
    try dsimp only at h
    let iE := i2 + 1
    by_cases hsign : iE < n ∧
        (parserNumberByte d iE = 0x2B ∨ parserNumberByte d iE = 0x2D)
    · let signVal : Int :=
        if parserNumberByte d iE = 0x2D then (-1 : Int) else 1
      let iSign := iE + 1
      have heqsign :
          (if iE < n ∧
              (parserNumberByte d iE = 0x2B ∨
                parserNumberByte d iE = 0x2D) then
            (if parserNumberByte d iE = 0x2D then (-1 : Int) else 1,
              iE + 1)
          else ((1 : Int), iE)) = (signVal, iSign) := by
        simp [signVal, iSign, hsign]
      rw [heqsign] at h
      try dsimp only at h
      have herr : iSign ≥ n ∨
          ModelFused.isDigit (parserNumberByte d iSign) = false := by
        by_cases hc : iSign ≥ n ∨
            ModelFused.isDigit (parserNumberByte d iSign) = false
        · exact hc
        · exfalso
          rw [if_neg hc] at h
          cases h
      rw [if_pos herr] at h
      have hoff : iSign = off := by injection h
      rw [← hoff]
      have hi2d : i2 < d.size := by rw [← hn]; exact hcond.1
      have hg2 : d[i2]? = some (parserNumberByte d i2) :=
        parserNumberByte_getElem? hi2d
      have hgiE : d[i2 + 1]? = some (parserNumberByte d (i2 + 1)) := by
        apply parserNumberByte_getElem?
        rw [← hn]
        simpa [iE] using hsign.1
      have hpm : parserNumberByte d (i2 + 1) = 0x2B ∨
          parserNumberByte d (i2 + 1) = 0x2D := by
        simpa [iE] using hsign.2
      have hk_eq :
          (if d[i2 + 1]? = some 0x2B ∨ d[i2 + 1]? = some 0x2D
            then i2 + 1 + 1 else i2 + 1) = i2 + 2 := by
        rcases hpm with hb | hb <;> simp [hgiE, hb]
      unfold ModelFused.numberFinishExp
      rw [hg2]
      dsimp only
      rw [if_pos hcond.2]
      try dsimp only
      simp only [hk_eq]
      by_cases hlt : i2 + 2 < n
      · have hg3 : d[i2 + 2]? =
            some (parserNumberByte d (i2 + 2)) := by
          apply parserNumberByte_getElem?
          rw [← hn]
          exact hlt
        simp only [hg3]
        have hfalse :
            ModelFused.isDigit (parserNumberByte d (i2 + 2)) = false := by
          rcases herr with hge | hf
          · omega
          · simpa [iSign, iE] using hf
        simp only [hfalse, Bool.false_eq_true, if_false]
        have hoffeq : i2 + 2 = iSign := by
          dsimp [iSign, iE]
        rw [hoffeq]
      · have hnone : d[i2 + 2]? = none :=
          bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
        simp only [hnone]
        have hoffeq : i2 + 2 = iSign := by
          dsimp [iSign, iE]
        rw [hoffeq]
    · let iSign := iE
      have heqsign :
          (if iE < n ∧
              (parserNumberByte d iE = 0x2B ∨
                parserNumberByte d iE = 0x2D) then
            (if parserNumberByte d iE = 0x2D then (-1 : Int) else 1,
              iE + 1)
          else ((1 : Int), iE)) = ((1 : Int), iSign) := by
        simp [iSign, hsign]
      rw [heqsign] at h
      try dsimp only at h
      have herr : iSign ≥ n ∨
          ModelFused.isDigit (parserNumberByte d iSign) = false := by
        by_cases hc : iSign ≥ n ∨
            ModelFused.isDigit (parserNumberByte d iSign) = false
        · exact hc
        · exfalso
          rw [if_neg hc] at h
          cases h
      rw [if_pos herr] at h
      have hoff : iSign = off := by injection h
      rw [← hoff]
      have hi2d : i2 < d.size := by rw [← hn]; exact hcond.1
      have hg2 : d[i2]? = some (parserNumberByte d i2) :=
        parserNumberByte_getElem? hi2d
      have hnot : ¬ (d[i2 + 1]? = some 0x2B ∨
          d[i2 + 1]? = some 0x2D) := by
        by_cases hlt : i2 + 1 < n
        · have hg : d[i2 + 1]? =
              some (parserNumberByte d (i2 + 1)) := by
            apply parserNumberByte_getElem?
            rw [← hn]
            exact hlt
          rw [hg]
          rintro (h1 | h1)
          · have hb : parserNumberByte d (i2 + 1) = 0x2B :=
              Option.some.inj h1
            apply hsign
            exact ⟨by simpa [iE] using hlt,
              Or.inl (by simpa [iE] using hb)⟩
          · have hb : parserNumberByte d (i2 + 1) = 0x2D :=
              Option.some.inj h1
            apply hsign
            exact ⟨by simpa [iE] using hlt,
              Or.inr (by simpa [iE] using hb)⟩
        · have hnone : d[i2 + 1]? = none :=
            bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
          rw [hnone]
          rintro (h1 | h1) <;> cases h1
      have hk_eq :
          (if d[i2 + 1]? = some 0x2B ∨ d[i2 + 1]? = some 0x2D
            then i2 + 1 + 1 else i2 + 1) = i2 + 1 := by
        rw [if_neg hnot]
      unfold ModelFused.numberFinishExp
      rw [hg2]
      dsimp only
      rw [if_pos hcond.2]
      try dsimp only
      simp only [hk_eq]
      by_cases hlt : i2 + 1 < n
      · have hg3 : d[i2 + 1]? =
            some (parserNumberByte d (i2 + 1)) := by
          apply parserNumberByte_getElem?
          rw [← hn]
          exact hlt
        simp only [hg3]
        have hfalse :
            ModelFused.isDigit (parserNumberByte d (i2 + 1)) = false := by
          rcases herr with hge | hf
          · omega
          · simpa [iSign, iE] using hf
        simp only [hfalse, Bool.false_eq_true, if_false]
        have hoffeq : i2 + 1 = iSign := by
          dsimp [iSign, iE]
        rw [hoffeq]
      · have hnone : d[i2 + 1]? = none :=
          bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
        simp only [hnone]
        have hoffeq : i2 + 1 = iSign := by
          dsimp [iSign, iE]
        rw [hoffeq]
  · rw [if_neg hcond] at h
    cases h

private def NumberGeneralLexemeFacts
    (d : Bytes) (n start i0 i1 stop : Nat) (neg hasDot hasExp : Bool)
    (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8) : Prop :=
  intD = parserNumberDocSlice d i0 i1 ∧
  parserNumberDocSlice d start stop =
    nfLex neg hasDot hasExp eChar esign intD fracD expD ∧
  start < stop ∧ stop ≤ n ∧
  intD ≠ [] ∧
  (∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
  (intD.head? = some 0x30 → intD.length = 1) ∧
  IntPart (ByteString.literal intD) ∧
  (∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
  (hasDot = false → fracD = []) ∧
  (hasDot = true → fracD ≠ []) ∧
  (hasExp = true → eChar = 0x65 ∨ eChar = 0x45) ∧
  (esign = none ∨ esign = some 0x2B ∨ esign = some 0x2D) ∧
  (hasExp = true → expD ≠ []) ∧
  (∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
  RunEndAt d stop ∧
  parserNumberDocSlice d start stop ≠ []

private theorem parseNumberGeneralTail_rich
    {d : Bytes} {n start : Nat} {neg : Bool}
    {i0 i1 mant1 nd1 : Nat} {ov1 : Bool}
    (hn : n = d.size) (hstart_lt : start < i1) (hi1n : i1 ≤ n)
    (hslice_sign : parserNumberDocSlice d start i1 =
      nfSignList neg ++ parserNumberDocSlice d i0 i1)
    (hi0le : i0 ≤ i1)
    (hint_ne : parserNumberDocSlice d i0 i1 ≠ [])
    (hint_dig : ∀ b ∈ parserNumberDocSlice d i0 i1, 0x30 ≤ b ∧ b ≤ 0x39)
    (hint_zero : (parserNumberDocSlice d i0 i1).head? = some 0x30 →
      (parserNumberDocSlice d i0 i1).length = 1)
    (hint_part : IntPart (ByteString.literal (parserNumberDocSlice d i0 i1)))
    (hmant1 : ov1 = false →
      mant1 = decimalDigitsValue (parserNumberDocSlice d i0 i1))
    (hnd1 : nd1 = i1 - i0)
    (hbound1 : ov1 = false → mant1 ≤ u64Max)
    (r : NumberGeneralResult)
    (h : parseNumberGeneralTail d n start neg i1 mant1 nd1 ov1 = r) :
    match r with
    | .refused reason off =>
        reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n ∧
        ModelFused.numberFinish d start i1 hstart_lt =
          ModelFused.Step.bad ⟨.badNumber, off⟩
    | .signed stop v =>
        ∃ (intD fracD expD : List UInt8) (hasDot hasExp : Bool)
          (eChar : UInt8) (esign : Option UInt8),
          NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot hasExp
            eChar esign intD fracD expD ∧
          hasDot = false ∧ hasExp = false ∧
          parseDecimalLong
            (parserNumberDocSlice d start stop ++ [0]) = .ok v
    | .unsigned stop v =>
        ∃ (intD fracD expD : List UInt8) (hasDot hasExp : Bool)
          (eChar : UInt8) (esign : Option UInt8),
          NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot hasExp
            eChar esign intD fracD expD ∧
          hasDot = false ∧ hasExp = false ∧
          parseDecimalLong
            (parserNumberDocSlice d start stop ++ [0]) =
              .ok (Int.ofNat v)
    | .float stop f =>
        ∃ (intD fracD expD : List UInt8) (hasDot hasExp : Bool)
          (eChar : UInt8) (esign : Option UInt8),
          NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot hasExp
            eChar esign intD fracD expD ∧
          floatOfDecimalBytes
            (parserNumberDocSlice d start stop ++ [0]) = some f
    | .bigint stop lex =>
        ∃ (intD fracD expD : List UInt8) (hasDot hasExp : Bool)
          (eChar : UInt8) (esign : Option UInt8),
          NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot hasExp
            eChar esign intD fracD expD ∧
          lex = parserNumberDocSlice d start stop ∧ lex ≠ []
    | .floatLexeme stop lex =>
        ∃ (intD fracD expD : List UInt8) (hasDot hasExp : Bool)
          (eChar : UInt8) (esign : Option UInt8),
          NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot hasExp
            eChar esign intD fracD expD ∧
          lex = parserNumberDocSlice d start stop ∧ lex ≠ [] := by
  unfold parseNumberGeneralTail at h
  simp only [parseNumberGeneralHasDot, parseNumberGeneralHasExp] at h
  try dsimp only at h
  generalize hfr : parseNumberGeneralFracRes d n i1 mant1 nd1 ov1 = fr at h
  cases fr with
  | error off =>
      try dsimp only at h
      cases h
      have hbnd := parseNumberGeneralFracRes_error d n start i1 mant1 nd1 ov1
        off (Nat.le_of_lt hstart_lt) hi1n hfr
      have hmod := parseNumberGeneralFracRes_error_model hn hstart_lt hfr
      exact ⟨rfl, hbnd.1, hbnd.2, hmod⟩
  | ok st2 =>
      obtain ⟨hasDot, fracD, hHasDotEq, hFracDeq, hlo1, hhi1, hdotPos,
        hdotEq, hfracDigs, hfracStop, hfracNe, hfracNil, hfracDigB,
        hnd2, hfrac2, hmant2, hfracSlice⟩ :=
        parseNumberGeneralFracRes_info d n hn i1 mant1 nd1 ov1 hi1n st2 hfr
      have hstart_st2 : start < st2.i := by omega
      have hi1p1_lt_of_dot : hasDot = true → i1 + 1 < st2.i := by
        intro hdotB
        have hpos := hdotPos hdotB
        by_cases hlt : i1 + 1 < st2.i
        · exact hlt
        · exfalso
          have heq : st2.i = i1 + 1 := by omega
          apply hfracNe hdotB
          rw [hFracDeq, heq]
          simp [parserNumberDocSlice]
      have hHasDotBool : hasDot =
          (if i1 < n ∧ parserNumberByte d i1 = 0x2E then true else false) := by
        by_cases hp : i1 < n ∧ parserNumberByte d i1 = 0x2E
        · simp [hHasDotEq, hp]
        · simp [hHasDotEq, hp]
      have hfinish_eq_exp :
          ModelFused.numberFinish d start i1 hstart_lt =
            ModelFused.numberFinishExp d start st2.i hstart_st2 := by
        unfold ModelFused.numberFinish
        by_cases hdotB : hasDot = true
        · have hcond : i1 < n ∧ parserNumberByte d i1 = 0x2E := by
            rw [hHasDotEq] at hdotB
            exact decide_eq_true_eq.mp hdotB
          have hi1p1_lt := hi1p1_lt_of_dot hdotB
          have hi1d : i1 < d.size := by rw [← hn]; exact hcond.1
          rw [parserNumberByte_getElem? hi1d, hcond.2]
          dsimp only
          have hi2d : i1 + 1 < d.size := by
            rw [← hn]; omega
          have hg : d[i1 + 1]? =
              some (parserNumberByte d (i1 + 1)) :=
            parserNumberByte_getElem? hi2d
          rw [hg]
          dsimp only
          have hdig : ModelFused.isDigit
              (parserNumberByte d (i1 + 1)) = true :=
            hfracDigs hdotB (i1 + 1) (Nat.le_refl _) hi1p1_lt
          have hrun := digitRunLen_drop_of_run hn
            (Nat.le_of_lt hi1p1_lt) hhi1
            (fun k hk1 hk2 => hfracDigs hdotB k hk1 hk2)
            (hfracStop hdotB)
          have hnum : i1 + 1 + ModelFused.digitRunLen
              ((d.drop (i1 + 1)).toList) = st2.i := by
            rw [hrun]; omega
          simp only [hdig, if_true, hnum]
        · have hdotF : hasDot = false := by
            cases hD : hasDot with
            | false => rfl
            | true => exact absurd hD hdotB
          have hnotP : ¬ (i1 < n ∧ parserNumberByte d i1 = 0x2E) := by
            intro hc
            have hdec : decide (i1 < n ∧
                parserNumberByte d i1 = 0x2E) = true :=
              decide_eq_true_eq.mpr hc
            rw [← hHasDotEq] at hdec
            rw [hdotF] at hdec
            cases hdec
          have hi2eq : st2.i = i1 := hdotEq hdotF
          by_cases hlt : i1 < n
          · have hi1d : i1 < d.size := by rw [← hn]; exact hlt
            have hg : d[i1]? = some (parserNumberByte d i1) :=
              parserNumberByte_getElem? hi1d
            rw [hg]
            split
            · rename_i hsome
              exfalso
              have hb : parserNumberByte d i1 = 0x2E :=
                Option.some.inj hsome
              exact hnotP ⟨hlt, hb⟩
            · try dsimp only
              simpa [hi2eq]
          · have hnone : d[i1]? = none :=
              bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
            rw [hnone]
            try dsimp only
            simpa [hi2eq]
      try dsimp only at h
      generalize hexp : parseNumberGeneralExpRes d n st2.i = ex at h
      cases ex with
      | error off =>
          try dsimp only at h
          cases h
          have hbnd := parseNumberGeneralExpRes_error d n start st2.i off
            (by omega : start ≤ st2.i) hhi1 hexp
          have hmod := parseNumberGeneralExpRes_error_model hn hstart_st2 hexp
          exact ⟨rfl, hbnd.1, hbnd.2, hfinish_eq_exp.trans hmod⟩
      | ok st3 =>
          obtain ⟨hasExp, eChar, esign, iSign, expD, hHasExpEq, hExpDeq,
            hlo2, hhi2, hpos, hfalse, heChar, hesign, hsignRel, heDigs,
            heStop, hexpNe, hexpNil, hexpDigB, hexpVal, hexpSlice⟩ :=
            parseNumberGeneralExpRes_info d n hn st2.i hhi1 st3 hexp
          have hHasExpBool : hasExp =
              (if st2.i < n ∧
                  (parserNumberByte d st2.i = 0x65 ∨
                    parserNumberByte d st2.i = 0x45)
                then true else false) := by
            by_cases hp : st2.i < n ∧
                (parserNumberByte d st2.i = 0x65 ∨
                  parserNumberByte d st2.i = 0x45)
            · simp [hHasExpEq, hp]
            · simp [hHasExpEq, hp]
          try dsimp only at h
          rw [← hHasDotBool, ← hHasExpBool] at h
          by_cases hrend : st3.i < n ∧
              ModelFused.isRunEnd (parserNumberByte d st3.i) = false
          · rw [if_pos hrend] at h
            try dsimp only at h
            cases h
            have hfinish_exp_done :
                ModelFused.numberFinishExp d start st2.i hstart_st2 =
                  ModelFused.numberDone d start st3.i (by omega) := by
              unfold ModelFused.numberFinishExp
              by_cases hExpT : hasExp = true
              · have hc : st2.i < n ∧
                    (parserNumberByte d st2.i = 0x65 ∨
                      parserNumberByte d st2.i = 0x45) := by
                  rw [hHasExpEq] at hExpT
                  exact decide_eq_true_eq.mp hExpT
                have hi2d : st2.i < d.size := by rw [← hn]; exact hc.1
                rw [parserNumberByte_getElem? hi2d]
                dsimp only
                have hdi : parserNumberByte d st2.i = eChar :=
                  (heChar hExpT).1.symm
                rw [hdi]
                have hce : eChar = 0x65 ∨ eChar = 0x45 :=
                  (heChar hExpT).2
                rw [if_pos hce]
                try dsimp only
                have hsignRelT := hsignRel hExpT
                have hk_eq :
                    (if d[st2.i + 1]? = some 0x2B ∨
                        d[st2.i + 1]? = some 0x2D
                      then st2.i + 1 + 1 else st2.i + 1) = iSign := by
                  rcases hsignRelT with
                    ⟨hsignNone, hiSignEq, hno⟩ |
                    ⟨c, hsignSome, hiSignEq, hlt1, hbytec, hcpm⟩
                  · rw [hiSignEq]
                    have hnot : ¬ (d[st2.i + 1]? = some 0x2B ∨
                        d[st2.i + 1]? = some 0x2D) := by
                      by_cases hlt : st2.i + 1 < n
                      · have hg := parserNumberByte_getElem?
                          (d := d) (i := st2.i + 1)
                          (by rw [← hn]; exact hlt)
                        rw [hg]
                        rintro (h1 | h1)
                        · have hb : parserNumberByte d (st2.i + 1) = 0x2B :=
                            Option.some.inj h1
                          exact hno ⟨hlt, Or.inl hb⟩
                        · have hb : parserNumberByte d (st2.i + 1) = 0x2D :=
                            Option.some.inj h1
                          exact hno ⟨hlt, Or.inr hb⟩
                      · have hnone := bytes_getElem?_none_of_size_le
                          (d := d) (i := st2.i + 1)
                          (by rw [← hn]; omega)
                        rw [hnone]
                        rintro (h1 | h1) <;> cases h1
                    rw [if_neg hnot]
                  · have hg := parserNumberByte_getElem? (d := d)
                      (i := st2.i + 1) (by rw [← hn]; exact hlt1)
                    have hbpm : parserNumberByte d (st2.i + 1) = 0x2B ∨
                        parserNumberByte d (st2.i + 1) = 0x2D := by
                      rcases hcpm with hb | hb
                      · left; rw [← hbytec]; exact hb
                      · right; rw [← hbytec]; exact hb
                    have hk : (if d[st2.i + 1]? = some 0x2B ∨
                          d[st2.i + 1]? = some 0x2D
                        then st2.i + 1 + 1 else st2.i + 1) =
                        st2.i + 1 + 1 := by
                      rw [hg]
                      have hcond : some (parserNumberByte d (st2.i + 1)) =
                          some 0x2B ∨
                          some (parserNumberByte d (st2.i + 1)) =
                            some 0x2D := by
                        rcases hbpm with hb | hb
                        · left; rw [hb]
                        · right; rw [hb]
                      rw [if_pos hcond]
                    have hi : iSign = st2.i + 1 + 1 := by omega
                    rw [hk, hi]
                simp only [hk_eq]
                have hiSig_lt3 : iSign < st3.i := (hpos hExpT).2
                have hiSig_d : iSign < d.size := by
                  rw [← hn]; omega
                rw [parserNumberByte_getElem? hiSig_d]
                dsimp only
                have hdigSign : ModelFused.isDigit
                    (parserNumberByte d iSign) = true :=
                  heDigs hExpT iSign (Nat.le_refl _) hiSig_lt3
                have hrun := digitRunLen_drop_of_run hn
                  (Nat.le_of_lt hiSig_lt3) hhi2
                  (fun k hk1 hk2 => heDigs hExpT k hk1 hk2)
                  (heStop hExpT)
                have hknum : iSign + ModelFused.digitRunLen
                    ((d.drop iSign).toList) = st3.i := by
                  rw [hrun]; omega
                simp only [hdigSign, if_true, hknum]
              · have hExpF : hasExp = false := by
                  cases hE : hasExp with
                  | false => rfl
                  | true => exact absurd hE hExpT
                rcases hfalse hExpF with
                  ⟨hi3eq, _, _, _, _, _⟩
                have hnotE : ¬ (st2.i < n ∧
                    (parserNumberByte d st2.i = 0x65 ∨
                      parserNumberByte d st2.i = 0x45)) := by
                  intro hc
                  have hdec : decide (st2.i < n ∧
                      (parserNumberByte d st2.i = 0x65 ∨
                        parserNumberByte d st2.i = 0x45)) = true :=
                    decide_eq_true_eq.mpr hc
                  rw [← hHasExpEq] at hdec
                  rw [hExpF] at hdec
                  cases hdec
                by_cases hlt : st2.i < n
                · have hi2d : st2.i < d.size := by rw [← hn]; exact hlt
                  rw [parserNumberByte_getElem? hi2d]
                  dsimp only
                  have hne : ¬ (parserNumberByte d st2.i = 0x65 ∨
                      parserNumberByte d st2.i = 0x45) :=
                    fun hh => hnotE ⟨hlt, hh⟩
                  rw [if_neg hne]
                  try dsimp only
                  simpa [hi3eq]
                · have hnone : d[st2.i]? = none :=
                    bytes_getElem?_none_of_size_le (by rw [← hn]; omega)
                  rw [hnone]
                  try dsimp only
                  simpa [hi3eq]
            have hdone_bad :
                ModelFused.numberDone d start st3.i (by omega) =
                  ModelFused.Step.bad ⟨.badNumber, st3.i⟩ := by
              unfold ModelFused.numberDone
              have hi3d : st3.i < d.size := by
                rw [← hn]; exact hrend.1
              rw [parserNumberByte_getElem? hi3d]
              dsimp only
              have hrf : ModelFused.isRunEnd
                  (parserNumberByte d st3.i) = false := hrend.2
              simp [hrf]
            exact ⟨rfl, by omega, hhi2,
              hfinish_eq_exp.trans (hfinish_exp_done.trans hdone_bad)⟩
          · rw [if_neg hrend] at h
            try dsimp only at h
            let intD := parserNumberDocSlice d i0 i1
            have hstart_stop : start < st3.i := by omega
            have hslice_total : parserNumberDocSlice d start st3.i =
                nfLex neg hasDot hasExp eChar esign intD fracD expD := by
              have h1 := parserNumberDocSlice_append d (i0 := start)
                (i := st2.i) (i' := st3.i) (by omega) (by omega)
              have h2 := parserNumberDocSlice_append d (i0 := start)
                (i := i1) (i' := st2.i) (Nat.le_of_lt hstart_lt) (by omega)
              rw [h1, h2, hslice_sign, hfracSlice, hexpSlice]
              simp [nfLex, intD, List.append_assoc]
            have hrend' : ¬ (st3.i < n ∧ ModelFused.isRunEnd
                (if st3.i < n then parserNumberByte d st3.i else 0) =
                  false) := by
              by_cases hlt : st3.i < n
              · simpa [hlt] using hrend
              · simp [hlt]
            have hrunend : RunEndAt d st3.i :=
              runEndAt_of_tail_condition hn hhi2 hrend'
            have hlex_ne : parserNumberDocSlice d start st3.i ≠ [] :=
              parserNumberDocSlice_ne_nil d hstart_stop
                (by rw [← hn]; exact hhi2)
            have hcommon : NumberGeneralLexemeFacts d n start i0 i1 st3.i
                neg hasDot hasExp eChar esign intD fracD expD :=
              ⟨rfl, hslice_total, hstart_stop, hhi2, hint_ne, hint_dig,
                hint_zero, hint_part, hfracDigB, hfracNil, hfracNe,
                (fun hh => (heChar hh).2), hesign, hexpNe, hexpDigB,
                hrunend, hlex_ne⟩
            by_cases hbor : (hasDot || hasExp) = true
            · rw [if_pos hbor] at h
              try dsimp only at h
              by_cases hfin : st2.overflow = false ∧ st3.big = false ∧
                  st2.nd ≤ 15 ∧
                  (-22 : Int) ≤ st3.exp - Int.ofNat st2.frac ∧
                  st3.exp - Int.ofNat st2.frac ≤ 22
              · rw [if_pos hfin] at h
                try dsimp only at h
                cases h
                have hst2mant : st2.mant = nfMant intD fracD := by
                  rcases hmant2 hfin.1 with ⟨hov1, hm⟩
                  have hm1 := hmant1 hov1
                  rw [hm, hm1]
                  rfl
                have he10 : st3.exp - Int.ofNat st2.frac =
                    nfE10 hasExp esign expD fracD := by
                  rw [hexpVal hfin.2.1, hfrac2]
                  simp [nfE10]
                have hint_len : intD.length = i1 - i0 := by
                  dsimp [intD]
                  apply parserNumberDocSlice_length_eq d
                  rw [← hn]; exact hi1n
                have hnd_len : intD.length + fracD.length = st2.nd := by
                  rw [hnd2, hnd1, ← hint_len]
                have hnfMant_lt : nfMant intD fracD < 2 ^ 53 := by
                  have hmant_digits : nfMant intD fracD =
                      decimalDigitsValue (intD ++ fracD) := by
                    unfold nfMant
                    rw [decimalDigitsValue_append]
                  have hdigall : ∀ b ∈ intD ++ fracD,
                      0x30 ≤ b ∧ b ≤ 0x39 := by
                    intro b hb
                    rcases List.mem_append.mp hb with hb | hb
                    · exact hint_dig b hb
                    · exact hfracDigB b hb
                  have hlt := decimalDigitsValue_lt_pow10
                    (intD ++ fracD) hdigall
                  have hlen : (intD ++ fracD).length = st2.nd := by
                    rw [List.length_append]; exact hnd_len
                  rw [hlen] at hlt
                  have hpow : 10 ^ st2.nd ≤ 10 ^ 15 :=
                    Nat.pow_le_pow_right (by decide) hfin.2.2.1
                  have h15 : 10 ^ 15 < 2 ^ 53 := by decide
                  rw [hmant_digits]
                  omega
                have hlo22 : (-22 : Int) ≤
                    nfE10 hasExp esign expD fracD := by
                  rw [← he10]; exact hfin.2.2.2.1
                have hhi22 : nfE10 hasExp esign expD fracD ≤ 22 := by
                  rw [← he10]; exact hfin.2.2.2.2
                have hmodel := leanFloatOps_scientific_eq
                  (nfMant intD fracD) (nfE10 hasExp esign expD fracD)
                  hnfMant_lt hlo22 hhi22
                have hmodel' :
                    (if (st3.exp - Int.ofNat st2.frac) > 0 then
                       leanFloatOps.mul
                         (leanFloatOps.ofUInt64 (UInt64.ofNat st2.mant))
                         (pow10 (st3.exp - Int.ofNat st2.frac).toNat)
                     else if (st3.exp - Int.ofNat st2.frac) < 0 then
                       leanFloatOps.div
                         (leanFloatOps.ofUInt64 (UInt64.ofNat st2.mant))
                         (pow10 (-(st3.exp - Int.ofNat st2.frac)).toNat)
                     else leanFloatOps.ofUInt64
                         (UInt64.ofNat st2.mant)) =
                    Float.ofModel (Float.Model.ofScientific
                      (nfMant intD fracD)
                      (nfE10 hasExp esign expD fracD)) := by
                  rw [hst2mant, he10]
                  simpa [leanFloatOps] using hmodel
                have hv_eq :
                    (if neg then
                       -(if (st3.exp - Int.ofNat st2.frac) > 0 then
                           leanFloatOps.mul
                             (leanFloatOps.ofUInt64
                               (UInt64.ofNat st2.mant))
                             (pow10 (st3.exp - Int.ofNat st2.frac).toNat)
                         else if (st3.exp - Int.ofNat st2.frac) < 0 then
                           leanFloatOps.div
                             (leanFloatOps.ofUInt64
                               (UInt64.ofNat st2.mant))
                             (pow10 (-(st3.exp - Int.ofNat st2.frac)).toNat)
                         else leanFloatOps.ofUInt64
                             (UInt64.ofNat st2.mant))
                     else
                       (if (st3.exp - Int.ofNat st2.frac) > 0 then
                           leanFloatOps.mul
                             (leanFloatOps.ofUInt64
                               (UInt64.ofNat st2.mant))
                             (pow10 (st3.exp - Int.ofNat st2.frac).toNat)
                         else if (st3.exp - Int.ofNat st2.frac) < 0 then
                           leanFloatOps.div
                             (leanFloatOps.ofUInt64
                               (UInt64.ofNat st2.mant))
                             (pow10 (-(st3.exp - Int.ofNat st2.frac)).toNat)
                         else leanFloatOps.ofUInt64
                             (UInt64.ofNat st2.mant))) =
                    (if neg then
                       -Float.ofModel (Float.Model.ofScientific
                         (nfMant intD fracD)
                         (nfE10 hasExp esign expD fracD))
                     else
                       Float.ofModel (Float.Model.ofScientific
                         (nfMant intD fracD)
                         (nfE10 hasExp esign expD fracD))) := by
                  by_cases hnneg : neg = true
                  · rw [hnneg]
                    simp only [if_true]
                    rw [hmodel']
                  · have hnf : neg = false := by cases neg <;> simp_all
                    rw [hnf]
                    try simp only [if_false]
                    rw [hmodel']
                have hparseFloat := parseDecimalFloatList_of_components
                  neg hasDot hasExp eChar esign intD fracD expD
                  hint_ne hint_dig hfracDigB hexpDigB hfracNil hfracNe
                  (fun hh => (heChar hh).2) hesign hexpNe
                refine ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
                  hcommon, ?_⟩
                unfold floatOfDecimalBytes
                rw [hslice_total, hparseFloat]
                rw [hv_eq]
              · rw [if_neg hfin] at h
                try dsimp only at h
                cases h
                exact ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
                  hcommon, rfl, hlex_ne⟩
            · have hdotF : hasDot = false := by
                cases hasDot with
                | false => rfl
                | true => exfalso; apply hbor; simp
              have hexpF : hasExp = false := by
                cases hasExp with
                | false => rfl
                | true => exfalso; apply hbor; simp
              rw [if_neg hbor] at h
              try dsimp only at h
              by_cases hovT : st2.overflow = true
              · rw [if_pos hovT] at h
                try dsimp only at h
                cases h
                exact ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
                  hcommon, rfl, hlex_ne⟩
              · have hovF : st2.overflow = false := by
                  cases h2 : st2.overflow with
                  | false => rfl
                  | true => exact absurd h2 hovT
                rw [if_neg hovT] at h
                try dsimp only at h
                have hlex_eq : parserNumberDocSlice d start st3.i =
                    nfSignList neg ++ intD := by
                  rw [hslice_total, hdotF, hexpF]
                  simp [nfLex, nfFracPart, nfExpPart, hfracNil hdotF]
                have hval_eq : st2.mant = decimalDigitsValue intD := by
                  rcases hmant2 hovF with ⟨hov1, hm⟩
                  have hm1 := hmant1 hov1
                  have hfnil := hfracNil hdotF
                  rw [hm, hm1, hfnil]
                  simp [intD, decimalDigitsValue_nil]
                rcases hmant2 hovF with ⟨hov1, _⟩
                have hm1 := hmant1 hov1
                have hbnd := hbound1 hov1
                have hle_mant : st2.mant ≤ u64Max := by
                  rw [hval_eq, ← hm1]
                  exact hbnd
                have hdigit_le : intD.length ≤ maxDecimalDigits :=
                  parseNumberDigitsLength_le hint_ne hint_dig hint_zero
                    hval_eq hle_mant
                by_cases hnegT : neg = true
                · have hparse_neg_digits :
                      parseDecimalLong
                        (parserNumberDocSlice d start st3.i ++ [0]) =
                        .ok (-(Int.ofNat (decimalDigitsValue intD))) := by
                    have hsl : parserNumberDocSlice d start st3.i =
                        0x2D :: intD := by
                      rw [hlex_eq]; simp [nfSignList, hnegT]
                    rw [hsl]
                    exact parseDecimalLong_neg_digits hint_ne hint_dig
                      hdigit_le
                  rw [if_pos hnegT] at h
                  try dsimp only at h
                  by_cases hgt : st2.mant > 2 ^ 63
                  · rw [if_pos hgt] at h
                    try dsimp only at h
                    cases h
                    exact ⟨intD, fracD, expD, hasDot, hasExp, eChar,
                      esign, hcommon, rfl, hlex_ne⟩
                  · rw [if_neg hgt] at h
                    by_cases heq : st2.mant = 2 ^ 63
                    · rw [if_pos heq] at h
                      try dsimp only at h
                      cases h
                      have hparse := hparse_neg_digits
                      have hdval : decimalDigitsValue intD = 2 ^ 63 := by
                        rw [← hval_eq]; exact heq
                      rw [hdval] at hparse
                      exact ⟨intD, fracD, expD, hasDot, hasExp, eChar,
                        esign, hcommon, hdotF, hexpF, hparse⟩
                    · rw [if_neg heq] at h
                      try dsimp only at h
                      cases h
                      have hparse := hparse_neg_digits
                      rw [← hval_eq] at hparse
                      exact ⟨intD, fracD, expD, hasDot, hasExp, eChar,
                        esign, hcommon, hdotF, hexpF, hparse⟩
                · have hnegF : neg = false := by
                    cases neg <;> simp_all
                  have hparse_of_digits :
                      parseDecimalLong
                        (parserNumberDocSlice d start st3.i ++ [0]) =
                        .ok (Int.ofNat (decimalDigitsValue intD)) := by
                    have hsl : parserNumberDocSlice d start st3.i = intD := by
                      rw [hlex_eq]; simp [nfSignList, hnegF]
                    rw [hsl]
                    exact parseDecimalLong_of_digits hint_ne hint_dig
                      hdigit_le
                  rw [if_neg hnegT] at h
                  try dsimp only at h
                  by_cases hle : st2.mant ≤ 2 ^ 63 - 1
                  · rw [if_pos hle] at h
                    try dsimp only at h
                    cases h
                    have hparse := hparse_of_digits
                    rw [← hval_eq] at hparse
                    exact ⟨intD, fracD, expD, hasDot, hasExp, eChar,
                      esign, hcommon, hdotF, hexpF, hparse⟩
                  · rw [if_neg hle] at h
                    try dsimp only at h
                    cases h
                    have hparse := hparse_of_digits
                    rw [← hval_eq] at hparse
                    exact ⟨intD, fracD, expD, hasDot, hasExp, eChar,
                      esign, hcommon, hdotF, hexpF, hparse⟩
private theorem parserNumberSlice_take_toList (d : Bytes) (start stop : Nat) :
    ((d.drop start).take (stop - start)).toList =
      parserNumberDocSlice d start stop := by
  rw [parserNumberSlice_take_eq_literal, ByteString.toList_literal]

private theorem parserNumberSlice_take_ne_empty {d : Bytes} {start stop : Nat}
    (hne : parserNumberDocSlice d start stop ≠ []) :
    (d.drop start).take (stop - start) ≠ ByteString.empty := by
  intro hEq
  have hlit : ByteString.literal (parserNumberDocSlice d start stop) =
      ByteString.empty := by
    rw [← parserNumberSlice_take_eq_literal d start stop]
    exact hEq
  apply hne
  have htl := congrArg (fun bs : ByteString => bs.toList) hlit
  simpa [ByteString.toList_literal, ByteString.toList_empty] using htl

private theorem parserNumberByte_zero_of_size_le' {d : Bytes} {i : Nat}
    (h : d.size ≤ i) : parserNumberByte d i = 0 := by
  unfold parserNumberByte
  rw [bytes_getElem?_none_of_size_le h]
  rfl

private theorem fastNumberAtSource_kind_none_of_n_le {d : Bytes} {n start : Nat}
    (hn : n = d.size) (hle : n ≤ start) :
    (fastNumberAtSource d n start).kind = .none := by
  unfold fastNumberAtSource fastNumberAtWithOps
  have hi0 : (if parserNumberByte d start = 0x2D then start + 1 else start) ≥
      n := by
    split <;> omega
  simp [hi0, FastNumber.none]

private theorem numberAt_bad_of_initNone
    {d : Bytes} {n start i0 : Nat} (hn : n = d.size) (hle : start ≤ n)
    (hi0_eq : i0 = (if parserNumberByte d start = 0x2D then start + 1 else start))
    (hi0_bad : i0 ≥ n ∨ (i0 < n ∧ parserNumberByte d i0 ≠ 0x30 ∧
      ¬ (0x31 ≤ parserNumberByte d i0 ∧ parserNumberByte d i0 ≤ 0x39))) :
    start ≤ i0 ∧ i0 ≤ n ∧
      ModelFused.numberAt d start = .bad ⟨.badNumber, i0⟩ := by
  by_cases hminus : parserNumberByte d start = 0x2D
  · have hstart_lt : start < n := by
      by_cases hlt : start < n
      · exact hlt
      · exfalso
        have heq : start = n := by omega
        have hb0 : parserNumberByte d start = 0 := by
          apply parserNumberByte_zero_of_size_le'
          rw [← hn]; omega
        rw [hb0] at hminus
        cases hminus
    have hi0eq : i0 = start + 1 := by rw [hi0_eq, if_pos hminus]
    have hstart_le_i0 : start ≤ i0 := by omega
    have hi0_le_n : i0 ≤ n := by
      rcases hi0_bad with hge | ⟨hlt, _⟩ <;> omega
    have hstart_d : start < d.size := by rw [← hn]; exact hstart_lt
    have hsome0 : d[start]? = some (0x2D : UInt8) := by
      rw [parserNumberByte_getElem? hstart_d, hminus]
    refine ⟨hstart_le_i0, hi0_le_n, ?_⟩
    rw [hi0eq]
    unfold ModelFused.numberAt
    split
    · split
      · rename_i hnone1
        rfl
      · rename_i c0 hsome1
        rcases hi0_bad with hge | ⟨hlt, hc0ne, hdig⟩
        · exfalso
          have hnone : d[start + 1]? = none := by
            apply bytes_getElem?_none_of_size_le
            rw [← hn]; omega
          rw [hnone] at hsome1
          cases hsome1
        · have hc0 : c0 = parserNumberByte d (start + 1) := by
            have hd := parserNumberByte_getElem? (d := d) (i := start + 1)
              (by rw [← hn]; omega)
            have hs : some c0 = some (parserNumberByte d (start + 1)) := by
              rw [← hsome1]
              exact hd
            exact Option.some.inj hs
          have hc0ne' : c0 ≠ 0x30 := by
            intro h; apply hc0ne
            rw [hi0eq, ← hc0]; exact h
          have hdig' : ¬ (0x31 ≤ c0 ∧ c0 ≤ 0x39) := by
            intro h; apply hdig
            rw [hi0eq, ← hc0]; exact h
          unfold ModelFused.numberFirst
          rw [if_neg hc0ne', dif_neg hdig']
    · rename_i hnotpat
      exact absurd hsome0 hnotpat
  · have hi0eq : i0 = start := by rw [hi0_eq, if_neg hminus]
    have hstart_le_i0 : start ≤ i0 := by omega
    have hi0_le_n : i0 ≤ n := by
      rcases hi0_bad with hge | ⟨hlt, _⟩ <;> omega
    refine ⟨hstart_le_i0, hi0_le_n, ?_⟩
    rw [hi0eq]
    unfold ModelFused.numberAt
    split
    · rename_i hsome0
      exfalso
      by_cases hlt : start < n
      · have hd := parserNumberByte_getElem? (d := d) (i := start)
          (by rw [← hn]; exact hlt)
        have hbyte : parserNumberByte d start = 0x2D := by
          have hs : some (parserNumberByte d start) = some (0x2D : UInt8) := by
            rw [← hd, hsome0]
          exact Option.some.inj hs
        exact hminus hbyte
      · have heq : start = n := by omega
        have hnone : d[start]? = none := by
          apply bytes_getElem?_none_of_size_le
          rw [← hn]; omega
        rw [hnone] at hsome0
        cases hsome0
    · split
      · rename_i hnone
        rfl
      · rename_i c0 hsome0
        rcases hi0_bad with hge | ⟨hlt, hc0ne, hdig⟩
        · exfalso
          have hnone : d[start]? = none := by
            apply bytes_getElem?_none_of_size_le
            rw [← hn]; omega
          rw [hnone] at hsome0
          cases hsome0
        · have hc0 : c0 = parserNumberByte d start := by
            have hd := parserNumberByte_getElem? (d := d) (i := start)
              (by rw [← hn]; omega)
            have hs : some c0 = some (parserNumberByte d start) := by
              rw [← hsome0, hd]
            exact Option.some.inj hs
          have hc0ne' : c0 ≠ 0x30 := by
            intro h; apply hc0ne
            rw [hi0eq, ← hc0]; exact h
          have hdig' : ¬ (0x31 ≤ c0 ∧ c0 ≤ 0x39) := by
            intro h; apply hdig
            rw [hi0eq, ← hc0]; exact h
          unfold ModelFused.numberFirst
          rw [if_neg hc0ne', dif_neg hdig']

private theorem parseNumberGeneralSource_initAccepted'
    {d : Bytes} {n start : Nat} (hn : n = d.size) (hle : start ≤ n)
    {r : NumberGeneralResult}
    (h : parseNumberGeneralSource d n start = r)
    (hacc : ∀ reason offset, r ≠ NumberGeneralResult.refused reason offset) :
    ∃ (neg : Bool) (i0 i1 mant1 nd1 : Nat) (ov1 : Bool),
      neg = decide (parserNumberByte d start = 0x2D) ∧
      i0 = (if parserNumberByte d start = 0x2D then start + 1 else start) ∧
      NumberGeneralInitDigits d n i0 i1 ∧
      i0 < i1 ∧ i1 ≤ n ∧
      parserNumberDocSlice d start i1 =
        nfSignList neg ++ parserNumberDocSlice d i0 i1 ∧
      (∀ k, i0 ≤ k → k < i1 →
        ModelFused.isDigit (parserNumberByte d k) = true) ∧
      (∀ b ∈ parserNumberDocSlice d i0 i1, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      ((parserNumberDocSlice d i0 i1).head? = some 0x30 →
        (parserNumberDocSlice d i0 i1).length = 1) ∧
      IntPart (ByteString.literal (parserNumberDocSlice d i0 i1)) ∧
      (ov1 = false →
        mant1 = decimalDigitsValue (parserNumberDocSlice d i0 i1)) ∧
      (ov1 = false → mant1 ≤ u64Max) ∧
      nd1 = i1 - i0 ∧
      parseNumberGeneralTail d n start neg i1 mant1 nd1 ov1 = r := by
  cases parseNumberGeneralSource_initCase hn hle h with
  | inl hpre =>
      rcases hpre with ⟨i0, _, _, hr⟩
      exact absurd hr (hacc sinkReasonBadNumber i0)
  | inr hd => exact hd

private theorem numberAt_done_of_lexemeFacts
    {d : Bytes} {n start i0 i1 stop : Nat} {neg hasDot hasExp : Bool}
    {eChar : UInt8} {esign : Option UInt8} {intD fracD expD : List UInt8}
    (hn : n = d.size)
    (hcommon : NumberGeneralLexemeFacts d n start i0 i1 stop neg hasDot
      hasExp eChar esign intD fracD expD) :
    ∃ p : ModelFused.Parsed start,
      ModelFused.numberAt d start = .done p ∧
      p.next = stop ∧
      p.value = .number ((d.drop start).take (stop - start)) ∧
      (d.drop start).take (stop - start) ≠ ByteString.empty := by
  rcases hcommon with ⟨_, hslice_total, hstart_stop, hstop_n, _, _, _,
    hint_part, hfrac_dig, _, hfrac_ne, heChar, hesign, hexp_ne, hexp_dig,
    hrun, hslice_ne⟩
  have hslice_take : (d.drop start).take (stop - start) =
      ByteString.literal (parserNumberDocSlice d start stop) :=
    parserNumberSlice_take_eq_literal d start stop
  have hslice_lit : (d.drop start).take (stop - start) =
      ByteString.literal
        (nfLex neg hasDot hasExp eChar esign intD fracD expD) := by
    rw [hslice_take, hslice_total]
  obtain ⟨p, hp, hpnext, hpval⟩ := numberAt_done_of_components
    (Nat.le_of_lt hstart_stop) (by rw [← hn]; exact hstop_n)
    neg hasDot hasExp eChar esign intD fracD expD
    hslice_lit hint_part hfrac_dig hfrac_ne heChar hesign hexp_ne hexp_dig
    hrun
  exact ⟨p, hp, hpnext, hpval, parserNumberSlice_take_ne_empty hslice_ne⟩

private theorem parseNumberGeneralSource_refused_rich
    {d : Bytes} {n start : Nat} (hn : n = d.size) (hle : start ≤ n)
    {reason off : Nat}
    (h : parseNumberGeneralSource d n start = .refused reason off) :
    reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n ∧
      ModelFused.numberAt d start = .bad ⟨.badNumber, off⟩ := by
  cases parseNumberGeneralSource_initCase hn hle h with
  | inl hpre =>
      rcases hpre with ⟨i0, hi0_eq, hbadcond, hr⟩
      have hro : NumberGeneralResult.refused sinkReasonBadNumber i0 =
          NumberGeneralResult.refused reason off := hr.symm
      injection hro with hreason hoff
      subst hreason
      subst hoff
      have hbad := numberAt_bad_of_initNone hn hle hi0_eq hbadcond
      exact ⟨rfl, hbad.1, hbad.2.1, hbad.2.2⟩
  | inr hd =>
      rcases hd with ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit,
        hi0i1, hi1n, hslice_sign, hdigs_all, hint_dig, hint_zero,
        hint_part, hmant1, hbound1, hnd1, htail⟩
      have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
      have hstart_i1 : start < i1 := by omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.refused reason off) htail
      rcases hrich with ⟨hreason, hstart_off, hoff_n, hfinish_bad⟩
      have hstart_d : start < d.size := by rw [← hn]; omega
      have hmodel := numberAt_eq_finish_of_prefix (d := d) (n := n)
        (start := start) (i0 := i0) (i1 := i1) (neg := neg)
        hn hstart_d hneg hi0_eq hi0i1 hi1n hstart_i1 hinit
      rw [hmodel, hfinish_bad]
      exact ⟨hreason, hstart_off, hoff_n, rfl⟩

private theorem parseNumberGeneralSource_rich
    {d : Bytes} {n start : Nat} (hn : n = d.size) (hle : start ≤ n)
    (r : NumberGeneralResult)
    (h : parseNumberGeneralSource d n start = r) :
    match r with
    | .refused reason off =>
        reason = sinkReasonBadNumber ∧ start ≤ off ∧ off ≤ n ∧
        ModelFused.numberAt d start = .bad ⟨.badNumber, off⟩
    | .signed stop v =>
        ∃ p : ModelFused.Parsed start,
          ModelFused.numberAt d start = .done p ∧ p.next = stop ∧
          p.value = .number ((d.drop start).take (stop - start)) ∧
          start < stop ∧ stop ≤ n ∧
          (d.drop start).take (stop - start) ≠ ByteString.empty ∧
          parseDecimalLong
            (((d.drop start).take (stop - start)).toList ++ [0]) = .ok v ∧
          -(Int.ofNat (2 ^ 63)) ≤ v ∧ v < Int.ofNat (2 ^ 63)
    | .unsigned stop v =>
        ∃ p : ModelFused.Parsed start,
          ModelFused.numberAt d start = .done p ∧ p.next = stop ∧
          p.value = .number ((d.drop start).take (stop - start)) ∧
          start < stop ∧ stop ≤ n ∧
          (d.drop start).take (stop - start) ≠ ByteString.empty ∧
          parseDecimalLong
            (((d.drop start).take (stop - start)).toList ++ [0]) =
              .ok (Int.ofNat v) ∧
          (2 ^ 63 : Nat) ≤ v
    | .float stop f =>
        ∃ p : ModelFused.Parsed start,
          ModelFused.numberAt d start = .done p ∧ p.next = stop ∧
          p.value = .number ((d.drop start).take (stop - start)) ∧
          start < stop ∧ stop ≤ n ∧
          (d.drop start).take (stop - start) ≠ ByteString.empty ∧
          floatOfDecimalBytes
            (((d.drop start).take (stop - start)).toList ++ [0]) = some f
    | .bigint stop lex =>
        ∃ p : ModelFused.Parsed start,
          ModelFused.numberAt d start = .done p ∧ p.next = stop ∧
          p.value = .number ((d.drop start).take (stop - start)) ∧
          start < stop ∧ stop ≤ n ∧
          lex = ((d.drop start).take (stop - start)).toList ∧
          (d.drop start).take (stop - start) ≠ ByteString.empty
    | .floatLexeme stop lex =>
        ∃ p : ModelFused.Parsed start,
          ModelFused.numberAt d start = .done p ∧ p.next = stop ∧
          p.value = .number ((d.drop start).take (stop - start)) ∧
          start < stop ∧ stop ≤ n ∧
          lex = ((d.drop start).take (stop - start)).toList ∧
          (d.drop start).take (stop - start) ≠ ByteString.empty := by
  cases r with
  | refused reason off =>
      exact parseNumberGeneralSource_refused_rich hn hle h
  | signed stop v =>
      have hacc : ∀ reason off, NumberGeneralResult.signed stop v ≠
          NumberGeneralResult.refused reason off := by
        intro _ _ hh; cases hh
      obtain ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit, hi0i1, hi1n,
        hslice_sign, hdigs_all, hint_dig, hint_zero, hint_part, hmant1,
        hbound1, hnd1, htail⟩ :=
        parseNumberGeneralSource_initAccepted' hn hle h hacc
      have hstart_i1 : start < i1 := by
        have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
        omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.signed stop v) htail
      rcases hrich with ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
        hcommon, _, _, hparse_slice⟩
      obtain ⟨p, hp, hpnext, hpval, htake_ne⟩ :=
        numberAt_done_of_lexemeFacts hn hcommon
      have hstart_lt : start < n := by
        have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
        omega
      have hpost := (parseNumberGeneralSource_denotation hn hstart_lt
        (.signed stop v) h).1
      have hparse : parseDecimalLong
          (((d.drop start).take (stop - start)).toList ++ [0]) = .ok v := by
        rw [parserNumberSlice_take_toList]
        exact hparse_slice
      exact ⟨p, hp, hpnext, hpval, hpost.1, hpost.2.1, htake_ne, hparse,
        hpost.2.2.2.1, hpost.2.2.2.2⟩
  | unsigned stop v =>
      have hacc : ∀ reason off, NumberGeneralResult.unsigned stop v ≠
          NumberGeneralResult.refused reason off := by
        intro _ _ hh; cases hh
      obtain ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit, hi0i1, hi1n,
        hslice_sign, hdigs_all, hint_dig, hint_zero, hint_part, hmant1,
        hbound1, hnd1, htail⟩ :=
        parseNumberGeneralSource_initAccepted' hn hle h hacc
      have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
      have hstart_i1 : start < i1 := by omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.unsigned stop v) htail
      rcases hrich with ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
        hcommon, _, _, hparse_slice⟩
      obtain ⟨p, hp, hpnext, hpval, htake_ne⟩ :=
        numberAt_done_of_lexemeFacts hn hcommon
      have hstart_lt : start < n := by omega
      have hpost := (parseNumberGeneralSource_denotation hn hstart_lt
        (.unsigned stop v) h).1
      have hparse : parseDecimalLong
          (((d.drop start).take (stop - start)).toList ++ [0]) =
          .ok (Int.ofNat v) := by
        rw [parserNumberSlice_take_toList]
        exact hparse_slice
      have hvge : (2 ^ 63 : Nat) ≤ v := Int.ofNat_le.mp hpost.2.2.2
      exact ⟨p, hp, hpnext, hpval, hpost.1, hpost.2.1, htake_ne, hparse,
        hvge⟩
  | float stop f =>
      have hacc : ∀ reason off, NumberGeneralResult.float stop f ≠
          NumberGeneralResult.refused reason off := by
        intro _ _ hh; cases hh
      obtain ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit, hi0i1, hi1n,
        hslice_sign, hdigs_all, hint_dig, hint_zero, hint_part, hmant1,
        hbound1, hnd1, htail⟩ :=
        parseNumberGeneralSource_initAccepted' hn hle h hacc
      have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
      have hstart_i1 : start < i1 := by omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.float stop f) htail
      rcases hrich with ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
        hcommon, hfloat_slice⟩
      obtain ⟨p, hp, hpnext, hpval, htake_ne⟩ :=
        numberAt_done_of_lexemeFacts hn hcommon
      have hstart_lt : start < n := by omega
      have hpost := (parseNumberGeneralSource_denotation hn hstart_lt
        (.float stop f) h).1
      have hfloat : floatOfDecimalBytes
          (((d.drop start).take (stop - start)).toList ++ [0]) = some f := by
        rw [parserNumberSlice_take_toList]
        exact hfloat_slice
      exact ⟨p, hp, hpnext, hpval, hpost.1, hpost.2.1, htake_ne, hfloat⟩
  | bigint stop lex =>
      have hacc : ∀ reason off, NumberGeneralResult.bigint stop lex ≠
          NumberGeneralResult.refused reason off := by
        intro _ _ hh; cases hh
      obtain ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit, hi0i1, hi1n,
        hslice_sign, hdigs_all, hint_dig, hint_zero, hint_part, hmant1,
        hbound1, hnd1, htail⟩ :=
        parseNumberGeneralSource_initAccepted' hn hle h hacc
      have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
      have hstart_i1 : start < i1 := by omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.bigint stop lex) htail
      rcases hrich with ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
        hcommon, hlex_eq_slice, _⟩
      obtain ⟨p, hp, hpnext, hpval, htake_ne⟩ :=
        numberAt_done_of_lexemeFacts hn hcommon
      have hstart_lt : start < n := by omega
      have hpost := (parseNumberGeneralSource_denotation hn hstart_lt
        (.bigint stop lex) h).1
      have hlex_eq : lex =
          ((d.drop start).take (stop - start)).toList := by
        rw [hlex_eq_slice, parserNumberSlice_take_toList]
      exact ⟨p, hp, hpnext, hpval, hpost.1, hpost.2.1, hlex_eq, htake_ne⟩
  | floatLexeme stop lex =>
      have hacc : ∀ reason off, NumberGeneralResult.floatLexeme stop lex ≠
          NumberGeneralResult.refused reason off := by
        intro _ _ hh; cases hh
      obtain ⟨neg, i0, i1, mant1, nd1, ov1, hneg, hi0_eq, hinit, hi0i1, hi1n,
        hslice_sign, hdigs_all, hint_dig, hint_zero, hint_part, hmant1,
        hbound1, hnd1, htail⟩ :=
        parseNumberGeneralSource_initAccepted' hn hle h hacc
      have hi0_ge : start ≤ i0 := by rw [hi0_eq]; split <;> omega
      have hstart_i1 : start < i1 := by omega
      have hint_ne : parserNumberDocSlice d i0 i1 ≠ [] := by
        intro hNil
        have hlen := parserNumberDocSlice_length_eq d (start := i0)
          (stop := i1) (by rw [← hn]; exact hi1n)
        rw [hNil] at hlen
        simp at hlen
        omega
      have hrich := parseNumberGeneralTail_rich hn hstart_i1 hi1n
        hslice_sign (Nat.le_of_lt hi0i1) hint_ne hint_dig hint_zero
        hint_part hmant1 hnd1 hbound1 (.floatLexeme stop lex) htail
      rcases hrich with ⟨intD, fracD, expD, hasDot, hasExp, eChar, esign,
        hcommon, hlex_eq_slice, _⟩
      obtain ⟨p, hp, hpnext, hpval, htake_ne⟩ :=
        numberAt_done_of_lexemeFacts hn hcommon
      have hstart_lt : start < n := by omega
      have hpost := (parseNumberGeneralSource_denotation hn hstart_lt
        (.floatLexeme stop lex) h).1
      have hlex_eq : lex =
          ((d.drop start).take (stop - start)).toList := by
        rw [hlex_eq_slice, parserNumberSlice_take_toList]
      exact ⟨p, hp, hpnext, hpval, hpost.1, hpost.2.1, hlex_eq, htake_ne⟩

private theorem parserNumberNewSigned_hok {S : Singletons}
    {effects : ParserNumberEffects S} (hSpec : effects.Spec S)
    {q : ParserState} (hqInv : ParserInv S q)
    {v : Int} {lex : Bytes}
    (hlex_ne : lex ≠ ByteString.empty)
    (hparse : parseDecimalLong (lex.toList ++ [0]) = .ok v)
    (hlo : -(Int.ofNat (2 ^ 63)) ≤ v)
    (hhi : v < Int.ofNat (2 ^ 63)) :
    ∀ p' : ParserState × ObjId, effects.newSigned q v = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
        ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) (.number lex) := by
  rintro ⟨s', o⟩ h
  have ho := hSpec.newSigned_ok hqInv h
  refine ⟨newSignedOk_full ho, ?_⟩
  exact ParserValueDenotes.number o lex (.int (PyLong.ofInt v))
    (newSignedOk_cell ho)
    (ParserNumberObjectDenotes.signed lex v hlex_ne hparse ⟨hlo, hhi⟩)

private theorem parserNumberNewUnsigned_hok {S : Singletons}
    {effects : ParserNumberEffects S} (hSpec : effects.Spec S)
    {q : ParserState} (hqInv : ParserInv S q)
    {v : Nat} {lex : Bytes}
    (hlex_ne : lex ≠ ByteString.empty)
    (hparse : parseDecimalLong (lex.toList ++ [0]) = .ok (Int.ofNat v))
    (hv : (2 ^ 63 : Nat) ≤ v) :
    ∀ p' : ParserState × ObjId, effects.newUnsigned q v = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
        ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) (.number lex) := by
  rintro ⟨s', o⟩ h
  have ho := hSpec.newUnsigned_ok hqInv h
  refine ⟨newUnsignedOk_full ho, ?_⟩
  exact ParserValueDenotes.number o lex (.int (PyLong.ofNat v))
    (newUnsignedOk_cell ho)
    (ParserNumberObjectDenotes.unsigned lex v hlex_ne hparse hv)

private theorem parserNumberNewFloat_hok {S : Singletons}
    {effects : ParserNumberEffects S} (hSpec : effects.Spec S)
    {q : ParserState} (hqInv : ParserInv S q)
    {bits : UInt64} {f : Float} {lex : Bytes}
    (hlex_ne : lex ≠ ByteString.empty)
    (hfloat : floatOfDecimalBytes (lex.toList ++ [0]) = some f)
    (hbits : bits = Float.toBits f) :
    ∀ p' : ParserState × ObjId, effects.newFloat q bits = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
        ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) (.number lex) := by
  rintro ⟨s', o⟩ h
  have ho := hSpec.newFloat_ok hqInv h
  refine ⟨newFloatOk_full ho, ?_⟩
  exact ParserValueDenotes.number o lex (.float (Float.ofBits bits))
    (newFloatOk_cell ho)
    (ParserNumberObjectDenotes.floating lex bits f hlex_ne hfloat hbits)

private theorem parserNumberNewBigInt_hok {S : Singletons}
    {effects : ParserNumberEffects S} (hSpec : effects.Spec S)
    {q : ParserState} (hqInv : ParserInv S q)
    {lex : List UInt8} {lexB : Bytes}
    (hlex_eq : lex = lexB.toList)
    (hlex_ne : lexB ≠ ByteString.empty) :
    ∀ p' : ParserState × ObjId, effects.newBigInt q lex = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
        ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) (.number lexB) := by
  rintro ⟨s', o⟩ h
  have ho := hSpec.newBigInt_ok hqInv h
  obtain ⟨v, hparse, hcell⟩ := newBigIntOk_denote ho
  have hparseB : parseDecimalLong (lexB.toList ++ [0]) = .ok v := by
    rw [← hlex_eq]; exact hparse
  refine ⟨newBigIntOk_full ho, ?_⟩
  exact ParserValueDenotes.number o lexB (.int (PyLong.ofInt v)) hcell
    (ParserNumberObjectDenotes.bigint lexB v (PyLong.ofInt v) hlex_ne hparseB
      rfl)

private theorem parserNumberNewFloatLexeme_hok {S : Singletons}
    {effects : ParserNumberEffects S} (hSpec : effects.Spec S)
    {q : ParserState} (hqInv : ParserInv S q)
    {lex : List UInt8} {lexB : Bytes}
    (hlex_eq : lex = lexB.toList)
    (hlex_ne : lexB ≠ ByteString.empty) :
    ∀ p' : ParserState × ObjId, effects.newFloatLexeme q lex = .ok p' →
      NewOkFull S q p'.1 p'.2 ∧
        ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) (.number lexB) := by
  rintro ⟨s', o⟩ h
  have ho := hSpec.newFloatLexeme_ok hqInv h
  obtain ⟨f, hfloat, hcell⟩ := newFloatLexemeOk_denote ho
  have hfloatB : floatOfDecimalBytes (lexB.toList ++ [0]) = some f := by
    rw [← hlex_eq]; exact hfloat
  refine ⟨newFloatLexemeOk_full ho, ?_⟩
  exact ParserValueDenotes.number o lexB (.float f) hcell
    (ParserNumberObjectDenotes.floatLexeme lexB f hlex_ne hfloatB)

theorem parseNumberSource_denotation {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {effects : ParserNumberEffects S} (heff : effects.Spec S)
    {s : ParserState} (hinv : ParserInv S s) (r : ScanOutcome ParserState)
    (h : parseNumberSource effects s = r) :
    ParseNumberCallSpec S s r ∧
      ParseNumberOutcomeDenotes S s r (ModelFused.numberAt s.doc s.i) := by
  have hn : s.n = s.doc.size := hinv.docShape
  have hle : s.i ≤ s.n := hinv.cursorBound
  unfold parseNumberSource at h
  try dsimp only at h
  generalize hfn : fastNumberAtSource s.doc s.n s.i = fnr at h
  cases hkind : fnr.kind with
  | integer =>
      simp only [hkind] at h
      have hstart : s.i < s.n := by
        by_cases hlt : s.i < s.n
        · exact hlt
        · exfalso
          have hge : s.n ≤ s.i := by omega
          have hnone := fastNumberAtSource_kind_none_of_n_le hn hge
          have hfnone : fnr.kind = .none := by rw [← hfn]; exact hnone
          rw [hkind] at hfnone
          cases hfnone
      obtain ⟨neg, intD, p, hgt, hle_stop, hrun, hint_ne, hint_dig,
        hlen18, hint_zero, hint_part, hslice_bytes, hival, hlo, hhi,
        hp, hpnext, hpval, hparse⟩ :=
        fastNumberAtSource_integer_denotes hn hstart hfn hkind
      let lex := (s.doc.drop s.i).take (fnr.end - s.i)
      have hlex_ne : lex ≠ ByteString.empty := by
        intro hEq
        have hlit := hslice_bytes.symm.trans hEq
        have htl := congrArg (fun bs : ByteString => bs.toList) hlit
        have hnf : nfLex neg false false 0x65 none intD [] [] = [] := by
          simpa [ByteString.toList_literal, ByteString.toList_empty] using htl
        have hint_nil : intD = [] := by
          cases neg with
          | false =>
              simpa [nfLex, nfSignList, nfFracPart, nfExpPart] using hnf
          | true =>
              exfalso
              have hhead : nfLex true false false 0x65 none intD [] [] ≠ [] := by
                simp [nfLex, nfSignList, nfFracPart, nfExpPart]
              exact hhead hnf
        exact hint_ne hint_nil
      let q : ParserState := { s with i := fnr.end }
      have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
      have hok : ∀ p' : ParserState × ObjId,
          effects.newSigned q fnr.ival = .ok p' →
            NewOkFull S q p'.1 p'.2 ∧
            ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
        intro p' hp'
        obtain ⟨hfull, hval⟩ :=
          parserNumberNewSigned_hok heff hqInv hlex_ne hparse hlo hhi p' hp'
        exact ⟨hfull, by rw [hpval]; exact hval⟩
      have hr : parserNumberFinishConstruction effects q
          (effects.newSigned q fnr.ival) = r := by
        simpa [q] using h
      have hc := parserNumberFinishConstruction_done_contract
        (effects := effects) heff (s := s) (q := q) (stop := fnr.end)
        rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
        (p := p) hpnext hok hr
      refine ⟨hc.1, ?_⟩
      rw [hp]
      exact hc.2
  | floating =>
      simp only [hkind] at h
      have hstart : s.i < s.n := by
        by_cases hlt : s.i < s.n
        · exact hlt
        · exfalso
          have hge : s.n ≤ s.i := by omega
          have hnone := fastNumberAtSource_kind_none_of_n_le hn hge
          have hfnone : fnr.kind = .none := by rw [← hfn]; exact hnone
          rw [hkind] at hfnone
          cases hfnone
      obtain ⟨intD, fracD, p, hgt, hle_stop, hrun, hlex_ne, hfloat,
        hp, hpnext, hpval⟩ :=
        fastNumberAtSource_floating_denotes hn hstart hfn hkind
      let lex := (s.doc.drop s.i).take (fnr.end - s.i)
      let q : ParserState := { s with i := fnr.end }
      have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
      have hok : ∀ p' : ParserState × ObjId,
          effects.newFloat q (Float.toBits fnr.fval) = .ok p' →
            NewOkFull S q p'.1 p'.2 ∧
            ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
        intro p' hp'
        obtain ⟨hfull, hval⟩ :=
          parserNumberNewFloat_hok heff hqInv (lex := lex) (f := fnr.fval)
            (bits := Float.toBits fnr.fval) hlex_ne hfloat rfl p' hp'
        exact ⟨hfull, by rw [hpval]; exact hval⟩
      have hr : parserNumberFinishConstruction effects q
          (effects.newFloat q (Float.toBits fnr.fval)) = r := by
        simpa [q] using h
      have hc := parserNumberFinishConstruction_done_contract
        (effects := effects) heff (s := s) (q := q) (stop := fnr.end)
        rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
        (p := p) hpnext hok hr
      refine ⟨hc.1, ?_⟩
      rw [hp]
      exact hc.2
  | none =>
      simp only [hkind] at h
      generalize hgen : parseNumberGeneralSource s.doc s.n s.i = gres at h
      cases gres with
      | refused reason off =>
          try dsimp only at h
          obtain ⟨hreason, hstart_off, hoff_n, hmodel_bad⟩ :=
            parseNumberGeneralSource_refused_rich hn hle hgen
          subst reason
          let t : ParserState :=
            { s with refusal :=
                { reason := sinkReasonBadNumber, offset := off, depth := false } }
          have hr : r = .error t .refused := by
            simpa [t, parserFailSource] using h.symm
          have hcomp0 := (parserFailSource_composed (S := S) hinv
            (reason := sinkReasonBadNumber) (offset := off) hoff_n).1
          have hcomp : ParserComposedOutcome S s r := by
            rw [hr]
            simpa [t, returnErrorOutcome, parserFailSource] using hcomp0
          have hcall : ParseNumberCallSpec S s r := by
            refine ⟨hcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu
              rw [hr] at hu
              cases hu
            · intro u e hu
              rw [hr] at hu
              injection hu with hEq he
              subst u
              exact ⟨Nat.le_refl _, hinv.cursorBound⟩
            · intro u hu
              rw [hr] at hu
              cases hu
            · rw [hr]; rfl
            · rw [hr]; rfl
            · rw [hr]
              exact ⟨by simpa [t, ScanOutcome.state] using hinv.dom,
                     by simpa [t, ScanOutcome.state] using
                       hinv.dom.valid.1.1⟩
          refine ⟨hcall, ?_⟩
          rw [hmodel_bad, hr]
          simp [ParseNumberOutcomeDenotes, t, parserRefusalOfModel,
            sinkReasonOfModel, Nat.min_eq_left hoff_n]
      | signed stop v =>
          try dsimp only at h
          have hrich := parseNumberGeneralSource_rich hn hle
            (.signed stop v) hgen
          rcases hrich with ⟨p, hp, hpnext, hpval, hgt, hle_stop, hlex_ne,
            hparse, hlo, hhi⟩
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
          have hok : ∀ p' : ParserState × ObjId,
              effects.newSigned q v = .ok p' →
                NewOkFull S q p'.1 p'.2 ∧
                ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
            intro p' hp'
            obtain ⟨hfull, hval⟩ :=
              parserNumberNewSigned_hok heff hqInv
                (lex := (s.doc.drop s.i).take (stop - s.i))
                hlex_ne hparse hlo hhi p' hp'
            exact ⟨hfull, by rw [hpval]; exact hval⟩
          have hr : parserNumberFinishConstruction effects q
              (effects.newSigned q v) = r := by
            simpa [q] using h
          have hc := parserNumberFinishConstruction_done_contract
            (effects := effects) heff (s := s) (q := q) (stop := stop)
            rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
            (p := p) hpnext hok hr
          refine ⟨hc.1, ?_⟩
          rw [hp]
          exact hc.2
      | unsigned stop v =>
          try dsimp only at h
          have hrich := parseNumberGeneralSource_rich hn hle
            (.unsigned stop v) hgen
          rcases hrich with ⟨p, hp, hpnext, hpval, hgt, hle_stop, hlex_ne,
            hparse, hvge⟩
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
          have hok : ∀ p' : ParserState × ObjId,
              effects.newUnsigned q v = .ok p' →
                NewOkFull S q p'.1 p'.2 ∧
                ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
            intro p' hp'
            obtain ⟨hfull, hval⟩ :=
              parserNumberNewUnsigned_hok heff hqInv
                (lex := (s.doc.drop s.i).take (stop - s.i))
                hlex_ne hparse hvge p' hp'
            exact ⟨hfull, by rw [hpval]; exact hval⟩
          have hr : parserNumberFinishConstruction effects q
              (effects.newUnsigned q v) = r := by
            simpa [q] using h
          have hc := parserNumberFinishConstruction_done_contract
            (effects := effects) heff (s := s) (q := q) (stop := stop)
            rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
            (p := p) hpnext hok hr
          refine ⟨hc.1, ?_⟩
          rw [hp]
          exact hc.2
      | float stop f =>
          try dsimp only at h
          have hrich := parseNumberGeneralSource_rich hn hle
            (.float stop f) hgen
          rcases hrich with ⟨p, hp, hpnext, hpval, hgt, hle_stop, hlex_ne,
            hfloat⟩
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
          have hok : ∀ p' : ParserState × ObjId,
              effects.newFloat q (Float.toBits f) = .ok p' →
                NewOkFull S q p'.1 p'.2 ∧
                ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
            intro p' hp'
            obtain ⟨hfull, hval⟩ :=
              parserNumberNewFloat_hok heff hqInv
                (lex := (s.doc.drop s.i).take (stop - s.i))
                (bits := Float.toBits f) (f := f) hlex_ne hfloat rfl p' hp'
            exact ⟨hfull, by rw [hpval]; exact hval⟩
          have hr : parserNumberFinishConstruction effects q
              (effects.newFloat q (Float.toBits f)) = r := by
            simpa [q] using h
          have hc := parserNumberFinishConstruction_done_contract
            (effects := effects) heff (s := s) (q := q) (stop := stop)
            rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
            (p := p) hpnext hok hr
          refine ⟨hc.1, ?_⟩
          rw [hp]
          exact hc.2
      | bigint stop lex =>
          try dsimp only at h
          have hrich := parseNumberGeneralSource_rich hn hle
            (.bigint stop lex) hgen
          rcases hrich with ⟨p, hp, hpnext, hpval, hgt, hle_stop, hlex_eq,
            htake_ne⟩
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
          have hok : ∀ p' : ParserState × ObjId,
              effects.newBigInt q lex = .ok p' →
                NewOkFull S q p'.1 p'.2 ∧
                ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
            intro p' hp'
            obtain ⟨hfull, hval⟩ :=
              parserNumberNewBigInt_hok heff hqInv
                (lexB := (s.doc.drop s.i).take (stop - s.i))
                hlex_eq htake_ne p' hp'
            exact ⟨hfull, by rw [hpval]; exact hval⟩
          have hr : parserNumberFinishConstruction effects q
              (effects.newBigInt q lex) = r := by
            simpa [q] using h
          have hc := parserNumberFinishConstruction_done_contract
            (effects := effects) heff (s := s) (q := q) (stop := stop)
            rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
            (p := p) hpnext hok hr
          refine ⟨hc.1, ?_⟩
          rw [hp]
          exact hc.2
      | floatLexeme stop lex =>
          try dsimp only at h
          have hrich := parseNumberGeneralSource_rich hn hle
            (.floatLexeme stop lex) hgen
          rcases hrich with ⟨p, hp, hpnext, hpval, hgt, hle_stop, hlex_eq,
            htake_ne⟩
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := ParserInv.set_i hinv hle_stop
          have hok : ∀ p' : ParserState × ObjId,
              effects.newFloatLexeme q lex = .ok p' →
                NewOkFull S q p'.1 p'.2 ∧
                ParserValueDenotes S p'.1.mem p'.1.snk (some p'.2) p.value := by
            intro p' hp'
            obtain ⟨hfull, hval⟩ :=
              parserNumberNewFloatLexeme_hok heff hqInv
                (lexB := (s.doc.drop s.i).take (stop - s.i))
                hlex_eq htake_ne p' hp'
            exact ⟨hfull, by rw [hpval]; exact hval⟩
          have hr : parserNumberFinishConstruction effects q
              (effects.newFloatLexeme q lex) = r := by
            simpa [q] using h
          have hc := parserNumberFinishConstruction_done_contract
            (effects := effects) heff (s := s) (q := q) (stop := stop)
            rfl rfl rfl rfl rfl rfl rfl hgt hle_stop hqInv
            (p := p) hpnext hok hr
          refine ⟨hc.1, ?_⟩
          rw [hp]
          exact hc.2

theorem parseNumberSource_contract {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {effects : ParserNumberEffects S} (heff : effects.Spec S)
    {s : ParserState} (hinv : ParserInv S s)
    {r : ScanOutcome ParserState} (h : parseNumberSource effects s = r) :
    ParseNumberCallSpec S s r := by
  exact (parseNumberSource_denotation (S := S) (A := A) (E := E)
    hA hL heff hinv r h).1

/-! ## Non-vacuity witnesses -/

theorem witness_fastNumberAt_123 :
    let d := ByteString.literal [0x31, 0x32, 0x33]
    let r := fastNumberAtSource d d.size 0
    r.kind = .integer ∧ r.end = 3 ∧ r.ival = 123 := by
  dsimp only
  decide

theorem witness_fastNumberAt_1_5 :
    let d := ByteString.literal [0x31, 0x2E, 0x35]
    let r := fastNumberAtSource d d.size 0
    r.kind = .floating ∧ r.end = 3 ∧ r.fval = (1.5 : Float) := by
  dsimp only
  decide

theorem witness_fastNumberAt_exp_fallback :
    let d := ByteString.literal [0x31, 0x65, 0x35]
    (fastNumberAtSource d d.size 0).kind = .none := by
  dsimp only
  decide

theorem witness_parseNumberGeneral_float_lexeme :
    let d := ByteString.literal
      [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]
    parseNumberGeneralSource d d.size 0 = .floatLexeme d.size d.toList := by
  dsimp only
  have hslice : parserNumberDocSlice
      (ByteString.literal [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39])
      0 (ByteString.literal
        [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]).size =
      (ByteString.literal
        [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]).toList := by
    simp [parserNumberDocSlice, ByteString.toList_eq_data_toList,
      ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.data_toList_literal, ByteString.size_literal]
  rw [← hslice]
  rfl

theorem witness_parseNumberGeneral_bigint :
    let d := ByteString.literal
      [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
       0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x36]
    parseNumberGeneralSource d d.size 0 = .bigint d.size d.toList := by
  dsimp only
  have hslice : parserNumberDocSlice
      (ByteString.literal
        [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
         0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x36]) 0
      (ByteString.literal
        [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
         0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x36]).size =
      (ByteString.literal
        [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
         0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x36]).toList := by
    simp [parserNumberDocSlice, ByteString.toList_eq_data_toList,
      ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.data_toList_literal, ByteString.size_literal]
  rw [← hslice]
  rfl

theorem witness_parseNumberGeneral_bad :
    let d1 := ByteString.literal [0x2D]
    let d2 := ByteString.literal [0x30, 0x31]
    let d3 := ByteString.literal [0x31, 0x2E]
    let d4 := ByteString.literal [0x31, 0x65]
    parseNumberGeneralSource d1 d1.size 0 =
      .refused sinkReasonBadNumber 1 ∧
    parseNumberGeneralSource d2 d2.size 0 =
      .refused sinkReasonBadNumber 1 ∧
    parseNumberGeneralSource d3 d3.size 0 =
      .refused sinkReasonBadNumber 2 ∧
    parseNumberGeneralSource d4 d4.size 0 =
      .refused sinkReasonBadNumber 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- C12 witnesses: concrete accepted and refused number lexemes over the pure
source models, plus generic cursor/refusal facts of the dispatched
`parseNumberSource` for every `Spec`-satisfying effect realization. -/
theorem parseNumberSource_witnesses :
    -- fast-number path acceptances
    (let d := ByteString.literal [0x30]
     let r := fastNumberAtSource d d.size 0
     r.kind = .integer ∧ r.end = 1 ∧ r.ival = 0) ∧
    (let d := ByteString.literal [0x31, 0x32, 0x33]
     let r := fastNumberAtSource d d.size 0
     r.kind = .integer ∧ r.end = 3 ∧ r.ival = 123) ∧
    (let d := ByteString.literal [0x2D, 0x31]
     let r := fastNumberAtSource d d.size 0
     r.kind = .integer ∧ r.end = 2 ∧ r.ival = -1) ∧
    (let d := ByteString.literal [0x31, 0x2E, 0x35]
     let r := fastNumberAtSource d d.size 0
     r.kind = .floating ∧ r.end = 3 ∧ r.fval = (1.5 : Float)) ∧
    (let d := ByteString.literal [0x30, 0x2E, 0x35]
     let r := fastNumberAtSource d d.size 0
     r.kind = .floating ∧ r.end = 3 ∧ r.fval = (0.5 : Float)) ∧
    -- 9-digit and 18-digit fast windows
    (let d := ByteString.literal
       [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]
     let r := fastNumberAtSource d d.size 0
     r.kind = .integer ∧ r.end = 9 ∧ r.ival = 123456789) ∧
    (let d := ByteString.literal
       [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
        0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38]
     let r := fastNumberAtSource d d.size 0
     r.kind = .integer ∧ r.end = 18 ∧ r.ival = 123456789012345678) ∧
    -- exponent fallback from the fast path
    (let d := ByteString.literal [0x31, 0x65, 0x35]
     (fastNumberAtSource d d.size 0).kind = .none) ∧
    -- general path: signed/unsigned/minInt/overflow boundaries
    (let d := ByteString.literal
       [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33, 0x36,
        0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x37]
     parseNumberGeneralSource d d.size 0 =
       .signed 19 9223372036854775807) ∧
    (let d := ByteString.literal
       [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33, 0x36,
        0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]
     parseNumberGeneralSource d d.size 0 =
       .unsigned 19 9223372036854775808) ∧
    (let d := ByteString.literal
       [0x2D, 0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33,
        0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]
     parseNumberGeneralSource d d.size 0 =
       .signed 20 (-(Int.ofNat (2 ^ 63)))) ∧
    -- 20-digit overflow to bigint
    (let d := ByteString.literal
       [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
        0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x36]
     parseNumberGeneralSource d d.size 0 = .bigint 20 d.toList) ∧
    -- general float/lexeme paths
    (let d := ByteString.literal [0x31, 0x65, 0x35]
     parseNumberGeneralSource d d.size 0 = .float 3 (100000.0 : Float)) ∧
    (let d := ByteString.literal
       [0x31, 0x2E, 0x30, 0x65, 0x2D, 0x32, 0x32]
     parseNumberGeneralSource d d.size 0 = .floatLexeme 7 d.toList) ∧
    (let d := ByteString.literal [0x31, 0x65, 0x32, 0x33]
     parseNumberGeneralSource d d.size 0 = .floatLexeme 4 d.toList) ∧
    (let d := ByteString.literal
       [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]
     parseNumberGeneralSource d d.size 0 = .floatLexeme 9 d.toList) ∧
    -- exact bad_number refusal offsets
    (let d := ByteString.literal [0x2D]
     parseNumberGeneralSource d d.size 0 =
       .refused sinkReasonBadNumber 1) ∧
    (let d := ByteString.literal [0x30, 0x31]
     parseNumberGeneralSource d d.size 0 =
       .refused sinkReasonBadNumber 1) ∧
    (let d := ByteString.literal [0x31, 0x2E]
     parseNumberGeneralSource d d.size 0 =
       .refused sinkReasonBadNumber 2) ∧
    (let d := ByteString.literal [0x31, 0x65]
     parseNumberGeneralSource d d.size 0 =
       .refused sinkReasonBadNumber 2) ∧
    (let d := ByteString.literal [0x31, 0x78]
     parseNumberGeneralSource d d.size 0 =
       .refused sinkReasonBadNumber 1) ∧
    -- generic dispatch cursor/refusal facts over every conforming effect layer
    (∀ {S : Singletons} (effects : ParserNumberEffects S),
      effects.Spec S →
      ∀ s : ParserState, ParserInv S s → s.i = 0 →
        s.doc = ByteString.literal [0x31, 0x32, 0x33] → s.n = 3 →
        ∀ r : ScanOutcome ParserState,
          parseNumberSource effects s = r →
            r.state.i = 3 ∧
            (match r with
             | .ok t => ParserInv S t ∧ t.i = 3
             | .error t _ => t.i = 3
             | .outOfFuel _ => False)) ∧
    (∀ {S : Singletons} (effects : ParserNumberEffects S),
      effects.Spec S →
      ∀ s : ParserState, ParserInv S s → s.i = 0 →
        s.doc = ByteString.literal [0x31, 0x2E, 0x35] → s.n = 3 →
        ∀ r : ScanOutcome ParserState,
          parseNumberSource effects s = r →
            r.state.i = 3 ∧
            (match r with
             | .ok t => ParserInv S t ∧ t.i = 3
             | .error t _ => t.i = 3
             | .outOfFuel _ => False)) ∧
    (∀ {S : Singletons} (effects : ParserNumberEffects S),
      effects.Spec S →
      ∀ s : ParserState, ParserInv S s → s.i = 0 →
        s.doc = ByteString.literal [0x2D] → s.n = 1 →
        ∀ r : ScanOutcome ParserState,
          parseNumberSource effects s = r →
            ∃ t : ParserState,
              r = .error t .refused ∧
              t.i = 0 ∧
              t.refusal =
                { reason := sinkReasonBadNumber, offset := 1, depth := false } ∧
              t.doc = s.doc ∧ t.n = s.n ∧ t.snk = s.snk ∧
              t.mem = s.mem ∧ t.sawHigh = s.sawHigh ∧
              t.keyCache = s.keyCache ∧ t.cacheOn = s.cacheOn) ∧
    (∀ {S : Singletons} (effects : ParserNumberEffects S),
      effects.Spec S →
      ∀ s : ParserState, ParserInv S s → s.i = 0 →
        s.doc = ByteString.literal [0x30, 0x31] → s.n = 2 →
        ∀ r : ScanOutcome ParserState,
          parseNumberSource effects s = r →
            ∃ t : ParserState,
              r = .error t .refused ∧
              t.i = 0 ∧
              t.refusal =
                { reason := sinkReasonBadNumber, offset := 1, depth := false } ∧
              t.doc = s.doc ∧ t.n = s.n ∧ t.snk = s.snk ∧
              t.mem = s.mem ∧ t.sawHigh = s.sawHigh ∧
              t.keyCache = s.keyCache ∧ t.cacheOn = s.cacheOn) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    decide
  · exact witness_fastNumberAt_123
  · dsimp only
    decide
  · exact witness_fastNumberAt_1_5
  · dsimp only
    decide
  · dsimp only
    decide
  · dsimp only
    decide
  · exact witness_fastNumberAt_exp_fallback
  · dsimp only
    rfl
  · dsimp only
    rfl
  · dsimp only
    rfl
  · simpa using witness_parseNumberGeneral_bigint
  · dsimp only
    rfl
  · dsimp only
    have hslice : parserNumberDocSlice
        (ByteString.literal
          [0x31, 0x2E, 0x30, 0x65, 0x2D, 0x32, 0x32]) 0
        (ByteString.literal
          [0x31, 0x2E, 0x30, 0x65, 0x2D, 0x32, 0x32]).size =
        (ByteString.literal
          [0x31, 0x2E, 0x30, 0x65, 0x2D, 0x32, 0x32]).toList := by
      simp [parserNumberDocSlice, ByteString.toList_eq_data_toList,
        ByteString.data_toList_take, ByteString.data_toList_drop,
        ByteString.data_toList_literal, ByteString.size_literal]
    rw [← hslice]
    rfl
  · dsimp only
    have hslice : parserNumberDocSlice
        (ByteString.literal [0x31, 0x65, 0x32, 0x33]) 0
        (ByteString.literal [0x31, 0x65, 0x32, 0x33]).size =
        (ByteString.literal [0x31, 0x65, 0x32, 0x33]).toList := by
      simp [parserNumberDocSlice, ByteString.toList_eq_data_toList,
        ByteString.data_toList_take, ByteString.data_toList_drop,
        ByteString.data_toList_literal, ByteString.size_literal]
    rw [← hslice]
    rfl
  · dsimp only
    have hslice : parserNumberDocSlice
        (ByteString.literal
          [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]) 0
        (ByteString.literal
          [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]).size =
        (ByteString.literal
          [0x31, 0x65, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39, 0x39]).toList := by
      simp [parserNumberDocSlice, ByteString.toList_eq_data_toList,
        ByteString.data_toList_take, ByteString.data_toList_drop,
        ByteString.data_toList_literal, ByteString.size_literal]
    rw [← hslice]
    rfl
  · exact witness_parseNumberGeneral_bad.1
  · exact witness_parseNumberGeneral_bad.2.1
  · exact witness_parseNumberGeneral_bad.2.2.1
  · exact witness_parseNumberGeneral_bad.2.2.2
  · dsimp only
    rfl
  · intro S effects heff s hinv hi hdoc hn r h
    rcases s with ⟨doc0, n0, i0, snk0, mem0, sawHigh0, refusal0,
      cacheOn0, keyCache0⟩
    try dsimp only at hdoc hi hn
    subst doc0
    subst i0
    subst n0
    have hboth := parseNumberSource_denotation (S := S) (A := effects.A)
      (E := effects.E) heff.alloc_admissible heff.env_layout.1 heff hinv r h
    have hcontract := hboth.1
    have hden := hboth.2
    let b0 : Bytes :=
      ((ByteString.literal [0x31, 0x32, 0x33]).drop 0).take 3
    let p : ModelFused.Parsed 0 :=
      { value := .number b0, next := 3, consumed := by omega }
    have hnum : ModelFused.numberAt
        (ByteString.literal [0x31, 0x32, 0x33]) 0 = .done p := by
      dsimp [p, b0]
      decide +kernel
    rw [hnum] at hden
    cases r with
    | ok t =>
        dsimp [ParseNumberOutcomeDenotes] at hden
        have ht3 : t.i = 3 := by simpa [p] using hden.1
        exact ⟨ht3, hcontract.composed.inv, ht3⟩
    | error t e =>
        cases e with
        | noMemory =>
            dsimp [ParseNumberOutcomeDenotes] at hden
            have ht3 : t.i = 3 := by simpa [p] using hden.1
            exact ⟨ht3, ht3⟩
        | pyError | badTape | refused | other _ =>
            exfalso
            simpa [ParseNumberOutcomeDenotes] using hden
    | outOfFuel u =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden
  · intro S effects heff s hinv hi hdoc hn r h
    rcases s with ⟨doc0, n0, i0, snk0, mem0, sawHigh0, refusal0,
      cacheOn0, keyCache0⟩
    try dsimp only at hdoc hi hn
    subst doc0
    subst i0
    subst n0
    have hboth := parseNumberSource_denotation (S := S) (A := effects.A)
      (E := effects.E) heff.alloc_admissible heff.env_layout.1 heff hinv r h
    have hcontract := hboth.1
    have hden := hboth.2
    let b0 : Bytes :=
      ((ByteString.literal [0x31, 0x2E, 0x35]).drop 0).take 3
    let p : ModelFused.Parsed 0 :=
      { value := .number b0, next := 3, consumed := by omega }
    have hnum : ModelFused.numberAt
        (ByteString.literal [0x31, 0x2E, 0x35]) 0 = .done p := by
      dsimp [p, b0]
      decide +kernel
    rw [hnum] at hden
    cases r with
    | ok t =>
        dsimp [ParseNumberOutcomeDenotes] at hden
        have ht3 : t.i = 3 := by simpa [p] using hden.1
        exact ⟨ht3, hcontract.composed.inv, ht3⟩
    | error t e =>
        cases e with
        | noMemory =>
            dsimp [ParseNumberOutcomeDenotes] at hden
            have ht3 : t.i = 3 := by simpa [p] using hden.1
            exact ⟨ht3, ht3⟩
        | pyError | badTape | refused | other _ =>
            exfalso
            simpa [ParseNumberOutcomeDenotes] using hden
    | outOfFuel u =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden
  · intro S effects heff s hinv hi hdoc hn r h
    rcases s with ⟨doc0, n0, i0, snk0, mem0, sawHigh0, refusal0,
      cacheOn0, keyCache0⟩
    try dsimp only at hdoc hi hn
    subst doc0
    subst i0
    subst n0
    have hboth := parseNumberSource_denotation (S := S) (A := effects.A)
      (E := effects.E) heff.alloc_admissible heff.env_layout.1 heff hinv r h
    have hden := hboth.2
    have hnum : ModelFused.numberAt (ByteString.literal [0x2D]) 0 =
        .bad { reason := .badNumber, offset := 1 } := by decide
    rw [hnum] at hden
    cases r with
    | error t e =>
        cases e with
        | refused =>
            dsimp [ParseNumberOutcomeDenotes, parserRefusalOfModel] at hden
            rcases hden with ⟨hit, href, hdoc', hn', hsnk', hmem', hsaw', hkey',
              hcache'⟩
            refine ⟨t, rfl, ?_, ?_, hdoc', hn', hsnk', hmem', hsaw', hkey', hcache'⟩
            · simpa using hit
            · simpa [sinkReasonOfModel] using href
        | pyError | noMemory | badTape | other _ =>
            exfalso
            simpa [ParseNumberOutcomeDenotes] using hden
    | ok t =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden
    | outOfFuel u =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden
  · intro S effects heff s hinv hi hdoc hn r h
    rcases s with ⟨doc0, n0, i0, snk0, mem0, sawHigh0, refusal0,
      cacheOn0, keyCache0⟩
    try dsimp only at hdoc hi hn
    subst doc0
    subst i0
    subst n0
    have hboth := parseNumberSource_denotation (S := S) (A := effects.A)
      (E := effects.E) heff.alloc_admissible heff.env_layout.1 heff hinv r h
    have hden := hboth.2
    have hnum : ModelFused.numberAt
        (ByteString.literal [0x30, 0x31]) 0 =
        .bad { reason := .badNumber, offset := 1 } := by decide
    rw [hnum] at hden
    cases r with
    | error t e =>
        cases e with
        | refused =>
            dsimp [ParseNumberOutcomeDenotes, parserRefusalOfModel] at hden
            rcases hden with ⟨hit, href, hdoc', hn', hsnk', hmem', hsaw', hkey',
              hcache'⟩
            refine ⟨t, rfl, ?_, ?_, hdoc', hn', hsnk', hmem', hsaw', hkey', hcache'⟩
            · simpa using hit
            · simpa [sinkReasonOfModel] using href
        | pyError | noMemory | badTape | other _ =>
            exfalso
            simpa [ParseNumberOutcomeDenotes] using hden
    | ok t =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden
    | outOfFuel u =>
        exfalso
        simpa [ParseNumberOutcomeDenotes] using hden

private theorem parserInv_set_i_local {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {k : Nat} (hk : k ≤ s.n) :
    ParserInv S { s with i := k } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using hk
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

private theorem parserNumberByte_zero_of_size_le {d : Bytes} {i : Nat}
    (h : d.size ≤ i) : parserNumberByte d i = 0 := by
  have hnone : d[i]? = none := by
    rw [← ByteString.toList_getElem?_eq_getElem?]
    rw [List.getElem?_eq_none_iff, ByteString.toList_length]
    exact h
  simp [parserNumberByte, hnone]

private theorem fastNumberAtSource_kind_none_of_not_lt {d : Bytes} {n start : Nat}
    (hn : n = d.size) (hle : n ≤ start) :
    (fastNumberAtSource d n start).kind = .none := by
  have hbyte : parserNumberByte d start = 0 :=
    parserNumberByte_zero_of_size_le (d := d) (i := start) (by rw [← hn]; exact hle)
  have hneg : ¬ (parserNumberByte d start = 0x2D) := by
    rw [hbyte]; decide
  unfold fastNumberAtSource fastNumberAtWithOps
  dsimp only
  simp [hneg]
  rw [if_pos (show start ≥ n from hle)]
  rfl

private theorem parseNumberGeneralSource_refused_of_not_lt {d : Bytes}
    {n start : Nat} (hn : n = d.size) (hle : n ≤ start) :
    parseNumberGeneralSource d n start =
      .refused sinkReasonBadNumber start := by
  have hbyte : parserNumberByte d start = 0 :=
    parserNumberByte_zero_of_size_le (d := d) (i := start) (by rw [← hn]; exact hle)
  have hneg : ¬ (parserNumberByte d start = 0x2D) := by
    rw [hbyte]; decide
  unfold parseNumberGeneralSource
  simp [hneg, hle]

private structure NewOkFacts (S : Singletons) (s1 s2 : ParserState)
    (o : ObjId) : Prop where
  inv : ParserInv S s2
  frames : s2.snk.base.frames = s1.snk.base.frames
  stack : s2.snk.base.refs.stack = s1.snk.base.refs.stack
  root : s2.snk.base.refs.root = s1.snk.base.refs.root
  err : o ∉ s2.snk.base.refs.inv.errRefs
  slack : s2.snk.trackedOccurs o + 1 ≤
    s2.snk.base.refs.inv.owned.occurs o
  key : o ∉ s2.keyCache.ids
  fresh : o ∉ s1.snk.base.refs.inv.heap.objects
  heap : ParserHeapPreserved s1.snk.base.refs.inv s2.snk.base.refs.inv
  localKC : s2.snk.base.keyCache = s1.snk.base.keyCache
  pending : s2.snk.base.pending = s1.snk.base.pending

private theorem newSignedOk_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int}
    (h : ParserNewSignedOk S E s s' o v) : NewOkFacts S s s' o := by
  unfold ParserNewSignedOk at h
  rcases h with ⟨_, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh, hheap⟩
  exact ⟨hinv, hframe.frames_eq, hframe.refsStack_eq, hframe.refsRoot_eq,
    herr, hslack, hkey, hfresh, hheap, hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newUnsignedOk_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat}
    (h : ParserNewUnsignedOk S E s s' o v) : NewOkFacts S s s' o := by
  unfold ParserNewUnsignedOk at h
  rcases h with ⟨_, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh, hheap⟩
  exact ⟨hinv, hframe.frames_eq, hframe.refsStack_eq, hframe.refsRoot_eq,
    herr, hslack, hkey, hfresh, hheap, hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newFloatOk_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : ParserNewFloatOk S E s s' o bits) : NewOkFacts S s s' o := by
  unfold ParserNewFloatOk at h
  rcases h with ⟨_, _, _, _, _, herr, hslack, hkey, hinv, hframe, hfresh, hheap⟩
  exact ⟨hinv, hframe.frames_eq, hframe.refsStack_eq, hframe.refsRoot_eq,
    herr, hslack, hkey, hfresh, hheap, hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newBigIntOk_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (h : ParserNewBigIntOk S E s s' bytes o) : NewOkFacts S s s' o := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, _, herr, hslack, hkey, hinv, hframe, hfresh, hheap⟩
  exact ⟨hinv, hframe.frames_eq, hframe.refsStack_eq, hframe.refsRoot_eq,
    herr, hslack, hkey, hfresh, hheap, hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem newFloatLexemeOk_facts {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (h : ParserNewFloatLexemeOk S E s s' bytes o) : NewOkFacts S s s' o := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, _, herr, hslack, hkey, hinv, hframe, hfresh, hheap⟩
  exact ⟨hinv, hframe.frames_eq, hframe.refsStack_eq, hframe.refsRoot_eq,
    herr, hslack, hkey, hfresh, hheap, hframe.keyCacheSlot_eq, hframe.pending_eq⟩

private theorem parserHeapPreserved_trans {s t u : Invocation}
    (h1 : ParserHeapPreserved s t) (h2 : ParserHeapPreserved t u) :
    ParserHeapPreserved s u := by
  intro x c hx
  rcases h1 x c hx with ⟨c1, h1l, h1o⟩
  rcases h2 x c1 h1l with ⟨c2, h2l, h2o⟩
  exact ⟨c2, h2l, h2o.trans h1o⟩

private theorem parserHeapPreserved_of_except {s q t : Invocation} {o : ObjId}
    (hq : ParserHeapPreserved s q) (hfresh : o ∉ s.heap.objects)
    (hp : ParserHeapPreservedExcept o q t) : ParserHeapPreserved s t := by
  intro x c hx
  rcases hq x c hx with ⟨c1, h1, o1⟩
  have hxne : x ≠ o := by
    intro hxo
    subst x
    have hn := Heap.lookup_eq_none_of_not_mem_objects hfresh
    rw [hn] at hx
    cases hx
  rcases hp x c1 hxne h1 with ⟨c2, h2, o2⟩
  exact ⟨c2, h2, o2.trans o1⟩

private theorem parserNumberPushBuiltOutcome_stack_shape
    {S : Singletons} (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    (s q : ParserState) (hinvq : ParserInv S q)
    (hqframes : q.snk.base.frames = s.snk.base.frames)
    (hqstack : q.snk.base.refs.stack = s.snk.base.refs.stack)
    (hqroot : q.snk.base.refs.root = s.snk.base.refs.root)
    (hqheap : ParserHeapPreserved s.snk.base.refs.inv q.snk.base.refs.inv)
    (hqKC : q.snk.base.keyCache = s.snk.base.keyCache)
    (hqPending : q.snk.base.pending = s.snk.base.pending)
    (built : Except Fail ObjId)
    (hpre : ∀ o : ObjId, built = .ok o →
      o ∉ q.snk.base.refs.inv.errRefs ∧
      q.snk.trackedOccurs o + 1 ≤ q.snk.base.refs.inv.owned.occurs o ∧
      o ∉ q.keyCache.ids)
    (hfreshBase : ∀ o : ObjId, built = .ok o →
      o ∉ s.snk.base.refs.inv.heap.objects) :
    match parserNumberPushBuiltOutcome effects q built with
    | .ok t =>
        ∃ slot, ParserRootSlot t.snk slot ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [slot]) ∧
          t.snk.base.refs.root =
            (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
          t.snk.base.frames =
            (match slot with
             | some _ => s.snk.base.frames
             | none => markLastFailed s.snk.base.frames) ∧
          ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
          t.snk.base.keyCache = s.snk.base.keyCache ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none)
    | .error t _ =>
        t.snk.base.refs.stack = s.snk.base.refs.stack ∧
        t.snk.base.refs.root = s.snk.base.refs.root ∧
        t.snk.base.frames = s.snk.base.frames ∧
        ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
        t.snk.base.keyCache = s.snk.base.keyCache
    | .outOfFuel _ => False := by
  unfold parserNumberPushBuiltOutcome
  cases hb : effects.pushBuilt q built with
  | mk sP rP =>
    dsimp only
    cases rP with
    | ok u =>
      cases u
      cases built with
      | ok o =>
        have hpush := hSpec.pushBuilt_spec hinvq hpre hb
        have hI := hpush.2.2.2.2.2.2.2.2.1 o rfl rfl
        rcases hI with ⟨hFrames, _, _, _, _, hslot, hstack, hroot, hheap, _, hlocalKC, hPend, hPendImp⟩
        refine ⟨some o, hslot, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hqframes, hqstack] using hstack
        · simpa [hqframes, hqroot] using hroot
        · simpa using hFrames.trans hqframes
        · exact parserHeapPreserved_of_except hqheap (hfreshBase o rfl) hheap
        · simpa [hqKC] using hlocalKC
        · intro hpn
          simpa [hPend, hqPending] using hpn
      | error f =>
        have hpush := hSpec.pushBuilt_spec hinvq
          (by intro o ho; cases ho) hb
        have hJ := hpush.2.2.2.2.2.2.2.2.2.1 f rfl rfl
        rcases hJ with ⟨hPendNE, hslot, hFrames, hstack, hroot, hheap, _, hlocalKC, _⟩
        refine ⟨none, hslot, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hqframes, hqstack] using hstack
        · simpa [hqframes, hqroot] using hroot
        · simpa [hqframes] using hFrames
        · exact parserHeapPreserved_trans hqheap hheap
        · simpa [hqKC] using hlocalKC
        · intro _
          exact hPendNE
    | error err =>
      cases built with
      | ok o =>
        have hpush := hSpec.pushBuilt_spec hinvq hpre hb
        have hK := hpush.2.2.2.2.2.2.2.2.2.2 err rfl
        rcases hK with ⟨_, _, hFrames, hstack, hroot, _, hheap, _, _, hlocalKC⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [hqstack] using hstack
        · simpa [hqroot] using hroot
        · simpa [hqframes] using hFrames
        · exact parserHeapPreserved_of_except hqheap (hfreshBase o rfl) (hheap o rfl)
        · simpa [hqKC] using hlocalKC
      | error f =>
        have hpush := hSpec.pushBuilt_spec hinvq
          (by intro o ho; cases ho) hb
        have hK := hpush.2.2.2.2.2.2.2.2.2.2 err rfl
        rcases hK with ⟨_, _, hFrames, hstack, hroot, hheap, _, _, _, hlocalKC⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [hqstack] using hstack
        · simpa [hqroot] using hroot
        · simpa [hqframes] using hFrames
        · exact parserHeapPreserved_trans hqheap (hheap f rfl)
        · simpa [hqKC] using hlocalKC

private theorem parserNumberFinishConstruction_stack_shape
    {S : Singletons} (effects : ParserNumberEffects S)
    (hSpec : effects.Spec S) (s q : ParserState)
    (built : Except Fail (ParserState × ObjId))
    (hinvq : ParserInv S q)
    (hqframes : q.snk.base.frames = s.snk.base.frames)
    (hqstack : q.snk.base.refs.stack = s.snk.base.refs.stack)
    (hqroot : q.snk.base.refs.root = s.snk.base.refs.root)
    (hqheapEq : q.snk.base.refs.inv.heap = s.snk.base.refs.inv.heap)
    (hqKC : q.snk.base.keyCache = s.snk.base.keyCache)
    (hqPending : q.snk.base.pending = s.snk.base.pending)
    (hnew : ∀ p : ParserState × ObjId, built = .ok p →
      NewOkFacts S q p.1 p.2) :
    match parserNumberFinishConstruction effects q built with
    | .ok t =>
        ∃ slot, ParserRootSlot t.snk slot ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [slot]) ∧
          t.snk.base.refs.root =
            (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
          t.snk.base.frames =
            (match slot with
             | some _ => s.snk.base.frames
             | none => markLastFailed s.snk.base.frames) ∧
          ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
          t.snk.base.keyCache = s.snk.base.keyCache ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none)
    | .error t _ =>
        t.snk.base.refs.stack = s.snk.base.refs.stack ∧
        t.snk.base.refs.root = s.snk.base.refs.root ∧
        t.snk.base.frames = s.snk.base.frames ∧
        ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
        t.snk.base.keyCache = s.snk.base.keyCache
    | .outOfFuel _ => False := by
  cases built with
  | ok p =>
    unfold parserNumberFinishConstruction
    dsimp only
    rcases hnew p rfl with ⟨hpInv, hpFrames, hpStack, hpRoot, hpErr,
      hpSlack, hpKey, hpFresh, hpHeap, hpLocalKC, hpPending⟩
    have hpre : ∀ o : ObjId,
        ((Except.ok p.2 : Except Fail ObjId) = (Except.ok o : Except Fail ObjId)) →
        o ∉ p.1.snk.base.refs.inv.errRefs ∧
        p.1.snk.trackedOccurs o + 1 ≤ p.1.snk.base.refs.inv.owned.occurs o ∧
        o ∉ p.1.keyCache.ids := by
      intro o ho
      have ho' : p.2 = o := by injection ho
      exact ⟨by simpa [ho'] using hpErr,
        by simpa [ho'] using hpSlack,
        by simpa [ho'] using hpKey⟩
    have hbaseHeap : ParserHeapPreserved s.snk.base.refs.inv
        p.1.snk.base.refs.inv := by
      intro x c hx
      apply hpHeap x c
      simpa [hqheapEq] using hx
    have hfreshBase : ∀ o : ObjId,
        ((Except.ok p.2 : Except Fail ObjId) = (Except.ok o : Except Fail ObjId)) →
        o ∉ s.snk.base.refs.inv.heap.objects := by
      intro o ho
      have ho' : p.2 = o := by injection ho
      simpa [ho', hqheapEq] using hpFresh
    exact parserNumberPushBuiltOutcome_stack_shape effects hSpec s p.1 hpInv
      (hpFrames.trans hqframes) (hpStack.trans hqstack)
      (hpRoot.trans hqroot) hbaseHeap (hpLocalKC.trans hqKC)
      (hpPending.trans hqPending) (.ok p.2) hpre hfreshBase
  | error f =>
    unfold parserNumberFinishConstruction
    dsimp only
    have hbaseHeap : ParserHeapPreserved s.snk.base.refs.inv
        q.snk.base.refs.inv := by
      intro x c hx
      exact ⟨c, by simpa [hqheapEq] using hx, rfl⟩
    exact parserNumberPushBuiltOutcome_stack_shape effects hSpec s q hinvq
      hqframes hqstack hqroot hbaseHeap hqKC hqPending (.error f)
      (by intro o ho; cases ho) (by intro o ho; cases ho)

theorem parseNumberSource_stack_shape {S : Singletons}
    (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s) :
    match parseNumberSource effects s with
    | .ok t =>
        ∃ slot, ParserRootSlot t.snk slot ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [slot]) ∧
          t.snk.base.refs.root =
            (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
          t.snk.base.frames =
            (match slot with
             | some _ => s.snk.base.frames
             | none => markLastFailed s.snk.base.frames) ∧
          ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
          t.snk.base.keyCache = s.snk.base.keyCache ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none)
    | .error t _ =>
        t.snk.base.refs.stack = s.snk.base.refs.stack ∧
        t.snk.base.refs.root = s.snk.base.refs.root ∧
        t.snk.base.frames = s.snk.base.frames ∧
        ParserHeapPreserved s.snk.base.refs.inv t.snk.base.refs.inv ∧
        t.snk.base.keyCache = s.snk.base.keyCache
    | .outOfFuel _ => False := by
  unfold parseNumberSource
  dsimp only
  generalize hfn : fastNumberAtSource s.doc s.n s.i = fnr
  cases hk : fnr.kind with
  | integer =>
      have hslt : s.i < s.n := by
        by_cases hlt : s.i < s.n
        · exact hlt
        · have hle : s.n ≤ s.i := by
            have := hinv.cursorBound; omega
          have hn := fastNumberAtSource_kind_none_of_not_lt
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
          rw [hfn, hk] at hn
          cases hn
      have hendn : fnr.end ≤ s.n := by
        have hb := fastNumberAtSource_denotation (d := s.doc) (n := s.n)
          (start := s.i) hinv.docShape hslt
        exact hb.2.2.1 fnr hfn hk
      let q : ParserState := { s with i := fnr.end }
      have hqInv : ParserInv S q := parserInv_set_i_local hinv hendn
      have hok : ∀ p : ParserState × ObjId,
          effects.newSigned q fnr.ival = .ok p → NewOkFacts S q p.1 p.2 := by
        intro p hp
        exact newSignedOk_facts (hSpec.newSigned_ok hqInv hp)
      exact parserNumberFinishConstruction_stack_shape effects hSpec s q
        (effects.newSigned q fnr.ival) hqInv rfl rfl rfl rfl rfl rfl hok
  | floating =>
      have hslt : s.i < s.n := by
        by_cases hlt : s.i < s.n
        · exact hlt
        · have hle : s.n ≤ s.i := by
            have := hinv.cursorBound; omega
          have hn := fastNumberAtSource_kind_none_of_not_lt
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
          rw [hfn, hk] at hn
          cases hn
      have hendn : fnr.end ≤ s.n := by
        have hb := fastNumberAtSource_denotation (d := s.doc) (n := s.n)
          (start := s.i) hinv.docShape hslt
        exact hb.2.2.2.1 fnr hfn hk
      let q : ParserState := { s with i := fnr.end }
      have hqInv : ParserInv S q := parserInv_set_i_local hinv hendn
      have hok : ∀ p : ParserState × ObjId,
          effects.newFloat q (Float.toBits fnr.fval) = .ok p →
            NewOkFacts S q p.1 p.2 := by
        intro p hp
        exact newFloatOk_facts (hSpec.newFloat_ok hqInv hp)
      exact parserNumberFinishConstruction_stack_shape effects hSpec s q
        (effects.newFloat q (Float.toBits fnr.fval)) hqInv rfl rfl rfl rfl rfl rfl hok
  | none =>
      cases hgen : parseNumberGeneralSource s.doc s.n s.i with
      | refused reason off =>
          exact ⟨rfl, rfl, rfl, fun x c hx => ⟨c, hx, rfl⟩, rfl⟩
      | signed stop v =>
          have hslt : s.i < s.n := by
            by_cases hlt : s.i < s.n
            · exact hlt
            · have hle : s.n ≤ s.i := by
                have := hinv.cursorBound; omega
              have hr := parseNumberGeneralSource_refused_of_not_lt
                (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
              rw [hr] at hgen
              cases hgen
          have hpost := (parseNumberGeneralSource_denotation
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hslt
            (.signed stop v) hgen).1
          have hstopn : stop ≤ s.n := hpost.2.1
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := parserInv_set_i_local hinv hstopn
          have hok : ∀ p : ParserState × ObjId,
              effects.newSigned q v = .ok p → NewOkFacts S q p.1 p.2 := by
            intro p hp
            exact newSignedOk_facts (hSpec.newSigned_ok hqInv hp)
          exact parserNumberFinishConstruction_stack_shape effects hSpec s q
            (effects.newSigned q v) hqInv rfl rfl rfl rfl rfl rfl hok
      | unsigned stop v =>
          have hslt : s.i < s.n := by
            by_cases hlt : s.i < s.n
            · exact hlt
            · have hle : s.n ≤ s.i := by
                have := hinv.cursorBound; omega
              have hr := parseNumberGeneralSource_refused_of_not_lt
                (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
              rw [hr] at hgen
              cases hgen
          have hpost := (parseNumberGeneralSource_denotation
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hslt
            (.unsigned stop v) hgen).1
          have hstopn : stop ≤ s.n := hpost.2.1
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := parserInv_set_i_local hinv hstopn
          have hok : ∀ p : ParserState × ObjId,
              effects.newUnsigned q v = .ok p → NewOkFacts S q p.1 p.2 := by
            intro p hp
            exact newUnsignedOk_facts (hSpec.newUnsigned_ok hqInv hp)
          exact parserNumberFinishConstruction_stack_shape effects hSpec s q
            (effects.newUnsigned q v) hqInv rfl rfl rfl rfl rfl rfl hok
      | float stop v =>
          have hslt : s.i < s.n := by
            by_cases hlt : s.i < s.n
            · exact hlt
            · have hle : s.n ≤ s.i := by
                have := hinv.cursorBound; omega
              have hr := parseNumberGeneralSource_refused_of_not_lt
                (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
              rw [hr] at hgen
              cases hgen
          have hpost := (parseNumberGeneralSource_denotation
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hslt
            (.float stop v) hgen).1
          have hstopn : stop ≤ s.n := hpost.2.1
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := parserInv_set_i_local hinv hstopn
          have hok : ∀ p : ParserState × ObjId,
              effects.newFloat q (Float.toBits v) = .ok p →
                NewOkFacts S q p.1 p.2 := by
            intro p hp
            exact newFloatOk_facts (hSpec.newFloat_ok hqInv hp)
          exact parserNumberFinishConstruction_stack_shape effects hSpec s q
            (effects.newFloat q (Float.toBits v)) hqInv rfl rfl rfl rfl rfl rfl hok
      | bigint stop lex =>
          have hslt : s.i < s.n := by
            by_cases hlt : s.i < s.n
            · exact hlt
            · have hle : s.n ≤ s.i := by
                have := hinv.cursorBound; omega
              have hr := parseNumberGeneralSource_refused_of_not_lt
                (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
              rw [hr] at hgen
              cases hgen
          have hpost := (parseNumberGeneralSource_denotation
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hslt
            (.bigint stop lex) hgen).1
          have hstopn : stop ≤ s.n := hpost.2.1
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := parserInv_set_i_local hinv hstopn
          have hok : ∀ p : ParserState × ObjId,
              effects.newBigInt q lex = .ok p → NewOkFacts S q p.1 p.2 := by
            intro p hp
            exact newBigIntOk_facts (hSpec.newBigInt_ok hqInv hp)
          exact parserNumberFinishConstruction_stack_shape effects hSpec s q
            (effects.newBigInt q lex) hqInv rfl rfl rfl rfl rfl rfl hok
      | floatLexeme stop lex =>
          have hslt : s.i < s.n := by
            by_cases hlt : s.i < s.n
            · exact hlt
            · have hle : s.n ≤ s.i := by
                have := hinv.cursorBound; omega
              have hr := parseNumberGeneralSource_refused_of_not_lt
                (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hle
              rw [hr] at hgen
              cases hgen
          have hpost := (parseNumberGeneralSource_denotation
            (d := s.doc) (n := s.n) (start := s.i) hinv.docShape hslt
            (.floatLexeme stop lex) hgen).1
          have hstopn : stop ≤ s.n := hpost.2.1
          let q : ParserState := { s with i := stop }
          have hqInv : ParserInv S q := parserInv_set_i_local hinv hstopn
          have hok : ∀ p : ParserState × ObjId,
              effects.newFloatLexeme q lex = .ok p →
                NewOkFacts S q p.1 p.2 := by
            intro p hp
            exact newFloatLexemeOk_facts (hSpec.newFloatLexeme_ok hqInv hp)
          exact parserNumberFinishConstruction_stack_shape effects hSpec s q
            (effects.newFloatLexeme q lex) hqInv rfl rfl rfl rfl rfl rfl hok


/-- Preserve the parser receiver-local key cache across `parseNumberSource`. -/
theorem parseNumberSource_localKeyCache_frame {S : Singletons}
    (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s) :
    match parseNumberSource effects s with
    | .ok t => t.snk.base.keyCache = s.snk.base.keyCache
    | .error t _ => t.snk.base.keyCache = s.snk.base.keyCache
    | .outOfFuel _ => False := by
  cases hr : parseNumberSource effects s with
  | ok t =>
      have hs := parseNumberSource_stack_shape effects hSpec s hinv
      rw [hr] at hs
      rcases hs with ⟨slot, hslot, hstack, hroot, hframes, hheap, hkey, _⟩
      exact hkey
  | error t e =>
      have hs := parseNumberSource_stack_shape effects hSpec s hinv
      rw [hr] at hs
      rcases hs with ⟨hstack, hroot, hframes, hheap, hkey⟩
      exact hkey
  | outOfFuel t =>
      have hs := parseNumberSource_stack_shape effects hSpec s hinv
      rw [hr] at hs
      exact hs

/-- Successful number parses never clear an existing pending failure mark. -/
theorem parseNumberSource_ok_pending {S : Singletons}
    (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s) {t : ParserState}
    (h : parseNumberSource effects s = .ok t) :
    s.snk.base.pending ≠ none → t.snk.base.pending ≠ none := by
  have hs := parseNumberSource_stack_shape effects hSpec s hinv
  rw [h] at hs
  rcases hs with ⟨slot, hslot, hstack, hroot, hframes, hheap, hkey, hpend⟩
  exact hpend

/-- Number parsing preserves existing key-cache content: number constructors and
`pushBuilt` preserve the global/local key caches and existing heap payloads. -/
theorem parseNumberSource_keyCacheContent {S : Singletons}
    (effects : ParserNumberEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) :
    match parseNumberSource effects s with
    | .ok t => ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheContent t
    | .outOfFuel _ => False := by
  cases r : parseNumberSource effects s with
  | ok t =>
      have hshape := parseNumberSource_stack_shape effects hSpec s hinv
      rw [r] at hshape
      rcases hshape with ⟨slot, hslot, hstack, hroot, hframes, hheap, hkey, hpend⟩
      have hc := parseNumberSource_contract (S := S) (A := effects.A)
        (E := effects.E) hSpec.alloc_admissible hSpec.env_layout.1
        (effects := effects) hSpec hinv r
      have hglobal : t.keyCache = s.keyCache := by
        simpa [ScanOutcome.state] using hc.keyCache_frame
      rcases hcontent with ⟨hsingle, htable, hlocal⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i o hget
        rw [hglobal] at hget
        rcases hsingle i o hget with ⟨c, ps, hlook, hobj, hpts, hnc⟩
        rcases hheap o c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hnc⟩
      · intro slot hslot' o hobj
        rw [hglobal] at hslot'
        rcases htable slot hslot' o hobj with ⟨c, ps, hlook, hobjc, hpts, hnc⟩
        rcases hheap o c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hnc⟩
      · cases hlc : s.snk.base.keyCache with
        | none =>
            rw [hkey, hlc]
            trivial
        | some kc =>
            rw [hkey, hlc]
            simp only [hlc] at hlocal
            intro e he
            rcases hlocal e he with ⟨c, ps, hlook, hobj, hpts, hnc⟩
            rcases hheap e.obj c hlook with ⟨c', hlook', hobj'⟩
            exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hnc⟩
  | error t e =>
      have hshape := parseNumberSource_stack_shape effects hSpec s hinv
      rw [r] at hshape
      rcases hshape with ⟨hstack, hroot, hframes, hheap, hkey⟩
      have hc := parseNumberSource_contract (S := S) (A := effects.A)
        (E := effects.E) hSpec.alloc_admissible hSpec.env_layout.1
        (effects := effects) hSpec hinv r
      have hglobal : t.keyCache = s.keyCache := by
        simpa [ScanOutcome.state] using hc.keyCache_frame
      rcases hcontent with ⟨hsingle, htable, hlocal⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i o hget
        rw [hglobal] at hget
        rcases hsingle i o hget with ⟨c, ps, hlook, hobj, hpts, hnc⟩
        rcases hheap o c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hnc⟩
      · intro slot hslot o hobj
        rw [hglobal] at hslot
        rcases htable slot hslot o hobj with ⟨c, ps, hlook, hobjc, hpts, hnc⟩
        rcases hheap o c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hnc⟩
      · cases hlc : s.snk.base.keyCache with
        | none =>
            rw [hkey, hlc]
            trivial
        | some kc =>
            rw [hkey, hlc]
            simp only [hlc] at hlocal
            intro e he
            rcases hlocal e he with ⟨c, ps, hlook, hobj, hpts, hnc⟩
            rcases hheap e.obj c hlook with ⟨c', hlook', hobj'⟩
            exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hnc⟩
  | outOfFuel t =>
      have hshape := parseNumberSource_stack_shape effects hSpec s hinv
      rw [r] at hshape
      exact hshape

end Zjson.ParserProof.FusedRefinement
