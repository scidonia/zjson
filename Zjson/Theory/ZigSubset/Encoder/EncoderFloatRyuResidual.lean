/-
Exact-rational predicates for the binary64 scientific-rendering obligations
(`std-scientific-render`, `std-shortest-decimal`).

The predicates name the arbitrary-exponent `Float.Model.ofScientific`
nearest-even interval semantics, the exact Step-3/Step-4 rounding-interval
containment and tie/flag semantics, the decimal round trip, and shortest-digit
minimality, together with the exact-rational helpers and the minimum-normal
`mmShift` mismatch witness.  `FloatModelOfScientificInterval` is proved in
`EncoderFloatRyuModel` (`floatModelOfScientificInterval_proved`);
`ZigRyuTieFlagSpec` is refuted at `0x42dff12c6e4e4aa8` in
`EncoderFloatTieResidual` and replaced by the proved
`ZigRyuTieFlagSpecCorrected` (`zigRyuTieFlagSpecCorrected_proved`);
`ZigRyuExactIntervalContainment`, `ZigRyuDecimalModel` and
`ZigRyuShortestDecimal` are proved for both concrete shipped backends in
`EncoderFloatRyuDecimal` (`zigRyuExactIntervalContainment_proved`,
`zigRyuDecimalModel_proved`, `zigRyuShortestDecimal_proved`).
-/
import Zjson.Python.Dumps
import Zjson.Python.FloatGlue
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

/-- Exact rational represented as an integer numerator over a positive Nat
denominator; denominators are powers of two or ten. -/
abbrev ExactRat := Int × Nat

def exactRatLe (a b : ExactRat) : Prop :=
  a.1 * (b.2 : Int) ≤ b.1 * (a.2 : Int)

def exactRatLt (a b : ExactRat) : Prop :=
  a.1 * (b.2 : Int) < b.1 * (a.2 : Int)

def exactRatEq (a b : ExactRat) : Prop :=
  a.1 * (b.2 : Int) = b.1 * (a.2 : Int)

def exactMulPow (c : Int) (base : Nat) (e : Int) : ExactRat :=
  if 0 ≤ e then
    (c * ((base ^ e.toNat : Nat) : Int), 1)
  else
    (c, base ^ (-e).toNat)

def exactDecimalValue (m : Nat) (e : Int) : ExactRat :=
  exactMulPow (Int.ofNat m) 10 e

def exactBinaryScaled (c : Int) (e : Int) : ExactRat :=
  exactMulPow c 2 e

def exactUnpackedValue : Float.Model.UnpackedFloat → ExactRat
  | .zero _ => (0, 1)
  | .finite .positive m e _ => exactBinaryScaled (Int.ofNat m) e
  | .finite .negative m e _ => exactBinaryScaled (-(Int.ofNat m)) e
  | .infinity _ => (0, 1)
  | .notANumber => (0, 1)

def unpackedNonneg : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ _ _ => True
  | _ => False

def unpackedEven : Float.Model.UnpackedFloat → Prop
  | .zero _ => True
  | .finite _ m _ _ => m % 2 = 0
  | _ => False

def exactRatDist (a b : ExactRat) : ExactRat :=
  let d := a.1 * (b.2 : Int) - b.1 * (a.2 : Int)
  ((if d < 0 then -d else d), a.2 * b.2)

/-- Exact nearest-even binary64 semantics for a nonnegative rational:
minimal distance to the decimal, with a tie broken to the even significand
and positive sign. -/
def NearestEvenBinary64 (r : ExactRat) (u : Float.Model.UnpackedFloat) : Prop :=
  Zjson.Python.FloatGlue.CanonicalBinary64 u ∧ u.isFinite = true ∧
    unpackedNonneg u ∧
    (∀ v : Float.Model.UnpackedFloat,
      Zjson.Python.FloatGlue.CanonicalBinary64 v → v.isFinite = true →
      unpackedNonneg v →
      exactRatLe (exactRatDist r (exactUnpackedValue u))
        (exactRatDist r (exactUnpackedValue v))) ∧
    (∀ v : Float.Model.UnpackedFloat,
      Zjson.Python.FloatGlue.CanonicalBinary64 v → v.isFinite = true →
      unpackedNonneg v →
      exactRatLe (exactRatDist r (exactUnpackedValue v))
        (exactRatDist r (exactUnpackedValue u)) →
      u = v ∨ (unpackedEven u ∧ ¬ unpackedEven v))

/-- Named obligation (a): arbitrary-exponent `Float.Model.ofScientific` is exact
nearest-even binary64 rounding inside the finite range. -/
def FloatModelOfScientificInterval : Prop :=
  ∀ (m : Nat) (e : Int), 0 < m →
    exactRatLe (exactDecimalValue m e)
      (exactBinaryScaled ((2^53 - 1 : Nat) : Int) 971) →
    ∀ u : Float.Model.UnpackedFloat,
      Zjson.Python.FloatGlue.CanonicalBinary64 u → u.isFinite = true →
      (Float.Model.pack u = Float.Model.ofScientific m e ↔
        NearestEvenBinary64 (exactDecimalValue m e) u)

/-- The true lower half-ULP shift: `0` only for powers of two at or above
`2^1022`; the minimum normal (`ieeeExponent = 1`, `ieeeMantissa = 0`) has
true shift `1` while the source `mmShift` is `0`. -/
def zigTrueMmShift (d : ZigDecodedF64) : Nat :=
  if d.ieeeMantissa = 0 ∧ 2 ≤ d.ieeeExponent then 0 else 1

/-- Exact nearest-even binary64 rounding interval containment for the
positive decimal `m * 10^e` against decoded binary64 fields `d`, using the
true half-ULP shift; midpoint boundaries are accepted only when the binary
significand is even (`acceptBounds`). -/
def ExactBinary64IntervalContains (d : ZigDecodedF64) (m : Nat) (e : Int) : Prop :=
  let lo := exactBinaryScaled
    (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2
  let hi := exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2
  let v := exactDecimalValue m e
  (exactRatLt lo v ∧ exactRatLt v hi) ∨
    (exactRatEq lo v ∧ d.acceptBounds = true) ∨
    (exactRatEq hi v ∧ d.acceptBounds = true)

/-- Named obligation (b): the Step-3/Step-4 selected decimal lies in the exact
rounding interval of the finite nonzero binary64 input, including the
minimum-normal mm_true = 1 versus source mmShift = 0 mismatch. -/
def ZigRyuExactIntervalContainment (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let m := zigStep4Mantissa iv.acceptBounds fin
    let e := iv.e10 + (fin.removed : Int)
    1 ≤ m ∧ ExactBinary64IntervalContains d m e

/-- Named obligation (b) tie/flag clause: exact Step-4 flag and last-removed-digit
semantics.  This clause is refuted at `0x42dff12c6e4e4aa8` in
`EncoderFloatTieResidual` (`zigRyuTieFlagSpec_refuted`) and replaced by
`ZigRyuTieFlagSpecCorrected` there (`zigRyuTieFlagSpecCorrected_proved`). -/
def ZigRyuTieFlagSpec (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    d.acceptBounds = decide (d.m2 % 2 = 0) ∧
      (fin.removed = 0 → fin.lastRemovedDigit = 0) ∧
      (fin.removed ≠ 0 →
        fin.lastRemovedDigit = (iv.vr / 10 ^ (fin.removed - 1)) % 10) ∧
      (fin.vrIsTrailingZeros = true →
        iv.vr = fin.vr * 10 ^ fin.removed) ∧
      (fin.vmIsTrailingZeros = true →
        iv.vm = fin.vm * 10 ^ fin.removed)

/-- Named obligation (c) decimal round trip. -/
def ZigRyuDecimalModel (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    DecimalModel
      (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)))
      (Float.ofBits bits)

/-- Named obligation (c) all-exponent shortest-digit minimality. -/
def ZigRyuShortestDecimal (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    ∀ (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8),
      ZigScientificSpelling neg m exp sci →
      DecimalModel (literal sci) (Float.ofBits bits) →
      digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ digitCount m

/-- Existing refined wall fields equal the named Ryu predicates. -/
theorem zigFloatRealizationWall_ryu_named {t : ZigRyu64Backend} {ops : FloatPrimitiveOps} {r : FloatRenderers} (h : ZigFloatRealizationWall t ops r) : ZigRyuDecimalModel t ∧ ZigRyuShortestDecimal t := by
  exact ⟨h.ryu_decimal_model, h.ryu_shortest⟩

/-- Non-vacuity witness: minimum-normal `mmShift` mismatch. -/
theorem witness_zigRyu_minNormal_mismatch : (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).m2 = 2^52 ∧ (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).ieeeExponent = 1 ∧ (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).ieeeMantissa = 0 ∧ (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).mmShift = 0 ∧ zigTrueMmShift (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)) = 1 := by
  decide

/-- Non-vacuity witness: exact interval containment at `1.0`. -/
theorem witness_exactBinary64Interval_one : ExactBinary64IntervalContains (zigDecodeFiniteF64 (UInt64.ofNat 0x3FF0000000000000)) 1 0 := by
  unfold ExactBinary64IntervalContains exactRatLt exactRatEq
  dsimp only
  decide

/-- Non-vacuity witness: `Float.Model.ofScientific` decimal one identity. -/
theorem witness_floatModelOfScientific_interval_one : (Float.Model.pack (UnpackedFloat.ofNat Format.binary64 1) = Float.Model.ofScientific 1 0) ∧ exactRatEq (exactDecimalValue 1 0) (exactUnpackedValue (UnpackedFloat.ofNat Format.binary64 1)) := by
  constructor
  · unfold Float.Model.ofScientific
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked 1 (by decide)]
  · unfold exactRatEq exactDecimalValue exactUnpackedValue exactBinaryScaled
      exactMulPow
    decide

#print axioms zigFloatRealizationWall_ryu_named
#print axioms witness_zigRyu_minNormal_mismatch
#print axioms witness_exactBinary64Interval_one
#print axioms witness_floatModelOfScientific_interval_one

end Zjson.Theory.ZigSubset.Encoder
