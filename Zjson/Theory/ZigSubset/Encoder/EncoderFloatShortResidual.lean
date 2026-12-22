/-
Named short-form predicates and reductions for the shipped
`writeShortFloat` search (`python/src/zigolean_dumps.zig:485-535`).

`floatShortScaledFinite_proved` and `floatShortCandidateSelection_proved` are
proved; the lowering and ops bridges are proved as well. Conversely,
`not_floatShortCandidateCompleteness` and `not_shortFormPolicy_leanFloatOps`
refute candidate-test completeness and the D1 short-form policy.

The conditional reduction `zigShortObsFromOps_matches_of_residual` /
`zigShortFormBytes_policy_of_residual` is conditioned on the now-refuted
`FloatShortCandidateCompleteness` (along with `FloatRoundLargeIntegralIdentity`
and the ops bridges), not on `FloatShortCandidateIntegrality` or
`shortRoundToInteger` integrality. `FloatShortIntegerMatchCompleteness` and
`FloatShortSourceHitConverse` are proved in `EncoderFloatShortModel` as
`floatShortIntegerMatchCompleteness_proved` and
`floatShortSourceHitConverse_proved`; `FloatShortCandidateIntegrality` (stated
in `EncoderFloatModelLemmas`) is proved there as
`floatShortCandidateIntegrality_proved`, and the former `shortRoundToInteger`
integrality obligation is covered by `shortRoundToInteger_below_eq_ofNat` and
`floatShortCandidateIntegrality_proved`. The old D1 short-form policy is
refuted at `leanFloatOps` by `not_shortFormPolicy_leanFloatOps`, while
`FloatRendererSourceContract` in `EncoderFloatSourceContract` is the corrected
shipped contract.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortObs
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas
import Zjson.Python.DumpsLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps

/-- Every scaled short-form candidate in the short-form range is finite. -/
def FloatShortScaledFinite : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) 1e15 = true →
    k ≤ 9 →
    Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true

/-- The concrete integral short-form test is complete: whenever the
`roundToInteger` result equals `|f|` in the short-form range, the exact least
`ShortIntegerSelected` natural exists below `2^52` and is the conversion. -/
def FloatShortIntegerMatchCompleteness : Prop :=
  ∀ (f : Float), Float.isFinite f = true →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) 1e15 = true →
    Float.beq (shortRoundToInteger (Float.abs f)) (Float.abs f) = true →
      ∃ m : Nat, ShortIntegerSelected f m ∧ m < 2^52 ∧
        (Float.toUInt64 (Float.abs f)).toNat = m

/-- The concrete candidate on the candidate-ok branch is in range, has the
selected integer magnitude, and round-trips in the source comparison. -/
def FloatShortCandidateSelection : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true →
    1 ≤ k → k ≤ 9 →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) 1e15 = true →
    ShortCandidateOk f k →
      let r := shortCandidateRounded f k
      let m := shortCandidateM f k
      Float.le (1.0 : Float) r = true ∧
      Float.le r 9007199254740992.0 = true ∧
      (Float.toUInt64 r).toNat = m ∧
      Float.beq
        (Float.div (UInt64.toFloat (Float.toUInt64 r)) (zigPow10F64 k))
        (Float.abs f) = true

/-- Completeness of the candidate test: whenever some `ShortRoundTrips f k m`
exists at a search index, the source rounded candidate is itself okay
(`ShortCandidateOk f k`), so the candidate branch of `ShortSelected` applies.
Stated without the no-integer side condition, hence it covers the no-integer
case used by the search reduction. -/
def FloatShortCandidateCompleteness : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true →
    1 ≤ k → k ≤ 9 →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) 1e15 = true →
    (∃ m : Nat, ShortRoundTrips f k m) →
      ShortCandidateOk f k

/-- Source-hit converse: a source candidate observation that passes both the
range check and the round-trip beq comparison yields the corresponding D1
`ShortRoundTrips` on the candidate's integer magnitude.  This packages the
missing `Float.beq = true`/model-equality and candidate-integrality step. -/
def FloatShortSourceHitConverse : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true →
    1 ≤ k → k ≤ 9 →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) 1e15 = true →
    Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true →
    Float.le (1.0 : Float) (shortCandidateRounded f k) = true →
    Float.le (shortCandidateRounded f k) 9007199254740992.0 = true →
    Float.beq
      (Float.div
        (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k))
      (Float.abs f) = true →
    ShortRoundTrips f k
      ((Float.toUInt64 (shortCandidateRounded f k)).toNat)

def FloatShortOpsIntegerMatchBridge (ops : FloatPrimitiveOps) : Prop :=
  ∀ (f : Float), Float.isFinite f = true →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) (1e15 : Float) = true →
    (zigShortObsFromOps ops f).integerMatch = true →
    Float.beq (shortRoundToInteger (Float.abs f)) (Float.abs f) = true

def FloatShortOpsCandidateBridge (ops : FloatPrimitiveOps) : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true →
    1 ≤ k → k ≤ 9 →
    Float.le (1e-9 : Float) (Float.abs f) = true →
    Float.lt (Float.abs f) (1e15 : Float) = true →
    Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true →
      let oc := (zigShortObsFromOps ops f).candidate k
      let r := shortCandidateRounded f k
      let m := shortCandidateM f k
      oc.inRange = (Float.le (1.0 : Float) r && Float.le r 9007199254740992.0) ∧
      oc.m = m ∧
      oc.roundTrips = Float.beq
        (Float.div (UInt64.toFloat (Float.toUInt64 r)) (zigPow10F64 k))
        (Float.abs f)

section private_helpers

open Float.Model
open Float.Model.UnpackedFloat

private theorem extendedMantissa_repeat_mantissa (k a : Nat) :
    (Nat.repeat ExtendedMantissa.shiftRightOne k
      ({ mantissa := a, roundBit := false, stickyBit := false } :
        ExtendedMantissa)).mantissa = a >>> k := by
  induction k generalizing a with
  | zero => simp [Nat.repeat]
  | succ k ih =>
      simp only [Nat.repeat, ExtendedMantissa.shiftRightOne, ih]
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem roundToNearestEven_eq_or_succ (q : Nat) (a : Accuracy) :
    a.roundToNearestEven q = q ∨ a.roundToNearestEven q = q + 1 := by
  cases a with
  | exact => left; rfl
  | inexact o =>
      cases o with
      | lt => left; rfl
      | eq =>
          unfold Accuracy.roundToNearestEven
          by_cases h : q % 2 = 0
          · left; simp [h]
          · right
            have hmod : q % 2 = 1 := by
              have := Nat.mod_lt q (show 0 < 2 by decide)
              omega
            simp [hmod]
      | gt => right; rfl

private theorem roundedMantissa_eq_or_succ (em : ExtendedMantissa) :
    em.roundedMantissa = em.mantissa ∨
      em.roundedMantissa = em.mantissa + 1 := by
  unfold ExtendedMantissa.roundedMantissa
  exact roundToNearestEven_eq_or_succ em.mantissa em.accuracy

private theorem shiftToExponent_repeat (n : Nat) (e T : Int) (h : e ≤ T) :
    shiftToExponent n e Accuracy.exact T =
      (Nat.repeat ExtendedMantissa.shiftRightOne (T - e).toNat
        ({ mantissa := n, roundBit := false, stickyBit := false } :
          ExtendedMantissa),
       T) := by
  unfold shiftToExponent
  have hexp : e + (((T - e).toNat : Int)) = T := by
    have hk : (((T - e).toNat) : Int) = T - e :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [show ExtendedMantissa.ofMantissaAndAccuracy n Accuracy.exact =
      ({ mantissa := n, roundBit := false, stickyBit := false } :
        ExtendedMantissa) from rfl]
  change (Nat.repeat ExtendedMantissa.shiftRightOne ((T - e).toNat)
      ({ mantissa := n, roundBit := false, stickyBit := false } :
        ExtendedMantissa),
      e + (((T - e).toNat : Int))) = _
  rw [hexp]

private theorem shiftToTargetExponent_repeat (n : Nat) (e T : Int)
    (hT : Format.targetExponent Format.binary64
      (Float.Model.totalExponent n e) = T)
    (h : e ≤ T) :
    shiftToTargetExponent Format.binary64 n e Accuracy.exact =
      (Nat.repeat ExtendedMantissa.shiftRightOne (T - e).toNat
        ({ mantissa := n, roundBit := false, stickyBit := false } :
          ExtendedMantissa),
       T) := by
  unfold shiftToTargetExponent
  rw [hT]
  exact shiftToExponent_repeat n e T h

private theorem round_eq_rwa (s : Sign) (n : Nat) (e : Int) :
    UnpackedFloat.round Format.binary64 s n e =
      let T : Int := Format.targetExponent Format.binary64
        (Float.Model.totalExponent n e)
      let k : Nat := (e - T).toNat
      UnpackedFloat.roundWithAccuracy Format.binary64 s (n <<< k)
        (e - (k : Int)) Accuracy.exact := by
  unfold UnpackedFloat.round UnpackedFloat.decreaseExponent
  rfl


private theorem rwa_shape_gt (s : Sign) (n : Nat) (hn : 0 < n) (e T : Int)
    (hT : Format.targetExponent Format.binary64
      (Float.Model.totalExponent n e) = T)
    (heT : e ≤ T) (hTgt : -1074 < T) :
    ∃ (M : Nat) (E : Int) (hM : 0 < M),
      UnpackedFloat.roundWithAccuracy Format.binary64 s n e Accuracy.exact =
        .finite s M E hM ∧
      M.log2 = 52 ∧
      (E = T ∨ (E = T + 1 ∧ M = 2^52)) := by
  let k : Nat := (T - e).toNat
  have hkInt : (k : Int) = T - e := by
    dsimp [k]; exact Int.toNat_of_nonneg (by omega)
  have hTval : (n.log2 : Int) + 1 + e - 53 = T := by
    have hmax := hT
    unfold Format.targetExponent at hmax
    have hb : Format.binary64.mantissaBits = 53 := by decide
    have hm : Format.binary64.minExponent = -1074 := by decide
    rw [hb, hm] at hmax
    have htotal : Float.Model.totalExponent n e =
        (n.log2 : Int) + 1 + e := rfl
    rw [htotal] at hmax
    have hle : -1074 ≤ (n.log2 : Int) + 1 + e - ((53 : Nat) : Int) := by
      by_cases hc : -1074 ≤ (n.log2 : Int) + 1 + e - ((53 : Nat) : Int)
      · exact hc
      · have hc' : (n.log2 : Int) + 1 + e - ((53 : Nat) : Int) ≤ -1074 := by
          omega
        rw [Int.max_eq_right hc'] at hmax
        omega
    rw [Int.max_eq_left hle] at hmax
    exact hmax
  have hlogInt : (n.log2 : Int) = (k : Int) + 52 := by omega
  have hlog : n.log2 = k + 52 := by
    omega
  let em1 : ExtendedMantissa :=
    Nat.repeat ExtendedMantissa.shiftRightOne k
      ({ mantissa := n, roundBit := false, stickyBit := false } :
        ExtendedMantissa)
  let q : Nat := n >>> k
  have hem1m : em1.mantissa = q := by
    dsimp [em1, q]
    exact extendedMantissa_repeat_mantissa k n
  have hq_bounds : 2^52 ≤ q ∧ q < 2^53 := by
    have hqeq : q = n / 2^k := by
      dsimp [q]; rw [Nat.shiftRight_eq_div_pow]
    constructor
    · rw [hqeq, Nat.le_div_iff_mul_le (Nat.two_pow_pos k)]
      have hlow : 2^(k + 52) ≤ n := by
        have := Nat.log2_self_le (Nat.ne_of_gt hn)
        rw [hlog] at this
        exact this
      have hpow : 2^52 * 2^k = 2^(k + 52) := by
        rw [Nat.mul_comm, ← Nat.pow_add]
      rw [hpow]
      exact hlow
    · rw [hqeq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      have hhigh : n < 2^(k + 53) := by
        have := Nat.lt_log2_self (n := n)
        rw [hlog] at this
        have heq : k + 52 + 1 = k + 53 := by omega
        rw [heq] at this
        exact this
      have hpow : 2^53 * 2^k = 2^(k + 53) := by
        rw [Nat.mul_comm, ← Nat.pow_add]
      rw [hpow]
      exact hhigh
  have hqlog : q.log2 = 52 := by
    have hqne : q ≠ 0 := by omega
    apply (Nat.log2_eq_iff hqne).mpr
    refine ⟨hq_bounds.1, ?_⟩
    have hpow : 2^(52 + 1) = 2^53 := by decide
    rw [hpow]
    exact hq_bounds.2
  let R : Nat := em1.roundedMantissa
  have hRcases : R = q ∨ R = q + 1 := by
    dsimp [R]
    rcases roundedMantissa_eq_or_succ em1 with h | h
    · left; rw [h]; exact hem1m
    · right; rw [h]; exact congrArg (· + 1) hem1m
  have hRlo : 2^52 ≤ R := by rcases hRcases with h | h <;> omega
  have hRhi : R ≤ 2^53 := by rcases hRcases with h | h <;> omega
  have hshift1 : shiftToTargetExponent Format.binary64 n e Accuracy.exact =
      (Nat.repeat ExtendedMantissa.shiftRightOne k
        ({ mantissa := n, roundBit := false, stickyBit := false } :
          ExtendedMantissa), T) := by
    dsimp [k]
    exact shiftToTargetExponent_repeat n e T hT heT
  by_cases hRlt : R < 2^53
  · have hRlog : R.log2 = 52 := by
      have hRne : R ≠ 0 := by omega
      apply (Nat.log2_eq_iff hRne).mpr
      refine ⟨hRlo, ?_⟩
      have hpow : 2^(52 + 1) = 2^53 := by decide
      rw [hpow]; exact hRlt
    have htarget2 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent R T) = T := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [hRlog]
      have hb : Format.binary64.mantissaBits = 53 := by decide
      have hm : Format.binary64.minExponent = -1074 := by decide
      rw [hb, hm]
      have he : ((52 : Nat) : Int) + 1 + T - ((53 : Nat) : Int) = T := by
        omega
      rw [he]
      exact Int.max_eq_left (by omega)
    have hshift2 : shiftToTargetExponent Format.binary64 R T Accuracy.exact =
        (({ mantissa := R, roundBit := false, stickyBit := false } :
          ExtendedMantissa), T) := by
      rw [shiftToTargetExponent_repeat R T T htarget2 (by omega)]
      have hzero : (T - T).toNat = 0 := by simp
      simp only [hzero, Nat.repeat]
    have hRne : R ≠ 0 := by omega
    refine ⟨R, T, Nat.pos_of_ne_zero hRne, ?_, hRlog, Or.inl rfl⟩
    unfold UnpackedFloat.roundWithAccuracy
    rw [hshift1]
    dsimp only
    rw [hshift2]
    dsimp only
    simp only [dite_eq_right hRne]
  · have hReq : R = 2^53 := by omega
    have hRlog : R.log2 = 53 := by
      rw [hReq]
      exact Nat.log2_two_pow
    have htarget2 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent R T) = T + 1 := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [hRlog]
      have hb : Format.binary64.mantissaBits = 53 := by decide
      have hm : Format.binary64.minExponent = -1074 := by decide
      rw [hb, hm]
      have he : ((53 : Nat) : Int) + 1 + T - ((53 : Nat) : Int) = T + 1 := by
        omega
      rw [he]
      exact Int.max_eq_left (by omega)
    have htgt2 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent (2^53) T) = T + 1 := by
      rw [← hReq]; exact htarget2
    have hval : ((T + 1) - T : Int) = 1 := by omega
    have hk2 : ((T + 1) - T).toNat = 1 := by
      rw [hval]; rfl
    have hdiv : (2^53 : Nat) / 2 = 2^52 := by decide
    have hmod : ((2^53 : Nat) % 2 != 0) = false := by decide
    have hshift2 : shiftToTargetExponent Format.binary64 R T Accuracy.exact =
        (({ mantissa := 2^52, roundBit := false, stickyBit := false } :
          ExtendedMantissa), T + 1) := by
      rw [hReq, shiftToTargetExponent_repeat (2^53) T (T + 1) htgt2 (by omega)]
      simp only [hk2, Nat.repeat, ExtendedMantissa.shiftRightOne, hdiv, hmod,
        Bool.false_or]
    have hne52 : ¬ ((2^52 : Nat) = 0) := by decide
    refine ⟨2^52, T + 1, Nat.two_pow_pos 52, ?_,
      Nat.log2_two_pow, Or.inr ⟨rfl, rfl⟩⟩
    unfold UnpackedFloat.roundWithAccuracy
    rw [hshift1]
    dsimp only
    rw [hshift2]
    dsimp only
    simp only [dite_eq_right hne52]

private theorem ofScientific_zero_eq_rwa (m : Nat) (hm0 : 0 < m) :
    UnpackedFloat.ofScientific Format.binary64 m 0 =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        (m <<< 53) (-53) Accuracy.exact := by
  unfold UnpackedFloat.ofScientific
  rw [dite_eq_right (by omega : ¬ m = 0)]
  have h1 : ¬ (0 > (2 : Int) ^ Format.binary64.exponentBits) := by
    rw [show Format.binary64.exponentBits = 11 by decide]
    decide
  have h2 : ¬ (0 < -((2 : Int) ^ Format.binary64.exponentBits +
      (m.log2 : Int))) := by
    have hpow : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]
      decide
    rw [hpow]
    have hnonneg : 0 ≤ (m.log2 : Int) := Int.natCast_nonneg _
    omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega : (0 : Int) ≤ 0)]
  simp only [show (0 : Int).toNat = 0 from rfl, Nat.pow_zero,
    Nat.one_mul, Int.add_zero, Format.binary64, Format.mantissaBits,
    Format.mantissaBitsWithoutImplicit]
  unfold UnpackedFloat.mul
  simp only [Nat.one_mul, Int.add_zero]
  have hsign : Sign.positive * Sign.positive = Sign.positive := rfl
  have hk : (1 + 52 : Nat) = 53 := by decide
  have hmul : (m <<< (1 + 52)) * 1 = m <<< 53 := by
    rw [hk, Nat.mul_one]
  have he : (-↑(1 + 52 : Nat) : Int) = -53 := by
    rw [hk]; rfl
  rw [hsign, hmul, he]

private theorem unpack_oneE15 :
    (1e15 : Float).toModel.unpack =
      .finite .positive 8000000000000000 (-3) (by decide) := by
  have hbit : (1e15 : Float) = Float.ofBits zigF64MaxAbsBits :=
    zigF64LiteralDenotation_proved.maxAbs
  rw [hbit, unpack_float_ofBits]
  unfold UnpackedFloat.unpack
  have h1 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MaxAbsBits) = (-1#11)) := by decide
  have h2 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MaxAbsBits) = (0#11)) := by decide
  rw [ite_eq_right h1, ite_eq_right h2]
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64)
      (UInt64.toBitVec zigF64MaxAbsBits)) = Sign.positive := by decide
  have hmant : (1#1 ++ unpackMantissa (spec := Format.binary64)
      (UInt64.toBitVec zigF64MaxAbsBits)).toNat =
      8000000000000000 := by decide
  have hexp : (↑(unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MaxAbsBits)).toNat : Int) -
      (↑Format.binary64.exponentBias +
        ↑Format.binary64.mantissaBitsWithoutImplicit) = -3 := by decide
  simp only [hsign, hmant, hexp]

private theorem unpack_packedInfinity_positive :
    UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.packedInfinity Format.binary64 .positive) =
      .infinity .positive := by
  unfold UnpackedFloat.unpack
  have hexp : unpackExponent (spec := Format.binary64)
      (UnpackedFloat.packedInfinity Format.binary64 .positive) = (-1#11) := by
    decide
  have hmant : unpackMantissa (spec := Format.binary64)
      (UnpackedFloat.packedInfinity Format.binary64 .positive) = (0#52) := by
    decide
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64)
      (UnpackedFloat.packedInfinity Format.binary64 .positive)) =
      Sign.positive := by decide
  simp [hexp, hmant, hsign]

private theorem pack_positive_overflow_unpack {M : Nat} {E : Int}
    {hM : 0 < M} (hlog : M.log2 = 52) (hE : 972 ≤ E) :
    (Float.Model.pack (.finite .positive M E hM)).unpack =
      .infinity .positive := by
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  unfold UnpackedFloat.pack
  dsimp only
  rw [hlog]
  have hbias : Format.binary64.exponentBias = 1023 := by decide
  have hmb : Format.binary64.mantissaBitsWithoutImplicit = 52 := by decide
  have heb : Format.binary64.exponentBits = 11 := by decide
  have hcond : 2 ^ Format.binary64.exponentBits ≤
      (E + (Format.binary64.exponentBias : Int) +
        (Format.binary64.mantissaBitsWithoutImplicit : Int)).toNat + 1 := by
    rw [heb, hbias, hmb]
    have h2 : (2 : Nat) ^ 11 = 2048 := by decide
    rw [h2]
    have hnonneg : 0 ≤ E + (1023 : Int) + (52 : Int) := by omega
    have hto : ((E + (1023 : Int) + (52 : Int)).toNat : Int) =
        E + 1023 + 52 := Int.toNat_of_nonneg hnonneg
    omega
  rw [ite_eq_left hcond]
  exact unpack_packedInfinity_positive

private theorem pack_positive_lt_oneE15_false {M : Nat} {E : Int}
    {hM : 0 < M} (hlog : M.log2 = 52) (hE0 : 0 ≤ E) :
    Float.lt (Float.ofModel (Float.Model.pack (.finite .positive M E hM)))
      (1e15 : Float) = false := by
  by_cases hEle : E ≤ 971
  · have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
        (.finite .positive M E hM) := by
      left
      exact ⟨hlog, by omega, hEle⟩
    have hunp : (Float.Model.pack (.finite .positive M E hM)).unpack =
        .finite .positive M E hM := by
      rw [Zjson.Python.FloatGlue.model_unpack_pack_apply,
        Zjson.Python.FloatGlue.unpack_pack_of_canonical hcanon]
    unfold Float.lt
    change (Float.Model.lt (Float.Model.pack (.finite .positive M E hM))
      (1e15 : Float).toModel) = false
    unfold Float.Model.lt UnpackedFloat.lt
    rw [hunp, unpack_oneE15]
    unfold UnpackedFloat.compare
    have hcmp : compare E (-3) = Ordering.gt :=
      Int.compare_eq_gt.mpr (by omega)
    simp [hcmp]
  · have hEge : 972 ≤ E := by omega
    have hunp : (Float.Model.pack (.finite .positive M E hM)).unpack =
        .infinity .positive :=
      pack_positive_overflow_unpack hlog hEge
    unfold Float.lt
    change (Float.Model.lt (Float.Model.pack (.finite .positive M E hM))
      (1e15 : Float).toModel) = false
    unfold Float.Model.lt UnpackedFloat.lt
    rw [hunp, unpack_oneE15]
    unfold UnpackedFloat.compare
    simp

private theorem ofNat_lt_oneE15_false_ge {m : Nat} (hge : 2^52 ≤ m) :
    Float.lt (Float.ofNat m) (1e15 : Float) = false := by
  have hmpos : 0 < m := by omega
  have hm52 : 52 ≤ m.log2 := by
    have hmne : m ≠ 0 := by omega
    exact (Nat.le_log2 hmne).mpr hge
  let T : Int := (m.log2 : Int) - 52
  have hT : Format.targetExponent Format.binary64
      (Float.Model.totalExponent (m <<< 53) (-53)) = T := by
    unfold Format.targetExponent Float.Model.totalExponent
    rw [Zjson.Python.FloatGlue.log2_shiftLeft_eq (Nat.ne_of_gt hmpos)]
    have hb : Format.binary64.mantissaBits = 53 := by decide
    have hm : Format.binary64.minExponent = -1074 := by decide
    rw [hb, hm]
    have he : (((m.log2 + 53 : Nat) : Int) + 1 + (-53) -
        ((53 : Nat) : Int)) = (m.log2 : Int) - 52 := by omega
    rw [he]
    have hmax : max ((m.log2 : Int) - 52) (-1074) =
        (m.log2 : Int) - 52 := Int.max_eq_left (by omega)
    rw [hmax]
  have heT : (-53 : Int) ≤ T := by dsimp [T]; omega
  have hTgt : (-1074 : Int) < T := by dsimp [T]; omega
  have hof := ofScientific_zero_eq_rwa m hmpos
  rcases rwa_shape_gt .positive (m <<< 53) (by omega) (-53) T hT heT hTgt
    with ⟨M, E, hM, heqR, hlogM, hE⟩
  have hmod : (Float.ofNat m).toModel =
      Float.Model.pack (.finite .positive M E hM) := by
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific m]
    unfold Float.Model.ofScientific
    rw [hof, heqR]
  have hE0 : 0 ≤ E := by
    rcases hE with h | ⟨h, _⟩
    · rw [h]; dsimp [T]; omega
    · rw [h]; dsimp [T]; omega
  unfold Float.lt
  change (Float.Model.lt (Float.ofNat m).toModel
    (1e15 : Float).toModel) = false
  rw [hmod]
  exact pack_positive_lt_oneE15_false (M := M) (E := E) (hM := hM) hlogM hE0

private theorem unpack_ne_nan_of_isFinite {a : Float.Model}
    (h : a.isFinite = true) :
    a.unpack ≠ Float.Model.UnpackedFloat.notANumber := by
  intro hx
  have h2 : a.unpack.isFinite = true := h
  rw [hx] at h2
  simp [Float.Model.UnpackedFloat.isFinite] at h2

private theorem compare_some_of_finite {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    ∃ o, a.unpack.compare b.unpack = some o := by
  cases hu : a.unpack with
  | notANumber =>
      exfalso
      have ha' := unpack_ne_nan_of_isFinite ha
      rw [hu] at ha'
      exact ha' rfl
  | infinity s1 =>
      cases hv : b.unpack with
      | notANumber =>
          exfalso
          have hb' := unpack_ne_nan_of_isFinite hb
          rw [hv] at hb'
          exact hb' rfl
      | infinity s2 => exact ⟨_, rfl⟩
      | zero s2 => cases s1 <;> exact ⟨_, rfl⟩
      | finite s2 m e h => cases s1 <;> exact ⟨_, rfl⟩
  | zero s1 =>
      cases hv : b.unpack with
      | notANumber =>
          exfalso
          have hb' := unpack_ne_nan_of_isFinite hb
          rw [hv] at hb'
          exact hb' rfl
      | infinity s2 => cases s2 <;> exact ⟨_, rfl⟩
      | zero s2 => exact ⟨_, rfl⟩
      | finite s2 m e h => cases s2 <;> exact ⟨_, rfl⟩
  | finite s1 m1 e1 h1 =>
      cases hv : b.unpack with
      | notANumber =>
          exfalso
          have hb' := unpack_ne_nan_of_isFinite hb
          rw [hv] at hb'
          exact hb' rfl
      | infinity s2 => cases s2 <;> exact ⟨_, rfl⟩
      | zero s2 => cases s1 <;> exact ⟨_, rfl⟩
      | finite s2 m2 e2 h2 =>
          cases s1 <;> cases s2 <;> exact ⟨_, rfl⟩

private theorem sign_compare_swap (s1 s2 : Float.Model.UnpackedFloat.Sign) :
    compare s1 s2 = (compare s2 s1).swap := by
  cases s1 <;> cases s2 <;> rfl

private theorem compare_antisym (x y : Float.Model.UnpackedFloat) :
    x.compare y = (y.compare x).map Ordering.swap := by
  cases x with
  | notANumber => cases y <;> rfl
  | infinity s1 =>
      cases y with
      | notANumber => rfl
      | infinity s2 => exact congrArg some (sign_compare_swap s1 s2)
      | zero _ => cases s1 <;> rfl
      | finite _ _ _ _ => cases s1 <;> rfl
  | zero s1 =>
      cases y with
      | notANumber => rfl
      | infinity s2 => cases s2 <;> rfl
      | zero _ => rfl
      | finite s2 m e h => cases s2 <;> rfl
  | finite s1 m1 e1 h1 =>
      cases y with
      | notANumber => rfl
      | infinity s2 => cases s1 <;> cases s2 <;> rfl
      | zero s2 => cases s1 <;> cases s2 <;> rfl
      | finite s2 m2 e2 h2 =>
          cases s1 <;> cases s2 <;>
          simp only [Float.Model.UnpackedFloat.compare] <;>
          simp [Option.map_some, Ordering.swap_then, Int.compare_swap,
            Nat.compare_swap, Ordering.swap_swap]

private theorem lt_le_complement {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (a.lt b = true ↔ b.le a = false) := by
  obtain ⟨o, ho⟩ := compare_some_of_finite ha hb
  have hyx : b.unpack.compare a.unpack = some o.swap := by
    rw [compare_antisym, ho]; rfl
  cases o <;>
    simp [Float.Model.lt, Float.Model.le, Float.Model.UnpackedFloat.lt,
      Float.Model.UnpackedFloat.le, ho, hyx]

private theorem le_of_lt_false {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : a.lt b = false) : b.le a = true := by
  by_cases hle : b.le a = true
  · exact hle
  · have hle' : b.le a = false := by
      cases hh : b.le a
      · rfl
      · exact absurd hh hle
    have hcontra := (lt_le_complement ha hb).mpr hle'
    rw [h] at hcontra
    exact absurd hcontra (by decide)

private theorem lt_of_le_false {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h : b.le a = false) : a.lt b = true :=
  (lt_le_complement ha hb).mpr h

private theorem float_le_of_lt_false {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true)
    (h : Float.lt a b = false) : Float.le b a = true :=
  le_of_lt_false (a := a.toModel) (b := b.toModel) ha hb h

private theorem float_lt_of_le_false {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true)
    (h : Float.le b a = false) : Float.lt a b = true :=
  lt_of_le_false (a := a.toModel) (b := b.toModel) ha hb h

private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  have key : ∀ N, (∃ n ≤ N, P n) →
      ∃ n ≤ N, P n ∧ ∀ m ≤ N, P m → n ≤ m := by
    intro N
    induction N with
    | zero =>
        rintro ⟨n, hn, hP⟩
        have hn0 : n = 0 := by omega
        subst hn0
        exact ⟨0, Nat.le_refl _, hP, fun m hm _ => by omega⟩
    | succ N ih =>
        rintro ⟨n, hn, hP⟩
        by_cases hN : ∃ k ≤ N, P k
        · obtain ⟨k, hkNle, hkP, hkmin⟩ := ih hN
          refine ⟨k, by omega, hkP, ?_⟩
          intro m hm hmP
          by_cases hmN : m ≤ N
          · exact hkmin m hmN hmP
          · omega
        · have hnEq : n = N + 1 := by
            rcases Nat.lt_or_ge n (N + 1) with hlt | hge
            · have hnN : n ≤ N := by omega
              exact absurd ⟨n, hnN, hP⟩ hN
            · omega
          subst hnEq
          refine ⟨N + 1, Nat.le_refl _, hP, ?_⟩
          intro m hm hmP
          have hmN : ¬ m ≤ N := fun hm' => hN ⟨m, hm', hmP⟩
          omega
  rcases h with ⟨n, hn⟩
  obtain ⟨k, _, hkP, hkmin⟩ := key n ⟨n, Nat.le_refl n, hn⟩
  exact ⟨k, hkP, fun m hm => by
    by_cases hmle : m ≤ n
    · exact hkmin m hmle hm
    · omega⟩

private theorem exists_least_k (f : Float) :
    (∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m) →
    ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m ∧
      ∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m' := by
  intro hex
  obtain ⟨k₀, m₀, h1₀, h2₀, h3₀⟩ := hex
  have key : ∀ n, (∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m) →
      ∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m ∧
        ∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m' := by
    intro n
    induction n with
    | zero => rintro ⟨k, m, h1, h2, _⟩; exact absurd h2 (by omega)
    | succ n ih =>
      rintro ⟨k, m, h1, h2, h3⟩
      by_cases hlt : ∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m
      · obtain ⟨k', m', h1', h2', h3', hmin'⟩ := ih hlt
        exact ⟨k', m', h1', Nat.le_succ_of_le h2', h3', hmin'⟩
      · have hlt' : ∀ k m, 1 ≤ k → k ≤ n → ¬ ShortRoundTrips f k m :=
          fun k m h1 h2 h3 => hlt ⟨k, m, h1, h2, h3⟩
        have hkn : ¬ (k ≤ n) := fun hle => hlt ⟨k, m, h1, hle, h3⟩
        have hk : k = n + 1 := by omega
        subst hk
        exact ⟨n + 1, m, h1, h2, h3, fun j m' hj hjlt => hlt' j m' hj (by omega)⟩
  exact key 9 ⟨k₀, m₀, h1₀, h2₀, h3₀⟩

end private_helpers

/-- The selected integer magnitude in the short-form range is below `2^52`. -/
theorem shortIntegerSelected_lt_two_pow52 {f : Float} {m : Nat} (hfin : Float.isFinite f = true) (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true) (hsel : ShortIntegerSelected f m) : m < 2^52 := by
  have habs : Float.abs f = Float.ofNat m := hsel.1
  have hlt : Float.lt (Float.ofNat m) (1e15 : Float) = true := by
    rw [← habs]; exact hlt15
  by_cases hsmall : m < 2^52
  · exact hsmall
  · have hge : 2^52 ≤ m := by omega
    have hfalse := ofNat_lt_oneE15_false_ge hge
    rw [hfalse] at hlt
    cases hlt

/-- Integer short-form observation matches unconditionally under `FloatPrimitiveWall` in the range. -/
theorem zigShortObsFromOps_integer_matches_of_wall_range {ops : FloatPrimitiveOps} (hw : FloatPrimitiveWall ops) {f : Float} (hfin : Float.isFinite f = true) (hle9 : Float.le (1e-9 : Float) (Float.abs f) = true) (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true) {m : Nat} (hsel : ShortIntegerSelected f m) : ShortObsMatches f (zigShortObsFromOps ops f) := by
  exact zigShortObsFromOps_integer_matches_of_wall hw hfin hle9 hlt15 hsel
    (shortIntegerSelected_lt_two_pow52 hfin hlt15 hsel)

/-- Short-form observation match reduction to the named short-form predicates. -/
theorem zigShortObsFromOps_matches_of_residual {ops : FloatPrimitiveOps} (hw : FloatPrimitiveWall ops) (hscaled : FloatShortScaledFinite) (hsel : FloatShortCandidateSelection) (hcomplete : FloatShortCandidateCompleteness) (hhitconverse : FloatShortSourceHitConverse) (hint : FloatShortIntegerMatchCompleteness) (hround : FloatRoundLargeIntegralIdentity) (hbint : FloatShortOpsIntegerMatchBridge ops) (hbcand : FloatShortOpsCandidateBridge ops) : ∀ f : Float, Float.isFinite f = true → ShortObsMatches f (zigShortObsFromOps ops f) := by
  intro f hfin
  by_cases hf0 : f = 0
  · subst f
    exact (zigShortObsFromOps_zero_matches_of_wall hw).1
  by_cases hfn0 : f = (-0.0)
  · subst f
    exact (zigShortObsFromOps_zero_matches_of_wall hw).2
  have habsne : Float.abs f ≠ 0 := by
    intro h0
    rcases Zjson.Python.FloatGlue.abs_eq_zero f hfin h0 with h | h
    · exact hf0 h
    · exact hfn0 h
  by_cases hlt9 : Float.lt (Float.abs f) (1e-9 : Float) = true
  · exact zigShortObsFromOps_belowMin_matches_of_wall hw hfin habsne hlt9
  by_cases hge15 : Float.le (1e15 : Float) (Float.abs f) = true
  · exact zigShortObsFromOps_atLeastMax_matches hw hfin hge15
  have hfinAbs : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using
      Zjson.Python.FloatGlue.abs_isFinite f hfin
  have hle9 : Float.le (1e-9 : Float) (Float.abs f) = true := by
    have hf : Float.lt (Float.abs f) (1e-9 : Float) = false := by
      cases h : Float.lt (Float.abs f) (1e-9 : Float) <;> simp_all
    exact float_le_of_lt_false hfinAbs (by decide) hf
  have hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true := by
    have hf : Float.le (1e15 : Float) (Float.abs f) = false := by
      cases h : Float.le (1e15 : Float) (Float.abs f) <;> simp_all
    exact float_lt_of_le_false hfinAbs (by decide) hf
  rcases zigShortObsFromOps_range_fields hw hfin hle9 hlt15 with
    ⟨hoz, hbm, ham, hneg⟩
  by_cases hintEq : ∃ m, Float.abs f = Float.ofNat m
  · rcases exists_least_nat (P := fun m => Float.abs f = Float.ofNat m) hintEq with
      ⟨m, hmEq, hmin⟩
    have hselInt : ShortIntegerSelected f m := ⟨hmEq, hmin⟩
    exact zigShortObsFromOps_integer_matches_of_wall_range hw hfin hle9 hlt15 hselInt
  have hnof : ∀ m', Float.abs f ≠ Float.ofNat m' :=
    fun m' h => hintEq ⟨m', h⟩
  have himFalse : (zigShortObsFromOps ops f).integerMatch = false := by
    cases him : (zigShortObsFromOps ops f).integerMatch with
    | false => rfl
    | true =>
        have hbeqD1 := hbint f hfin hle9 hlt15 him
        rcases hint f hfin hle9 hlt15 hbeqD1 with ⟨m, hselm, _, _⟩
        exact absurd hselm.1 (hnof m)
  have hit_to_SR : ∀ j : Nat, 1 ≤ j → j ≤ 9 →
      ShortHit (zigShortObsFromOps ops f) j →
      ShortRoundTrips f j
        ((Float.toUInt64 (shortCandidateRounded f j)).toNat) := by
    intro j hj1 hj9 hhit
    have hfinScJ := hscaled f j hfin hle9 hlt15 hj9
    have hbcj := hbcand f j hfin hj1 hj9 hle9 hlt15 hfinScJ
    dsimp only at hbcj
    rcases hbcj with ⟨hcinj, _, hcrtj⟩
    have hinr : (Float.le (1.0 : Float) (shortCandidateRounded f j) &&
        Float.le (shortCandidateRounded f j) 9007199254740992.0) = true := by
      rw [← hcinj]
      exact hhit.1
    have hle1j : Float.le (1.0 : Float) (shortCandidateRounded f j) = true := by
      cases h : Float.le (1.0 : Float) (shortCandidateRounded f j) with
      | true => rfl
      | false =>
          have hfalse : False := by simpa [h] using hinr
          exact hfalse.elim
    have hlemaxj :
        Float.le (shortCandidateRounded f j) 9007199254740992.0 = true := by
      cases h : Float.le (shortCandidateRounded f j) 9007199254740992.0 with
      | true => rfl
      | false =>
          have hfalse : False := by simpa [h] using hinr
          exact hfalse.elim
    have hbeqj :
        Float.beq
          (Float.div
            (UInt64.toFloat
              (Float.toUInt64 (shortCandidateRounded f j)))
            (zigPow10F64 j))
          (Float.abs f) = true := by
      rw [← hcrtj]
      exact hhit.2
    exact hhitconverse f j hfin hj1 hj9 hle9 hlt15 hfinScJ hle1j hlemaxj hbeqj
  by_cases hex : ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m
  · rcases exists_least_k f hex with ⟨k, m, hk1, hk9, hSR, hprev⟩
    have hok := hcomplete f k hfin hk1 hk9 hle9 hlt15 ⟨m, hSR⟩
    have hSRm : ShortRoundTrips f k (shortCandidateM f k) := by
      rcases hok with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h3, h4, h5⟩
    have hselk : ShortSelected f k (shortCandidateM f k) :=
      ⟨hk1, hk9, hSRm, Or.inl ⟨hok, rfl⟩⟩
    have hselfields := hsel f k hfin hk1 hk9 hle9 hlt15 hok
    dsimp only at hselfields
    rcases hselfields with ⟨hle1, hlemax, htoU, hbeq⟩
    have hfinScaled := hscaled f k hfin hle9 hlt15 hk9
    have hbcf := hbcand f k hfin hk1 hk9 hle9 hlt15 hfinScaled
    dsimp only at hbcf
    rcases hbcf with ⟨hcin, hcm, hcrt⟩
    have hinTrue : ((zigShortObsFromOps ops f).candidate k).inRange = true := by
      rw [hcin]
      simp [hle1, hlemax]
    have hrtTrue : ((zigShortObsFromOps ops f).candidate k).roundTrips = true := by
      rw [hcrt]
      exact hbeq
    have hprevc : ∀ j, 1 ≤ j → j < k →
        ¬ ShortHit (zigShortObsFromOps ops f) j := by
      intro j hj1 hjlt hhit
      have hj9 : j ≤ 9 := by omega
      exact hprev j ((Float.toUInt64 (shortCandidateRounded f j)).toNat)
        hj1 hjlt (hit_to_SR j hj1 hj9 hhit)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    refine ⟨k, shortCandidateM f k, hfin, hle9, hlt15, hnof, hk1, hk9,
      hselk, hprev, hoz, hbm, ham, himFalse, hneg, hinTrue, hrtTrue, hcm,
      hprevc⟩
  · have hnosr : ∀ k m, 1 ≤ k → k ≤ 9 → ¬ ShortRoundTrips f k m := by
      intro k m hk1 hk9 hSR
      exact hex ⟨k, m, hk1, hk9, hSR⟩
    have hnoHit : ∀ j, 1 ≤ j → j ≤ 9 →
        ¬ ShortHit (zigShortObsFromOps ops f) j := by
      intro j hj1 hj9 hhit
      exact hnosr j ((Float.toUInt64 (shortCandidateRounded f j)).toNat)
        hj1 hj9 (hit_to_SR j hj1 hj9 hhit)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    exact ⟨hfin, hle9, hlt15, hnof, hnosr, hoz, hbm, ham, himFalse, hnoHit⟩

/-- Short-form policy reduction to the named short-form predicates. -/
theorem zigShortFormBytes_policy_of_residual {ops : FloatPrimitiveOps} (hw : FloatPrimitiveWall ops) (hscaled : FloatShortScaledFinite) (hsel : FloatShortCandidateSelection) (hcomplete : FloatShortCandidateCompleteness) (hhitconverse : FloatShortSourceHitConverse) (hint : FloatShortIntegerMatchCompleteness) (hround : FloatRoundLargeIntegralIdentity) (hbint : FloatShortOpsIntegerMatchBridge ops) (hbcand : FloatShortOpsCandidateBridge ops) : ShortFormPolicy (zigShortFormBytes ops) := by
  apply zigShortFormBytes_policy_of_obs
  intro f hfin
  exact zigShortObsFromOps_matches_of_residual hw hscaled hsel hcomplete
    hhitconverse hint hround hbint hbcand f hfin

private theorem abs_one_eq_ofNat_one :
    Float.abs (1.0 : Float) = Float.ofNat 1 := by decide

private theorem shortIntegerSelected_one :
    ShortIntegerSelected (1.0 : Float) 1 := by
  constructor
  · exact abs_one_eq_ofNat_one
  · intro m' hm'
    by_cases hm0 : m' = 0
    · subst m'
      have h0 : Float.ofNat 0 = (0 : Float) := by decide
      rw [h0] at hm'
      have habs : Float.abs (1.0 : Float) = (1.0 : Float) := by decide
      rw [habs] at hm'
      have hne : (1.0 : Float) ≠ (0 : Float) := by decide
      exact (hne hm').elim
    · omega

/-- Non-vacuity witness: integer observation at `1.0` over `leanFloatOps`. -/
theorem witness_zigShortObsFromOps_integer_range : ShortIntegerSelected (1.0 : Float) 1 ∧ ShortObsMatches (1.0 : Float) (zigShortObsFromOps leanFloatOps (1.0 : Float)) := by
  refine ⟨shortIntegerSelected_one, ?_⟩
  exact zigShortObsFromOps_integer_matches_of_wall_range leanFloatOps_wall
    (by decide) (by decide) (by decide) shortIntegerSelected_one

private theorem zigPow10F64_one_eq : zigPow10F64 1 = (10.0 : Float) := by
  rw [zigPow10F64_eq_shortPow10F64_of_le9 1 (by decide)]
  decide

/-- Non-vacuity witness: scaled candidate finiteness at `1.5`, `k = 1`. -/
theorem witness_floatShortScaledFinite : Float.isFinite (Float.mul (Float.abs (1.5 : Float)) (zigPow10F64 1)) = true := by
  rw [zigPow10F64_one_eq]
  decide

/-- Non-vacuity witness: integer-match completeness clause at `1.0`. -/
theorem witness_floatShortIntegerMatchCompleteness : Float.isFinite (1.0 : Float) = true ∧ Float.le (1e-9 : Float) (Float.abs (1.0 : Float)) = true ∧ Float.lt (Float.abs (1.0 : Float)) (1e15 : Float) = true ∧ Float.beq (shortRoundToInteger (Float.abs (1.0 : Float))) (Float.abs (1.0 : Float)) = true ∧ ∃ m : Nat, ShortIntegerSelected (1.0 : Float) m ∧ m < 2^52 ∧ (Float.toUInt64 (Float.abs (1.0 : Float))).toNat = m := by
  have hto : (Float.toUInt64 (Float.abs (1.0 : Float))).toNat = 1 := by
    rw [abs_one_eq_ofNat_one, float_toUInt64_ofNat 1 (by decide)]
    decide
  refine ⟨by decide, by decide, by decide, by decide, 1, shortIntegerSelected_one,
    by decide, hto⟩

private theorem shortCandidateRounded_onehalf_one :
    shortCandidateRounded (1.5 : Float) 1 = (15.0 : Float) := by decide

private theorem shortCandidateM_onehalf_one :
    shortCandidateM (1.5 : Float) 1 = 15 := by
  unfold shortCandidateM
  rw [shortCandidateRounded_onehalf_one]
  decide

private theorem decimalModel_shortForm_15_1 :
    DecimalModel (shortFormBytes false 15 1) (Float.abs (1.5 : Float)) := by
  unfold DecimalModel
  rw [show parseDecimal? (shortFormBytes false 15 1) =
      some (false, 15, -(1 : Int)) from by decide]
  show (Float.ofModel (Float.Model.ofScientific 15 (-(1 : Int)))).toModel =
    (Float.abs (1.5 : Float)).toModel
  decide

private theorem shortCandidateOk_onehalf_one :
    ShortCandidateOk (1.5 : Float) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · change Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0 = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · rw [shortCandidateM_onehalf_one]; decide
  · rw [shortCandidateM_onehalf_one]; decide
  · rw [shortCandidateM_onehalf_one]
    exact decimalModel_shortForm_15_1

/-- Non-vacuity witness: candidate-ok branch clause at `f = 1.5`, `k = 1`, `m = 15`. -/
theorem witness_floatShortCandidateSelection : ShortCandidateOk (1.5 : Float) 1 ∧ (Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) = true ∧ Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0 = true ∧ (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1)).toNat = 15 ∧ Float.beq (Float.div (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1))) (zigPow10F64 1)) (Float.abs (1.5 : Float)) = true) := by
  refine ⟨shortCandidateOk_onehalf_one, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · change Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0 = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · rw [shortCandidateRounded_onehalf_one]
    decide
  · rw [shortCandidateRounded_onehalf_one, zigPow10F64_one_eq]
    decide

private theorem shortRoundTrips_onehalf_one :
    ShortRoundTrips (1.5 : Float) 1 15 :=
  ⟨by decide, by decide, decimalModel_shortForm_15_1⟩

/-- Non-vacuity witness: candidate-ok completeness clause at `1.5`, `k = 1`. -/
theorem witness_floatShortCandidateCompleteness : ShortCandidateOk (1.5 : Float) 1 ∧ (∃ m : Nat, ShortRoundTrips (1.5 : Float) 1 m) := by
  exact ⟨shortCandidateOk_onehalf_one, 15, shortRoundTrips_onehalf_one⟩

/-- Non-vacuity witness: source candidate-hit converse clause at `1.5`, `k = 1`. -/
theorem witness_floatShortSourceHitConverse : Float.isFinite (1.5 : Float) = true ∧ Float.le (1e-9 : Float) (Float.abs (1.5 : Float)) = true ∧ Float.lt (Float.abs (1.5 : Float)) (1e15 : Float) = true ∧ Float.isFinite (Float.mul (Float.abs (1.5 : Float)) (zigPow10F64 1)) = true ∧ Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) = true ∧ Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0 = true ∧ Float.beq (Float.div (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1))) (zigPow10F64 1)) (Float.abs (1.5 : Float)) = true ∧ ShortRoundTrips (1.5 : Float) 1 ((Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1)).toNat) := by
  have hto : (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1)).toNat = 15 := by
    rw [shortCandidateRounded_onehalf_one]; decide
  refine ⟨by decide, by decide, by decide, witness_floatShortScaledFinite, ?_, ?_, ?_, ?_⟩
  · change Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · change Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0 = true
    rw [shortCandidateRounded_onehalf_one]; decide
  · rw [shortCandidateRounded_onehalf_one, zigPow10F64_one_eq]
    decide
  · rw [hto]
    exact shortRoundTrips_onehalf_one

/-- Non-vacuity witness: ops integer-match bridge clause at `1.0`. -/
theorem witness_floatShortOpsIntegerMatchBridge : Float.isFinite (1.0 : Float) = true ∧ Float.le (1e-9 : Float) (Float.abs (1.0 : Float)) = true ∧ Float.lt (Float.abs (1.0 : Float)) (1e15 : Float) = true ∧ (zigShortObsFromOps leanFloatOps (1.0 : Float)).integerMatch = true ∧ Float.beq (shortRoundToInteger (Float.abs (1.0 : Float))) (Float.abs (1.0 : Float)) = true := by
  have hround : zigRoundToIntegerFromOps leanFloatOps
      (Float.abs (1.0 : Float)) = (1.0 : Float) := by
    rw [abs_one_eq_ofNat_one, zigRoundToIntegerFromOps_lean_ofNat 1 (by decide)]
    decide
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  show Float.beq (zigRoundToIntegerFromOps leanFloatOps
      (Float.abs (1.0 : Float))) (Float.abs (1.0 : Float)) = true
  rw [hround]
  decide

theorem witness_floatShortOpsCandidateBridge : Float.isFinite (1.5 : Float) = true ∧ Float.le (1e-9 : Float) (Float.abs (1.5 : Float)) = true ∧ Float.lt (Float.abs (1.5 : Float)) (1e15 : Float) = true ∧ Float.isFinite (Float.mul (Float.abs (1.5 : Float)) (zigPow10F64 1)) = true ∧ ((zigShortObsFromOps leanFloatOps (1.5 : Float)).candidate 1).inRange = (Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) && Float.le (shortCandidateRounded (1.5 : Float) 1) 9007199254740992.0) ∧ ((zigShortObsFromOps leanFloatOps (1.5 : Float)).candidate 1).m = shortCandidateM (1.5 : Float) 1 ∧ ((zigShortObsFromOps leanFloatOps (1.5 : Float)).candidate 1).roundTrips = Float.beq (Float.div (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1))) (zigPow10F64 1)) (Float.abs (1.5 : Float)) := by
  have hround : zigRoundToIntegerFromOps leanFloatOps
      (Float.mul (Float.abs (1.5 : Float)) (zigPow10F64 1)) =
      (15.0 : Float) := by
    rw [zigPow10F64_one_eq]
    have hmul : Float.mul (Float.abs (1.5 : Float)) (10.0 : Float) =
        Float.ofNat 15 := by decide
    rw [hmul, zigRoundToIntegerFromOps_lean_ofNat 15 (by decide)]
    decide
  refine ⟨by decide, by decide, by decide, witness_floatShortScaledFinite,
    ?_, ?_, ?_⟩
  · change (zigCandidateObsFromOps leanFloatOps (1.5 : Float) 1).inRange =
      (Float.le (1.0 : Float) (shortCandidateRounded (1.5 : Float) 1) &&
        Float.le (shortCandidateRounded (1.5 : Float) 1)
          9007199254740992.0)
    unfold zigCandidateObsFromOps
    dsimp only
    simp only [leanFloatOps] at hround ⊢
    rw [hround, shortCandidateRounded_onehalf_one]
  · change (zigCandidateObsFromOps leanFloatOps (1.5 : Float) 1).m =
      shortCandidateM (1.5 : Float) 1
    unfold zigCandidateObsFromOps shortCandidateM
    dsimp only
    simp only [leanFloatOps] at hround ⊢
    rw [hround, shortCandidateRounded_onehalf_one]
  · change (zigCandidateObsFromOps leanFloatOps (1.5 : Float) 1).roundTrips =
      Float.beq
        (Float.div
          (UInt64.toFloat
            (Float.toUInt64 (shortCandidateRounded (1.5 : Float) 1)))
          (zigPow10F64 1))
        (Float.abs (1.5 : Float))
    unfold zigCandidateObsFromOps
    dsimp only
    simp only [leanFloatOps] at hround ⊢
    rw [hround, shortCandidateRounded_onehalf_one]

#print axioms shortIntegerSelected_lt_two_pow52
#print axioms zigShortObsFromOps_integer_matches_of_wall_range
#print axioms zigShortObsFromOps_matches_of_residual
#print axioms zigShortFormBytes_policy_of_residual
#print axioms witness_zigShortObsFromOps_integer_range
#print axioms witness_floatShortScaledFinite
#print axioms witness_floatShortIntegerMatchCompleteness
#print axioms witness_floatShortCandidateSelection
#print axioms witness_floatShortCandidateCompleteness
#print axioms witness_floatShortSourceHitConverse
#print axioms witness_floatShortOpsIntegerMatchBridge
#print axioms witness_floatShortOpsCandidateBridge

/-! ## Short-form closure theorems -/

open Float.Model Float.Model.UnpackedFloat
open LeanLLVM.JSON
open ByteString

private theorem unpack_oneE9 :
    (1e-9 : Float).toModel.unpack =
      .finite .positive 4835703278458517 (-82) (by decide) := by
  have hbit : (1e-9 : Float) = Float.ofBits zigF64MinAbsBits :=
    zigF64LiteralDenotation_proved.minAbs
  rw [hbit, unpack_float_ofBits]
  unfold UnpackedFloat.unpack
  have h1 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MinAbsBits) = (-1#11)) := by decide
  have h2 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MinAbsBits) = (0#11)) := by decide
  rw [ite_eq_right h1, ite_eq_right h2]
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64)
      (UInt64.toBitVec zigF64MinAbsBits)) = Sign.positive := by decide
  have hmant : (1#1 ++ unpackMantissa (spec := Format.binary64)
      (UInt64.toBitVec zigF64MinAbsBits)).toNat =
      4835703278458517 := by decide
  have hexp : (↑(unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec zigF64MinAbsBits)).toNat : Int) -
      (↑Format.binary64.exponentBias +
        ↑Format.binary64.mantissaBitsWithoutImplicit) = -82 := by decide
  simp only [hsign, hmant, hexp]

private theorem abs_unpack_zero_or_finite_positive {f : Float}
    (hfin : Float.isFinite f = true) :
    (Float.abs f).toModel.unpack = .zero .positive ∨
      ∃ (m : Nat) (e : Int) (hm : 0 < m),
        (Float.abs f).toModel.unpack = .finite .positive m e hm := by
  have huabs_eq : (Float.abs f).toModel.unpack = f.toModel.unpack.abs := by
    change (Float.Model.abs f.toModel).unpack = f.toModel.unpack.abs
    exact Zjson.Python.FloatGlue.model_abs_unpack f.toModel
  rw [huabs_eq]
  have hf' : f.toModel.unpack.isFinite = true := hfin
  cases h : f.toModel.unpack with
  | notANumber =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | infinity s =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | zero s => cases s <;> simp [UnpackedFloat.abs]
  | finite s m e hm => cases s <;> exact Or.inr ⟨m, e, hm, rfl⟩

private theorem float_abs_isFinite {f : Float} (hfin : Float.isFinite f = true) :
    Float.isFinite (Float.abs f) = true := by
  simpa [Float.isFinite] using Zjson.Python.FloatGlue.abs_isFinite f hfin

private theorem unpack_beq_self_of_ne_nan {u : UnpackedFloat}
    (hu : u ≠ .notANumber) : u.beq u = true := by
  cases u with
  | notANumber => exact absurd rfl hu
  | infinity s =>
      cases s <;> decide
  | zero s => simp [UnpackedFloat.beq, UnpackedFloat.compare]
  | finite s m e hm =>
      cases s <;> simp [UnpackedFloat.beq, UnpackedFloat.compare]

private theorem float_beq_true_of_model_eq_of_finite {a b : Float}
    (h : a.toModel = b.toModel) (hb : Float.isFinite b = true) :
    Float.beq a b = true := by
  change a.toModel.unpack.beq b.toModel.unpack = true
  rw [h]
  have hb' : b.toModel.unpack ≠ .notANumber :=
    unpack_ne_nan_of_isFinite (show b.toModel.isFinite = true from hb)
  exact unpack_beq_self_of_ne_nan hb'

private theorem float_abs_lt_shift_of_lt_oneE15 {f : Float}
    (hfin : Float.isFinite f = true)
    (hlt : Float.lt (Float.abs f) (1e15 : Float) = true) :
    Float.lt (Float.abs f) (4503599627370496.0 : Float) = true := by
  have huabs_eq : (Float.abs f).toModel.unpack = f.toModel.unpack.abs := by
    change (Float.Model.abs f.toModel).unpack = f.toModel.unpack.abs
    exact Zjson.Python.FloatGlue.model_abs_unpack f.toModel
  have hshape : (Float.abs f).toModel.unpack = .zero .positive ∨
      ∃ (m : Nat) (e : Int) (hm : 0 < m),
        (Float.abs f).toModel.unpack = .finite .positive m e hm := by
    rw [huabs_eq]
    have hf' : f.toModel.unpack.isFinite = true := hfin
    cases h : f.toModel.unpack with
    | notANumber =>
        rw [h] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | infinity s =>
        rw [h] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | zero s => cases s <;> simp [UnpackedFloat.abs]
    | finite s m e hm => cases s <;> exact Or.inr ⟨m, e, hm, rfl⟩
  cases hshape with
  | inl hz =>
      unfold Float.lt
      change Float.Model.lt (Float.abs f).toModel (4503599627370496.0 : Float).toModel = true
      unfold Float.Model.lt UnpackedFloat.lt
      rw [hz, shift_literal_unpack]
      rfl
  | inr h =>
      rcases h with ⟨m, e, hm, hu⟩
      have hcmp : (compare e (-3)).then
          (compare m 8000000000000000) = Ordering.lt := by
        have h := hlt
        unfold Float.lt at h
        change Float.Model.lt (Float.abs f).toModel
          (1e15 : Float).toModel = true at h
        unfold Float.Model.lt at h
        rw [hu, unpack_oneE15] at h
        simp only [UnpackedFloat.lt, UnpackedFloat.compare] at h
        simpa using h
      have he : e ≤ -3 := by
        cases hc : compare e (-3) with
        | lt => exact Int.le_of_lt (Int.compare_eq_lt.mp hc)
        | eq => exact Int.le_of_eq (Int.compare_eq_eq.mp hc)
        | gt =>
            rw [hc] at hcmp
            simp at hcmp
      have he0 : e < 0 := by omega
      unfold Float.lt
      change Float.Model.lt (Float.abs f).toModel (4503599627370496.0 : Float).toModel = true
      unfold Float.Model.lt UnpackedFloat.lt
      rw [hu, shift_literal_unpack]
      have hc0 : compare e 0 = Ordering.lt := Int.compare_eq_lt.mpr he0
      simp [UnpackedFloat.compare, hc0]

private theorem pow10_unpack_of_le9 (k : Nat) (hk : k ≤ 9) :
    ∃ (m : Nat) (e : Int) (hm : 0 < m),
      (zigPow10F64 k).toModel.unpack = .finite .positive m e hm ∧
      m.log2 = 52 ∧ -52 ≤ e ∧ e ≤ -23 ∧ m < 2^53 := by
  have hpowModel : (zigPow10F64 k).toModel = Float.Model.ofNat (10^k) := by
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hpowLe : 10^k ≤ 10^9 := Nat.pow_le_pow_right (by decide) hk
  have hpowLt53 : 10^k < 2^53 := by
    have h9 : 10^9 < 2^53 := by decide
    omega
  have hpowLt30 : 10^k < 2^30 := by
    have h9 : 10^9 < 2^30 := by decide
    omega
  have hpowPos : 0 < 10^k := Nat.pow_pos (by decide)
  have huNat : (zigPow10F64 k).toModel.unpack =
      UnpackedFloat.ofNat Format.binary64 (10^k) := by
    rw [hpowModel]
    exact model_ofNat_unpack (10^k) hpowLt53
  obtain ⟨hpos, hform⟩ :=
    Zjson.Python.FloatGlue.ofNat_unpacked_formula (10^k) hpowPos hpowLt53
  have hunp : (zigPow10F64 k).toModel.unpack =
      .finite .positive (10^k <<< (52 - (10^k).log2))
        (((10^k).log2 : Int) - 52) hpos := by
    rw [huNat, hform]
  refine ⟨10^k <<< (52 - (10^k).log2), ((10^k).log2 : Int) - 52,
    hpos, hunp, ?_, ?_, ?_, ?_⟩
  · exact Zjson.Python.FloatGlue.log2_shiftLeft_52 hpowPos hpowLt53
  · have hlog0 : 0 ≤ (10^k).log2 := Nat.zero_le _
    omega
  · have hlog29 : (10^k).log2 < 30 :=
      (Nat.log2_lt (n := 10^k) (Nat.ne_of_gt hpowPos)).mpr hpowLt30
    omega
  · have hlog : (10^k <<< (52 - (10^k).log2)).log2 = 52 :=
      Zjson.Python.FloatGlue.log2_shiftLeft_52 hpowPos hpowLt53
    have hne : 10^k <<< (52 - (10^k).log2) ≠ 0 :=
      Nat.ne_of_gt (Nat.shiftLeft_pos_iff.mpr hpowPos)
    have hbounds := (Nat.log2_eq_iff hne).mp hlog
    have hpow : 2^(52+1) = 2^53 := by decide
    rw [hpow] at hbounds
    exact hbounds.2

private theorem abs_unpack_finite_positive_bounds {f : Float}
    (hfin : Float.isFinite f = true)
    (hle9 : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hlt15 : Float.lt (Float.abs f) (1e15 : Float) = true) :
    ∃ (m : Nat) (e : Int) (hm : 0 < m),
      (Float.abs f).toModel.unpack = .finite .positive m e hm ∧
      m.log2 = 52 ∧ -82 ≤ e ∧ e ≤ -3 := by
  rcases abs_unpack_zero_or_finite_positive hfin with hz | ⟨m, e, hm, hu⟩
  · exfalso
    have h := hle9
    unfold Float.le at h
    change Float.Model.le (1e-9 : Float).toModel (Float.abs f).toModel = true at h
    unfold Float.Model.le Float.Model.UnpackedFloat.le at h
    rw [unpack_oneE9, hz] at h
    simp [Float.Model.UnpackedFloat.compare] at h
  · have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
        (.finite .positive m e hm) := by
      have hc := Zjson.Python.FloatGlue.canonical_unpack
        (Float.abs f).toModel.toBits.toBitVec
      change Zjson.Python.FloatGlue.CanonicalBinary64
        (Float.abs f).toModel.unpack at hc
      rw [hu] at hc
      exact hc
    have hcmp_le : ((compare (-82) e).then
        (compare 4835703278458517 m)).isLE = true := by
      have h := hle9
      unfold Float.le at h
      change Float.Model.le (1e-9 : Float).toModel (Float.abs f).toModel = true at h
      unfold Float.Model.le Float.Model.UnpackedFloat.le at h
      rw [unpack_oneE9, hu] at h
      simpa [Float.Model.UnpackedFloat.compare] using h
    have he_ge : -82 ≤ e := by
      apply Decidable.by_contra
      intro hlt
      have hlt' : e < -82 := by omega
      have hc : compare (-82) e = Ordering.gt :=
        Int.compare_eq_gt.mpr hlt'
      rw [hc] at hcmp_le
      simp [Ordering.then] at hcmp_le
    have hcmp_lt : ((compare e (-3)).then
        (compare m 8000000000000000)) = Ordering.lt := by
      have h := hlt15
      unfold Float.lt at h
      change Float.Model.lt (Float.abs f).toModel
        (1e15 : Float).toModel = true at h
      unfold Float.Model.lt at h
      rw [hu, unpack_oneE15] at h
      simp only [Float.Model.UnpackedFloat.lt,
        Float.Model.UnpackedFloat.compare] at h
      simpa using h
    have he_le : e ≤ -3 := by
      cases hc : compare e (-3) with
      | lt => exact Int.le_of_lt (Int.compare_eq_lt.mp hc)
      | eq => exact Int.le_of_eq (Int.compare_eq_eq.mp hc)
      | gt =>
          rw [hc] at hcmp_lt
          simp [Ordering.then] at hcmp_lt
    rcases hcanon with ⟨hlog, _, _⟩ | ⟨_, heq⟩
    · exact ⟨m, e, hm, hu, hlog, he_ge, he_le⟩
    · exfalso
      omega

theorem floatShortScaledFinite_proved :
    FloatShortScaledFinite := by
  unfold FloatShortScaledFinite
  intro f k hfin hle9 hlt15 hk9
  obtain ⟨m1, e1, h1, hu1, hlog1, he1lo, he1hi⟩ :=
    abs_unpack_finite_positive_bounds hfin hle9 hlt15
  obtain ⟨m2, e2, h2, hu2, hlog2, he2lo, he2hi, hm2lt⟩ :=
    pow10_unpack_of_le9 k hk9
  let n := m1 * m2
  let e := e1 + e2
  have hm1lt : m1 < 2^53 := by
    have hne : m1 ≠ 0 := Nat.ne_of_gt h1
    have hb := (Nat.log2_eq_iff hne).mp hlog1
    have hpow : 2^(52+1) = 2^53 := by decide
    rw [hpow] at hb
    exact hb.2
  have hnpos : 0 < n := Nat.mul_pos h1 h2
  have hLlo : 52 ≤ n.log2 := by
    apply (Nat.le_log2 (Nat.ne_of_gt hnpos)).mpr
    have hm1ge1 : 1 ≤ m1 := Nat.succ_le_of_lt h1
    have hm2ge : 2^52 ≤ m2 :=
      ((Nat.log2_eq_iff (Nat.ne_of_gt h2)).mp hlog2).1
    simpa [n] using Nat.mul_le_mul hm1ge1 hm2ge
  have hLhi : n.log2 ≤ 105 := by
    apply Decidable.by_contra
    intro hgt
    have hge : 106 ≤ n.log2 := by omega
    have hpowle := (Nat.le_log2 (Nat.ne_of_gt hnpos)).mp hge
    have hprodlt : n < 2^106 := by
      calc n = m1 * m2 := rfl
        _ < 2^53 * m2 := Nat.mul_lt_mul_of_pos_right hm1lt h2
        _ ≤ 2^53 * 2^53 := Nat.mul_le_mul_left _ (Nat.le_of_lt hm2lt)
        _ = 2^106 := by rw [← Nat.pow_add]
    exact (Nat.not_le.mpr hprodlt) hpowle
  have he_lo : (-134 : Int) ≤ e := by dsimp [e]; omega
  have he_hi : e ≤ -26 := by dsimp [e]; omega
  have hb : Format.binary64.mantissaBits = 53 := by decide
  have hmin : Format.binary64.minExponent = -1074 := by decide
  let T : Int := Format.targetExponent Format.binary64
    (Float.Model.totalExponent n e)
  have hTdef : Format.targetExponent Format.binary64
      (Float.Model.totalExponent n e) = T := rfl
  have hTval : T = max (((n.log2 : Int) + 1 + e) - 53) (-1074) := by
    dsimp [T]
    unfold Format.targetExponent Float.Model.totalExponent
    rw [hb, hmin]
    simp
  have hTle : T ≤ 27 := by
    rw [hTval]
    have hLhiI : (n.log2 : Int) ≤ 105 := by exact_mod_cast hLhi
    have h1 : ((n.log2 : Int) + 1 + e) - 53 ≤ 27 := by omega
    have h2 : (-1074 : Int) ≤ 27 := by decide
    exact Int.max_le.mpr ⟨h1, h2⟩
  have hTlo : (-1074 : Int) ≤ T := by
    rw [hTval]
    exact Int.le_max_right _ _
  have hTgt : (-1074 : Int) < T := by
    rw [hTval]
    have hLloI : (52 : Int) ≤ (n.log2 : Int) := by exact_mod_cast hLlo
    have h1 : (-1074 : Int) < ((n.log2 : Int) + 1 + e) - 53 := by omega
    exact Int.lt_of_lt_of_le h1 (Int.le_max_left _ _)
  have heT : e ≤ T := by
    rw [hTval]
    have hLloI : (52 : Int) ≤ (n.log2 : Int) := by exact_mod_cast hLlo
    have hterm : e ≤ ((n.log2 : Int) + 1 + e) - 53 := by omega
    exact Int.le_trans hterm (Int.le_max_left _ _)
  rcases rwa_shape_gt .positive n hnpos e T hTdef heT hTgt with
    ⟨M, E, hM, hroundEq, hlogM, hE⟩
  have hEle : E ≤ 971 := by
    rcases hE with hEeq | ⟨hEeq, _⟩ <;> omega
  have hEge : (-1074 : Int) ≤ E := by
    rcases hE with hEeq | ⟨hEeq, _⟩ <;> omega
  have hEcanon : Zjson.Python.FloatGlue.CanonicalBinary64
      (.finite .positive M E hM) := by
    left
    exact ⟨hlogM, hEge, hEle⟩
  have hpack : (Float.Model.pack (.finite .positive M E hM)).unpack.isFinite = true := by
    rw [Zjson.Python.FloatGlue.model_unpack_pack_apply,
      Zjson.Python.FloatGlue.unpack_pack_of_canonical hEcanon]
    rfl
  have hpackRound : (Float.Model.pack
      (UnpackedFloat.roundWithAccuracy Format.binary64 .positive n e
        Accuracy.exact)).unpack.isFinite = true := by
    rw [hroundEq]
    exact hpack
  show (Float.mul (Float.abs f) (zigPow10F64 k)).toModel.unpack.isFinite = true
  change (Float.Model.mul (Float.abs f).toModel
    (zigPow10F64 k).toModel).unpack.isFinite = true
  unfold Float.Model.mul
  rw [hu1, hu2]
  unfold UnpackedFloat.mul
  change (Float.Model.pack
    (UnpackedFloat.roundWithAccuracy Format.binary64 .positive (m1 * m2)
      (e1 + e2) Accuracy.exact)).unpack.isFinite = true
  dsimp only [n, e] at hpackRound
  exact hpackRound

theorem floatShortCandidateSelection_proved :
    FloatShortCandidateSelection := by
  unfold FloatShortCandidateSelection
  intro f k hfin hk1 hk9 hle9 hlt15 hok
  dsimp only
  unfold ShortCandidateOk at hok
  dsimp only at hok
  rcases hok with ⟨hle1, hlemax, hm1, hmmax, hdm⟩
  have hfinAbs : Float.isFinite (Float.abs f) = true := float_abs_isFinite hfin
  refine ⟨hle1, hlemax, rfl, ?_⟩
  have hparse := Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormBytes
    false (shortCandidateM f k) k
  have hmodel :
      (Float.ofModel
        (Float.Model.ofScientific (shortCandidateM f k) (-(k : Int)))).toModel =
      (Float.abs f).toModel := by
    unfold DecimalModel at hdm
    rw [hparse] at hdm
    simpa using hdm
  have hn : UInt64.ofNat (shortCandidateM f k) =
      Float.toUInt64 (shortCandidateRounded f k) := by
    dsimp [shortCandidateM]
    exact UInt64.ofNat_toNat
  have hdiv :
      Float.div
        (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k) =
      Float.ofModel
        (Float.Model.ofScientific (shortCandidateM f k) (-(k : Int))) := by
    rw [← hn]
    change Float.div ((shortCandidateM f k).toUInt64).toFloat (zigPow10F64 k) = _
    exact floatDivPow10OfScientificIdentity_proved (shortCandidateM f k) k
      hm1 (by simpa using hmmax) hk1 hk9
  have hdivmodel :
      (Float.div
        (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k)).toModel = (Float.abs f).toModel := by
    rw [hdiv]
    exact hmodel
  exact float_beq_true_of_model_eq_of_finite hdivmodel hfinAbs

private abbrev counterY : Float := Float.ofBits 0x42c131e28535466c

private theorem counterexample_shortRoundTrips :
    ShortRoundTrips counterY 2 3781190290087684 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold DecimalModel
  rw [Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormBytes]
  show (Float.ofModel
    (Float.Model.ofScientific 3781190290087684 (-(2 : Int)))).toModel =
    (Float.abs counterY).toModel
  decide

private theorem counterexample_shortCandidateRounded :
    shortCandidateRounded counterY 2 =
      Float.ofBits 0x432addf1f0233e0a := by
  decide

private theorem counterexample_shortCandidateM :
    shortCandidateM counterY 2 = 3781190290087685 := by
  unfold shortCandidateM
  rw [counterexample_shortCandidateRounded]
  decide

private theorem counterexample_not_shortCandidateOk :
    ¬ ShortCandidateOk counterY 2 := by
  intro hok
  unfold ShortCandidateOk at hok
  dsimp only at hok
  rcases hok with ⟨_, _, _, _, hdm⟩
  rw [counterexample_shortCandidateM] at hdm
  have hmodel :
      (Float.ofModel
        (Float.Model.ofScientific 3781190290087685 (-(2 : Int)))).toModel =
      (Float.abs counterY).toModel := by
    unfold DecimalModel at hdm
    rw [Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormBytes] at hdm
    simpa using hdm
  have hbad : ¬ ((Float.ofModel
      (Float.Model.ofScientific 3781190290087685 (-(2 : Int)))).toModel =
      (Float.abs counterY).toModel) := by decide
  exact hbad hmodel

private theorem counterexample_abs_y_ne_ofNat (m' : Nat) :
    Float.abs counterY ≠ Float.ofNat m' := by
  intro hm'
  have hlt15 : Float.lt (Float.abs counterY) (1e15 : Float) = true := by decide
  by_cases hm'lt : m' < 2^52
  · have hto := congrArg (fun x : Float => (Float.toUInt64 x).toNat) hm'
    have hL : (Float.toUInt64 (Float.abs counterY)).toNat =
        37811902900876 := by decide
    rw [hL, float_toUInt64_ofNat m' (by omega)] at hto
    rw [UInt64.toNat_ofNat_of_lt' (n := m') (by
      show m' < UInt64.size
      rw [show UInt64.size = 2^64 from rfl]
      omega)] at hto
    have hmEq : m' = 37811902900876 := by omega
    subst hmEq
    have hneq : Float.abs counterY ≠ Float.ofNat 37811902900876 := by
      decide
    exact hneq hm'
  · have hm'ge : 2^52 ≤ m' := by omega
    have hfalse := ofNat_lt_oneE15_false_ge hm'ge
    rw [← hm'] at hfalse
    rw [hfalse] at hlt15
    cases hlt15

theorem not_floatShortCandidateCompleteness :
    ¬ FloatShortCandidateCompleteness := by
  intro hcomp
  unfold FloatShortCandidateCompleteness at hcomp
  have hfin : Float.isFinite counterY = true := by decide
  have hle9 : Float.le (1e-9 : Float) (Float.abs counterY) = true := by decide
  have hlt15 : Float.lt (Float.abs counterY) (1e15 : Float) = true := by decide
  have hok := hcomp counterY 2 hfin (by decide) (by decide) hle9 hlt15
    ⟨3781190290087684, counterexample_shortRoundTrips⟩
  exact counterexample_not_shortCandidateOk hok

theorem zigRoundToIntegerFromOps_eq_lean_of_operationLowering
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    (value : Float) (hfin : Float.isFinite value = true) :
    zigRoundToIntegerFromOps ops value =
      zigRoundToIntegerFromOps leanFloatOps value := by
  unfold zigRoundToIntegerFromOps leanFloatOps
  simp only [hx3.lt_eq, hx3.add_eq, hx3.sub_eq, hx3.beq_eq]
  cases h : Float.lt value 4503599627370496.0 with
  | true => simp [h]
  | false =>
      simp [h, hx3.round_large_integral value hfin h]

private theorem zigCandidateObsFromOps_eq_lean_of_operationLowering
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    (f : Float) (k : Nat)
    (hfinScaled : Float.isFinite
      (Float.mul (Float.abs f) (zigPow10F64 k)) = true) :
    zigCandidateObsFromOps ops f k =
      zigCandidateObsFromOps leanFloatOps f k := by
  simp only [zigCandidateObsFromOps, leanFloatOps, hx3.abs_eq, hx3.mul_eq,
    hx3.ofUInt64_eq, hx3.div_eq, hx3.beq_eq, hx3.toUInt64_eq, hx3.le_eq,
    zigRoundToIntegerFromOps_eq_lean_of_operationLowering hx3
      (Float.mul (Float.abs f) (zigPow10F64 k)) hfinScaled]

theorem zigShortObsFromOps_eq_lean_of_operationLowering
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    {f : Float} (hfin : Float.isFinite f = true)
    (hlo : Float.le (1e-9 : Float) (Float.abs f) = true)
    (hhi : Float.lt (Float.abs f) (1e15 : Float) = true)
    (hscaled : ∀ k : Nat, 1 ≤ k → k ≤ 9 →
      Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true) :
    (zigShortObsFromOps ops f).negative =
        (zigShortObsFromOps leanFloatOps f).negative ∧
      (zigShortObsFromOps ops f).absZero =
        (zigShortObsFromOps leanFloatOps f).absZero ∧
      (zigShortObsFromOps ops f).belowMin =
        (zigShortObsFromOps leanFloatOps f).belowMin ∧
      (zigShortObsFromOps ops f).atLeastMax =
        (zigShortObsFromOps leanFloatOps f).atLeastMax ∧
      (zigShortObsFromOps ops f).integerMatch =
        (zigShortObsFromOps leanFloatOps f).integerMatch ∧
      (zigShortObsFromOps ops f).integerMagnitude =
        (zigShortObsFromOps leanFloatOps f).integerMagnitude ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 9 →
        (zigShortObsFromOps ops f).candidate k =
          (zigShortObsFromOps leanFloatOps f).candidate k) := by
  have habsfin : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using (Zjson.Python.FloatGlue.abs_isFinite f hfin)
  have hround : zigRoundToIntegerFromOps ops (Float.abs f) =
      zigRoundToIntegerFromOps leanFloatOps (Float.abs f) :=
    zigRoundToIntegerFromOps_eq_lean_of_operationLowering hx3
      (Float.abs f) habsfin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [zigShortObsFromOps, leanFloatOps, hx3.signbit_eq f hfin]
  · simp [zigShortObsFromOps, leanFloatOps, hx3.abs_eq, hx3.beq_eq]
  · simp [zigShortObsFromOps, leanFloatOps, hx3.abs_eq, hx3.lt_eq]
  · simp [zigShortObsFromOps, leanFloatOps, hx3.abs_eq, hx3.le_eq]
  · simp [zigShortObsFromOps, leanFloatOps, hx3.abs_eq, hx3.beq_eq, hround]
  · simp [zigShortObsFromOps, leanFloatOps, hx3.abs_eq, hx3.toUInt64_eq]
  · intro k hk1 hk9
    exact zigCandidateObsFromOps_eq_lean_of_operationLowering hx3 f k
      (hscaled k hk1 hk9)

theorem floatShortOpsIntegerMatchBridge_of_lowering
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops) :
    FloatShortOpsIntegerMatchBridge ops := by
  unfold FloatShortOpsIntegerMatchBridge
  intro f hfin hle9 hlt15 him
  have hisabsfin : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using (Zjson.Python.FloatGlue.abs_isFinite f hfin)
  have him' : Float.beq
      (zigRoundToIntegerFromOps ops (Float.abs f)) (Float.abs f) = true := by
    simpa [zigShortObsFromOps, hx3.abs_eq, hx3.beq_eq] using him
  rw [zigRoundToIntegerFromOps_eq_lean_of_operationLowering hx3 (Float.abs f)
    hisabsfin] at him'
  rw [zigRoundToIntegerFromOps_lean_eq_short_below (Float.abs f)
    (float_abs_lt_shift_of_lt_oneE15 hfin hlt15)] at him'
  exact him'

theorem floatShortOpsCandidateBridge_of_lowering_round
    {ops : FloatPrimitiveOps} (hx3 : ZigF64OperationLowering ops)
    (hround : FloatRoundLargeIntegralIdentity) :
    FloatShortOpsCandidateBridge ops := by
  unfold FloatShortOpsCandidateBridge
  intro f k hfin hk1 hk9 hle9 hlt15 hfinSc
  dsimp only
  rw [show (zigShortObsFromOps ops f).candidate k =
      (zigShortObsFromOps leanFloatOps f).candidate k from
    zigCandidateObsFromOps_eq_lean_of_operationLowering hx3 f k hfinSc]
  change (zigCandidateObsFromOps leanFloatOps f k).inRange =
      (Float.le (1.0 : Float) (shortCandidateRounded f k) &&
        Float.le (shortCandidateRounded f k) 9007199254740992.0) ∧
    (zigCandidateObsFromOps leanFloatOps f k).m = shortCandidateM f k ∧
    (zigCandidateObsFromOps leanFloatOps f k).roundTrips = Float.beq
      (Float.div
        (UInt64.toFloat
          (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k))
      (Float.abs f)
  have hr := zigCandidateRounded_eq_shortCandidateRounded hround f k (by omega) hfinSc
  unfold zigCandidateObsFromOps shortCandidateM
  dsimp only
  simp only [leanFloatOps]
  simp only [leanFloatOps] at hr
  rw [hr]
  exact ⟨rfl, rfl, rfl⟩

private theorem counterexample_writeShortFloat_eq_search :
    zigWriteShortFloatFromOps leanFloatOps counterY =
      zigShortSearchFromOps leanFloatOps counterY 1 9 := by
  have h0 : ¬ (Float.beq (Float.abs counterY) (0.0 : Float) = true) := by
    decide
  have h1 : ¬ (Float.lt (Float.abs counterY) (1e-9 : Float) ∨
      Float.le (1e15 : Float) (Float.abs counterY)) := by
    decide
  have h2 : ¬ (Float.beq
      (zigRoundToIntegerFromOps leanFloatOps (Float.abs counterY))
      (Float.abs counterY) = true) := by
    decide
  have h0' : ¬ (leanFloatOps.beq (leanFloatOps.abs counterY)
      (0.0 : Float) = true) := by
    simpa [leanFloatOps] using h0
  have h1' : ¬ (leanFloatOps.lt (leanFloatOps.abs counterY)
      (1e-9 : Float) = true ∨
      leanFloatOps.le (1e15 : Float) (leanFloatOps.abs counterY) = true) := by
    simpa [leanFloatOps] using h1
  have h2' : ¬ (leanFloatOps.beq
      (zigRoundToIntegerFromOps leanFloatOps (leanFloatOps.abs counterY))
      (leanFloatOps.abs counterY) = true) := by
    simpa [leanFloatOps] using h2
  unfold zigWriteShortFloatFromOps
  dsimp only
  rw [ite_eq_right h0', ite_eq_right h1', ite_eq_right h2']

private theorem zigShortSearchFromOps_some_hit
    (ops : FloatPrimitiveOps) (value : Float) :
    ∀ k fuel bytes, zigShortSearchFromOps ops value k fuel = some bytes →
      ∃ j, k ≤ j ∧ j ≤ 9 ∧
        (zigCandidateObsFromOps ops value j).inRange = true ∧
        (zigCandidateObsFromOps ops value j).roundTrips = true ∧
        bytes = shortFormBytesList (ops.signbit value)
          (zigCandidateObsFromOps ops value j).m j := by
  intro k fuel
  induction fuel generalizing k with
  | zero =>
      intro bytes h
      simp [zigShortSearchFromOps] at h
  | succ f ih =>
      intro bytes h
      unfold zigShortSearchFromOps at h
      by_cases hk : k ≤ 9
      · simp only [ite_eq_left hk] at h
        split at h
        · rename_i hin
          split at h
          · rename_i hrt
            injection h with hbytes
            subst hbytes
            exact ⟨k, Nat.le_refl _, hk, hin, hrt, rfl⟩
          · rcases ih (k + 1) bytes h with ⟨j, hkj, hj9, hinj, hrtj, hbytes⟩
            exact ⟨j, by omega, hj9, hinj, hrtj, hbytes⟩
        · rcases ih (k + 1) bytes h with ⟨j, hkj, hj9, hinj, hrtj, hbytes⟩
          exact ⟨j, by omega, hj9, hinj, hrtj, hbytes⟩
      · simp only [ite_eq_right hk] at h
        cases h

private theorem counterexample_source_some_imp_hit {bytes : Bytes}
    (hsrc : zigShortFormBytes leanFloatOps counterY = some bytes) :
    ∃ j, 1 ≤ j ∧ j ≤ 9 ∧
      (zigCandidateObsFromOps leanFloatOps counterY j).inRange = true ∧
      (zigCandidateObsFromOps leanFloatOps counterY j).roundTrips = true ∧
      bytes = literal (shortFormBytesList (leanFloatOps.signbit counterY)
        (zigCandidateObsFromOps leanFloatOps counterY j).m j) := by
  unfold zigShortFormBytes at hsrc
  rw [counterexample_writeShortFloat_eq_search] at hsrc
  cases hs : zigShortSearchFromOps leanFloatOps counterY 1 9 with
  | none =>
      rw [hs] at hsrc
      simp at hsrc
  | some L =>
      rw [hs] at hsrc
      dsimp only at hsrc
      injection hsrc with hbytes
      have hbytes' : bytes = literal L := hbytes.symm
      rcases zigShortSearchFromOps_some_hit leanFloatOps counterY 1 9 L hs with
        ⟨j, hj1, hj9, hin, hrt, hL⟩
      refine ⟨j, by omega, hj9, hin, hrt, ?_⟩
      rw [hbytes', hL]

private theorem parseDecimal_shortFormBytesList (neg : Bool) (m k : Nat) :
    parseDecimal? (literal (shortFormBytesList neg m k)) =
      some (neg, m, -(k : Int)) := by
  have hlist : shortFormBytesList neg m k =
      Zjson.Python.DumpsLaws.S8.shortFormList neg m k := by
    rw [shortFormBytesList_eq,
      Zjson.Python.DumpsLaws.S8.shortFormBytes_data_toList]
  rw [hlist]
  exact Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormList neg m k

theorem not_shortFormPolicy_leanFloatOps :
    ¬ ShortFormPolicy (zigShortFormBytes leanFloatOps) := by
  intro hpol
  unfold ShortFormPolicy at hpol
  rcases hpol with ⟨_, _, _, _, _, hsearch, _⟩
  have hfin : Float.isFinite counterY = true := by decide
  have hle9 : Float.le (1e-9 : Float) (Float.abs counterY) = true := by decide
  have hlt15 : Float.lt (Float.abs counterY) (1e15 : Float) = true := by decide
  have hnof : ∀ m', Float.abs counterY ≠ Float.ofNat m' :=
    counterexample_abs_y_ne_ofNat
  have hex : ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips counterY k m :=
    ⟨2, 3781190290087684, by decide, by decide, counterexample_shortRoundTrips⟩
  obtain ⟨k, m, hk1, hk9, hSR, hprev⟩ := exists_least_k counterY hex
  have hk_le2 : k ≤ 2 := by
    apply Decidable.by_contra
    intro hgt
    have hk2lt : 2 < k := by omega
    exact hprev 2 3781190290087684 (by decide) hk2lt
      counterexample_shortRoundTrips
  obtain ⟨mm, hsel⟩ : ∃ mm, ShortSelected counterY k mm := by
    by_cases hok : ShortCandidateOk counterY k
    · have hok' := hok
      unfold ShortCandidateOk at hok'
      dsimp only at hok'
      rcases hok' with ⟨_, _, hcm1, hcm2, hdm⟩
      have hSRc : ShortRoundTrips counterY k (shortCandidateM counterY k) :=
        ⟨hcm1, hcm2, hdm⟩
      exact ⟨shortCandidateM counterY k, hk1, hk9, hSRc, Or.inl ⟨hok, rfl⟩⟩
    · obtain ⟨mm, hSRmm, hmin⟩ :=
        exists_least_nat (P := fun mm => ShortRoundTrips counterY k mm)
          ⟨m, hSR⟩
      exact ⟨mm, hk1, hk9, hSRmm,
        Or.inr ⟨hok, fun m' hm' => hmin m' hm'⟩⟩
  have hpolicy := hsearch counterY k mm hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
  rcases counterexample_source_some_imp_hit hpolicy with
    ⟨j, hj1, hj9, hin, hrt, hbytes⟩
  have hbytes' :
      shortFormBytes (Float.lt counterY 0 = true) mm k =
      literal (shortFormBytesList (leanFloatOps.signbit counterY)
        (zigCandidateObsFromOps leanFloatOps counterY j).m j) := by
    simpa using hbytes
  have hparseEq := congrArg (fun b : Bytes => parseDecimal? b) hbytes'
  rw [Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormBytes,
    parseDecimal_shortFormBytesList] at hparseEq
  injection hparseEq with hpeq
  have hjk : j = k := by
    have hneg := congrArg (fun x : Bool × Nat × Int => x.2.2) hpeq
    simp at hneg
    omega
  have hk12 : k = 1 ∨ k = 2 := by omega
  have hrtfalse : ∀ kk, kk = 1 ∨ kk = 2 →
      (zigCandidateObsFromOps leanFloatOps counterY kk).roundTrips = false := by
    intro kk hkk
    rcases hkk with rfl | rfl
    · decide
    · decide
  have hfalse := hrtfalse k hk12
  rw [← hjk, hrt] at hfalse
  cases hfalse

example :
    Float.isFinite (1.5 : Float) = true ∧
    Float.le (1e-9 : Float) (Float.abs (1.5 : Float)) = true ∧
    Float.lt (Float.abs (1.5 : Float)) (1e15 : Float) = true ∧
    Float.isFinite (Float.mul (Float.abs (1.5 : Float)) (zigPow10F64 1)) = true :=
  ⟨by decide, by decide, by decide, witness_floatShortScaledFinite⟩

example :
    zigRoundToIntegerFromOps leanFloatOps (1.0 : Float) =
      zigRoundToIntegerFromOps leanFloatOps (1.0 : Float) :=
  zigRoundToIntegerFromOps_eq_lean_of_operationLowering
    zigF64OperationLowering_lean (1.0 : Float) (by decide)

example : FloatShortOpsIntegerMatchBridge leanFloatOps :=
  floatShortOpsIntegerMatchBridge_of_lowering zigF64OperationLowering_lean

example (hround : FloatRoundLargeIntegralIdentity) :
    FloatShortOpsCandidateBridge leanFloatOps :=
  floatShortOpsCandidateBridge_of_lowering_round zigF64OperationLowering_lean hround

#print axioms floatShortScaledFinite_proved
#print axioms floatShortCandidateSelection_proved
#print axioms not_floatShortCandidateCompleteness
#print axioms zigRoundToIntegerFromOps_eq_lean_of_operationLowering
#print axioms zigShortObsFromOps_eq_lean_of_operationLowering
#print axioms floatShortOpsIntegerMatchBridge_of_lowering
#print axioms floatShortOpsCandidateBridge_of_lowering_round
#print axioms not_shortFormPolicy_leanFloatOps

end Zjson.Theory.ZigSubset.Encoder
