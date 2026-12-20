/-
Named short-form residual predicates and reductions for the shipped
`writeShortFloat` search (`python/src/zigolean_dumps.zig:485-535`).

The residual definitions express the scaled-candidate finiteness, the integer
match completeness, the candidate-ok correspondence, the candidate search
completeness and the source-hit converse that remain open over the concrete
`Float` arithmetic.  The unconditional integer range closure and the
conditional policy reduction consume them.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortObs
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas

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
    simp only [dif_neg hRne]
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
    simp only [dif_neg hne52]

private theorem ofScientific_zero_eq_rwa (m : Nat) (hm0 : 0 < m) :
    UnpackedFloat.ofScientific Format.binary64 m 0 =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        (m <<< 53) (-53) Accuracy.exact := by
  unfold UnpackedFloat.ofScientific
  rw [dif_neg (by omega : ¬ m = 0)]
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
  rw [if_neg h1, if_neg h2, if_pos (by omega : (0 : Int) ≤ 0)]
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
  rw [if_neg h1, if_neg h2]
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
  rw [if_pos hcond]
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

/-- Short-form observation match reduction to the named residual predicates. -/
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

/-- Short-form policy reduction to the named residual predicates. -/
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

end Zjson.Theory.ZigSubset.Encoder
