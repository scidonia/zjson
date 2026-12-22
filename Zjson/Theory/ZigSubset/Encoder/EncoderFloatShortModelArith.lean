/-
Model arithmetic helpers for the short-form residual proofs.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Python.FloatGlue
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

theorem bool_eq_decide_self (b : Bool) : b = decide (b = true) := by
  cases b <;> rfl

theorem float_eq_of_toModel_eq {x y : Float} (h : x.toModel = y.toModel) :
    x = y := by
  have hx : x = Float.ofModel x.toModel := rfl
  have hy : y = Float.ofModel y.toModel := rfl
  rw [hx, hy, h]

theorem float_ofNat_zero_eq_zero : Float.ofNat 0 = (0 : Float) := by
  apply float_eq_of_toModel_eq
  rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
  unfold Float.Model.ofScientific UnpackedFloat.ofScientific
  rw [dif_pos rfl]
  exact Zjson.Python.FloatGlue.pack_zero_model

theorem float_le_eq_model_le (x y : Float) :
    Float.le x y = Float.Model.le x.toModel y.toModel := by
  unfold Float.le
  change (Float.Model.le x.toModel y.toModel) = _
  rfl

theorem float_lt_eq_model_lt (x y : Float) :
    Float.lt x y = Float.Model.lt x.toModel y.toModel := by
  unfold Float.lt
  change (Float.Model.lt x.toModel y.toModel) = _
  rfl

theorem float_ofNat_toModel_pack (m : Nat) (hm : m < 2^53) :
    (Float.ofNat m).toModel =
      Float.Model.pack (UnpackedFloat.ofNat Format.binary64 m) := by
  rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific m]
  unfold Float.Model.ofScientific
  exact congrArg Float.Model.pack
    (Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked m hm).symm

theorem float_eq_ofNat_of_model_pack {y : Float} {m : Nat} (hm : m < 2^53)
    (h : y.toModel = Float.Model.pack (UnpackedFloat.ofNat Format.binary64 m)) :
    y = Float.ofNat m := by
  apply float_eq_of_toModel_eq
  exact h.trans (float_ofNat_toModel_pack m hm).symm

theorem ofNat_unpack_positive_log2_52 {m : Nat} (hlog : m.log2 = 52)
    (hm : 0 < m) :
    (Float.ofNat m).toModel.unpack = .finite .positive m 0 hm := by
  have hm53 : m < 2^53 := by
    have h := (Nat.log2_eq_iff (Nat.ne_of_gt hm)).mp hlog
    have hpow : 2^(52 + 1) = 2^53 := by decide
    rw [hpow] at h
    exact h.2
  have h1 : (Float.ofNat m).toModel.unpack =
      UnpackedFloat.ofNat Format.binary64 m :=
    float_ofNat_toModel_unpack m hm53
  obtain ⟨hpos, hform⟩ :=
    Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm hm53
  have hcast : ((52 : Nat) : Int) - 52 = 0 := by decide
  rw [h1, hform]
  simp only [hlog, Nat.sub_self, Nat.shiftLeft_zero, hcast]

theorem extendedMantissa_repeat_mantissa (k a : Nat) :
    (Nat.repeat ExtendedMantissa.shiftRightOne k
      ({ mantissa := a, roundBit := false, stickyBit := false } :
        ExtendedMantissa)).mantissa = a >>> k := by
  induction k generalizing a with
  | zero => simp [Nat.repeat]
  | succ k ih =>
      simp only [Nat.repeat, ExtendedMantissa.shiftRightOne, ih]
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

theorem roundToNearestEven_eq_or_succ (q : Nat) (a : Accuracy) :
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

theorem roundedMantissa_eq_or_succ (em : ExtendedMantissa) :
    em.roundedMantissa = em.mantissa ∨
      em.roundedMantissa = em.mantissa + 1 := by
  unfold ExtendedMantissa.roundedMantissa
  exact roundToNearestEven_eq_or_succ em.mantissa em.accuracy

theorem shiftToExponent_repeat (n : Nat) (e T : Int) (h : e ≤ T) :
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

theorem shiftToTargetExponent_repeat (n : Nat) (e T : Int)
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

theorem round_add_shift_form (m k : Nat) (hk0 : 0 < k)
    (hm : m < 2^(52 + k)) :
    ∃ R : Nat,
      (R = (m + 2^(52 + k)) / 2^k ∨
        R = (m + 2^(52 + k)) / 2^k + 1) ∧
      2^52 ≤ R ∧ R ≤ 2^53 ∧
      ((R < 2^53 ∧ ∃ hR : 0 < R,
          UnpackedFloat.round Format.binary64 .positive
              (m + 2^(52 + k)) (-(k : Int)) =
            .finite .positive R 0 hR) ∨
       (R = 2^53 ∧
          UnpackedFloat.round Format.binary64 .positive
              (m + 2^(52 + k)) (-(k : Int)) =
            .finite .positive (2^52) 1 (by decide))) := by
  let M := m + 2^(52 + k)
  have hMpos : 0 < M := by
    dsimp [M]
    have hp := Nat.two_pow_pos (52 + k)
    omega
  have hMlt : M < 2^(53 + k) := by
    dsimp [M]
    have hlt : m + 2^(52 + k) < 2^(52 + k) + 2^(52 + k) :=
      Nat.add_lt_add_right hm _
    have hsum : 2^(52 + k) + 2^(52 + k) = 2^(53 + k) := by
      have h53 : 53 + k = (52 + k) + 1 := by omega
      rw [h53, Nat.pow_succ]
      omega
    omega
  have hlogM : M.log2 = 52 + k := by
    apply (Nat.log2_eq_iff (n := M) (k := 52 + k)
      (Nat.ne_of_gt hMpos)).mpr
    constructor
    · dsimp [M]
      exact Nat.le_add_left _ _
    · have hidx : 52 + k + 1 = 53 + k := by omega
      rw [hidx]
      exact hMlt
  have htarget : Format.targetExponent Format.binary64
      (Float.Model.totalExponent M (-(k : Int))) = 0 := by
    unfold Format.targetExponent Float.Model.totalExponent
    rw [hlogM]
    have hb : Format.binary64.mantissaBits = 53 := by decide
    have hminEx : Format.binary64.minExponent = -1074 := by decide
    rw [hb, hminEx]
    have hmain : ((52 + k : Nat) : Int) + 1 + (-(k : Int)) -
        ((53 : Nat) : Int) = 0 := by omega
    rw [hmain]
    exact (by decide : max (0 : Int) (-1074) = 0)
  have hround : UnpackedFloat.round Format.binary64 .positive M (-(k : Int)) =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive M
        (-(k : Int)) Accuracy.exact := by
    unfold UnpackedFloat.round UnpackedFloat.decreaseExponent
    rw [htarget]
    dsimp only
    have hk0int : ((-(k : Int)) - (0 : Int)).toNat = 0 := by
      have hneg : (-(k : Int) - 0) = -(k : Int) := by omega
      rw [hneg]
      exact Int.toNat_eq_zero.mpr (by omega)
    rw [hk0int]
    simp
  let em1 : ExtendedMantissa :=
    Nat.repeat ExtendedMantissa.shiftRightOne k
      ({ mantissa := M, roundBit := false, stickyBit := false } :
        ExtendedMantissa)
  let q : Nat := M >>> k
  have hem1m : em1.mantissa = q := by
    dsimp [em1, q]
    exact extendedMantissa_repeat_mantissa k M
  have hqeq : q = M / 2^k := by
    dsimp [q]
    rw [Nat.shiftRight_eq_div_pow]
  have hqge : 2^52 ≤ q := by
    rw [hqeq, Nat.le_div_iff_mul_le (Nat.two_pow_pos k)]
    have hpow : 2^52 * 2^k = 2^(52 + k) := by rw [← Nat.pow_add]
    rw [hpow]
    dsimp [M]
    exact Nat.le_add_left _ _
  have hqlt : q < 2^53 := by
    rw [hqeq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
    have hpow : 2^53 * 2^k = 2^(53 + k) := by rw [← Nat.pow_add]
    rw [hpow]
    exact hMlt
  let R : Nat := em1.roundedMantissa
  have hRcases : R = q ∨ R = q + 1 := by
    dsimp [R]
    rcases roundedMantissa_eq_or_succ em1 with h | h
    · left; rw [h]; exact hem1m
    · right; rw [h]; exact congrArg (· + 1) hem1m
  have hRcasesExp : R = (m + 2^(52 + k)) / 2^k ∨
      R = (m + 2^(52 + k)) / 2^k + 1 := by
    rcases hRcases with h | h
    · left; rw [h, hqeq]
    · right; rw [h, hqeq]
  have hRlo : 2^52 ≤ R := by rcases hRcases with h | h <;> omega
  have hRhi : R ≤ 2^53 := by rcases hRcases with h | h <;> omega
  have hshift1 : shiftToTargetExponent Format.binary64 M (-(k : Int))
      Accuracy.exact =
      (Nat.repeat ExtendedMantissa.shiftRightOne k
        ({ mantissa := M, roundBit := false, stickyBit := false } :
          ExtendedMantissa), (0 : Int)) := by
    have h := shiftToTargetExponent_repeat M (-(k : Int)) 0 htarget (by omega)
    rw [h]
    have hsub : (0 : Int) - (-(k : Int)) = (k : Int) := by omega
    rw [hsub, Int.toNat_natCast]
  by_cases hRlt : R < 2^53
  · have hRpos : 0 < R := by omega
    have hRne : R ≠ 0 := by omega
    have hRlog : R.log2 = 52 := by
      apply (Nat.log2_eq_iff hRne).mpr
      refine ⟨hRlo, ?_⟩
      have hpow : 2^(52 + 1) = 2^53 := by decide
      rw [hpow]
      exact hRlt
    have htarget2 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent R 0) = 0 := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [hRlog]
      have hb : Format.binary64.mantissaBits = 53 := by decide
      have hminEx : Format.binary64.minExponent = -1074 := by decide
      rw [hb, hminEx]
      have hmain : ((52 : Nat) : Int) + 1 + 0 - ((53 : Nat) : Int) = 0 := by
        omega
      rw [hmain]
      exact (by decide : max (0 : Int) (-1074) = 0)
    have hshift2 : shiftToTargetExponent Format.binary64 R 0 Accuracy.exact =
        (({ mantissa := R, roundBit := false, stickyBit := false } :
          ExtendedMantissa), (0 : Int)) :=
      Zjson.Python.FloatGlue.shiftToTargetExponent_eq_self R 0 htarget2
    have hroundEq : UnpackedFloat.round Format.binary64 .positive M
        (-(k : Int)) = .finite .positive R 0 hRpos := by
      rw [hround]
      unfold UnpackedFloat.roundWithAccuracy
      rw [hshift1]
      dsimp only
      rw [hshift2]
      dsimp only
      simp only [dif_neg hRne]
    refine ⟨R, hRcasesExp, hRlo, hRhi, Or.inl ⟨hRlt, hRpos, hroundEq⟩⟩
  · have hReq : R = 2^53 := by omega
    have hRlog : R.log2 = 53 := by
      rw [hReq]
      exact Nat.log2_two_pow
    have htarget2 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent R 0) = 1 := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [hRlog]
      have hb : Format.binary64.mantissaBits = 53 := by decide
      have hminEx : Format.binary64.minExponent = -1074 := by decide
      rw [hb, hminEx]
      have hmain : ((53 : Nat) : Int) + 1 + 0 - ((53 : Nat) : Int) = 1 := by
        omega
      rw [hmain]
      exact (by decide : max (1 : Int) (-1074) = 1)
    have hshift2 : shiftToTargetExponent Format.binary64 R 0 Accuracy.exact =
        (({ mantissa := 2^52, roundBit := false, stickyBit := false } :
          ExtendedMantissa), (1 : Int)) := by
      have h := shiftToTargetExponent_repeat R 0 1 htarget2 (by omega)
      rw [h]
      have hone : ((1 : Int) - 0).toNat = 1 := by decide
      rw [hReq, hone]
      have hdiv : (2^53 : Nat) / 2 = 2^52 := by decide
      have hmod : ((2^53 : Nat) % 2 != 0) = false := by decide
      simp only [Nat.repeat, ExtendedMantissa.shiftRightOne, hdiv, hmod,
        Bool.false_or]
    have hroundEq : UnpackedFloat.round Format.binary64 .positive M
        (-(k : Int)) = .finite .positive (2^52) 1 (by decide) := by
      rw [hround]
      unfold UnpackedFloat.roundWithAccuracy
      rw [hshift1]
      dsimp only
      rw [hshift2]
      dsimp only
      have hne : ¬ ((2^52 : Nat) = 0) := by decide
      simp only [dif_neg hne]
    refine ⟨R, hRcasesExp, hRlo, hRhi, Or.inr ⟨hReq, hroundEq⟩⟩

theorem roundWithAccuracy_zero_or_finite (s : Sign) (n : Nat)
    (e : Int) (acc : Accuracy) :
    UnpackedFloat.roundWithAccuracy Format.binary64 s n e acc = .zero s ∨
      ∃ M E hM, UnpackedFloat.roundWithAccuracy Format.binary64 s n e acc =
        .finite s M E hM := by
  unfold UnpackedFloat.roundWithAccuracy
  rcases h1 : shiftToTargetExponent Format.binary64 n e acc with ⟨em, e1⟩
  dsimp only
  rcases h2 : shiftToTargetExponent Format.binary64 em.roundedMantissa e1
      Accuracy.exact with ⟨fem, fe⟩
  dsimp only
  split
  · left; rfl
  · rename_i h
    right
    exact ⟨fem.mantissa, fe, Nat.pos_of_ne_zero h, rfl⟩

theorem round_zero_or_finite (s : Sign) (n : Nat) (e : Int) :
    UnpackedFloat.round Format.binary64 s n e = .zero s ∨
      ∃ M E hM, UnpackedFloat.round Format.binary64 s n e =
        .finite s M E hM := by
  unfold UnpackedFloat.round UnpackedFloat.roundWithAccuracy
  dsimp only
  rcases hdec : UnpackedFloat.decreaseExponent n e
      (Format.targetExponent Format.binary64
        (Float.Model.totalExponent n e)) with ⟨m1, e1⟩
  dsimp only
  rcases h1 : shiftToTargetExponent Format.binary64 m1 e1 Accuracy.exact
      with ⟨em, e2⟩
  dsimp only
  rcases h2 : shiftToTargetExponent Format.binary64 em.roundedMantissa e2
      Accuracy.exact with ⟨fem, fe⟩
  dsimp only
  split
  · left; rfl
  · rename_i h
    right
    exact ⟨fem.mantissa, fe, Nat.pos_of_ne_zero h, rfl⟩

theorem unpacked_add_finite_positive_eq (m1 m2 : Nat) (e1 e2 : Int)
    (hm1 : 0 < m1) (hm2 : 0 < m2) :
    UnpackedFloat.add Format.binary64
        (.finite .positive m1 e1 hm1) (.finite .positive m2 e2 hm2) =
      UnpackedFloat.normalize Format.binary64
        ((((m1 <<< (e1 - min e1 e2).toNat) : Nat) : Int) +
          (((m2 <<< (e2 - min e1 e2).toNat) : Nat) : Int))
        (min e1 e2) .positive := by
  unfold UnpackedFloat.add UnpackedFloat.decreaseExponent Sign.apply
  dsimp only <;> rfl

theorem unpacked_sub_finite_positive_eq (m1 m2 : Nat) (e1 e2 : Int)
    (hm1 : 0 < m1) (hm2 : 0 < m2) :
    UnpackedFloat.sub Format.binary64
        (.finite .positive m1 e1 hm1) (.finite .positive m2 e2 hm2) =
      UnpackedFloat.normalize Format.binary64
        ((((m1 <<< (e1 - min e1 e2).toNat) : Nat) : Int) -
          (((m2 <<< (e2 - min e1 e2).toNat) : Nat) : Int))
        (min e1 e2) .positive := by
  unfold UnpackedFloat.sub UnpackedFloat.decreaseExponent Sign.apply
  dsimp only <;> rfl

theorem unpacked_normalize_negative_eq_round (n e : Int) (hn : n < 0) :
    UnpackedFloat.normalize Format.binary64 n e .positive =
      UnpackedFloat.round Format.binary64 .negative (-n).toNat e := by
  unfold UnpackedFloat.normalize
  rw [Int.compare_eq_lt.mpr hn] <;> dsimp only <;> rfl

theorem unpacked_normalize_positive_eq_round (n : Nat) (e : Int)
    (hn : 0 < n) :
    UnpackedFloat.normalize Format.binary64 ((n : Nat) : Int) e .positive =
      UnpackedFloat.round Format.binary64 .positive n e := by
  unfold UnpackedFloat.normalize
  have hgt : compare ((n : Nat) : Int) 0 = Ordering.gt :=
    Int.compare_eq_gt.mpr (Int.natCast_pos.mpr hn)
  rw [hgt]
  simp

theorem unpacked_add_shift_eq_round (m k : Nat) (hm : 0 < m)
    (hk0 : 0 < k) (hm' : m < 2^(52 + k)) :
    UnpackedFloat.add Format.binary64
        (.finite .positive m (-(k : Int)) hm)
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      UnpackedFloat.round Format.binary64 .positive
        (m + 2^(52 + k)) (-(k : Int)) := by
  have hmin : min (-(k : Int)) (0 : Int) = -(k : Int) :=
    Int.min_eq_left (by omega)
  have h0 : ((-(k : Int)) - (-(k : Int))).toNat = 0 := by simp
  have hkcast : ((0 : Int) - (-(k : Int))).toNat = k := by
    have h : (0 : Int) - (-(k : Int)) = (k : Int) := by omega
    rw [h, Int.toNat_natCast]
  have hpow : (2^52 : Nat) <<< k = 2^(52 + k) := by
    rw [Nat.shiftLeft_eq, ← Nat.pow_add]
  have hMsum : (m : Int) + (((2^52 : Nat) <<< k : Nat) : Int) =
      ((m + 2^(52 + k) : Nat) : Int) := by
    rw [hpow, Int.natCast_add]
  rw [unpacked_add_finite_positive_eq m (2^52) (-(k : Int)) 0 hm
    (Nat.two_pow_pos 52)]
  rw [hmin, h0, hkcast, Nat.shiftLeft_zero, hMsum]
  exact unpacked_normalize_positive_eq_round (m + 2^(52 + k)) (-(k : Int))
    (by have hp := Nat.two_pow_pos (52 + k); omega)

theorem unpacked_ofScientific_two_pow53_zero :
    UnpackedFloat.ofScientific Format.binary64 (2^53) 0 =
      .finite .positive (2^52) 1 (by decide) := by
  unfold UnpackedFloat.ofScientific
  rw [dif_neg (by decide : ¬ (2^53 : Nat) = 0)]
  have h1 : ¬ ((0 : Int) > (2 : Int) ^ Format.binary64.exponentBits) := by
    rw [show Format.binary64.exponentBits = 11 by decide]
    decide
  have h2 : ¬ ((0 : Int) <
      -((2 : Int) ^ Format.binary64.exponentBits +
        ((2^53 : Nat).log2 : Int))) := by
    have hpow : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]
      decide
    rw [hpow, Nat.log2_two_pow]
    omega
  rw [if_neg h1, if_neg h2]
  rw [if_pos (by decide : (0 : Int) ≤ 0)]
  simp only [show (0 : Int).toNat = 0 from rfl, Nat.pow_zero, Nat.one_mul,
    Int.add_zero, Format.binary64, Format.mantissaBits,
    Format.mantissaBitsWithoutImplicit]
  unfold UnpackedFloat.mul
  simp only [Nat.one_mul, Int.add_zero]
  have hsign : Sign.positive * Sign.positive = Sign.positive := rfl
  have hk : (1 + 52 : Nat) = 53 := by decide
  have hmul : ((2^53 : Nat) <<< (1 + 52)) * 1 = (2^53) <<< 53 := by
    rw [hk, Nat.mul_one]
  have he : (-↑(1 + 52 : Nat) : Int) = -53 := by rw [hk]; rfl
  rw [hsign, hmul, he]
  have hpow : ((2^53 : Nat) <<< 53) = (2^52 : Nat) * 2^54 := by
    rw [Nat.shiftLeft_eq]
  rw [hpow]
  have hTtarget : Format.targetExponent Format.binary64
      (Float.Model.totalExponent ((2^52 : Nat) * 2^54) (-53)) = 1 := by
    unfold Format.targetExponent Float.Model.totalExponent
    have hlog : ((2^52 : Nat) * 2^54).log2 = 106 := by
      rw [Zjson.Python.FloatGlue.log2_mul_two_pow
        (by decide : (2^52 : Nat) ≠ 0)]
      rw [Nat.log2_two_pow]
    rw [hlog]
    have hb : Format.binary64.mantissaBits = 53 := by decide
    have hmin : Format.binary64.minExponent = -1074 := by decide
    rw [hb, hmin]
    have hmain : ((106 : Nat) : Int) + 1 + (-53) -
        ((53 : Nat) : Int) = 1 := by omega
    rw [hmain]
    exact (by decide : max (1 : Int) (-1074) = 1)
  have hcanon : Format.targetExponent Format.binary64
      (Float.Model.totalExponent (2^52) 1) = 1 := by
    unfold Format.targetExponent Float.Model.totalExponent
    rw [Nat.log2_two_pow]
    have hb : Format.binary64.mantissaBits = 53 := by decide
    have hmin : Format.binary64.minExponent = -1074 := by decide
    rw [hb, hmin]
    have hmain : ((52 : Nat) : Int) + 1 + 1 -
        ((53 : Nat) : Int) = 1 := by omega
    rw [hmain]
    exact (by decide : max (1 : Int) (-1074) = 1)
  have hround := Zjson.Python.FloatGlue.roundWithAccuracy_shift_right
    Sign.positive (2^52) 54 (-53) 1 (Nat.two_pow_pos 52)
    hTtarget (by omega) hcanon
  simpa using hround

theorem ofNat_two_pow53_unpack :
    (Float.ofNat (2^53)).toModel.unpack =
      .finite .positive (2^52) 1 (by decide) := by
  have hslow : Float.ofNat (2^53) =
      Float.ofModel (Float.Model.ofScientific (2^53) 0) := by
    unfold Float.ofNat
    show Float.ofScientific (2^53) false 0 = _
    unfold Float.ofScientific
    have hnot : ¬ ((2^53 : Nat) < 2^53 ∧ (0 : Nat) ≤ 22) := by
      intro h
      exact (Nat.lt_irrefl (2^53)) h.1
    rw [dif_neg hnot]
    simp
  rw [hslow]
  change (Float.Model.ofScientific (2^53) 0).unpack =
    .finite .positive (2^52) 1 (by decide)
  unfold Float.Model.ofScientific
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply,
    unpacked_ofScientific_two_pow53_zero]
  have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
      (.finite .positive (2^52) 1 (by decide)) := by
    left
    exact ⟨Nat.log2_two_pow, by decide, by decide⟩
  simpa using Zjson.Python.FloatGlue.unpack_pack_of_canonical hcanon

theorem unpack_abs_nonneg {f : Float} (hfin : Float.isFinite f = true) :
    (Float.abs f).toModel.unpack = .zero .positive ∨
      ∃ m e h, (Float.abs f).toModel.unpack =
        .finite .positive m e h := by
  rw [show (Float.abs f).toModel.unpack = (f.toModel.unpack).abs from by
    change (Float.Model.abs f.toModel).unpack = f.toModel.unpack.abs
    exact Zjson.Python.FloatGlue.model_abs_unpack f.toModel]
  have hf' : f.toModel.unpack.isFinite = true := hfin
  cases h : f.toModel.unpack with
  | notANumber =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | infinity s =>
      rw [h] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | zero s =>
      cases s
      · left; rfl
      · left; rfl
  | finite s m e hm =>
      cases s
      · right; exact ⟨m, e, hm, rfl⟩
      · right; exact ⟨m, e, hm, rfl⟩

theorem exists_finite_pos_of_lt_zero {x : Float}
    (hfin : Float.isFinite x = true)
    (hlt : Float.lt (0 : Float) x = true) :
    ∃ m e h, x.toModel.unpack = .finite .positive m e h := by
  have hfin' : x.toModel.unpack.isFinite = true := hfin
  cases h : x.toModel.unpack with
  | notANumber =>
      rw [h] at hfin'
      simp [Float.Model.UnpackedFloat.isFinite] at hfin'
  | infinity s =>
      rw [h] at hfin'
      cases s <;> simp [Float.Model.UnpackedFloat.isFinite] at hfin'
  | zero s =>
      have hlt' := hlt
      rw [float_lt_eq_model_lt] at hlt'
      unfold Float.Model.lt at hlt'
      rw [Zjson.Python.FloatGlue.unpack_zero_model, h] at hlt'
      cases s <;>
        simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare] at hlt'
  | finite s m e hm =>
      cases s with
      | positive => exact ⟨m, e, hm, rfl⟩
      | negative =>
          exfalso
          have hlt' := hlt
          rw [float_lt_eq_model_lt] at hlt'
          unfold Float.Model.lt at hlt'
          rw [Zjson.Python.FloatGlue.unpack_zero_model, h] at hlt'
          simp [Float.Model.UnpackedFloat.lt,
            Float.Model.UnpackedFloat.compare] at hlt'

theorem shortPow10F64_finite_pos (k : Nat) (hk : k ≤ 9) :
    ∃ m e h, (shortPow10F64 k).toModel.unpack =
      .finite .positive m e h := by
  have hbits : shortPow10F64 k = Float.ofBits (zigF64Pow10Bits k) := by
    rw [← zigPow10F64_eq_shortPow10F64_of_le9 k hk]
    exact zigF64LiteralDenotation_proved.pow10 k (by omega)
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact exists_finite_pos_of_lt_zero
      (by rw [hbits]; decide) (by rw [hbits]; decide)

theorem half_unpack :
    (0.5 : Float).toModel.unpack =
      .finite .positive (2^52) (-53) (by decide) := by
  have hbit : (0.5 : Float) = Float.ofBits zigF64HalfBits :=
    zigF64LiteralDenotation_proved.half
  rw [hbit, unpack_float_ofBits]
  unfold zigF64HalfBits
  unfold UnpackedFloat.unpack
  have h1 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4602678819172646912) = (-1#11)) := by decide
  have h2 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4602678819172646912) = (0#11)) := by decide
  rw [if_neg h1, if_neg h2]
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64)
      (UInt64.toBitVec 4602678819172646912)) = Sign.positive := by decide
  have hmant : (1#1 ++ unpackMantissa (spec := Format.binary64)
      (UInt64.toBitVec 4602678819172646912)).toNat = 2^52 := by decide
  have hexp : (↑(unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4602678819172646912)).toNat : Int) -
      (↑Format.binary64.exponentBias +
        ↑Format.binary64.mantissaBitsWithoutImplicit) = -53 := by decide
  simp only [hsign, hmant, hexp]

theorem unpacked_le_finite_pos_finite_pos {m1 m2 : Nat} {e1 e2 : Int}
    {h1 : 0 < m1} {h2 : 0 < m2} :
    UnpackedFloat.le (.finite .positive m1 e1 h1) (.finite .positive m2 e2 h2) =
      ((compare e1 e2).then (compare m1 m2)).isLE := by
  unfold UnpackedFloat.le UnpackedFloat.compare
  rfl

theorem unpacked_lt_finite_pos_finite_pos {m1 m2 : Nat} {e1 e2 : Int}
    {h1 : 0 < m1} {h2 : 0 < m2} :
    UnpackedFloat.lt (.finite .positive m1 e1 h1) (.finite .positive m2 e2 h2) =
      (((compare e1 e2).then (compare m1 m2)) == Ordering.lt) := by
  unfold UnpackedFloat.lt UnpackedFloat.compare
  rfl

theorem unpacked_le_zero_positive_zero :
    UnpackedFloat.le (.zero .positive) (.zero .positive) = true := rfl

theorem unpacked_le_zero_positive_infinity :
    UnpackedFloat.le (.zero .positive) (.infinity .positive) = true := rfl

theorem unpacked_le_zero_positive_finite (m : Nat) (e : Int)
    (h : 0 < m) :
    UnpackedFloat.le (.zero .positive) (.finite .positive m e h) = true := rfl

end Zjson.Theory.ZigSubset.Encoder
