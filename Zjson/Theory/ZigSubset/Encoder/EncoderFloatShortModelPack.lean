/-
Pack/unpack sign helpers and nonnegativity lemmas for the short-form residual proofs.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModelArith

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

theorem unpack_packComponents_sign_cases
    (s : Sign) (exp : BitVec 11) (mant : BitVec 52) (hexp : exp ≠ (-1#11)) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packComponents Format.binary64 s exp mant) =
      .infinity s ∨
    (∃ m e h, UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packComponents Format.binary64 s exp mant) =
          .finite s m e h) ∨
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packComponents Format.binary64 s exp mant) = .zero s := by
  unfold UnpackedFloat.unpack
  simp only [unpackMantissa_packComponents, unpackExponent_packComponents,
    unpackSign_packComponents, Sign.ofBitVec_toBitVec]
  rw [if_neg hexp]
  by_cases hzero : exp = (0#11)
  · rw [if_pos hzero]
    by_cases hm0 : mant = (0#52)
    · rw [dif_pos hm0]
      exact Or.inr (Or.inr rfl)
    · rw [dif_neg hm0]
      refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
      exact BitVec.toNat_pos_of_ne_zero hm0
  · rw [if_neg hzero]
    refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
    rw [Zjson.Python.FloatGlue.toNat_append_one]
    have hp := Nat.two_pow_pos 52
    omega

theorem bias_ne_neg_one (E : Int)
    (hov : ¬ 2048 ≤
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1) :
    BitVec.ofNat 11
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat ≠ (-1#11) := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  have hp2048 : 2 ^ 11 = 2048 := by decide
  have hmod :
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat % 2^11 =
        (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat := by
    apply Nat.mod_eq_of_lt
    rw [hp2048]
    have hlt := Nat.not_le.mp hov
    omega
  have hneg : (-1#11 : BitVec 11).toNat = 2047 := by decide
  simp only [BitVec.toNat_ofNat, hneg] at hto
  rw [hmod] at hto
  omega

theorem pack_finite_overflow_eq (s : Sign) (M : Nat) (E : Int)
    (hM : 0 < M)
    (hov : 2048 ≤
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1) :
    UnpackedFloat.pack Format.binary64 (.finite s M E hM) =
      UnpackedFloat.packedInfinity Format.binary64 s := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.exponentBits, Format.exponentBias,
    Format.mantissaBitsWithoutImplicit, Format.mantissaBits]
  simp only [show (2 : Nat) ^ 11 = 2048 from by decide,
    show (2 ^ (11 - 1) - 1 : Nat) = 1023 from by decide]
  rw [if_pos hov] <;> rfl

theorem pack_finite_normal_eq (s : Sign) (M : Nat) (E : Int)
    (hM : 0 < M)
    (hov : ¬ 2048 ≤
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1)
    (hnorm : M.log2 + 1 = (1 + 52 : Nat)) :
    UnpackedFloat.pack Format.binary64 (.finite s M E hM) =
      UnpackedFloat.packComponents Format.binary64 s
        (BitVec.ofNat 11
          (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat)
        (BitVec.ofNat 52 M) := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.exponentBits, Format.exponentBias,
    Format.mantissaBitsWithoutImplicit, Format.mantissaBits]
  simp only [show (2 : Nat) ^ 11 = 2048 from by decide,
    show (2 ^ (11 - 1) - 1 : Nat) = 1023 from by decide]
  simp only [hov, if_false, hnorm, if_true] <;> rfl

theorem pack_finite_subnormal_eq (s : Sign) (M : Nat) (E : Int)
    (hM : 0 < M)
    (hov : ¬ 2048 ≤
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1)
    (hnorm : ¬ (M.log2 + 1 = (1 + 52 : Nat))) :
    UnpackedFloat.pack Format.binary64 (.finite s M E hM) =
      UnpackedFloat.packComponents Format.binary64 s (0#11)
        (BitVec.ofNat 52 M) := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.exponentBits, Format.exponentBias,
    Format.mantissaBitsWithoutImplicit, Format.mantissaBits]
  simp only [show (2 : Nat) ^ 11 = 2048 from by decide,
    show (2 ^ (11 - 1) - 1 : Nat) = 1023 from by decide]
  simp only [hov, if_false, hnorm, if_false] <;> rfl

theorem unpack_pack_finite_sign_cases (s : Sign) (M : Nat) (E : Int)
    (hM : 0 < M) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s M E hM)) =
      .infinity s ∨
    (∃ m e h, UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s M E hM)) =
          .finite s m e h) ∨
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s M E hM)) = .zero s := by
  by_cases hov : 2048 ≤
      (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1
  · left
    rw [pack_finite_overflow_eq s M E hM hov,
      Zjson.Python.FloatGlue.unpack_packedInfinity]
  · by_cases hnorm : M.log2 + 1 = (1 + 52 : Nat)
    · have hpack := pack_finite_normal_eq s M E hM hov hnorm
      have hne := bias_ne_neg_one E hov
      have hcomp := unpack_packComponents_sign_cases s
        (BitVec.ofNat 11
          (E + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat)
        (BitVec.ofNat 52 M) hne
      rw [hpack]
      exact hcomp
    · have hpack := pack_finite_subnormal_eq s M E hM hov hnorm
      rw [hpack]
      exact unpack_packComponents_sign_cases s (0#11)
        (BitVec.ofNat 52 M) (by decide)

theorem model_le_zero_pack_zero_positive :
    Float.Model.le (0 : Float).toModel
      (Float.Model.pack (.zero .positive)) = true := by
  rw [Zjson.Python.FloatGlue.pack_zero_model]
  change Float.Model.le (0 : Float).toModel (0 : Float).toModel = true
  unfold Float.Model.le
  simp only [Zjson.Python.FloatGlue.unpack_zero_model]
  rfl

theorem unpack_pack_positive_nonneg {u : UnpackedFloat}
    (hu : u = .zero .positive ∨ u = .infinity .positive ∨
      ∃ M E hM, u = .finite .positive M E hM) :
    UnpackedFloat.le (.zero .positive) ((Float.Model.pack u).unpack) = true := by
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  rcases hu with rfl | rfl | ⟨M, E, hM, rfl⟩
  · simpa [UnpackedFloat.pack, unpack_packedZero] using
      unpacked_le_zero_positive_zero
  · simpa [UnpackedFloat.pack, Zjson.Python.FloatGlue.unpack_packedInfinity] using
      unpacked_le_zero_positive_infinity
  · rcases unpack_pack_finite_sign_cases .positive M E hM with hinf | hfin | hzero
    · simpa [hinf] using unpacked_le_zero_positive_infinity
    · rcases hfin with ⟨m, e, hm, heq⟩
      simpa [heq] using unpacked_le_zero_positive_finite m e hm
    · simpa [hzero] using unpacked_le_zero_positive_zero

theorem model_le_zero_pack_finite_positive (M : Nat) (E : Int)
    (hM : 0 < M) :
    Float.Model.le (0 : Float).toModel
      (Float.Model.pack (.finite .positive M E hM)) = true := by
  unfold Float.Model.le
  rw [Zjson.Python.FloatGlue.unpack_zero_model]
  exact unpack_pack_positive_nonneg (u := .finite .positive M E hM)
    (Or.inr (Or.inr ⟨M, E, hM, rfl⟩))

theorem float_le_zero_mul_abs_pow (f : Float)
    (hfin : Float.isFinite f = true) (k : Nat) (hk : k ≤ 9) :
    Float.le (0 : Float)
      (Float.mul (Float.abs f) (shortPow10F64 k)) = true := by
  rcases unpack_abs_nonneg hfin with hz | ⟨m1, e1, h1, ha⟩
  · rcases shortPow10F64_finite_pos k hk with ⟨m2, e2, h2, hb⟩
    have hres : UnpackedFloat.mul Format.binary64
        (Float.abs f).toModel.unpack (shortPow10F64 k).toModel.unpack =
        .zero .positive := by
      rw [hz, hb]
      unfold UnpackedFloat.mul
      rfl
    rw [float_le_eq_model_le]
    change Float.Model.le (0 : Float).toModel
      (Float.Model.mul (Float.abs f).toModel
        (shortPow10F64 k).toModel) = true
    unfold Float.Model.mul
    rw [hres]
    exact model_le_zero_pack_zero_positive
  · rcases shortPow10F64_finite_pos k hk with ⟨m2, e2, h2, hb⟩
    have hmulEq : UnpackedFloat.mul Format.binary64
        (Float.abs f).toModel.unpack (shortPow10F64 k).toModel.unpack =
        UnpackedFloat.roundWithAccuracy Format.binary64 .positive
          (m1 * m2) (e1 + e2) Accuracy.exact := by
      rw [ha, hb]
      unfold UnpackedFloat.mul
      rfl
    rw [float_le_eq_model_le]
    change Float.Model.le (0 : Float).toModel
      (Float.Model.mul (Float.abs f).toModel
        (shortPow10F64 k).toModel) = true
    unfold Float.Model.mul
    rw [hmulEq]
    rcases roundWithAccuracy_zero_or_finite .positive (m1 * m2) (e1 + e2)
        Accuracy.exact with hzero | ⟨M, E, hM, heq⟩
    · rw [hzero]
      exact model_le_zero_pack_zero_positive
    · rw [heq]
      exact model_le_zero_pack_finite_positive M E hM

theorem unpack_pack_negative_cases {u : UnpackedFloat}
    (hu : u = .zero .negative ∨
      ∃ M E hM, u = .finite .negative M E hM) :
    (Float.Model.pack u).unpack = .zero .negative ∨
    (Float.Model.pack u).unpack = .infinity .negative ∨
    ∃ M E hM, (Float.Model.pack u).unpack = .finite .negative M E hM := by
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  rcases hu with rfl | ⟨M, E, hM, rfl⟩
  · left
    unfold UnpackedFloat.pack
    exact unpack_packedZero
  · rcases unpack_pack_finite_sign_cases .negative M E hM with hinf | hfin | hzero
    · exact Or.inr (Or.inl hinf)
    · rcases hfin with ⟨m, e, hm, heq⟩
      exact Or.inr (Or.inr ⟨m, e, hm, heq⟩)
    · exact Or.inl hzero

theorem unpack_negative_beq_half_false {u : UnpackedFloat}
    (hu : u = .zero .negative ∨ u = .infinity .negative ∨
      ∃ M E hM, u = .finite .negative M E hM) :
    u.beq (.finite .positive (2^52) (-53) (by decide)) = false := by
  rcases hu with rfl | rfl | ⟨M, E, hM, rfl⟩ <;>
    (unfold UnpackedFloat.beq UnpackedFloat.compare; rfl)

theorem unpacked_sub_ofNat_two_pow52 (m k : Nat) (hm : 0 < m)
    (hk0 : 0 < k) (hmBound : m < 2^(52 + k)) :
    UnpackedFloat.sub Format.binary64
        (.finite .positive m (-(k : Int)) hm)
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      UnpackedFloat.round Format.binary64 .negative
        (((2^52 : Nat) <<< k) - m) (-(k : Int)) := by
  have hmin : min (-(k : Int)) (0 : Int) = -(k : Int) :=
    Int.min_eq_left (by omega)
  have h0 : ((-(k : Int)) - (-(k : Int))).toNat = 0 := by simp
  have hkcast : ((0 : Int) - (-(k : Int))).toNat = k := by
    have h : (0 : Int) - (-(k : Int)) = (k : Int) := by omega
    rw [h, Int.toNat_natCast]
  have hpowShift : (2^52 : Nat) <<< k = 2^(52 + k) := by
    rw [Nat.shiftLeft_eq, ← Nat.pow_add]
  have hmLtShift : m < (2^52 : Nat) <<< k := by
    rw [hpowShift]
    exact hmBound
  have hneg : ((m : Int) - (((2^52 : Nat) <<< k : Nat) : Int)) < 0 := by
    have hI : (m : Int) < (((2^52 : Nat) <<< k : Nat) : Int) :=
      Int.ofNat_lt.mpr hmLtShift
    omega
  have hnegEq : -((m : Int) - (((2^52 : Nat) <<< k : Nat) : Int)) =
      ((((2^52 : Nat) <<< k) - m : Nat) : Int) := by
    rw [Int.natCast_sub (Nat.le_of_lt hmLtShift)]
    omega
  have hto : (-((m : Int) - (((2^52 : Nat) <<< k : Nat) : Int))).toNat =
      (((2^52 : Nat) <<< k) - m) := by
    rw [hnegEq, Int.toNat_natCast]
  rw [unpacked_sub_finite_positive_eq m (2^52) (-(k : Int)) 0 hm
    (Nat.two_pow_pos 52)]
  rw [hmin, h0, hkcast, Nat.shiftLeft_zero]
  rw [unpacked_normalize_negative_eq_round
    ((m : Int) - (((2^52 : Nat) <<< k : Nat) : Int)) (-(k : Int)) hneg]
  simpa only [hto]

theorem float_beq_sub_ofNat_two_pow52_half_false
    (x : Float) (m k : Nat) (hm : 0 < m) (hk0 : 0 < k)
    (hmBound : m < 2^(52 + k))
    (hx : x.toModel.unpack = .finite .positive m (-(k : Int)) hm) :
    Float.beq (Float.sub x (Float.ofNat (2^52))) (0.5 : Float) = false := by
  have h2p52unp : (Float.ofNat (2^52)).toModel.unpack =
      .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
    rw [float_ofNat_toModel_unpack (2^52) (by decide), ofNat_two_pow52_unpack]
  have hsubModel : (Float.sub x (Float.ofNat (2^52))).toModel =
      Float.Model.pack (UnpackedFloat.round Format.binary64 .negative
        (((2^52 : Nat) <<< k) - m) (-(k : Int))) := by
    show Float.Model.sub x.toModel (Float.ofNat (2^52)).toModel = _
    unfold Float.Model.sub
    rw [hx, h2p52unp, unpacked_sub_ofNat_two_pow52 m k hm hk0 hmBound]
  have hneg : (Float.Model.pack (UnpackedFloat.round Format.binary64 .negative
        (((2^52 : Nat) <<< k) - m) (-(k : Int)))).unpack =
      .zero .negative ∨
      (Float.Model.pack (UnpackedFloat.round Format.binary64 .negative
        (((2^52 : Nat) <<< k) - m) (-(k : Int)))).unpack =
          .infinity .negative ∨
      ∃ M E hM, (Float.Model.pack (UnpackedFloat.round Format.binary64
        .negative (((2^52 : Nat) <<< k) - m) (-(k : Int)))).unpack =
          .finite .negative M E hM := by
    apply unpack_pack_negative_cases
    rcases round_zero_or_finite .negative (((2^52 : Nat) <<< k) - m)
        (-(k : Int)) with hz | ⟨M, E, hM, heq⟩
    · exact Or.inl hz
    · exact Or.inr ⟨M, E, hM, heq⟩
  have hhalf := half_unpack
  unfold Float.beq
  change Float.Model.beq (Float.sub x (Float.ofNat (2^52))).toModel
    (0.5 : Float).toModel = false
  unfold Float.Model.beq
  change UnpackedFloat.beq
    (Float.sub x (Float.ofNat (2^52))).toModel.unpack
    (0.5 : Float).toModel.unpack = false
  rw [hsubModel, hhalf]
  exact unpack_negative_beq_half_false hneg

end Zjson.Theory.ZigSubset.Encoder
