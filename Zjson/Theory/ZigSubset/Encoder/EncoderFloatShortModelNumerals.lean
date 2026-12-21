/-
`Float.ofNat` and `Float.toUInt64` numeral helpers for the short-form residual proofs.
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

theorem float_add_ofNat_one_eq (K : Nat) (hK : K < 2^52) :
    Float.add (Float.ofNat K) (1.0 : Float) = Float.ofNat (K + 1) := by
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst K
    decide
  · have hK53 : K < 2^53 := by omega
    have hKlog : K.log2 ≤ 51 := by
      have hlt := (Nat.log2_lt (n := K) (by omega)).mpr hK
      omega
    obtain ⟨hposK, hformK⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula K hKpos hK53
    have h1unp : (1.0 : Float).toModel.unpack =
        .finite .positive (2^52) (-52) (by decide) := by
      have h1bits : (1.0 : Float) = Float.ofBits 0x3FF0000000000000 :=
        zigF64LiteralDenotation_proved.one
      rw [h1bits]
      simpa [Zjson.Python.FloatGlue.oneUnpacked] using
        Zjson.Python.FloatGlue.powerOfTen_zero_unpack
    have hmin : min ((K.log2 : Int) - 52) (-52 : Int) = -52 := by
      apply Int.min_eq_right
      have hL0 : (0 : Int) ≤ (K.log2 : Int) := Int.natCast_nonneg _
      omega
    have hshK : (((K.log2 : Int) - 52) - (-52 : Int)).toNat = K.log2 := by
      have hsub : ((K.log2 : Int) - 52) - (-52 : Int) = (K.log2 : Int) := by
        omega
      rw [hsub, Int.toNat_natCast]
    have hsh0 : ((-52 : Int) - (-52 : Int)).toNat = 0 := by simp
    have hshKComp : (K <<< (52 - K.log2)) <<< K.log2 = K <<< 52 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc,
        ← Nat.pow_add, show 52 - K.log2 + K.log2 = 52 by omega]
    have hExpK : ((K.log2 : Int) - 52) - (K.log2 : Int) = -52 := by omega
    have hsumNat : K <<< 52 + 2^52 = (K + 1) <<< 52 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul]
    have hsumInt : ((K <<< 52 : Nat) : Int) + ((2^52 : Nat) : Int) =
        (((K + 1) <<< 52 : Nat) : Int) := by
      rw [← Int.natCast_add, hsumNat]
    have haddUnp : UnpackedFloat.add Format.binary64
        (.finite .positive (K <<< (52 - K.log2)) ((K.log2 : Int) - 52) hposK)
        (.finite .positive (2^52) (-52) (by decide)) =
        UnpackedFloat.round Format.binary64 .positive ((K + 1) <<< 52) (-52) := by
      rw [unpacked_add_finite_positive_eq (K <<< (52 - K.log2)) (2^52)
        ((K.log2 : Int) - 52) (-52) hposK (by decide)]
      rw [hmin, hshK, hsh0, hshKComp, Nat.shiftLeft_zero, hsumInt]
      exact unpacked_normalize_positive_eq_round ((K + 1) <<< 52) (-52)
        (Nat.shiftLeft_pos_iff.mpr (Nat.succ_pos K))
    have hroundEq : UnpackedFloat.round Format.binary64 .positive
        ((K + 1) <<< 52) (-52) =
        UnpackedFloat.ofNat Format.binary64 (K + 1) := by
      let L := (K + 1).log2
      have hLle : L ≤ 52 := by
        have hlt := (Nat.log2_lt (n := K + 1) (by omega)).mpr
          (show K + 1 < 2^53 by omega)
        dsimp [L]
        omega
      let M2 := (K + 1) <<< (52 - L)
      have hM2pos : 0 < M2 := Nat.shiftLeft_pos_iff.mpr (Nat.succ_pos K)
      have hLpos : 0 < K + 1 := Nat.succ_pos K
      have hK153 : K + 1 < 2^53 := by omega
      have hn : (K + 1) <<< 52 = M2 * 2^L := by
        dsimp [M2]
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add,
          show 52 - L + L = 52 by omega]
      have htot : Float.Model.totalExponent (M2 * 2^L) (-52) =
          (L : Int) + 1 := by
        unfold Float.Model.totalExponent
        rw [← hn, Nat.shiftLeft_eq,
          Zjson.Python.FloatGlue.log2_mul_two_pow (Nat.succ_ne_zero K)]
        dsimp [L]
        omega
      have hTtarget : Format.targetExponent Format.binary64
          (Float.Model.totalExponent (M2 * 2^L) (-52)) = (L : Int) - 52 := by
        unfold Format.targetExponent
        rw [htot]
        have hb : Format.binary64.mantissaBits = 53 := by decide
        have hminEx : Format.binary64.minExponent = -1074 := by decide
        rw [hb, hminEx]
        have hmain : (L : Int) + 1 - ((53 : Nat) : Int) = (L : Int) - 52 := by
          omega
        rw [hmain]
        apply Int.max_eq_left
        have hL0 : (0 : Int) ≤ (L : Int) := Int.natCast_nonneg _
        omega
      have hTtargetK : Format.targetExponent Format.binary64
          (Float.Model.totalExponent ((K + 1) <<< 52) (-52)) =
            (L : Int) - 52 := by
        rw [hn]
        exact hTtarget
      have hcanon : Format.targetExponent Format.binary64
          (Float.Model.totalExponent M2 ((L : Int) - 52)) =
            (L : Int) - 52 := by
        dsimp [M2, L]
        exact Zjson.Python.FloatGlue.targetExponent_shifted (K + 1) hLpos hK153
      have hdecr : UnpackedFloat.decreaseExponent
          ((K + 1) <<< 52) (-52) ((L : Int) - 52) =
          ((K + 1) <<< 52, -52) := by
        unfold UnpackedFloat.decreaseExponent
        have hsub : (-52 : Int) - ((L : Int) - 52) = -(L : Int) := by
          omega
        have hsh : ((-52 : Int) - ((L : Int) - 52)).toNat = 0 := by
          rw [hsub]
          exact Int.toNat_eq_zero.mpr
            (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg L))
        rw [hsh]
        simp only [Nat.shiftLeft_zero, Int.ofNat_zero, Int.sub_zero]
      unfold UnpackedFloat.round
      rw [hTtargetK]
      dsimp only
      rw [hdecr]
      dsimp only
      have hroundWA := Zjson.Python.FloatGlue.roundWithAccuracy_shift_right
        Sign.positive M2 L (-52) ((L : Int) - 52) hM2pos hTtarget (by omega)
        hcanon
      have hroundWA' : UnpackedFloat.roundWithAccuracy Format.binary64
          .positive ((K + 1) <<< 52) (-52) Accuracy.exact =
          .finite .positive M2 ((L : Int) - 52) hM2pos := by
        rw [← hn] at hroundWA
        exact hroundWA
      rw [hroundWA']
      obtain ⟨hpos2, hof⟩ :=
        Zjson.Python.FloatGlue.ofNat_unpacked_formula (K + 1) hLpos hK153
      rw [hof]
    have hK153 : K + 1 < 2^53 := by omega
    apply float_eq_of_toModel_eq
    show Float.Model.add (Float.ofNat K).toModel (1.0 : Float).toModel =
      (Float.ofNat (K + 1)).toModel
    unfold Float.Model.add
    calc Float.Model.pack (UnpackedFloat.add Format.binary64
            (Float.ofNat K).toModel.unpack (1.0 : Float).toModel.unpack)
        = Float.Model.pack (UnpackedFloat.add Format.binary64
            (.finite .positive (K <<< (52 - K.log2))
                ((K.log2 : Int) - 52) hposK)
            (.finite .positive (2^52) (-52) (by decide))) := by
            rw [float_ofNat_toModel_unpack K hK53, hformK, h1unp]
      _ = Float.Model.pack (UnpackedFloat.round Format.binary64 .positive
            ((K + 1) <<< 52) (-52)) := by rw [haddUnp]
      _ = Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (K + 1)) := by
            rw [hroundEq]
      _ = (Float.ofNat (K + 1)).toModel :=
            (float_ofNat_toModel_pack (K + 1) hK153).symm

theorem exists_ofNat_of_finite_ge_shift_le_max {x : Float}
    (hfin : Float.isFinite x = true)
    (hge : Float.le (4503599627370496.0 : Float) x = true)
    (hle : Float.le x 9007199254740992.0 = true) :
    ∃ m : Nat, 2^52 ≤ m ∧ m ≤ 2^53 ∧ x = Float.ofNat m := by
  have hfin' : x.toModel.unpack.isFinite = true := hfin
  cases hxunp : x.toModel.unpack with
  | notANumber =>
      rw [hxunp] at hfin'
      simp [Float.Model.UnpackedFloat.isFinite] at hfin'
  | infinity s =>
      rw [hxunp] at hfin'
      cases s <;> simp [Float.Model.UnpackedFloat.isFinite] at hfin'
  | zero s =>
      have hge' := hge
      rw [float_le_eq_model_le] at hge'
      unfold Float.Model.le at hge'
      rw [shift_literal_unpack, hxunp] at hge'
      cases s <;>
        simp [Float.Model.UnpackedFloat.le, Float.Model.UnpackedFloat.compare] at hge'
  | finite s m e hm =>
      cases s with
      | negative =>
          exfalso
          have hge' := hge
          rw [float_le_eq_model_le] at hge'
          unfold Float.Model.le at hge'
          rw [shift_literal_unpack, hxunp] at hge'
          simp [Float.Model.UnpackedFloat.le,
            Float.Model.UnpackedFloat.compare] at hge'
      | positive =>
          have hge' : ((compare (0 : Int) e).then
              (compare (2^52) m)).isLE = true := by
            have h := hge
            rw [float_le_eq_model_le] at h
            unfold Float.Model.le at h
            rw [shift_literal_unpack, hxunp] at h
            rw [unpacked_le_finite_pos_finite_pos] at h
            exact h
          have hle' : ((compare e 1).then
              (compare m (2^52))).isLE = true := by
            have h := hle
            rw [float_le_eq_model_le] at h
            unfold Float.Model.le at h
            rw [hxunp, max_literal_unpack] at h
            rw [unpacked_le_finite_pos_finite_pos] at h
            exact h
          have he0 : 0 ≤ e := by
            by_cases hge0 : 0 ≤ e
            · exact hge0
            · exfalso
              have hneg : e < 0 := by omega
              have hgt : compare (0 : Int) e = Ordering.gt :=
                Int.compare_eq_gt.mpr hneg
              rw [hgt] at hge'
              have hfalse : ((Ordering.gt.then
                  (compare (2^52) m)).isLE) = false := by simp
              rw [hfalse] at hge'
              cases hge'
          have he_le1 : e ≤ 1 := by
            by_cases hle1 : e ≤ 1
            · exact hle1
            · exfalso
              have hgt : 1 < e := by omega
              have hgtc : compare e 1 = Ordering.gt :=
                Int.compare_eq_gt.mpr hgt
              rw [hgtc] at hle'
              have hfalse : ((Ordering.gt.then
                  (compare m (2^52))).isLE) = false := by simp
              rw [hfalse] at hle'
              cases hle'
          have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
              (.finite .positive m e hm) := by
            have hc := Zjson.Python.FloatGlue.canonical_unpack
              x.toModel.toBits.toBitVec
            change Zjson.Python.FloatGlue.CanonicalBinary64
              (x.toModel.unpack) at hc
            rw [hxunp] at hc
            exact hc
          rcases hcanon with ⟨hlog, hlo, hhi⟩ | ⟨hlog, heq⟩
          · have he_cases : e = 0 ∨ e = 1 := by omega
            rcases he_cases with he0eq | he1eq
            · have hlogdata := (Nat.log2_eq_iff (Nat.ne_of_gt hm)).mp hlog
              refine ⟨m, hlogdata.1, ?_, ?_⟩
              · have hpow : 2^(52 + 1) = 2^53 := by decide
                rw [hpow] at hlogdata
                exact Nat.le_of_lt hlogdata.2
              · have hxunp' : x.toModel.unpack =
                    .finite .positive m 0 hm := by
                  rw [hxunp, he0eq]
                have hofunp : (Float.ofNat m).toModel.unpack =
                    .finite .positive m 0 hm :=
                  ofNat_unpack_positive_log2_52 hlog hm
                apply float_eq_of_toModel_eq
                calc x.toModel = Float.Model.pack x.toModel.unpack :=
                      (Zjson.Python.FloatGlue.model_pack_unpack x.toModel).symm
                  _ = Float.Model.pack (Float.ofNat m).toModel.unpack := by
                        rw [hxunp', hofunp]
                  _ = (Float.ofNat m).toModel :=
                        Zjson.Python.FloatGlue.model_pack_unpack _
            · have hle_nat : (compare m (2^52)).isLE = true := by
                have hc : compare (1 : Int) 1 = Ordering.eq := by decide
                rw [he1eq, hc] at hle'
                simpa using hle'
              have hne : compare m (2^52) ≠ Ordering.gt :=
                (Ordering.isLE_iff_ne_gt).mp hle_nat
              have hm_le : m ≤ 2^52 := (Nat.compare_ne_gt).mp hne
              have hmge : 2^52 ≤ m :=
                ((Nat.log2_eq_iff (Nat.ne_of_gt hm)).mp hlog).1
              have hm_eq : m = 2^52 := by omega
              refine ⟨2^53, by decide, by decide, ?_⟩
              apply float_eq_of_toModel_eq
              have hxunp2 : x.toModel.unpack =
                  .finite .positive (2^52) 1 (by decide) := by
                subst e
                subst m
                simpa using hxunp
              calc x.toModel = Float.Model.pack x.toModel.unpack :=
                    (Zjson.Python.FloatGlue.model_pack_unpack x.toModel).symm
                _ = Float.Model.pack (Float.ofNat (2^53)).toModel.unpack := by
                      rw [hxunp2, ofNat_two_pow53_unpack]
                _ = (Float.ofNat (2^53)).toModel :=
                      Zjson.Python.FloatGlue.model_pack_unpack _
          · rw [heq] at he0
            omega

theorem float_toUInt64_ofNat_le (m : Nat) (hm : m ≤ 2^53) :
    Float.toUInt64 (Float.ofNat m) = UInt64.ofNat m := by
  by_cases hlt : m < 2^53
  · exact float_toUInt64_ofNat m hlt
  · have heq : m = 2^53 := by omega
    subst m
    show (Float.ofNat (2^53)).toModel.unpack.toUInt64 =
      UInt64.ofNat (2^53)
    rw [ofNat_two_pow53_unpack]
    unfold UnpackedFloat.toUInt64 UnpackedFloat.toInt
    dsimp only
    have hrti : UnpackedFloat.roundToInt Sign.positive (2^52) 1 =
        ((2^53 : Nat) : Int) := by
      unfold UnpackedFloat.roundToInt
      unfold UnpackedFloat.decreaseExponent
      have hsh : ((1 : Int) - 0).toNat = 1 := by decide
      rw [hsh]
      dsimp only
      have hpow : (2^52 : Nat) <<< 1 = 2^53 := by
        rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]
      rw [hpow]
      have he : (1 : Int) - ((1 : Nat) : Int) = 0 := by omega
      rw [he]
      unfold UnpackedFloat.shiftToExponent
      have hzero : ((0 : Int) - 0).toNat = 0 := by decide
      rw [hzero]
      dsimp only
      change (Sign.apply Sign.positive
        (Nat.repeat ExtendedMantissa.shiftRightOne 0
          ({ mantissa := 2^53, roundBit := false, stickyBit := false } :
            ExtendedMantissa)).mantissa) = ((2^53 : Nat) : Int)
      simp [Nat.repeat, Sign.apply]
    rw [hrti]
    have hto : (((2^53 : Nat) : Int)).toNat = 2^53 := Int.toNat_natCast _
    rw [hto]
    apply UInt64.ofNatClamp_eq_ofNat
    show 2^53 < UInt64.size
    rw [show UInt64.size = 2^64 from rfl]
    decide

end Zjson.Theory.ZigSubset.Encoder
