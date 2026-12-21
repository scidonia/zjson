/-
Rounding integrality and range helpers for the short-form residual proofs.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModelArith
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModelPack
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModelNumerals

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

theorem unpack_oneE15 :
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

theorem float_abs_lt_shift_of_lt_oneE15 {f : Float}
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

theorem shortRoundToInteger_eq_ofNat_of_lt_shift {x : Float}
    (hfin : Float.isFinite x = true) (hle : Float.le 0 x = true)
    (hlt : Float.lt x 4503599627370496.0 = true) :
    ∃ m : Nat, m ≤ 2^52 ∧ shortRoundToInteger x = Float.ofNat m := by
  have hcases : x.toModel.unpack = .zero .positive ∨
      x.toModel.unpack = .zero .negative ∨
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
        cases s
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    | finite s m e hm =>
        cases s with
        | positive => exact Or.inr (Or.inr ⟨m, e, hm, rfl⟩)
        | negative =>
            exfalso
            have hle' := hle
            rw [float_le_eq_model_le] at hle'
            unfold Float.Model.le at hle'
            rw [Zjson.Python.FloatGlue.unpack_zero_model, h] at hle'
            simp [Float.Model.UnpackedFloat.le,
              Float.Model.UnpackedFloat.compare] at hle'
  rcases hcases with hz | hzn | ⟨m, e, hm, hu⟩
  · have hx : x = (0 : Float) := by
      have hxu : x.toModel = Float.Model.pack (.zero .positive) := by
        rw [← Zjson.Python.FloatGlue.model_pack_unpack x.toModel, hz]
      exact float_eq_of_toModel_eq
        (hxu.trans Zjson.Python.FloatGlue.pack_zero_model)
    refine ⟨0, by decide, ?_⟩
    rw [hx, float_ofNat_zero_eq_zero]
    decide
  · have hx : x = (-0.0 : Float) := by
      have hxu : x.toModel = Float.Model.pack (.zero .negative) := by
        rw [← Zjson.Python.FloatGlue.model_pack_unpack x.toModel, hzn]
      exact float_eq_of_toModel_eq
        (hxu.trans Zjson.Python.FloatGlue.pack_negZero_model)
    refine ⟨0, by decide, ?_⟩
    rw [hx, float_ofNat_zero_eq_zero]
    decide
  · have hcanon : Zjson.Python.FloatGlue.CanonicalBinary64
        (.finite .positive m e hm) := by
      have hc := Zjson.Python.FloatGlue.canonical_unpack
        x.toModel.toBits.toBitVec
      change Zjson.Python.FloatGlue.CanonicalBinary64
        (x.toModel.unpack) at hc
      rw [hu] at hc
      exact hc
    have hlt' : UnpackedFloat.lt (.finite .positive m e hm)
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) = true := by
      have h := hlt
      rw [float_lt_eq_model_lt] at h
      unfold Float.Model.lt at h
      rw [hu, shift_literal_unpack] at h
      exact h
    have he_le : e ≤ -1 := by
      rcases hcanon with ⟨hlog, hlo, hhi⟩ | ⟨hlog, heq⟩
      · have hmge : 2^52 ≤ m :=
          ((Nat.log2_eq_iff (Nat.ne_of_gt hm)).mp hlog).1
        have hltOrd : ((((compare e 0).then
            (compare m (2^52))) == Ordering.lt)) = true := by
          have h := hlt'
          rw [unpacked_lt_finite_pos_finite_pos] at h
          exact h
        have hord : ((compare e 0).then
            (compare m (2^52))) = Ordering.lt := by
          cases h : ((compare e 0).then (compare m (2^52))) <;>
            simp_all
        rcases (Ordering.then_eq_lt).mp hord with h1 | ⟨h1, h2⟩
        · have := (Int.compare_eq_lt).mp h1
          omega
        · have := (Nat.compare_eq_lt).mp h2
          omega
      · rw [heq]
        decide
    let k := (-e).toNat
    have hkInt : (k : Int) = -e := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hk0 : 0 < k := by
      have : (0 : Int) < -e := by omega
      have hkne : k ≠ 0 := by
        intro hzero
        have : (k : Int) = 0 := by rw [hzero]; rfl
        omega
      omega
    have hkB : m < 2^(52 + k) := by
      rcases hcanon with ⟨hlog, hlo, hhi⟩ | ⟨hlog, heq⟩
      · have hm53 : m < 2^53 := by
          have h := (Nat.log2_eq_iff (Nat.ne_of_gt hm)).mp hlog
          have hpow : 2^(52 + 1) = 2^53 := by decide
          rw [hpow] at h
          exact h.2
        have hpowle : 2^53 ≤ 2^(52 + k) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hm52 : m < 2^52 :=
          (Nat.log2_lt (n := m) (by omega)).mp hlog
        have hpowle : 2^52 ≤ 2^(52 + k) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hek : e = -(k : Int) := by omega
    have hu' : x.toModel.unpack = .finite .positive m (-(k : Int)) hm := by
      rw [hu, hek]
    have hxadd_model : (Float.add x (4503599627370496.0 : Float)).toModel =
        Float.Model.pack (UnpackedFloat.round Format.binary64 .positive
          (m + 2^(52 + k)) (-(k : Int))) := by
      show Float.Model.add x.toModel
        (4503599627370496.0 : Float).toModel = _
      unfold Float.Model.add
      rw [hu', shift_literal_unpack]
      rw [unpacked_add_shift_eq_round m k hm hk0 hkB]
    rcases round_add_shift_form m k hk0 hkB with
      ⟨R, hRcases, hRlo, hRhi, hbranch⟩
    let p := Float.sub (Float.add x (4503599627370496.0 : Float))
      (4503599627370496.0 : Float)
    have hshort : shortRoundToInteger x =
        if Float.beq (Float.sub x p) (0.5 : Float) then
          Float.add p (1.0 : Float) else p := by
      simp [shortRoundToInteger, hlt, p]
    rcases hbranch with ⟨hRlt, hRpos, hroundEq⟩ | ⟨hReq, hroundEq⟩
    · have hRlog : R.log2 = 52 := by
        have hRne : R ≠ 0 := by omega
        apply (Nat.log2_eq_iff hRne).mpr
        refine ⟨hRlo, ?_⟩
        have hpow : 2^(52 + 1) = 2^53 := by decide
        rw [hpow]
        exact hRlt
      have haddUnp : (Float.add x (4503599627370496.0 : Float)).toModel.unpack =
          .finite .positive R 0 hRpos := by
        rw [hxadd_model, Zjson.Python.FloatGlue.model_unpack_pack_apply]
        have hcanonR : Zjson.Python.FloatGlue.CanonicalBinary64
            (.finite .positive R 0 hRpos) := by
          left
          exact ⟨hRlog, by decide, by decide⟩
        rw [hroundEq]
        exact Zjson.Python.FloatGlue.unpack_pack_of_canonical hcanonR
      have hp_model : p.toModel =
          Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (R - 2^52)) := by
        show Float.Model.sub
          (Float.add x (4503599627370496.0 : Float)).toModel
          (4503599627370496.0 : Float).toModel = _
        unfold Float.Model.sub
        rw [haddUnp, shift_literal_unpack]
        have hsubEq : UnpackedFloat.sub Format.binary64
            (.finite .positive R 0 hRpos)
            (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
            UnpackedFloat.ofNat Format.binary64 (R - 2^52) := by
          rw [UnpackedFloat.sub]
          have hmin0 : min (0 : Int) 0 = 0 := rfl
          simp only [hmin0, UnpackedFloat.decreaseExponent, Int.sub_self,
            Int.toNat_zero, Nat.shiftLeft_zero, Int.sub_zero, Int.zero_sub,
            Sign.apply]
          have hcast : ((R - 2^52 : Nat) : Int) =
              (R : Int) - ((2^52 : Nat) : Int) :=
            Int.natCast_sub (show 2^52 ≤ R by omega)
          rw [← hcast]
          rfl
        rw [hsubEq]
      have hp_eq : p = Float.ofNat (R - 2^52) :=
        float_eq_ofNat_of_model_pack (by omega) hp_model
      by_cases hbeq : Float.beq (Float.sub x p) (0.5 : Float) = true
      · refine ⟨(R - 2^52) + 1, by omega, ?_⟩
        rw [hshort, if_pos hbeq, hp_eq]
        exact float_add_ofNat_one_eq (R - 2^52) (by omega)
      · have hbeqF : Float.beq (Float.sub x p) (0.5 : Float) = false := by
          cases h : Float.beq (Float.sub x p) (0.5 : Float) with
          | false => rfl
          | true => exact absurd h hbeq
        refine ⟨R - 2^52, by omega, ?_⟩
        rw [hshort, hbeqF]
        simp only [Bool.false_eq_true, if_false]
        exact hp_eq
    · have haddUnp : (Float.add x (4503599627370496.0 : Float)).toModel.unpack =
          .finite .positive (2^52) 1 (by decide) := by
        rw [hxadd_model, Zjson.Python.FloatGlue.model_unpack_pack_apply]
        have hcanonR : Zjson.Python.FloatGlue.CanonicalBinary64
            (.finite .positive (2^52) 1 (by decide)) := by
          left
          exact ⟨Nat.log2_two_pow, by decide, by decide⟩
        rw [hroundEq]
        exact Zjson.Python.FloatGlue.unpack_pack_of_canonical hcanonR
      have hp_model : p.toModel =
          Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (2^52)) := by
        show Float.Model.sub
          (Float.add x (4503599627370496.0 : Float)).toModel
          (4503599627370496.0 : Float).toModel = _
        unfold Float.Model.sub
        rw [haddUnp, shift_literal_unpack]
        have hsubEq : UnpackedFloat.sub Format.binary64
            (.finite .positive (2^52) 1 (by decide))
            (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
            UnpackedFloat.ofNat Format.binary64 (2^52) := by
          rw [UnpackedFloat.sub]
          have hmin0 : min (1 : Int) 0 = 0 := by decide
          have hsh1 : ((1 : Int) - 0).toNat = 1 := by decide
          have hsh2 : ((0 : Int) - 0).toNat = 0 := by decide
          have htoOne : (1 : Int).toNat = 1 := by decide
          have htoZero : (0 : Int).toNat = 0 := by decide
          simp only [hmin0, UnpackedFloat.decreaseExponent, hsh1, hsh2,
            htoOne, htoZero, Nat.shiftLeft_zero, Int.toNat_zero,
            Int.toNat_natCast, Int.sub_self, Int.zero_sub, Int.sub_zero,
            Sign.apply]
          have hpow : (2^52 : Nat) <<< 1 = 2^53 := by
            rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]
          rw [hpow]
          have hsub : ((2^53 : Nat) : Int) - ((2^52 : Nat) : Int) =
              ((2^52 : Nat) : Int) := by
            rw [← Int.natCast_sub (show 2^52 ≤ 2^53 by decide)]
          rw [hsub]
          rfl
        rw [hsubEq]
      have hp_eq : p = Float.ofNat (2^52) :=
        float_eq_ofNat_of_model_pack (by decide) hp_model
      have hbeqF : Float.beq (Float.sub x p) (0.5 : Float) = false := by
        rw [hp_eq]
        exact float_beq_sub_ofNat_two_pow52_half_false x m k hm hk0 hkB hu'
      refine ⟨2^52, by decide, ?_⟩
      rw [hshort, hbeqF]
      simp only [Bool.false_eq_true, if_false]
      exact hp_eq

theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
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

theorem float_le_zero_abs {f : Float}
    (hfin : Float.isFinite f = true) :
    Float.le (0 : Float) (Float.abs f) = true := by
  rw [float_le_eq_model_le]
  unfold Float.Model.le
  rcases unpack_abs_nonneg hfin with hz | ⟨m, e, hm, hu⟩
  · rw [Zjson.Python.FloatGlue.unpack_zero_model, hz]
    rfl
  · rw [Zjson.Python.FloatGlue.unpack_zero_model, hu]
    rfl

end Zjson.Theory.ZigSubset.Encoder
