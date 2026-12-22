/-
Short-form source observation realization and model arithmetic obligations
for the shipped `writeShortFloat` branch.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortModelCore
import Zjson.Python.FloatGlue
import Zjson.Python.DumpsLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

theorem zigShortFormBytes_shortFormObservationRealization
    {ops : FloatPrimitiveOps} (hx3 : FloatX3CompilerBoundary ops) :
    ShortFormObservationRealization (zigShortFormBytes ops) := by
  apply zigShortForm_observation_of_obs
  intro f hfin
  obtain ⟨hassume, hop⟩ := hx3
  have hx3' : FloatX3CompilerBoundary ops := ⟨hassume, hop⟩
  have hfinAbs : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using Zjson.Python.FloatGlue.abs_isFinite f hfin
  dsimp only [ShortObsSourceMatches, zigShortObsFromOps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hop.abs_eq f, hop.beq_eq]
    exact bool_eq_decide_self _
  · rw [hop.abs_eq f, hop.lt_eq]
    exact bool_eq_decide_self _
  · rw [hop.le_eq, hop.abs_eq f]
    exact bool_eq_decide_self _
  · exact hop.signbit_eq f hfin
  · have hround : zigRoundToIntegerFromOps ops (ops.abs f) =
        shortRoundToInteger (Float.abs f) := by
      rw [hop.abs_eq f]
      exact zigRoundToInteger_eq_short_of_x3 hx3' (Float.abs f) hfinAbs
    rw [hround, hop.abs_eq f, hop.beq_eq]
    exact bool_eq_decide_self _
  · rw [hop.abs_eq f, hop.toUInt64_eq]
  · intro k hk1 hk9 hle9 hlt15 hfinScaled
    have hmul : ops.mul (ops.abs f) (zigPow10F64 k) =
        Float.mul (Float.abs f) (zigPow10F64 k) := by
      rw [hop.mul_eq, hop.abs_eq f]
    have hround : zigRoundToIntegerFromOps ops
          (ops.mul (ops.abs f) (zigPow10F64 k)) =
        shortRoundToInteger
          (Float.mul (Float.abs f) (zigPow10F64 k)) := by
      rw [hmul]
      exact zigRoundToInteger_eq_short_of_x3 hx3' _ hfinScaled
    dsimp only [zigCandidateObsFromOps]
    rw [hround]
    simp [hop.le_eq, hop.toUInt64_eq, hop.beq_eq, hop.div_eq,
      hop.ofUInt64_eq, hop.abs_eq]

theorem float_beq_true_iff_toModel_eq_of_finite {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true) :
    (Float.beq a b = true ↔ a.toModel = b.toModel ∨
      (a = 0 ∧ b = (-0.0 : Float)) ∨
      (a = (-0.0 : Float) ∧ b = 0)) := by
  have hnegzero : (-(0 : Float)) = (-0.0 : Float) := by decide
  have hiff := Float.beq_iff_ne_nan_and_eq (f := a) (f' := b)
  have hnanA : a ≠ Float.nan := by
    intro hnan
    rw [hnan] at ha
    rw [show Float.isFinite Float.nan = false from by decide] at ha
    cases ha
  have hnanB : b ≠ Float.nan := by
    intro hnan
    rw [hnan] at hb
    rw [show Float.isFinite Float.nan = false from by decide] at hb
    cases hb
  constructor
  · intro hbeq
    have hbeq' : a == b := hbeq
    rcases hiff.mp hbeq' with ⟨_, _, hcase⟩
    rcases hcase with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl ⟨h.1, h.2.trans hnegzero⟩)
    · exact Or.inr (Or.inr ⟨h.1.trans hnegzero, h.2⟩)
  · intro hcase
    apply hiff.mpr
    refine ⟨hnanA, hnanB, ?_⟩
    rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (float_eq_of_toModel_eq h)
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rw [← hnegzero] at h2
      exact h2
    · refine Or.inr (Or.inr ⟨?_, h2⟩)
      rw [← hnegzero] at h1
      exact h1

theorem float_ofNat_eq_iff_of_lt_two_pow53 {m m' : Nat}
    (hm : m < 2^53) (hm' : m' < 2^53) :
    Float.ofNat m = Float.ofNat m' ↔ m = m' := by
  constructor
  · intro h
    have h1 := congrArg Float.toUInt64 h
    rw [float_toUInt64_ofNat m hm, float_toUInt64_ofNat m' hm'] at h1
    have h2 := congrArg UInt64.toNat h1
    have hm64 : m < UInt64.size := by
      show m < 2^64
      have hbig : (2 : Nat)^53 < 2^64 := by decide
      omega
    have hm64' : m' < UInt64.size := by
      show m' < 2^64
      have hbig : (2 : Nat)^53 < 2^64 := by decide
      omega
    rw [UInt64.toNat_ofNat_of_lt' hm64,
      UInt64.toNat_ofNat_of_lt' hm64'] at h2
    exact h2
  · intro h
    subst h
    rfl

theorem shortRoundToInteger_below_eq_ofNat {x : Float}
    (hfin : Float.isFinite x = true)
    (hx0 : Float.le (0 : Float) x = true)
    (hlt : Float.lt x 4503599627370496.0 = true)
    (hlo : Float.le (1.0 : Float) (shortRoundToInteger x) = true)
    (hhi : Float.le (shortRoundToInteger x) 9007199254740992.0 = true) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ 2^53 ∧
      shortRoundToInteger x = Float.ofNat m := by
  rcases shortRoundToInteger_eq_ofNat_of_lt_shift hfin hx0 hlt with
    ⟨m0, hm0le, hround⟩
  have hm0_pos : 1 ≤ m0 := by
    by_cases hpos : 1 ≤ m0
    · exact hpos
    · exfalso
      have hm0zero : m0 = 0 := by omega
      rw [hm0zero] at hround
      rw [hround, float_ofNat_zero_eq_zero] at hlo
      have hfalse : Float.le (1.0 : Float) (0 : Float) = false := by decide
      rw [hfalse] at hlo
      cases hlo
  refine ⟨m0, hm0_pos, ?_, hround⟩
  have hle : (2 : Nat)^52 ≤ (2 : Nat)^53 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  omega

theorem float_eq_ofNat_of_range {f : Float}
    (hfin : Float.isFinite f = true)
    (hge : Float.le 4503599627370496.0 f = true)
    (hle : Float.le f 9007199254740992.0 = true) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ 2^53 ∧ f = Float.ofNat m ∧
      (Float.toUInt64 f).toNat = m := by
  rcases exists_ofNat_of_finite_ge_shift_le_max hfin hge hle with
    ⟨m, hm_ge, hm_le, hf_eq⟩
  refine ⟨m, ?_, hm_le, hf_eq, ?_⟩
  · omega
  · rw [hf_eq, float_toUInt64_ofNat_le m hm_le]
    exact UInt64.toNat_ofNat_of_lt' (by
      show m < UInt64.size
      rw [show UInt64.size = 2^64 from rfl]
      have hbig : (2^53 : Nat) < 2^64 := by decide
      omega)

theorem floatShortCandidateIntegrality_proved :
    FloatShortCandidateIntegrality := by
  unfold FloatShortCandidateIntegrality
  intro f k hfin hk9 hscaled hle1 hlemax
  let x := Float.mul (Float.abs f) (shortPow10F64 k)
  have hxEq : x = Float.mul (Float.abs f) (zigPow10F64 k) := by
    dsimp [x]
    rw [← zigPow10F64_eq_shortPow10F64_of_le9 k hk9]
  have hfinX : Float.isFinite x = true := by
    rw [hxEq]
    exact hscaled
  have hx0 : Float.le (0 : Float) x = true := by
    dsimp [x]
    exact float_le_zero_mul_abs_pow f hfin k hk9
  have hRounded : shortCandidateRounded f k = shortRoundToInteger x := rfl
  have hloX : Float.le (1.0 : Float) (shortRoundToInteger x) = true := by
    simpa [shortCandidateRounded, x] using hle1
  have hhiX : Float.le (shortRoundToInteger x) 9007199254740992.0 = true := by
    simpa [shortCandidateRounded, x] using hlemax
  by_cases hlt : Float.lt x 4503599627370496.0 = true
  · rcases shortRoundToInteger_below_eq_ofNat hfinX hx0 hlt hloX hhiX with
      ⟨m, hm1, hmle, hr⟩
    refine ⟨m, hm1, hmle, ?_, ?_⟩
    · rw [hRounded]
      exact hr
    · rw [hRounded, hr, float_toUInt64_ofNat_le m hmle]
      exact UInt64.toNat_ofNat_of_lt' (by
        show m < UInt64.size
        rw [show UInt64.size = 2^64 from rfl]
        have hbig : (2^53 : Nat) < 2^64 := by decide
        omega)
  · have hltF : Float.lt x 4503599627370496.0 = false := by
      cases h : Float.lt x 4503599627370496.0 with
      | false => rfl
      | true => exact absurd h hlt
    have hxeq : shortRoundToInteger x = x := by
      simp [shortRoundToInteger, hltF]
    have hhiX2 : Float.le x 9007199254740992.0 = true := by
      have h := hhiX
      rw [hxeq] at h
      exact h
    have hge : Float.le (4503599627370496.0 : Float) x = true := by
      exact Zjson.Python.DumpsLaws.S8.le_of_lt_false hfinX (by decide) hltF
    rcases float_eq_ofNat_of_range hfinX hge hhiX2 with
      ⟨m, hm1, hmle, hxof, hto⟩
    refine ⟨m, hm1, hmle, ?_, ?_⟩
    · rw [hRounded, hxeq, hxof]
    · rw [hRounded, hxeq, hxof]
      rw [hxof] at hto
      exact hto

theorem floatShortIntegerMatchCompleteness_proved :
    FloatShortIntegerMatchCompleteness := by
  unfold FloatShortIntegerMatchCompleteness
  intro f hfin hle9 hlt15 hbeq
  have hfinG : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using Zjson.Python.FloatGlue.abs_isFinite f hfin
  have hle0G : Float.le (0 : Float) (Float.abs f) = true :=
    float_le_zero_abs hfin
  have hltG : Float.lt (Float.abs f) (4503599627370496.0 : Float) = true :=
    float_abs_lt_shift_of_lt_oneE15 hfin hlt15
  rcases shortRoundToInteger_eq_ofNat_of_lt_shift hfinG hle0G hltG with
    ⟨m0, hm0le, hround0⟩
  have hm0_lt53 : m0 < 2^53 := by omega
  have hfinR : Float.isFinite (shortRoundToInteger (Float.abs f)) = true := by
    rw [hround0]
    exact float_ofNat_isFinite m0 hm0_lt53
  have hcases :=
    (float_beq_true_iff_toModel_eq_of_finite hfinR hfinG).mp hbeq
  have hgEq0 : Float.abs f = Float.ofNat m0 := by
    rcases hcases with hmodel | ⟨_, hneg⟩ | ⟨_, hzero⟩
    · have hmodel' : (Float.ofNat m0).toModel =
          (Float.abs f).toModel := by
        rw [← hround0]
        exact hmodel
      exact (float_eq_of_toModel_eq hmodel').symm
    · exfalso
      have h := hle9
      rw [hneg] at h
      have hfalse : Float.le (1e-9 : Float) (-0.0 : Float) = false := by
        decide
      rw [hfalse] at h
      cases h
    · exfalso
      have h := hle9
      rw [hzero] at h
      have hfalse : Float.le (1e-9 : Float) (0 : Float) = false := by
        decide
      rw [hfalse] at h
      cases h
  obtain ⟨m, hmEq, hmMin⟩ :=
    exists_least_nat (P := fun m => Float.abs f = Float.ofNat m) ⟨m0, hgEq0⟩
  have hsel : ShortIntegerSelected f m := ⟨hmEq, hmMin⟩
  have hm_lt52 : m < 2^52 :=
    shortIntegerSelected_lt_two_pow52 hfin hlt15 hsel
  refine ⟨m, hsel, hm_lt52, ?_⟩
  rw [hmEq, float_toUInt64_ofNat_le m (by omega)]
  exact UInt64.toNat_ofNat_of_lt' (by
    show m < UInt64.size
    rw [show UInt64.size = 2^64 from rfl]
    have hbig : (2^52 : Nat) < 2^64 := by decide
    omega)

theorem floatShortSourceHitConverse_proved :
    FloatShortSourceHitConverse := by
  unfold FloatShortSourceHitConverse
  intro f k hfin hk1 hk9 hle9 hlt15 hfinScaled hle1 hlemax hbeq
  rcases floatShortCandidateIntegrality_proved f k hfin hk9 hfinScaled
      hle1 hlemax with ⟨m, hm1, hmle53, hrEq, htoUt⟩
  have hm_le : m ≤ 9007199254740992 := by
    have h : (2 : Nat)^53 = 9007199254740992 := by decide
    rw [← h]
    exact hmle53
  have hto : Float.toUInt64 (shortCandidateRounded f k) =
      UInt64.ofNat m := by
    rw [hrEq]
    exact float_toUInt64_ofNat_le m hmle53
  have hdiv :
      Float.div
        (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k) =
      Float.ofModel (Float.Model.ofScientific m (-(k : Int))) := by
    rw [hto]
    exact floatDivPow10OfScientificIdentity_proved m k hm1 hmle53 hk1 hk9
  have hiff := Float.beq_iff_ne_nan_and_eq
    (f := Float.div
      (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
      (zigPow10F64 k))
    (f' := Float.abs f)
  have hbeq' : (Float.div
      (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
      (zigPow10F64 k)) == (Float.abs f) := hbeq
  have hmodel :
      (Float.div
        (UInt64.toFloat (Float.toUInt64 (shortCandidateRounded f k)))
        (zigPow10F64 k)).toModel = (Float.abs f).toModel := by
    rcases hiff.mp hbeq' with ⟨_, _, hcase⟩
    rcases hcase with h | ⟨_, hneg⟩ | ⟨_, hzero⟩
    · exact congrArg Float.toModel h
    · exfalso
      have hle := hle9
      rw [hneg] at hle
      have hfalse : Float.le (1e-9 : Float) (-0 : Float) = false := by
        decide
      rw [hfalse] at hle
      cases hle
    · exfalso
      have hle := hle9
      rw [hzero] at hle
      have hfalse : Float.le (1e-9 : Float) (0 : Float) = false := by
        decide
      rw [hfalse] at hle
      cases hle
  have hdm : DecimalModel (shortFormBytes false m k) (Float.abs f) := by
    unfold DecimalModel
    rw [Zjson.Python.DumpsLaws.S8.parseDecimal_shortFormBytes false m k]
    have hmodel' := hmodel
    rw [hdiv] at hmodel'
    simpa using hmodel'
  have htrips : ShortRoundTrips f k m := ⟨hm1, hm_le, hdm⟩
  rw [htoUt]
  exact htrips

#print axioms zigShortFormBytes_shortFormObservationRealization
#print axioms float_beq_true_iff_toModel_eq_of_finite
#print axioms float_ofNat_eq_iff_of_lt_two_pow53
#print axioms shortRoundToInteger_below_eq_ofNat
#print axioms float_eq_ofNat_of_range
#print axioms floatShortCandidateIntegrality_proved
#print axioms floatShortIntegerMatchCompleteness_proved
#print axioms floatShortSourceHitConverse_proved

end Zjson.Theory.ZigSubset.Encoder
