/-
`Float.Model` arithmetic and conversion lemmas behind the residual short-form
observations of `writeShortFloat` (`EncoderFloatShortObs`).

The shipped short-form search compares an integral rounded magnitude with its
binary64 value and converts between `Float` and `UInt64`.  This module proves
the model-level conversion naturality for exact binary64 integers below `2^53`
that `Float.Model` itself does not provide:

* `float_ofNat_toModel_unpack` exposes the canonical unpacked form of
  `Float.ofNat m` below `2^53`;
* `unpacked_ofNat_toUInt64` and `float_toUInt64_ofNat` show that truncating a
  canonical exact natural below `2^53` returns the `UInt64` of the same
  natural;
* `float_ofNat_eq_uint64_toFloat` and `uint64_toFloat_toUInt64` identify the
  `Nat → Float` and `UInt64 → Float` conversions on the same range and prove
  the `ofUInt64`/`toUInt64` round trip.

The remaining arithmetic obligations are stated with their exact content as
named predicates and classified at the end of the module; no opaque library
equation is assumed or proved here.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000


namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

/-! ## `Float` model-eta helper -/

private theorem float_ofModel_toModel (f : Float) :
    Float.ofModel f.toModel = f := by
  cases f
  rfl

/-! ## Canonical unpacked form of `Float.ofNat` -/

/-- Below `2^53`, `Float.ofNat m` unpacks to the canonical `UnpackedFloat.ofNat` form. -/
theorem float_ofNat_toModel_unpack (m : Nat) (hm : m < 2^53) :
    (Float.ofNat m).toModel.unpack =
      UnpackedFloat.ofNat Format.binary64 m := by
  rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
  unfold Float.Model.ofScientific
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  rw [← Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked m hm]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
    (Zjson.Python.FloatGlue.canonical_ofNat hm)

/-- The `roundToInt` of the canonical `binary64` form of a positive natural
below `2^53` is that natural. -/
theorem roundToInt_positive_ofNat (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    roundToInt Sign.positive (m <<< (52 - m.log2))
        ((m.log2 : Int) - 52) = (m : Int) := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  have he : ((m.log2 : Int) - 52) ≤ 0 := by omega
  unfold roundToInt
  dsimp only
  unfold decreaseExponent
  have hto0 : ((m.log2 : Int) - 52).toNat = 0 := by
    rw [Int.toNat_eq_zero]
    omega
  have hsub : ((m.log2 : Int) - 52) - ((0 : Nat) : Int) = (m.log2 : Int) - 52 := by
    omega
  simp only [hto0, hsub, Int.sub_zero]
  unfold shiftToExponent ExtendedMantissa.ofMantissaAndAccuracy
  have hshift : (0 - ((m.log2 : Int) - 52)).toNat = 52 - m.log2 := by
    have : (0 - ((m.log2 : Int) - 52)) = ((52 - m.log2 : Nat) : Int) := by
      omega
    rw [this, Int.toNat_natCast]
  simp only [hshift]
  have hgoal :
      Nat.repeat ExtendedMantissa.shiftRightOne (52 - m.log2)
          { mantissa := m <<< (52 - m.log2), roundBit := false, stickyBit := false }
        = { mantissa := m, roundBit := false, stickyBit := false } := by
    rw [Nat.shiftLeft_eq]
    exact Zjson.Python.FloatGlue.repeat_shiftRightOne_exact m (52 - m.log2)
  simp only [Nat.shiftLeft_zero]
  change (Nat.repeat ExtendedMantissa.shiftRightOne (52 - m.log2)
      { mantissa := m <<< (52 - m.log2), roundBit := false, stickyBit := false }).mantissa =
        (m : Int)
  rw [hgoal]

/-- The canonical `UnpackedFloat.ofNat m` converts to `UInt64.ofNat m` below
`2^53` via `Float.Model`'s `toUInt64`. -/
theorem unpacked_ofNat_toUInt64 (m : Nat) (hm : m < 2^53) :
    (UnpackedFloat.ofNat Format.binary64 m).toUInt64 = UInt64.ofNat m := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    show UInt64.ofNatClamp ((0 : Int).toNat) = UInt64.ofNat 0
    have hclamp : UInt64.ofNatClamp (0 : Nat) = UInt64.ofNat 0 :=
      UInt64.ofNatClamp_eq_ofNat 0 (by decide)
    simpa [UnpackedFloat.toUInt64, UnpackedFloat.toInt, Int.toNat] using hclamp
  · obtain ⟨hpos, hformula⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
    rw [hformula]
    show UInt64.ofNatClamp
        ((UnpackedFloat.roundToInt Sign.positive
          (m <<< (52 - m.log2)) ((m.log2 : Int) - 52)).toNat) =
      UInt64.ofNat m
    rw [roundToInt_positive_ofNat m hm0 hm]
    have hto : ((m : Int).toNat) = m := by
      rw [Int.toNat_natCast]
    rw [hto]
    have hclamp : UInt64.ofNatClamp m = UInt64.ofNat m :=
      UInt64.ofNatClamp_eq_ofNat m (by
        have : (2 : Nat) ^ 53 ≤ (2 : Nat) ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
        show m < UInt64.size
        rw [show UInt64.size = 2^64 from rfl]
        omega)
    exact hclamp

/-- Truncating `Float.ofNat m` below `2^53` returns `UInt64.ofNat m`. -/
theorem float_toUInt64_ofNat (m : Nat) (hm : m < 2^53) :
    Float.toUInt64 (Float.ofNat m) = UInt64.ofNat m := by
  show (Float.ofNat m).toModel.toUInt64 = UInt64.ofNat m
  unfold Float.Model.toUInt64
  rw [float_ofNat_toModel_unpack m hm]
  exact unpacked_ofNat_toUInt64 m hm

/-- The canonical unpacked form of `Float.Model.ofNat m` below `2^53`. -/
theorem model_ofNat_unpack (m : Nat) (hm : m < 2^53) :
    (Float.Model.ofNat m).unpack =
      UnpackedFloat.ofNat Format.binary64 m := by
  unfold Float.Model.ofNat
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
    (Zjson.Python.FloatGlue.canonical_ofNat hm)

/-- `Float.ofNat m` equals the `UInt64.toFloat` conversion of the same natural
below `2^53`. -/
theorem float_ofNat_eq_uint64_toFloat (m : Nat) (hm : m < 2^53) :
    Float.ofNat m = m.toUInt64.toFloat := by
  have ht : (Float.ofNat m).toModel = (m.toUInt64.toFloat).toModel := by
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
    rw [Zjson.Python.FloatGlue.toUInt64_toFloat_toModel_of_lt_two_pow53 hm]
    unfold Float.Model.ofScientific Float.Model.ofNat
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked m hm]
  have hf : Float.ofNat m = Float.ofModel (Float.ofNat m).toModel := rfl
  have hg : m.toUInt64.toFloat = Float.ofModel (m.toUInt64.toFloat).toModel := rfl
  rw [hf, hg, ht]

/-- `UInt64.toFloat` and `Float.toUInt64` round-trip on naturals below
`2^53`. -/
theorem uint64_toFloat_toUInt64 (n : UInt64) (hn : n.toNat < 2^53) :
    Float.toUInt64 (UInt64.toFloat n) = n := by
  have hmodel : (UInt64.toFloat n).toModel = Float.Model.ofNat n.toNat := by
    show Float.Model.ofUInt64 n = Float.Model.ofNat n.toNat
    unfold Float.Model.ofUInt64 Float.Model.ofNat UnpackedFloat.ofUInt64
    rfl
  show (UInt64.toFloat n).toModel.toUInt64 = n
  rw [hmodel]
  unfold Float.Model.toUInt64
  rw [model_ofNat_unpack n.toNat hn]
  rw [unpacked_ofNat_toUInt64 n.toNat hn]
  exact UInt64.ofNat_toNat

/-! ## The `2^52` shift literal and `roundToInteger` integer branch -/

/-- The source shift literal `4503599627370496.0` is `Float.ofNat (2^52)`. -/
theorem shift_literal_eq_ofNat :
    (4503599627370496.0 : Float) = Float.ofNat (2^52) := by decide

/-- The canonical unpacked form of the `2^52` shift literal. -/
theorem shift_literal_unpack :
    (4503599627370496.0 : Float).toModel.unpack =
      .finite .positive (2^52) 0 (by decide) := by
  rw [shift_literal_eq_ofNat]
  rw [float_ofNat_toModel_unpack (2^52) (by decide)]
  have hm0 : 0 < 2^52 := by decide
  have hformula := Zjson.Python.FloatGlue.ofNat_unpacked_formula (2^52) hm0 (by decide)
  obtain ⟨hpos, heq⟩ := hformula
  rw [heq]
  simp [Nat.log2_two_pow]

private theorem log2_add_shift_52 {m : Nat} (hm : m < 2^52) :
    (m + 2^52).log2 = 52 := by
  apply (Nat.log2_eq_iff (n := m + 2^52) (k := 52) (by omega)).mpr
  constructor
  · omega
  · have h2 : (2 : Nat)^53 = 2^52 * 2 := by rw [Nat.pow_succ]
    omega

private theorem log2_lt_52 {m : Nat} (hm0 : 0 < m) (hm : m < 2^52) :
    m.log2 ≤ 51 := by
  have := (Nat.log2_lt (n := m) (by omega)).mpr hm
  omega

/-- The canonical unpacked form of `UnpackedFloat.ofNat (2^52)`. -/
theorem ofNat_two_pow52_unpack :
    UnpackedFloat.ofNat Format.binary64 (2^52) =
      .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
  have h1 : (Float.ofNat (2^52)).toModel.unpack =
      UnpackedFloat.ofNat Format.binary64 (2^52) :=
    float_ofNat_toModel_unpack (2^52) (by decide)
  have h2 : (Float.ofNat (2^52)).toModel.unpack =
      .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
    rw [← shift_literal_eq_ofNat]
    exact shift_literal_unpack
  exact h1.symm.trans h2

/-- The canonical unpacked form of the `2^53` upper-bound literal. -/
theorem max_literal_unpack :
    (9007199254740992.0 : Float).toModel.unpack =
      .finite .positive (2^52) 1 (by decide) := by
  have hbit : (9007199254740992.0 : Float) = Float.ofBits zigF64MaxMantissaBits :=
    zigF64LiteralDenotation_proved.maxMantissa
  rw [hbit]
  unfold zigF64MaxMantissaBits
  rw [unpack_float_ofBits]
  unfold UnpackedFloat.unpack
  have h1 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4845873199050653696) = (-1#11)) := by decide
  have h2 : ¬ (unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4845873199050653696) = (0#11)) := by decide
  rw [if_neg h1, if_neg h2]
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64)
      (UInt64.toBitVec 4845873199050653696)) = Sign.positive := by decide
  have hmant : (1#1 ++ unpackMantissa (spec := Format.binary64)
      (UInt64.toBitVec 4845873199050653696)).toNat = 2^52 := by decide
  have hexp : (↑(unpackExponent (spec := Format.binary64)
      (UInt64.toBitVec 4845873199050653696)).toNat : Int) -
      (↑Format.binary64.exponentBias +
        ↑Format.binary64.mantissaBitsWithoutImplicit) = 1 := by decide
  simp only [hsign, hmant, hexp]

/-- `Float.ofNat m` is finite below `2^53`. -/
theorem float_ofNat_isFinite (m : Nat) (hm : m < 2^53) :
    Float.isFinite (Float.ofNat m) = true := by
  show (Float.ofNat m).toModel.isFinite = true
  unfold Float.Model.isFinite
  rw [float_ofNat_toModel_unpack m hm]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    rfl
  · obtain ⟨hpos, hform⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
    rw [hform]
    rfl

/-- An exact natural below `2^52` compares strictly below the `2^52` shift. -/
theorem float_lt_ofNat_shift (m : Nat) (hm : m < 2^52) :
    Float.lt (Float.ofNat m) (4503599627370496.0 : Float) = true := by
  rw [shift_literal_eq_ofNat]
  show (Float.ofNat m).toModel.unpack.lt
      (Float.ofNat (2^52)).toModel.unpack = true
  rw [float_ofNat_toModel_unpack m (by omega),
    float_ofNat_toModel_unpack (2^52) (by decide)]
  rw [ofNat_two_pow52_unpack]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    rfl
  · obtain ⟨hpos, hform⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 (by omega)
    rw [hform]
    have he : compare ((m.log2 : Int) - 52) 0 = Ordering.lt := by
      apply Int.compare_eq_lt.mpr
      have := log2_lt_52 hm0 hm
      omega
    simp only [UnpackedFloat.lt, UnpackedFloat.compare, he]
    rfl

/-- Positive zero compares at or below a positive finite unpacked value. -/
private theorem unpacked_le_zero_finite_positive {m : Nat} {e : Int} {hm : 0 < m} :
    UnpackedFloat.le (.zero .positive) (.finite .positive m e hm) = true := by
  rfl

/-- A positive finite unpacked value is above positive zero. -/
private theorem unpacked_lt_finite_positive_zero {m : Nat} {e : Int} {hm : 0 < m} :
    UnpackedFloat.lt (.zero .positive) (.finite .positive m e hm) = true := by
  rfl

/-- `0 ≤ Float.ofNat m` below `2^53`. -/
theorem float_le_zero_ofNat (m : Nat) (hm : m < 2^53) :
    Float.le (0 : Float) (Float.ofNat m) = true := by
  show (0 : Float).toModel.unpack.le (Float.ofNat m).toModel.unpack = true
  rw [Zjson.Python.FloatGlue.unpack_zero_model,
    float_ofNat_toModel_unpack m hm]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    rfl
  · obtain ⟨hpos, hform⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
    rw [hform]
    exact unpacked_le_zero_finite_positive

/-- An exact natural below `2^53` is at most the `2^53` literal. -/
theorem float_le_ofNat_max (m : Nat) (hm : m < 2^53) :
    Float.le (Float.ofNat m) (9007199254740992.0 : Float) = true := by
  show (Float.ofNat m).toModel.unpack.le
      (9007199254740992.0 : Float).toModel.unpack = true
  rw [float_ofNat_toModel_unpack m hm, max_literal_unpack]
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    rfl
  · obtain ⟨hpos, hform⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
    rw [hform]
    have he : compare ((m.log2 : Int) - 52) 1 = Ordering.lt := by
      apply Int.compare_eq_lt.mpr
      have hL : m.log2 < 53 := (Nat.log2_lt (by omega)).mpr hm
      omega
    simp only [UnpackedFloat.le, UnpackedFloat.compare, he]
    rfl

private theorem unpacked_normalize_positive_eq_round (n : Nat) (e : Int)
    (hn : 0 < n) :
    UnpackedFloat.normalize Format.binary64 ((n : Nat) : Int) e .positive =
      UnpackedFloat.round Format.binary64 .positive n e := by
  unfold UnpackedFloat.normalize
  have hgt : compare ((n : Nat) : Int) 0 = Ordering.gt :=
    Int.compare_eq_gt.mpr (Int.natCast_pos.mpr hn)
  rw [hgt]
  simp

private theorem unpacked_round_positive_of_target_zero (n : Nat) (e : Int)
    (he : e ≤ 0)
    (htarget : Format.targetExponent Format.binary64
      (Float.Model.totalExponent n e) = 0) :
    UnpackedFloat.round Format.binary64 .positive n e =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive n e
        Accuracy.exact := by
  unfold UnpackedFloat.round
  rw [htarget]
  dsimp only
  unfold UnpackedFloat.decreaseExponent
  have heto : e.toNat = 0 := by
    rw [Int.toNat_eq_zero]
    omega
  simp only [heto, Nat.shiftLeft_zero, Int.ofNat_zero, Int.sub_zero]

/-- `UnpackedFloat.add` of the canonical `ofNat m` below `2^52` and the
canonical `2^52` shift yields the canonical `ofNat (m + 2^52)`. -/
theorem unpacked_add_ofNat_shift (m : Nat) (hm : m < 2^52) :
    UnpackedFloat.add Format.binary64
        (UnpackedFloat.ofNat Format.binary64 m)
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      UnpackedFloat.ofNat Format.binary64 (m + 2^52) := by
  have hshiftEq : UnpackedFloat.ofNat Format.binary64 (2^52) =
      .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
    have h1 : (Float.ofNat (2^52)).toModel.unpack =
        UnpackedFloat.ofNat Format.binary64 (2^52) :=
      float_ofNat_toModel_unpack (2^52) (by decide)
    have h2 : (Float.ofNat (2^52)).toModel.unpack =
        .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
      rw [← shift_literal_eq_ofNat]
      exact shift_literal_unpack
    exact h1.symm.trans h2
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
    simp only [Nat.zero_add]
    rw [hshiftEq]
    simp only [UnpackedFloat.add]
  · have hm53 : m < 2^53 := by omega
    have hlogm := log2_lt_52 hm0 hm
    obtain ⟨hpos1, hform1⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm53
    have hNpos : 0 < m + 2^52 := by omega
    have hNlt : m + 2^52 < 2^53 := by omega
    have hlogN : (m + 2^52).log2 = 52 := log2_add_shift_52 hm
    obtain ⟨hposN, hformN⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula (m + 2^52) hNpos hNlt
    have hNform : UnpackedFloat.ofNat Format.binary64 (m + 2^52) =
        .finite .positive (m + 2^52) 0 (by omega) := by
      have h52 : ((52 : Nat) : Int) - 52 = 0 := by decide
      rw [hformN]
      simp only [hlogN, Nat.sub_self, Nat.shiftLeft_zero, h52]
    rw [hform1, hNform]
    let k := 52 - m.log2
    let e1 : Int := (m.log2 : Int) - 52
    change UnpackedFloat.add Format.binary64
        (.finite .positive (m <<< k) e1 hpos1)
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      .finite .positive (m + 2^52) 0 (by omega)
    have he1le : e1 ≤ -1 := by
      simp only [e1]
      omega
    have hmin : min e1 0 = e1 := Int.min_eq_left (by omega)
    have hshift1 : (e1 - e1).toNat = 0 := by simp
    have hshift2 : (0 - e1).toNat = k := by
      simp only [e1, k]
      have h : 0 - ((m.log2 : Int) - 52) = ((52 - m.log2 : Nat) : Int) := by
        omega
      rw [h, Int.toNat_natCast]
    rw [UnpackedFloat.add]
    simp only [hmin, UnpackedFloat.decreaseExponent, hshift1, hshift2,
      Nat.shiftLeft_zero, Int.sub_zero, Sign.apply]
    have hsum : (m <<< k) + (2^52 <<< k) = (m + 2^52) * 2^k := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← Nat.add_mul]
    have hsumCast :
        (((m <<< k : Nat) : Int) + ((2^52 <<< k : Nat) : Int)) =
          (((m + 2^52) * 2^k : Nat) : Int) := by
      rw [← Int.natCast_add, hsum]
    rw [hsumCast]
    have hsumpos : 0 < (m + 2^52) * 2^k :=
      Nat.mul_pos hNpos (Nat.two_pow_pos k)
    have htarget : Format.targetExponent Format.binary64
        (Float.Model.totalExponent ((m + 2^52) * 2^k) e1) = 0 := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [Zjson.Python.FloatGlue.log2_mul_two_pow (by omega)]
      rw [hlogN]
      have hbias : Format.binary64.mantissaBits = 53 := by decide
      have hminE : Format.binary64.minExponent = -1074 := by decide
      rw [hbias, hminE]
      have hmain : (((52 + k : Nat) : Int) + 1 + e1 - ((53 : Nat) : Int)) = 0 := by
        simp only [e1, k]
        omega
      rw [hmain]
      decide
    have hT : (0 : Int) = e1 + (k : Int) := by
      simp only [e1, k]
      omega
    have hcanon : Format.targetExponent Format.binary64
        (Float.Model.totalExponent (m + 2^52) 0) = 0 := by
      unfold Format.targetExponent Float.Model.totalExponent
      rw [hlogN]
      decide
    rw [unpacked_normalize_positive_eq_round ((m + 2^52) * 2^k) e1 hsumpos]
    rw [unpacked_round_positive_of_target_zero ((m + 2^52) * 2^k) e1
      (by omega) htarget]
    exact Zjson.Python.FloatGlue.roundWithAccuracy_shift_right
      Sign.positive (m + 2^52) k e1 0 (by omega) htarget hT hcanon

private theorem unpacked_round_positive_eq_roundWithAccuracy (n : Nat)
    (e T : Int)
    (htarget : Format.targetExponent Format.binary64
      (Float.Model.totalExponent n e) = T) :
    UnpackedFloat.round Format.binary64 .positive n e =
      UnpackedFloat.roundWithAccuracy Format.binary64 .positive
        (n <<< (e - T).toNat) (e - ((e - T).toNat : Int))
        Accuracy.exact := by
  unfold UnpackedFloat.round
  rw [htarget]
  dsimp only
  unfold UnpackedFloat.decreaseExponent
  simp

/-- `UnpackedFloat.sub` of the canonical `ofNat (m + 2^52)` and the canonical
`2^52` shift yields the canonical `ofNat m` below `2^52`. -/
theorem unpacked_sub_ofNat_shift (m : Nat) (hm : m < 2^52) :
    UnpackedFloat.sub Format.binary64
        (UnpackedFloat.ofNat Format.binary64 (m + 2^52))
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      UnpackedFloat.ofNat Format.binary64 m := by
  have hshiftEq : UnpackedFloat.ofNat Format.binary64 (2^52) =
      .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
    have h1 : (Float.ofNat (2^52)).toModel.unpack =
        UnpackedFloat.ofNat Format.binary64 (2^52) :=
      float_ofNat_toModel_unpack (2^52) (by decide)
    have h2 : (Float.ofNat (2^52)).toModel.unpack =
        .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
      rw [← shift_literal_eq_ofNat]
      exact shift_literal_unpack
    exact h1.symm.trans h2
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have hNform : UnpackedFloat.ofNat Format.binary64 (0 + 2^52) =
        .finite .positive (2^52) 0 (Nat.two_pow_pos 52) := by
      simpa using hshiftEq
    rw [hNform]
    have hmin : min (0 : Int) 0 = 0 := Int.min_eq_left (by omega)
    have hzeroI : (0 : Int).toNat = 0 := rfl
    rw [UnpackedFloat.sub]
    simp only [hmin, UnpackedFloat.decreaseExponent, Int.sub_zero,
      Nat.shiftLeft_zero, hzeroI, Sign.apply]
    have hsub0 : (((2^52 : Nat) : Int) - ((2^52 : Nat) : Int)) = 0 := by
      omega
    rw [hsub0, Zjson.Python.FloatGlue.normalize_zero]
    rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
  · have hm53 : m < 2^53 := by omega
    have hlogm := log2_lt_52 hm0 hm
    obtain ⟨hpos1, hform1⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm53
    have hNpos : 0 < m + 2^52 := by omega
    have hNlt : m + 2^52 < 2^53 := by omega
    have hlogN : (m + 2^52).log2 = 52 := log2_add_shift_52 hm
    obtain ⟨hposN, hformN⟩ :=
      Zjson.Python.FloatGlue.ofNat_unpacked_formula (m + 2^52) hNpos hNlt
    have hNform : UnpackedFloat.ofNat Format.binary64 (m + 2^52) =
        .finite .positive (m + 2^52) 0 (by omega) := by
      have h52 : ((52 : Nat) : Int) - 52 = 0 := by decide
      rw [hformN]
      simp only [hlogN, Nat.sub_self, Nat.shiftLeft_zero, h52]
    rw [hNform, hform1]
    let k := 52 - m.log2
    let e1 : Int := (m.log2 : Int) - 52
    change UnpackedFloat.sub Format.binary64
        (.finite .positive (m + 2^52) 0 (by omega))
        (.finite .positive (2^52) 0 (Nat.two_pow_pos 52)) =
      .finite .positive (m <<< k) e1 hpos1
    have hmin : min (0 : Int) 0 = 0 := Int.min_eq_left (by omega)
    have hzeroI : (0 : Int).toNat = 0 := rfl
    rw [UnpackedFloat.sub]
    simp only [hmin, UnpackedFloat.decreaseExponent, Int.sub_zero,
      Nat.shiftLeft_zero, hzeroI, Sign.apply]
    have hdiff : ((m + 2^52 : Nat) : Int) - ((2^52 : Nat) : Int) =
        ((m : Nat) : Int) := by omega
    rw [hdiff]
    rw [unpacked_normalize_positive_eq_round m 0 hm0]
    have htarget : Format.targetExponent Format.binary64
        (Float.Model.totalExponent m 0) = e1 := by
      unfold Format.targetExponent Float.Model.totalExponent
      have hbias : Format.binary64.mantissaBits = 53 := by decide
      have hminE : Format.binary64.minExponent = -1074 := by decide
      rw [hbias, hminE]
      simp only [e1]
      rw [Int.max_def]
      have hgt : ¬ ((↑m.log2 : Int) + 1 + 0 - ↑(53 : Nat) ≤ -1074) := by
        omega
      rw [if_neg hgt]
      omega
    rw [unpacked_round_positive_eq_roundWithAccuracy m 0 e1 htarget]
    have hshift2 : (0 - e1).toNat = k := by
      simp only [e1, k]
      have h : 0 - ((m.log2 : Int) - 52) = ((52 - m.log2 : Nat) : Int) := by
        omega
      rw [h, Int.toNat_natCast]
    have hexp2 : (0 : Int) - ((0 - e1).toNat : Int) = e1 := by
      rw [hshift2]
      simp only [e1]
      omega
    rw [hexp2, hshift2]
    exact Zjson.Python.FloatGlue.roundWithAccuracy_canonical Sign.positive
      (m <<< k) e1 hpos1
      (Zjson.Python.FloatGlue.targetExponent_shifted m hm0 hm53)

/-- `Float.add` of an exact natural below `2^52` and the shift literal returns
the exact natural sum. -/
theorem float_add_ofNat_shift (m : Nat) (hm : m < 2^52) :
    Float.add (Float.ofNat m) (4503599627370496.0 : Float) =
      Float.ofNat (m + 2^52) := by
  have hNlt : m + 2^52 < 2^53 := by omega
  have hR : (Float.ofNat (m + 2^52)).toModel =
      Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (m + 2^52)) := by
    have h1 : Float.Model.ofScientific (m + 2^52) 0 =
        Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (m + 2^52)) := by
      unfold Float.Model.ofScientific
      exact congrArg Float.Model.pack
        (Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked
          (m + 2^52) hNlt).symm
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
    exact h1
  have hM : (Float.add (Float.ofNat m) (4503599627370496.0 : Float)).toModel =
      (Float.ofNat (m + 2^52)).toModel := by
    show Float.Model.add (Float.ofNat m).toModel
        (4503599627370496.0 : Float).toModel =
      (Float.ofNat (m + 2^52)).toModel
    unfold Float.Model.add
    rw [show (Float.ofNat m).toModel.unpack =
        UnpackedFloat.ofNat Format.binary64 m from
      float_ofNat_toModel_unpack m (by omega)]
    rw [show (4503599627370496.0 : Float).toModel.unpack =
        .finite .positive (2^52) 0 (Nat.two_pow_pos 52) from
      shift_literal_unpack]
    rw [unpacked_add_ofNat_shift m hm]
    exact hR.symm
  have hf : Float.add (Float.ofNat m) (4503599627370496.0 : Float) =
      Float.ofModel (Float.add (Float.ofNat m)
        (4503599627370496.0 : Float)).toModel :=
    (float_ofModel_toModel _).symm
  have hg : Float.ofNat (m + 2^52) =
      Float.ofModel (Float.ofNat (m + 2^52)).toModel :=
    (float_ofModel_toModel _).symm
  exact Eq.trans hf (Eq.trans (congrArg Float.ofModel hM) hg.symm)

/-- `Float.sub` of the exact natural sum and the shift literal returns the
original exact natural below `2^52`. -/
theorem float_sub_ofNat_shift (m : Nat) (hm : m < 2^52) :
    Float.sub (Float.ofNat (m + 2^52)) (4503599627370496.0 : Float) =
      Float.ofNat m := by
  have hm53 : m < 2^53 := by omega
  have hNlt : m + 2^52 < 2^53 := by omega
  have hL : (Float.ofNat (m + 2^52)).toModel =
      Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (m + 2^52)) := by
    have h1 : Float.Model.ofScientific (m + 2^52) 0 =
        Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (m + 2^52)) := by
      unfold Float.Model.ofScientific
      exact congrArg Float.Model.pack
        (Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked
          (m + 2^52) hNlt).symm
    rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
    exact h1
  have hM : (Float.sub (Float.ofNat (m + 2^52))
      (4503599627370496.0 : Float)).toModel = (Float.ofNat m).toModel := by
    show Float.Model.sub (Float.ofNat (m + 2^52)).toModel
        (4503599627370496.0 : Float).toModel =
      (Float.ofNat m).toModel
    unfold Float.Model.sub
    rw [show (Float.ofNat (m + 2^52)).toModel.unpack =
        UnpackedFloat.ofNat Format.binary64 (m + 2^52) from
      float_ofNat_toModel_unpack (m + 2^52) hNlt]
    rw [show (4503599627370496.0 : Float).toModel.unpack =
        .finite .positive (2^52) 0 (Nat.two_pow_pos 52) from
      shift_literal_unpack]
    rw [unpacked_sub_ofNat_shift m hm]
    have hR : (Float.ofNat m).toModel =
        Float.Model.pack (UnpackedFloat.ofNat Format.binary64 m) := by
      have h1 : Float.Model.ofScientific m 0 =
          Float.Model.pack (UnpackedFloat.ofNat Format.binary64 m) := by
        unfold Float.Model.ofScientific
        exact congrArg Float.Model.pack
          (Zjson.Python.FloatGlue.ofNat_eq_ofScientific_unpacked m hm53).symm
      rw [Zjson.Python.FloatGlue.ofNat_eq_ofScientific]
      exact h1
    exact hR.symm
  have hf : Float.sub (Float.ofNat (m + 2^52))
      (4503599627370496.0 : Float) =
      Float.ofModel (Float.sub (Float.ofNat (m + 2^52))
        (4503599627370496.0 : Float)).toModel :=
    (float_ofModel_toModel _).symm
  have hg : Float.ofNat m =
      Float.ofModel (Float.ofNat m).toModel :=
    (float_ofModel_toModel _).symm
  exact Eq.trans hf (Eq.trans (congrArg Float.ofModel hM) hg.symm)

private theorem unpacked_normalize_zero_exponent (spec : Format) (e : Int)
    (z : Sign) :
    UnpackedFloat.normalize spec 0 e z = .zero z := by
  unfold UnpackedFloat.normalize
  split
  · rename_i h
    exact absurd (Int.compare_eq_lt.mp h) (by omega)
  · rfl
  · rename_i h
    exact absurd (Int.compare_eq_gt.mp h) (by omega)

private theorem unpacked_sub_self_finite (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) :
    UnpackedFloat.sub Format.binary64 (.finite s m e hm) (.finite s m e hm) =
      .zero .positive := by
  have hmin : min e e = e := Int.min_self e
  have hsub : e - e = 0 := Int.sub_self e
  unfold UnpackedFloat.sub
  simp only [hmin, UnpackedFloat.decreaseExponent, hsub, Int.toNat_zero,
    Nat.shiftLeft_zero, Int.sub_zero]
  cases s <;>
    simp only [Sign.apply, Int.sub_self, unpacked_normalize_zero_exponent]

/-- `Float.sub f f = 0` for an exact natural below `2^53`. -/
theorem float_sub_self_ofNat (m : Nat) (hm : m < 2^53) :
    Float.sub (Float.ofNat m) (Float.ofNat m) = 0 := by
  have hM :
      (Float.sub (Float.ofNat m) (Float.ofNat m)).toModel =
        (0 : Float).toModel := by
    show Float.Model.sub (Float.ofNat m).toModel (Float.ofNat m).toModel =
      (0 : Float).toModel
    unfold Float.Model.sub
    rw [float_ofNat_toModel_unpack m hm]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      rw [Zjson.Python.FloatGlue.ofNat_unpacked_zero]
      have hs : UnpackedFloat.sub Format.binary64 (.zero .positive)
          (.zero .positive) = .zero .positive := rfl
      rw [hs]
      exact Zjson.Python.FloatGlue.pack_zero_model
    · obtain ⟨hpos, hform⟩ :=
        Zjson.Python.FloatGlue.ofNat_unpacked_formula m hm0 hm
      rw [hform,
        unpacked_sub_self_finite .positive (m <<< (52 - m.log2))
          ((m.log2 : Int) - 52) hpos]
      exact Zjson.Python.FloatGlue.pack_zero_model
  have hf :
      Float.sub (Float.ofNat m) (Float.ofNat m) =
        Float.ofModel (Float.sub (Float.ofNat m) (Float.ofNat m)).toModel :=
    (float_ofModel_toModel _).symm
  exact Eq.trans hf (Eq.trans (congrArg Float.ofModel hM)
    (float_ofModel_toModel (0 : Float)))

/-- The Lean primitive `roundToInteger` fixes every exact natural below
`2^52`. -/
theorem zigRoundToIntegerFromOps_lean_ofNat (m : Nat) (hm : m < 2^52) :
    zigRoundToIntegerFromOps leanFloatOps (Float.ofNat m) = Float.ofNat m := by
  have hlt := float_lt_ofNat_shift m hm
  have hfinN : Float.isFinite (Float.ofNat (m + 2^52)) = true :=
    float_ofNat_isFinite (m + 2^52) (by omega)
  unfold zigRoundToIntegerFromOps leanFloatOps
  simp only [hlt, if_true]
  rw [float_add_ofNat_shift m hm, float_sub_ofNat_shift m hm,
    float_sub_self_ofNat m (by omega)]
  have hbeq : Float.beq (0 : Float) (0.5 : Float) = false := by decide
  rw [hbeq]
  simp only [Bool.false_eq_true, if_false]

/-- Under the finite-input primitive wall, the concrete primitive
`roundToInteger` fixes every exact natural below `2^52`. -/
theorem zigRoundToIntegerFromOps_ofNat_of_wall {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveWall ops) (m : Nat) (hm : m < 2^52) :
    zigRoundToIntegerFromOps ops (Float.ofNat m) = Float.ofNat m := by
  have hf_fin : Float.isFinite (Float.ofNat m) = true :=
    float_ofNat_isFinite m (by omega)
  have hshift_fin : Float.isFinite (4503599627370496.0 : Float) = true := by
    rw [shift_literal_eq_ofNat]
    exact float_ofNat_isFinite (2^52) (by decide)
  have hltOps : ops.lt (Float.ofNat m) (4503599627370496.0 : Float) = true := by
    rw [hw.lt_eq _ _ hf_fin hshift_fin]
    exact float_lt_ofNat_shift m hm
  have haddOps :
      ops.add (Float.ofNat m) (4503599627370496.0 : Float) =
        Float.ofNat (m + 2^52) := by
    rw [hw.add_eq _ _ hf_fin hshift_fin]
    exact float_add_ofNat_shift m hm
  have hfinN : Float.isFinite (Float.ofNat (m + 2^52)) = true :=
    float_ofNat_isFinite (m + 2^52) (by omega)
  have hsubOps :
      ops.sub (ops.add (Float.ofNat m) (4503599627370496.0 : Float))
          (4503599627370496.0 : Float) = Float.ofNat m := by
    rw [haddOps, hw.sub_eq _ _ hfinN hshift_fin]
    exact float_sub_ofNat_shift m hm
  have hsubFFOps :
      ops.sub (Float.ofNat m) (Float.ofNat m) = (0 : Float) := by
    rw [hw.sub_eq _ _ hf_fin hf_fin]
    exact float_sub_self_ofNat m (by omega)
  have hhalf_fin : Float.isFinite (0.5 : Float) = true := by decide
  have hsubFF_fin :
      Float.isFinite (ops.sub (Float.ofNat m) (Float.ofNat m)) = true := by
    rw [hsubFFOps]
    decide
  have hbeqFF :
      ops.beq (ops.sub (Float.ofNat m) (Float.ofNat m)) (0.5 : Float) =
        false := by
    rw [hw.beq_eq _ _ hsubFF_fin hhalf_fin, hsubFFOps]
    decide
  unfold zigRoundToIntegerFromOps
  simp only [hltOps, if_true]
  rw [hsubOps, hbeqFF]
  simp only [Bool.false_eq_true, if_false]

/-- Full finite agreement of the concrete `roundToInteger` with the D1 model
is equivalent to the opaque `Float.round` integrality equation. -/
theorem zigRoundToIntegerFromOps_lean_eq_short_iff_round :
    (∀ value : Float, Float.isFinite value = true →
        zigRoundToIntegerFromOps leanFloatOps value =
          shortRoundToInteger value) ↔
      FloatRoundLargeIntegralIdentity := by
  constructor
  · intro h value hfin hlt
    have hv := h value hfin
    rw [zigRoundToIntegerFromOps_lean_eq_obs] at hv
    unfold roundToIntegerSource roundToIntegerObs shortRoundToInteger at hv
    simp only [hlt, Bool.false_eq_true, if_false] at hv
    exact hv
  · intro hround
    exact zigRoundToIntegerFromOps_lean_eq_short_of_round hround

/-- Exact model identity linking the concrete candidate round-trip division
`UInt64.toFloat m / 10^k` with `Float.Model.ofScientific m (-k)` on the
short-form candidate range.  This is an internal `Float.Model` arithmetic
obligation, not an opaque library constant. -/
def FloatDivPow10OfScientificIdentity : Prop :=
  ∀ (m k : Nat), 1 ≤ m → m ≤ 2^53 → 1 ≤ k → k ≤ 9 →
    Float.div (m.toUInt64.toFloat) (zigPow10F64 k) =
      Float.ofModel (Float.Model.ofScientific m (-(k : Int)))

/-- Exact model arithmetic obligation that a rounded short-form candidate in
the accepted range is an exact binary64 integer whose `toUInt64` natural is
its value.  This covers the rounding/integrality of the concrete `add`/`sub`
and `@round` branches. -/
def FloatShortCandidateIntegrality : Prop :=
  ∀ (f : Float) (k : Nat), Float.isFinite f = true → k ≤ 9 →
    Float.isFinite (Float.mul (Float.abs f) (zigPow10F64 k)) = true →
    Float.le (1.0 : Float) (shortCandidateRounded f k) = true →
    Float.le (shortCandidateRounded f k) 9007199254740992.0 = true →
      ∃ m : Nat, 1 ≤ m ∧ m ≤ 2^53 ∧
        shortCandidateRounded f k = Float.ofNat m ∧
        (Float.toUInt64 (shortCandidateRounded f k)).toNat = m

/-- Exact residual model obligations behind the remaining short-form
observation clauses, classified by their cause. -/
inductive FloatModelResidualKind
  | opaqueRound
  | internalModelLemma
  | externalCompilerLowering
deriving Repr, DecidableEq

structure FloatModelResidual where
  gap : String
  kind : FloatModelResidualKind
  statement : String
  missing : String
deriving Repr, DecidableEq

def floatModelResiduals : List FloatModelResidual :=
  [ { gap := "lean-float-round-opaque"
      kind := .opaqueRound
      statement := "FloatRoundLargeIntegralIdentity"
      missing := "Float.round is opaque; no equation proves that finite values at or above 2^52 are fixed.  zigRoundToIntegerFromOps_lean_eq_short_iff_round shows this equation is exactly equivalent to full finite roundToInteger agreement" },
    { gap := "float-model-div-pow10"
      kind := .internalModelLemma
      statement := "FloatDivPow10OfScientificIdentity"
      missing := "agreement of Float.div of UInt64.toFloat m by pow10_f64 k with Float.Model.ofScientific m (-k) for 1 ≤ m ≤ 2^53 and 1 ≤ k ≤ 9; division of canonical binary64 operands versus the unnormalised finite operands of Model.ofScientific" },
    { gap := "float-model-short-candidate-integrality"
      kind := .internalModelLemma
      statement := "FloatShortCandidateIntegrality"
      missing := "rounding/integrality of the concrete add/sub/@round candidate in the accepted range, yielding exact Float.ofNat and toUInt64 naturality for shortCandidateRounded; the below-2^52 exact integer case is already proved (float_add_ofNat_shift, float_sub_ofNat_shift, float_toUInt64_ofNat)" },
    { gap := "zig-f64-literal-operation-lowering"
      kind := .externalCompilerLowering
      statement := "ZigF64OperationLowering"
      missing := "X3 lowering of shipped Zig f64 literal/operator syntax to the Lean Float/Float.Model primitives; a compiler boundary, not a model lemma" } ]

theorem floatModelResiduals_shape :
    floatModelResiduals.length = 4 ∧
      floatModelResiduals.all (fun r =>
        !r.gap.isEmpty && !r.statement.isEmpty && !r.missing.isEmpty) = true := by
  decide

/-- Under the finite primitive wall and the exact integer range `m < 2^52`,
the concrete integer observation fields of `writeShortFloat` match the D1
integer magnitude. -/
theorem zigShortObsFromOps_integer_fields_of_wall
    {ops : FloatPrimitiveOps} (hw : FloatPrimitiveWall ops)
    {f : Float} (hfin : Float.isFinite f = true) {m : Nat}
    (hsel : ShortIntegerSelected f m) (hm : m < 2^52) :
    (zigShortObsFromOps ops f).integerMatch = true ∧
      (zigShortObsFromOps ops f).integerMagnitude = m := by
  have habs : Float.abs f = Float.ofNat m := hsel.1
  have hfinN : Float.isFinite (Float.ofNat m) = true :=
    float_ofNat_isFinite m (by omega)
  have hfinOps : Float.isFinite (ops.abs f) = true := by
    rw [hw.abs_eq f hfin, habs]
    exact hfinN
  constructor
  · show ops.beq (zigRoundToIntegerFromOps ops (ops.abs f)) (ops.abs f) = true
    rw [hw.abs_eq f hfin, habs]
    rw [zigRoundToIntegerFromOps_ofNat_of_wall hw m hm]
    rw [hw.beq_eq _ _ hfinN hfinN]
    apply Float.beq_self_iff.mpr
    intro hnan
    rw [hnan] at hfinN
    rw [show Float.isFinite Float.nan = false from by decide] at hfinN
    cases hfinN
  · show (ops.toUInt64 (ops.abs f)).toNat = m
    rw [hw.abs_eq f hfin, habs]
    have hle0 : Float.le 0 (Float.ofNat m) = true :=
      float_le_zero_ofNat m (by omega)
    have hlemax : Float.le (Float.ofNat m) 9007199254740992.0 = true :=
      float_le_ofNat_max m (by omega)
    rw [hw.toUInt64_eq _ hfinN hle0 hlemax]
    rw [float_toUInt64_ofNat m (by omega)]
    exact UInt64.toNat_ofNat_of_lt' (by
      show m < UInt64.size
      rw [show UInt64.size = 2^64 from rfl]
      omega)

#print axioms float_ofNat_toModel_unpack
#print axioms roundToInt_positive_ofNat
#print axioms unpacked_ofNat_toUInt64
#print axioms float_toUInt64_ofNat
#print axioms model_ofNat_unpack
#print axioms float_ofNat_eq_uint64_toFloat
#print axioms uint64_toFloat_toUInt64
#print axioms shift_literal_eq_ofNat
#print axioms shift_literal_unpack
#print axioms ofNat_two_pow52_unpack
#print axioms max_literal_unpack
#print axioms float_ofNat_isFinite
#print axioms float_lt_ofNat_shift
#print axioms float_le_zero_ofNat
#print axioms float_le_ofNat_max
#print axioms unpacked_add_ofNat_shift
#print axioms unpacked_sub_ofNat_shift
#print axioms float_add_ofNat_shift
#print axioms float_sub_ofNat_shift
#print axioms float_sub_self_ofNat
#print axioms zigRoundToIntegerFromOps_lean_ofNat
#print axioms zigRoundToIntegerFromOps_ofNat_of_wall
#print axioms zigRoundToIntegerFromOps_lean_eq_short_iff_round
#print axioms floatModelResiduals_shape
#print axioms zigShortObsFromOps_integer_fields_of_wall

end Zjson.Theory.ZigSubset.Encoder
