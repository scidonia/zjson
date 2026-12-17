/-
# The `Float.Model` facts behind the float-renderer laws

`Float.Model` publishes almost nothing about its own operations: `UnpackedFloat`'s
docstring says the type exists solely to support `Float.Model`, that it is not a goal
of the development to have any direct lemmas written about it, and
`UnpackedFloat/Pack/Lemmas.lean` states that no additional lemmas will be added.  In
particular the library has no round trip between `pack` and `unpack`, no statement that
`unpack` lands in the canonical image, and no statement that the fast path of
`Float.ofScientific` (`m.toUInt64.toFloat * 10^e` for `m < 2^53`) agrees with
`Float.Model.ofScientific m 0`.

This module supplies those facts:

* the exact rounding arithmetic used by the conversions
  (`shiftToExponent`/`shiftToTargetExponent` at an exact shift, and the explicit
  `UnpackedFloat.ofNat`/`ofScientific m 0` forms for `m < 2^53`);
* `CanonicalBinary64`, the shape of an unpacked binary64 value, with `canonical_unpack`,
  closure of that shape under `neg`, and `unpack_pack_of_canonical`;
* the model-level bookkeeping `(pack x).unpack`, `pack f.unpack = f`, and the `abs`
  image of `unpack`;
* the concrete zero and negative-zero bridges, and the sign/zero case analyses;
* the five `Float`-level facts consumed by the S8 float-renderer laws: `abs_isFinite`,
  `abs_of_nonneg`, `neg_abs_of_neg`, `ofNat_eq_ofScientific` and `abs_eq_zero`.

The last two groups reason about `Float`, `Float.Model`, `Float.Model.UnpackedFloat` and
`Float.Model.Format.binary64` only; the module does not import the encoder or its laws.
-/
import Batteries.Data.Float.Lemmas
import Init.Data.Float
import Init.Data.Float.Model
import Init.Data.OfScientific

open Float.Model
open Float.Model.UnpackedFloat

namespace Zjson.Python.FloatGlue

/-! ## Exact shifts in the rounding arithmetic -/

theorem shiftToTargetExponent_eq_self (m : Nat) (e : Int)
    (h : Format.targetExponent Format.binary64 (Float.Model.totalExponent m e) = e) :
    shiftToTargetExponent Format.binary64 m e Accuracy.exact = (⟨m, false, false⟩, e) := by
  unfold shiftToTargetExponent shiftToExponent
  rw [h]
  have hz : (e - e).toNat = 0 := by simp
  simp only [hz, ExtendedMantissa.ofMantissaAndAccuracy]
  change (Nat.repeat ExtendedMantissa.shiftRightOne 0 ⟨m, false, false⟩, e + 0)
      = (⟨m, false, false⟩, e)
  simp [Nat.repeat]

theorem repeat_shiftRightOne_exact (a k : Nat) :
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

theorem shiftToExponent_exact_mul_pow (a k : Nat) (e T : Int)
    (hT : T = e + (k : Int)) :
    shiftToExponent (a * 2^k) e Accuracy.exact T = (⟨a, false, false⟩, T) := by
  unfold shiftToExponent
  have hk : (T - e).toNat = k := by
    rw [hT]
    omega
  simp only [ExtendedMantissa.ofMantissaAndAccuracy, hk]
  change (Nat.repeat ExtendedMantissa.shiftRightOne k ⟨a * 2^k, false, false⟩, e + (k : Int))
      = (⟨a, false, false⟩, T)
  rw [repeat_shiftRightOne_exact]
  congr 1
  omega

theorem roundWithAccuracy_canonical (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (ht : Format.targetExponent Format.binary64 (Float.Model.totalExponent m e) = e) :
    roundWithAccuracy Format.binary64 s m e Accuracy.exact = .finite s m e hm := by
  unfold roundWithAccuracy
  rw [shiftToTargetExponent_eq_self m e ht]
  dsimp only
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  simp only [shiftToTargetExponent_eq_self m e ht]
  have hmne : m ≠ 0 := by omega
  simp [hmne]

/-! ## Mantissa normalization -/

theorem log2_shiftLeft_eq {a k : Nat} (ha : a ≠ 0) :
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

theorem log2_shiftLeft_52 {m : Nat} (hm0 : 0 < m) (hm : m < 2^53) :
    (m <<< (52 - m.log2)).log2 = 52 := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  rw [log2_shiftLeft_eq (by omega)]
  omega

theorem targetExponent_nat (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    Format.targetExponent Format.binary64 (Float.Model.totalExponent m 0) = (m.log2 : Int) - 52 := by
  unfold Format.targetExponent Float.Model.totalExponent
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  have hbias : Format.binary64.mantissaBits = 53 := by decide
  have hmin : Format.binary64.minExponent = -1074 := by decide
  rw [hbias, hmin]
  rw [show ((m.log2 : Nat) : Int) + 1 + 0 - (↑(53 : Nat) : Int) = (m.log2 : Int) - 52 by omega]
  rw [Int.max_def]
  rw [if_neg (by omega)]

theorem targetExponent_shifted (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    Format.targetExponent Format.binary64
        (Float.Model.totalExponent (m <<< (52 - m.log2)) ((m.log2 : Int) - 52))
      = (m.log2 : Int) - 52 := by
  unfold Format.targetExponent Float.Model.totalExponent
  rw [log2_shiftLeft_52 hm0 hm]
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  have hbias : Format.binary64.mantissaBits = 53 := by decide
  have hmin : Format.binary64.minExponent = -1074 := by decide
  rw [hbias, hmin]
  rw [show (↑(52 : Nat) : Int) + 1 + ((m.log2 : Int) - 52) - (↑(53 : Nat) : Int) = (m.log2 : Int) - 52 by omega]
  rw [Int.max_def]
  rw [if_neg (by omega)]

theorem roundWithAccuracy_shift_right (s : Sign) (a k : Nat) (e T : Int) (ha : 0 < a)
    (hTtarget : Format.targetExponent Format.binary64
        (Float.Model.totalExponent (a * 2^k) e) = T)
    (hT : T = e + (k : Int))
    (hcanon : Format.targetExponent Format.binary64
        (Float.Model.totalExponent a T) = T) :
    roundWithAccuracy Format.binary64 s (a * 2^k) e Accuracy.exact
      = .finite s a T ha := by
  unfold roundWithAccuracy
  rw [show shiftToTargetExponent Format.binary64 (a * 2^k) e Accuracy.exact
        = (⟨a, false, false⟩, T) from by
      unfold shiftToTargetExponent
      rw [hTtarget]
      exact shiftToExponent_exact_mul_pow a k e T hT]
  dsimp only
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  simp only [shiftToTargetExponent_eq_self a T hcanon]
  have hane : a ≠ 0 := by omega
  simp [hane]

/-- The explicit `UnpackedFloat.ofNat` form below `2^53`. -/
theorem ofNat_unpacked_formula (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    ∃ hpos : 0 < m <<< (52 - m.log2),
      UnpackedFloat.ofNat Format.binary64 m =
        .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hpos := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  have hpos : 0 < m <<< (52 - m.log2) := Nat.shiftLeft_pos_iff.mpr hm0
  refine ⟨hpos, ?_⟩
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  rw [show compare ((m : Nat) : Int) 0 = Ordering.gt from
    Int.compare_eq_gt.mpr (by omega)]
  dsimp only
  unfold UnpackedFloat.round
  rw [show ((m : Int).toNat) = m by omega]
  rw [targetExponent_nat m hm0 hm]
  dsimp only
  unfold UnpackedFloat.roundWithAccuracy
  unfold UnpackedFloat.decreaseExponent
  rw [show (0 - ((m.log2 : Int) - 52)).toNat = 52 - m.log2 by omega]
  dsimp only
  rw [show (0 - ((52 - m.log2 : Nat) : Int)) = (m.log2 : Int) - 52 by omega]
  exact roundWithAccuracy_canonical Sign.positive (m <<< (52 - m.log2))
    ((m.log2 : Int) - 52) hpos (targetExponent_shifted m hm0 hm)

theorem ofScientific_shift_mul_eq (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    m <<< 53 = (m <<< (52 - m.log2)) * 2^(m.log2 + 1) := by
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc]
  congr 1
  rw [← Nat.pow_add]
  congr 1
  omega

theorem ofScientific_shift_target (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent ((m <<< (52 - m.log2)) * 2^(m.log2 + 1)) (-53))
        = (m.log2 : Int) - 52 := by
  have hpos : 0 < m <<< (52 - m.log2) := Nat.shiftLeft_pos_iff.mpr hm0
  have hlogM : (m <<< (52 - m.log2)).log2 = 52 := log2_shiftLeft_52 hm0 hm
  have hL : m.log2 ≤ 52 := by
    have := (Nat.log2_lt (n := m) (by omega)).mpr hm
    omega
  unfold Format.targetExponent Float.Model.totalExponent
  rw [show (m <<< (52 - m.log2)) * 2^(m.log2 + 1) = (m <<< (52 - m.log2)) <<< (m.log2 + 1) by
    exact (Nat.shiftLeft_eq _ _).symm]
  rw [log2_shiftLeft_eq (Nat.ne_of_gt hpos)]
  rw [hlogM]
  have hbias : Format.binary64.mantissaBits = 53 := by decide
  have hmin : Format.binary64.minExponent = -1074 := by decide
  rw [hbias, hmin]
  rw [show (↑(52 + (m.log2 + 1)) : Int) + 1 + -53 - (↑(53 : Nat) : Int) = (m.log2 : Int) - 52 by omega]
  rw [Int.max_def]
  rw [if_neg (by omega)]

theorem ofScientific_zero_unpacked_formula (m : Nat) (hm0 : 0 < m) (hm : m < 2^53) :
    ∃ hpos : 0 < m <<< (52 - m.log2),
      UnpackedFloat.ofScientific Format.binary64 m 0 =
        .finite .positive (m <<< (52 - m.log2)) ((m.log2 : Int) - 52) hpos := by
  have hpos : 0 < m <<< (52 - m.log2) := Nat.shiftLeft_pos_iff.mpr hm0
  refine ⟨hpos, ?_⟩
  unfold UnpackedFloat.ofScientific
  rw [dif_neg (by omega : ¬ m = 0)]
  have h1 : ¬ (0 > (2 : Int) ^ Format.binary64.exponentBits) := by
    rw [show Format.binary64.exponentBits = 11 by decide]
    decide
  have h2 : ¬ (0 < -((2 : Int) ^ Format.binary64.exponentBits + (m.log2 : Int))) := by
    have hpow : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by
      rw [show Format.binary64.exponentBits = 11 by decide]
      decide
    rw [hpow]
    omega
  rw [if_neg h1, if_neg h2]
  rw [if_pos (by omega : (0 : Int) ≤ 0)]
  simp only [show (0 : Int).toNat = 0 from rfl, Nat.pow_zero, Nat.one_mul, Int.add_zero,
    Format.binary64, Format.mantissaBits, Format.mantissaBitsWithoutImplicit]
  unfold UnpackedFloat.mul
  simp only [Nat.one_mul, Int.add_zero]
  have hsign : Sign.positive * Sign.positive = Sign.positive := rfl
  have hk : (1 + 52 : Nat) = 53 := by decide
  have hmul : (m <<< (1 + 52)) * 1 = m <<< 53 := by rw [hk, Nat.mul_one]
  have he : (-↑(1 + 52 : Nat) : Int) = -53 := by rw [hk]; rfl
  rw [hsign, hmul, he]
  rw [ofScientific_shift_mul_eq m hm0 hm]
  exact roundWithAccuracy_shift_right Sign.positive (m <<< (52 - m.log2)) (m.log2 + 1)
    (-53) ((m.log2 : Int) - 52) hpos (ofScientific_shift_target m hm0 hm) (by omega)
    (targetExponent_shifted m hm0 hm)

/-! ## The canonical shape of an unpacked binary64 value -/

/-- The unpacked values that `UnpackedFloat.unpack` can produce for `binary64`: a finite
value is either normal (`m.log2 = 52`, exponent in the finite range) or subnormal
(`m.log2 < 52` with the smallest exponent `-1074`).  The exponent bounds follow from
`Format.targetExponent`; `971` is the largest finite exponent (`2046 - 1075`). -/
def CanonicalBinary64 : UnpackedFloat → Prop
  | .notANumber => True
  | .infinity _ => True
  | .zero _ => True
  | .finite _ m e _ =>
      (m.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (m.log2 < 52 ∧ e = -1074)

/-- A finite value in canonical shape has its exponent as the `Format.targetExponent`
fixed point. -/
theorem canonical_targetExponent {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : CanonicalBinary64 (.finite s m e hm)) :
    Format.targetExponent Format.binary64 (Float.Model.totalExponent m e) = e := by
  unfold Format.targetExponent Float.Model.totalExponent
  rcases h with ⟨hlog, hlo, hhi⟩ | ⟨hlog, rfl⟩
  · rw [hlog]
    have hbias : Format.binary64.mantissaBits = 53 := by decide
    have hmin : Format.binary64.minExponent = -1074 := by decide
    rw [hbias, hmin]
    rw [show (↑(52 : Nat) : Int) + 1 + e - (↑(53 : Nat) : Int) = e by omega]
    rw [Int.max_def]
    by_cases hge : e ≤ -1074
    · rw [if_pos hge]
      omega
    · rw [if_neg hge]
  · have hbias : Format.binary64.mantissaBits = 53 := by decide
    have hmin : Format.binary64.minExponent = -1074 := by decide
    rw [hbias, hmin]
    rw [show (↑m.log2 : Int) + 1 + (-1074) - (↑(53 : Nat) : Int) = (↑m.log2 : Int) - 1126 by omega]
    rw [Int.max_def]
    rw [if_pos (by omega)]

/-- The mantissa of a normal binary64 value, read back from its packed low bits. -/
theorem toNat_append_one (v : BitVec 52) :
    ((1#1 ++ v).toNat) = 2^52 + v.toNat := by
  rw [BitVec.toNat_append]
  have h1 : (1#1 : BitVec 1).toNat = 1 := by decide
  rw [h1, Nat.one_shiftLeft, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt v.isLt]
  omega

/-- Every value produced by `unpack` for `binary64` has the canonical shape. -/
theorem canonical_unpack (b : BitVec Format.binary64.numBits) :
    CanonicalBinary64 (UnpackedFloat.unpack Format.binary64 b) := by
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · split <;> simp [CanonicalBinary64]
  · rename_i hneneg
    split
    · -- subnormal exponent field: the value is zero or a subnormal
      rename_i hezero
      split
      · simp [CanonicalBinary64]
      · rename_i hmne
        simp only [CanonicalBinary64]
        right
        constructor
        · rw [Nat.log2_lt (n := (UnpackedFloat.unpackMantissa b).toNat) (by
            intro hzero
            exact hmne (by
              apply BitVec.toNat_inj.mp
              simpa using hzero))]
          exact (UnpackedFloat.unpackMantissa b).isLt
        · rw [hezero]
          decide
    · -- normal exponent field
      rename_i hnenegzero
      simp only [CanonicalBinary64]
      left
      constructor
      · apply (Nat.log2_eq_iff (n := (1#1 ++ UnpackedFloat.unpackMantissa b).toNat) (by
            rw [toNat_append_one]
            have hb := (UnpackedFloat.unpackMantissa b).isLt
            have h2 : 2 ^ Format.binary64.mantissaBitsWithoutImplicit = 2^52 := by decide
            rw [h2] at hb
            have hp : 0 < 2^52 := Nat.two_pow_pos 52
            omega)).mpr
        rw [toNat_append_one,
          show 2^(52+1) = 2^52 * 2 by rw [Nat.pow_succ]]
        have hb := (UnpackedFloat.unpackMantissa b).isLt
        have h2 : 2 ^ Format.binary64.mantissaBitsWithoutImplicit = 2^52 := by decide
        rw [h2] at hb
        have hp : 0 < 2^52 := Nat.two_pow_pos 52
        omega
      · constructor
        · have hpos : 0 < (UnpackedFloat.unpackExponent b).toNat :=
            BitVec.toNat_pos_of_ne_zero hnenegzero
          have hlt : (UnpackedFloat.unpackExponent b).toNat < 2047 := by
            have hne : (UnpackedFloat.unpackExponent b).toNat ≠ 2047 := by
              intro h
              apply hneneg
              apply BitVec.toNat_inj.mp
              have h2047 : (-1#11 : BitVec 11).toNat = 2047 := by decide
              rw [h2047]
              exact h
            have hb := (UnpackedFloat.unpackExponent b).isLt
            have h2 : 2 ^ Format.binary64.exponentBits = 2048 := by decide
            rw [h2] at hb
            omega
          have hbias : Format.binary64.exponentBias = 1023 := by decide
          simp only [hbias]
          omega
        · have hpos : 0 < (UnpackedFloat.unpackExponent b).toNat :=
            BitVec.toNat_pos_of_ne_zero hnenegzero
          have hlt : (UnpackedFloat.unpackExponent b).toNat < 2047 := by
            have hne : (UnpackedFloat.unpackExponent b).toNat ≠ 2047 := by
              intro h
              apply hneneg
              apply BitVec.toNat_inj.mp
              have h2047 : (-1#11 : BitVec 11).toNat = 2047 := by decide
              rw [h2047]
              exact h
            have hb := (UnpackedFloat.unpackExponent b).isLt
            have h2 : 2 ^ Format.binary64.exponentBits = 2048 := by decide
            rw [h2] at hb
            omega
          have hbias : Format.binary64.exponentBias = 1023 := by decide
          simp only [hbias]
          omega

/-- `neg` changes only the sign, hence preserves the canonical shape. -/
theorem canonical_neg {x : UnpackedFloat} (hx : CanonicalBinary64 x) :
    CanonicalBinary64 x.neg := by
  cases x with
  | notANumber => simp [CanonicalBinary64, UnpackedFloat.neg]
  | infinity s => simp [CanonicalBinary64, UnpackedFloat.neg]
  | zero s => simp [CanonicalBinary64, UnpackedFloat.neg]
  | finite s m e hm =>
    show (m.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨ (m.log2 < 52 ∧ e = -1074)
    exact hx

/-! ## Packing the canonical values back -/

theorem pack_finite_normal_eq (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlog : m.log2 = 52) (hlo : (-1074 : Int) ≤ e) (hhi : e ≤ 971) :
    UnpackedFloat.pack Format.binary64 (.finite s m e hm)
      = UnpackedFloat.packComponents Format.binary64 s
          (BitVec.ofNat 11 (e + 1023 + 52).toNat) (BitVec.ofNat 52 m) := by
  unfold UnpackedFloat.pack
  simp only [hlog, Format.binary64, Format.mantissaBits, Format.exponentBits, Format.exponentBias]
  have hbias : 2 ^ (11 - 1) - 1 = 1023 := by decide
  have hp2048 : 2 ^ 11 = 2048 := by decide
  simp only [hbias, hp2048]
  have hno : ¬ (2048 ≤ (e + ↑(1023 : Nat) + ↑(52 : Nat)).toNat + 1) := by omega
  have hnorm : m.log2 + 1 = 1 + 52 := by omega
  simp only [hno, if_false, hnorm, if_true]
  rfl

theorem pack_finite_subnormal_eq (s : Sign) (m : Nat) (hm : 0 < m)
    (hlog : m.log2 < 52) :
    UnpackedFloat.pack Format.binary64 (.finite s m (-1074) (by omega))
      = UnpackedFloat.packComponents Format.binary64 s (0#11) (BitVec.ofNat 52 m) := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.mantissaBits, Format.exponentBits, Format.exponentBias]
  have hbias : 2 ^ (11 - 1) - 1 = 1023 := by decide
  have hp2048 : 2 ^ 11 = 2048 := by decide
  simp only [hbias, hp2048]
  have hno : ¬ (2048 ≤ ((-1074 : Int) + ↑(1023 : Nat) + ↑(52 : Nat)).toNat + 1) := by omega
  have hnotnorm : m.log2 + 1 ≠ 1 + 52 := by omega
  simp only [hno, if_false, hnotnorm, if_false]

theorem unpack_pack_finite_normal (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlog : m.log2 = 52) (hlo : (-1074 : Int) ≤ e) (hhi : e ≤ 971) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s m e hm))
      = .finite s m e hm := by
  rw [pack_finite_normal_eq s m e hm hlog hlo hhi]
  unfold UnpackedFloat.unpack
  simp only [unpackMantissa_packComponents, unpackExponent_packComponents, unpackSign_packComponents,
    Sign.ofBitVec_toBitVec]
  have hBpos : 0 < (e + 1023 + 52).toNat := by omega
  have hBlt : (e + 1023 + 52).toNat < 2047 := by omega
  have hne_neg : ¬ (BitVec.ofNat 11 (e + 1023 + 52).toNat = (-1#11)) := by
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at hto
    omega
  have hne_zero : ¬ (BitVec.ofNat 11 (e + 1023 + 52).toNat = (0#11)) := by
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at hto
    omega
  rw [if_neg hne_neg, if_neg hne_zero]
  have hBto : (BitVec.ofNat 11 (e + 1023 + 52).toNat).toNat = (e + 1075).toNat := by
    rw [BitVec.toNat_ofNat]
    have hlt : (e + 1023 + 52).toNat < 2048 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    congr 1
    omega
  have hmant : ((1#1 ++ BitVec.ofNat 52 m).toNat) = m := by
    rw [BitVec.toNat_append]
    simp only [BitVec.toNat_one, BitVec.toNat_ofNat]
    have hm_lt : m < 2^53 := by
      have hb := (Nat.log2_eq_iff (n := m) (k := 52) (by omega)).mp hlog
      omega
    have hm_ge : 2^52 ≤ m := ((Nat.log2_eq_iff (n := m) (k := 52) (by omega)).mp hlog).1
    have hlow : m % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
    have hshift : 1 <<< 52 = 2^52 := Nat.one_shiftLeft 52
    rw [hshift]
    have hor : 2^52 ||| m % 2^52 = m % 2^52 ||| 2^52 := Nat.or_comm _ _
    rw [hor, Nat.or_two_pow_eq_add_of_lt hlow]
    have hdiv : m / 2^52 = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have hmodadd : m % 2^52 + 2^52 = m := by
      rw [← Nat.div_add_mod m (2^52)]
      omega
    omega
  have hbias : Format.binary64.exponentBias = 1023 := by decide
  simp only [hBto, hmant, hbias]
  rw [show (↑(e + 1075).toNat : Int) - (↑(1023 : Nat) + ↑(52 : Nat)) = e by omega]

theorem unpack_pack_finite_subnormal (s : Sign) (m : Nat) (hm : 0 < m)
    (hlog : m.log2 < 52) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s m (-1074) (by omega)))
      = .finite s m (-1074) (by omega) := by
  rw [pack_finite_subnormal_eq s m hm hlog]
  unfold UnpackedFloat.unpack
  simp only [unpackMantissa_packComponents, unpackExponent_packComponents, unpackSign_packComponents,
    Sign.ofBitVec_toBitVec]
  have hne_neg : ¬ ((0#11 : BitVec 11) = (-1#11)) := by decide
  rw [if_neg hne_neg]
  have hpos : 0 < (BitVec.ofNat 52 m).toNat := by
    rw [BitVec.toNat_ofNat]
    have hm_lt : m < 2^52 := (Nat.log2_lt (by omega)).mp hlog
    simp [Nat.mod_eq_of_lt hm_lt, hm]
  have hmant : (BitVec.ofNat 52 m).toNat = m := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.log2_lt (by omega)).mp hlog)
  have hne_zero : ¬ ((BitVec.ofNat 52 m) = (0#52)) := by
    intro h
    have hto := congrArg BitVec.toNat h
    rw [hmant, BitVec.toNat_zero] at hto
    omega
  simp only [↓reduceIte]
  rw [dif_neg hne_zero]
  simp only [hmant, BitVec.toNat_zero, Format.binary64, Format.exponentBias,
    Format.mantissaBitsWithoutImplicit]
  rfl

/-- Packed infinity unpacks back to the signed infinity. -/
theorem unpack_packedInfinity (s : Sign) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packedInfinity Format.binary64 s) = .infinity s := by
  unfold UnpackedFloat.packedInfinity
  simp [UnpackedFloat.unpack]

/-- On the canonical image of `unpack`, `pack` inverts `unpack`. -/
theorem unpack_pack_of_canonical {x : UnpackedFloat} (hx : CanonicalBinary64 x) :
    UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 x) = x := by
  cases x with
  | notANumber =>
    show UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packedNaN Format.binary64) = .notANumber
    exact UnpackedFloat.unpack_packedNaN
  | infinity s =>
    exact unpack_packedInfinity s
  | zero s =>
    show UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packedZero Format.binary64 s) = .zero s
    exact UnpackedFloat.unpack_packedZero
  | finite s m e hm =>
    unfold CanonicalBinary64 at hx
    rcases hx with ⟨hlog, hlo, hhi⟩ | ⟨hlog, he⟩
    · exact unpack_pack_finite_normal s m e hm hlog hlo hhi
    · subst he
      exact unpack_pack_finite_subnormal s m hm hlog

/-! ## `Float.Model` bookkeeping

These apply to every `Float.Model`: the first three go through the bit pattern, while
`model_neg_unpack` uses canonicality of `unpack` and its preservation under `neg`. -/

theorem model_unpack_pack_apply (x : UnpackedFloat) :
    (Float.Model.pack x).unpack = UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 x) := by
  unfold Float.Model.unpack Float.Model.pack
  simp

theorem model_pack_unpack (f : Float.Model) : Float.Model.pack f.unpack = f := by
  rcases f with ⟨bits, valid⟩
  have hbits0 : (Float.Model.pack (Float.Model.mk bits valid).unpack).toBits = bits := by
    unfold Float.Model.pack Float.Model.unpack
    have h := UnpackedFloat.pack_unpack_of_valid (spec := Format.binary64) (b := bits.toBitVec) valid
    simp only [h, UInt64.ofBitVec_toBitVec]
  cases hX : Float.Model.pack (Float.Model.mk bits valid).unpack with
  | mk xbits xvalid =>
    have hbits : xbits = bits := by
      simpa [hX] using hbits0
    subst xbits
    rfl

theorem unpack_packComponents_positive (b : BitVec 64) :
    UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.packComponents Format.binary64 .positive
        (UnpackedFloat.unpackExponent b) (UnpackedFloat.unpackMantissa b))
    = (UnpackedFloat.unpack Format.binary64 b).abs := by
  unfold UnpackedFloat.unpack UnpackedFloat.abs
  simp only [unpackMantissa_packComponents, unpackExponent_packComponents, unpackSign_packComponents,
    Sign.ofBitVec_toBitVec]
  split
  · split <;> rfl
  · split
    · split
      · rfl
      · rename_i h; simp [h]
    · rfl

theorem valid_packComponents_positive {b : BitVec 64} (hb : Format.binary64.Valid b) :
    Format.binary64.Valid
      (UnpackedFloat.packComponents Format.binary64 .positive
        (UnpackedFloat.unpackExponent b) (UnpackedFloat.unpackMantissa b)) := by
  constructor
  intro he hm
  rw [unpackExponent_packComponents] at he
  rw [unpackMantissa_packComponents] at hm
  have hbNaN := hb.eq_packedNaN he hm
  subst hbNaN
  change UnpackedFloat.packComponents Format.binary64 .positive
      (UnpackedFloat.unpackExponent (UnpackedFloat.packedNaN Format.binary64))
      (UnpackedFloat.unpackMantissa (UnpackedFloat.packedNaN Format.binary64))
    = UnpackedFloat.packedNaN Format.binary64
  unfold UnpackedFloat.packedNaN
  simp only [unpackExponent_packComponents, unpackMantissa_packComponents]

theorem model_unpack_pack_abs (b : BitVec 64) (hb : Format.binary64.Valid b) :
    (Float.Model.pack (UnpackedFloat.unpack Format.binary64 b).abs).unpack
      = (UnpackedFloat.unpack Format.binary64 b).abs := by
  let b2 := UnpackedFloat.packComponents Format.binary64 .positive
    (UnpackedFloat.unpackExponent b) (UnpackedFloat.unpackMantissa b)
  have hv := valid_packComponents_positive hb
  have h1 : (UnpackedFloat.unpack Format.binary64 b).abs
      = UnpackedFloat.unpack Format.binary64 b2 := (unpack_packComponents_positive b).symm
  rw [h1]
  rw [model_unpack_pack_apply, UnpackedFloat.pack_unpack_of_valid hv]

theorem model_abs_unpack (f : Float.Model) :
    (Float.Model.abs f).unpack = f.unpack.abs := by
  unfold Float.Model.abs
  exact model_unpack_pack_abs f.toBits.toBitVec f.valid

theorem model_neg_unpack (f : Float.Model) :
    (Float.Model.neg f).unpack = f.unpack.neg := by
  unfold Float.Model.neg
  rw [model_unpack_pack_apply]
  exact unpack_pack_of_canonical (canonical_neg (canonical_unpack f.toBits.toBitVec))

/-! ## The `ofNat`/`ofScientific` agreement -/

theorem normalize_zero (spec : Format) (z : Sign) :
    UnpackedFloat.normalize spec 0 0 z = .zero z := by
  unfold UnpackedFloat.normalize
  split
  · rename_i h
    exact absurd (Int.compare_eq_lt.mp h) (by omega)
  · rfl
  · rename_i h
    exact absurd (Int.compare_eq_gt.mp h) (by omega)

theorem ofNat_unpacked_zero :
    UnpackedFloat.ofNat Format.binary64 0 = .zero .positive := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt
  exact normalize_zero Format.binary64 .positive

/-- Unpacked `ofNat` and `ofScientific m 0` agree below `2^53`. -/
theorem ofNat_eq_ofScientific_unpacked (m : Nat) (hm : m < 2^53) :
    UnpackedFloat.ofNat Format.binary64 m =
      UnpackedFloat.ofScientific Format.binary64 m 0 := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [ofNat_unpacked_zero]
    unfold UnpackedFloat.ofScientific
    simp
  · obtain ⟨hpos, h1⟩ := ofNat_unpacked_formula m hm0 hm
    obtain ⟨_, h2⟩ := ofScientific_zero_unpacked_formula m hm0 hm
    rw [h1, h2]

theorem canonical_ofNat {m : Nat} (hm : m < 2^53) :
    CanonicalBinary64 (UnpackedFloat.ofNat Format.binary64 m) := by
  rcases Nat.eq_zero_or_pos m with hzero | hm0
  · subst hzero
    rw [ofNat_unpacked_zero]
    simp [CanonicalBinary64]
  · obtain ⟨hpos, hformula⟩ := ofNat_unpacked_formula m hm0 hm
    rw [hformula]
    show ((m <<< (52 - m.log2)).log2 = 52 ∧
        (-1074 : Int) ≤ (m.log2 : Int) - 52 ∧ (m.log2 : Int) - 52 ≤ 971) ∨
      ((m <<< (52 - m.log2)).log2 < 52 ∧ (m.log2 : Int) - 52 = -1074)
    left
    refine ⟨log2_shiftLeft_52 hm0 hm, ?_, ?_⟩
    · have h0 : (0 : Int) ≤ (m.log2 : Int) := Int.natCast_nonneg _
      omega
    · have h53 : m.log2 < 53 := (Nat.log2_lt (by omega)).mpr hm
      omega

/-! ## Building blocks of the fast path -/

/-- The model value of `1.0`, as unpacked by the model. -/
def oneUnpacked : UnpackedFloat :=
  .finite .positive (2 ^ 52) (-52) (by decide)

theorem oneUnpacked_canonical : CanonicalBinary64 oneUnpacked := by
  show ((2^52).log2 = 52 ∧ (-1074 : Int) ≤ -52 ∧ (-52 : Int) ≤ 971) ∨
    ((2^52).log2 < 52 ∧ (-52 : Int) = -1074)
  left
  exact ⟨Nat.log2_two_pow, by decide, by decide⟩

/-- The power-of-ten operand `Float.exactlyRepresentablePowersOfTen[0]` is `1.0`. -/
theorem powerOfTen_zero_unpack :
    (Float.ofBits 0x3FF0000000000000).toModel.unpack = oneUnpacked := by
  have hpack : UnpackedFloat.pack Format.binary64 oneUnpacked
      = (0x3FF0000000000000 : UInt64).toBitVec := by decide
  have hbits : (0x3FF0000000000000 : UInt64).toBitVec
      = UnpackedFloat.pack Format.binary64 oneUnpacked := hpack.symm
  show (Float.Model.pack
      (UnpackedFloat.unpack Format.binary64 (0x3FF0000000000000 : UInt64).toBitVec)).unpack
    = oneUnpacked
  rw [hbits, unpack_pack_of_canonical oneUnpacked_canonical, model_unpack_pack_apply,
    unpack_pack_of_canonical oneUnpacked_canonical]

/-- The `UInt64.toFloat` operand of the fast path, at the model level. -/
theorem toUInt64_toFloat_toModel_of_lt_two_pow53 {m : Nat} (hm : m < 2^53) :
    (m.toUInt64.toFloat).toModel = Float.Model.ofNat m := by
  have hlt : m < 2^64 := by omega
  have h : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by simpa using hlt)
  show Float.Model.pack (UnpackedFloat.ofNat Format.binary64 (UInt64.ofNat m).toNat)
      = Float.Model.pack (UnpackedFloat.ofNat Format.binary64 m)
  rw [h]

theorem log2_mul_two_pow {a k : Nat} (ha : a ≠ 0) :
    (a * 2^k).log2 = a.log2 + k := by
  rw [← Nat.shiftLeft_eq]
  exact log2_shiftLeft_eq ha

/-- Multiplying a canonical value by `1.0` is the identity on the model. -/
theorem mul_one_canonical {x : UnpackedFloat} (hx : CanonicalBinary64 x) :
    UnpackedFloat.mul Format.binary64 x oneUnpacked = x := by
  cases x with
  | notANumber => rfl
  | infinity s =>
    unfold oneUnpacked UnpackedFloat.mul
    cases s <;> rfl
  | zero s =>
    unfold oneUnpacked UnpackedFloat.mul
    cases s <;> rfl
  | finite s m e hm =>
    have hc : Format.targetExponent Format.binary64 (Float.Model.totalExponent m e) = e :=
      canonical_targetExponent hx
    have hlog : (m * 2^52).log2 = m.log2 + 52 := log2_mul_two_pow (by omega)
    have htotal : Float.Model.totalExponent (m * 2^52) (e - 52)
        = Float.Model.totalExponent m e := by
      unfold Float.Model.totalExponent
      rw [hlog]
      omega
    have hTtarget : Format.targetExponent Format.binary64
        (Float.Model.totalExponent (m * 2^52) (e - 52)) = e := by
      rw [htotal, hc]
    have hmul : UnpackedFloat.mul Format.binary64 (.finite s m e hm) oneUnpacked
        = roundWithAccuracy Format.binary64 s (m * 2^52) (e - 52) Accuracy.exact := by
      unfold oneUnpacked UnpackedFloat.mul
      dsimp only
      have hs : s * Sign.positive = s := by cases s <;> rfl
      rw [hs]
      congr 2
    rw [hmul]
    simpa using roundWithAccuracy_shift_right s m 52 (e - 52) e hm hTtarget (by omega) hc

/-! ## Zero and negative zero -/

theorem pack_zero_model : Float.Model.pack (.zero .positive) = (0 : Float).toModel := by
  decide

theorem pack_negZero_model : Float.Model.pack (.zero .negative) = (-0.0 : Float).toModel := by
  decide

theorem unpack_zero_model : (0 : Float).toModel.unpack = .zero .positive := by
  rw [← pack_zero_model, model_unpack_pack_apply]
  exact UnpackedFloat.unpack_packedZero

theorem isFinite_abs (u : UnpackedFloat) : u.abs.isFinite = u.isFinite := by
  cases u <;> rfl

/-! ## Sign and zero case analyses -/

/-- Concrete `lt` facts against positive zero. -/
theorem lt_finite_negative_zero {m : Nat} {e : Int} {hm : 0 < m} :
    UnpackedFloat.lt (.finite .negative m e hm) (.zero .positive) = true := rfl

theorem lt_finite_positive_zero {m : Nat} {e : Int} {hm : 0 < m} :
    UnpackedFloat.lt (.finite .positive m e hm) (.zero .positive) = false := rfl

theorem lt_infinity_positive_zero :
    UnpackedFloat.lt (.infinity .positive) (.zero .positive) = false := rfl

theorem lt_zero_zero {s : Sign} :
    UnpackedFloat.lt (.zero s) (.zero .positive) = false := rfl

/-- A finite model value that does not compare below zero and is not `-0.0` is its own
absolute value. -/
theorem abs_eq_self_of_lt_zero_false {f : Float} (hf : Float.isFinite f = true)
    (hne : f ≠ (-0.0)) (hlt : Float.lt f 0 = false) :
    f.toModel.unpack.abs = f.toModel.unpack := by
  have hf' : f.toModel.unpack.isFinite = true := hf
  have hlt' : UnpackedFloat.lt f.toModel.unpack (0 : Float).toModel.unpack = false := hlt
  rw [unpack_zero_model] at hlt'
  generalize h : f.toModel.unpack = u at hf' hlt' ⊢
  cases u with
  | notANumber =>
    have hf'' : (false : Bool) = true := hf'
    cases hf''
  | infinity s =>
    have hf'' : (false : Bool) = true := hf'
    cases hf''
  | zero s =>
    cases s
    · exfalso
      apply hne
      have h1 : f.toModel = (-0.0 : Float).toModel := by
        rw [← model_pack_unpack f.toModel, h]
        exact pack_negZero_model
      exact congrArg Float.ofModel h1
    · rfl
  | finite s m e hm =>
    cases s
    · rw [lt_finite_negative_zero] at hlt'
      cases hlt'
    · rfl

/-- A finite model value that compares below zero is a finite negative value. -/
theorem unpack_finite_negative_of_lt_zero_true {f : Float} (hf : Float.isFinite f = true)
    (hlt : Float.lt f 0 = true) :
    ∃ (m : Nat) (e : Int) (hm : 0 < m), f.toModel.unpack = .finite .negative m e hm := by
  have hf' : f.toModel.unpack.isFinite = true := hf
  have hlt' : UnpackedFloat.lt f.toModel.unpack (0 : Float).toModel.unpack = true := hlt
  rw [unpack_zero_model] at hlt'
  generalize h : f.toModel.unpack = u at hf' hlt' ⊢
  cases u with
  | notANumber =>
    have hf'' : (false : Bool) = true := hf'
    cases hf''
  | infinity s =>
    cases s
    · have hf'' : (false : Bool) = true := hf'
      cases hf''
    · rw [lt_infinity_positive_zero] at hlt'
      cases hlt'
  | zero s =>
    rw [lt_zero_zero (s := s)] at hlt'
    cases hlt'
  | finite s m e hm =>
    cases s
    · exact ⟨m, e, hm, rfl⟩
    · rw [lt_finite_positive_zero] at hlt'
      cases hlt'

/-- A value whose absolute value is positive zero is one of the two zeros. -/
theorem unpack_eq_zero_of_abs_eq_zero {u : UnpackedFloat}
    (h : u.abs = .zero .positive) : u = .zero .positive ∨ u = .zero .negative := by
  cases u with
  | notANumber =>
    simp only [UnpackedFloat.abs] at h
    cases h
  | infinity s =>
    simp only [UnpackedFloat.abs] at h
    cases h
  | zero s =>
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  | finite s m e hm =>
    simp only [UnpackedFloat.abs] at h
    cases h

/-! ## The five `Float`-level facts -/

theorem abs_isFinite : ∀ f : Float, Float.isFinite f = true →
    (Float.abs f).toModel.isFinite = true := by
  intro f hf
  show (f.toModel.abs).isFinite = true
  rw [Float.Model.isFinite, model_abs_unpack, isFinite_abs]
  exact hf

theorem abs_of_nonneg : ∀ f : Float, Float.isFinite f = true → f ≠ (-0.0) →
    Float.lt f 0 = false → Float.Model.abs f.toModel = f.toModel := by
  intro f hf hne hlt
  have hu : f.toModel.unpack.abs = f.toModel.unpack := abs_eq_self_of_lt_zero_false hf hne hlt
  rw [Float.Model.abs, hu, model_pack_unpack f.toModel]

theorem neg_abs_of_neg : ∀ f : Float, Float.isFinite f = true → Float.lt f 0 = true →
    Float.Model.neg (Float.Model.abs f.toModel) = f.toModel := by
  intro f hf hlt
  obtain ⟨m, e, hm, hu⟩ := unpack_finite_negative_of_lt_zero_true hf hlt
  have h1 : Float.Model.neg (Float.Model.abs f.toModel)
      = Float.Model.pack (.finite .negative m e hm) := by
    rw [← model_pack_unpack (Float.Model.neg (Float.Model.abs f.toModel))]
    rw [model_neg_unpack]
    rw [model_abs_unpack, hu]
    rfl
  have h2 : f.toModel = Float.Model.pack (.finite .negative m e hm) := by
    rw [← model_pack_unpack f.toModel, hu]
  rw [h1, h2]

theorem ofNat_eq_ofScientific : ∀ m : Nat, (Float.ofNat m).toModel =
    Float.Model.ofScientific m 0 := by
  intro m
  unfold Float.ofNat
  change (Float.ofScientific m false 0).toModel = Float.Model.ofScientific m 0
  unfold Float.ofScientific
  split
  · rename_i h
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    let power : Float := Float.exactlyRepresentablePowersOfTen[0]'(by decide)
    have hm : m < 2^53 := h.1
    have h1 : (m.toUInt64.toFloat).toModel = Float.Model.ofNat m :=
      toUInt64_toFloat_toModel_of_lt_two_pow53 hm
    have h2 : power.toModel = (Float.ofBits 0x3FF0000000000000).toModel := by decide
    have hmul : (Float.mul (m.toUInt64.toFloat) power).toModel
        = Float.Model.mul (Float.Model.ofNat m)
            (Float.ofBits 0x3FF0000000000000).toModel := by
      show Float.Model.mul (m.toUInt64.toFloat).toModel power.toModel = _
      rw [h1, h2]
    show (Float.mul (m.toUInt64.toFloat) power).toModel
      = Float.Model.ofScientific m 0
    rw [hmul]
    have hcanon : CanonicalBinary64 (UnpackedFloat.ofNat Format.binary64 m) := canonical_ofNat hm
    have hu1 : (Float.Model.ofNat m).unpack = UnpackedFloat.ofNat Format.binary64 m := by
      rw [Float.Model.ofNat, model_unpack_pack_apply]
      exact unpack_pack_of_canonical hcanon
    have hu2 : (Float.ofBits 0x3FF0000000000000).toModel.unpack = oneUnpacked :=
      powerOfTen_zero_unpack
    show Float.Model.pack (UnpackedFloat.mul Format.binary64
        (Float.Model.ofNat m).unpack ((Float.ofBits 0x3FF0000000000000).toModel).unpack)
      = Float.Model.ofScientific m 0
    rw [hu1, hu2, mul_one_canonical hcanon]
    rw [Float.Model.ofScientific, ← ofNat_eq_ofScientific_unpacked m hm]
  · rename_i h
    dsimp only
    simp

theorem abs_eq_zero : ∀ f : Float, Float.isFinite f = true → Float.abs f = 0 →
    f = 0 ∨ f = (-0.0) := by
  intro f _hf habs
  have h1 : (Float.Model.abs f.toModel).unpack = (0 : Float).toModel.unpack := by
    have := congrArg Float.Model.unpack (congrArg Float.toModel habs)
    simpa only [Float.abs] using this
  rw [unpack_zero_model, model_abs_unpack] at h1
  rcases unpack_eq_zero_of_abs_eq_zero h1 with hz | hz
  · left
    have hm : f.toModel = (0 : Float).toModel := by
      rw [← model_pack_unpack f.toModel, hz, pack_zero_model]
    exact congrArg Float.ofModel hm
  · right
    have hm : f.toModel = (-0.0 : Float).toModel := by
      rw [← model_pack_unpack f.toModel, hz, pack_negZero_model]
    exact congrArg Float.ofModel hm

end Zjson.Python.FloatGlue
