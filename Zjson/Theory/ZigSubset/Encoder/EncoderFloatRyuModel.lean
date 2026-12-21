/-
Exact nearest-even model obligation for `Float.Model.ofScientific` over the
finite binary64 range.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Python.FloatGlue

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Float.Model
open Float.Model.UnpackedFloat
open Zjson.Python.FloatGlue

attribute [local simp] Rat.intCast_natCast Rat.intCast_ofNat

/-- Exact binary64 overflow threshold `(2^55 - 2) * 2^969`, the midpoint
between the largest finite binary64 and `2^1024`. -/
def overflowBoundary : ExactRat :=
  exactBinaryScaled (Int.ofNat (2^55 - 2)) 969

/-! ## Rational bridge and exact-rational arithmetic -/

private def exactRatToRat (a : ExactRat) : Rat :=
  (a.1 : Rat) / (a.2 : Rat)

private theorem exactMulPow_den_pos (c : Int) (base : Nat) (hb : 0 < base) (e : Int) :
    0 < (exactMulPow c base e).2 := by
  by_cases h : 0 ≤ e
  · simp [exactMulPow, h]
  · simp [exactMulPow, h, Nat.pow_pos hb]

private theorem exactDecimalValue_den_pos (m : Nat) (e : Int) :
    0 < (exactDecimalValue m e).2 :=
  exactMulPow_den_pos (Int.ofNat m) 10 (by decide) e

private theorem exactBinaryScaled_den_pos (c : Int) (e : Int) :
    0 < (exactBinaryScaled c e).2 :=
  exactMulPow_den_pos c 2 (by decide) e

private theorem exactUnpackedValue_den_pos (u : UnpackedFloat) :
    0 < (exactUnpackedValue u).2 := by
  cases u with
  | zero _ => simp [exactUnpackedValue]
  | infinity _ => simp [exactUnpackedValue]
  | notANumber => simp [exactUnpackedValue]
  | finite s m e _ =>
      cases s <;>
        exact exactMulPow_den_pos _ 2 (by decide) e

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  apply Rat.inv_eq_of_mul_eq_one (a := 1) (b := 1)
  rw [Rat.mul_one]

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, rat_inv_one, Rat.mul_one]

private theorem rat_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 :=
  (Rat.intCast_natCast 1).symm.trans Rat.intCast_one

private theorem rat_natCast_two : ((2 : Nat) : Rat) = 2 := by
  rw [← Rat.intCast_natCast 2]
  exact Rat.intCast_ofNat (a := 2)

private theorem rat_natCast_ten : ((10 : Nat) : Rat) = 10 := by
  rw [← Rat.intCast_natCast 10]
  exact Rat.intCast_ofNat (a := 10)

private theorem rat_pow_ten_nat (k : Nat) : (10 : Rat) ^ k = ((10 ^ k : Nat) : Rat) := by
  rw [← rat_natCast_ten]
  exact (Rat.natCast_pow 10 k).symm

private theorem rat_pow_two_nat (k : Nat) : (2 : Rat) ^ k = ((2 ^ k : Nat) : Rat) := by
  rw [← rat_natCast_two]
  exact (Rat.natCast_pow 2 k).symm

private theorem int_ofNat_cast_rat (m : Nat) : ((Int.ofNat m : Int) : Rat) = (m : Rat) := by
  change ((m : Int) : Rat) = (m : Rat)
  exact Rat.intCast_natCast m

private theorem rat_div_le_div_iff {a b d e : Rat} (hd : 0 < d) (he : 0 < e) :
    a / d ≤ b / e ↔ a * e ≤ b * d := by
  have hdn : d ≠ 0 := Rat.ne_of_gt hd
  have hen : e ≠ 0 := Rat.ne_of_gt he
  have hprod : 0 < d * e := Rat.mul_pos hd he
  have hL : (a / d) * (d * e) = a * e := by
    calc (a / d) * (d * e)
        = ((a / d) * d) * e := by rw [← Rat.mul_assoc]
      _ = a * e := by rw [Rat.div_mul_cancel hdn]
  have hR : (b / e) * (d * e) = b * d := by
    calc (b / e) * (d * e)
        = (b / e) * (e * d) := by rw [Rat.mul_comm d e]
      _ = ((b / e) * e) * d := by rw [← Rat.mul_assoc]
      _ = b * d := by rw [Rat.div_mul_cancel hen]
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hprod)
    rw [hL, hR] at h1
    exact h1
  · intro h
    apply Rat.le_of_mul_le_mul_right (c := d * e) _ hprod
    rw [hL, hR]
    exact h

private theorem rat_div_lt_div_iff {a b d e : Rat} (hd : 0 < d) (he : 0 < e) :
    a / d < b / e ↔ a * e < b * d := by
  have hdn : d ≠ 0 := Rat.ne_of_gt hd
  have hen : e ≠ 0 := Rat.ne_of_gt he
  have hprod : 0 < d * e := Rat.mul_pos hd he
  have hL : (a / d) * (d * e) = a * e := by
    calc (a / d) * (d * e)
        = ((a / d) * d) * e := by rw [← Rat.mul_assoc]
      _ = a * e := by rw [Rat.div_mul_cancel hdn]
  have hR : (b / e) * (d * e) = b * d := by
    calc (b / e) * (d * e)
        = (b / e) * (e * d) := by rw [Rat.mul_comm d e]
      _ = ((b / e) * e) * d := by rw [← Rat.mul_assoc]
      _ = b * d := by rw [Rat.div_mul_cancel hen]
  constructor
  · intro h
    have h1 := Rat.mul_lt_mul_of_pos_right h hprod
    rw [hL, hR] at h1
    exact h1
  · intro h
    apply Rat.lt_of_mul_lt_mul_right (c := d * e) _ (Rat.le_of_lt hprod)
    rw [hL, hR]
    exact h

private theorem rat_div_eq_div_iff {a b d e : Rat} (hd : 0 < d) (he : 0 < e) :
    a / d = b / e ↔ a * e = b * d := by
  constructor
  · intro h
    have h1 : a * e ≤ b * d := by
      exact (rat_div_le_div_iff hd he).mp (by rw [h]; exact Rat.le_refl)
    have h2 : b * d ≤ a * e := by
      exact (rat_div_le_div_iff he hd).mp (by rw [h]; exact Rat.le_refl)
    exact Rat.le_antisymm h1 h2
  · intro h
    apply Rat.le_antisymm
    · exact (rat_div_le_div_iff hd he).mpr (by rw [h]; exact Rat.le_refl)
    · exact (rat_div_le_div_iff he hd).mpr (by rw [h]; exact Rat.le_refl)

private theorem exactRatLe_iff_toRat_le {a b : ExactRat}
    (ha : 0 < a.2) (hb : 0 < b.2) :
    exactRatLe a b ↔ exactRatToRat a ≤ exactRatToRat b := by
  have hda : (0 : Rat) < (a.2 : Rat) := Rat.natCast_pos.mpr ha
  have hdb : (0 : Rat) < (b.2 : Rat) := Rat.natCast_pos.mpr hb
  have hleft : (a.1 : Rat) * (b.2 : Rat) = ((a.1 * (b.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  have hright : (b.1 : Rat) * (a.2 : Rat) = ((b.1 * (a.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  unfold exactRatLe exactRatToRat
  rw [rat_div_le_div_iff hda hdb]
  rw [hleft, hright]
  exact Rat.intCast_le_intCast.symm

private theorem exactRatLt_iff_toRat_lt {a b : ExactRat}
    (ha : 0 < a.2) (hb : 0 < b.2) :
    exactRatLt a b ↔ exactRatToRat a < exactRatToRat b := by
  have hda : (0 : Rat) < (a.2 : Rat) := Rat.natCast_pos.mpr ha
  have hdb : (0 : Rat) < (b.2 : Rat) := Rat.natCast_pos.mpr hb
  have hleft : (a.1 : Rat) * (b.2 : Rat) = ((a.1 * (b.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  have hright : (b.1 : Rat) * (a.2 : Rat) = ((b.1 * (a.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  unfold exactRatLt exactRatToRat
  rw [rat_div_lt_div_iff hda hdb]
  rw [hleft, hright]
  exact Rat.intCast_lt_intCast.symm

private theorem exactRatEq_iff_toRat_eq {a b : ExactRat}
    (ha : 0 < a.2) (hb : 0 < b.2) :
    exactRatEq a b ↔ exactRatToRat a = exactRatToRat b := by
  have hda : (0 : Rat) < (a.2 : Rat) := Rat.natCast_pos.mpr ha
  have hdb : (0 : Rat) < (b.2 : Rat) := Rat.natCast_pos.mpr hb
  have hleft : (a.1 : Rat) * (b.2 : Rat) = ((a.1 * (b.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  have hright : (b.1 : Rat) * (a.2 : Rat) = ((b.1 * (a.2 : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast]
  unfold exactRatEq exactRatToRat
  rw [rat_div_eq_div_iff hda hdb]
  rw [hleft, hright]
  exact Rat.intCast_inj.symm

private theorem rat_eq_of_mul_eq_pos {x y c : Rat} (hc : 0 < c) (h : x * c = y * c) :
    x = y := by
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right (c := c) _ hc
    rw [h]
    exact Rat.le_refl
  · apply Rat.le_of_mul_le_mul_right (c := c) _ hc
    rw [h]
    exact Rat.le_refl

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

private theorem rat_sub_div_eq (x y : Rat) {d e : Rat} (hd : 0 < d) (he : 0 < e) :
    x / d - y / e = (x * e - y * d) / (d * e) := by
  have hdn : d ≠ 0 := Rat.ne_of_gt hd
  have hen : e ≠ 0 := Rat.ne_of_gt he
  have hprod : 0 < d * e := Rat.mul_pos hd he
  have hL1 : (x / d) * (d * e) = x * e := by
    calc (x / d) * (d * e)
        = ((x / d) * d) * e := by rw [← Rat.mul_assoc]
      _ = x * e := by rw [Rat.div_mul_cancel hdn]
  have hR1 : (y / e) * (d * e) = y * d := by
    calc (y / e) * (d * e)
        = (y / e) * (e * d) := by rw [Rat.mul_comm d e]
      _ = ((y / e) * e) * d := by rw [← Rat.mul_assoc]
      _ = y * d := by rw [Rat.div_mul_cancel hen]
  have hL : (x / d - y / e) * (d * e) = x * e - y * d := by
    calc (x / d - y / e) * (d * e)
        = (x / d) * (d * e) - (y / e) * (d * e) := rat_sub_mul _ _ _
      _ = x * e - y * d := by rw [hL1, hR1]
  have hR : ((x * e - y * d) / (d * e)) * (d * e) = x * e - y * d :=
    Rat.div_mul_cancel (Rat.ne_of_gt hprod)
  apply rat_eq_of_mul_eq_pos hprod
  rw [hL, hR]

private theorem rat_abs_div_pos {x d : Rat} (hd : 0 < d) :
    (x / d).abs = x.abs / d := by
  have hdinv : 0 < d⁻¹ := Rat.inv_pos.mpr hd
  by_cases hx : 0 ≤ x
  · have hxd : 0 ≤ x / d := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg hx (Rat.le_of_lt hdinv)
    rw [Rat.abs_of_nonneg hxd, Rat.abs_of_nonneg hx]
  · have hxneg : x < 0 := Rat.not_le.mp hx
    have hxle : x ≤ 0 := Rat.le_of_lt hxneg
    have hxd : x / d ≤ 0 := by
      rw [Rat.div_def]
      have h := Rat.mul_le_mul_of_nonneg_right hxle (Rat.le_of_lt hdinv)
      simpa using h
    rw [Rat.abs_of_nonpos hxd, Rat.abs_of_nonpos hxle]
    rw [Rat.div_def, Rat.div_def]
    exact (Rat.neg_mul x d⁻¹).symm

private theorem int_itae_abs_cast (d : Int) :
    ((if d < 0 then -d else d : Int) : Rat) = (d : Rat).abs := by
  by_cases h : d < 0
  · have hrat : (d : Rat) < 0 := Rat.intCast_lt_intCast.mpr h
    rw [if_pos h, Rat.intCast_neg, Rat.abs_of_nonpos (Rat.le_of_lt hrat)]
  · have hnon : 0 ≤ d := Int.le_of_not_gt h
    have hrat : (0 : Rat) ≤ (d : Rat) := Rat.intCast_le_intCast.mpr hnon
    rw [if_neg h]
    exact (Rat.abs_of_nonneg hrat).symm

private theorem exactRatDist_toRat {a b : ExactRat}
    (ha : 0 < a.2) (hb : 0 < b.2) :
    exactRatToRat (exactRatDist a b) =
      (exactRatToRat a - exactRatToRat b).abs := by
  have hda : (0 : Rat) < (a.2 : Rat) := Rat.natCast_pos.mpr ha
  have hdb : (0 : Rat) < (b.2 : Rat) := Rat.natCast_pos.mpr hb
  have hDpos : 0 < ((a.2 * b.2 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos ha hb)
  have hsub : exactRatToRat a - exactRatToRat b =
      ((a.1 * (b.2 : Int) - b.1 * (a.2 : Int) : Int) : Rat) /
        ((a.2 * b.2 : Nat) : Rat) := by
    unfold exactRatToRat
    rw [rat_sub_div_eq _ _ hda hdb]
    have hnum : (a.1 : Rat) * (b.2 : Rat) - (b.1 : Rat) * (a.2 : Rat)
        = ((a.1 * (b.2 : Int) - b.1 * (a.2 : Int) : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
      simp [Rat.intCast_natCast]
    have hden : (a.2 : Rat) * (b.2 : Rat) = ((a.2 * b.2 : Nat) : Rat) := by
      rw [Rat.natCast_mul]
    rw [hnum, hden]
  unfold exactRatDist
  change
    ((if a.1 * (b.2 : Int) - b.1 * (a.2 : Int) < 0 then
        -(a.1 * (b.2 : Int) - b.1 * (a.2 : Int))
      else a.1 * (b.2 : Int) - b.1 * (a.2 : Int) : Int) : Rat) /
        ((a.2 * b.2 : Nat) : Rat)
    = (exactRatToRat a - exactRatToRat b).abs
  rw [int_itae_abs_cast]
  rw [← rat_abs_div_pos hDpos]
  rw [← hsub]

private theorem exactRatToRat_exactMulPow (c : Int) (base : Nat) (hb : 0 < base) (e : Int) :
    exactRatToRat (exactMulPow c base e) = (c : Rat) * (base : Rat) ^ e := by
  by_cases he : 0 ≤ e
  · unfold exactMulPow exactRatToRat
    rw [if_pos he]
    have hpow : ((base : Rat) ^ e) = ((base ^ e.toNat : Nat) : Rat) := by
      have h1 : ((base ^ e.toNat : Nat) : Rat) = (base : Rat) ^ e.toNat := Rat.natCast_pow base e.toNat
      have h2 : (base : Rat) ^ e = (base : Rat) ^ e.toNat := by
        rw [← Rat.zpow_natCast (base : Rat) e.toNat]
        congr 1
        exact (Int.toNat_of_nonneg he).symm
      rw [h1, h2]
    rw [hpow]
    have hnumCast : ((c * ((base ^ e.toNat : Nat) : Int) : Int) : Rat) =
        (c : Rat) * ((base ^ e.toNat : Nat) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_natCast]
    rw [hnumCast, rat_natCast_one, rat_div_one] <;> rfl
  · have hlt : e < 0 := Int.lt_of_not_ge he
    unfold exactMulPow exactRatToRat
    rw [if_neg he]
    have hpow : ((base : Rat) ^ e) = (((base ^ (-e).toNat : Nat) : Rat))⁻¹ := by
      calc (base : Rat) ^ e
          = (base : Rat) ^ (-((((-e).toNat : Nat) : Int))) := by
              congr 1
              omega
        _ = ((base : Rat) ^ (((-e).toNat : Nat) : Int))⁻¹ := Rat.zpow_neg _ _
        _ = (((base ^ (-e).toNat : Nat) : Rat))⁻¹ := by
              rw [Rat.zpow_natCast, ← Rat.natCast_pow]
    rw [hpow, Rat.div_def] <;> rfl

private theorem exactDecimalValue_toRat (m : Nat) (e : Int) :
    exactRatToRat (exactDecimalValue m e) = (m : Rat) * (10 : Rat) ^ e := by
  unfold exactDecimalValue
  rw [exactRatToRat_exactMulPow (Int.ofNat m) 10 (by decide) e]
  simp [Rat.intCast_natCast]

private def rp2 (k : Int) : Rat := (2 : Rat) ^ k

private theorem rp2_pos (k : Int) : 0 < rp2 k :=
  Rat.zpow_pos (by decide : (0 : Rat) < 2) (n := k)

private theorem rp2_add (a b : Int) : rp2 (a + b) = rp2 a * rp2 b := by
  unfold rp2
  exact Rat.zpow_add (by decide : (2 : Rat) ≠ 0) a b

private theorem rp2_succ (k : Int) : rp2 (k + 1) = rp2 k * 2 := by
  unfold rp2
  rw [Rat.zpow_add_one (by decide : (2 : Rat) ≠ 0)] <;> rfl

private theorem rp2_ofNat_eq (k : Nat) :
    rp2 (Int.ofNat k) = ((2 ^ k : Nat) : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hcast : Int.ofNat (Nat.succ k) = Int.ofNat k + 1 := by
        change ((Nat.succ k : Nat) : Int) = ((k : Nat) : Int) + 1
        exact Int.natCast_succ k
      rw [hcast]
      change rp2 ((k : Int) + 1) = ((2 ^ Nat.succ k : Nat) : Rat)
      rw [rp2_succ]
      change rp2 (Int.ofNat k) * 2 = ((2 ^ Nat.succ k : Nat) : Rat)
      rw [ih]
      rw [Nat.succ_eq_add_one, Nat.pow_succ, Rat.natCast_mul] <;> rfl

private theorem rp2_natCast_eq (k : Nat) :
    rp2 (k : Int) = ((2 ^ k : Nat) : Rat) := by
  change rp2 (Int.ofNat k) = ((2 ^ k : Nat) : Rat)
  exact rp2_ofNat_eq k

private theorem rp2_pred (k : Int) : rp2 k = rp2 (k - 1) * 2 := by
  have h := rp2_succ (k - 1)
  rw [show k - 1 + 1 = k by omega] at h
  exact h

private theorem rp2_le_of_le {a b : Int} (h : a ≤ b) : rp2 a ≤ rp2 b := by
  obtain ⟨d, rfl⟩ : ∃ d : Int, b = a + d := ⟨b - a, by omega⟩
  have hd : 0 ≤ d := by omega
  rw [rp2_add]
  have hd1 : 1 ≤ rp2 d := by
    cases d with
    | ofNat n =>
        rw [rp2_ofNat_eq n]
        have h1le : (1 : Nat) ≤ 2 ^ n := by
          have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
          omega
        simpa using (Rat.natCast_le_natCast.mpr h1le :
          ((1 : Nat) : Rat) ≤ ((2 ^ n : Nat) : Rat))
    | negSucc n =>
        rw [Int.negSucc_eq] at hd
        omega
  have hpos := rp2_pos a
  calc rp2 a = rp2 a * 1 := by rw [Rat.mul_one]
    _ ≤ rp2 a * rp2 d := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hpos)

private theorem rp2_lt_of_lt {a b : Int} (h : a < b) : rp2 a < rp2 b := by
  obtain ⟨d, rfl⟩ : ∃ d : Int, b = a + d := ⟨b - a, by omega⟩
  have hd : 0 < d := by omega
  rw [rp2_add]
  have hd2 : 2 ≤ rp2 d := by
    cases d with
    | ofNat n =>
        have hn0 : 0 < n := Int.ofNat_lt.mp hd
        have hn : 1 ≤ n := Nat.succ_le_of_lt hn0
        rw [rp2_ofNat_eq n]
        have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_of_le (by decide : 1 < 2) hn
        have h2le : (2 : Nat) ≤ 2 ^ n := by simpa using hpow
        simpa using (Rat.natCast_le_natCast.mpr h2le :
          ((2 : Nat) : Rat) ≤ ((2 ^ n : Nat) : Rat))
    | negSucc n =>
        rw [Int.negSucc_eq] at hd
        omega
  have hpos := rp2_pos a
  have h1lt : (1 : Rat) < rp2 d := by
    have h1le : (1 : Rat) ≤ rp2 d :=
      Rat.le_trans (Rat.le_of_lt (by decide : (1 : Rat) < 2)) hd2
    have hne : (1 : Rat) ≠ rp2 d := by
      intro hEq
      have h2le : (2 : Rat) ≤ rp2 d := hd2
      rw [← hEq] at h2le
      exact (by decide : ¬ ((2 : Rat) ≤ 1)) h2le
    exact Rat.lt_of_le_of_ne h1le hne
  calc rp2 a = rp2 a * 1 := by rw [Rat.mul_one]
    _ < rp2 a * rp2 d := Rat.mul_lt_mul_of_pos_left h1lt hpos

private def unpackedRat : UnpackedFloat → Rat
  | .zero _ => 0
  | .finite .positive m e _ => (m : Rat) * rp2 e
  | .finite .negative m e _ => -((m : Rat) * rp2 e)
  | .infinity _ => 0
  | .notANumber => 0

private theorem exactUnpackedValue_toRat (u : UnpackedFloat) :
    exactRatToRat (exactUnpackedValue u) = unpackedRat u := by
  cases u with
  | zero s => cases s <;> simp [exactUnpackedValue, unpackedRat, exactRatToRat, rat_zero_div]
  | infinity s => cases s <;> simp [exactUnpackedValue, unpackedRat, exactRatToRat, rat_zero_div]
  | notANumber => simp [exactUnpackedValue, unpackedRat, exactRatToRat, rat_zero_div]
  | finite s m e hm =>
      cases s
      · unfold exactUnpackedValue unpackedRat exactBinaryScaled
        rw [exactRatToRat_exactMulPow (-(Int.ofNat m)) 2 (by decide) e]
        rw [Rat.intCast_neg, Rat.neg_mul]
        unfold rp2
        rw [int_ofNat_cast_rat] <;> rfl
      · unfold exactUnpackedValue unpackedRat exactBinaryScaled
        rw [exactRatToRat_exactMulPow (Int.ofNat m) 2 (by decide) e]
        unfold rp2
        rw [int_ofNat_cast_rat] <;> rfl

private theorem exactBinaryScaled_toRat (c : Int) (e : Int) :
    exactRatToRat (exactBinaryScaled c e) = (c : Rat) * rp2 e := by
  unfold exactBinaryScaled rp2
  exact exactRatToRat_exactMulPow c 2 (by decide) e

private def maxValueRat : Rat := ((2^53 - 1 : Nat) : Rat) * rp2 971

private def maxValueExact : ExactRat :=
  exactBinaryScaled ((2^53 - 1 : Nat) : Int) 971

private theorem maxValueExact_toRat : exactRatToRat maxValueExact = maxValueRat := by
  unfold maxValueExact maxValueRat
  rw [exactBinaryScaled_toRat]
  simp

private theorem maxValueRat_pos : 0 < maxValueRat := by
  unfold maxValueRat
  have hm : (0 : Rat) < ((2^53 - 1 : Nat) : Rat) := by
    apply Rat.natCast_pos.mpr
    decide
  exact Rat.mul_pos hm (rp2_pos 971)

private theorem rp2_1024_gt_maxValueRat : maxValueRat < rp2 (1024 : Int) := by
  unfold maxValueRat
  have hlt : ((2^53 - 1 : Nat) : Rat) < ((2^53 : Nat) : Rat) := by
    apply Rat.natCast_lt_natCast.mpr
    have hpos : 0 < 2 ^ 53 := Nat.two_pow_pos 53
    omega
  have hmul := Rat.mul_lt_mul_of_pos_right hlt (rp2_pos 971)
  have heq : ((2^53 : Nat) : Rat) * rp2 971 = rp2 (1024 : Int) := by
    have h53 : ((2^53 : Nat) : Rat) = rp2 (53 : Int) := (rp2_natCast_eq 53).symm
    rw [h53, ← rp2_add]
    congr 1
  rw [heq] at hmul
  exact hmul

private theorem maxValueRat_lt_rp2_pow {k : Nat} (hk : 1024 < k) :
    maxValueRat < rp2 (k : Int) := by
  have h1 := rp2_1024_gt_maxValueRat
  have h2 : rp2 (1024 : Int) < rp2 (k : Int) := by
    apply rp2_lt_of_lt
    exact Int.ofNat_lt.mpr hk
  refine Rat.lt_iff_le_and_not_ge.mpr
    ⟨Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2), ?_⟩
  intro hbad
  exact (Rat.not_le.mpr h2) (Rat.le_trans hbad (Rat.le_of_lt h1))

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans (Rat.le_of_lt h1) h2, ?_⟩
  intro hca
  exact (Rat.not_le.mpr h1) (Rat.le_trans h2 hca)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans h1 (Rat.le_of_lt h2), ?_⟩
  intro hca
  exact (Rat.not_le.mpr h2) (Rat.le_trans hca h1)

private theorem rp2_two_le_of_pos {d : Int} (h : 0 < d) : 2 ≤ rp2 d := by
  cases d with
  | ofNat n =>
      have hn0 : 0 < n := Int.ofNat_lt.mp h
      have hn : 1 ≤ n := Nat.succ_le_of_lt hn0
      rw [rp2_ofNat_eq n]
      have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_of_le (by decide : 1 < 2) hn
      have h2le : (2 : Nat) ≤ 2 ^ n := by simpa using hpow
      simpa using (Rat.natCast_le_natCast.mpr h2le :
        ((2 : Nat) : Rat) ≤ ((2 ^ n : Nat) : Rat))
  | negSucc n =>
      rw [Int.negSucc_eq] at h
      omega

theorem canonical_nonneg_cases {u : UnpackedFloat}
    (hcan : CanonicalBinary64 u) (hfin : u.isFinite = true)
    (hnn : unpackedNonneg u) :
    u = .zero .positive ∨
      ∃ (m : Nat) (e : Int) (hm : 0 < m),
        u = .finite .positive m e hm ∧
          ((m.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
            (m.log2 < 52 ∧ e = -1074)) := by
  cases u with
  | zero s =>
      cases s with
      | positive => exact Or.inl rfl
      | negative =>
          simp [unpackedNonneg] at hnn
  | finite s m e hm =>
      cases s with
      | positive =>
          right
          refine ⟨m, e, hm, rfl, ?_⟩
          exact hcan
      | negative =>
          simp [unpackedNonneg] at hnn
  | infinity s => simp [unpackedNonneg] at hnn
  | notANumber => simp [unpackedNonneg] at hnn

private theorem canonical_finite_lt_two_pow53 {n : Nat} {e : Int} (hn : 0 < n)
    (hshape : ((n.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (n.log2 < 52 ∧ e = -1074))) : n < 2^53 := by
  rcases hshape with ⟨hlog, _⟩ | ⟨hlog, _⟩
  · exact ((Nat.log2_eq_iff (by omega)).mp hlog).2
  · have hlt := (Nat.log2_lt (n := n) (by omega)).mp hlog
    have hpow : (2 : Nat) ^ 52 < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega


private theorem canonical_value_inj {u v : UnpackedFloat}
    (huc : CanonicalBinary64 u) (hvc : CanonicalBinary64 v)
    (huf : u.isFinite = true) (hvf : v.isFinite = true)
    (hun : unpackedNonneg u) (hvn : unpackedNonneg v)
    (hval : unpackedRat u = unpackedRat v) : u = v := by
  rcases canonical_nonneg_cases huc huf hun with hu0 | ⟨m, e, hm, hu, hmc⟩
  · rcases canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, f, hn, hv, hnc⟩
    · rw [hu0, hv0]
    · exfalso
      rw [hu0, hv] at hval
      simp [unpackedRat] at hval
      have hpos : (0 : Rat) < (n : Rat) * rp2 f :=
        Rat.mul_pos (Rat.natCast_pos.mpr hn) (rp2_pos f)
      rw [hval] at hpos
      exact Rat.lt_irrefl hpos
  · rcases canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, f, hn, hv, hnc⟩
    · exfalso
      rw [hu, hv0] at hval
      simp [unpackedRat] at hval
      have hpos : (0 : Rat) < (m : Rat) * rp2 e :=
        Rat.mul_pos (Rat.natCast_pos.mpr hm) (rp2_pos e)
      rw [← hval] at hpos
      exact Rat.lt_irrefl hpos
    · rw [hu, hv] at hval ⊢
      simp only [unpackedRat] at hval
      rcases hmc with hmnorm | hmsub
      · rcases hnc with hnnorm | hnsub
        · -- both normal
          have hmlog : m.log2 = 52 := hmnorm.1
          have hnlog : n.log2 = 52 := hnnorm.1
          have hmge52 : 2^52 ≤ m := ((Nat.log2_eq_iff (by omega)).mp hmlog).1
          have hmlt53 : m < 2^53 := ((Nat.log2_eq_iff (by omega)).mp hmlog).2
          have hnge52 : 2^52 ≤ n := ((Nat.log2_eq_iff (by omega)).mp hnlog).1
          have hnlt53 : n < 2^53 := ((Nat.log2_eq_iff (by omega)).mp hnlog).2
          have hnot_e_lt_f : ¬ e < f := by
            intro helt
            have hdiff : 0 < f - e := by omega
            have hcancel : (m : Rat) = (n : Rat) * rp2 (f - e) := by
              have hfe : rp2 f = rp2 (f - e) * rp2 e := by
                rw [← rp2_add]
                congr 1
                omega
              have h2 : (n : Rat) * rp2 f = ((n : Rat) * rp2 (f - e)) * rp2 e := by
                rw [hfe, Rat.mul_assoc]
              have h3 : (m : Rat) * rp2 e = ((n : Rat) * rp2 (f - e)) * rp2 e := by
                rw [hval]
                exact h2
              exact rat_eq_of_mul_eq_pos (rp2_pos e) h3
            have hd2 : (2 : Rat) ≤ rp2 (f - e) := rp2_two_le_of_pos hdiff
            have hngeR : ((2^52 : Nat) : Rat) ≤ (n : Rat) :=
              Rat.natCast_le_natCast.mpr hnge52
            have hbig : ((2^53 : Nat) : Rat) ≤ (n : Rat) * rp2 (f - e) := by
              have h53eq : ((2^53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 := by
                have hnat : (2^53 : Nat) = 2^52 * 2 := by
                  rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
                rw [hnat, Rat.natCast_mul]
                simp
              rw [h53eq]
              calc ((2^52 : Nat) : Rat) * 2
                  ≤ ((2^52 : Nat) : Rat) * rp2 (f - e) :=
                    Rat.mul_le_mul_of_nonneg_left hd2 Rat.natCast_nonneg
                _ ≤ (n : Rat) * rp2 (f - e) :=
                    Rat.mul_le_mul_of_nonneg_right hngeR (Rat.le_of_lt (rp2_pos _))
            have hm_lt : (m : Rat) < ((2^53 : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr hmlt53
            rw [hcancel] at hm_lt
            exact (Rat.not_le.mpr hm_lt) hbig
          have hnot_f_lt_e : ¬ f < e := by
            intro flt
            have hdiff : 0 < e - f := by omega
            have hcancel : (n : Rat) = (m : Rat) * rp2 (e - f) := by
              have hef : rp2 e = rp2 (e - f) * rp2 f := by
                rw [← rp2_add]
                congr 1
                omega
              have h2 : (m : Rat) * rp2 e = ((m : Rat) * rp2 (e - f)) * rp2 f := by
                rw [hef, Rat.mul_assoc]
              have h3 : (n : Rat) * rp2 f = ((m : Rat) * rp2 (e - f)) * rp2 f := by
                rw [← hval]
                exact h2
              exact rat_eq_of_mul_eq_pos (rp2_pos f) h3
            have hd2 : (2 : Rat) ≤ rp2 (e - f) := rp2_two_le_of_pos hdiff
            have hmgeR : ((2^52 : Nat) : Rat) ≤ (m : Rat) :=
              Rat.natCast_le_natCast.mpr hmge52
            have hbig : ((2^53 : Nat) : Rat) ≤ (m : Rat) * rp2 (e - f) := by
              have h53eq : ((2^53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 := by
                have hnat : (2^53 : Nat) = 2^52 * 2 := by
                  rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
                rw [hnat, Rat.natCast_mul]
                simp
              rw [h53eq]
              calc ((2^52 : Nat) : Rat) * 2
                  ≤ ((2^52 : Nat) : Rat) * rp2 (e - f) :=
                    Rat.mul_le_mul_of_nonneg_left hd2 Rat.natCast_nonneg
                _ ≤ (m : Rat) * rp2 (e - f) :=
                    Rat.mul_le_mul_of_nonneg_right hmgeR (Rat.le_of_lt (rp2_pos _))
            have hn_lt : (n : Rat) < ((2^53 : Nat) : Rat) :=
              Rat.natCast_lt_natCast.mpr hnlt53
            rw [hcancel] at hn_lt
            exact (Rat.not_le.mpr hn_lt) hbig
          have hef : e = f := by omega
          subst f
          have hmnRat : (m : Rat) = (n : Rat) :=
            rat_eq_of_mul_eq_pos (rp2_pos e) hval
          have hmn : m = n := Rat.natCast_inj.mp hmnRat
          subst n
          rfl
        · -- m normal, n subnormal
          exfalso
          have hmlog : m.log2 = 52 := hmnorm.1
          have hmlt53 : m < 2^53 := ((Nat.log2_eq_iff (by omega)).mp hmlog).2
          have hmge52 : 2^52 ≤ m := ((Nat.log2_eq_iff (by omega)).mp hmlog).1
          have hsube : f = -1074 := hnsub.2
          have hnlt52 : n < 2^52 :=
            (Nat.log2_lt (n := n) (by omega)).mp hnsub.1
          have hge : e ≥ -1074 := hmnorm.2.1
          have hle1 : ((2^52 : Nat) : Rat) * rp2 (-1074) ≤ (m : Rat) * rp2 e := by
            calc ((2^52 : Nat) : Rat) * rp2 (-1074)
                ≤ (m : Rat) * rp2 (-1074) :=
                  Rat.mul_le_mul_of_nonneg_right
                    (Rat.natCast_le_natCast.mpr hmge52) (Rat.le_of_lt (rp2_pos _))
              _ ≤ (m : Rat) * rp2 e :=
                  Rat.mul_le_mul_of_nonneg_left (rp2_le_of_le hge)
                    (Rat.le_of_lt (Rat.natCast_pos.mpr hm))
          have hle2 : (n : Rat) * rp2 f < ((2^52 : Nat) : Rat) * rp2 (-1074) := by
            rw [hsube]
            exact Rat.mul_lt_mul_of_pos_right
              (Rat.natCast_lt_natCast.mpr hnlt52) (rp2_pos _)
          have hlt := rat_lt_of_lt_of_le hle2 hle1
          rw [hval] at hlt
          exact Rat.lt_irrefl hlt
      · rcases hnc with hnnorm | hnsub
        · -- m subnormal, n normal
          exfalso
          have hsube : e = -1074 := hmsub.2
          have hmlt52 : m < 2^52 :=
            (Nat.log2_lt (n := m) (by omega)).mp hmsub.1
          have hnlog : n.log2 = 52 := hnnorm.1
          have hnge52 : 2^52 ≤ n := ((Nat.log2_eq_iff (by omega)).mp hnlog).1
          have hge : f ≥ -1074 := hnnorm.2.1
          have hle1 : ((2^52 : Nat) : Rat) * rp2 (-1074) ≤ (n : Rat) * rp2 f := by
            calc ((2^52 : Nat) : Rat) * rp2 (-1074)
                ≤ (n : Rat) * rp2 (-1074) :=
                  Rat.mul_le_mul_of_nonneg_right
                    (Rat.natCast_le_natCast.mpr hnge52) (Rat.le_of_lt (rp2_pos _))
              _ ≤ (n : Rat) * rp2 f :=
                  Rat.mul_le_mul_of_nonneg_left (rp2_le_of_le hge)
                    (Rat.le_of_lt (Rat.natCast_pos.mpr hn))
          have hle2 : (m : Rat) * rp2 e < ((2^52 : Nat) : Rat) * rp2 (-1074) := by
            rw [hsube]
            exact Rat.mul_lt_mul_of_pos_right
              (Rat.natCast_lt_natCast.mpr hmlt52) (rp2_pos _)
          have hlt := rat_lt_of_lt_of_le hle2 hle1
          rw [← hval] at hlt
          exact Rat.lt_irrefl hlt
        · -- both subnormal
          have he : e = -1074 := hmsub.2
          have hf : f = -1074 := hnsub.2
          subst e
          subst f
          have hmnRat : (m : Rat) = (n : Rat) :=
            rat_eq_of_mul_eq_pos (rp2_pos (-1074)) hval
          have hmn : m = n := Rat.natCast_inj.mp hmnRat
          subst n
          rfl

private theorem targetExponent_def_max (X : Int) :
    Format.targetExponent Format.binary64 X =
      max (X - ((53 : Nat) : Int)) (-1074) := by
  unfold Format.targetExponent
  rw [show Format.binary64.mantissaBits = 53 by decide,
      show Format.binary64.minExponent = -1074 by decide]

private theorem int_max_eq_right {a b : Int} (h : a ≤ b) : max a b = b := by
  rw [Int.max_def, if_pos h]

private theorem int_max_eq_left {a b : Int} (h : ¬ a ≤ b) : max a b = a := by
  rw [Int.max_def, if_neg h]

private theorem fixed_target_eq_min_or_log2 {m : Nat} {T : Int}
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent m T) = T) (hTlow : -1074 ≤ T) :
    T = -1074 ∨ m.log2 = 52 := by
  by_cases hmin : T = -1074
  · exact Or.inl hmin
  · right
    have hgt : T > -1074 := by omega
    rw [targetExponent_def_max] at hfix
    unfold Float.Model.totalExponent at hfix
    by_cases hle : (m.log2 : Int) + 1 + T - ((53 : Nat) : Int) ≤ -1074
    · rw [int_max_eq_right hle] at hfix
      omega
    · rw [int_max_eq_left hle] at hfix
      have hL : (m.log2 : Int) = 52 := by omega
      exact Int.ofNat_inj.mp hL

private theorem canonical_grid_trichotomy {m : Nat} {T : Int}
    (hTlow : -1074 ≤ T) (hmlt : m < 2^53)
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent m T) = T)
    {u : UnpackedFloat}
    (hcan : CanonicalBinary64 u) (hfin : u.isFinite = true)
    (hnn : unpackedNonneg u) :
    unpackedRat u ≤ (m : Rat) * rp2 T ∨
      ((m + 1 : Nat) : Rat) * rp2 T ≤ unpackedRat u := by
  rcases canonical_nonneg_cases hcan hfin hnn with hu0 | ⟨n, e, hn, hu, hshape⟩
  · left
    rw [hu0]
    simp only [unpackedRat]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rp2_pos T))
  · rw [hu]
    have hfixCases := fixed_target_eq_min_or_log2 hfix hTlow
    have hnlt53 : n < 2^53 := canonical_finite_lt_two_pow53 hn hshape
    have heBounds : (-1074 : Int) ≤ e := by
      rcases hshape with h | h
      · exact h.2.1
      · rw [h.2]; decide
    by_cases heq : e = T
    · subst e
      by_cases hnm : n ≤ m
      · left
        have hle : (n : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hnm
        change (n : Rat) * rp2 T ≤ (m : Rat) * rp2 T
        exact Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (rp2_pos T))
      · right
        have hnm' : m + 1 ≤ n := by omega
        have hle : ((m + 1 : Nat) : Rat) ≤ (n : Rat) :=
          Rat.natCast_le_natCast.mpr hnm'
        change ((m + 1 : Nat) : Rat) * rp2 T ≤ (n : Rat) * rp2 T
        exact Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (rp2_pos T))
    · by_cases helt : e < T
      · left
        have hTgt : T > -1074 := by omega
        have hmlog : m.log2 = 52 := by
          rcases hfixCases with hmin | hlog
          · omega
          · exact hlog
        have hmne : m ≠ 0 := by
          intro h0
          rw [h0, Nat.log2_zero] at hmlog
          omega
        have hmge52 : 2^52 ≤ m := ((Nat.log2_eq_iff hmne).mp hmlog).1
        have hnle : (n : Rat) ≤ ((2^53 - 1 : Nat) : Rat) := by
          apply Rat.natCast_le_natCast.mpr
          omega
        have h1 : (n : Rat) * rp2 e ≤ ((2^53 - 1 : Nat) : Rat) * rp2 (T - 1) := by
          calc (n : Rat) * rp2 e
              ≤ ((2^53 - 1 : Nat) : Rat) * rp2 e :=
                Rat.mul_le_mul_of_nonneg_right hnle (Rat.le_of_lt (rp2_pos e))
            _ ≤ ((2^53 - 1 : Nat) : Rat) * rp2 (T - 1) :=
                Rat.mul_le_mul_of_nonneg_left (rp2_le_of_le (by omega))
                  Rat.natCast_nonneg
        have hlt53 : ((2^53 - 1 : Nat) : Rat) < ((2^53 : Nat) : Rat) := by
          apply Rat.natCast_lt_natCast.mpr
          have hpos : 0 < 2 ^ 53 := Nat.two_pow_pos 53
          omega
        have h2 : ((2^53 - 1 : Nat) : Rat) * rp2 (T - 1) <
            ((2^53 : Nat) : Rat) * rp2 (T - 1) :=
          Rat.mul_lt_mul_of_pos_right hlt53 (rp2_pos (T - 1))
        have h3 : ((2^53 : Nat) : Rat) * rp2 (T - 1) =
            ((2^52 : Nat) : Rat) * rp2 T := by
          have h53eq : ((2^53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 := by
            have hnat : (2^53 : Nat) = 2^52 * 2 := by
              rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
            rw [hnat, Rat.natCast_mul]
            simp
          rw [h53eq, Rat.mul_assoc]
          rw [Rat.mul_comm 2 (rp2 (T - 1)), ← rp2_pred T]
        have hstrict : (n : Rat) * rp2 e < ((2^52 : Nat) : Rat) * rp2 T := by
          have h12 : (n : Rat) * rp2 e < ((2^53 : Nat) : Rat) * rp2 (T - 1) :=
            rat_lt_of_le_of_lt h1 h2
          rw [h3] at h12
          exact h12
        have h4 : ((2^52 : Nat) : Rat) * rp2 T ≤ (m : Rat) * rp2 T := by
          exact Rat.mul_le_mul_of_nonneg_right
            (Rat.natCast_le_natCast.mpr hmge52) (Rat.le_of_lt (rp2_pos T))
        exact Rat.le_trans (Rat.le_of_lt hstrict) h4
      · right
        have hgt : T < e := by omega
        have hnorm : n.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971 := by
          rcases hshape with h | h
          · exact h
          · exfalso
            rw [h.2] at hgt
            omega
        have hnge52 : 2^52 ≤ n := ((Nat.log2_eq_iff (by omega)).mp hnorm.1).1
        have hm1le : ((m + 1 : Nat) : Rat) ≤ ((2^53 : Nat) : Rat) := by
          apply Rat.natCast_le_natCast.mpr
          omega
        have h1 : ((2^52 : Nat) : Rat) * rp2 (T + 1) ≤ (n : Rat) * rp2 e := by
          calc ((2^52 : Nat) : Rat) * rp2 (T + 1)
              ≤ (n : Rat) * rp2 (T + 1) :=
                Rat.mul_le_mul_of_nonneg_right
                  (Rat.natCast_le_natCast.mpr hnge52) (Rat.le_of_lt (rp2_pos _))
            _ ≤ (n : Rat) * rp2 e :=
                Rat.mul_le_mul_of_nonneg_left (rp2_le_of_le (by omega))
                  Rat.natCast_nonneg
        have hEq : ((2^52 : Nat) : Rat) * rp2 (T + 1) =
            ((2^53 : Nat) : Rat) * rp2 T := by
          rw [rp2_succ]
          have h53eq : ((2^53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 := by
            have hnat : (2^53 : Nat) = 2^52 * 2 := by
              rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
            rw [hnat, Rat.natCast_mul]
            simp
          rw [h53eq, Rat.mul_assoc, Rat.mul_comm (rp2 T) 2]
        have h2 : ((m + 1 : Nat) : Rat) * rp2 T ≤
            ((2^53 : Nat) : Rat) * rp2 T :=
          Rat.mul_le_mul_of_nonneg_right hm1le (Rat.le_of_lt (rp2_pos T))
        have hle : ((m + 1 : Nat) : Rat) * rp2 T ≤
            ((2^52 : Nat) : Rat) * rp2 (T + 1) := by
          rw [hEq]
          exact h2
        exact Rat.le_trans hle h1

private def accRepWith (m : Nat) (rb sb : Bool) (E : Int) (r : Rat) : Prop :=
  let q : Rat := (m : Rat) * rp2 E
  match rb, sb with
  | false, false => r = q
  | false, true => q < r ∧ r < q + rp2 (E - 1)
  | true, false => r = q + rp2 (E - 1)
  | true, true => q + rp2 (E - 1) < r ∧ r < q + rp2 E

private abbrev AccRep (em : ExtendedMantissa) (E : Int) (r : Rat) : Prop :=
  accRepWith em.mantissa em.roundBit em.stickyBit E r

private theorem rat_add_self_eq_mul_two (x : Rat) : x + x = x * 2 := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.mul_add, Rat.mul_one]

private theorem rat_two_mul_rp2 (x : Rat) (E : Int) :
    (2 * x) * rp2 E = x * rp2 (E + 1) := by
  calc (2 * x) * rp2 E
      = 2 * (x * rp2 E) := by rw [Rat.mul_assoc]
    _ = (x * rp2 E) * 2 := by rw [Rat.mul_comm]
    _ = x * (rp2 E * 2) := by rw [Rat.mul_assoc]
    _ = x * rp2 (E + 1) := by rw [rp2_succ]

private theorem q_shift_even (m : Nat) (E : Int) (h : m % 2 = 0) :
    (m : Rat) * rp2 E = ((m / 2 : Nat) : Rat) * rp2 (E + 1) := by
  have hdm := Nat.div_add_mod m 2
  rw [h] at hdm
  have hm : m = 2 * (m / 2) := by
    rw [Nat.add_zero] at hdm
    exact hdm.symm
  have hq : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) := by
    calc (m : Rat) = ((2 * (m / 2) : Nat) : Rat) :=
          congrArg (fun n : Nat => (n : Rat)) hm
      _ = 2 * ((m / 2 : Nat) : Rat) := by
          rw [Rat.natCast_mul] <;> rfl
  rw [hq]
  exact rat_two_mul_rp2 ((m / 2 : Nat) : Rat) E

private theorem q_shift_odd (m : Nat) (E : Int) (h : m % 2 ≠ 0) :
    (m : Rat) * rp2 E = ((m / 2 : Nat) : Rat) * rp2 (E + 1) + rp2 E := by
  have hdm := Nat.div_add_mod m 2
  have hlt : m % 2 < 2 := Nat.mod_lt m (by decide : 0 < 2)
  have h1 : m % 2 = 1 := by omega
  rw [h1] at hdm
  have hm : m = 2 * (m / 2) + 1 := hdm.symm
  have hq : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) + 1 := by
    calc (m : Rat) = ((2 * (m / 2) + 1 : Nat) : Rat) :=
          congrArg (fun n : Nat => (n : Rat)) hm
      _ = 2 * ((m / 2 : Nat) : Rat) + 1 := by
          rw [Rat.natCast_add, Rat.natCast_mul] <;> rfl
  calc (m : Rat) * rp2 E
      = (2 * ((m / 2 : Nat) : Rat) + 1) * rp2 E := by rw [hq]
    _ = (2 * ((m / 2 : Nat) : Rat)) * rp2 E + 1 * rp2 E := by rw [Rat.add_mul]
    _ = ((m / 2 : Nat) : Rat) * rp2 (E + 1) + rp2 E := by
        rw [Rat.one_mul, rat_two_mul_rp2] <;> rfl

private theorem accRep_ge {em : ExtendedMantissa} {E : Int} {r : Rat}
    (h : AccRep em E r) :
    (em.mantissa : Rat) * rp2 E ≤ r := by
  cases em with
  | mk m rb sb =>
    cases rb <;> cases sb <;> simp [AccRep, accRepWith] at h ⊢
    · rw [h]
      exact Rat.le_refl
    · exact Rat.le_of_lt h.1
    · have hpos := rp2_pos (E - 1)
      rw [h]
      have hle : (0 : Rat) ≤ rp2 (E - 1) := Rat.le_of_lt hpos
      have hh := (Rat.add_le_add_left (c := (m : Rat) * rp2 E) (a := 0)
        (b := rp2 (E - 1))).mpr hle
      simpa [Rat.add_zero] using hh
    · have hpos := rp2_pos (E - 1)
      have hlt : (m : Rat) * rp2 E < (m : Rat) * rp2 E + rp2 (E - 1) := by
        have hh := (Rat.add_lt_add_left (c := (m : Rat) * rp2 E) (a := 0)
          (b := rp2 (E - 1))).mpr hpos
        simpa [Rat.add_zero] using hh
      exact Rat.le_trans (Rat.le_of_lt hlt) (Rat.le_of_lt h.1)

private theorem shiftRightOne_accRep {em : ExtendedMantissa} {E : Int} {r : Rat}
    (h : AccRep em E r) :
    AccRep (ExtendedMantissa.shiftRightOne em) (E + 1) r := by
  cases em with
  | mk m rb sb =>
    have hhalf_pos : 0 < rp2 (E - 1) := rp2_pos _
    have hhalf_lt : rp2 (E - 1) < rp2 E := rp2_lt_of_lt (by omega)
    have hstep : rp2 E < rp2 (E + 1) := rp2_lt_of_lt (by omega)
    have hE : E + 1 - 1 = E := by omega
    cases rb <;> cases sb
    · -- false, false
      simp [AccRep, accRepWith] at h
      by_cases hmod : m % 2 = 0
      · have hbit : (m % 2 != 0) = false := by rw [hmod]; decide
        have hq := q_shift_even m E hmod
        rw [hq] at h
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        exact h
      · have hmod1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by decide : 0 < 2)
          omega
        have hbit : (m % 2 != 0) = true := by rw [hmod1]; decide
        have hq := q_shift_odd m E (by omega)
        rw [hq] at h
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        exact h
    · -- false, true
      simp [AccRep, accRepWith] at h
      by_cases hmod : m % 2 = 0
      · have hbit : (m % 2 != 0) = false := by rw [hmod]; decide
        have hq := q_shift_even m E hmod
        rw [hq] at h
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        refine ⟨h.1, ?_⟩
        grind
      · have hmod1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by decide : 0 < 2)
          omega
        have hbit : (m % 2 != 0) = true := by rw [hmod1]; decide
        have hq := q_shift_odd m E (by omega)
        rw [hq] at h
        have hnext : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        have huu : rp2 E + rp2 E = rp2 E * 2 := rat_add_self_eq_mul_two _
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        refine ⟨h.1, ?_⟩
        grind
    · -- true, false
      simp [AccRep, accRepWith] at h
      by_cases hmod : m % 2 = 0
      · have hbit : (m % 2 != 0) = false := by rw [hmod]; decide
        have hq := q_shift_even m E hmod
        rw [hq] at h
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        grind
      · have hmod1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by decide : 0 < 2)
          omega
        have hbit : (m % 2 != 0) = true := by rw [hmod1]; decide
        have hq := q_shift_odd m E (by omega)
        rw [hq] at h
        have hnext : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        have huu : rp2 E + rp2 E = rp2 E * 2 := rat_add_self_eq_mul_two _
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        grind
    · -- true, true
      simp [AccRep, accRepWith] at h
      by_cases hmod : m % 2 = 0
      · have hbit : (m % 2 != 0) = false := by rw [hmod]; decide
        have hq := q_shift_even m E hmod
        rw [hq] at h
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        refine ⟨?_, h.2⟩
        grind
      · have hmod1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by decide : 0 < 2)
          omega
        have hbit : (m % 2 != 0) = true := by rw [hmod1]; decide
        have hq := q_shift_odd m E (by omega)
        rw [hq] at h
        have hnext : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        have huu : rp2 E + rp2 E = rp2 E * 2 := rat_add_self_eq_mul_two _
        simp [AccRep, accRepWith, ExtendedMantissa.shiftRightOne, hbit, hE]
        refine ⟨?_, ?_⟩
        · grind
        · grind

private theorem repeat_shiftRightOne_accRep (k : Nat) {em : ExtendedMantissa}
    {E : Int} {r : Rat} (h : AccRep em E r) :
    AccRep (Nat.repeat ExtendedMantissa.shiftRightOne k em)
      (E + (k : Int)) r := by
  induction k generalizing em E with
  | zero =>
      simpa [Nat.repeat] using h
  | succ k ih =>
      change AccRep (ExtendedMantissa.shiftRightOne
        (Nat.repeat ExtendedMantissa.shiftRightOne k em))
        (E + ((k + 1 : Nat) : Int)) r
      have h1 := ih (em := em) (E := E) h
      have h2 := shiftRightOne_accRep h1
      have hcastNat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by
        rw [← Nat.succ_eq_add_one]
        exact Int.natCast_succ k
      have hcast : E + (k : Int) + 1 = E + ((k + 1 : Nat) : Int) := by
        rw [hcastNat]
        omega
      rw [hcast] at h2
      exact h2

private theorem ofMantissaAndAccuracy_mantissa (q0 : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy q0 acc).mantissa = q0 := by
  cases acc with
  | exact => rfl
  | inexact o => cases o <;> rfl

private theorem shiftToExponent_accRep (m : Nat) (E : Int) (acc : Accuracy)
    (r : Rat) (T : Int)
    (hAcc : AccRep (ExtendedMantissa.ofMantissaAndAccuracy m acc) E r)
    (hup : E ≤ T) :
    AccRep (UnpackedFloat.shiftToExponent m E acc T).1 T r ∧
      (UnpackedFloat.shiftToExponent m E acc T).2 = T := by
  unfold UnpackedFloat.shiftToExponent
  dsimp only
  have h1 := repeat_shiftRightOne_accRep (T - E).toNat hAcc
  have hk : E + ((T - E).toNat : Int) = T := by
    have hnon : 0 ≤ T - E := by omega
    have hcast : ((T - E).toNat : Int) = T - E := Int.toNat_of_nonneg hnon
    omega
  rw [hk] at h1
  constructor
  · change AccRep (Nat.repeat ExtendedMantissa.shiftRightOne (T - E).toNat
      (ExtendedMantissa.ofMantissaAndAccuracy m acc)) T r
    exact h1
  · change E + ((T - E).toNat : Int) = T
    exact hk

private theorem shiftToTargetExponent_accRep (m : Nat) (E : Int) (acc : Accuracy)
    (r : Rat)
    (hAcc : AccRep (ExtendedMantissa.ofMantissaAndAccuracy m acc) E r)
    (hup : E ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent m E)) :
    AccRep (UnpackedFloat.shiftToTargetExponent Format.binary64 m E acc).1
      (Format.targetExponent Format.binary64
        (Float.Model.totalExponent m E)) r ∧
      (UnpackedFloat.shiftToTargetExponent Format.binary64 m E acc).2 =
        Format.targetExponent Format.binary64
          (Float.Model.totalExponent m E) := by
  unfold UnpackedFloat.shiftToTargetExponent
  dsimp only
  exact shiftToExponent_accRep m E acc r _ hAcc hup

private theorem rat_le_add_of_nonneg {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := (Rat.add_le_add_left (c := a) (a := (0 : Rat)) (b := b)).mpr h
  simpa [Rat.add_zero] using h1

private theorem rat_lt_add_of_pos {a b : Rat} (h : 0 < b) : a < a + b := by
  have h1 := (Rat.add_lt_add_left (c := a) (a := (0 : Rat)) (b := b)).mpr h
  simpa [Rat.add_zero] using h1

private theorem succ_mul_eq (m : Nat) (u : Rat) :
    ((m + 1 : Nat) : Rat) * u = (m : Rat) * u + u := by
  rw [Rat.natCast_add, Rat.add_mul]
  simp

private def overflowBoundaryRat : Rat :=
  ((2^55 - 2 : Nat) : Rat) * rp2 969

private theorem overflowBoundary_toRat :
    exactRatToRat overflowBoundary = overflowBoundaryRat := by
  unfold overflowBoundary overflowBoundaryRat
  rw [exactBinaryScaled_toRat, int_ofNat_cast_rat]

private theorem overflowBoundary_scaled_toRat :
    exactRatToRat (exactBinaryScaled (Int.ofNat (2^55 - 2)) 969) = overflowBoundaryRat := by
  unfold overflowBoundaryRat
  rw [exactBinaryScaled_toRat, int_ofNat_cast_rat]

private theorem two_pow_971_eq_969_mul_four : (2^971 : Nat) = 4 * 2^969 := by
  rw [show (971 : Nat) = 969 + 2 by decide, Nat.pow_add]
  rw [show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]

private theorem two_pow_970_eq_969_mul_two : (2^970 : Nat) = 2 * 2^969 := by
  rw [show (970 : Nat) = 969 + 1 by decide, Nat.pow_add]
  rw [show (2 ^ 1 : Nat) = 2 by decide, Nat.mul_comm]

private theorem maxValue_nat_add_half_eq_overflow :
    (2^53 - 1) * 2^971 + 2^970 = (2^55 - 2) * 2^969 := by
  rw [two_pow_971_eq_969_mul_four, two_pow_970_eq_969_mul_two]
  rw [← Nat.mul_assoc (2^53 - 1) 4 (2^969), ← Nat.add_mul]

private theorem maxValueRat_add_half_rp2 :
    maxValueRat + rp2 970 = overflowBoundaryRat := by
  unfold maxValueRat overflowBoundaryRat
  have hr971 : rp2 (971 : Int) = ((2^971 : Nat) : Rat) := rp2_natCast_eq 971
  have hr969 : rp2 (969 : Int) = ((2^969 : Nat) : Rat) := rp2_natCast_eq 969
  have hhalf : rp2 (970 : Int) = ((2^970 : Nat) : Rat) := rp2_natCast_eq 970
  have hmax : ((2^53 - 1 : Nat) : Rat) * rp2 971 =
      (((2^53 - 1) * 2^971 : Nat) : Rat) := by
    calc ((2^53 - 1 : Nat) : Rat) * rp2 971
        = ((2^53 - 1 : Nat) : Rat) * ((2^971 : Nat) : Rat) :=
          congrArg (fun x : Rat => ((2^53 - 1 : Nat) : Rat) * x) hr971
      _ = (((2^53 - 1) * 2^971 : Nat) : Rat) := (Rat.natCast_mul _ _).symm
  have hbound : ((2^55 - 2 : Nat) : Rat) * rp2 969 =
      (((2^55 - 2) * 2^969 : Nat) : Rat) := by
    calc ((2^55 - 2 : Nat) : Rat) * rp2 969
        = ((2^55 - 2 : Nat) : Rat) * ((2^969 : Nat) : Rat) :=
          congrArg (fun x : Rat => ((2^55 - 2 : Nat) : Rat) * x) hr969
      _ = (((2^55 - 2) * 2^969 : Nat) : Rat) := (Rat.natCast_mul _ _).symm
  calc ((2^53 - 1 : Nat) : Rat) * rp2 971 + rp2 970
      = (((2^53 - 1) * 2^971 : Nat) : Rat) + ((2^970 : Nat) : Rat) := by
        rw [hmax, hhalf]
    _ = (((2^53 - 1) * 2^971 + 2^970 : Nat) : Rat) :=
        (Rat.natCast_add _ _).symm
    _ = (((2^55 - 2) * 2^969 : Nat) : Rat) := by
        rw [maxValue_nat_add_half_eq_overflow]
    _ = ((2^55 - 2 : Nat) : Rat) * rp2 969 := hbound.symm

private theorem maxValueRat_lt_overflowBoundaryRat :
    maxValueRat < overflowBoundaryRat := by
  rw [← maxValueRat_add_half_rp2]
  exact rat_lt_add_of_pos (rp2_pos 970)

private theorem overflowBoundaryRat_pos : 0 < overflowBoundaryRat := by
  exact rat_lt_of_le_of_lt (Rat.le_of_lt maxValueRat_pos)
    maxValueRat_lt_overflowBoundaryRat

private theorem rp2_1023_lt_maxValueRat : rp2 (1023 : Int) < maxValueRat := by
  have hpow : rp2 (1023 : Int) = ((2^52 : Nat) : Rat) * rp2 971 := by
    calc rp2 (1023 : Int)
        = rp2 (52 + 971) := congrArg rp2 (by omega : (1023 : Int) = 52 + 971)
      _ = rp2 52 * rp2 971 := rp2_add 52 971
      _ = ((2^52 : Nat) : Rat) * rp2 971 :=
          congrArg (fun x : Rat => x * rp2 971) (rp2_natCast_eq 52)
  rw [hpow]
  unfold maxValueRat
  apply Rat.mul_lt_mul_of_pos_right _ (rp2_pos 971)
  apply Rat.natCast_lt_natCast.mpr
  decide

private theorem overflowBoundaryRat_lt_rp2_1024 :
    overflowBoundaryRat < rp2 (1024 : Int) := by
  unfold overflowBoundaryRat
  have hr969 : rp2 (969 : Int) = ((2^969 : Nat) : Rat) := rp2_natCast_eq 969
  have hr971 : rp2 (971 : Int) = ((2^971 : Nat) : Rat) := rp2_natCast_eq 971
  have hbound : ((2^55 - 2 : Nat) : Rat) * rp2 969 =
      (((2^55 - 2) * 2^969 : Nat) : Rat) := by
    calc ((2^55 - 2 : Nat) : Rat) * rp2 969
        = ((2^55 - 2 : Nat) : Rat) * ((2^969 : Nat) : Rat) :=
          congrArg (fun x : Rat => ((2^55 - 2 : Nat) : Rat) * x) hr969
      _ = (((2^55 - 2) * 2^969 : Nat) : Rat) := (Rat.natCast_mul _ _).symm
  have h1024 : rp2 (1024 : Int) = ((2^53 : Nat) : Rat) * rp2 971 := by
    calc rp2 (1024 : Int)
        = rp2 (53 + 971) := congrArg rp2 (by omega : (1024 : Int) = 53 + 971)
      _ = rp2 53 * rp2 971 := rp2_add 53 971
      _ = ((2^53 : Nat) : Rat) * rp2 971 :=
          congrArg (fun x : Rat => x * rp2 971) (rp2_natCast_eq 53)
  have hright : ((2^53 : Nat) : Rat) * rp2 971 =
      (((2^53) * 2^971 : Nat) : Rat) := by
    calc ((2^53 : Nat) : Rat) * rp2 971
        = ((2^53 : Nat) : Rat) * ((2^971 : Nat) : Rat) :=
          congrArg (fun x : Rat => ((2^53 : Nat) : Rat) * x) hr971
      _ = (((2^53) * 2^971 : Nat) : Rat) := (Rat.natCast_mul _ _).symm
  rw [hbound, h1024, hright]
  apply Rat.natCast_lt_natCast.mpr
  rw [two_pow_971_eq_969_mul_four, ← Nat.mul_assoc (2^53) 4 (2^969)]
  have hsmall : (2^55 - 2 : Nat) < 2^53 * 4 := by
    have hlt : 2^55 - 2 < 2^55 :=
      Nat.sub_lt (Nat.two_pow_pos 55) (by decide : 0 < 2)
    have heq : (2^55 : Nat) = 2^53 * 4 := by
      rw [show (55 : Nat) = 53 + 2 by decide, Nat.pow_add]
    rw [← heq]
    exact hlt
  exact Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos 969)

private theorem overflowBoundaryRat_gt_one : (1 : Rat) < overflowBoundaryRat := by
  have hmax_ge1 : (1 : Rat) ≤ maxValueRat := by
    unfold maxValueRat
    have hM : (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) := by
      rw [← rat_natCast_one]
      exact Rat.natCast_le_natCast.mpr (by decide : 1 ≤ 2^53 - 1)
    have hR : (1 : Rat) ≤ rp2 971 := by
      have h0 : (1 : Rat) = rp2 (0 : Int) := by
        unfold rp2
        exact (Rat.zpow_zero (2 : Rat)).symm
      rw [h0]
      exact rp2_le_of_le (by omega : (0 : Int) ≤ 971)
    have h1 : (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) * 1 := by
      rw [Rat.mul_one]
      exact hM
    have h2 : ((2^53 - 1 : Nat) : Rat) * 1 ≤
        ((2^53 - 1 : Nat) : Rat) * rp2 971 :=
      Rat.mul_le_mul_of_nonneg_left hR Rat.natCast_nonneg
    exact Rat.le_trans h1 h2
  exact rat_lt_of_le_of_lt hmax_ge1 maxValueRat_lt_overflowBoundaryRat

private theorem fixed_target_succ {m : Nat} {T : Int}
    (hTlow : -1074 ≤ T) (hmlt : m < 2^53)
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent m T) = T)
    (hm1lt : m + 1 < 2^53) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent (m + 1) T) = T := by
  have hcases := fixed_target_eq_min_or_log2 hfix hTlow
  rw [targetExponent_def_max]
  unfold Float.Model.totalExponent
  by_cases hT : T = -1074
  · have hlogle : (m + 1).log2 ≤ 52 := by
      have hlt := (Nat.log2_lt (n := m + 1) (by omega)).mpr hm1lt
      omega
    have hlogleI : (((m + 1).log2 : Nat) : Int) ≤ 52 := Int.ofNat_le.mpr hlogle
    have hle : (((m + 1).log2 : Int) + 1 + T - ((53 : Nat) : Int) ≤ -1074) := by
      rw [hT]; omega
    rw [int_max_eq_right hle]
    exact hT.symm
  · have hlog : m.log2 = 52 := hcases.resolve_left hT
    have hmne : m ≠ 0 := by
      intro h0
      rw [h0, Nat.log2_zero] at hlog
      omega
    have hmge : 2^52 ≤ m := ((Nat.log2_eq_iff hmne).mp hlog).1
    have hge1 : 2^52 ≤ m + 1 := by omega
    have hlog1 : (m + 1).log2 = 52 :=
      (Nat.log2_eq_iff (by omega)).mpr ⟨hge1, hm1lt⟩
    have hle : ¬ ((((m + 1).log2 : Nat) : Int) + 1 + T - ((53 : Nat) : Int) ≤ -1074) := by
      rw [hlog1]
      omega
    rw [int_max_eq_left hle]
    omega

private def roundedCanonical (m' : Nat) (T : Int) : UnpackedFloat :=
  if h0 : m' = 0 then
    .zero .positive
  else if h2 : m' = 2^53 then
    .finite .positive (2^52) (T + 1) (by decide)
  else
    .finite .positive m' T (Nat.pos_of_ne_zero h0)

private theorem rat_two_pow53_rp2 (T : Int) :
    ((2^52 : Nat) : Rat) * rp2 (T + 1) = ((2^53 : Nat) : Rat) * rp2 T := by
  rw [rp2_succ]
  have h53eq : ((2^53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 := by
    have hnat : (2^53 : Nat) = 2^52 * 2 := by
      rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
    rw [hnat, Rat.natCast_mul]
    simp
  rw [h53eq, Rat.mul_assoc, Rat.mul_comm (rp2 T) 2] <;> rfl

private theorem roundedCanonical_value (m' : Nat) (T : Int) :
    unpackedRat (roundedCanonical m' T) = (m' : Rat) * rp2 T := by
  unfold roundedCanonical
  by_cases h0 : m' = 0
  · rw [dif_pos h0, h0]
    simp [unpackedRat]
  · rw [dif_neg h0]
    by_cases h2 : m' = 2^53
    · rw [dif_pos h2, h2]
      simp only [unpackedRat]
      exact rat_two_pow53_rp2 T
    · rw [dif_neg h2]
      simp [unpackedRat]

private theorem roundedCanonical_canonical {m' : Nat} {T : Int}
    (hTlow : -1074 ≤ T) (hTle : T ≤ 971)
    (hmlt : m' ≤ 2^53)
    (hfix : m' < 2^53 →
      Format.targetExponent Format.binary64
        (Float.Model.totalExponent m' T) = T)
    (hover : m' = 2^53 → T ≤ 970) :
    CanonicalBinary64 (roundedCanonical m' T) ∧
      (roundedCanonical m' T).isFinite = true ∧
      unpackedNonneg (roundedCanonical m' T) := by
  unfold roundedCanonical
  by_cases h0 : m' = 0
  · rw [dif_pos h0]
    refine ⟨?_, rfl, trivial⟩
    simp [CanonicalBinary64]
  · rw [dif_neg h0]
    by_cases h2 : m' = 2^53
    · rw [dif_pos h2]
      have hTle' : T ≤ 970 := hover h2
      refine ⟨?_, rfl, trivial⟩
      show (((2^52).log2 = 52 ∧ (-1074 : Int) ≤ T + 1 ∧ T + 1 ≤ 971) ∨
        ((2^52).log2 < 52 ∧ T + 1 = -1074))
      left
      exact ⟨Nat.log2_two_pow, by omega, by omega⟩
    · rw [dif_neg h2]
      have hmlt' : m' < 2^53 := by omega
      have hmpos : 0 < m' := by omega
      have hfix' := hfix hmlt'
      have hcases := fixed_target_eq_min_or_log2 hfix' hTlow
      refine ⟨?_, rfl, trivial⟩
      show ((m'.log2 = 52 ∧ (-1074 : Int) ≤ T ∧ T ≤ 971) ∨
        (m'.log2 < 52 ∧ T = -1074))
      rcases hcases with hmin | hlog
      · by_cases hl : m'.log2 = 52
        · left
          exact ⟨hl, by omega, by omega⟩
        · right
          refine ⟨?_, hmin⟩
          have hlt53 : m'.log2 < 53 :=
            (Nat.log2_lt (n := m') (by omega)).mpr hmlt'
          omega
      · exact Or.inl ⟨hlog, hTlow, hTle⟩

private theorem mod_two_succ_of_mod_two_zero {m : Nat} (h : m % 2 = 0) :
    (m + 1) % 2 ≠ 0 := by
  have h1 : (m + 1) % 2 = 1 := by
    rw [Nat.add_mod, h]
  rw [h1]
  decide

private theorem mod_two_zero_of_succ_mod_two_zero {m : Nat}
    (h : (m + 1) % 2 = 0) : m % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exfalso
    exact mod_two_succ_of_mod_two_zero h0 h
  · exact h1

private def NearestEvenRat (r : Rat) (u : UnpackedFloat) : Prop :=
  CanonicalBinary64 u ∧ u.isFinite = true ∧ unpackedNonneg u ∧
    (∀ v : UnpackedFloat,
      CanonicalBinary64 v → v.isFinite = true → unpackedNonneg v →
      (r - unpackedRat u).abs ≤ (r - unpackedRat v).abs) ∧
    (∀ v : UnpackedFloat,
      CanonicalBinary64 v → v.isFinite = true → unpackedNonneg v →
      (r - unpackedRat v).abs ≤ (r - unpackedRat u).abs →
      u = v ∨ (unpackedEven u ∧ ¬ unpackedEven v))

private theorem nearestEvenBinary64_iff_nearestEvenRat (a : ExactRat)
    (u : UnpackedFloat) (ha : 0 < a.2) :
    NearestEvenBinary64 a u ↔ NearestEvenRat (exactRatToRat a) u := by
  have hdist (v : UnpackedFloat) :
      exactRatLe (exactRatDist a (exactUnpackedValue u))
        (exactRatDist a (exactUnpackedValue v)) ↔
        (exactRatToRat a - unpackedRat u).abs ≤
          (exactRatToRat a - unpackedRat v).abs := by
    have hLden : 0 < (exactRatDist a (exactUnpackedValue u)).2 :=
      Nat.mul_pos ha (exactUnpackedValue_den_pos u)
    have hRden : 0 < (exactRatDist a (exactUnpackedValue v)).2 :=
      Nat.mul_pos ha (exactUnpackedValue_den_pos v)
    rw [exactRatLe_iff_toRat_le hLden hRden]
    rw [exactRatDist_toRat ha (exactUnpackedValue_den_pos u),
      exactRatDist_toRat ha (exactUnpackedValue_den_pos v),
      exactUnpackedValue_toRat u, exactUnpackedValue_toRat v]
  have hdistV (v : UnpackedFloat) :
      exactRatLe (exactRatDist a (exactUnpackedValue v))
        (exactRatDist a (exactUnpackedValue u)) ↔
        (exactRatToRat a - unpackedRat v).abs ≤
          (exactRatToRat a - unpackedRat u).abs := by
    have hLden : 0 < (exactRatDist a (exactUnpackedValue v)).2 :=
      Nat.mul_pos ha (exactUnpackedValue_den_pos v)
    have hRden : 0 < (exactRatDist a (exactUnpackedValue u)).2 :=
      Nat.mul_pos ha (exactUnpackedValue_den_pos u)
    rw [exactRatLe_iff_toRat_le hLden hRden]
    rw [exactRatDist_toRat ha (exactUnpackedValue_den_pos v),
      exactRatDist_toRat ha (exactUnpackedValue_den_pos u),
      exactUnpackedValue_toRat v, exactUnpackedValue_toRat u]
  unfold NearestEvenBinary64 NearestEvenRat
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro v hvc hvf hvn
      exact (hdist v).mp (h.2.2.2.1 v hvc hvf hvn)
    · intro v hvc hvf hvn hle
      apply h.2.2.2.2 v hvc hvf hvn
      exact (hdistV v).mpr hle
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro v hvc hvf hvn
      exact (hdist v).mpr (h.2.2.2.1 v hvc hvf hvn)
    · intro v hvc hvf hvn hle
      apply h.2.2.2.2 v hvc hvf hvn
      exact (hdistV v).mp hle

private theorem nearestEvenRat_unique {r : Rat} {u v : UnpackedFloat}
    (hu : NearestEvenRat r u) (hv : NearestEvenRat r v) : u = v := by
  have hle1 : (r - unpackedRat u).abs ≤ (r - unpackedRat v).abs :=
    hu.2.2.2.1 v hv.1 hv.2.1 hv.2.2.1
  have hle2 : (r - unpackedRat v).abs ≤ (r - unpackedRat u).abs :=
    hv.2.2.2.1 u hu.1 hu.2.1 hu.2.2.1
  have heq : (r - unpackedRat u).abs = (r - unpackedRat v).abs :=
    Rat.le_antisymm hle1 hle2
  have huclose := hu.2.2.2.2 v hv.1 hv.2.1 hv.2.2.1 (by rw [heq]; exact Rat.le_refl)
  rcases huclose with h | ⟨_, hnot⟩
  · exact h
  · have hvclose := hv.2.2.2.2 u hu.1 hu.2.1 hu.2.2.1 (by rw [heq]; exact Rat.le_refl)
    rcases hvclose with h | ⟨hev, _⟩
    · exact h.symm
    · exact absurd hev hnot

theorem nearestEvenBinary64_unique {a : ExactRat} {u v : Float.Model.UnpackedFloat}
    (hu : NearestEvenBinary64 a u) (hv : NearestEvenBinary64 a v) : u = v := by
  by_cases ha : 0 < a.2
  · exact nearestEvenRat_unique
      ((nearestEvenBinary64_iff_nearestEvenRat a u ha).mp hu)
      ((nearestEvenBinary64_iff_nearestEvenRat a v ha).mp hv)
  · exfalso
    have ha0 : a.2 = 0 := by omega
    have hleDist : ∀ p q : UnpackedFloat,
        exactRatLe (exactRatDist a (exactUnpackedValue p))
          (exactRatDist a (exactUnpackedValue q)) := by
      intro p q
      unfold exactRatLe exactRatDist
      simp [ha0]
    have hEvenOne : unpackedEven oneUnpacked := by
      unfold oneUnpacked unpackedEven
      decide
    by_cases hu_one : u = oneUnpacked
    · let w : UnpackedFloat := .zero .positive
      have hwc : CanonicalBinary64 w := by
        change CanonicalBinary64 (.zero .positive)
        exact trivial
      have hwf : w.isFinite = true := rfl
      have hwn : unpackedNonneg w := trivial
      have hclose := hu.2.2.2.2 w hwc hwf hwn (hleDist w u)
      rcases hclose with h | ⟨_, hnot⟩
      · have hne : oneUnpacked ≠ w := by
          intro heq
          unfold w oneUnpacked at heq
          cases heq
        exact hne (by rw [hu_one] at h; exact h)
      · have hEvenW : unpackedEven w := trivial
        exact hnot hEvenW
    · have hclose := hu.2.2.2.2 oneUnpacked oneUnpacked_canonical
        (by rfl : oneUnpacked.isFinite = true) trivial (hleDist oneUnpacked u)
      rcases hclose with h | ⟨_, hnot⟩
      · exact hu_one h
      · exact hnot hEvenOne

private theorem rat_dist_le_of_le_lower {r q x : Rat} (hxq : x ≤ q) (hqr : q ≤ r) :
    (r - q).abs ≤ (r - x).abs := by
  have h1 : 0 ≤ r - q := (Rat.le_iff_sub_nonneg q r).mp hqr
  have hxr : x ≤ r := Rat.le_trans hxq hqr
  have h2 : 0 ≤ r - x := (Rat.le_iff_sub_nonneg x r).mp hxr
  rw [Rat.abs_of_nonneg h1, Rat.abs_of_nonneg h2]
  have hqx : 0 ≤ q - x := (Rat.le_iff_sub_nonneg x q).mp hxq
  have heq : r - x = (r - q) + (q - x) := by grind
  rw [heq]
  exact rat_le_add_of_nonneg hqx

private theorem rat_dist_le_of_ge_upper {r qU x : Rat} (hrqU : r ≤ qU) (hx : qU ≤ x) :
    (r - qU).abs ≤ (r - x).abs := by
  have hrx : r ≤ x := Rat.le_trans hrqU hx
  have h1 : r - qU ≤ 0 := by
    have hpos : 0 ≤ qU - r := (Rat.le_iff_sub_nonneg r qU).mp hrqU
    have hn := Rat.neg_le_neg hpos
    rw [Rat.neg_sub, Rat.neg_zero] at hn
    exact hn
  have h2 : r - x ≤ 0 := by
    have hpos : 0 ≤ x - r := (Rat.le_iff_sub_nonneg r x).mp hrx
    have hn := Rat.neg_le_neg hpos
    rw [Rat.neg_sub, Rat.neg_zero] at hn
    exact hn
  rw [Rat.abs_of_nonpos h1, Rat.abs_of_nonpos h2]
  have hle : qU - r ≤ x - r := by
    have h := (Rat.add_le_add_right (a := qU) (b := x) (c := -r)).mpr hx
    simpa [Rat.sub_eq_add_neg] using h
  have hL : -(r - qU) = qU - r := Rat.neg_sub r qU
  have hR : -(r - x) = x - r := Rat.neg_sub r x
  rw [hL, hR]
  exact hle

private theorem roundedCanonical_even (m' : Nat) (T : Int) :
    unpackedEven (roundedCanonical m' T) ↔ m' % 2 = 0 := by
  unfold roundedCanonical
  by_cases h0 : m' = 0
  · rw [dif_pos h0, h0]
    simp [unpackedEven]
  · rw [dif_neg h0]
    by_cases h2 : m' = 2^53
    · rw [dif_pos h2, h2]
      have h52 : (2^52 : Nat) % 2 = 0 := by decide
      have h53 : (2^53 : Nat) % 2 = 0 := by decide
      simp [unpackedEven, h52, h53]
    · rw [dif_neg h2]
      simp [unpackedEven]

private theorem nearestEven_of_grid_bracket {m m' : Nat} {T : Int} {r : Rat}
    (hTlow : -1074 ≤ T) (hTle : T ≤ 971) (hmlt : m < 2^53)
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent m T) = T)
    (hm'le : m' = m ∨ m' = m + 1)
    (hlt : r < overflowBoundaryRat)
    (hbr :
      (m' = m ∧ (m : Rat) * rp2 T ≤ r ∧
        r ≤ (m : Rat) * rp2 T + rp2 (T - 1) ∧
        (r = (m : Rat) * rp2 T + rp2 (T - 1) → m % 2 = 0)) ∨
      (m' = m + 1 ∧ (m : Rat) * rp2 T + rp2 (T - 1) ≤ r ∧
        r < (m : Rat) * rp2 T + rp2 T ∧
        (r = (m : Rat) * rp2 T + rp2 (T - 1) → (m + 1) % 2 = 0))) :
    NearestEvenRat r (roundedCanonical m' T) := by
  have hhalf_pos : 0 < rp2 (T - 1) := rp2_pos _
  have hhalf_lt : rp2 (T - 1) < rp2 T := rp2_lt_of_lt (by omega)
  have hu_half : rp2 T = rp2 (T - 1) * 2 := rp2_pred T
  have hqU_eq : ∀ n : Nat, ((n + 1 : Nat) : Rat) * rp2 T =
      (n : Rat) * rp2 T + rp2 T := fun n => succ_mul_eq n (rp2 T)
  have hm'le53 : m' ≤ 2^53 := by
    rcases hm'le with h | h <;> omega
  have hfixM' : m' < 2^53 → Format.targetExponent Format.binary64
      (Float.Model.totalExponent m' T) = T := by
    intro hlt
    rcases hm'le with h | h
    · rw [h]; exact hfix
    · rw [h]
      exact fixed_target_succ hTlow hmlt hfix (by omega)
  have hover : m' = 2^53 → T ≤ 970 := by
    intro hm'
    by_cases hTle970 : T ≤ 970
    · exact hTle970
    · exfalso
      have hT971 : T = 971 := by omega
      rcases hm'le with h | h
      · omega
      · have hm_eq : m = 2^53 - 1 := by omega
        rcases hbr with hL | hU
        · omega
        · have hqmax : (m : Rat) * rp2 T = maxValueRat := by
            rw [hT971, hm_eq]
            unfold maxValueRat
            rfl
          have hhalf_eq : rp2 (T - 1) = rp2 970 := by
            have hsub : T - 1 = (970 : Int) := by omega
            rw [hsub]
          have hqhalf : (m : Rat) * rp2 T + rp2 (T - 1) = overflowBoundaryRat := by
            rw [hhalf_eq, hqmax, maxValueRat_add_half_rp2]
          have hboundary_le_r : overflowBoundaryRat ≤ r := by
            rw [← hqhalf]
            exact hU.2.1
          exact (Rat.not_le.mpr hlt) hboundary_le_r
  have hcAll := roundedCanonical_canonical hTlow hTle hm'le53 hfixM' hover
  rcases hcAll with ⟨hcCanon, hcFin, hcNonneg⟩
  have hcVal : unpackedRat (roundedCanonical m' T) = (m' : Rat) * rp2 T :=
    roundedCanonical_value m' T
  have hcEven : unpackedEven (roundedCanonical m' T) ↔ m' % 2 = 0 :=
    roundedCanonical_even m' T
  have hmin : ∀ v : UnpackedFloat, CanonicalBinary64 v → v.isFinite = true →
      unpackedNonneg v →
      (r - unpackedRat (roundedCanonical m' T)).abs ≤
        (r - unpackedRat v).abs := by
    intro v hvc hvf hvn
    have hgrid := canonical_grid_trichotomy hTlow hmlt hfix hvc hvf hvn
    rcases hbr with hL | hU
    · rcases hL with ⟨hm'eq, hqr, hrmid, htie⟩
      rcases hgrid with hxq | hqUx
      · have h := rat_dist_le_of_le_lower hxq hqr
        rw [hcVal, hm'eq]
        exact h
      · have hqUe := hqU_eq m
        have hrqU : r ≤ ((m + 1 : Nat) : Rat) * rp2 T := by
          rw [hqUe]
          exact Rat.le_trans hrmid
            ((Rat.add_le_add_left (c := (m : Rat) * rp2 T)
              (a := rp2 (T - 1)) (b := rp2 T)).mpr (Rat.le_of_lt hhalf_lt))
        have hle2 := rat_dist_le_of_ge_upper hrqU hqUx
        have hmidle : (r - (m : Rat) * rp2 T).abs ≤
            (r - ((m + 1 : Nat) : Rat) * rp2 T).abs := by
          have h1 : 0 ≤ r - (m : Rat) * rp2 T :=
            (Rat.le_iff_sub_nonneg _ _).mp hqr
          have h2 : r - ((m + 1 : Nat) : Rat) * rp2 T ≤ 0 := by
            have hpos : 0 ≤ ((m + 1 : Nat) : Rat) * rp2 T - r :=
              (Rat.le_iff_sub_nonneg _ _).mp hrqU
            have hn := Rat.neg_le_neg hpos
            rw [Rat.neg_sub, Rat.neg_zero] at hn
            exact hn
          rw [Rat.abs_of_nonneg h1, Rat.abs_of_nonpos h2]
          grind
        have hc_le := Rat.le_trans hmidle hle2
        rw [hcVal, hm'eq]
        exact hc_le
    · rcases hU with ⟨hm'eq, hqmidr, hrupper, htie⟩
      have hq_le_r : (m : Rat) * rp2 T ≤ r := by
        have hqle : (m : Rat) * rp2 T ≤ (m : Rat) * rp2 T + rp2 (T - 1) :=
          rat_le_add_of_nonneg (Rat.le_of_lt hhalf_pos)
        exact Rat.le_trans hqle hqmidr
      have hrqU : r ≤ ((m + 1 : Nat) : Rat) * rp2 T := by
        rw [hqU_eq m]
        exact Rat.le_of_lt hrupper
      rcases hgrid with hxq | hqUx
      · have hdistx := rat_dist_le_of_le_lower hxq hq_le_r
        have hmidle : (r - ((m + 1 : Nat) : Rat) * rp2 T).abs ≤
            (r - (m : Rat) * rp2 T).abs := by
          have h1 : r - ((m + 1 : Nat) : Rat) * rp2 T ≤ 0 := by
            have hpos : 0 ≤ ((m + 1 : Nat) : Rat) * rp2 T - r :=
              (Rat.le_iff_sub_nonneg _ _).mp hrqU
            have hn := Rat.neg_le_neg hpos
            rw [Rat.neg_sub, Rat.neg_zero] at hn
            exact hn
          have h2 : 0 ≤ r - (m : Rat) * rp2 T :=
            (Rat.le_iff_sub_nonneg _ _).mp hq_le_r
          rw [Rat.abs_of_nonpos h1, Rat.abs_of_nonneg h2]
          have hL : -(r - ((m + 1 : Nat) : Rat) * rp2 T) =
              ((m + 1 : Nat) : Rat) * rp2 T - r := Rat.neg_sub _ _
          rw [hL]
          grind
        have hc_le := Rat.le_trans hmidle hdistx
        rw [hcVal, hm'eq]
        exact hc_le
      · have h := rat_dist_le_of_ge_upper hrqU hqUx
        rw [hcVal, hm'eq]
        exact h
  refine ⟨hcCanon, hcFin, hcNonneg, hmin, ?_⟩
  intro v hvc hvf hvn hleV
  have hle1 := hmin v hvc hvf hvn
  have heqdist := Rat.le_antisymm hle1 hleV
  have hgrid := canonical_grid_trichotomy hTlow hmlt hfix hvc hvf hvn
  rcases hbr with hL | hU
  · rcases hL with ⟨hm'eq, hqr, hrmid, htie⟩
    have hdistC : (r - unpackedRat (roundedCanonical m' T)).abs =
        r - (m : Rat) * rp2 T := by
      rw [hcVal, hm'eq]
      exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hqr)
    rcases hgrid with hxq | hqUx
    · have hxle_r : unpackedRat v ≤ r := Rat.le_trans hxq hqr
      have hdistV : (r - unpackedRat v).abs = r - unpackedRat v :=
        Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hxle_r)
      have hxeq : unpackedRat v = (m : Rat) * rp2 T := by
        have h := heqdist
        rw [hdistC, hdistV] at h
        grind
      have hveqc : unpackedRat v = unpackedRat (roundedCanonical m' T) := by
        rw [hcVal, hm'eq]
        exact hxeq
      have hvc_eq := canonical_value_inj hvc hcCanon hvf hcFin hvn hcNonneg hveqc
      exact Or.inl hvc_eq.symm
    · have hrqU : r ≤ ((m + 1 : Nat) : Rat) * rp2 T := by
        rw [hqU_eq m]
        exact Rat.le_trans hrmid
          ((Rat.add_le_add_left (c := (m : Rat) * rp2 T)
            (a := rp2 (T - 1)) (b := rp2 T)).mpr (Rat.le_of_lt hhalf_lt))
      have hxr : r ≤ unpackedRat v := Rat.le_trans hrqU hqUx
      have hdistV : (r - unpackedRat v).abs = unpackedRat v - r := by
        rw [Rat.abs_sub_comm]
        exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hxr)
      have heq : unpackedRat v - r = r - (m : Rat) * rp2 T := by
        have h := heqdist
        rw [hdistC, hdistV] at h
        exact h.symm
      have hvals : unpackedRat v = ((m + 1 : Nat) : Rat) * rp2 T ∧
          r = (m : Rat) * rp2 T + rp2 (T - 1) := by
        constructor <;> grind
      rcases hvals with ⟨hxqU, hrTie⟩
      have hm_even : m % 2 = 0 := htie hrTie
      have hm1lt : m + 1 < 2^53 := by
        have hmod53 : (2^53 - 1 : Nat) % 2 = 1 := by decide
        have hne : m ≠ 2^53 - 1 := by
          intro hmeq
          rw [hmeq, hmod53] at hm_even
          exact Nat.one_ne_zero hm_even
        omega
      have hfixSucc := fixed_target_succ hTlow hmlt hfix hm1lt
      have hcSuccAll := roundedCanonical_canonical (m' := m + 1) (T := T)
        hTlow hTle (by omega) (fun _ => hfixSucc) (fun h => by omega)
      rcases hcSuccAll with ⟨hcSuccCanon, hcSuccFin, hcSuccNonneg⟩
      have hcSuccVal := roundedCanonical_value (m + 1) T
      have hvcs : unpackedRat v = unpackedRat (roundedCanonical (m + 1) T) := by
        rw [hcSuccVal]
        exact hxqU
      have hvEqSucc := canonical_value_inj hvc hcSuccCanon hvf hcSuccFin hvn
        hcSuccNonneg hvcs
      have hnotEvenv : ¬ unpackedEven v := by
        rw [hvEqSucc, roundedCanonical_even]
        exact mod_two_succ_of_mod_two_zero hm_even
      have hEvenC : unpackedEven (roundedCanonical m' T) := by
        rw [hcEven, hm'eq]
        exact hm_even
      exact Or.inr ⟨hEvenC, hnotEvenv⟩
  · rcases hU with ⟨hm'eq, hqmidr, hrupper, htie⟩
    have hrqU : r ≤ ((m + 1 : Nat) : Rat) * rp2 T := by
      rw [hqU_eq m]
      exact Rat.le_of_lt hrupper
    have hdistC : (r - unpackedRat (roundedCanonical m' T)).abs =
        ((m + 1 : Nat) : Rat) * rp2 T - r := by
      rw [hcVal, hm'eq]
      have h1 : r - ((m + 1 : Nat) : Rat) * rp2 T ≤ 0 := by
        have hpos : 0 ≤ ((m + 1 : Nat) : Rat) * rp2 T - r :=
          (Rat.le_iff_sub_nonneg _ _).mp hrqU
        have hn := Rat.neg_le_neg hpos
        rw [Rat.neg_sub, Rat.neg_zero] at hn
        exact hn
      rw [Rat.abs_of_nonpos h1, Rat.neg_sub]
    have hq_le_r : (m : Rat) * rp2 T ≤ r := by
      have hqle : (m : Rat) * rp2 T ≤ (m : Rat) * rp2 T + rp2 (T - 1) :=
        rat_le_add_of_nonneg (Rat.le_of_lt hhalf_pos)
      exact Rat.le_trans hqle hqmidr
    rcases hgrid with hxq | hqUx
    · have hxle_r : unpackedRat v ≤ r := Rat.le_trans hxq hq_le_r
      have hdistV : (r - unpackedRat v).abs = r - unpackedRat v :=
        Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hxle_r)
      have heq : r - unpackedRat v =
          ((m + 1 : Nat) : Rat) * rp2 T - r := by
        have h := heqdist
        rw [hdistC, hdistV] at h
        exact h.symm
      have hvals : unpackedRat v = (m : Rat) * rp2 T ∧
          r = (m : Rat) * rp2 T + rp2 (T - 1) := by
        constructor <;> grind
      rcases hvals with ⟨hxeq, hrTie⟩
      have hsuccEven : (m + 1) % 2 = 0 := htie hrTie
      have hcLowAll := roundedCanonical_canonical (m' := m) (T := T)
        hTlow hTle (by omega) (fun _ => hfix) (fun h => by omega)
      rcases hcLowAll with ⟨hcLowCanon, hcLowFin, hcLowNonneg⟩
      have hcLowVal := roundedCanonical_value m T
      have hvcl : unpackedRat v = unpackedRat (roundedCanonical m T) := by
        rw [hcLowVal]
        exact hxeq
      have hvEqLow := canonical_value_inj hvc hcLowCanon hvf hcLowFin hvn
        hcLowNonneg hvcl
      have hm_mod1 : m % 2 = 1 := mod_two_zero_of_succ_mod_two_zero hsuccEven
      have hnotEvenv : ¬ unpackedEven v := by
        rw [hvEqLow, roundedCanonical_even, hm_mod1]
        decide
      have hEvenC : unpackedEven (roundedCanonical m' T) := by
        rw [hcEven, hm'eq]
        exact hsuccEven
      exact Or.inr ⟨hEvenC, hnotEvenv⟩
    · have hxr : r ≤ unpackedRat v := Rat.le_trans hrqU hqUx
      have hdistV : (r - unpackedRat v).abs = unpackedRat v - r := by
        rw [Rat.abs_sub_comm]
        exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hxr)
      have hxeqU : unpackedRat v = ((m + 1 : Nat) : Rat) * rp2 T := by
        have h := heqdist
        rw [hdistC, hdistV] at h
        grind
      have hveqc : unpackedRat v = unpackedRat (roundedCanonical m' T) := by
        rw [hcVal, hm'eq]
        exact hxeqU
      have hvc_eq := canonical_value_inj hvc hcCanon hvf hcFin hvn hcNonneg hveqc
      exact Or.inl hvc_eq.symm

private theorem repeat_shiftRightOne_mantissa (k : Nat) (em : ExtendedMantissa) :
    (Nat.repeat ExtendedMantissa.shiftRightOne k em).mantissa =
      em.mantissa / 2 ^ k := by
  induction k generalizing em with
  | zero => simp [Nat.repeat]
  | succ k ih =>
      change (ExtendedMantissa.shiftRightOne
        (Nat.repeat ExtendedMantissa.shiftRightOne k em)).mantissa =
          em.mantissa / 2 ^ (k + 1)
      have hm : (ExtendedMantissa.shiftRightOne
          (Nat.repeat ExtendedMantissa.shiftRightOne k em)).mantissa =
            (Nat.repeat ExtendedMantissa.shiftRightOne k em).mantissa / 2 := rfl
      rw [hm, ih (em := em)]
      rw [Nat.div_div_eq_div_mul]
      congr 1

private theorem shiftToExponent_mantissa_eq (q0 : Nat) (E0 : Int)
    (acc : Accuracy) (T : Int) :
    (UnpackedFloat.shiftToExponent q0 E0 acc T).1.mantissa =
      q0 / 2 ^ ((T - E0).toNat) := by
  unfold UnpackedFloat.shiftToExponent
  dsimp only
  change (Nat.repeat ExtendedMantissa.shiftRightOne (T - E0).toNat
    (ExtendedMantissa.ofMantissaAndAccuracy q0 acc)).mantissa = _
  rw [repeat_shiftRightOne_mantissa, ofMantissaAndAccuracy_mantissa]

private theorem shiftToTargetExponent_mantissa_eq (q0 : Nat) (E0 : Int)
    (acc : Accuracy) :
    (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).1.mantissa =
      q0 / 2 ^ ((Format.targetExponent Format.binary64
        (Float.Model.totalExponent q0 E0) - E0).toNat) := by
  unfold UnpackedFloat.shiftToTargetExponent
  dsimp only
  exact shiftToExponent_mantissa_eq q0 E0 acc _

private theorem fixed_target_zero {T : Int}
    (h : Format.targetExponent Format.binary64
      (Float.Model.totalExponent 0 T) = T) : T = -1074 := by
  rw [targetExponent_def_max] at h
  unfold Float.Model.totalExponent at h
  simp only [Nat.log2_zero, Int.cast_ofNat_Int] at h
  by_cases hle : (0 : Int) + 1 + T - 53 ≤ -1074
  · rw [int_max_eq_right hle] at h
    exact h.symm
  · rw [int_max_eq_left hle] at h
    omega

private theorem targetExponent_low (q0 : Nat) (E0 : Int) :
    (-1074 : Int) ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent q0 E0) := by
  unfold Format.targetExponent
  rw [show Format.binary64.minExponent = -1074 by decide]
  exact Int.le_max_right _ _

private theorem shifted_target_facts (q0 : Nat) (E0 : Int) (T : Int)
    (hT : T = Format.targetExponent Format.binary64
      (Float.Model.totalExponent q0 E0))
    (hup : E0 ≤ T) :
    q0 / 2 ^ ((T - E0).toNat) < 2^53 ∧
      Format.targetExponent Format.binary64
        (Float.Model.totalExponent (q0 / 2 ^ ((T - E0).toNat)) T) = T := by
  have hTinfo : (T = -1074 ∧ (q0.log2 : Int) + 1 + E0 - ((53 : Nat) : Int) ≤ -1074) ∨
      (T = (q0.log2 : Int) + 1 + E0 - ((53 : Nat) : Int) ∧
        -1074 ≤ (q0.log2 : Int) + 1 + E0 - ((53 : Nat) : Int)) := by
    rw [hT, targetExponent_def_max]
    unfold Float.Model.totalExponent
    by_cases hle : (q0.log2 : Int) + 1 + E0 - ((53 : Nat) : Int) ≤ -1074
    · left
      rw [int_max_eq_right hle]
      exact ⟨rfl, hle⟩
    · right
      rw [int_max_eq_left hle]
      exact ⟨rfl, by omega⟩
  by_cases hq0 : q0 = 0
  · rw [hq0, Nat.zero_div]
    rw [hq0] at hTinfo
    simp only [Nat.log2_zero, Int.cast_ofNat_Int] at hTinfo
    have hTmin : T = -1074 := by
      rcases hTinfo with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · have hupE : E0 ≤ (0 : Int) + 1 + E0 - 53 := by
          rw [← h]
          exact hup
        omega
    constructor
    · exact Nat.two_pow_pos 53
    · rw [hTmin, targetExponent_def_max]
      unfold Float.Model.totalExponent
      simp only [Nat.log2_zero, Int.cast_ofNat_Int]
      have hle : (0 : Int) + 1 + (-1074) - 53 ≤ -1074 := by omega
      rw [int_max_eq_right hle]
  · rcases hTinfo with ⟨hmin, ha_le⟩ | ⟨hmax, hb_le⟩
    · -- T = -1074
      have hTminVal : T = -1074 := hmin
      clear hT
      subst T
      have hupE : E0 ≤ -1074 := by omega
      have hkInt : (((-1074 - E0).toNat : Nat) : Int) = -1074 - E0 :=
        Int.toNat_of_nonneg (by omega)
      have hexp : q0.log2 + 1 ≤ 53 + (-1074 - E0).toNat := by
        omega
      have hpow : 2 ^ (q0.log2 + 1) ≤ 2^53 * 2 ^ ((-1074 - E0).toNat) := by
        have hbase : 2 ^ (q0.log2 + 1) ≤ 2 ^ (53 + (-1074 - E0).toNat) :=
          Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) hexp
        exact Nat.le_trans hbase (Nat.le_of_eq (Nat.pow_add 2 53 (-1074 - E0).toNat))
      have hqlt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := q0)) hpow
      have hlt53 : q0 / 2 ^ ((-1074 - E0).toNat) < 2^53 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hqlt
      constructor
      · exact hlt53
      · have hlogm : (q0 / 2 ^ ((-1074 - E0).toNat)).log2 ≤ 52 := by
          by_cases hm0 : q0 / 2 ^ ((-1074 - E0).toNat) = 0
          · rw [hm0]
            simp
          · have hlt := (Nat.log2_lt (n := q0 / 2 ^ ((-1074 - E0).toNat))
              hm0).mpr hlt53
            omega
        rw [targetExponent_def_max]
        unfold Float.Model.totalExponent
        have hlogI : (((q0 / 2 ^ ((-1074 - E0).toNat)).log2 : Nat) : Int) ≤ 52 :=
          Int.ofNat_le.mpr hlogm
        have hle : (((q0 / 2 ^ ((-1074 - E0).toNat)).log2 : Int) + 1 + (-1074) -
            ((53 : Nat) : Int) ≤ -1074) := by omega
        rw [int_max_eq_right hle]
    · -- T = log2 q0 + 1 + E0 - 53
      have hL52 : 52 ≤ q0.log2 := by
        have h := hup
        rw [hmax] at h
        omega
      have hkInt : (((T - E0).toNat : Nat) : Int) = (q0.log2 : Int) - 52 := by
        have hsub : T - E0 = (q0.log2 : Int) - 52 := by rw [hmax]; omega
        rw [hsub]
        exact Int.toNat_of_nonneg (by omega)
      have hexp : q0.log2 + 1 = 53 + (T - E0).toNat := by
        omega
      have hqlt : q0 < 2^53 * 2 ^ ((T - E0).toNat) := by
        have hq_lt := Nat.lt_log2_self (n := q0)
        have hpow : 2 ^ (q0.log2 + 1) = 2^53 * 2 ^ ((T - E0).toNat) := by
          rw [← Nat.pow_add]
          exact congrArg (fun n : Nat => (2 : Nat) ^ n) hexp
        rwa [hpow] at hq_lt
      have hlt53 : q0 / 2 ^ ((T - E0).toNat) < 2^53 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hqlt
      constructor
      · exact hlt53
      · have hge52 : 2^52 ≤ q0 / 2 ^ ((T - E0).toNat) := by
          apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
          have hqge : 2 ^ q0.log2 ≤ q0 :=
            Nat.log2_self_le (by omega)
          have hpow : 2^52 * 2 ^ ((T - E0).toNat) = 2 ^ q0.log2 := by
            rw [← Nat.pow_add]
            congr 1
            omega
          rw [hpow]
          exact hqge
        have hlogm : (q0 / 2 ^ ((T - E0).toNat)).log2 = 52 := by
          have hqne : q0 / 2 ^ ((T - E0).toNat) ≠ 0 :=
            Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hge52)
          apply (Nat.log2_eq_iff hqne).mpr
          refine ⟨hge52, ?_⟩
          rw [show (52 + 1 : Nat) = 53 by decide]
          exact hlt53
        rw [targetExponent_def_max]
        unfold Float.Model.totalExponent
        rw [hlogm]
        by_cases hle : ((52 : Nat) : Int) + 1 + T - ((53 : Nat) : Int) ≤ -1074
        · rw [int_max_eq_right hle]
          omega
        · rw [int_max_eq_left hle]
          omega

private theorem mod_two_succ_of_mod_two_one {m : Nat} (h : m % 2 = 1) :
    (m + 1) % 2 = 0 := by
  rw [Nat.add_mod, h]

private theorem roundedMantissa_eq_self_or_succ (em : ExtendedMantissa) :
    em.roundedMantissa = em.mantissa ∨ em.roundedMantissa = em.mantissa + 1 := by
  cases em with
  | mk m rb sb =>
    cases rb with
    | false =>
        cases sb with
        | false =>
            left
            simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
              Accuracy.roundToNearestEven]
        | true =>
            left
            simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
              Accuracy.roundToNearestEven]
    | true =>
        cases sb with
        | false =>
            rcases Nat.mod_two_eq_zero_or_one m with hm | hm
            · left
              simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
                Accuracy.roundToNearestEven, hm]
            · right
              simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
                Accuracy.roundToNearestEven, hm]
        | true =>
            right
            simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
              Accuracy.roundToNearestEven]

private theorem second_shift_zero_eq {T : Int}
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent 0 T) = T) :
    UnpackedFloat.shiftToTargetExponent Format.binary64 0 T Accuracy.exact =
      (⟨0, false, false⟩, T) := by
  unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  dsimp only
  rw [hfix]
  rw [show T - T = 0 by omega]
  change (Nat.repeat ExtendedMantissa.shiftRightOne (0 : Int).toNat
      (ExtendedMantissa.ofMantissaAndAccuracy 0 Accuracy.exact),
      T + (((0 : Int).toNat : Nat) : Int)) = (⟨0, false, false⟩, T)
  rw [show ((0 : Int).toNat : Nat) = 0 by rfl]
  simp [Nat.repeat, ExtendedMantissa.ofMantissaAndAccuracy]

private theorem second_shift_finite_eq {m' : Nat} {T : Int}
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent m' T) = T) :
    UnpackedFloat.shiftToTargetExponent Format.binary64 m' T Accuracy.exact =
      (⟨m', false, false⟩, T) := by
  unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  dsimp only
  rw [hfix]
  rw [show T - T = 0 by omega]
  change (Nat.repeat ExtendedMantissa.shiftRightOne (0 : Int).toNat
      (ExtendedMantissa.ofMantissaAndAccuracy m' Accuracy.exact),
      T + (((0 : Int).toNat : Nat) : Int)) = (⟨m', false, false⟩, T)
  rw [show ((0 : Int).toNat : Nat) = 0 by rfl]
  simp [Nat.repeat, ExtendedMantissa.ofMantissaAndAccuracy]

private theorem second_shift_two_pow53_eq {T : Int}
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent (2^53) T) = T + 1) :
    UnpackedFloat.shiftToTargetExponent Format.binary64 (2^53) T Accuracy.exact =
      (⟨2^52, false, false⟩, T + 1) := by
  unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  dsimp only
  rw [hfix]
  have hdiff : T + 1 - T = 1 := by omega
  rw [hdiff]
  change (Nat.repeat ExtendedMantissa.shiftRightOne (1 : Int).toNat
      (ExtendedMantissa.ofMantissaAndAccuracy (2^53) Accuracy.exact),
      T + (((1 : Int).toNat : Nat) : Int)) = (⟨2^52, false, false⟩, T + 1)
  rw [show ((1 : Int).toNat : Nat) = 1 by rfl]
  simp only [Nat.repeat, ExtendedMantissa.ofMantissaAndAccuracy,
    ExtendedMantissa.shiftRightOne] <;> rfl

private theorem roundWithAccuracy_eq_roundedCanonical (q0 : Nat) (E0 : Int)
    (acc : Accuracy) (r : Rat)
    (hAcc : AccRep (ExtendedMantissa.ofMantissaAndAccuracy q0 acc) E0 r)
    (hup : E0 ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent q0 E0)) :
    UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc =
      roundedCanonical
        ((UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).1.roundedMantissa)
        (Format.targetExponent Format.binary64
          (Float.Model.totalExponent q0 E0)) := by
  let T : Int := Format.targetExponent Format.binary64
    (Float.Model.totalExponent q0 E0)
  let em1 : ExtendedMantissa :=
    (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).1
  let M : Nat := em1.roundedMantissa
  have htargetAcc := shiftToTargetExponent_accRep q0 E0 acc r hAcc hup
  have hAcc1 : AccRep em1 T r := htargetAcc.1
  have hExp1 : (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).2 = T :=
    htargetAcc.2
  have hTlow : (-1074 : Int) ≤ T := targetExponent_low q0 E0
  have hmant : em1.mantissa = q0 / 2 ^ ((T - E0).toNat) :=
    shiftToTargetExponent_mantissa_eq q0 E0 acc
  have hshift := shifted_target_facts q0 E0 T rfl hup
  have hm1lt : em1.mantissa < 2^53 := by
    rw [hmant]
    exact hshift.1
  have hfix1 : Format.targetExponent Format.binary64
      (Float.Model.totalExponent em1.mantissa T) = T := by
    rw [hmant]
    exact hshift.2
  have hMcases : M = em1.mantissa ∨ M = em1.mantissa + 1 :=
    roundedMantissa_eq_self_or_succ em1
  have hMle : M ≤ 2^53 := by
    rcases hMcases with h | h <;> omega
  change UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc =
    roundedCanonical M T
  unfold UnpackedFloat.roundWithAccuracy
  dsimp only
  rw [show (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).1.roundedMantissa = M
      from rfl, hExp1]
  by_cases hM0 : M = 0
  · have hm1eq0 : em1.mantissa = 0 := by
      rcases hMcases with h | h <;> omega
    have hfix0 : Format.targetExponent Format.binary64
        (Float.Model.totalExponent 0 T) = T := by
      rw [← hm1eq0]
      exact hfix1
    have hsec : UnpackedFloat.shiftToTargetExponent Format.binary64 M T Accuracy.exact =
        (⟨0, false, false⟩, T) := by
      rw [hM0]
      exact second_shift_zero_eq hfix0
    rw [hsec]
    dsimp only
    unfold roundedCanonical
    rw [dif_pos hM0]
    simp
  · by_cases hM53 : M = 2^53
    · have hm1eq : em1.mantissa = 2^53 - 1 := by
        rcases hMcases with h | h <;> omega
      have hfix53 : Format.targetExponent Format.binary64
          (Float.Model.totalExponent (2^53) T) = T + 1 := by
        rw [targetExponent_def_max]
        unfold Float.Model.totalExponent
        rw [Nat.log2_two_pow]
        have hnot : ¬ (((53 : Nat) : Int) + 1 + T - ((53 : Nat) : Int) ≤ -1074) := by omega
        rw [int_max_eq_left hnot]
        omega
      have hsec : UnpackedFloat.shiftToTargetExponent Format.binary64 M T Accuracy.exact =
          (⟨2^52, false, false⟩, T + 1) := by
        rw [hM53]
        exact second_shift_two_pow53_eq hfix53
      rw [hsec]
      dsimp only
      unfold roundedCanonical
      rw [hM53]
      rw [dif_neg (by decide : ¬ (2^53 : Nat) = 0)]
      rw [dif_pos rfl]
      rw [dif_neg (by decide : ¬ (2^52 : Nat) = 0)] <;> rfl
    · have hMlt53 : M < 2^53 := by omega
      have hfixM : Format.targetExponent Format.binary64
          (Float.Model.totalExponent M T) = T := by
        rcases hMcases with h | h
        · rw [h]
          exact hfix1
        · rw [h]
          exact fixed_target_succ hTlow hm1lt hfix1 (by omega)
      have hsec : UnpackedFloat.shiftToTargetExponent Format.binary64 M T Accuracy.exact =
          (⟨M, false, false⟩, T) := second_shift_finite_eq hfixM
      rw [hsec]
      dsimp only
      unfold roundedCanonical
      rw [dif_neg hM0]
      rw [dif_neg hM0, dif_neg hM53]

private theorem roundedCanonical_nearestEven {em : ExtendedMantissa} {T : Int} {r : Rat}
    (hTlow : -1074 ≤ T) (hTle : T ≤ 971)
    (hmlt : em.mantissa < 2^53)
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent em.mantissa T) = T)
    (hAcc : AccRep em T r) (hlt : r < overflowBoundaryRat) :
    NearestEvenRat r (roundedCanonical em.roundedMantissa T) := by
  cases em with
  | mk m rb sb =>
    cases rb with
    | false =>
        cases sb with
        | false =>
            simp [AccRep, accRepWith] at hAcc
            change NearestEvenRat r (roundedCanonical m T)
            apply nearestEven_of_grid_bracket (m' := m) hTlow hTle hmlt hfix
              (Or.inl rfl) hlt
            left
            refine ⟨rfl, ?_, ?_, ?_⟩
            · rw [hAcc]
              dsimp only
              exact Rat.le_refl
            · rw [hAcc]
              exact rat_le_add_of_nonneg (Rat.le_of_lt (rp2_pos (T - 1)))
            · intro ht
              have hpos := rp2_pos (T - 1)
              have h := hAcc
              rw [h] at ht
              grind
        | true =>
            simp [AccRep, accRepWith] at hAcc
            change NearestEvenRat r (roundedCanonical m T)
            apply nearestEven_of_grid_bracket (m' := m) hTlow hTle hmlt hfix
              (Or.inl rfl) hlt
            left
            refine ⟨rfl, Rat.le_of_lt hAcc.1, Rat.le_of_lt hAcc.2, ?_⟩
            intro ht
            have h := hAcc.2
            rw [ht] at h
            exact (Rat.lt_irrefl h).elim
    | true =>
        cases sb with
        | false =>
            simp [AccRep, accRepWith] at hAcc
            rcases Nat.mod_two_eq_zero_or_one m with hm | hm
            · have hM : (ExtendedMantissa.mk m true false).roundedMantissa = m := by
                simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
                  Accuracy.roundToNearestEven, hm]
              change NearestEvenRat r (roundedCanonical
                (ExtendedMantissa.mk m true false).roundedMantissa T)
              rw [hM]
              apply nearestEven_of_grid_bracket (m' := m) hTlow hTle hmlt hfix
                (Or.inl rfl) hlt
              left
              refine ⟨rfl, ?_, ?_, ?_⟩
              · rw [hAcc]
                exact rat_le_add_of_nonneg (Rat.le_of_lt (rp2_pos (T - 1)))
              · rw [hAcc]
                exact Rat.le_refl
              · intro _
                exact hm
            · have hM : (ExtendedMantissa.mk m true false).roundedMantissa = m + 1 := by
                simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
                  Accuracy.roundToNearestEven, hm]
              change NearestEvenRat r (roundedCanonical
                (ExtendedMantissa.mk m true false).roundedMantissa T)
              rw [hM]
              apply nearestEven_of_grid_bracket (m' := m + 1) hTlow hTle hmlt hfix
                (Or.inr rfl) hlt
              right
              refine ⟨rfl, ?_, ?_, ?_⟩
              · rw [hAcc]
                exact Rat.le_refl
              · rw [hAcc]
                have hhalf_lt : rp2 (T - 1) < rp2 T := rp2_lt_of_lt (by omega)
                exact (Rat.add_lt_add_left (c := (m : Rat) * rp2 T)
                  (a := rp2 (T - 1)) (b := rp2 T)).mpr hhalf_lt
              · intro _
                exact mod_two_succ_of_mod_two_one hm
        | true =>
            simp [AccRep, accRepWith] at hAcc
            change NearestEvenRat r (roundedCanonical (m + 1) T)
            apply nearestEven_of_grid_bracket (m' := m + 1) hTlow hTle hmlt hfix
              (Or.inr rfl) hlt
            right
            refine ⟨rfl, Rat.le_of_lt hAcc.1, hAcc.2, ?_⟩
            intro ht
            have h := hAcc.1
            rw [ht] at h
            exact (Rat.lt_irrefl h).elim

private theorem targetExponent_any_low (X : Int) :
    (-1074 : Int) ≤ Format.targetExponent Format.binary64 X := by
  unfold Format.targetExponent
  rw [show Format.binary64.minExponent = -1074 by decide]
  exact Int.le_max_right _ _

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem divCore_AccRep {m d : Nat} (hm : 0 < m) (hd : 0 < d) :
    AccRep
      (ExtendedMantissa.ofMantissaAndAccuracy
        (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
        (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2)
      (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
      ((m : Rat) / (d : Rat)) := by
  unfold UnpackedFloat.divCore
  dsimp only
  let T : Int := min (0 - 0) (Format.targetExponent Format.binary64
    (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0))
  have hTdef : T = min (0 - 0) (Format.targetExponent Format.binary64
    (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0)) := rfl
  let shift : Nat := (0 - 0 - T).toNat
  have hshiftdef : shift = (0 - 0 - T).toNat := rfl
  let num : Nat := m <<< shift
  have hnumdef : num = m <<< shift := rfl
  let q : Nat := num / d
  have hqdef : q = num / d := rfl
  let rem : Nat := num % d
  have hremdef : rem = num % d := rfl
  change AccRep (ExtendedMantissa.ofMantissaAndAccuracy q
    (UnpackedFloat.accuracyOfFraction rem d)) T ((m : Rat) / (d : Rat))
  have hTle0 : T ≤ 0 := by
    rw [hTdef]
    exact Int.min_le_left _ _
  have hshiftInt : (shift : Int) = -T := by
    rw [hshiftdef]
    have harg : (0 : Int) - 0 - T = -T := by omega
    have hnon : 0 ≤ -T := by
      have hneg := Int.neg_le_neg hTle0
      simpa using hneg
    rw [harg]
    exact Int.toNat_of_nonneg hnon
  have hprod : rp2 T * ((2 ^ shift : Nat) : Rat) = 1 := by
    rw [← rp2_natCast_eq shift, ← rp2_add]
    have hzero : T + (shift : Int) = 0 := by omega
    rw [hzero]
    unfold rp2
    rw [Rat.zpow_zero]
  have hsumNat : d * q + rem = num := by
    rw [hqdef, hremdef]
    exact Nat.div_add_mod num d
  have hsumRat : (d : Rat) * (q : Rat) + (rem : Rat) = (num : Rat) := by
    have := congrArg (fun n : Nat => (n : Rat)) hsumNat
    simpa [Rat.natCast_mul, Rat.natCast_add] using this
  have hnumRat : (num : Rat) = (m : Rat) * ((2 ^ shift : Nat) : Rat) := by
    rw [hnumdef, Nat.shiftLeft_eq, Rat.natCast_mul]
  have hmul : (m : Rat) = ((d : Rat) * (q : Rat) + (rem : Rat)) * rp2 T := by
    calc (m : Rat)
        = (m : Rat) * 1 := by rw [Rat.mul_one]
      _ = (m : Rat) * (((2 ^ shift : Nat) : Rat) * rp2 T) := by
          rw [Rat.mul_comm ((2 ^ shift : Nat) : Rat) (rp2 T), hprod]
      _ = ((m : Rat) * ((2 ^ shift : Nat) : Rat)) * rp2 T := by
          rw [Rat.mul_assoc]
      _ = (num : Rat) * rp2 T := by rw [← hnumRat]
      _ = ((d : Rat) * (q : Rat) + (rem : Rat)) * rp2 T := by rw [← hsumRat]
  have hdRat : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
  have hdne : (d : Rat) ≠ 0 := Rat.ne_of_gt hdRat
  have hr : (m : Rat) / (d : Rat) =
      (q : Rat) * rp2 T + ((rem : Rat) / (d : Rat)) * rp2 T := by
    apply rat_eq_of_mul_eq_pos hdRat
    rw [Rat.div_mul_cancel hdne]
    have hR : ((q : Rat) * rp2 T + ((rem : Rat) / (d : Rat)) * rp2 T) *
        (d : Rat) = ((d : Rat) * (q : Rat) + (rem : Rat)) * rp2 T := by
      rw [Rat.add_mul]
      have hdiv := Rat.div_mul_cancel (a := (rem : Rat)) hdne
      grind [Rat.mul_assoc, Rat.mul_comm]
    rw [hR, hmul]
  by_cases hrem0 : rem = 0
  · have hacc : UnpackedFloat.accuracyOfFraction rem d = Accuracy.exact := by
      simp [UnpackedFloat.accuracyOfFraction, hrem0]
    rw [hacc]
    change (m : Rat) / (d : Rat) = (q : Rat) * rp2 T
    rw [hr, hrem0]
    simp [Rat.div_def, Rat.add_zero]
  · have hrempos : 0 < rem := Nat.pos_of_ne_zero hrem0
    have hremlt : rem < d := by
      rw [hremdef]
      exact Nat.mod_lt num hd
    have hfracpos : 0 < (rem : Rat) / (d : Rat) :=
      rat_div_pos (Rat.natCast_pos.mpr hrempos) hdRat
    have htermpos : 0 < ((rem : Rat) / (d : Rat)) * rp2 T :=
      Rat.mul_pos hfracpos (rp2_pos T)
    have hfrac_lt_one : (rem : Rat) / (d : Rat) < 1 := by
      rw [Rat.div_lt_iff hdRat]
      simpa using Rat.natCast_lt_natCast.mpr hremlt
    have hterm_lt_u : ((rem : Rat) / (d : Rat)) * rp2 T < rp2 T := by
      have := Rat.mul_lt_mul_of_pos_right hfrac_lt_one (rp2_pos T)
      simpa using this
    have hu_half : rp2 T = rp2 (T - 1) * 2 := rp2_pred T
    have hterm_eq_scaled :
        ((rem : Rat) / (d : Rat)) * rp2 T =
          (((rem : Rat) / (d : Rat)) * 2) * rp2 (T - 1) := by
      rw [hu_half]
      grind [Rat.mul_assoc, Rat.mul_comm]
    by_cases h2lt : 2 * rem < d
    · have hcmp : compare (2 * rem) d = Ordering.lt := by
        simp [compare, compareOfLessAndEq, h2lt]
      have hacc : UnpackedFloat.accuracyOfFraction rem d =
          Accuracy.inexact Ordering.lt := by
        simp [UnpackedFloat.accuracyOfFraction, hrem0, hcmp]
      rw [hacc]
      change (q : Rat) * rp2 T < (m : Rat) / (d : Rat) ∧
        (m : Rat) / (d : Rat) < (q : Rat) * rp2 T + rp2 (T - 1)
      constructor
      · rw [hr]
        exact rat_lt_add_of_pos htermpos
      · rw [hr]
        apply (Rat.add_lt_add_left (c := (q : Rat) * rp2 T)).mpr
        have hfrac_lt_half : (rem : Rat) / (d : Rat) < (1 : Rat) / 2 := by
          rw [rat_div_lt_div_iff hdRat (by decide : (0 : Rat) < 2)]
          have h0 := Rat.natCast_lt_natCast.mpr h2lt
          rw [Rat.natCast_mul] at h0
          rw [Rat.mul_comm ((2 : Nat) : Rat) ((rem : Nat) : Rat), rat_natCast_two] at h0
          simpa [Rat.one_mul] using h0
        have h2frac : ((rem : Rat) / (d : Rat)) * 2 < 1 := by
          have h := Rat.mul_lt_mul_of_pos_right hfrac_lt_half
            (by decide : (0 : Rat) < 2)
          have hdiv2 : ((1 : Rat) / 2) * 2 = 1 :=
            Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)
          rwa [hdiv2] at h
        have hterm_lt_half : ((rem : Rat) / (d : Rat)) * rp2 T < rp2 (T - 1) := by
          rw [hterm_eq_scaled]
          have h := Rat.mul_lt_mul_of_pos_right h2frac (rp2_pos (T - 1))
          simpa using h
        exact hterm_lt_half
    · by_cases h2eq : 2 * rem = d
      · have hcmp : compare (2 * rem) d = Ordering.eq := by
          simp [compare, compareOfLessAndEq, h2lt, h2eq]
        have hacc : UnpackedFloat.accuracyOfFraction rem d =
            Accuracy.inexact Ordering.eq := by
          simp [UnpackedFloat.accuracyOfFraction, hrem0, hcmp]
        rw [hacc]
        change (m : Rat) / (d : Rat) = (q : Rat) * rp2 T + rp2 (T - 1)
        have hfrac_eq_half : (rem : Rat) / (d : Rat) = (1 : Rat) / 2 := by
          rw [rat_div_eq_div_iff hdRat (by decide : (0 : Rat) < 2)]
          have h0 := congrArg (fun n : Nat => (n : Rat)) h2eq
          rw [Rat.natCast_mul] at h0
          rw [Rat.mul_comm ((2 : Nat) : Rat) ((rem : Nat) : Rat), rat_natCast_two] at h0
          simpa [Rat.one_mul] using h0
        have hterm_eq : ((rem : Rat) / (d : Rat)) * rp2 T = rp2 (T - 1) := by
          rw [hterm_eq_scaled, hfrac_eq_half]
          have h2frac : ((1 : Rat) / 2) * 2 = 1 :=
            Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)
          rw [h2frac, Rat.one_mul]
        rw [hr, hterm_eq]
      · have h2gt : d < 2 * rem := by omega
        have hcmp : compare (2 * rem) d = Ordering.gt := by
          simp [compare, compareOfLessAndEq, h2lt, h2eq]
        have hacc : UnpackedFloat.accuracyOfFraction rem d =
            Accuracy.inexact Ordering.gt := by
          simp [UnpackedFloat.accuracyOfFraction, hrem0, hcmp]
        rw [hacc]
        change (q : Rat) * rp2 T + rp2 (T - 1) < (m : Rat) / (d : Rat) ∧
          (m : Rat) / (d : Rat) < (q : Rat) * rp2 T + rp2 T
        constructor
        · rw [hr]
          apply (Rat.add_lt_add_left (c := (q : Rat) * rp2 T)).mpr
          have hfrac_gt_half : (1 : Rat) / 2 < (rem : Rat) / (d : Rat) := by
            rw [rat_div_lt_div_iff (by decide : (0 : Rat) < 2) hdRat]
            have h0 := Rat.natCast_lt_natCast.mpr h2gt
            rw [Rat.natCast_mul] at h0
            rw [Rat.mul_comm ((2 : Nat) : Rat) ((rem : Nat) : Rat), rat_natCast_two] at h0
            simpa [Rat.one_mul] using h0
          have h2frac : 1 < ((rem : Rat) / (d : Rat)) * 2 := by
            have h := Rat.mul_lt_mul_of_pos_right hfrac_gt_half
              (by decide : (0 : Rat) < 2)
            have hdiv2 : ((1 : Rat) / 2) * 2 = 1 :=
              Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)
            rwa [hdiv2] at h
          have hterm_gt_half : rp2 (T - 1) < ((rem : Rat) / (d : Rat)) * rp2 T := by
            rw [hterm_eq_scaled]
            have h := Rat.mul_lt_mul_of_pos_right h2frac (rp2_pos (T - 1))
            simpa using h
          exact hterm_gt_half
        · rw [hr]
          apply (Rat.add_lt_add_left (c := (q : Rat) * rp2 T)).mpr
          exact hterm_lt_u

private theorem divCore_target_le {m d : Nat} (hm : 0 < m) (hd : 0 < d) :
    (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1 ≤
      Format.targetExponent Format.binary64
        (Float.Model.totalExponent
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) := by
  unfold UnpackedFloat.divCore
  dsimp only
  let T : Int := min (0 - 0) (Format.targetExponent Format.binary64
    (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0))
  have hTdef : T = min (0 - 0) (Format.targetExponent Format.binary64
    (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0)) := rfl
  let shift : Nat := (0 - 0 - T).toNat
  have hshiftdef : shift = (0 - 0 - T).toNat := rfl
  let num : Nat := m <<< shift
  have hnumdef : num = m <<< shift := rfl
  let q : Nat := num / d
  have hqdef : q = num / d := rfl
  change T ≤ Format.targetExponent Format.binary64
    (Float.Model.totalExponent q T)
  have hTle0 : T ≤ 0 := by
    rw [hTdef]
    exact Int.min_le_left _ _
  have hTlow : (-1074 : Int) ≤ T := by
    rw [hTdef]
    exact Int.le_min.mpr ⟨by omega, targetExponent_any_low _⟩
  have hshiftInt : (shift : Int) = -T := by
    rw [hshiftdef]
    have harg : (0 : Int) - 0 - T = -T := by omega
    have hnon : 0 ≤ -T := by
      have hneg := Int.neg_le_neg hTle0
      simpa using hneg
    rw [harg]
    exact Int.toNat_of_nonneg hnon
  by_cases hTmin : T = -1074
  · rw [hTmin]
    exact targetExponent_any_low _
  · have hTgt : T > -1074 := by omega
    have hdiff : Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0 =
        (m.log2 : Int) - (d.log2 : Int) := by
      unfold Float.Model.totalExponent
      omega
    have hAinfo : (Format.targetExponent Format.binary64
          (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0) = -1074 ∧
          (m.log2 : Int) - (d.log2 : Int) - ((53 : Nat) : Int) ≤ -1074) ∨
        (Format.targetExponent Format.binary64
          (Float.Model.totalExponent m 0 - Float.Model.totalExponent d 0) =
            (m.log2 : Int) - (d.log2 : Int) - ((53 : Nat) : Int) ∧
          -1074 ≤ (m.log2 : Int) - (d.log2 : Int) - ((53 : Nat) : Int)) := by
      rw [targetExponent_def_max]
      rw [hdiff]
      by_cases hle : ((m.log2 : Int) - (d.log2 : Int)) - ((53 : Nat) : Int) ≤ -1074
      · left
        rw [int_max_eq_right hle]
        exact ⟨rfl, hle⟩
      · right
        rw [int_max_eq_left hle]
        exact ⟨rfl, by omega⟩
    have hTval : T = min 0 ((m.log2 : Int) - (d.log2 : Int) - ((53 : Nat) : Int)) := by
      rw [hTdef]
      rw [show (0 : Int) - 0 = 0 by omega]
      rcases hAinfo with ⟨h, hle⟩ | ⟨h, hge⟩
      · exfalso
        have hTmin : T = -1074 := by
          rw [hTdef, h]
          exact Int.min_eq_right (by omega)
        omega
      · rw [h]
    by_cases hdiff53 : ((53 : Nat) : Int) ≤ (m.log2 : Int) - (d.log2 : Int)
    · have hT0 : T = 0 := by
        rw [hTval]
        exact Int.min_eq_left (by omega)
      have hexp : d.log2 + 53 ≤ m.log2 + shift := by
        rw [hT0] at hshiftInt
        have hsh0 : shift = 0 := by omega
        omega
      have hlow : 2^52 * d ≤ m * 2^shift := by
        have hmge : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
        have hdlt : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self (n := d)
        have h1 : 2^52 * d ≤ 2^52 * 2 ^ (d.log2 + 1) :=
          Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hdlt (Nat.two_pow_pos 52))
        have h2 : 2^52 * 2 ^ (d.log2 + 1) = 2 ^ (d.log2 + 53) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have h3 : 2 ^ (d.log2 + 53) ≤ 2 ^ (m.log2 + shift) :=
          Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) hexp
        have h4 : 2 ^ (m.log2 + shift) ≤ m * 2^shift := by
          rw [Nat.pow_add]
          exact Nat.mul_le_mul_right _ hmge
        rw [h2] at h1
        exact Nat.le_trans h1 (Nat.le_trans h3 h4)
      have hqge : 2^52 ≤ q := by
        rw [hqdef]
        apply (Nat.le_div_iff_mul_le hd).mpr
        have hnum_eq : num = m * 2^shift := by
          rw [hnumdef, Nat.shiftLeft_eq]
        rw [hnum_eq]
        exact hlow
      have hqlog : 52 ≤ q.log2 :=
        (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hqge))).mpr hqge
      rw [targetExponent_def_max]
      unfold Float.Model.totalExponent
      have hqlogI : (52 : Int) ≤ (q.log2 : Int) := Int.ofNat_le.mpr hqlog
      by_cases hle : ((q.log2 : Int) + 1 + T - ((53 : Nat) : Int)) ≤ -1074
      · rw [int_max_eq_right hle]
        omega
      · rw [int_max_eq_left hle]
        omega
    · have hTval2 : T = (m.log2 : Int) - (d.log2 : Int) - ((53 : Nat) : Int) := by
        rw [hTval]
        exact Int.min_eq_right (by omega)
      have hexp : d.log2 + 53 ≤ m.log2 + shift := by
        omega
      have hlow : 2^52 * d ≤ m * 2^shift := by
        have hmge : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
        have hdlt : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self (n := d)
        have h1 : 2^52 * d ≤ 2^52 * 2 ^ (d.log2 + 1) :=
          Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hdlt (Nat.two_pow_pos 52))
        have h2 : 2^52 * 2 ^ (d.log2 + 1) = 2 ^ (d.log2 + 53) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have h3 : 2 ^ (d.log2 + 53) ≤ 2 ^ (m.log2 + shift) :=
          Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) hexp
        have h4 : 2 ^ (m.log2 + shift) ≤ m * 2^shift := by
          rw [Nat.pow_add]
          exact Nat.mul_le_mul_right _ hmge
        rw [h2] at h1
        exact Nat.le_trans h1 (Nat.le_trans h3 h4)
      have hqge : 2^52 ≤ q := by
        rw [hqdef]
        apply (Nat.le_div_iff_mul_le hd).mpr
        have hnum_eq : num = m * 2^shift := by
          rw [hnumdef, Nat.shiftLeft_eq]
        rw [hnum_eq]
        exact hlow
      have hqlog : 52 ≤ q.log2 :=
        (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hqge))).mpr hqge
      rw [targetExponent_def_max]
      unfold Float.Model.totalExponent
      have hqlogI : (52 : Int) ≤ (q.log2 : Int) := Int.ofNat_le.mpr hqlog
      by_cases hle : ((q.log2 : Int) + 1 + T - ((53 : Nat) : Int)) ≤ -1074
      · rw [int_max_eq_right hle]
        omega
      · rw [int_max_eq_left hle]
        omega

theorem pack_inj_of_canonical {u v : Float.Model.UnpackedFloat}
    (hu : CanonicalBinary64 u) (hv : CanonicalBinary64 v)
    (h : Float.Model.pack u = Float.Model.pack v) : u = v := by
  have hun := congrArg Float.Model.unpack h
  rw [model_unpack_pack_apply u, model_unpack_pack_apply v,
    unpack_pack_of_canonical hu, unpack_pack_of_canonical hv] at hun
  exact hun

private theorem canonical_nonneg_value_nonneg {v : UnpackedFloat}
    (hvc : CanonicalBinary64 v) (hvf : v.isFinite = true)
    (hvn : unpackedNonneg v) : 0 ≤ unpackedRat v := by
  rcases canonical_nonneg_cases hvc hvf hvn with h0 | ⟨n, e, hn, hv, _⟩
  · rw [h0]
    simp [unpackedRat]
  · rw [hv]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rp2_pos e))

private theorem canonical_finite_positive_ge_minSubnormal {n : Nat} {e : Int}
    (hn : 0 < n)
    (hshape : ((n.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (n.log2 < 52 ∧ e = -1074))) :
    rp2 (-1074) ≤ (n : Rat) * rp2 e := by
  have he : (-1074 : Int) ≤ e := by
    rcases hshape with h | h
    · exact h.2.1
    · rw [h.2]; decide
  have hnge : (1 : Rat) ≤ (n : Rat) := by
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
    rw [← rat_natCast_one]
    exact Rat.natCast_le_natCast.mpr hn1
  have h1 : (1 : Rat) * rp2 (-1074) ≤ (n : Rat) * rp2 (-1074) :=
    Rat.mul_le_mul_of_nonneg_right hnge (Rat.le_of_lt (rp2_pos (-1074)))
  have h2 : (n : Rat) * rp2 (-1074) ≤ (n : Rat) * rp2 e :=
    Rat.mul_le_mul_of_nonneg_left (rp2_le_of_le he) Rat.natCast_nonneg
  simpa using Rat.le_trans h1 h2

private theorem canonical_grid0_fixed :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent 0 (-1074)) = -1074 := by
  rw [targetExponent_def_max]
  unfold Float.Model.totalExponent
  simp only [Nat.log2_zero, Int.cast_ofNat_Int]
  have hle : (0 : Int) + 1 + (-1074) - 53 ≤ -1074 := by omega
  rw [int_max_eq_right hle]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem nearestEven_zero_of_lt_minSubnormal {r : Rat}
    (hrpos : 0 < r) (hrtiny : r < rp2 (-1075)) :
    NearestEvenRat r (.zero .positive) := by
  have hminpos : rp2 (-1074) = rp2 (-1075) * 2 := rp2_pred (-1074)
  have hminpos_gt : rp2 (-1074) = rp2 (-1075) + rp2 (-1075) := by
    rw [hminpos]
    exact (rat_add_self_eq_mul_two (rp2 (-1075))).symm
  refine ⟨?_, rfl, trivial, ?_, ?_⟩
  · simp [CanonicalBinary64]
  · intro v hvc hvf hvn
    simp only [unpackedRat]
    rcases canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, e, hn, hv, hshape⟩
    · rw [hv0]
      exact Rat.le_refl
    · rw [hv]
      simp only [unpackedRat]
      have hxge : rp2 (-1074) ≤ (n : Rat) * rp2 e :=
        canonical_finite_positive_ge_minSubnormal hn hshape
      have hxgt : r < (n : Rat) * rp2 e - r := by
        grind
      have hx_gt_r : r < (n : Rat) * rp2 e := by grind
      have hdistv : (r - (n : Rat) * rp2 e).abs = (n : Rat) * rp2 e - r := by
        rw [Rat.abs_sub_comm]
        exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hx_gt_r))
      rw [rat_sub_zero r, Rat.abs_of_nonneg (Rat.le_of_lt hrpos), hdistv]
      exact Rat.le_of_lt hxgt
  · intro v hvc hvf hvn hleV
    rcases canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, e, hn, hv, hshape⟩
    · exact Or.inl hv0.symm
    · exfalso
      rw [hv] at hleV
      simp only [unpackedRat] at hleV
      have hxge : rp2 (-1074) ≤ (n : Rat) * rp2 e :=
        canonical_finite_positive_ge_minSubnormal hn hshape
      have hxgt : r < (n : Rat) * rp2 e - r := by
        grind
      have hx_gt_r : r < (n : Rat) * rp2 e := by grind
      have hdistv : (r - (n : Rat) * rp2 e).abs = (n : Rat) * rp2 e - r := by
        rw [Rat.abs_sub_comm]
        exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hx_gt_r))
      rw [rat_sub_zero r, Rat.abs_of_nonneg (Rat.le_of_lt hrpos), hdistv] at hleV
      exact (Rat.not_le.mpr hxgt) hleV

private theorem targetExponent_le_971_of_accRep {q0 : Nat} {E0 : Int}
    {acc : Accuracy} {r : Rat}
    (hE0le : E0 ≤ 0) (hAcc : AccRep
      (ExtendedMantissa.ofMantissaAndAccuracy q0 acc) E0 r)
    (hlt : r < overflowBoundaryRat) :
    Format.targetExponent Format.binary64
      (Float.Model.totalExponent q0 E0) ≤ 971 := by
  have hge := accRep_ge hAcc
  rw [ofMantissaAndAccuracy_mantissa] at hge
  by_cases hq0 : q0 = 0
  · rw [hq0, targetExponent_def_max]
    unfold Float.Model.totalExponent
    simp only [Nat.log2_zero, Int.cast_ofNat_Int]
    by_cases hle : (0 : Int) + 1 + E0 - 53 ≤ -1074
    · rw [int_max_eq_right hle]; omega
    · rw [int_max_eq_left hle]; omega
  · have hlogbound : (q0.log2 : Int) + 1 + E0 ≤ 1024 := by
      by_cases hle : (q0.log2 : Int) + 1 + E0 ≤ 1024
      · exact hle
      · exfalso
        have htot_gt : (1024 : Int) < (q0.log2 : Int) + 1 + E0 := by omega
        have hge_exp : (1024 : Int) ≤ (q0.log2 : Int) + E0 := by omega
        have hlow1 : rp2 (q0.log2 : Int) ≤ (q0 : Rat) := by
          rw [rp2_natCast_eq q0.log2]
          exact Rat.natCast_le_natCast.mpr (Nat.log2_self_le (by omega))
        have hprod_le : rp2 (q0.log2 : Int) * rp2 E0 ≤ (q0 : Rat) * rp2 E0 :=
          Rat.mul_le_mul_of_nonneg_right hlow1 (Rat.le_of_lt (rp2_pos E0))
        have hmono : rp2 (1024 : Int) ≤ rp2 ((q0.log2 : Int) + E0) :=
          rp2_le_of_le hge_exp
        have hchain : rp2 (1024 : Int) ≤ r := by
          refine Rat.le_trans hmono ?_
          rw [rp2_add]
          exact Rat.le_trans hprod_le hge
        have hrlt : r < rp2 (1024 : Int) :=
          rat_lt_of_lt_of_le hlt (Rat.le_of_lt overflowBoundaryRat_lt_rp2_1024)
        exact (Rat.not_le.mpr hrlt) hchain
    rw [targetExponent_def_max]
    unfold Float.Model.totalExponent
    by_cases hle : ((q0.log2 : Int) + 1 + E0 - ((53 : Nat) : Int) ≤ -1074)
    · rw [int_max_eq_right hle]; omega
    · rw [int_max_eq_left hle]; omega

private theorem accRep_lt_rp2_of_mantissa_zero {em : ExtendedMantissa} {E : Int} {r : Rat}
    (hAcc : AccRep em E r) (hm0 : em.mantissa = 0) : r < rp2 E := by
  cases em with
  | mk m rb sb =>
    have hm : m = 0 := hm0
    subst m
    cases rb with
    | false =>
      cases sb
      · simp [AccRep, accRepWith] at hAcc
        rw [hAcc]
        simpa using rp2_pos E
      · simp [AccRep, accRepWith] at hAcc
        have hlt : r < rp2 (E - 1) := by simpa [Rat.zero_add] using hAcc.2
        exact rat_lt_of_lt_of_le hlt
          (Rat.le_of_lt (rp2_lt_of_lt (by omega : E - 1 < E)))
    | true =>
      cases sb
      · simp [AccRep, accRepWith] at hAcc
        have hhalf_lt : rp2 (E - 1) < rp2 E := rp2_lt_of_lt (by omega)
        rw [hAcc]
        simpa [Rat.zero_add] using hhalf_lt
      · simp [AccRep, accRepWith] at hAcc
        have hlt : r < rp2 E := by simpa [Rat.zero_add] using hAcc.2
        exact hlt

private theorem roundedMantissa_eq_zero_mantissa {em : ExtendedMantissa}
    (h : em.roundedMantissa = 0) : em.mantissa = 0 := by
  cases em with
  | mk m rb sb =>
    change m = 0
    cases rb with
    | false =>
      cases sb
      · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
          Accuracy.roundToNearestEven] at h
        exact h
      · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
          Accuracy.roundToNearestEven] at h
        exact h
    | true =>
      cases sb
      · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
          Accuracy.roundToNearestEven] at h
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
          rw [hm2] at h <;> omega
      · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
          Accuracy.roundToNearestEven] at h <;> omega

private theorem accRep_lt_one_of_mantissa_zero_fixed {em : ExtendedMantissa} {T : Int} {r : Rat}
    (hfix : Format.targetExponent Format.binary64
      (Float.Model.totalExponent em.mantissa T) = T)
    (hAcc : AccRep em T r) (hm0 : em.mantissa = 0) : r < (1 : Rat) := by
  have hfix0 : Format.targetExponent Format.binary64
      (Float.Model.totalExponent 0 T) = T := by
    rw [hm0] at hfix
    exact hfix
  have hT : T = -1074 := fixed_target_zero hfix0
  have hlt := accRep_lt_rp2_of_mantissa_zero hAcc hm0
  have hle : rp2 T ≤ rp2 (0 : Int) := rp2_le_of_le (by omega)
  have h0 : rp2 (0 : Int) = (1 : Rat) := by
    unfold rp2
    exact Rat.zpow_zero (2 : Rat)
  rw [h0] at hle
  exact rat_lt_of_lt_of_le hlt hle

private theorem nat_le_pred_of_add_mod_two_lt {m : Nat}
    (h : m + m % 2 < 2^53) : m ≤ 2^53 - 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> rw [hm] at h <;> omega

private theorem accRep_lt_overflow_of_T_le_970 {em : ExtendedMantissa} {T : Int} {r : Rat}
    (hAcc : AccRep em T r) (hmlt : em.mantissa < 2^53) (hTle : T ≤ 970) :
    r < overflowBoundaryRat := by
  have hltBound : rp2 (1023 : Int) < overflowBoundaryRat :=
    rat_lt_of_lt_of_le rp2_1023_lt_maxValueRat
      (Rat.le_of_lt maxValueRat_lt_overflowBoundaryRat)
  have hpow1023 : ((2^53 : Nat) : Rat) * rp2 970 = rp2 (1023 : Int) := by
    calc ((2^53 : Nat) : Rat) * rp2 970
        = rp2 53 * rp2 970 :=
          congrArg (fun x : Rat => x * rp2 970) (rp2_natCast_eq 53).symm
      _ = rp2 (53 + 970) := (rp2_add 53 970).symm
      _ = rp2 (1023 : Int) := congrArg rp2 (by omega : (53 : Int) + 970 = 1023)
  have hmle : em.mantissa ≤ 2^53 - 1 := by omega
  have hqle : (em.mantissa : Rat) * rp2 T ≤
      ((2^53 - 1 : Nat) : Rat) * rp2 970 := by
    have h1 : (em.mantissa : Rat) ≤ ((2^53 - 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hmle
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rp2_pos T))
    have h2 : rp2 T ≤ rp2 970 := rp2_le_of_le hTle
    have hm2 : ((2^53 - 1 : Nat) : Rat) * rp2 T ≤
        ((2^53 - 1 : Nat) : Rat) * rp2 970 :=
      Rat.mul_le_mul_of_nonneg_left h2
        (Rat.natCast_nonneg : (0 : Rat) ≤ ((2^53 - 1 : Nat) : Rat))
    exact Rat.le_trans hm1 hm2
  have hm1le : em.mantissa + 1 ≤ 2^53 := by omega
  have hule : ((em.mantissa + 1 : Nat) : Rat) * rp2 T ≤ rp2 (1023 : Int) := by
    have h1 : ((em.mantissa + 1 : Nat) : Rat) ≤ ((2^53 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hm1le
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rp2_pos T))
    have h2 : rp2 T ≤ rp2 970 := rp2_le_of_le hTle
    have hm2 : ((2^53 : Nat) : Rat) * rp2 T ≤ ((2^53 : Nat) : Rat) * rp2 970 :=
      Rat.mul_le_mul_of_nonneg_left h2
        (Rat.natCast_nonneg : (0 : Rat) ≤ ((2^53 : Nat) : Rat))
    rw [hpow1023] at hm2
    exact Rat.le_trans hm1 hm2
  have hmid : ((2^53 - 1 : Nat) : Rat) * rp2 970 ≤ rp2 (1023 : Int) := by
    rw [← hpow1023]
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.sub_le (2^53) 1)) (Rat.le_of_lt (rp2_pos 970))
  cases em with
  | mk m rb sb =>
    cases rb with
    | false =>
      cases sb
      · simp [AccRep, accRepWith] at hAcc
        rw [hAcc]
        exact rat_lt_of_le_of_lt (Rat.le_trans hqle hmid) hltBound
      · simp [AccRep, accRepWith] at hAcc
        have hhalf : rp2 (T - 1) < rp2 T := rp2_lt_of_lt (by omega)
        have hrit : r < ((m + 1 : Nat) : Rat) * rp2 T := by
          rw [succ_mul_eq m (rp2 T)]
          apply rat_lt_of_lt_of_le hAcc.2
          have h2 := (Rat.add_lt_add_left (c := (m : Rat) * rp2 T)
            (a := rp2 (T - 1)) (b := rp2 T)).mpr hhalf
          exact Rat.le_of_lt h2
        exact rat_lt_of_lt_of_le hrit
          (Rat.le_trans hule (Rat.le_of_lt hltBound))
    | true =>
      cases sb
      · simp [AccRep, accRepWith] at hAcc
        have hhalf_le : rp2 (T - 1) ≤ rp2 T :=
          Rat.le_of_lt (rp2_lt_of_lt (by omega))
        have hupper : (m : Rat) * rp2 T + rp2 (T - 1) ≤
            ((m + 1 : Nat) : Rat) * rp2 T := by
          have h := (Rat.add_le_add_left (c := (m : Rat) * rp2 T)
            (a := rp2 (T - 1)) (b := rp2 T)).mpr hhalf_le
          rwa [← succ_mul_eq m (rp2 T)] at h
        rw [hAcc]
        exact rat_lt_of_le_of_lt (Rat.le_trans hupper hule) hltBound
      · simp [AccRep, accRepWith] at hAcc
        have hru : r < ((m + 1 : Nat) : Rat) * rp2 T := by
          have h := hAcc.2
          rw [succ_mul_eq m (rp2 T)]
          exact h
        exact rat_lt_of_lt_of_le hru
          (Rat.le_trans hule (Rat.le_of_lt hltBound))

private theorem accRep_lt_overflow_of_roundedMantissa_lt_top
    {em : ExtendedMantissa} {T : Int} {r : Rat}
    (hAcc : AccRep em T r) (hmlt : em.mantissa < 2^53)
    (hTle : T ≤ 971) (hMlt : em.roundedMantissa < 2^53) :
    r < overflowBoundaryRat := by
  by_cases hT970 : T ≤ 970
  · exact accRep_lt_overflow_of_T_le_970 hAcc hmlt hT970
  · have hT : T = 971 := by omega
    subst T
    have hltBound := maxValueRat_lt_overflowBoundaryRat
    cases em with
    | mk m rb sb =>
      have hmlt' : m < 2^53 := hmlt
      have hmle : m ≤ 2^53 - 1 := by omega
      have hqle : (m : Rat) * rp2 971 ≤ maxValueRat := by
        unfold maxValueRat
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr hmle) (Rat.le_of_lt (rp2_pos 971))
      cases rb with
      | false =>
        cases sb
        · simp [AccRep, accRepWith] at hAcc
          rw [hAcc]
          exact rat_lt_of_le_of_lt hqle hltBound
        · simp [AccRep, accRepWith] at hAcc
          have hrt : r < (m : Rat) * rp2 971 + rp2 970 := by
            simpa using hAcc.2
          have hle0 : (m : Rat) * rp2 971 + rp2 970 ≤
              maxValueRat + rp2 970 :=
            (Rat.add_le_add_right (c := rp2 970)).mpr hqle
          have hle1 : (m : Rat) * rp2 971 + rp2 970 ≤ overflowBoundaryRat := by
            rw [← maxValueRat_add_half_rp2]
            exact hle0
          exact rat_lt_of_lt_of_le hrt hle1
      | true =>
        cases sb
        · simp [AccRep, accRepWith] at hAcc
          have hAcc' : r = (m : Rat) * rp2 971 + rp2 970 := by
            simpa using hAcc
          have hMdef : (ExtendedMantissa.mk m true false).roundedMantissa =
              m + m % 2 := by
            simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
              Accuracy.roundToNearestEven]
          have hMlt' : m + m % 2 < 2^53 := by
            simpa [hMdef] using hMlt
          have hmle2 : m ≤ 2^53 - 2 := nat_le_pred_of_add_mod_two_lt hMlt'
          have hqle2 : (m : Rat) * rp2 971 ≤
              ((2^53 - 2 : Nat) : Rat) * rp2 971 :=
            Rat.mul_le_mul_of_nonneg_right
              (Rat.natCast_le_natCast.mpr hmle2) (Rat.le_of_lt (rp2_pos 971))
          have hrmid : (m : Rat) * rp2 971 + rp2 970 ≤
              ((2^53 - 2 : Nat) : Rat) * rp2 971 + rp2 970 :=
            (Rat.add_le_add_right (c := rp2 970)).mpr hqle2
          have hstrict :
              ((2^53 - 2 : Nat) : Rat) * rp2 971 + rp2 970 <
                overflowBoundaryRat := by
            rw [← maxValueRat_add_half_rp2]
            apply (Rat.add_lt_add_right (c := rp2 970)).mpr
            unfold maxValueRat
            apply Rat.mul_lt_mul_of_pos_right _ (rp2_pos 971)
            apply Rat.natCast_lt_natCast.mpr
            decide
          rw [hAcc']
          exact rat_lt_of_le_of_lt hrmid hstrict
        · simp [AccRep, accRepWith] at hAcc
          have hMdef : (ExtendedMantissa.mk m true true).roundedMantissa =
              m + 1 := by
            simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
              Accuracy.roundToNearestEven]
          have hMlt' : m + 1 < 2^53 := by
            simpa [hMdef] using hMlt
          have hmle1 : m + 1 ≤ 2^53 - 1 := by omega
          have hltq : r < ((m + 1 : Nat) : Rat) * rp2 971 := by
            rw [succ_mul_eq m (rp2 971)]
            exact hAcc.2
          have hqleM : ((m + 1 : Nat) : Rat) * rp2 971 ≤ maxValueRat := by
            unfold maxValueRat
            exact Rat.mul_le_mul_of_nonneg_right
              (Rat.natCast_le_natCast.mpr hmle1) (Rat.le_of_lt (rp2_pos 971))
          exact rat_lt_of_lt_of_le hltq
            (Rat.le_trans hqleM (Rat.le_of_lt hltBound))

private theorem unpacked_pack_finite_eq_packedInfinity (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hge : 972 ≤ e) :
    UnpackedFloat.pack Format.binary64 (.finite s m e hm) =
      UnpackedFloat.packedInfinity Format.binary64 s := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.mantissaBits, Format.exponentBits,
    Format.exponentBias, Format.mantissaBitsWithoutImplicit]
  have hbias : 2 ^ (11 - 1) - 1 = 1023 := by decide
  have hp2048 : 2 ^ 11 = 2048 := by decide
  simp only [hbias, hp2048]
  have hcond : 2048 ≤ (e + ↑(1023 : Nat) + ↑(52 : Nat)).toNat + 1 := by
    have hnon : 0 ≤ e + ↑(1023 : Nat) + ↑(52 : Nat) := by omega
    have hto : (((e + ↑(1023 : Nat) + ↑(52 : Nat)).toNat) : Int) =
        e + ↑(1023 : Nat) + ↑(52 : Nat) := Int.toNat_of_nonneg hnon
    have hle_int : (2048 : Int) ≤
        (((e + ↑(1023 : Nat) + ↑(52 : Nat)).toNat) : Int) + 1 := by
      rw [hto]
      omega
    exact Int.ofNat_le.mp (by simpa [Int.natCast_add] using hle_int)
  simp only [hcond, if_true] <;> rfl

private theorem model_pack_finite_eq_inf_of_exp_ge (m : Nat) (e : Int) (hm : 0 < m)
    (hge : 972 ≤ e) :
    Float.Model.pack (.finite .positive m e hm) = Float.Model.inf := by
  have hp := unpacked_pack_finite_eq_packedInfinity .positive m e hm hge
  have hun : (Float.Model.pack (.finite .positive m e hm)).unpack =
      .infinity .positive := by
    rw [model_unpack_pack_apply, hp]
    exact unpack_packedInfinity .positive
  calc Float.Model.pack (.finite .positive m e hm)
      = Float.Model.pack (Float.Model.pack (.finite .positive m e hm)).unpack :=
        (model_pack_unpack _).symm
    _ = Float.Model.pack (.infinity .positive) := by rw [hun]
    _ = Float.Model.inf := rfl

private theorem pack_roundedCanonical_top_eq_inf {T : Int} (hT : 971 ≤ T) :
    Float.Model.pack (roundedCanonical (2^53) T) = Float.Model.inf := by
  have hT' : 972 ≤ T + 1 := by omega
  have hres : roundedCanonical (2^53) T =
      .finite .positive (2^52) (T + 1) (by decide) := by
    unfold roundedCanonical
    have h0 : ¬ ((2^53 : Nat) = 0) := by decide
    have h2 : ((2^53 : Nat) = 2^53) := rfl
    simp only [dif_neg h0, dif_pos h2] <;> rfl
  rw [hres]
  exact model_pack_finite_eq_inf_of_exp_ge (2^52) (T + 1) (by decide) hT'

private theorem pack_roundedCanonical_mid_eq_inf {M : Nat} {T : Int}
    (hMpos : 0 < M) (hMlt : M < 2^53) (hT : 972 ≤ T) :
    Float.Model.pack (roundedCanonical M T) = Float.Model.inf := by
  have hres : roundedCanonical M T = .finite .positive M T hMpos := by
    unfold roundedCanonical
    have h0 : ¬ (M = 0) := by omega
    have h2 : ¬ (M = 2^53) := by omega
    simp only [dif_neg h0, dif_neg h2] <;> rfl
  rw [hres]
  exact model_pack_finite_eq_inf_of_exp_ge M T hMpos hT

private theorem roundWithAccuracy_pack_eq_inf_of_ge_overflow
    (q0 : Nat) (E0 : Int) (acc : Accuracy) (r : Rat)
    (hAcc : AccRep (ExtendedMantissa.ofMantissaAndAccuracy q0 acc) E0 r)
    (hup : E0 ≤ Format.targetExponent Format.binary64
      (Float.Model.totalExponent q0 E0))
    (hge : overflowBoundaryRat ≤ r) :
    Float.Model.pack
      (UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc)
      = Float.Model.inf := by
  let T : Int := Format.targetExponent Format.binary64
    (Float.Model.totalExponent q0 E0)
  let em1 : ExtendedMantissa :=
    (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 E0 acc).1
  let M : Nat := em1.roundedMantissa
  have htargetAcc := shiftToTargetExponent_accRep q0 E0 acc r hAcc hup
  have hAcc1 : AccRep em1 T r := htargetAcc.1
  have hmant : em1.mantissa = q0 / 2 ^ ((T - E0).toNat) :=
    shiftToTargetExponent_mantissa_eq q0 E0 acc
  have hsf := shifted_target_facts q0 E0 T rfl hup
  have hm1lt : em1.mantissa < 2^53 := by
    rw [hmant]
    exact hsf.1
  have hfix1 : Format.targetExponent Format.binary64
      (Float.Model.totalExponent em1.mantissa T) = T := by
    rw [hmant]
    exact hsf.2
  have hMcases : M = em1.mantissa ∨ M = em1.mantissa + 1 :=
    roundedMantissa_eq_self_or_succ em1
  have hMle : M ≤ 2^53 := by
    rcases hMcases with hMcase | hMcase <;> omega
  have hres : UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc
      = roundedCanonical M T :=
    roundWithAccuracy_eq_roundedCanonical q0 E0 acc r hAcc hup
  rw [hres]
  by_cases hM0 : M = 0
  · exfalso
    have hm0' : em1.mantissa = 0 :=
      roundedMantissa_eq_zero_mantissa (by
        change M = 0
        exact hM0)
    have hlt1 := accRep_lt_one_of_mantissa_zero_fixed hfix1 hAcc1 hm0'
    have hboundary_lt_one : overflowBoundaryRat < (1 : Rat) :=
      rat_lt_of_le_of_lt hge hlt1
    have hltlt : overflowBoundaryRat < overflowBoundaryRat :=
      rat_lt_of_le_of_lt (Rat.le_of_lt hboundary_lt_one)
        overflowBoundaryRat_gt_one
    exact Rat.lt_irrefl hltlt
  · by_cases hMtop : M = 2^53
    · have hTge : 971 ≤ T := by
        by_cases hTge' : 971 ≤ T
        · exact hTge'
        · exfalso
          have hTle : T ≤ 970 := by omega
          have hlt := accRep_lt_overflow_of_T_le_970 hAcc1 hm1lt hTle
          exact (Rat.not_le.mpr hlt) hge
      rw [hMtop]
      exact pack_roundedCanonical_top_eq_inf hTge
    · have hMlt : M < 2^53 := by omega
      have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      have hMlt' : em1.roundedMantissa < 2^53 := by
        change M < 2^53
        exact hMlt
      have hTge : 972 ≤ T := by
        by_cases hTge' : 972 ≤ T
        · exact hTge'
        · exfalso
          have hTle : T ≤ 971 := by omega
          have hlt := accRep_lt_overflow_of_roundedMantissa_lt_top
            hAcc1 hm1lt hTle hMlt'
          exact (Rat.not_le.mpr hlt) hge
      exact pack_roundedCanonical_mid_eq_inf hMpos hMlt hTge

private theorem exactDecimalValue_lt_rp2_neg1075_of_guard
    (m : Nat) (e : Int)
    (hg2 : e < -((2048 : Int) + (m.log2 : Int))) :
    exactRatToRat (exactDecimalValue m e) < rp2 (-1075) := by
  have hrRat : exactRatToRat (exactDecimalValue m e) =
      (m : Rat) * (10 : Rat) ^ e := exactDecimalValue_toRat m e
  have hmL0 : (0 : Int) ≤ (m.log2 : Int) := Int.natCast_nonneg _
  have he_lt0 : e < 0 := by omega
  let k : Nat := (-e).toNat
  have hkInt : (k : Int) = -e := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have hk_ge_int : ((m.log2 : Nat) : Int) + 2049 ≤ (k : Int) := by
    omega
  have hk_ge : m.log2 + 2049 ≤ k := by
    exact Int.ofNat_le.mp (by simpa [Int.natCast_add] using hk_ge_int)
  have hNatIneq : m * 2^1075 < 10^k := by
    have hm_lt : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self (n := m)
    have h1 : m * 2^1075 < 2 ^ (m.log2 + 1) * 2^1075 :=
      Nat.mul_lt_mul_of_pos_right hm_lt (Nat.two_pow_pos 1075)
    have h2 : 2 ^ (m.log2 + 1) * 2^1075 = 2 ^ (m.log2 + 1076) := by
      rw [← Nat.pow_add]
    have h3 : 2 ^ (m.log2 + 1076) < 2 ^ (m.log2 + 2049) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have h4 : 2 ^ (m.log2 + 2049) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) hk_ge
    have h5 : 2 ^ k ≤ 10 ^ k :=
      Nat.pow_le_pow_left (by decide : 2 ≤ 10) k
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1
      (Nat.le_trans (Nat.le_of_lt h3) (Nat.le_trans h4 h5))
  have hek : e = -((k : Nat) : Int) := by omega
  have hrdiv : exactRatToRat (exactDecimalValue m e) =
      (m : Rat) / ((10 ^ k : Nat) : Rat) := by
    rw [hrRat, hek, Rat.zpow_neg, Rat.zpow_natCast, rat_pow_ten_nat k, Rat.div_def] <;> rfl
  have hrp : rp2 (-1075) = (1 : Rat) / ((2 ^ 1075 : Nat) : Rat) := by
    unfold rp2
    rw [show (-1075 : Int) = -((1075 : Nat) : Int) by omega,
      Rat.zpow_neg, Rat.zpow_natCast, rat_pow_two_nat 1075, Rat.div_def, Rat.one_mul] <;> rfl
  rw [hrdiv, hrp]
  apply (rat_div_lt_div_iff
    (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 10)))
    (Rat.natCast_pos.mpr (Nat.two_pow_pos 1075))).mpr
  have h := Rat.natCast_lt_natCast.mpr hNatIneq
  rw [Rat.natCast_mul] at h
  simpa [Rat.one_mul] using h

theorem floatModelOfScientificInterval_lt_overflowBoundary
    (m : Nat) (e : Int) (hm : 0 < m)
    (hlt : exactRatLt (exactDecimalValue m e) overflowBoundary) :
    ∀ u : Float.Model.UnpackedFloat,
      Zjson.Python.FloatGlue.CanonicalBinary64 u → u.isFinite = true →
      (Float.Model.pack u = Float.Model.ofScientific m e ↔
        NearestEvenBinary64 (exactDecimalValue m e) u) := by
  intro u hcan hfin
  have hm0 : ¬ (m = 0) := by omega
  have hltRat : exactRatToRat (exactDecimalValue m e) < overflowBoundaryRat := by
    have h := (exactRatLt_iff_toRat_lt (exactDecimalValue_den_pos m e)
      (exactBinaryScaled_den_pos (Int.ofNat (2^55 - 2)) 969)).mp hlt
    rwa [overflowBoundary_scaled_toRat] at h
  have hrRat : exactRatToRat (exactDecimalValue m e) =
      (m : Rat) * (10 : Rat) ^ e := exactDecimalValue_toRat m e
  have hrpos : 0 < exactRatToRat (exactDecimalValue m e) := by
    rw [hrRat]
    exact Rat.mul_pos (Rat.natCast_pos.mpr hm)
      (Rat.zpow_pos (by decide : (0 : Rat) < 10) (n := e))
  let u0 : UnpackedFloat := UnpackedFloat.ofScientific Format.binary64 m e
  have hpowExp : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by decide
  have hg1false : ¬ (e > (2 : Int) ^ Format.binary64.exponentBits) := by
    intro hg1
    have hg1' : e > 2048 := by rwa [hpowExp] at hg1
    have henonneg : 0 ≤ e := by omega
    have hetoNat : (e.toNat : Int) = e := Int.toNat_of_nonneg henonneg
    have h10pow : (10 : Rat) ^ e = ((10 ^ e.toNat : Nat) : Rat) := by
      calc (10 : Rat) ^ e
          = (10 : Rat) ^ ((e.toNat : Nat) : Int) := by
              congr 1
              exact hetoNat.symm
        _ = (10 : Rat) ^ e.toNat := Rat.zpow_natCast (10 : Rat) e.toNat
        _ = ((10 ^ e.toNat : Nat) : Rat) :=
              rat_pow_ten_nat e.toNat
    have h10ge2 : rp2 (e.toNat : Int) ≤ (10 : Rat) ^ e := by
      rw [h10pow, rp2_natCast_eq e.toNat]
      apply Rat.natCast_le_natCast.mpr
      exact Nat.pow_le_pow_left (by decide : 2 ≤ 10) e.toNat
    have hm1 : (1 : Rat) ≤ (m : Rat) := by
      have hn1 : 1 ≤ m := Nat.succ_le_of_lt hm
      rw [← rat_natCast_one]
      exact Rat.natCast_le_natCast.mpr hn1
    have hpos10 : 0 < (10 : Rat) ^ e :=
      Rat.zpow_pos (by decide : (0 : Rat) < 10) (n := e)
    have hmul : (1 : Rat) * (10 : Rat) ^ e ≤ (m : Rat) * (10 : Rat) ^ e :=
      Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt hpos10)
    have hlow : rp2 (e.toNat : Int) ≤ exactRatToRat (exactDecimalValue m e) := by
      rw [hrRat]
      exact Rat.le_trans h10ge2 (by simpa using hmul)
    have hgt2 : overflowBoundaryRat < rp2 (e.toNat : Int) :=
      rat_lt_of_lt_of_le overflowBoundaryRat_lt_rp2_1024
        (rp2_le_of_le (by omega : (1024 : Int) ≤ (e.toNat : Int)))
    have hgt : overflowBoundaryRat < exactRatToRat (exactDecimalValue m e) :=
      rat_lt_of_lt_of_le hgt2 hlow
    exact (Rat.not_le.mpr hgt) (Rat.le_of_lt hltRat)
  have hNE0 : NearestEvenRat (exactRatToRat (exactDecimalValue m e)) u0 := by
    by_cases hg2 : e < -((2 : Int) ^ Format.binary64.exponentBits +
        (m.log2 : Int))
    · -- zero guard
      have hu0 : u0 = .zero .positive := by
        unfold u0 UnpackedFloat.ofScientific
        rw [dif_neg hm0, if_neg hg1false, if_pos hg2]
      have hg2' : e < -((2048 : Int) + (m.log2 : Int)) := by
        rwa [hpowExp] at hg2
      have hltMin := exactDecimalValue_lt_rp2_neg1075_of_guard m e hg2'
      have hzero := nearestEven_zero_of_lt_minSubnormal hrpos hltMin
      rw [hu0]
      exact hzero
    · by_cases hge : 0 ≤ e
      · -- mul branch
        have hetoNat : (e.toNat : Int) = e := Int.toNat_of_nonneg hge
        let q0 : Nat := (m <<< 53) * (10 ^ e.toNat)
        have hu0 : u0 = UnpackedFloat.roundWithAccuracy Format.binary64 .positive
            q0 (-53) Accuracy.exact := by
          unfold u0 UnpackedFloat.ofScientific UnpackedFloat.mul
          rw [dif_neg hm0, if_neg hg1false, if_neg hg2, if_pos hge]
          simp only [Format.binary64, Format.mantissaBits,
            Format.mantissaBitsWithoutImplicit, Int.add_zero]
          change UnpackedFloat.roundWithAccuracy Format.binary64
            (.positive * .positive) ((m <<< 53) * 10 ^ e.toNat)
            (-53) Accuracy.exact =
            UnpackedFloat.roundWithAccuracy Format.binary64
              .positive q0 (-53) Accuracy.exact
          rfl
        have hq0_pos : 0 < q0 := by
          dsimp [q0]
          apply Nat.mul_pos
          · exact Nat.shiftLeft_pos_iff.mpr hm
          · exact Nat.pow_pos (by decide : 0 < 10)
        have hq0_eq : q0 = (m * 10 ^ e.toNat) * 2^53 := by
          dsimp [q0]
          rw [Nat.shiftLeft_eq]
          rw [Nat.mul_assoc, Nat.mul_comm (2^53) (10 ^ e.toNat), ← Nat.mul_assoc]
        have hlogq0 : q0.log2 = (m * 10 ^ e.toNat).log2 + 53 := by
          rw [hq0_eq]
          exact Zjson.Python.FloatGlue.log2_mul_two_pow
            (Nat.mul_ne_zero (Nat.ne_of_gt hm)
              (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10))))
        have h2pow53 : ((2^53 : Nat) : Rat) * rp2 (-53) = 1 := by
          have h53 : ((2^53 : Nat) : Rat) = rp2 (53 : Int) :=
            (rp2_natCast_eq 53).symm
          rw [h53, ← rp2_add]
          have hzero : (53 : Int) + (-53) = 0 := by omega
          rw [hzero]
          unfold rp2
          rw [Rat.zpow_zero]
        have hq0val : ((q0 : Nat) : Rat) * rp2 (-53) =
            (m : Rat) * (10 : Rat) ^ e := by
          have h10pow : (10 : Rat) ^ e = ((10 ^ e.toNat : Nat) : Rat) := by
            calc (10 : Rat) ^ e
                = (10 : Rat) ^ ((e.toNat : Nat) : Int) := by
                    congr 1
                    exact hetoNat.symm
              _ = (10 : Rat) ^ e.toNat := Rat.zpow_natCast (10 : Rat) e.toNat
              _ = ((10 ^ e.toNat : Nat) : Rat) :=
                    rat_pow_ten_nat e.toNat
          have hq0cast : (q0 : Rat) = ((m <<< 53 : Nat) : Rat) *
              ((10 ^ e.toNat : Nat) : Rat) := by
            dsimp [q0]
            rw [Rat.natCast_mul]
          have hshiftRat : ((m <<< 53 : Nat) : Rat) =
              (m : Rat) * ((2^53 : Nat) : Rat) := by
            rw [Nat.shiftLeft_eq, Rat.natCast_mul]
          rw [h10pow, hq0cast, hshiftRat]
          have hrearr : ((m : Rat) * ((2^53 : Nat) : Rat) *
              ((10 ^ e.toNat : Nat) : Rat)) * rp2 (-53) =
              (m : Rat) * ((10 ^ e.toNat : Nat) : Rat) *
                (((2^53 : Nat) : Rat) * rp2 (-53)) := by
            grind
          rw [hrearr, h2pow53, Rat.mul_one]
        have hAccMul : AccRep
            (ExtendedMantissa.ofMantissaAndAccuracy q0 Accuracy.exact)
            (-53) (exactRatToRat (exactDecimalValue m e)) := by
          change exactRatToRat (exactDecimalValue m e) =
            (q0 : Rat) * rp2 (-53)
          rw [hrRat, hq0val]
        have hupMul : (-53 : Int) ≤ Format.targetExponent Format.binary64
            (Float.Model.totalExponent q0 (-53)) := by
          rw [targetExponent_def_max]
          unfold Float.Model.totalExponent
          rw [hlogq0, Int.natCast_add]
          simp only [Int.cast_ofNat_Int]
          have hlogI : (0 : Int) ≤ ((m * 10 ^ e.toNat).log2 : Int) :=
            Int.natCast_nonneg _
          have harg : (-53 : Int) ≤
              ((m * 10 ^ e.toNat).log2 : Int) + 53 + 1 + (-53) - 53 := by omega
          exact Int.le_trans harg (Int.le_max_left _ _)
        have hTlowMul : (-1074 : Int) ≤ Format.targetExponent
            Format.binary64 (Float.Model.totalExponent q0 (-53)) :=
          targetExponent_low q0 (-53)
        have hTleMul : Format.targetExponent Format.binary64
            (Float.Model.totalExponent q0 (-53)) ≤ 971 :=
          targetExponent_le_971_of_accRep (by omega) hAccMul hltRat
        have hAcc1 : AccRep
            (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 (-53)
              Accuracy.exact).1
            (Format.targetExponent Format.binary64
              (Float.Model.totalExponent q0 (-53)))
            (exactRatToRat (exactDecimalValue m e)) :=
          (shiftToTargetExponent_accRep q0 (-53) Accuracy.exact
            (exactRatToRat (exactDecimalValue m e)) hAccMul hupMul).1
        have hmant := shiftToTargetExponent_mantissa_eq q0 (-53) Accuracy.exact
        have hsf := shifted_target_facts q0 (-53)
          (Format.targetExponent Format.binary64
            (Float.Model.totalExponent q0 (-53))) rfl hupMul
        have hm1lt : (UnpackedFloat.shiftToTargetExponent Format.binary64
            q0 (-53) Accuracy.exact).1.mantissa < 2^53 := by
          rw [hmant]
          exact hsf.1
        have hfix1 : Format.targetExponent Format.binary64
            (Float.Model.totalExponent
              (UnpackedFloat.shiftToTargetExponent Format.binary64 q0 (-53)
                Accuracy.exact).1.mantissa
              (Format.targetExponent Format.binary64
                (Float.Model.totalExponent q0 (-53)))) =
            Format.targetExponent Format.binary64
              (Float.Model.totalExponent q0 (-53)) := by
          rw [hmant]
          exact hsf.2
        have hNEgrid := roundedCanonical_nearestEven hTlowMul hTleMul hm1lt
          hfix1 hAcc1 hltRat
        have hres : u0 = roundedCanonical
            ((UnpackedFloat.shiftToTargetExponent Format.binary64 q0 (-53)
              Accuracy.exact).1.roundedMantissa)
            (Format.targetExponent Format.binary64
              (Float.Model.totalExponent q0 (-53))) := by
          rw [hu0]
          exact roundWithAccuracy_eq_roundedCanonical q0 (-53) Accuracy.exact
            (exactRatToRat (exactDecimalValue m e)) hAccMul hupMul
        rw [hres]
        exact hNEgrid
      · -- div branch
        have he_lt0 : e < 0 := by omega
        let k : Nat := (-e).toNat
        have hkInt : (k : Int) = -e := by
          dsimp [k]
          exact Int.toNat_of_nonneg (by omega)
        let d : Nat := 10 ^ k
        have hd : 0 < d := by
          dsimp [d]
          exact Nat.pow_pos (by decide : 0 < 10)
        have hu0 : u0 = UnpackedFloat.roundWithAccuracy Format.binary64 .positive
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2 := by
          unfold u0 UnpackedFloat.ofScientific UnpackedFloat.div
          rw [dif_neg hm0, if_neg hg1false, if_neg hg2, if_neg hge]
          change UnpackedFloat.roundWithAccuracy Format.binary64
            (.positive / .positive)
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2 =
            UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
          rfl
        have hrd : (m : Rat) / (d : Rat) = (m : Rat) * (10 : Rat) ^ e := by
          have h10pow : (10 : Rat) ^ e = ((d : Nat) : Rat)⁻¹ := by
            have hek : e = -((k : Nat) : Int) := by omega
            calc (10 : Rat) ^ e
                = (10 : Rat) ^ (-((k : Nat) : Int)) := by rw [hek]
              _ = ((10 : Rat) ^ k)⁻¹ := by rw [Rat.zpow_neg, Rat.zpow_natCast]
              _ = (((10 ^ k : Nat) : Rat))⁻¹ := by
                    exact congrArg (fun x : Rat => x⁻¹) (rat_pow_ten_nat k)
              _ = ((d : Nat) : Rat)⁻¹ := rfl
          rw [h10pow, Rat.div_def] <;> rfl
        have hE0le : (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1 ≤ 0 := by
          unfold UnpackedFloat.divCore
          dsimp only
          exact Int.min_le_left _ _
        have hAccDiv0 := divCore_AccRep (m := m) (d := d) hm hd
        have hAccDiv : AccRep
            (ExtendedMantissa.ofMantissaAndAccuracy
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2)
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (exactRatToRat (exactDecimalValue m e)) := by
          rw [hrRat, ← hrd]
          exact hAccDiv0
        have hupDiv : (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1 ≤
            Format.targetExponent Format.binary64
              (Float.Model.totalExponent
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) :=
          divCore_target_le (m := m) (d := d) hm hd
        have hTlowDiv : (-1074 : Int) ≤ Format.targetExponent Format.binary64
            (Float.Model.totalExponent
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) :=
          targetExponent_low _ _
        have hTleDiv : Format.targetExponent Format.binary64
            (Float.Model.totalExponent
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) ≤ 971 :=
          targetExponent_le_971_of_accRep hE0le hAccDiv hltRat
        have hAcc1 : AccRep
            (UnpackedFloat.shiftToTargetExponent Format.binary64
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2).1
            (Format.targetExponent Format.binary64
              (Float.Model.totalExponent
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1))
            (exactRatToRat (exactDecimalValue m e)) :=
          (shiftToTargetExponent_accRep
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
            (exactRatToRat (exactDecimalValue m e)) hAccDiv hupDiv).1
        have hmant := shiftToTargetExponent_mantissa_eq
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
        have hsf := shifted_target_facts
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
          (Format.targetExponent Format.binary64
            (Float.Model.totalExponent
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1))
          rfl hupDiv
        have hm1lt : (UnpackedFloat.shiftToTargetExponent Format.binary64
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2).1.mantissa <
            2^53 := by
          rw [hmant]
          exact hsf.1
        have hfix1 : Format.targetExponent Format.binary64
            (Float.Model.totalExponent
              (UnpackedFloat.shiftToTargetExponent Format.binary64
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2).1.mantissa
              (Format.targetExponent Format.binary64
                (Float.Model.totalExponent
                  (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                  (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1))) =
            Format.targetExponent Format.binary64
              (Float.Model.totalExponent
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) := by
          rw [hmant]
          exact hsf.2
        have hNEgrid := roundedCanonical_nearestEven hTlowDiv hTleDiv hm1lt
          hfix1 hAcc1 hltRat
        have hres : u0 = roundedCanonical
            ((UnpackedFloat.shiftToTargetExponent Format.binary64
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2).1.roundedMantissa)
            (Format.targetExponent Format.binary64
              (Float.Model.totalExponent
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1)) := by
          rw [hu0]
          exact roundWithAccuracy_eq_roundedCanonical
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
            (exactRatToRat (exactDecimalValue m e)) hAccDiv hupDiv
        rw [hres]
        exact hNEgrid
  have hCan0 : CanonicalBinary64 u0 := hNE0.1
  have hpack : Float.Model.pack u = Float.Model.ofScientific m e ↔ u = u0 := by
    have hdef : Float.Model.ofScientific m e = Float.Model.pack u0 := rfl
    rw [hdef]
    constructor
    · intro h
      exact pack_inj_of_canonical hcan hCan0 h
    · intro h
      rw [h]
  rw [hpack]
  rw [nearestEvenBinary64_iff_nearestEvenRat (exactDecimalValue m e) u
    (exactDecimalValue_den_pos m e)]
  constructor
  · intro hu
    rw [hu]
    exact hNE0
  · intro hNEu
    exact (nearestEvenRat_unique hNE0 hNEu).symm

theorem floatModelOfScientific_eq_inf_of_ge_overflowBoundary
    (m : Nat) (e : Int) (hm : 0 < m)
    (hge : exactRatLe overflowBoundary (exactDecimalValue m e)) :
    Float.Model.ofScientific m e = Float.Model.inf := by
  have hm0 : ¬ (m = 0) := by omega
  have hrRat : exactRatToRat (exactDecimalValue m e) =
      (m : Rat) * (10 : Rat) ^ e := exactDecimalValue_toRat m e
  have hgeRat : overflowBoundaryRat ≤ exactRatToRat (exactDecimalValue m e) := by
    have h := (exactRatLe_iff_toRat_le
      (exactBinaryScaled_den_pos (Int.ofNat (2^55 - 2)) 969)
      (exactDecimalValue_den_pos m e)).mp hge
    rwa [overflowBoundary_scaled_toRat] at h
  let u0 : UnpackedFloat := UnpackedFloat.ofScientific Format.binary64 m e
  change Float.Model.pack u0 = Float.Model.inf
  have hpowExp : (2 : Int) ^ Format.binary64.exponentBits = 2048 := by decide
  by_cases hg1 : e > (2 : Int) ^ Format.binary64.exponentBits
  · have hu0 : u0 = .infinity .positive := by
      unfold u0 UnpackedFloat.ofScientific
      rw [dif_neg hm0, if_pos hg1]
    rw [hu0]
    rfl
  · by_cases hg2 : e < -((2 : Int) ^ Format.binary64.exponentBits +
        (m.log2 : Int))
    · exfalso
      have hg2' : e < -((2048 : Int) + (m.log2 : Int)) := by
        rwa [hpowExp] at hg2
      have hltMin := exactDecimalValue_lt_rp2_neg1075_of_guard m e hg2'
      have hmin_lt_one : rp2 (-1075 : Int) < (1 : Rat) := by
        have h0 : rp2 (0 : Int) = (1 : Rat) := by
          unfold rp2
          exact Rat.zpow_zero (2 : Rat)
        rw [← h0]
        exact rp2_lt_of_lt (by omega : (-1075 : Int) < 0)
      have hmin_lt_bound : rp2 (-1075 : Int) < overflowBoundaryRat :=
        rat_lt_of_lt_of_le hmin_lt_one (Rat.le_of_lt overflowBoundaryRat_gt_one)
      have hltR : exactRatToRat (exactDecimalValue m e) < overflowBoundaryRat :=
        rat_lt_of_lt_of_le hltMin (Rat.le_of_lt hmin_lt_bound)
      exact (Rat.not_le.mpr hltR) hgeRat
    · by_cases hge0 : 0 ≤ e
      · -- mul branch
        have hetoNat : (e.toNat : Int) = e := Int.toNat_of_nonneg hge0
        let q0 : Nat := (m <<< 53) * (10 ^ e.toNat)
        have hu0 : u0 = UnpackedFloat.roundWithAccuracy Format.binary64 .positive
            q0 (-53) Accuracy.exact := by
          unfold u0 UnpackedFloat.ofScientific UnpackedFloat.mul
          rw [dif_neg hm0, if_neg hg1, if_neg hg2, if_pos hge0]
          simp only [Format.binary64, Format.mantissaBits,
            Format.mantissaBitsWithoutImplicit, Int.add_zero]
          change UnpackedFloat.roundWithAccuracy Format.binary64
            (.positive * .positive) ((m <<< 53) * 10 ^ e.toNat)
            (-53) Accuracy.exact =
            UnpackedFloat.roundWithAccuracy Format.binary64
              .positive q0 (-53) Accuracy.exact
          rfl
        have hq0_eq : q0 = (m * 10 ^ e.toNat) * 2^53 := by
          dsimp [q0]
          rw [Nat.shiftLeft_eq]
          rw [Nat.mul_assoc, Nat.mul_comm (2^53) (10 ^ e.toNat), ← Nat.mul_assoc]
        have hlogq0 : q0.log2 = (m * 10 ^ e.toNat).log2 + 53 := by
          rw [hq0_eq]
          exact Zjson.Python.FloatGlue.log2_mul_two_pow
            (Nat.mul_ne_zero (Nat.ne_of_gt hm)
              (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10))))
        have h2pow53 : ((2^53 : Nat) : Rat) * rp2 (-53) = 1 := by
          have h53 : ((2^53 : Nat) : Rat) = rp2 (53 : Int) :=
            (rp2_natCast_eq 53).symm
          rw [h53, ← rp2_add]
          have hzero : (53 : Int) + (-53) = 0 := by omega
          rw [hzero]
          unfold rp2
          rw [Rat.zpow_zero]
        have hq0val : ((q0 : Nat) : Rat) * rp2 (-53) =
            (m : Rat) * (10 : Rat) ^ e := by
          have h10pow : (10 : Rat) ^ e = ((10 ^ e.toNat : Nat) : Rat) := by
            calc (10 : Rat) ^ e
                = (10 : Rat) ^ ((e.toNat : Nat) : Int) := by
                    congr 1
                    exact hetoNat.symm
              _ = (10 : Rat) ^ e.toNat := Rat.zpow_natCast (10 : Rat) e.toNat
              _ = ((10 ^ e.toNat : Nat) : Rat) :=
                    rat_pow_ten_nat e.toNat
          have hq0cast : (q0 : Rat) = ((m <<< 53 : Nat) : Rat) *
              ((10 ^ e.toNat : Nat) : Rat) := by
            dsimp [q0]
            rw [Rat.natCast_mul]
          have hshiftRat : ((m <<< 53 : Nat) : Rat) =
              (m : Rat) * ((2^53 : Nat) : Rat) := by
            rw [Nat.shiftLeft_eq, Rat.natCast_mul]
          rw [h10pow, hq0cast, hshiftRat]
          have hrearr : ((m : Rat) * ((2^53 : Nat) : Rat) *
              ((10 ^ e.toNat : Nat) : Rat)) * rp2 (-53) =
              (m : Rat) * ((10 ^ e.toNat : Nat) : Rat) *
                (((2^53 : Nat) : Rat) * rp2 (-53)) := by
            grind
          rw [hrearr, h2pow53, Rat.mul_one]
        have hAccMul : AccRep
            (ExtendedMantissa.ofMantissaAndAccuracy q0 Accuracy.exact)
            (-53) (exactRatToRat (exactDecimalValue m e)) := by
          change exactRatToRat (exactDecimalValue m e) =
            (q0 : Rat) * rp2 (-53)
          rw [hrRat, hq0val]
        have hupMul : (-53 : Int) ≤ Format.targetExponent Format.binary64
            (Float.Model.totalExponent q0 (-53)) := by
          rw [targetExponent_def_max]
          unfold Float.Model.totalExponent
          rw [hlogq0, Int.natCast_add]
          simp only [Int.cast_ofNat_Int]
          have hlogI : (0 : Int) ≤ ((m * 10 ^ e.toNat).log2 : Int) :=
            Int.natCast_nonneg _
          have harg : (-53 : Int) ≤
              ((m * 10 ^ e.toNat).log2 : Int) + 53 + 1 + (-53) - 53 := by omega
          exact Int.le_trans harg (Int.le_max_left _ _)
        have hpack := roundWithAccuracy_pack_eq_inf_of_ge_overflow q0 (-53)
          Accuracy.exact (exactRatToRat (exactDecimalValue m e))
          hAccMul hupMul hgeRat
        rw [hu0]
        exact hpack
      · -- div branch
        have he_lt0 : e < 0 := by omega
        let k : Nat := (-e).toNat
        have hkInt : (k : Int) = -e := by
          dsimp [k]
          exact Int.toNat_of_nonneg (by omega)
        let d : Nat := 10 ^ k
        have hd : 0 < d := by
          dsimp [d]
          exact Nat.pow_pos (by decide : 0 < 10)
        have hu0 : u0 = UnpackedFloat.roundWithAccuracy Format.binary64 .positive
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2 := by
          unfold u0 UnpackedFloat.ofScientific UnpackedFloat.div
          rw [dif_neg hm0, if_neg hg1, if_neg hg2, if_neg hge0]
          change UnpackedFloat.roundWithAccuracy Format.binary64
            (.positive / .positive)
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2 =
            UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
          rfl
        have hrd : (m : Rat) / (d : Rat) = (m : Rat) * (10 : Rat) ^ e := by
          have h10pow : (10 : Rat) ^ e = ((d : Nat) : Rat)⁻¹ := by
            have hek : e = -((k : Nat) : Int) := by omega
            calc (10 : Rat) ^ e
                = (10 : Rat) ^ (-((k : Nat) : Int)) := by rw [hek]
              _ = ((10 : Rat) ^ k)⁻¹ := by rw [Rat.zpow_neg, Rat.zpow_natCast]
              _ = (((10 ^ k : Nat) : Rat))⁻¹ := by
                    exact congrArg (fun x : Rat => x⁻¹) (rat_pow_ten_nat k)
              _ = ((d : Nat) : Rat)⁻¹ := rfl
          rw [h10pow, Rat.div_def] <;> rfl
        have hAccDiv0 := divCore_AccRep (m := m) (d := d) hm hd
        have hAccDiv : AccRep
            (ExtendedMantissa.ofMantissaAndAccuracy
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2)
            (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
            (exactRatToRat (exactDecimalValue m e)) := by
          rw [hrRat, ← hrd]
          exact hAccDiv0
        have hupDiv : (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1 ≤
            Format.targetExponent Format.binary64
              (Float.Model.totalExponent
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
                (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1) :=
          divCore_target_le (m := m) (d := d) hm hd
        have hpack := roundWithAccuracy_pack_eq_inf_of_ge_overflow
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.1
          (UnpackedFloat.divCore Format.binary64 m 0 d 0).2.2
          (exactRatToRat (exactDecimalValue m e)) hAccDiv hupDiv hgeRat
        rw [hu0]
        exact hpack

private theorem roundWithAccuracy_positive_shape (q0 : Nat) (E0 : Int)
    (acc : Accuracy) :
    UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc = .zero .positive ∨
      ∃ m e hm, UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc =
        .finite .positive m e hm := by
  let r := UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc
  change r = .zero .positive ∨ ∃ m e hm, r = .finite .positive m e hm
  have hr : r = UnpackedFloat.roundWithAccuracy Format.binary64 .positive q0 E0 acc := rfl
  unfold UnpackedFloat.roundWithAccuracy at hr
  dsimp only at hr
  split at hr
  · exact Or.inl hr
  · exact Or.inr ⟨_, _, _, hr⟩

private theorem unpack_packComponents_positive_abs_fixed
    (exp : BitVec 11) (mant : BitVec 52) :
    (UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.packComponents Format.binary64 .positive exp mant)).abs =
    UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.packComponents Format.binary64 .positive exp mant) := by
  let b := UnpackedFloat.packComponents Format.binary64 .positive exp mant
  have h := unpack_packComponents_positive b
  simpa [b] using h.symm

private theorem unpack_pack_finite_positive_abs_fixed
    (m : Nat) (e : Int) (hm : 0 < m) :
    (UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 (.finite .positive m e hm))).abs =
    UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 (.finite .positive m e hm)) := by
  unfold UnpackedFloat.pack
  simp only [Format.binary64, Format.exponentBits, Format.exponentBias,
    Format.mantissaBitsWithoutImplicit, Format.mantissaBits]
  simp only [show (2 : Nat) ^ 11 = 2048 from by decide,
    show (2 ^ (11 - 1) - 1 : Nat) = 1023 from by decide]
  by_cases hov : 2048 ≤
      (e + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat + 1
  · rw [if_pos hov]
    simp only [unpack_packedInfinity .positive]
    rfl
  · rw [if_neg hov]
    by_cases hnorm : m.log2 + 1 = (1 + 52 : Nat)
    · rw [if_pos hnorm]
      exact unpack_packComponents_positive_abs_fixed _ _
    · rw [if_neg hnorm]
      exact unpack_packComponents_positive_abs_fixed _ _

private theorem unpack_pack_positive_abs_fixed {u : UnpackedFloat}
    (hu : u = .zero .positive ∨ u = .infinity .positive ∨
      ∃ m e hm, u = .finite .positive m e hm) :
    (UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 u)).abs =
    UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 u) := by
  rcases hu with rfl | rfl | ⟨m, e, hm, rfl⟩
  · have h : UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.zero .positive)) = .zero .positive := by
      change UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packedZero Format.binary64 .positive) = .zero .positive
      exact UnpackedFloat.unpack_packedZero
    simp only [h]
    rfl
  · have h : UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.infinity .positive)) =
          .infinity .positive := by
      change UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.packedInfinity Format.binary64 .positive) =
          .infinity .positive
      exact unpack_packedInfinity .positive
    simp only [h]
    rfl
  · exact unpack_pack_finite_positive_abs_fixed m e hm

theorem model_abs_ofScientific (m : Nat) (e : Int) (hm : 0 < m) :
    Float.Model.abs (Float.Model.ofScientific m e) = Float.Model.ofScientific m e := by
  let u0 : UnpackedFloat := UnpackedFloat.ofScientific Format.binary64 m e
  have hshape : u0 = .zero .positive ∨ u0 = .infinity .positive ∨
      ∃ m' e' hm', u0 = .finite .positive m' e' hm' := by
    unfold u0 UnpackedFloat.ofScientific
    rw [dif_neg (by omega : ¬ m = 0)]
    by_cases hg1 : e > (2 : Int) ^ Format.binary64.exponentBits
    · rw [if_pos hg1]
      exact Or.inr (Or.inl rfl)
    · rw [if_neg hg1]
      by_cases hg2 : e < -((2 : Int) ^ Format.binary64.exponentBits +
          (m.log2 : Int))
      · rw [if_pos hg2]
        exact Or.inl rfl
      · rw [if_neg hg2]
        by_cases hge : 0 ≤ e
        · rw [if_pos hge]
          unfold UnpackedFloat.mul
          simp only [Format.binary64, Format.mantissaBits,
            Format.mantissaBitsWithoutImplicit, Int.add_zero]
          change (UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              ((m <<< 53) * 10 ^ e.toNat) (-53) Accuracy.exact =
                .zero .positive) ∨
            (UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              ((m <<< 53) * 10 ^ e.toNat) (-53) Accuracy.exact =
                .infinity .positive) ∨
            ∃ m' e' hm', UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              ((m <<< 53) * 10 ^ e.toNat) (-53) Accuracy.exact =
                .finite .positive m' e' hm'
          rcases roundWithAccuracy_positive_shape
            ((m <<< 53) * 10 ^ e.toNat) (-53) Accuracy.exact with hz | ⟨m', e', hm', hf⟩
          · exact Or.inl hz
          · exact Or.inr (Or.inr ⟨m', e', hm', hf⟩)
        · rw [if_neg hge]
          unfold UnpackedFloat.div
          change (UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.2 = .zero .positive) ∨
            (UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.2 = .infinity .positive) ∨
            ∃ m' e' hm', UnpackedFloat.roundWithAccuracy Format.binary64 .positive
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0
                (10 ^ (-e).toNat) 0).2.2 = .finite .positive m' e' hm'
          rcases roundWithAccuracy_positive_shape
              (UnpackedFloat.divCore Format.binary64 m 0 (10 ^ (-e).toNat) 0).1
              (UnpackedFloat.divCore Format.binary64 m 0 (10 ^ (-e).toNat) 0).2.1
              (UnpackedFloat.divCore Format.binary64 m 0 (10 ^ (-e).toNat) 0).2.2
              with hz | ⟨m', e', hm', hf⟩
          · exact Or.inl hz
          · exact Or.inr (Or.inr ⟨m', e', hm', hf⟩)
  have huabs := unpack_pack_positive_abs_fixed hshape
  change Float.Model.abs (Float.Model.pack u0) = Float.Model.pack u0
  unfold Float.Model.abs
  rw [model_unpack_pack_apply u0]
  rw [← model_pack_unpack (Float.Model.pack u0)]
  rw [model_unpack_pack_apply u0]
  rw [huabs]

theorem floatModelOfScientificInterval_proved :
    FloatModelOfScientificInterval := by
  intro m e hm hbound u hcan hfin
  have hboundRat : exactRatToRat (exactDecimalValue m e) ≤ maxValueRat := by
    have h := (exactRatLe_iff_toRat_le (exactDecimalValue_den_pos m e)
      (exactBinaryScaled_den_pos ((2^53 - 1 : Nat) : Int) 971)).mp hbound
    have hEq : exactRatToRat
        (exactBinaryScaled ((2^53 - 1 : Nat) : Int) 971) = maxValueRat := by
      simpa [maxValueExact] using maxValueExact_toRat
    rwa [hEq] at h
  have hltRat : exactRatToRat (exactDecimalValue m e) < overflowBoundaryRat :=
    rat_lt_of_le_of_lt hboundRat maxValueRat_lt_overflowBoundaryRat
  have hlt : exactRatLt (exactDecimalValue m e) overflowBoundary := by
    apply (exactRatLt_iff_toRat_lt (exactDecimalValue_den_pos m e)
      (exactBinaryScaled_den_pos (Int.ofNat (2^55 - 2)) 969)).mpr
    rw [overflowBoundary_scaled_toRat]
    exact hltRat
  exact floatModelOfScientificInterval_lt_overflowBoundary m e hm hlt u hcan hfin

#print axioms floatModelOfScientificInterval_proved
#print axioms floatModelOfScientificInterval_lt_overflowBoundary
#print axioms floatModelOfScientific_eq_inf_of_ge_overflowBoundary
#print axioms nearestEvenBinary64_unique
#print axioms pack_inj_of_canonical

end Zjson.Theory.ZigSubset.Encoder
