/-
Parameterized helpers for the Ryu decimal round-trip (`ZigRyuDecimalModel`)
and shortest-decimal (`ZigRyuShortestDecimal`) obligations.

This module does not import `EncoderFloatRyuDecimal` (no cycle) and does not
import `EncoderFloatRyuModel`; the exact nearest-even interval semantics of
`Float.Model.ofScientific` enters as the hypothesis
`hms : FloatModelOfScientificInterval`, and the Step-3/Step-4 exact interval
containment enters as `hcont : ZigRyuExactIntervalContainment t`.

The final concrete backend statements remain in `EncoderFloatRyuDecimal`; the
theorems here are parameterized over the backend, its shape and mantissa bound
so that the concrete module can instantiate them for
`zigRyu64FullBackend` and `zigRyu64SmallBackend`.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuModel
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuIntervalProof
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuSharpEndpoints
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Python.FloatGlue
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat
open Zjson.Python.FloatGlue

attribute [local simp] Rat.intCast_natCast Rat.intCast_ofNat

/-! ## Basic decimal-digit facts -/

/-- Every natural has at least one decimal digit. -/
theorem digitCount_pos_dp (m : Nat) : 1 ≤ digitCount m := by
  unfold digitCount
  rw [← decSpelling_eq_decimalDigitList]
  exact List.length_pos_iff.mpr (decSpelling_spec m).1

/-- A mantissa below `10^17` has at most seventeen digits. -/
theorem digitCount_le_17_of_lt_1e17_dp {m : Nat} (hm : m < 100000000000000000) :
    digitCount m ≤ 17 := by
  by_cases h0 : m = 0
  · subst h0
    have hd : digitCount 0 = 1 := by
      unfold digitCount
      rw [← decSpelling_eq_decimalDigitList]
      rw [decSpelling_lt 0 (by decide)]
      simp
    omega
  · have hpos : 0 < m := Nat.pos_of_ne_zero h0
    have hlen : digitCount m = (decSpelling m).length := by
      rw [digitCount, decSpelling_eq_decimalDigitList]
    have hspec := decSpelling_length_spec hpos hlen
    apply Classical.byContradiction
    intro hgt
    have h18 : 18 ≤ digitCount m := by omega
    have hpow : 10 ^ 17 ≤ 10 ^ (digitCount m - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h10 : (10 : Nat) ^ 17 = 100000000000000000 := by decide
    omega

/-! ## Rational bridge for the exact predicates -/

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
      cases s <;> exact exactMulPow_den_pos _ 2 (by decide) e

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  apply Rat.inv_eq_of_mul_eq_one (a := 1) (b := 1)
  rw [Rat.mul_one]

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, rat_inv_one, Rat.mul_one]

private theorem rat_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 :=
  (Rat.intCast_natCast 1).symm.trans Rat.intCast_one

private theorem rat_natCast_two : ((2 : Nat) : Rat) = 2 :=
  (Rat.intCast_natCast 2).symm.trans (Rat.intCast_ofNat (a := 2))

private theorem rat_natCast_ten : ((10 : Nat) : Rat) = 10 :=
  (Rat.intCast_natCast 10).symm.trans (Rat.intCast_ofNat (a := 10))

private theorem rat_natCast_pred {n : Nat} (hn : 1 ≤ n) :
    ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
  have h : ((n - 1 + 1 : Nat) : Rat) = (n : Rat) := by
    rw [Nat.sub_add_cancel hn]
  rw [Rat.natCast_add, rat_natCast_one] at h
  have h2 := congrArg (fun x : Rat => x - 1) h
  simpa [Rat.add_sub_cancel] using h2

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
    have h1 : a * e ≤ b * d :=
      (rat_div_le_div_iff hd he).mp (by rw [h]; exact Rat.le_refl)
    have h2 : b * d ≤ a * e :=
      (rat_div_le_div_iff he hd).mp (by rw [h]; exact Rat.le_refl)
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
      · change exactRatToRat (exactBinaryScaled (-(Int.ofNat m)) e) =
            -((m : Rat) * rp2 e)
        unfold exactBinaryScaled rp2
        rw [exactRatToRat_exactMulPow (-(Int.ofNat m)) 2 (by decide) e,
          rat_natCast_two, Rat.intCast_neg, Rat.neg_mul, int_ofNat_cast_rat]
      · change exactRatToRat (exactBinaryScaled (Int.ofNat m) e) =
            (m : Rat) * rp2 e
        unfold exactBinaryScaled rp2
        rw [exactRatToRat_exactMulPow (Int.ofNat m) 2 (by decide) e,
          rat_natCast_two, int_ofNat_cast_rat]

private theorem exactBinaryScaled_toRat (c : Int) (e : Int) :
    exactRatToRat (exactBinaryScaled c e) = (c : Rat) * rp2 e := by
  unfold exactBinaryScaled rp2
  rw [exactRatToRat_exactMulPow c 2 (by decide) e, rat_natCast_two]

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

/-! ## Canonical unpacked values -/

private theorem canonical_finite_lt_two_pow53 {n : Nat} {e : Int} (hn : 0 < n)
    (hshape : ((n.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (n.log2 < 52 ∧ e = -1074))) : n < 2^53 := by
  rcases hshape with ⟨hlog, _⟩ | ⟨hlog, _⟩
  · exact ((Nat.log2_eq_iff (by omega)).mp hlog).2
  · have hlt := (Nat.log2_lt (n := n) (by omega)).mp hlog
    have hpow : (2 : Nat) ^ 52 < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_iff_le_and_not_ge.mpr
    ⟨Rat.le_trans (Rat.le_of_lt h1) h2,
      fun hbad => (Rat.not_le.mpr h1) (Rat.le_trans h2 hbad)⟩

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_iff_le_and_not_ge.mpr
    ⟨Rat.le_trans h1 (Rat.le_of_lt h2),
      fun hbad => (Rat.not_le.mpr h2) (Rat.le_trans hbad h1)⟩

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_le_of_lt (Rat.le_of_lt h1) h2

private theorem rat_mul_two_comm (a b : Rat) : a * (b * 2) = (a * 2) * b := by
  rw [← Rat.mul_assoc a b 2, Rat.mul_comm (a * b) 2,
    ← Rat.mul_assoc (2 : Rat) a b, Rat.mul_comm (2 : Rat) a]

private theorem rat_two_mul_two : (2 : Rat) * 2 = 4 := by
  have h4 : ((4 : Nat) : Rat) = 4 := by decide
  rw [← h4, ← rat_natCast_two, ← Rat.natCast_mul]

private theorem dp_canonical_nonneg_cases {u : UnpackedFloat}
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
      | negative => simp [unpackedNonneg] at hnn
  | finite s m e hm =>
      cases s with
      | positive =>
          right
          refine ⟨m, e, hm, rfl, ?_⟩
          exact hcan
      | negative => simp [unpackedNonneg] at hnn
  | infinity s => simp [unpackedNonneg] at hnn
  | notANumber => simp [unpackedNonneg] at hnn

private theorem unpackedRat_finite_pos (m : Nat) (e : Int) (hm : 0 < m) :
    unpackedRat (.finite .positive m e hm) = (m : Rat) * rp2 e := rfl

private theorem unpackedRat_zero_pos :
    unpackedRat (.zero .positive) = 0 := rfl

private theorem canonical_value_inj {u v : UnpackedFloat}
    (huc : CanonicalBinary64 u) (hvc : CanonicalBinary64 v)
    (huf : u.isFinite = true) (hvf : v.isFinite = true)
    (hun : unpackedNonneg u) (hvn : unpackedNonneg v)
    (hval : unpackedRat u = unpackedRat v) : u = v := by
  rcases dp_canonical_nonneg_cases huc huf hun with hu0 | ⟨m, e, hm, hu, hmc⟩
  · rcases dp_canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, f, hn, hv, hnc⟩
    · rw [hu0, hv0]
    · exfalso
      rw [hu0, hv, unpackedRat_zero_pos, unpackedRat_finite_pos] at hval
      have hpos : (0 : Rat) < (n : Rat) * rp2 f :=
        Rat.mul_pos (Rat.natCast_pos.mpr hn) (rp2_pos f)
      rw [hval] at hpos
      exact Rat.lt_irrefl hpos
  · rcases dp_canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, f, hn, hv, hnc⟩
    · exfalso
      rw [hu, hv0, unpackedRat_finite_pos, unpackedRat_zero_pos] at hval
      have hpos : (0 : Rat) < (m : Rat) * rp2 e :=
        Rat.mul_pos (Rat.natCast_pos.mpr hm) (rp2_pos e)
      rw [← hval] at hpos
      exact Rat.lt_irrefl hpos
    · rw [hu, hv] at hval ⊢
      rw [unpackedRat_finite_pos, unpackedRat_finite_pos] at hval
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

/-! ## Nearest-even on Rat -/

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

private theorem rat_le_add_of_nonneg {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  rw [Rat.le_iff_sub_nonneg]
  have hsub : a + b - a = b := by grind
  rwa [hsub]

private theorem rat_sq_sub (a b : Rat) : a * (b * 2) - b = (a * 2 - 1) * b := by
  rw [rat_sub_mul, Rat.one_mul, Rat.mul_assoc, Rat.mul_comm b 2, ← Rat.mul_assoc]

private theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have hb : 0 ≤ b := Rat.le_trans ha hab
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd hb)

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

/-! ## Canonical neighbour bounds

For a canonical positive binary64 value `M * 2^E`, the immediate predecessor
gap is `(1 + dpLowerMm M E) * 2^(E-1)` and the successor gap is `2^E`; the
`dpLowerMm = 0` case is exactly a power of two above the minimum normal. -/

/-- The true lower half-ULP shift in canonical `(M, E)` coordinates: `0` only
at a power of two above the minimum normal (`M = 2^52`, `E ≥ -1073`). -/
def dpLowerMm (M : Nat) (E : Int) : Nat :=
  if M = 2 ^ 52 ∧ (-1073 : Int) ≤ E then 0 else 1

/-- Full predecessor gap `V - P`. -/
def dpLowerGap (M : Nat) (E : Int) : Rat :=
  ((1 + dpLowerMm M E : Nat) : Rat) * rp2 (E - 1)

/-- Half predecessor offset (the lower rounding midpoint `lo`). -/
def dpLowerHalf (M : Nat) (E : Int) : Rat :=
  ((1 + dpLowerMm M E : Nat) : Rat) * rp2 (E - 2)

/-- Half successor offset (the upper rounding midpoint `hi`). -/
def dpUpperHalf (E : Int) : Rat := rp2 (E - 1)

private theorem dp_lowerGap_le_rp2 (M : Nat) (E : Int) :
    dpLowerGap M E ≤ rp2 E := by
  unfold dpLowerGap dpLowerMm
  by_cases h : M = 2 ^ 52 ∧ (-1073 : Int) ≤ E
  · simp only [if_pos h, Nat.add_zero]
    rw [rat_natCast_one, Rat.one_mul]
    exact rp2_le_of_le (by omega : E - 1 ≤ E)
  · simp only [if_neg h]
    have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
    rw [hpred]
    have hcast : ((1 + 1 : Nat) : Rat) = 2 := by decide
    rw [hcast, Rat.mul_comm]
    exact Rat.le_refl

private theorem dp_canonical_gt_upper_bound {M : Nat} {E : Int} (hM : 0 < M)
    (hMshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074)))
    {m : Nat} {e : Int} (hm : 0 < m)
    (hmshape : ((m.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (m.log2 < 52 ∧ e = -1074)))
    (hgt : (M : Rat) * rp2 E < (m : Rat) * rp2 e) :
    (M : Rat) * rp2 E + rp2 E ≤ (m : Rat) * rp2 e := by
  have hMlt53 : M < 2 ^ 53 := canonical_finite_lt_two_pow53 hM hMshape
  have hmlt53 : m < 2 ^ 53 := canonical_finite_lt_two_pow53 hm hmshape
  have hMle53 : M + 1 ≤ 2 ^ 53 := by omega
  have hEpos := rp2_pos E
  have hposm := rp2_pos e
  by_cases heE : e = E
  · subst e
    have hMltm : (M : Rat) < (m : Rat) := by
      apply Classical.byContradiction
      intro hnot
      have hle : (m : Rat) ≤ (M : Rat) := (Rat.not_lt).mp hnot
      exact Rat.not_lt.mpr
        (Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hEpos)) hgt
    have hM1 : (M : Rat) + 1 ≤ (m : Rat) := by
      have hnat : M + 1 ≤ m := by
        have : (M : Nat) < m := by exact_mod_cast hMltm
        omega
      have := Rat.natCast_le_natCast.mpr hnat
      have hcast : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by
        rw [Rat.natCast_add, rat_natCast_one]
      rwa [hcast] at this
    calc (M : Rat) * rp2 E + rp2 E
        = ((M : Rat) + 1) * rp2 E := by rw [Rat.add_mul, Rat.one_mul]
      _ ≤ (m : Rat) * rp2 E := Rat.mul_le_mul_of_nonneg_right hM1 (Rat.le_of_lt hEpos)
  · by_cases hltE : e < E
    · -- e < E: w lies strictly below V, contradicting hgt
      exfalso
      have hmR : (m : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by
        have h : m ≤ 2 ^ 53 - 1 := by omega
        exact Rat.natCast_le_natCast.mpr h
      have heR : rp2 e ≤ rp2 (E - 1) := rp2_le_of_le (by omega)
      have hwle : (m : Rat) * rp2 e ≤
          ((2 ^ 53 - 1 : Nat) : Rat) * rp2 (E - 1) :=
        rat_mul_le_mul hmR heR Rat.natCast_nonneg (Rat.le_of_lt hposm)
      have hu_ge : ((2 ^ 52 : Nat) : Rat) * rp2 E ≤ (M : Rat) * rp2 E := by
        rcases hMshape with ⟨hlog, _, _⟩ | ⟨hlog, heq⟩
        · have hge : (2 ^ 52 : Nat) ≤ M := ((Nat.log2_eq_iff (by omega)).mp hlog).1
          exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hge)
            (Rat.le_of_lt hEpos)
        · exfalso
          have hE : E = -1074 := heq
          have hege : (-1074 : Int) ≤ e := by
            rcases hmshape with ⟨_, hlo, _⟩ | ⟨_, heq2⟩
            · exact hlo
            · omega
          omega
      have hbig : ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) ≤
          ((2 ^ 52 : Nat) : Rat) * rp2 E := by
        have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
        rw [hpred]
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul, rat_natCast_two]
        have heq := (rat_mul_two_comm ((2 ^ 52 : Nat) : Rat)
          (rp2 (E - 1))).symm
        rw [heq]
        exact Rat.le_refl
      have hmax : ((2 ^ 53 - 1 : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
        have : (2 ^ 53 - 1 : Nat) < 2 ^ 53 := by
          have hpow : (0 : Nat) < 2 ^ 53 := Nat.two_pow_pos 53
          omega
        exact Rat.natCast_lt_natCast.mpr this
      have hwlt : (m : Rat) * rp2 e <
          ((2 ^ 52 : Nat) : Rat) * rp2 E := by
        have hstep : (m : Rat) * rp2 e <
            ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) :=
          rat_lt_of_le_of_lt hwle
            (Rat.mul_lt_mul_of_pos_right hmax (rp2_pos (E - 1)))
        exact rat_lt_of_lt_of_le hstep hbig
      exact Rat.lt_irrefl (rat_lt_trans hgt (rat_lt_of_lt_of_le hwlt hu_ge))
    · -- E < e: w is a normal value at a strictly larger exponent
      have he_ge : E + 1 ≤ e := by omega
      have hmnorm : m.log2 = 52 := by
        rcases hmshape with h | ⟨_, heq⟩
        · exact h.1
        · exfalso
          have hEge : (-1074 : Int) ≤ E := by
            rcases hMshape with ⟨_, hlo, _⟩ | ⟨_, heq2⟩
            · exact hlo
            · omega
          omega
      have hmge : ((2 ^ 52 : Nat) : Rat) ≤ (m : Rat) :=
        Rat.natCast_le_natCast.mpr ((Nat.log2_eq_iff (by omega)).mp hmnorm).1
      have hge1 : rp2 (E + 1) ≤ rp2 e := rp2_le_of_le he_ge
      have hge52 : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) ≤ (m : Rat) * rp2 e :=
        rat_mul_le_mul hmge hge1 Rat.natCast_nonneg
          (Rat.le_of_lt (rp2_pos (E + 1)))
      have hpow : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) =
          ((2 ^ 53 : Nat) : Rat) * rp2 E := by
        have hsucc : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        rw [hsucc]
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul, rat_natCast_two]
        exact rat_mul_two_comm ((2 ^ 52 : Nat) : Rat) (rp2 E)
      have hM1rat : (M : Rat) + 1 ≤ ((2 ^ 53 : Nat) : Rat) := by
        have := Rat.natCast_le_natCast.mpr hMle53
        have hcast : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by rw [Rat.natCast_add]; simp
        rwa [hcast] at this
      calc (M : Rat) * rp2 E + rp2 E
          = ((M : Rat) + 1) * rp2 E := by rw [Rat.add_mul, Rat.one_mul]
        _ ≤ ((2 ^ 53 : Nat) : Rat) * rp2 E :=
            Rat.mul_le_mul_of_nonneg_right hM1rat (Rat.le_of_lt hEpos)
        _ = ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) := hpow.symm
        _ ≤ (m : Rat) * rp2 e := hge52

private theorem dp_canonical_lt_lower_bound {M : Nat} {E : Int} (hM : 0 < M)
    (hMshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074)))
    {m : Nat} {e : Int} (hm : 0 < m)
    (hmshape : ((m.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (m.log2 < 52 ∧ e = -1074)))
    (hlt : (m : Rat) * rp2 e < (M : Rat) * rp2 E) :
    (m : Rat) * rp2 e ≤ (M : Rat) * rp2 E - dpLowerGap M E := by
  have hMlt53 : M < 2 ^ 53 := canonical_finite_lt_two_pow53 hM hMshape
  have hmlt53 : m < 2 ^ 53 := canonical_finite_lt_two_pow53 hm hmshape
  have hMle53 : M ≤ 2 ^ 53 - 1 := by omega
  have hmle53 : m ≤ 2 ^ 53 - 1 := by omega
  have hEpos := rp2_pos E
  have hposm := rp2_pos e
  by_cases heE : e = E
  · subst e
    have hmMlt : (m : Rat) < (M : Rat) := by
      apply Classical.byContradiction
      intro hnot
      have hle : (M : Rat) ≤ (m : Rat) := (Rat.not_lt).mp hnot
      exact Rat.not_lt.mpr
        (Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hEpos)) hlt
    have hm1 : (m : Rat) + 1 ≤ (M : Rat) := by
      have hnat : m + 1 ≤ M := by
        have : (m : Nat) < M := by exact_mod_cast hmMlt
        omega
      have := Rat.natCast_le_natCast.mpr hnat
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
        rw [Rat.natCast_add, rat_natCast_one]
      rwa [hcast] at this
    have hgaple : dpLowerGap M E ≤ rp2 E := dp_lowerGap_le_rp2 M E
    have hsum : (m : Rat) * rp2 E + dpLowerGap M E ≤ (M : Rat) * rp2 E := by
      calc (m : Rat) * rp2 E + dpLowerGap M E
          ≤ (m : Rat) * rp2 E + rp2 E :=
            (Rat.add_le_add_left (c := (m : Rat) * rp2 E)).mpr hgaple
        _ = ((m : Rat) + 1) * rp2 E := by rw [Rat.add_mul, Rat.one_mul]
        _ ≤ (M : Rat) * rp2 E :=
            Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt hEpos)
    exact (Rat.le_sub_iff).mpr hsum
  · by_cases hltE : e < E
    · -- e < E
      have hMge52 : ((2 ^ 52 : Nat) : Rat) ≤ (M : Rat) ∨
          (M.log2 < 52 ∧ E = -1074) := by
        rcases hMshape with h | h
        · left
          exact Rat.natCast_le_natCast.mpr ((Nat.log2_eq_iff (by omega)).mp h.1).1
        · right; exact h
      have hEgt : (-1074 : Int) < E := by
        rcases hmshape with ⟨_, helo, _⟩ | ⟨_, heeq⟩
        · omega
        · omega
      -- dpLowerMm is either 0 (M = 2^52) or 1 (M ≥ 2^52 + 1)
      by_cases hmm : dpLowerMm M E = 0
      · -- power-of-two case: M = 2^52, target is (2^53 - 1) * rp2 (E - 1)
        have hMeq : M = 2 ^ 52 := by
          unfold dpLowerMm at hmm
          apply Classical.byContradiction
          intro hne
          simp [hne] at hmm
        have htarget : (M : Rat) * rp2 E - dpLowerGap M E =
            ((2 ^ 53 - 1 : Nat) : Rat) * rp2 (E - 1) := by
          unfold dpLowerGap
          rw [hmm, hMeq,
            show ((1 + 0 : Nat) : Rat) = 1 by decide, Rat.one_mul]
          rw [rp2_pred E, rat_sq_sub]
          have hnat : ((2 ^ 53 - 1 : Nat) : Rat) =
              ((2 ^ 52 : Nat) : Rat) * 2 - 1 := by
            have h53 : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
              rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
            have hsub : (2 ^ 53 - 1 : Nat) = 2 ^ 53 - 1 := rfl
            rw [hsub, h53]
            have hpos : (0 : Nat) < 2 ^ 52 * 2 := Nat.mul_pos (Nat.two_pow_pos 52) (by decide)
            have hcastsub : ((2 ^ 52 * 2 - 1 : Nat) : Rat) =
                ((2 ^ 52 * 2 : Nat) : Rat) - 1 := by
              have hpos2 : (1 : Nat) ≤ 2 ^ 52 * 2 := by
                have := Nat.mul_pos (Nat.two_pow_pos 52) (by decide : 0 < 2)
                omega
              exact rat_natCast_pred hpos2
            rw [hcastsub, Rat.natCast_mul]
            simp
          rw [hnat]
        rw [htarget]
        have hmR : (m : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr hmle53
        have heR : rp2 e ≤ rp2 (E - 1) := rp2_le_of_le (by omega)
        exact rat_mul_le_mul hmR heR Rat.natCast_nonneg (Rat.le_of_lt hposm)
      · -- ordinary case: dpLowerMm = 1 and M ≥ 2^52 + 1
        have hmm1 : dpLowerMm M E = 1 := by
          unfold dpLowerMm at hmm ⊢
          by_cases h : M = 2 ^ 52 ∧ (-1073 : Int) ≤ E
          · simp [h] at hmm
          · simp [h]
        have hMgt52 : 2 ^ 52 < M := by
          rcases hMshape with h | h
          · apply Classical.byContradiction
            intro hnot
            have hMle : M ≤ 2 ^ 52 := by omega
            have hMge : 2 ^ 52 ≤ M := ((Nat.log2_eq_iff (by omega)).mp h.1).1
            have hMeq : M = 2 ^ 52 := by omega
            have hge1073 : (-1073 : Int) ≤ E := by omega
            have hzero : dpLowerMm M E = 0 := by
              unfold dpLowerMm; simp [hMeq, hge1073]
            omega
          · have hE := h.2
            omega
        have htarget : (M : Rat) * rp2 E - dpLowerGap M E =
            ((M : Nat) - 1 : Nat) * rp2 E * (1 : Rat) := by
          unfold dpLowerGap
          rw [hmm1]
          have hcast : ((1 + 1 : Nat) : Rat) = 2 := by decide
          rw [hcast]
          have h2 : (2 : Rat) * rp2 (E - 1) = rp2 E := by
            rw [rp2_pred E, Rat.mul_comm]
          rw [h2]
          have hMpos : (1 : Nat) ≤ M := by omega
          have hsub : ((M - 1 : Nat) : Rat) = (M : Rat) - 1 :=
            rat_natCast_pred hMpos
          rw [hsub, rat_sub_mul, Rat.one_mul, Rat.mul_one]
        rw [htarget, Rat.mul_one]
        have hmR : (m : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr hmle53
        have heR : rp2 e ≤ rp2 (E - 1) := rp2_le_of_le (by omega)
        have hwle : (m : Rat) * rp2 e ≤
            ((2 ^ 53 - 1 : Nat) : Rat) * rp2 (E - 1) :=
          rat_mul_le_mul hmR heR Rat.natCast_nonneg (Rat.le_of_lt hposm)
        have h2le : ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) ≤
            ((M - 1 : Nat) : Rat) * rp2 E := by
          have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
          rw [hpred]
          have hM1 : ((M - 1 : Nat) : Rat) + 1 = (M : Rat) := by
            have hMpos : (1 : Nat) ≤ M := by omega
            rw [rat_natCast_pred hMpos]
            exact Rat.sub_add_cancel (a := (M : Rat)) (b := (1 : Rat))
          have hM1le : (2 ^ 53 : Nat) ≤ (M - 1) * 2 := by
            have : 2 ^ 52 + 1 ≤ M := hMgt52
            rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
            omega
          have hM1rat : ((2 ^ 53 : Nat) : Rat) ≤
              ((M - 1 : Nat) : Rat) * 2 := by
            exact_mod_cast hM1le
          calc ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1)
              ≤ (((M - 1 : Nat) : Rat) * 2) * rp2 (E - 1) :=
                Rat.mul_le_mul_of_nonneg_right hM1rat (rp2_pos (E - 1) |> Rat.le_of_lt)
            _ = ((M - 1 : Nat) : Rat) * (rp2 (E - 1) * 2) := by
                exact (rat_mul_two_comm ((M - 1 : Nat) : Rat)
                  (rp2 (E - 1))).symm
        have hmaxlt : ((2 ^ 53 - 1 : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
          have : (2 ^ 53 - 1 : Nat) < 2 ^ 53 := by
            have hpow : (0 : Nat) < 2 ^ 53 := Nat.two_pow_pos 53
            omega
          exact Rat.natCast_lt_natCast.mpr this
        have hwlt : (m : Rat) * rp2 e < ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) :=
          rat_lt_of_le_of_lt hwle
            (Rat.mul_lt_mul_of_pos_right hmaxlt (rp2_pos (E - 1)))
        exact Rat.le_of_lt (rat_lt_of_lt_of_le hwlt h2le)
    · -- E < e: w lies strictly above V, contradicting hlt
      exfalso
      have he_ge : E + 1 ≤ e := by omega
      have hmnorm : m.log2 = 52 := by
        rcases hmshape with h | ⟨_, heq⟩
        · exact h.1
        · exfalso
          have hEge : (-1074 : Int) ≤ E := by
            rcases hMshape with ⟨_, hlo, _⟩ | ⟨_, heq2⟩
            · exact hlo
            · omega
          omega
      have hmge : ((2 ^ 52 : Nat) : Rat) ≤ (m : Rat) :=
        Rat.natCast_le_natCast.mpr ((Nat.log2_eq_iff (by omega)).mp hmnorm).1
      have hge1 : rp2 (E + 1) ≤ rp2 e := rp2_le_of_le he_ge
      have hge52 : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) ≤ (m : Rat) * rp2 e :=
        rat_mul_le_mul hmge hge1 Rat.natCast_nonneg
          (Rat.le_of_lt (rp2_pos (E + 1)))
      have hpow : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) =
          ((2 ^ 53 : Nat) : Rat) * rp2 E := by
        have hsucc : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        rw [hsucc]
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul, rat_natCast_two]
        exact rat_mul_two_comm ((2 ^ 52 : Nat) : Rat) (rp2 E)
      have hMltRat : (M : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr hMlt53
      have hVlt53 : (M : Rat) * rp2 E < ((2 ^ 53 : Nat) : Rat) * rp2 E :=
        Rat.mul_lt_mul_of_pos_right hMltRat hEpos
      have hVlt : (M : Rat) * rp2 E < (m : Rat) * rp2 e := by
        rw [← hpow] at hVlt53
        exact rat_lt_of_lt_of_le hVlt53 hge52
      exact Rat.not_lt.mpr (Rat.le_of_lt hVlt) hlt

/-! ## Nearest-even cell helpers for the decimal and shortest bridges -/

private theorem rat_add_self_eq_mul_two (x : Rat) : x + x = x * 2 := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.mul_add, Rat.mul_one]

private theorem nat_log2_eq_of_bounds {n k : Nat} (hn : n ≠ 0)
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) : n.log2 = k :=
  (Nat.log2_eq_iff hn).mpr ⟨hlo, hhi⟩

private theorem mod_two_succ_ne_zero {m : Nat} (h : m % 2 = 0) :
    (m + 1) % 2 ≠ 0 := by
  have h1 : (m + 1) % 2 = 1 := by rw [Nat.add_mod, h]
  rw [h1]
  decide

private theorem mod_two_pred_ne_zero_of_even {m : Nat} (hm : 1 < m)
    (h : m % 2 = 0) : (m - 1) % 2 ≠ 0 := by
  have hsucc : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
  rcases Nat.mod_two_eq_zero_or_one (m - 1) with hz | ho
  · exfalso
    have h1 : ((m - 1) + 1) % 2 = 1 := by
      rw [Nat.add_mod, hz]
    have h0 : ((m - 1) + 1) % 2 = 0 := by
      rw [hsucc]
      exact h
    rw [h1] at h0
    exact (by decide : ¬ ((1 : Nat) = 0)) h0
  · rw [ho]
    decide

private theorem mod_two_pred_eq_one_of_even {m : Nat} (hm : 1 < m)
    (h : m % 2 = 0) : (m - 1) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (m - 1) with hz | ho
  · exfalso
    exact mod_two_pred_ne_zero_of_even hm h hz
  · exact ho

private theorem dpLowerHalf_pos (M : Nat) (E : Int) : 0 < dpLowerHalf M E := by
  unfold dpLowerHalf
  have hmm : 0 < 1 + dpLowerMm M E := by
    unfold dpLowerMm
    split <;> omega
  exact Rat.mul_pos (Rat.natCast_pos.mpr hmm) (rp2_pos (E - 2))

private theorem dpUpperHalf_pos (E : Int) : 0 < dpUpperHalf E := by
  unfold dpUpperHalf
  exact rp2_pos (E - 1)

private theorem dpLowerGap_eq_add (M : Nat) (E : Int) :
    dpLowerGap M E = dpLowerHalf M E + dpLowerHalf M E := by
  unfold dpLowerGap dpLowerHalf
  have hpow : rp2 (E - 1) = rp2 (E - 2) + rp2 (E - 2) := by
    have h := rp2_succ (E - 2)
    have hE : E - 2 + 1 = E - 1 := by omega
    rw [hE] at h
    rw [h, ← rat_add_self_eq_mul_two]
  rw [hpow, Rat.mul_add]

private theorem rp2_eq_dpUpperHalf_add (E : Int) :
    rp2 E = dpUpperHalf E + dpUpperHalf E := by
  unfold dpUpperHalf
  have h : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
  rw [h, ← rat_add_self_eq_mul_two]

private theorem dpLowerGap_le_value (M : Nat) (E : Int) (hM : 0 < M) :
    dpLowerGap M E ≤ (M : Rat) * rp2 E := by
  have h1 := dp_lowerGap_le_rp2 M E
  have hM1 : (1 : Rat) ≤ (M : Rat) := by
    rw [← rat_natCast_one]
    exact Rat.natCast_le_natCast.mpr (by omega)
  have h2 : (1 : Rat) * rp2 E ≤ (M : Rat) * rp2 E :=
    Rat.mul_le_mul_of_nonneg_right hM1 (Rat.le_of_lt (rp2_pos E))
  rw [Rat.one_mul] at h2
  exact Rat.le_trans h1 h2

private theorem dpLowerHalf_add_le_value (M : Nat) (E : Int) (hM : 0 < M) :
    dpLowerHalf M E + dpLowerHalf M E ≤ (M : Rat) * rp2 E := by
  rw [← dpLowerGap_eq_add]
  exact dpLowerGap_le_value M E hM

private theorem value_succ_eq (M : Nat) (E : Int) :
    (M : Rat) * rp2 E + rp2 E = ((M + 1 : Nat) : Rat) * rp2 E := by
  rw [Rat.natCast_add, rat_natCast_one, Rat.add_mul, Rat.one_mul]

private theorem value_pred_eq (M : Nat) (E : Int) (hM : 1 ≤ M) :
    ((M - 1 : Nat) : Rat) * rp2 E = (M : Rat) * rp2 E - rp2 E := by
  rw [rat_natCast_pred hM, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul,
    Rat.one_mul, Rat.sub_eq_add_neg]

private theorem canonical_pred_exists {M : Nat} {E : Int} (hM : 0 < M)
    (hshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074))) :
    ∃ w : UnpackedFloat,
      CanonicalBinary64 w ∧ w.isFinite = true ∧ unpackedNonneg w ∧
      unpackedRat w = (M : Rat) * rp2 E - dpLowerGap M E ∧
      (M % 2 = 0 → ¬ unpackedEven w) := by
  rcases hshape with hnorm | hsub
  · have hMge : 2 ^ 52 ≤ M :=
      ((Nat.log2_eq_iff (by omega)).mp hnorm.1).1
    have hMlt : M < 2 ^ 53 :=
      ((Nat.log2_eq_iff (by omega)).mp hnorm.1).2
    have hEge : (-1074 : Int) ≤ E := hnorm.2.1
    have hEle : E ≤ 971 := hnorm.2.2
    by_cases hmm : dpLowerMm M E = 0
    · have hMeq : M = 2 ^ 52 := by
        unfold dpLowerMm at hmm
        by_cases h : M = 2 ^ 52 ∧ (-1073 : Int) ≤ E
        · exact h.1
        · simp [h] at hmm
      have hE1073 : (-1073 : Int) ≤ E := by
        unfold dpLowerMm at hmm
        by_cases h : M = 2 ^ 52 ∧ (-1073 : Int) ≤ E
        · exact h.2
        · simp [h] at hmm
      let w : UnpackedFloat :=
        .finite .positive (2 ^ 53 - 1) (E - 1) (by decide)
      refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
      · left
        refine ⟨?_, by omega, by omega⟩
        exact nat_log2_eq_of_bounds (by decide) (by decide) (by decide)
      · dsimp only [w]
        rw [unpackedRat_finite_pos]
        unfold dpLowerGap
        rw [hmm, hMeq,
          show ((1 + 0 : Nat) : Rat) = 1 by decide, Rat.one_mul]
        have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
        rw [hpred, rat_sq_sub]
        have hnat : ((2 ^ 53 - 1 : Nat) : Rat) =
            ((2 ^ 52 : Nat) : Rat) * 2 - 1 := by
          have h53 : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
            rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
          have hpos2 : (1 : Nat) ≤ 2 ^ 52 * 2 := by
            have := Nat.mul_pos (Nat.two_pow_pos 52) (by decide : 0 < 2)
            omega
          calc ((2 ^ 53 - 1 : Nat) : Rat)
              = ((2 ^ 52 * 2 - 1 : Nat) : Rat) := by rw [h53]
            _ = ((2 ^ 52 * 2 : Nat) : Rat) - 1 := rat_natCast_pred hpos2
            _ = ((2 ^ 52 : Nat) : Rat) * ((2 : Nat) : Rat) - 1 := by
                  rw [Rat.natCast_mul]
            _ = ((2 ^ 52 : Nat) : Rat) * 2 - 1 := by rw [rat_natCast_two]
        rw [hnat]
      · intro _ hEven
        dsimp only [w] at hEven
        change ((2 ^ 53 - 1 : Nat) % 2 = 0) at hEven
        exact absurd hEven (by decide)
    · have hmm1 : dpLowerMm M E = 1 := by
        unfold dpLowerMm at hmm ⊢
        by_cases h : M = 2 ^ 52 ∧ (-1073 : Int) ≤ E
        · simp [h] at hmm
        · simp [h]
      have hgapE : dpLowerGap M E = rp2 E := by
        unfold dpLowerGap
        rw [hmm1]
        have hcast : ((1 + 1 : Nat) : Rat) = 2 := by decide
        rw [hcast]
        have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
        rw [hpred, Rat.mul_comm]
      by_cases hMeq : M = 2 ^ 52
      · have hEeq : E = -1074 := by
          have hnot : ¬ (M = 2 ^ 52 ∧ (-1073 : Int) ≤ E) := by
            intro h
            have h0 : dpLowerMm M E = 0 := by unfold dpLowerMm; simp [h]
            omega
          omega
        let w : UnpackedFloat :=
          .finite .positive (M - 1) E (by omega)
        refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
        · right
          constructor
          · have hpos : M - 1 < 2 ^ 52 := by omega
            exact (Nat.log2_lt (n := M - 1) (by omega)).mpr hpos
          · exact hEeq
        · dsimp only [w]
          rw [unpackedRat_finite_pos, hgapE, value_pred_eq M E (by omega)]
        · intro hMeven hEven
          dsimp only [w] at hEven
          change (M - 1) % 2 = 0 at hEven
          have hodd := mod_two_pred_eq_one_of_even (m := M)
            (by omega) hMeven
          rw [hodd] at hEven
          exact absurd hEven (by decide)
      · have hMgt : 2 ^ 52 < M := by omega
        let w : UnpackedFloat :=
          .finite .positive (M - 1) E (by omega)
        refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
        · left
          refine ⟨?_, hEge, hEle⟩
          have hge : 2 ^ 52 ≤ M - 1 := by omega
          have hlt : M - 1 < 2 ^ (52 + 1) := by omega
          exact nat_log2_eq_of_bounds (by omega) hge hlt
        · dsimp only [w]
          rw [unpackedRat_finite_pos, hgapE, value_pred_eq M E (by omega)]
        · intro hMeven hEven
          dsimp only [w] at hEven
          change (M - 1) % 2 = 0 at hEven
          have hodd := mod_two_pred_eq_one_of_even (m := M)
            (by omega : 1 < M) hMeven
          rw [hodd] at hEven
          exact absurd hEven (by decide)
  · have hMlt : M < 2 ^ 52 :=
      (Nat.log2_lt (n := M) (by omega)).mp hsub.1
    have hEeq : E = -1074 := hsub.2
    have hmm1 : dpLowerMm M E = 1 := by
      unfold dpLowerMm
      have hne : M ≠ 2 ^ 52 := by omega
      simp [hne]
    have hgapE : dpLowerGap M E = rp2 E := by
      unfold dpLowerGap
      rw [hmm1]
      have hcast : ((1 + 1 : Nat) : Rat) = 2 := by decide
      rw [hcast]
      have hpred : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
      rw [hpred, Rat.mul_comm]
    by_cases hM1 : M = 1
    · let w : UnpackedFloat := .zero .positive
      refine ⟨w, by simp [w, CanonicalBinary64], rfl, trivial, ?_, ?_⟩
      · dsimp only [w]
        rw [unpackedRat_zero_pos, hM1]
        have hgap1 : dpLowerGap 1 E = rp2 E := by
          simpa [hM1] using hgapE
        rw [hgap1, rat_natCast_one, Rat.one_mul, Rat.sub_eq_add_neg,
          Rat.add_neg_cancel]
      · intro hMeven _
        rw [hM1] at hMeven
        exact absurd hMeven (by decide)
    · have hMgt1 : 2 ≤ M := by omega
      let w : UnpackedFloat := .finite .positive (M - 1) E (by omega)
      refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
      · right
        constructor
        · have hlt : M - 1 < 2 ^ 52 := by omega
          exact (Nat.log2_lt (n := M - 1) (by omega)).mpr hlt
        · exact hEeq
      · dsimp only [w]
        rw [unpackedRat_finite_pos, hgapE, value_pred_eq M E (by omega)]
      · intro hMeven hEven
        dsimp only [w] at hEven
        change (M - 1) % 2 = 0 at hEven
        have hodd := mod_two_pred_eq_one_of_even (m := M)
          (by omega : 1 < M) hMeven
        rw [hodd] at hEven
        exact absurd hEven (by decide)

private theorem canonical_succ_exists {M : Nat} {E : Int} (hM : 0 < M)
    (hshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074)))
    (hnotmax : ¬ (M = 2 ^ 53 - 1 ∧ E = 971)) :
    ∃ w : UnpackedFloat,
      CanonicalBinary64 w ∧ w.isFinite = true ∧ unpackedNonneg w ∧
      unpackedRat w = (M : Rat) * rp2 E + rp2 E ∧
      (M % 2 = 0 → ¬ unpackedEven w) := by
  have hMlt53 : M < 2 ^ 53 := canonical_finite_lt_two_pow53 hM hshape
  by_cases hmax : M = 2 ^ 53 - 1
  · have hEnep : E ≠ 971 := by
      intro hE
      exact hnotmax ⟨hmax, hE⟩
    have hnorm : M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971 := by
      rcases hshape with h | h
      · exact h
      · exfalso
        have hMlog52 : (2 ^ 53 - 1).log2 = 52 :=
          nat_log2_eq_of_bounds (by decide) (by decide) (by decide)
        rw [hmax] at h
        have hg := h.1
        rw [hMlog52] at hg
        omega
    have hEle : E ≤ 970 := by omega
    have hEge : (-1074 : Int) ≤ E := hnorm.2.1
    let w : UnpackedFloat :=
      .finite .positive (2 ^ 52) (E + 1) (by decide)
    refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
    · left
      refine ⟨?_, by omega, by omega⟩
      exact nat_log2_eq_of_bounds (by decide) (by decide) (by decide)
    · dsimp only [w]
      rw [unpackedRat_finite_pos, hmax]
      have hs : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
      rw [hs, value_pred_eq (2 ^ 53) E (by decide)]
      rw [Rat.sub_add_cancel]
      have h53R : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul, rat_natCast_two]
      rw [h53R]
      exact rat_mul_two_comm ((2 ^ 52 : Nat) : Rat) (rp2 E)
    · intro hMeven _
      rw [hmax] at hMeven
      exact absurd hMeven (by decide)
  · have hMlt : M + 1 < 2 ^ 53 := by
      have hle : M ≤ 2 ^ 53 - 1 := by omega
      have hne : M ≠ 2 ^ 53 - 1 := hmax
      omega
    let w : UnpackedFloat := .finite .positive (M + 1) E (by omega)
    refine ⟨w, ?_, rfl, trivial, ?_, ?_⟩
    · rcases hshape with hnorm | hsub
      · left
        refine ⟨?_, hnorm.2.1, hnorm.2.2⟩
        have hMge : 2 ^ 52 ≤ M :=
          ((Nat.log2_eq_iff (by omega)).mp hnorm.1).1
        have hge : 2 ^ 52 ≤ M + 1 := by omega
        have hlt : M + 1 < 2 ^ (52 + 1) := by omega
        exact nat_log2_eq_of_bounds (by omega) hge hlt
      · have hltM : M < 2 ^ 52 :=
          (Nat.log2_lt (n := M) (by omega)).mp hsub.1
        by_cases hEq : M + 1 = 2 ^ 52
        · left
          refine ⟨?_, by omega, by omega⟩
          rw [hEq]
          exact nat_log2_eq_of_bounds (by decide) (by decide) (by decide)
        · right
          constructor
          · have hlt : M + 1 < 2 ^ 52 := by omega
            exact (Nat.log2_lt (n := M + 1) (by omega)).mpr hlt
          · exact hsub.2
    · dsimp only [w]
      rw [unpackedRat_finite_pos]
      exact (value_succ_eq M E).symm
    · intro hMeven hEven
      dsimp only [w] at hEven
      change (M + 1) % 2 = 0 at hEven
      have hmod := mod_two_succ_ne_zero hMeven
      exact hmod hEven

private theorem dpLowerGap_lt_value_of_even {M : Nat} {E : Int} (hM : 0 < M)
    (heven : M % 2 = 0) : dpLowerGap M E < (M : Rat) * rp2 E := by
  have hmm_le : dpLowerMm M E ≤ 1 := by
    unfold dpLowerMm
    split <;> omega
  have hcoef_le : ((1 + dpLowerMm M E : Nat) : Rat) ≤ 2 := by
    have hnat : (1 + dpLowerMm M E : Nat) ≤ 2 := by omega
    rw [← rat_natCast_two]
    exact Rat.natCast_le_natCast.mpr hnat
  have hM2 : 2 ≤ M := by
    rcases Nat.lt_or_ge M 2 with hlt | hge
    · have hM1 : M = 1 := by omega
      rw [hM1] at heven
      exact absurd heven (by decide)
    · exact hge
  have hMcoef : (4 : Rat) ≤ (M : Rat) * 2 := by
    have hMge4 : 4 ≤ M * 2 := by omega
    have hcast : ((4 : Nat) : Rat) ≤ ((M * 2 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hMge4
    rw [Rat.natCast_mul, rat_natCast_two] at hcast
    exact hcast
  have hcoef_lt : ((1 + dpLowerMm M E : Nat) : Rat) < (M : Rat) * 2 := by
    exact rat_lt_of_le_of_lt hcoef_le
      (rat_lt_of_lt_of_le (by decide : (2 : Rat) < 4) hMcoef)
  unfold dpLowerGap
  have hpow : rp2 E = rp2 (E - 1) * 2 := rp2_pred E
  rw [hpow, ← Rat.mul_assoc, Rat.mul_comm (M : Rat) (rp2 (E - 1)),
    Rat.mul_assoc, Rat.mul_comm (rp2 (E - 1)) ((M : Rat) * 2)]
  exact Rat.mul_lt_mul_of_pos_right hcoef_lt (rp2_pos (E - 1))

private theorem rat_dist_le_of_mid_left {r V W Lh : Rat}
    (hW : W + Lh + Lh ≤ V) (hr : V - Lh ≤ r) (hLh : 0 < Lh) :
    (r - V).abs ≤ (r - W).abs := by
  have hWr : W ≤ r := by grind
  by_cases hVr : V ≤ r
  · have h1 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
    have h2 : (r - W).abs = r - W := Rat.abs_of_nonneg (by grind)
    rw [h1, h2]
    grind
  · have hrV : r ≤ V := Rat.le_of_lt (Rat.not_le.mp hVr)
    have h1 : (r - V).abs = V - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    have h2 : (r - W).abs = r - W := Rat.abs_of_nonneg (by grind)
    rw [h1, h2]
    grind

private theorem rat_dist_le_of_mid_right {r V W Uh : Rat}
    (hW : V + Uh + Uh ≤ W) (hr : r ≤ V + Uh) (hUh : 0 < Uh) :
    (r - V).abs ≤ (r - W).abs := by
  have hVW : V ≤ W := by grind
  have hrW : r ≤ W := by grind
  by_cases hVr : V ≤ r
  · have h1 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
    have h2 : (r - W).abs = W - r := by
      rw [Rat.abs_of_nonpos (by grind : r - W ≤ 0), Rat.neg_sub]
    rw [h1, h2]
    grind
  · have hrV : r ≤ V := Rat.le_of_lt (Rat.not_le.mp hVr)
    have h1 : (r - V).abs = V - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    have h2 : (r - W).abs = W - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    rw [h1, h2]
    grind

private theorem rat_dist_lt_pred {r V Lh : Rat}
    (hr : r < V - Lh) (hLh : 0 < Lh) :
    (r - (V - Lh - Lh)).abs < (r - V).abs := by
  by_cases hWr : r ≤ V - Lh - Lh
  · have h1 : (r - (V - Lh - Lh)).abs = (V - Lh - Lh) - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    have h2 : (r - V).abs = V - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    rw [h1, h2]
    grind
  · have hWlt : V - Lh - Lh < r := Rat.not_le.mp hWr
    have hrV : r ≤ V := by grind
    have h1 : (r - (V - Lh - Lh)).abs = r - (V - Lh - Lh) :=
      Rat.abs_of_nonneg (by grind)
    have h2 : (r - V).abs = V - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    rw [h1, h2]
    grind

private theorem rat_dist_lt_succ {r V Uh : Rat}
    (hr : V + Uh < r) (hUh : 0 < Uh) :
    (r - (V + Uh + Uh)).abs < (r - V).abs := by
  by_cases hrW : r ≤ V + Uh + Uh
  · have h1 : (r - (V + Uh + Uh)).abs = (V + Uh + Uh) - r := by
      rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
    have h2 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
    rw [h1, h2]
    grind
  · have hWlt : V + Uh + Uh < r := Rat.not_le.mp hrW
    have h1 : (r - (V + Uh + Uh)).abs = r - (V + Uh + Uh) :=
      Rat.abs_of_nonneg (by grind)
    have h2 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
    rw [h1, h2]
    grind

private theorem rat_dist_close_left {r V W Lh : Rat}
    (hWlt : W < V) (hW : W + Lh + Lh ≤ V) (hr : V - Lh ≤ r)
    (hLh : 0 < Lh) (hclose : (r - W).abs ≤ (r - V).abs) :
    W + Lh + Lh = V ∧ r = V - Lh := by
  have hle : (r - V).abs ≤ (r - W).abs :=
    rat_dist_le_of_mid_left hW hr hLh
  have heq : (r - V).abs = (r - W).abs := Rat.le_antisymm hle hclose
  have hWr : W ≤ r := by grind
  have hVgt : r < V := by
    by_cases hVr : V ≤ r
    · have h1 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
      have h2 : (r - W).abs = r - W := Rat.abs_of_nonneg (by grind)
      rw [h1, h2] at heq
      grind
    · exact Rat.not_le.mp hVr
  have h1 : (r - V).abs = V - r := by
    rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
  have h2 : (r - W).abs = r - W := Rat.abs_of_nonneg (by grind)
  rw [h1, h2] at heq
  have hWeq : W = V - Lh - Lh := by grind
  have hReq : r = V - Lh := by grind
  exact ⟨by rw [hWeq]; rw [Rat.sub_add_cancel, Rat.sub_add_cancel], hReq⟩

private theorem rat_dist_close_right {r V W Uh : Rat}
    (hWgt : V < W) (hW : V + Uh + Uh ≤ W) (hr : r ≤ V + Uh)
    (hUh : 0 < Uh) (hclose : (r - W).abs ≤ (r - V).abs) :
    W = V + Uh + Uh ∧ r = V + Uh := by
  have hle : (r - V).abs ≤ (r - W).abs :=
    rat_dist_le_of_mid_right hW hr hUh
  have heq : (r - V).abs = (r - W).abs := Rat.le_antisymm hle hclose
  have hVgt : V < r := by
    by_cases hlt : V < r
    · exact hlt
    · exfalso
      have hrV : r ≤ V := Rat.not_lt.mp hlt
      have h1 : (r - V).abs = V - r := by
        rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
      have h2 : (r - W).abs = W - r := by
        rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
      have hstrict : (r - V).abs < (r - W).abs := by
        rw [h1, h2]
        grind
      rw [heq] at hstrict
      exact Rat.lt_irrefl hstrict
  have hrW : r < W := by grind
  have h1 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
  have h2 : (r - W).abs = W - r := by
    rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
  rw [h1, h2] at heq
  have hWeq : W = V + Uh + Uh := by grind
  have hReq : r = V + Uh := by grind
  exact ⟨hWeq, hReq⟩

private theorem rp2_add_two_eq (k : Int) :
    rp2 (k + 2) = rp2 k * 4 := by
  have h1 : rp2 (k + 2) = rp2 (k + 1) * 2 := by
    have h := rp2_succ (k + 1)
    have hk : k + 1 + 1 = k + 2 := by omega
    rwa [hk] at h
  have h2 : rp2 (k + 1) = rp2 k * 2 := rp2_succ k
  rw [h1, h2, Rat.mul_assoc]
  have hfour : (2 : Rat) * 2 = 4 := rat_two_mul_two
  rw [hfour]

private theorem rat_four_mul_swap (a b : Rat) : ((4 : Rat) * a) * b = a * (b * 4) := by
  rw [Rat.mul_comm (4 : Rat) a, Rat.mul_assoc, Rat.mul_comm (4 : Rat) b]

private theorem rat_mul_four_add_two (A r : Rat) :
    A * (r * 4) + r * 2 = ((4 : Rat) * A + 2) * r := by
  have h1 : A * (r * 4) = ((4 : Rat) * A) * r := by
    rw [<- Rat.mul_assoc A r 4, Rat.mul_comm (A * r) 4,
      <- Rat.mul_assoc (4 : Rat) A r]
  rw [h1, Rat.mul_comm r 2, <- Rat.add_mul]

private def overflowBoundaryRatDP : Rat :=
    ((2 ^ 55 - 2 : Nat) : Rat) * rp2 969

private theorem overflowBoundary_toRatDP :
    exactRatToRat overflowBoundary = overflowBoundaryRatDP := by
  unfold overflowBoundary overflowBoundaryRatDP
  rw [exactBinaryScaled_toRat, int_ofNat_cast_rat]

private theorem maxfinite_hi_eq_overflow :
    (((2 ^ 53 - 1 : Nat) : Rat) * rp2 (971 : Int) +
      dpUpperHalf (971 : Int)) = overflowBoundaryRatDP := by
  unfold dpUpperHalf overflowBoundaryRatDP
  have h970 : rp2 (970 : Int) = rp2 969 * 2 := by
    have h := rp2_succ (969 : Int)
    have h' : (969 : Int) + 1 = 970 := by decide
    rwa [h'] at h
  have h971 : rp2 (971 : Int) = rp2 970 * 2 := by
    have h := rp2_succ (970 : Int)
    have h' : (970 : Int) + 1 = 971 := by decide
    rwa [h'] at h
  have hmul4 : (rp2 (969 : Int) * 2) * 2 = rp2 969 * 4 := by
    rw [Rat.mul_assoc]
    have hfour : (2 : Rat) * 2 = 4 := rat_two_mul_two
    rw [hfour]
  have h971sub : (971 : Int) - 1 = 970 := by decide
  rw [h971sub, h971, h970, hmul4, rat_mul_four_add_two]
  have hcoef : ((4 : Rat) * ((2 ^ 53 - 1 : Nat) : Rat) + 2) =
      ((2 ^ 55 - 2 : Nat) : Rat) := by
    have hnat : 4 * (2 ^ 53 - 1) + 2 = 2 ^ 55 - 2 := by decide
    rw [<- hnat]
    rw [Rat.natCast_add, Rat.natCast_mul, rat_natCast_two]
    have h4 : ((4 : Nat) : Rat) = 4 := by decide
    rw [h4]
  rw [hcoef]

private theorem nearestEvenRat_of_cell {M : Nat} {E : Int} {hM : 0 < M}
    (hMshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074)))
    {r : Rat}
    (hcell : ((M : Rat) * rp2 E - dpLowerHalf M E < r ∧
        r < (M : Rat) * rp2 E + dpUpperHalf E) ∨
      ((M : Rat) * rp2 E - dpLowerHalf M E = r ∧ M % 2 = 0) ∨
      ((M : Rat) * rp2 E + dpUpperHalf E = r ∧ M % 2 = 0)) :
    NearestEvenRat r (.finite .positive M E hM) := by
  let V : Rat := (M : Rat) * rp2 E
  let Lh : Rat := dpLowerHalf M E
  let Uh : Rat := dpUpperHalf E
  have hcell' : (V - Lh < r ∧ r < V + Uh) ∨
      (V - Lh = r ∧ M % 2 = 0) ∨ (V + Uh = r ∧ M % 2 = 0) := hcell
  have hLh : 0 < Lh := dpLowerHalf_pos M E
  have hUh : 0 < Uh := dpUpperHalf_pos E
  have hVpos : 0 < V := Rat.mul_pos (Rat.natCast_pos.mpr hM) (rp2_pos E)
  have hlow : Lh + Lh ≤ V := dpLowerHalf_add_le_value M E hM
  have hgeLo : V - Lh ≤ r := by
    rcases hcell' with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Rat.le_of_lt h.1
    · rw [h]; exact Rat.le_refl
    · rw [← h]; grind
  have hleHi : r ≤ V + Uh := by
    rcases hcell' with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Rat.le_of_lt h.2
    · rw [← h]; grind
    · rw [h]; exact Rat.le_refl
  have hEvenLo : V - Lh = r -> M % 2 = 0 := by
    intro he
    rcases hcell' with h | ⟨_, heven⟩ | ⟨h2, _⟩
    · rw [he] at h
      exfalso
      exact Rat.lt_irrefl h.1
    · exact heven
    · exfalso
      have hsum : Lh + Uh = 0 := by grind
      grind
  have hEvenHi : V + Uh = r -> M % 2 = 0 := by
    intro he
    rcases hcell' with h | ⟨h2, _⟩ | ⟨_, heven⟩
    · rw [he] at h
      exfalso
      exact Rat.lt_irrefl h.2
    · exfalso
      have hsum : Lh + Uh = 0 := by grind
      grind
    · exact heven
  have hVlt2r : V < r + r := by
    rcases hcell' with ⟨h1, _⟩ | ⟨he, heven⟩ | ⟨he, _⟩
    · grind
    · have hstrict := dpLowerGap_lt_value_of_even (M := M) (E := E) hM heven
      rw [dpLowerGap_eq_add] at hstrict
      rw [<- he]
      grind
    · rw [<- he]
      grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show CanonicalBinary64 (.finite .positive M E hM)
    exact hMshape
  · rfl
  · trivial
  · intro v hvc hvf hvn
    change (r - V).abs ≤ (r - unpackedRat v).abs
    rcases dp_canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, e, hn, hv, hshape⟩
    · rw [hv0]
      change (r - V).abs ≤ (r - (0 : Rat)).abs
      have hrpos : 0 < r := by grind
      have h1 : (r - (0 : Rat)).abs = r := by
        have hzero : r - (0 : Rat) = r := by grind
        rw [hzero, Rat.abs_of_nonneg (Rat.le_of_lt hrpos)]
      rw [h1]
      by_cases hVr : V ≤ r
      · have h2 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
        rw [h2]
        grind
      · have hrV : r ≤ V := Rat.le_of_lt (Rat.not_le.mp hVr)
        have h2 : (r - V).abs = V - r := by
          rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
        rw [h2]
        grind
    · rw [hv]
      change (r - V).abs ≤ (r - (n : Rat) * rp2 e).abs
      let W : Rat := (n : Rat) * rp2 e
      change (r - V).abs ≤ (r - W).abs
      by_cases hleWV : W ≤ V
      · by_cases heq : W = V
        · rw [heq]
          exact Rat.le_refl
        · have hWlt : W < V := Rat.lt_of_le_of_ne hleWV heq
          have hbound := dp_canonical_lt_lower_bound hM hMshape hn hshape hWlt
          rw [dpLowerGap_eq_add] at hbound
          have hb : W ≤ V - (Lh + Lh) := by simpa [V, W] using hbound
          have hWle : W + Lh + Lh ≤ V := by
            have h' := (Rat.le_sub_iff).mp hb
            rwa [<- Rat.add_assoc] at h'
          exact rat_dist_le_of_mid_left hWle hgeLo hLh
      · have hVW : V < W := Rat.not_le.mp hleWV
        have hbound := dp_canonical_gt_upper_bound hM hMshape hn hshape hVW
        have hWge : V + Uh + Uh ≤ W := by
          have hb := hbound
          have hsum : V + (Uh + Uh) = V + rp2 E := by
            rw [rp2_eq_dpUpperHalf_add E]
          rw [Rat.add_assoc]
          rw [hsum]
          simpa [V, W] using hb
        exact rat_dist_le_of_mid_right hWge hleHi hUh
  · intro v hvc hvf hvn hclose
    change (r - unpackedRat v).abs ≤ (r - V).abs at hclose
    rcases dp_canonical_nonneg_cases hvc hvf hvn with hv0 | ⟨n, e, hn, hv, hshape⟩
    · rw [hv0] at hclose
      change (r - (0 : Rat)).abs ≤ (r - V).abs at hclose
      have hrpos : 0 < r := by grind
      have h1 : (r - (0 : Rat)).abs = r := by
        have hzero : r - (0 : Rat) = r := by grind
        rw [hzero, Rat.abs_of_nonneg (Rat.le_of_lt hrpos)]
      have hstrict : (r - V).abs < (r - (0 : Rat)).abs := by
        rw [h1]
        by_cases hVr : V ≤ r
        · have h2 : (r - V).abs = r - V := Rat.abs_of_nonneg (by grind)
          rw [h2]
          grind
        · have hrV : r ≤ V := Rat.le_of_lt (Rat.not_le.mp hVr)
          have h2 : (r - V).abs = V - r := by
            rw [Rat.abs_of_nonpos (by grind), Rat.neg_sub]
          rw [h2]
          grind
      exfalso
      exact (Rat.not_le.mpr hstrict) hclose
    · rw [hv] at hclose
      change (r - (n : Rat) * rp2 e).abs ≤ (r - V).abs at hclose
      let W : Rat := (n : Rat) * rp2 e
      change (r - W).abs ≤ (r - V).abs at hclose
      have hvcanon : CanonicalBinary64 (.finite .positive n e hn) := by
        unfold CanonicalBinary64
        exact hshape
      have hvW : unpackedRat v = W := by
        rw [hv]
        exact unpackedRat_finite_pos n e hn
      by_cases hleWV : W ≤ V
      · by_cases heq : W = V
        · left
          rw [hv]
          have hMcanon : CanonicalBinary64 (.finite .positive M E hM) := by
            unfold CanonicalBinary64
            exact hMshape
          have hval : unpackedRat (.finite .positive M E hM) =
              unpackedRat (.finite .positive n e hn) := by
            rw [unpackedRat_finite_pos, unpackedRat_finite_pos]
            exact heq.symm
          exact canonical_value_inj hMcanon hvcanon rfl rfl trivial trivial hval
        · have hWlt : W < V := Rat.lt_of_le_of_ne hleWV heq
          have hbound := dp_canonical_lt_lower_bound hM hMshape hn hshape hWlt
          rw [dpLowerGap_eq_add] at hbound
          have hb : W ≤ V - (Lh + Lh) := by simpa [V, W] using hbound
          have hWle : W + Lh + Lh ≤ V := by
            have h' := (Rat.le_sub_iff).mp hb
            rwa [<- Rat.add_assoc] at h'
          have hres := rat_dist_close_left hWlt hWle hgeLo hLh hclose
          have heven : M % 2 = 0 := hEvenLo hres.2.symm
          refine Or.inr ⟨?_, ?_⟩
          · change M % 2 = 0
            exact heven
          · obtain ⟨w, hwcan, hwfin, hwnn, hwval, hwodd⟩ :=
              canonical_pred_exists hM hMshape
            have hsum : W + (Lh + Lh) = V := by
              rw [<- Rat.add_assoc]
              exact hres.1
            have hWval : W = V - (Lh + Lh) := by
              calc W = (W + (Lh + Lh)) - (Lh + Lh) := by rw [Rat.add_sub_cancel]
                _ = V - (Lh + Lh) := by rw [hsum]
            have hvw : v = w := by
              apply canonical_value_inj hvc hwcan hvf hwfin hvn hwnn
              rw [hvW, hwval, dpLowerGap_eq_add]
              exact hWval
            rw [hvw]
            exact hwodd heven
      · have hVW : V < W := Rat.not_le.mp hleWV
        have hbound := dp_canonical_gt_upper_bound hM hMshape hn hshape hVW
        have hWge : V + Uh + Uh ≤ W := by
          have hb := hbound
          have hsum : V + (Uh + Uh) = V + rp2 E := by
            rw [rp2_eq_dpUpperHalf_add E]
          rw [Rat.add_assoc]
          rw [hsum]
          simpa [V, W] using hb
        have hres := rat_dist_close_right hVW hWge hleHi hUh hclose
        have heven : M % 2 = 0 := hEvenHi hres.2.symm
        have hnotmax : ¬ (M = 2 ^ 53 - 1 ∧ E = 971) := by
          rintro ⟨hMmax, _⟩
          rw [hMmax] at heven
          exact absurd heven (by decide)
        obtain ⟨w, hwcan, hwfin, hwnn, hwval, hwodd⟩ :=
          canonical_succ_exists hM hMshape hnotmax
        have hwval' : unpackedRat w = V + Uh + Uh := by
          have h1 : unpackedRat w = V + rp2 E := by simpa [V] using hwval
          rw [h1, rp2_eq_dpUpperHalf_add, <- Rat.add_assoc]
        have hvalvw : unpackedRat v = unpackedRat w := by
          rw [hvW, hres.1, hwval']
        have hvw : v = w := by
          apply canonical_value_inj hvc hwcan hvf hwfin hvn hwnn
          exact hvalvw
        refine Or.inr ⟨?_, ?_⟩
        · change M % 2 = 0
          exact heven
        · rw [hvw]
          exact hwodd heven

private theorem cell_of_nearestEvenRat {M : Nat} {E : Int} {hM : 0 < M}
    (hMshape : ((M.log2 = 52 ∧ (-1074 : Int) ≤ E ∧ E ≤ 971) ∨
      (M.log2 < 52 ∧ E = -1074)))
    {r : Rat}
    (hNE : NearestEvenRat r (.finite .positive M E hM))
    (hrlt : r < overflowBoundaryRatDP) :
    ((M : Rat) * rp2 E - dpLowerHalf M E < r ∧
        r < (M : Rat) * rp2 E + dpUpperHalf E) ∨
      ((M : Rat) * rp2 E - dpLowerHalf M E = r ∧ M % 2 = 0) ∨
      ((M : Rat) * rp2 E + dpUpperHalf E = r ∧ M % 2 = 0) := by
  let V : Rat := (M : Rat) * rp2 E
  let Lh : Rat := dpLowerHalf M E
  let Uh : Rat := dpUpperHalf E
  have hLh : 0 < Lh := dpLowerHalf_pos M E
  have hUh : 0 < Uh := dpUpperHalf_pos E
  have hNEmin := hNE.2.2.2.1
  have hNEclose := hNE.2.2.2.2
  have hgeLo : V - Lh ≤ r := by
    apply Classical.byContradiction
    intro hnot
    have hlt : r < V - Lh := Rat.not_le.mp hnot
    obtain ⟨w, hwcan, hwfin, hwnn, hwval, _⟩ := canonical_pred_exists hM hMshape
    have hWval : unpackedRat w = V - Lh - Lh := by
      have h1 : unpackedRat w = V - (Lh + Lh) := by
        rw [hwval, dpLowerGap_eq_add]
      have h2 : V - (Lh + Lh) = V - Lh - Lh := by grind
      rwa [h2] at h1
    have hmin := hNEmin w hwcan hwfin hwnn
    change (r - V).abs ≤ (r - unpackedRat w).abs at hmin
    have hdist : (r - unpackedRat w).abs < (r - V).abs := by
      rw [hWval]
      exact rat_dist_lt_pred hlt hLh
    exact (Rat.not_le.mpr hdist) hmin
  have hleHi : r ≤ V + Uh := by
    apply Classical.byContradiction
    intro hnot
    have hgt : V + Uh < r := Rat.not_le.mp hnot
    by_cases hmax : M = 2 ^ 53 - 1 ∧ E = 971
    · exfalso
      have hhi : V + Uh = overflowBoundaryRatDP := by
        simpa [V, Uh, hmax.1, hmax.2] using maxfinite_hi_eq_overflow
      rw [hhi] at hgt
      have hcontra : overflowBoundaryRatDP < overflowBoundaryRatDP :=
        rat_lt_trans hgt hrlt
      exact Rat.lt_irrefl hcontra
    · obtain ⟨w, hwcan, hwfin, hwnn, hwval, _⟩ :=
        canonical_succ_exists hM hMshape hmax
      have hWval : unpackedRat w = V + Uh + Uh := by
        have h1 : unpackedRat w = V + rp2 E := by simpa [V] using hwval
        have h2 : unpackedRat w = V + (Uh + Uh) := by
          rw [h1, rp2_eq_dpUpperHalf_add E]
        rw [h2, <- Rat.add_assoc]
      have hmin := hNEmin w hwcan hwfin hwnn
      change (r - V).abs ≤ (r - unpackedRat w).abs at hmin
      have hdist : (r - unpackedRat w).abs < (r - V).abs := by
        rw [hWval]
        exact rat_dist_lt_succ hgt hUh
      exact (Rat.not_le.mpr hdist) hmin
  have hEvenLo : V - Lh = r -> M % 2 = 0 := by
    intro heq
    obtain ⟨w, hwcan, hwfin, hwnn, hwval, hwodd⟩ := canonical_pred_exists hM hMshape
    have hWval : unpackedRat w = V - Lh - Lh := by
      have h1 : unpackedRat w = V - (Lh + Lh) := by
        rw [hwval, dpLowerGap_eq_add]
      have h2 : V - (Lh + Lh) = V - Lh - Lh := by grind
      rwa [h2] at h1
    have hdist : (r - unpackedRat w).abs ≤ (r - V).abs := by
      rw [hWval]
      have hreq : r = V - Lh := heq.symm
      rw [hreq]
      have h1 : (V - Lh) - (V - Lh - Lh) = Lh := by grind
      have h2 : (V - Lh) - V = -Lh := by grind
      rw [h1, h2, Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt hLh)]
      exact Rat.le_refl
    rcases hNEclose w hwcan hwfin hwnn hdist with huv | ⟨heven, _⟩
    · exfalso
      have hvalEq := congrArg unpackedRat huv
      rw [unpackedRat_finite_pos, hwval, dpLowerGap_eq_add] at hvalEq
      change V = V - (Lh + Lh) at hvalEq
      grind
    · exact heven
  have hEvenHi : V + Uh = r -> M % 2 = 0 := by
    intro heq
    by_cases hmax : M = 2 ^ 53 - 1 ∧ E = 971
    · exfalso
      have hhi : V + Uh = overflowBoundaryRatDP := by
        simpa [V, Uh, hmax.1, hmax.2] using maxfinite_hi_eq_overflow
      have hrEq : r = overflowBoundaryRatDP := by
        rw [<- heq, hhi]
      rw [hrEq] at hrlt
      exact Rat.lt_irrefl hrlt
    · obtain ⟨w, hwcan, hwfin, hwnn, hwval, hwodd⟩ :=
        canonical_succ_exists hM hMshape hmax
      have hWval : unpackedRat w = V + Uh + Uh := by
        have h1 : unpackedRat w = V + rp2 E := by simpa [V] using hwval
        have h2 : unpackedRat w = V + (Uh + Uh) := by
          rw [h1, rp2_eq_dpUpperHalf_add E]
        rw [h2, <- Rat.add_assoc]
      have hdist : (r - unpackedRat w).abs ≤ (r - V).abs := by
        rw [hWval]
        have hreq : r = V + Uh := heq.symm
        rw [hreq]
        have h1 : (V + Uh) - (V + Uh + Uh) = -Uh := by grind
        have h2 : (V + Uh) - V = Uh := by grind
        rw [h1, h2, Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt hUh)]
        exact Rat.le_refl
      rcases hNEclose w hwcan hwfin hwnn hdist with huv | ⟨heven, _⟩
      · exfalso
        have hvalEq := congrArg unpackedRat huv
        rw [unpackedRat_finite_pos, hwval] at hvalEq
        change V = V + rp2 E at hvalEq
        have hpos := rp2_pos E
        grind
      · exact heven
  by_cases hEqLo : V - Lh = r
  · right
    left
    exact ⟨hEqLo, hEvenLo hEqLo⟩
  · have hstrictLo : V - Lh < r := Rat.lt_of_le_of_ne hgeLo hEqLo
    by_cases hEqHi : V + Uh = r
    · right
      right
      exact ⟨hEqHi, hEvenHi hEqHi⟩
    · left
      have hstrictHi : r < V + Uh :=
        Rat.lt_of_le_of_ne hleHi (fun h => hEqHi h.symm)
      exact ⟨hstrictLo, hstrictHi⟩

private theorem decode_dpLowerMm_eq_true (bits : UInt64) :
    dpLowerMm (zigDecodeFiniteF64 bits).m2
      ((zigDecodeFiniteF64 bits).e2 + 2) =
      zigTrueMmShift (zigDecodeFiniteF64 bits) := by
  have hdec : (zigDecodeFiniteF64 bits).m2 =
      (if zigIeeeExponent bits = 0 then zigIeeeMantissa bits
        else 2 ^ 52 + zigIeeeMantissa bits) := rfl
  have hdecE : (zigDecodeFiniteF64 bits).e2 + 2 =
      (if zigIeeeExponent bits = 0 then (-1076 : Int)
        else ((zigIeeeExponent bits : Nat) : Int) - 1077) + 2 := rfl
  have htrue : zigTrueMmShift (zigDecodeFiniteF64 bits) =
      if zigIeeeMantissa bits = 0 ∧ 2 ≤ zigIeeeExponent bits then 0 else 1 := rfl
  rw [hdec, hdecE, htrue]
  unfold dpLowerMm
  by_cases he : zigIeeeExponent bits = 0
  · have hleftFalse : ¬
        ((if zigIeeeExponent bits = 0 then zigIeeeMantissa bits
          else 2 ^ 52 + zigIeeeMantissa bits) = 2 ^ 52 ∧
          (-1073 : Int) ≤
            (if zigIeeeExponent bits = 0 then (-1076 : Int)
              else ((zigIeeeExponent bits : Nat) : Int) - 1077) + 2) := by
      intro h
      simp [he] at h
    have hrightFalse : ¬ (zigIeeeMantissa bits = 0 ∧
        2 ≤ zigIeeeExponent bits) := by
      intro h
      rw [he] at h
      have h2 := h.2
      omega
    rw [if_neg hleftFalse, if_neg hrightFalse]
  · simp [he]
    have hleftIff : ((zigIeeeMantissa bits = 0 ∧
        (-1073 : Int) ≤ ((zigIeeeExponent bits : Nat) : Int) - 1077 + 2) ↔
        (zigIeeeMantissa bits = 0 ∧ 2 ≤ zigIeeeExponent bits)) := by
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · omega
        · omega
      · rintro ⟨h1, h2⟩
        constructor
        · omega
        · omega
    by_cases hc : zigIeeeMantissa bits = 0 ∧ 2 ≤ zigIeeeExponent bits
    · have hL := hleftIff.mpr hc
      rw [if_pos hL, if_pos hc]
    · have hL : ¬ (zigIeeeMantissa bits = 0 ∧
          (-1073 : Int) ≤ ((zigIeeeExponent bits : Nat) : Int) - 1077 + 2) :=
        fun h => hc (hleftIff.mp h)
      rw [if_neg hL, if_neg hc]

private theorem lower_coeff_eq {M : Nat} {mm : Nat} (hM : 0 < M) (hmm : mm ≤ 1) :
    ((4 * M - 1 - mm : Nat) : Rat) =
      (4 : Rat) * (M : Rat) - ((1 + mm : Nat) : Rat) := by
  have hsubNat : 4 * M - 1 - mm = 4 * M - (1 + mm) := by omega
  rw [hsubNat]
  have hle : 1 + mm ≤ 4 * M := by omega
  have hInt : ((4 * M - (1 + mm) : Nat) : Int) =
      ((4 * M : Nat) : Int) - ((1 + mm : Nat) : Int) :=
    Int.natCast_sub hle
  have hcast : (((4 * M - (1 + mm) : Nat) : Int) : Rat) =
      (((4 * M : Nat) : Int) : Rat) - (((1 + mm : Nat) : Int) : Rat) := by
    rw [hInt, Rat.intCast_sub]
  calc ((4 * M - (1 + mm) : Nat) : Rat)
      = (((4 * M - (1 + mm) : Nat) : Int) : Rat) := (Rat.intCast_natCast _).symm
    _ = (((4 * M : Nat) : Int) : Rat) - (((1 + mm : Nat) : Int) : Rat) := hcast
    _ = ((4 * M : Nat) : Rat) - ((1 + mm : Nat) : Rat) := by
        rw [Rat.intCast_natCast, Rat.intCast_natCast]
    _ = (4 : Rat) * (M : Rat) - ((1 + mm : Nat) : Rat) := by
        rw [Rat.natCast_mul]
        have h4 : ((4 : Nat) : Rat) = 4 := by decide
        rw [h4]

private theorem upper_coeff_eq (M : Nat) :
    ((4 * M + 2 : Nat) : Rat) = (4 : Rat) * (M : Rat) + 2 := by
  rw [Rat.natCast_add, Rat.natCast_mul, rat_natCast_two]
  have h4 : ((4 : Nat) : Rat) = 4 := by decide
  rw [h4]

private theorem trueInterval_lower_toRat (d : ZigDecodedF64)
    (hM : 0 < d.m2)
    (hmm : dpLowerMm d.m2 (d.e2 + 2) = zigTrueMmShift d) :
    exactRatToRat (exactBinaryScaled
      (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2) =
      (d.m2 : Rat) * rp2 (d.e2 + 2) -
        dpLowerHalf d.m2 (d.e2 + 2) := by
  let M := d.m2
  let E := d.e2 + 2
  let r := rp2 d.e2
  have hmm_le : dpLowerMm M E ≤ 1 := by
    unfold dpLowerMm
    split <;> omega
  rw [← hmm]
  rw [exactBinaryScaled_toRat, int_ofNat_cast_rat]
  rw [lower_coeff_eq (M := M) (mm := dpLowerMm M E) hM hmm_le]
  have hr4 : rp2 E = r * 4 := by
    dsimp only [E, r]
    exact rp2_add_two_eq d.e2
  rw [hr4]
  unfold dpLowerHalf
  have hE2 : E - 2 = d.e2 := by
    dsimp only [E]
    omega
  rw [hE2]
  rw [rat_sub_mul, rat_four_mul_swap M r]

private theorem trueInterval_upper_toRat (d : ZigDecodedF64) :
    exactRatToRat (exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2) =
      (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) := by
  let M := d.m2
  let E := d.e2 + 2
  let r := rp2 d.e2
  rw [exactBinaryScaled_toRat, int_ofNat_cast_rat, upper_coeff_eq M]
  have hr4 : rp2 E = r * 4 := by
    dsimp only [E, r]
    exact rp2_add_two_eq d.e2
  rw [hr4]
  unfold dpUpperHalf
  have hE1 : E - 1 = d.e2 + 1 := by
    dsimp only [E]
    omega
  rw [hE1]
  have hr2 : rp2 (d.e2 + 1) = r * 2 := by
    dsimp only [r]
    exact rp2_succ d.e2
  rw [hr2]
  rw [Rat.add_mul, rat_four_mul_swap M r, Rat.mul_comm r 2]

private theorem exactBinary64IntervalContains_iff_cell (d : ZigDecodedF64)
    (m : Nat) (e : Int) (hM : 0 < d.m2)
    (hmm : dpLowerMm d.m2 (d.e2 + 2) = zigTrueMmShift d)
    (hacc : d.acceptBounds = decide (d.m2 % 2 = 0)) :
    ExactBinary64IntervalContains d m e <->
      (((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) <
          (m : Rat) * (10 : Rat) ^ e ∧
        (m : Rat) * (10 : Rat) ^ e <
          (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2)) ∨
       ((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) =
          (m : Rat) * (10 : Rat) ^ e ∧ d.m2 % 2 = 0) ∨
       ((d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) =
          (m : Rat) * (10 : Rat) ^ e ∧ d.m2 % 2 = 0)) := by
  let loE : ExactRat :=
    exactBinaryScaled (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2
  let hiE : ExactRat := exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2
  let vE : ExactRat := exactDecimalValue m e
  have hloDen : 0 < loE.2 := exactBinaryScaled_den_pos _ _
  have hhiDen : 0 < hiE.2 := exactBinaryScaled_den_pos _ _
  have hvDen : 0 < vE.2 := exactDecimalValue_den_pos m e
  have hloRat : exactRatToRat loE =
      (d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) :=
    trueInterval_lower_toRat d hM hmm
  have hhiRat : exactRatToRat hiE =
      (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) :=
    trueInterval_upper_toRat d
  have hvRat : exactRatToRat vE = (m : Rat) * (10 : Rat) ^ e :=
    exactDecimalValue_toRat m e
  have hLtLo : exactRatLt loE vE ↔
      ((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) <
        (m : Rat) * (10 : Rat) ^ e) := by
    rw [exactRatLt_iff_toRat_lt hloDen hvDen, hloRat, hvRat]
  have hLtHi : exactRatLt vE hiE ↔
      ((m : Rat) * (10 : Rat) ^ e <
        (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2)) := by
    rw [exactRatLt_iff_toRat_lt hvDen hhiDen, hvRat, hhiRat]
  have hEqLo : exactRatEq loE vE ↔
      ((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) =
        (m : Rat) * (10 : Rat) ^ e) := by
    rw [exactRatEq_iff_toRat_eq hloDen hvDen, hloRat, hvRat]
  have hEqHi : exactRatEq hiE vE ↔
      ((d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) =
        (m : Rat) * (10 : Rat) ^ e) := by
    rw [exactRatEq_iff_toRat_eq hhiDen hvDen, hhiRat, hvRat]
  have haccIff : d.acceptBounds = true ↔ d.m2 % 2 = 0 := by
    rw [hacc, decide_eq_true_eq]
  unfold ExactBinary64IntervalContains
  dsimp only
  change ((exactRatLt loE vE ∧ exactRatLt vE hiE) ∨
      (exactRatEq loE vE ∧ d.acceptBounds = true) ∨
      (exactRatEq hiE vE ∧ d.acceptBounds = true)) ↔
    (((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) <
        (m : Rat) * (10 : Rat) ^ e ∧
      (m : Rat) * (10 : Rat) ^ e <
        (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2)) ∨
     ((d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) =
        (m : Rat) * (10 : Rat) ^ e ∧ d.m2 % 2 = 0) ∨
     ((d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) =
        (m : Rat) * (10 : Rat) ^ e ∧ d.m2 % 2 = 0))
  simp only [hLtLo, hLtHi, hEqLo, hEqHi, haccIff]

private theorem unpackMantissa_toNat_bits (bits : UInt64) :
    (UnpackedFloat.unpackMantissa (spec := Format.binary64) bits.toBitVec).toNat =
      zigIeeeMantissa bits := by
  unfold zigIeeeMantissa UnpackedFloat.unpackMantissa
  rw [BitVec.extractLsb'_toNat]
  simp only [Format.binary64, UInt64.toNat_toBitVec, Nat.shiftRight_zero]

private theorem unpackSign_toNat_bits (bits : UInt64) :
    (UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec).toNat =
      (bits.toNat / 2 ^ 63) % 2 := by
  unfold UnpackedFloat.unpackSign
  rw [BitVec.extractLsb'_toNat]
  simp only [Format.binary64, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
private theorem sign_ofBitVec_unpack_mbits (bits : UInt64) :
    Sign.ofBitVec (UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec) =
      if zigIeeeSign bits then Sign.negative else Sign.positive := by
  have hto := unpackSign_toNat_bits bits
  have hzig : (zigIeeeSign bits = true) ↔
      ((bits.toNat / 2 ^ 63) % 2 = 1) := by
    unfold zigIeeeSign
    rw [decide_eq_true_eq]
  by_cases hs : zigIeeeSign bits = true
  · have hs1 : (bits.toNat / 2 ^ 63) % 2 = 1 := hzig.mp hs
    have hbne : UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec ≠ 0#1 := by
      intro hb
      have hz : (UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec).toNat = 0 := by
        rw [hb]
        decide
      rw [hto] at hz
      omega
    simp [hs, Sign.ofBitVec, hbne]
  · have hs0 : ¬ ((bits.toNat / 2 ^ 63) % 2 = 1) := fun h => hs (hzig.mpr h)
    have hto0 : (UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec).toNat = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (bits.toNat / 2 ^ 63) with h0 | h1
      · rw [h0] at hto
        exact hto
      · exact absurd h1 hs0
    have hb0 : UnpackedFloat.unpackSign (spec := Format.binary64) bits.toBitVec = 0#1 := by
      apply (BitVec.toNat_inj).mp
      rw [hto0]
      decide
    simp [hs, Sign.ofBitVec, hb0]

private theorem unpack_ofBits_finite_decomp (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    (Float.ofBits bits).toModel.unpack =
      .finite (if zigIeeeSign bits then Sign.negative else Sign.positive)
        (zigDecodeFiniteF64 bits).m2 ((zigDecodeFiniteF64 bits).e2 + 2)
        (by
          unfold zigDecodeFiniteF64
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
            (decode_m2_pos_of_ne' bits hnz)) := by
  have hexpne := float_ofBits_ieeeExponent_ne_2047 bits hfin
  have hvecToNat : (BitVec.ofNat 11 (zigIeeeExponent bits)).toNat =
      zigIeeeExponent bits := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by
      unfold zigIeeeExponent
      exact Nat.mod_lt _ (by decide))
  have hmvecToNat : (BitVec.ofNat 52 (zigIeeeMantissa bits)).toNat =
      zigIeeeMantissa bits := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by
      unfold zigIeeeMantissa
      exact Nat.mod_lt _ (by decide))
  have hvec : UnpackedFloat.unpackExponent (spec := Format.binary64) bits.toBitVec =
      BitVec.ofNat 11 (zigIeeeExponent bits) := by
    apply (BitVec.toNat_inj).mp
    have h1 : (UnpackedFloat.unpackExponent (spec := Format.binary64) bits.toBitVec).toNat =
        zigIeeeExponent bits :=
      (zigIeeeExponent_eq_unpackExponent_toNat bits).symm
    rw [h1]
    exact hvecToNat.symm
  have hmvec : UnpackedFloat.unpackMantissa (spec := Format.binary64) bits.toBitVec =
      BitVec.ofNat 52 (zigIeeeMantissa bits) := by
    apply (BitVec.toNat_inj).mp
    rw [unpackMantissa_toNat_bits bits]
    exact hmvecToNat.symm
  have hBM : Format.binary64.exponentBias +
      Format.binary64.mantissaBitsWithoutImplicit = 1075 := by decide
  have hbiasI : ((Format.binary64.exponentBias : Nat) : Int) = 1023 := by decide
  have h52I : ((52 : Nat) : Int) = 52 := by decide
  have hneNeg : ¬ (BitVec.ofNat 11 (zigIeeeExponent bits) = (-1#11)) := by
    intro h
    have ht := congrArg BitVec.toNat h
    rw [hvecToNat] at ht
    have h2047 : (-1#11 : BitVec 11).toNat = 2047 := by decide
    rw [h2047] at ht
    exact hexpne ht
  have hzeroIff : (BitVec.ofNat 11 (zigIeeeExponent bits) = (0#11)) ↔
      zigIeeeExponent bits = 0 := by
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      rw [hvecToNat] at ht
      have h0 : (0#11 : BitVec 11).toNat = 0 := by decide
      rw [h0] at ht
      exact ht
    · intro h
      apply (BitVec.toNat_inj).mp
      rw [hvecToNat, h]
      decide
  rw [unpack_float_ofBits]
  unfold UnpackedFloat.unpack
  dsimp only
  rw [hvec, sign_ofBitVec_unpack_mbits bits, if_neg hneNeg]
  by_cases he0 : zigIeeeExponent bits = 0
  · rw [if_pos (hzeroIff.mpr he0)]
    have hmne : UnpackedFloat.unpackMantissa (spec := Format.binary64) bits.toBitVec ≠ 0#52 := by
      intro h
      have hz : (UnpackedFloat.unpackMantissa (spec := Format.binary64) bits.toBitVec).toNat = 0 := by
        rw [h]
        decide
      rw [unpackMantissa_toNat_bits bits] at hz
      rcases hnz with hz0 | hm0
      · exact hz0 he0
      · exact hm0 hz
    rw [dif_neg hmne]
    have hm2eq : (zigDecodeFiniteF64 bits).m2 = zigIeeeMantissa bits := by
      unfold zigDecodeFiniteF64
      simp [he0]
    have he2eq : (zigDecodeFiniteF64 bits).e2 + 2 = -1074 := by
      unfold zigDecodeFiniteF64
      simp [he0]
    have hexpL : (((zigIeeeExponent bits : Nat) : Int) -
        (((Format.binary64.exponentBias : Nat) : Int) +
          ((52 : Nat) : Int))) + 1 = -1074 := by
      rw [hbiasI, he0]
      decide
    simp only [unpackMantissa_toNat_bits bits, hvecToNat, hm2eq, he2eq, hexpL]
  · rw [if_neg (fun h => he0 (hzeroIff.mp h))]
    have hm2eq : (zigDecodeFiniteF64 bits).m2 =
        2 ^ 52 + zigIeeeMantissa bits := by
      unfold zigDecodeFiniteF64
      simp [he0]
    have he2eq : (zigDecodeFiniteF64 bits).e2 + 2 =
        (((zigIeeeExponent bits : Nat) : Int) -
          (((Format.binary64.exponentBias : Nat) : Int) +
            ((52 : Nat) : Int))) := by
      unfold zigDecodeFiniteF64
      simp [he0]
      rw [hbiasI]
      omega
    have hmt : (1#1 ++ UnpackedFloat.unpackMantissa
        (spec := Format.binary64) bits.toBitVec).toNat =
        2 ^ 52 + zigIeeeMantissa bits := by
      rw [toNat_append_one, unpackMantissa_toNat_bits bits]
    simp only [hmt, hvecToNat, hm2eq, he2eq]

private theorem canonical_abs_of_canonical {u : UnpackedFloat}
    (h : CanonicalBinary64 u) : CanonicalBinary64 u.abs := by
  cases u with
  | notANumber => simp [CanonicalBinary64, UnpackedFloat.abs]
  | infinity s => simp [CanonicalBinary64, UnpackedFloat.abs]
  | zero s => simp [CanonicalBinary64, UnpackedFloat.abs]
  | finite s m e hm => exact h

private theorem unpack_abs_ofBits_finite_decomp (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    (Float.ofBits bits).toModel.unpack.abs =
      .finite .positive (zigDecodeFiniteF64 bits).m2
        ((zigDecodeFiniteF64 bits).e2 + 2)
        (by
          unfold zigDecodeFiniteF64
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
            (decode_m2_pos_of_ne' bits hnz)) := by
  rw [unpack_ofBits_finite_decomp bits hfin hnz]
  by_cases hs : zigIeeeSign bits <;> simp [UnpackedFloat.abs, hs]

private theorem unpack_abs_canonical_ofBits (bits : UInt64) :
    CanonicalBinary64 (Float.ofBits bits).toModel.unpack.abs := by
  rw [unpack_float_ofBits bits]
  exact canonical_abs_of_canonical (canonical_unpack bits.toBitVec)

private theorem unpack_abs_isFinite_ofBits (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    (Float.ofBits bits).toModel.unpack.abs.isFinite = true := by
  rw [isFinite_abs]
  exact hfin

private theorem unpack_abs_toModel_sign_bridge (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    (if (zigDecodeFiniteF64 bits).sign then
        Float.Model.neg (Float.Model.pack (Float.ofBits bits).toModel.unpack.abs)
      else Float.Model.pack (Float.ofBits bits).toModel.unpack.abs) =
      (Float.ofBits bits).toModel := by
  have hdecomp := unpack_ofBits_finite_decomp bits hfin hnz
  have hcanabs := unpack_abs_canonical_ofBits bits
  have hsign : (zigDecodeFiniteF64 bits).sign = zigIeeeSign bits := rfl
  rw [hsign]
  by_cases hs : zigIeeeSign bits
  · rw [if_pos hs]
    have hu : (Float.ofBits bits).toModel.unpack =
        .finite .negative (zigDecodeFiniteF64 bits).m2
          ((zigDecodeFiniteF64 bits).e2 + 2)
          (by
            unfold zigDecodeFiniteF64
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
              (decode_m2_pos_of_ne' bits hnz)) := by
      simpa [hs] using hdecomp
    have habs : (Float.ofBits bits).toModel.unpack.abs =
        .finite .positive (zigDecodeFiniteF64 bits).m2
          ((zigDecodeFiniteF64 bits).e2 + 2)
          (by
            unfold zigDecodeFiniteF64
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
              (decode_m2_pos_of_ne' bits hnz)) :=
      unpack_abs_ofBits_finite_decomp bits hfin hnz
    have hneg : (Float.ofBits bits).toModel.unpack.abs.neg =
        (Float.ofBits bits).toModel.unpack := by
      rw [habs, hu]
      rfl
    unfold Float.Model.neg
    rw [model_unpack_pack_apply,
      unpack_pack_of_canonical hcanabs, hneg]
    exact model_pack_unpack (Float.ofBits bits).toModel
  · rw [if_neg hs]
    have hu : (Float.ofBits bits).toModel.unpack =
        .finite .positive (zigDecodeFiniteF64 bits).m2
          ((zigDecodeFiniteF64 bits).e2 + 2)
          (by
            unfold zigDecodeFiniteF64
            exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
              (decode_m2_pos_of_ne' bits hnz)) := by
      simpa [hs] using hdecomp
    have habs : (Float.ofBits bits).toModel.unpack.abs =
        (Float.ofBits bits).toModel.unpack := by
      rw [hu]
      rfl
    rw [habs]
    exact model_pack_unpack (Float.ofBits bits).toModel

private theorem overflow_upper_le (d : ZigDecodedF64)
    (hMlt : d.m2 < 2 ^ 53) (he2 : d.e2 ≤ 969) :
    (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) ≤
      overflowBoundaryRatDP := by
  have hVUh : (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) =
      ((4 * d.m2 + 2 : Nat) : Rat) * rp2 d.e2 := by
    rw [<- trueInterval_upper_toRat d, exactBinaryScaled_toRat, int_ofNat_cast_rat]
  rw [hVUh]
  unfold overflowBoundaryRatDP
  have hMle : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hMlt
  have hnat : 4 * d.m2 + 2 ≤ 2 ^ 55 - 2 := by
    have hle1 : 4 * d.m2 + 2 ≤ 4 * (2 ^ 53 - 1) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 hMle) 2
    have hp : 4 * (2 ^ 53 - 1) + 2 = 2 ^ 55 - 2 := by decide
    rwa [hp] at hle1
  have hcoef : ((4 * d.m2 + 2 : Nat) : Rat) ≤ ((2 ^ 55 - 2 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hnat
  have hexp : rp2 d.e2 ≤ rp2 (969 : Int) := rp2_le_of_le he2
  exact rat_mul_le_mul hcoef hexp Rat.natCast_nonneg (Rat.le_of_lt (rp2_pos d.e2))

private theorem overflow_upper_lt_of_even (d : ZigDecodedF64)
    (hMlt : d.m2 < 2 ^ 53) (he2 : d.e2 ≤ 969) (heven : d.m2 % 2 = 0) :
    (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) <
      overflowBoundaryRatDP := by
  have hVUh : (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) =
      ((4 * d.m2 + 2 : Nat) : Rat) * rp2 d.e2 := by
    rw [<- trueInterval_upper_toRat d, exactBinaryScaled_toRat, int_ofNat_cast_rat]
  rw [hVUh]
  unfold overflowBoundaryRatDP
  have hMle : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hMlt
  by_cases he969 : d.e2 = 969
  · have hMne : d.m2 ≠ 2 ^ 53 - 1 := by
      intro h
      rw [h] at heven
      exact absurd heven (by decide)
    have hMle2 : d.m2 ≤ 2 ^ 53 - 2 := by omega
    have hnat : 4 * d.m2 + 2 < 2 ^ 55 - 2 := by
      have hle1 : 4 * d.m2 + 2 ≤ 4 * (2 ^ 53 - 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 hMle2) 2
      have hp : 4 * (2 ^ 53 - 2) + 2 < 2 ^ 55 - 2 := by decide
      exact Nat.lt_of_le_of_lt hle1 hp
    have hcoeflt : ((4 * d.m2 + 2 : Nat) : Rat) < ((2 ^ 55 - 2 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr hnat
    rw [he969]
    exact Rat.mul_lt_mul_of_pos_right hcoeflt (rp2_pos 969)
  · have he2lt : d.e2 < 969 := by omega
    have hnat : 4 * d.m2 + 2 ≤ 2 ^ 55 - 2 := by
      have hle1 : 4 * d.m2 + 2 ≤ 4 * (2 ^ 53 - 1) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 hMle) 2
      have hp : 4 * (2 ^ 53 - 1) + 2 = 2 ^ 55 - 2 := by decide
      rwa [hp] at hle1
    have hcoefle : ((4 * d.m2 + 2 : Nat) : Rat) ≤ ((2 ^ 55 - 2 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hnat
    have hrlt : rp2 d.e2 < rp2 (969 : Int) := rp2_lt_of_lt he2lt
    have hCpos : (0 : Rat) < ((2 ^ 55 - 2 : Nat) : Rat) :=
      Rat.natCast_pos.mpr (by decide)
    have h1 : ((4 * d.m2 + 2 : Nat) : Rat) * rp2 d.e2 ≤
        ((2 ^ 55 - 2 : Nat) : Rat) * rp2 d.e2 :=
      Rat.mul_le_mul_of_nonneg_right hcoefle (Rat.le_of_lt (rp2_pos d.e2))
    have h2 : ((2 ^ 55 - 2 : Nat) : Rat) * rp2 d.e2 <
        ((2 ^ 55 - 2 : Nat) : Rat) * rp2 (969 : Int) :=
      Rat.mul_lt_mul_of_pos_left hrlt hCpos
    exact rat_lt_of_le_of_lt h1 h2

private theorem nearestEven_of_exactIntervalContains (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (m : Nat) (e : Int) (hm : 0 < m)
    (hcont : ExactBinary64IntervalContains (zigDecodeFiniteF64 bits) m e) :
    NearestEvenBinary64 (exactDecimalValue m e)
      ((Float.ofBits bits).toModel.unpack.abs) := by
  have hM : 0 < (zigDecodeFiniteF64 bits).m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  have hacc : (zigDecodeFiniteF64 bits).acceptBounds =
      decide ((zigDecodeFiniteF64 bits).m2 % 2 = 0) := rfl
  have hcell := (exactBinary64IntervalContains_iff_cell
    (zigDecodeFiniteF64 bits) m e hM (decode_dpLowerMm_eq_true bits) hacc).mp hcont
  let u0 : UnpackedFloat := .finite .positive (zigDecodeFiniteF64 bits).m2
    ((zigDecodeFiniteF64 bits).e2 + 2) hM
  have habs : (Float.ofBits bits).toModel.unpack.abs = u0 := by
    rw [unpack_abs_ofBits_finite_decomp bits hfin hnz]
  have hcan0 : CanonicalBinary64 u0 := by
    rw [<- habs]
    exact unpack_abs_canonical_ofBits bits
  have hshape : (((zigDecodeFiniteF64 bits).m2.log2 = 52 ∧
        (-1074 : Int) ≤ (zigDecodeFiniteF64 bits).e2 + 2 ∧
        (zigDecodeFiniteF64 bits).e2 + 2 ≤ 971) ∨
      ((zigDecodeFiniteF64 bits).m2.log2 < 52 ∧
        (zigDecodeFiniteF64 bits).e2 + 2 = -1074)) := by
    simpa [u0, CanonicalBinary64] using hcan0
  have hneRat : NearestEvenRat ((m : Rat) * (10 : Rat) ^ e) u0 :=
    nearestEvenRat_of_cell (M := (zigDecodeFiniteF64 bits).m2)
      (E := (zigDecodeFiniteF64 bits).e2 + 2) (hM := hM) hshape hcell
  have hneBin : NearestEvenBinary64 (exactDecimalValue m e) u0 := by
    rw [nearestEvenBinary64_iff_nearestEvenRat (exactDecimalValue m e) u0
      (exactDecimalValue_den_pos m e)]
    rw [exactDecimalValue_toRat m e]
    exact hneRat
  rwa [<- habs] at hneBin

private theorem exactIntervalContains_of_nearestEven (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (m : Nat) (e : Int) (hm : 0 < m)
    (hNE : NearestEvenBinary64 (exactDecimalValue m e)
      ((Float.ofBits bits).toModel.unpack.abs))
    (hlt : exactRatLt (exactDecimalValue m e) overflowBoundary) :
    ExactBinary64IntervalContains (zigDecodeFiniteF64 bits) m e := by
  have hM : 0 < (zigDecodeFiniteF64 bits).m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  let u0 : UnpackedFloat := .finite .positive (zigDecodeFiniteF64 bits).m2
    ((zigDecodeFiniteF64 bits).e2 + 2) hM
  have habs : (Float.ofBits bits).toModel.unpack.abs = u0 := by
    rw [unpack_abs_ofBits_finite_decomp bits hfin hnz]
  rw [habs] at hNE
  have hNErat : NearestEvenRat ((m : Rat) * (10 : Rat) ^ e) u0 := by
    have h := (nearestEvenBinary64_iff_nearestEvenRat
      (exactDecimalValue m e) u0 (exactDecimalValue_den_pos m e)).mp hNE
    rw [exactDecimalValue_toRat m e] at h
    exact h
  have hcan0 : CanonicalBinary64 u0 := by
    rw [<- habs]
    exact unpack_abs_canonical_ofBits bits
  have hshape : (((zigDecodeFiniteF64 bits).m2.log2 = 52 ∧
        (-1074 : Int) ≤ (zigDecodeFiniteF64 bits).e2 + 2 ∧
        (zigDecodeFiniteF64 bits).e2 + 2 ≤ 971) ∨
      ((zigDecodeFiniteF64 bits).m2.log2 < 52 ∧
        (zigDecodeFiniteF64 bits).e2 + 2 = -1074)) := by
    simpa [u0, CanonicalBinary64] using hcan0
  have hdenV : 0 < (exactDecimalValue m e).2 := exactDecimalValue_den_pos m e
  have hdenO : 0 < overflowBoundary.2 := by
    unfold overflowBoundary
    exact exactBinaryScaled_den_pos _ _
  have hrlt : (m : Rat) * (10 : Rat) ^ e < overflowBoundaryRatDP := by
    have h := (exactRatLt_iff_toRat_lt hdenV hdenO).mp hlt
    rwa [exactDecimalValue_toRat m e, overflowBoundary_toRatDP] at h
  have hcell := cell_of_nearestEvenRat
    (M := (zigDecodeFiniteF64 bits).m2)
    (E := (zigDecodeFiniteF64 bits).e2 + 2) (hM := hM)
    hshape hNErat hrlt
  have hacc : (zigDecodeFiniteF64 bits).acceptBounds =
      decide ((zigDecodeFiniteF64 bits).m2 % 2 = 0) := rfl
  exact (exactBinary64IntervalContains_iff_cell (zigDecodeFiniteF64 bits) m e
    hM (decode_dpLowerMm_eq_true bits) hacc).mpr hcell

/-! ## Parameterized C17/C18 bridges and assembly

The pure mathematical bridge obligations are exposed as named predicates over
the backend.  The concrete module can wire the final theorem statements once
the bridge proofs are discharged; no axiom or `sorry` is introduced here.
-/

/-- Packed-decimal bridge for the scientific round trip: the positive absolute
input model packs from the `ofScientific` selected decimal, and the input sign
is recovered from the decoded sign bit. -/
def RyuDecimalPackBridge (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let m := zigStep4Mantissa iv.acceptBounds fin
    let e := iv.e10 + (fin.removed : Int)
    let u := (Float.ofBits bits).toModel.unpack
    Float.Model.pack u.abs = Float.Model.ofScientific m e ∧
      (if d.sign then Float.Model.neg (Float.Model.pack u.abs)
       else Float.Model.pack u.abs) = (Float.ofBits bits).toModel

theorem ryuDecimalPackBridge_proved (t : ZigRyu64Backend)
    (hcont : ZigRyuExactIntervalContainment t) :
    RyuDecimalPackBridge t := by
  intro bits hfin hnz
  dsimp only
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  let fin := zigStep4Fn (zigStep4Init iv)
  let m := zigStep4Mantissa iv.acceptBounds fin
  let e := iv.e10 + (fin.removed : Int)
  change Float.Model.pack (Float.ofBits bits).toModel.unpack.abs =
      Float.Model.ofScientific m e ∧
    (if d.sign then
        Float.Model.neg (Float.Model.pack (Float.ofBits bits).toModel.unpack.abs)
      else Float.Model.pack (Float.ofBits bits).toModel.unpack.abs) =
      (Float.ofBits bits).toModel
  have hc := hcont bits hfin hnz
  dsimp only at hc
  have hm1 : 1 ≤ m := hc.1
  have hcontd : ExactBinary64IntervalContains d m e := hc.2
  have hpos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 1) hm1
  have hMd : 0 < d.m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  have hacc : d.acceptBounds = decide (d.m2 % 2 = 0) := rfl
  have hcell := (exactBinary64IntervalContains_iff_cell d m e hMd
    (decode_dpLowerMm_eq_true bits) hacc).mp hcontd
  have hMlt : d.m2 < 2 ^ 53 := decode_m2_lt' bits
  have he2 : d.e2 ≤ 969 := (zigDecodeFiniteF64_e2_bounds bits hfin).2
  have hhiLe := overflow_upper_le d hMlt he2
  have hhiLtEven := overflow_upper_lt_of_even d hMlt he2
  have hLh : 0 < dpLowerHalf d.m2 (d.e2 + 2) :=
    dpLowerHalf_pos d.m2 (d.e2 + 2)
  have hUh : 0 < dpUpperHalf (d.e2 + 2) := dpUpperHalf_pos (d.e2 + 2)
  have hltRat : (m : Rat) * (10 : Rat) ^ e < overflowBoundaryRatDP := by
    let V : Rat := (d.m2 : Rat) * rp2 (d.e2 + 2)
    let Lh : Rat := dpLowerHalf d.m2 (d.e2 + 2)
    let Uh : Rat := dpUpperHalf (d.e2 + 2)
    let vR : Rat := (m : Rat) * (10 : Rat) ^ e
    change ((V - Lh < vR ∧ vR < V + Uh) ∨
      (V - Lh = vR ∧ d.m2 % 2 = 0) ∨
      (V + Uh = vR ∧ d.m2 % 2 = 0)) at hcell
    change V + Uh ≤ overflowBoundaryRatDP at hhiLe
    rcases hcell with h | ⟨heq, heven⟩ | ⟨heq, heven⟩
    · exact rat_lt_of_lt_of_le h.2 hhiLe
    · have hloHi : V - Lh < V + Uh := by
        have h1 : V - Lh < V := by
          have hh := (Rat.add_lt_add_left (a := 0) (b := Lh) (c := V - Lh)).mpr hLh
          simpa [Rat.add_zero, Rat.sub_add_cancel] using hh
        have h2 : V < V + Uh := by
          have hh := (Rat.add_lt_add_left (a := 0) (b := Uh) (c := V)).mpr hUh
          simpa [Rat.add_zero] using hh
        exact rat_lt_trans h1 h2
      have hlt := rat_lt_of_lt_of_le hloHi hhiLe
      change vR < overflowBoundaryRatDP
      rw [← heq]
      exact hlt
    · have hlt := hhiLtEven heven
      change vR < overflowBoundaryRatDP
      rw [← heq]
      exact hlt
  have hdenV : 0 < (exactDecimalValue m e).2 := exactDecimalValue_den_pos m e
  have hdenO : 0 < overflowBoundary.2 := by
    unfold overflowBoundary
    exact exactBinaryScaled_den_pos _ _
  have hltExact : exactRatLt (exactDecimalValue m e) overflowBoundary := by
    rw [exactRatLt_iff_toRat_lt hdenV hdenO,
      exactDecimalValue_toRat, overflowBoundary_toRatDP]
    exact hltRat
  have hNE := nearestEven_of_exactIntervalContains bits hfin hnz m e hpos hcontd
  have hpackEq : Float.Model.pack (Float.ofBits bits).toModel.unpack.abs =
      Float.Model.ofScientific m e := by
    have hiff := floatModelOfScientificInterval_lt_overflowBoundary m e hpos hltExact
      ((Float.ofBits bits).toModel.unpack.abs)
      (unpack_abs_canonical_ofBits bits)
      (unpack_abs_isFinite_ofBits bits hfin)
    exact hiff.mpr hNE
  have hsign := unpack_abs_toModel_sign_bridge bits hfin hnz
  exact ⟨hpackEq, by simpa [d] using hsign⟩

/-- Shortest-decimal bridge: for a finite nonzero input and a competing
scientific spelling whose normalized `ofScientific` model equals the input,
the selected mantissa has at most as many digits. -/
def RyuShortestBridge (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    ∀ (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8),
      ZigScientificSpelling neg m exp sci →
      (if neg then
         -(Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (Zjson.Python.Dumps.digitCount m) - 1))))
       else
         Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (Zjson.Python.Dumps.digitCount m) - 1)))).toModel =
        (Float.ofBits bits).toModel →
      digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ digitCount m

private theorem model_abs_neg_eq (f : Float.Model) :
    Float.Model.abs (Float.Model.neg f) = Float.Model.abs f := by
  rw [<- model_pack_unpack (Float.Model.abs (Float.Model.neg f)),
    <- model_pack_unpack (Float.Model.abs f)]
  congr 1
  rw [model_abs_unpack, model_abs_unpack, model_neg_unpack]
  cases f.unpack <;> rfl

private theorem step3_exact_pos_generic
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let P := 2 ^ e
    let D := 10 ^ q
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    iv.vm = (L * P) / D ∧ iv.vr = (C * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
  intro e q iv P D L C U
  have heNat : e ≤ 969 := by omega
  have hleM2 : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
  have hC_le : 4 * d.m2 ≤ 2 ^ 55 - 4 := by
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rwa [hconst] at hmul
  have hC_pos : 0 < 4 * d.m2 := by
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hC_pos' : 0 < C := by dsimp only [C]; exact hC_pos
  have hU_pos : 0 < U := by dsimp only [U]; omega
  have hL_le_N : L ≤ zigTableCertN := by dsimp only [L, zigTableCertN]; omega
  have hC_le_N : C ≤ zigTableCertN := by dsimp only [C, zigTableCertN]; omega
  have hU_le_N : U ≤ zigTableCertN := by dsimp only [U, zigTableCertN]; omega
  have hb := zigStep3Pos_bounds_up inv pow hinv hinvUp d he2 he2le hm2lt hmm hm2pos
  dsimp only at hb
  obtain ⟨hvm, hvr, hvp, _⟩ := hb
  have hvmExact := zigPosPairExactFloor inv pow hinv hinvUp e heNat L hL_pos hL_le_N
  have hvrExact := zigPosPairExactFloor inv pow hinv hinvUp e heNat C hC_pos' hC_le_N
  have hvpExact := zigPosPairExactFloor inv pow hinv hinvUp e heNat U hU_pos hU_le_N
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvm]
    simpa only [P, D, e, q] using hvmExact
  · rw [hvr]
    simpa only [P, D, e, q] using hvrExact
  · rcases hvp with h | ⟨h, hdvd⟩
    · left
      rw [h]
      simpa only [P, D, e, q] using hvpExact
    · right
      refine ⟨?_, ?_⟩
      · rw [h, hvpExact]
      · simpa only [P, D, q] using hdvd
  · intro hacc
    have hvp0 := zigStep3Finite_pos_vp_eq_of_accept inv pow d he2 he2le hacc
    have hq290 : q ≤ 290 := zigPosStep3Q_le_290 e heNat
    have hpairRange := (hinv q hq290).1
    have hjb := zigPosStep3J_bounds e heNat
    have hU_lt : U < 2 ^ 55 := by
      dsimp only [U]
      have hmul := Nat.mul_le_mul_left 4 hleM2
      have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
      rw [hconst] at hmul
      omega
    have hmul := zigMulShift64_eq_floor_of_range U (inv q) (zigPosStep3J e)
      hjb.1 hjb.2 hpairRange hU_lt
    have hmul' : zigMulShift64 (4 * d.m2 + 2) (inv (zigPosStep3Q d.e2.toNat))
        (zigPosStep3J d.e2.toNat) = (U * P) / D :=
      hmul.trans (by simpa only [P, D, e, q, U] using hvpExact)
    exact hvp0.trans hmul'

private theorem step3_exact_neg_generic
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (hpowLo : ∀ i : Nat, i < 326 →
      (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i ≤ zigPairValue (pow i))
    (hpowHi : ∀ i : Nat, i < 326 →
      zigPairValue (pow i) ≤ (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i + 1)
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let P := 5 ^ n
    let D := 10 ^ q
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    iv.vm = (L * P) / D ∧ iv.vr = (C * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
  intro n q iv P D L C U
  have hn : n ≤ 1076 := by
    dsimp only [n]
    have hval : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    have hval : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hleM2 : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
  have hC_le : 4 * d.m2 ≤ 2 ^ 55 - 4 := by
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rwa [hconst] at hmul
  have hC_pos : 0 < 4 * d.m2 := by
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hC_pos' : 0 < C := by dsimp only [C]; exact hC_pos
  have hU_pos : 0 < U := by dsimp only [U]; omega
  have hL_le_N : L ≤ zigTableCertN := by dsimp only [L, zigTableCertN]; omega
  have hC_le_N : C ≤ zigTableCertN := by dsimp only [C, zigTableCertN]; omega
  have hU_le_N : U ≤ zigTableCertN := by dsimp only [U, zigTableCertN]; omega
  have hb := zigStep3Neg_bounds inv pow hpow d he2 he2ge hm2lt hmm hm2pos
  dsimp only at hb
  obtain ⟨hvm, hvr, hvp, _⟩ := hb
  have hi := zigNegStep3I n
  have hilt : zigNegStep3I n < 326 := zigNegStep3I_lt_326 n hn
  have hVlo := hpowLo (zigNegStep3I n) hilt
  have hVhi := hpowHi (zigNegStep3I n) hilt
  have hvmExact := zigNegPairExactFloor n hn1 hn L hL_pos hL_le_N
    (zigPairValue (pow (zigNegStep3I n))) hVlo hVhi
  have hvrExact := zigNegPairExactFloor n hn1 hn C hC_pos' hC_le_N
    (zigPairValue (pow (zigNegStep3I n))) hVlo hVhi
  have hvpExact := zigNegPairExactFloor n hn1 hn U hU_pos hU_le_N
    (zigPairValue (pow (zigNegStep3I n))) hVlo hVhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvm]
    simpa only [P, D, n, q] using hvmExact
  · rw [hvr]
    simpa only [P, D, n, q] using hvrExact
  · rcases hvp with h | ⟨h, hdvd⟩
    · left
      rw [h]
      simpa only [P, D, n, q] using hvpExact
    · right
      refine ⟨?_, ?_⟩
      · rw [h, hvpExact]
      · simpa only [P, D, n, q] using hdvd
  · intro hacc
    have hvp0 := zigStep3Finite_neg_vp_eq_of_accept inv pow d he2 he2ge hacc
    let i := zigNegStep3I n
    have hilt : i < 326 := zigNegStep3I_lt_326 n hn
    have hpairRange := (hpow i hilt).1
    have hjb := zigNegStep3J_bounds n hn
    have hU_lt : U < 2 ^ 55 := by
      dsimp only [U]
      have hmul := Nat.mul_le_mul_left 4 hleM2
      have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
      rw [hconst] at hmul
      omega
    have hmul := zigMulShift64_eq_floor_of_range U (pow i) (zigNegStep3J n)
      hjb.1 hjb.2 hpairRange hU_lt
    have hmul' : zigMulShift64 (4 * d.m2 + 2) (pow (zigNegStep3I (-d.e2).toNat))
        (zigNegStep3J (-d.e2).toNat) = (U * P) / D :=
      hmul.trans (by simpa only [P, D, n, q, U] using hvpExact)
    exact hvp0.trans hmul'

private def ryuStepP (d : ZigDecodedF64) : Nat :=
  if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat

private def ryuStepD (d : ZigDecodedF64) : Nat :=
  if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
  else 10 ^ zigNegStep3Q (-d.e2).toNat

private theorem step3_exact_concrete (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (d : ZigDecodedF64) (he2b : -1076 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let P := ryuStepP d
    let D := ryuStepD d
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    let iv := zigStep3Finite t d
    iv.vm = (L * P) / D ∧ iv.vr = (C * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
  intro P D L C U iv
  rcases ht with rfl | rfl
  · by_cases he2 : 0 ≤ d.e2
    · have hinv : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairApprox q (zigFullComputeInvPow5 q) :=
        fun q hq => zigFullInvPow5PairApprox q (by omega)
      have hinvUp : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairUp q (zigFullComputeInvPow5 q) :=
        fun q hq => zigFullInvPow5PairUp q (by omega)
      have h := step3_exact_pos_generic zigFullComputeInvPow5
        zigFullComputePow5 hinv hinvUp d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, ryuStepP, ryuStepD, he2,
        zigRyu64FullBackend] using h
    · have h := step3_exact_neg_generic zigFullComputeInvPow5
        zigFullComputePow5 zigFullPow5PairApprox
        (fun i hi => zigFullPow5_floor_le (i := i) hi)
        (fun i hi => zigFullPow5_le_succ_floor (i := i) hi)
        d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, ryuStepP, ryuStepD, he2,
        zigRyu64FullBackend] using h
  · by_cases he2 : 0 ≤ d.e2
    · have hinv : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairApprox q (zigSmallComputeInvPow5 q) :=
        fun q hq => zigSmallInvPow5PairApprox q (by omega)
      have hinvUp : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairUp q (zigSmallComputeInvPow5 q) :=
        fun q hq => zigSmallInvPow5PairUp_used q hq
      have h := step3_exact_pos_generic zigSmallComputeInvPow5
        zigSmallComputePow5 hinv hinvUp d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, ryuStepP, ryuStepD, he2,
        zigRyu64SmallBackend] using h
    · have h := step3_exact_neg_generic zigSmallComputeInvPow5
        zigSmallComputePow5 zigSmallPow5PairApprox
        (fun i hi => zigSmallPow5_floor_le (i := i) hi)
        (fun i hi => zigSmallPow5_le_succ_floor (i := i) hi)
        d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, ryuStepP, ryuStepD, he2,
        zigRyu64SmallBackend] using h

private theorem step3_e10_pos (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) :
    (zigStep3Finite t d).e10 = (zigPosStep3Q d.e2.toNat : Int) := by
  unfold zigStep3Finite
  rw [if_pos he2]
  dsimp only
  have h := zigPosLog_eq_Step3Q d he2
  rw [h]

private theorem step3_e10_neg (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) :
    (zigStep3Finite t d).e10 =
      (zigNegStep3Q (-d.e2).toNat : Int) + d.e2 := by
  unfold zigStep3Finite
  rw [if_neg he2]
  dsimp only
  have h := zigNegLog_eq_Step3Q d he2
  rw [h]

private theorem rp2_neg_mul_ten_pow (N : Nat) :
    rp2 (-(N : Int)) * ((10 ^ N : Nat) : Rat) = ((5 ^ N : Nat) : Rat) := by
  have h2 : rp2 (-(N : Int)) = (((2 ^ N : Nat) : Rat))⁻¹ := by
    unfold rp2
    rw [Rat.zpow_neg, Rat.zpow_natCast, rat_pow_two_nat N]
  rw [h2]
  have hten : ((10 ^ N : Nat) : Rat) =
      ((2 ^ N : Nat) : Rat) * ((5 ^ N : Nat) : Rat) := by
    rw [<- Rat.natCast_mul]
    congr 1
    rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
  rw [hten, <- Rat.mul_assoc]
  have hne : ((2 ^ N : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos N))
  rw [Rat.inv_mul_cancel _ hne, Rat.one_mul]

private theorem rp2_scale_neg (N q : Nat) (hq : q ≤ N) :
    rp2 (-(N : Int)) * ((10 ^ q : Nat) : Rat) =
      ((5 ^ N : Nat) : Rat) * (10 : Rat) ^ ((q : Int) - (N : Int)) := by
  let m := N - q
  have hm : N = q + m := by dsimp only [m]; omega
  have hexp : ((q : Int) - (N : Int)) = -((m : Nat) : Int) := by
    dsimp only [m]
    omega
  have hposm : (0 : Rat) < ((10 ^ m : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 10))
  apply rat_eq_of_mul_eq_pos (c := ((10 ^ m : Nat) : Rat)) hposm
  calc
    (rp2 (-(N : Int)) * ((10 ^ q : Nat) : Rat)) * ((10 ^ m : Nat) : Rat)
        = rp2 (-(N : Int)) *
            (((10 ^ q : Nat) : Rat) * ((10 ^ m : Nat) : Rat)) := by
          rw [Rat.mul_assoc]
    _ = rp2 (-(N : Int)) * ((10 ^ N : Nat) : Rat) := by
          have hpow : ((10 ^ q : Nat) : Rat) * ((10 ^ m : Nat) : Rat) =
              ((10 ^ N : Nat) : Rat) := by
            rw [<- Rat.natCast_mul, <- Nat.pow_add, <- hm]
          rw [hpow]
    _ = ((5 ^ N : Nat) : Rat) := rp2_neg_mul_ten_pow N
    _ = (((5 ^ N : Nat) : Rat) * (10 : Rat) ^ ((q : Int) - (N : Int))) *
          ((10 ^ m : Nat) : Rat) := by
          rw [hexp]
          have hz : (10 : Rat) ^ (-((m : Nat) : Int)) =
              (((10 ^ m : Nat) : Rat))⁻¹ := by
            rw [Rat.zpow_neg, Rat.zpow_natCast, rat_pow_ten_nat m]
          rw [hz, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hposm),
            Rat.mul_one]

private theorem step3_scale_cross (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2ge : -1076 ≤ d.e2) :
    rp2 d.e2 * (ryuStepD d : Rat) =
      (ryuStepP d : Rat) * (10 : Rat) ^ (zigStep3Finite t d).e10 := by
  by_cases he2 : 0 ≤ d.e2
  · rw [ryuStepD, ryuStepP]
    rw [if_pos he2]
    rw [if_pos he2]
    rw [step3_e10_pos t d he2]
    have hd : d.e2 = ((d.e2.toNat : Nat) : Int) :=
      (Int.toNat_of_nonneg he2).symm
    rw [hd, rp2_natCast_eq, Rat.zpow_natCast, rat_pow_ten_nat]
    rfl
  · let N := (-d.e2).toNat
    have hNd : -(N : Int) = d.e2 := by
      dsimp only [N]
      have hnon : 0 ≤ -d.e2 := by omega
      have h := Int.toNat_of_nonneg hnon
      omega
    rw [ryuStepD, ryuStepP]
    rw [if_neg he2]
    rw [if_neg he2]
    rw [step3_e10_neg t d he2]
    have hNle : N ≤ 1076 := by
      dsimp only [N]
      have hval : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
        Int.toNat_of_nonneg (by omega)
      omega
    have hq : zigNegStep3Q N ≤ N := zigNegStep3Q_le_self N hNle
    have h := rp2_scale_neg N (zigNegStep3Q N) hq
    rw [<- hNd]
    have hnegN : (-(-(N : Int))).toNat = N := by simp
    rw [hnegN]
    have hexp : (zigNegStep3Q N : Int) + (-(N : Int)) =
        (zigNegStep3Q N : Int) - (N : Int) := by omega
    rw [hexp]
    simpa only [N] using h

private theorem rat_lt_iff_mul_scale {A B A' B' D C : Rat}
    (hD : 0 < D) (hC : 0 < C)
    (hA : A * D = A' * C) (hB : B * D = B' * C) :
    A < B <-> A' < B' := by
  constructor
  · intro h
    have h' : A * D < B * D := Rat.mul_lt_mul_of_pos_right h hD
    rw [hA, hB] at h'
    exact Rat.lt_of_mul_lt_mul_right (c := C) h' (Rat.le_of_lt hC)
  · intro h
    have h' : A' * C < B' * C := Rat.mul_lt_mul_of_pos_right h hC
    rw [<- hA, <- hB] at h'
    exact Rat.lt_of_mul_lt_mul_right (c := D) h' (Rat.le_of_lt hD)

private theorem rat_eq_iff_mul_scale {A B A' B' D C : Rat}
    (hD : 0 < D) (hC : 0 < C)
    (hA : A * D = A' * C) (hB : B * D = B' * C) :
    A = B <-> A' = B' := by
  constructor
  · intro h
    have h' : A * D = B * D := by rw [h]
    rw [hA, hB] at h'
    exact rat_eq_of_mul_eq_pos hC h'
  · intro h
    have h' : A' * C = B' * C := by rw [h]
    rw [<- hA, <- hB] at h'
    exact rat_eq_of_mul_eq_pos hD h'

private theorem scale_eval_binary (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2ge : -1076 ≤ d.e2) (X : Nat) :
    ((X : Rat) * rp2 d.e2) * (ryuStepD d : Rat) =
      (((X * ryuStepP d : Nat)) : Rat) *
        (10 : Rat) ^ (zigStep3Finite t d).e10 := by
  have hcross := step3_scale_cross t d he2ge
  calc
    ((X : Rat) * rp2 d.e2) * (ryuStepD d : Rat)
        = (X : Rat) * (rp2 d.e2 * (ryuStepD d : Rat)) := by
          rw [Rat.mul_assoc]
    _ = (X : Rat) * ((ryuStepP d : Rat) *
          (10 : Rat) ^ (zigStep3Finite t d).e10) := by
          rw [hcross]
    _ = ((X : Rat) * (ryuStepP d : Rat)) *
          (10 : Rat) ^ (zigStep3Finite t d).e10 := by
          rw [Rat.mul_assoc]
    _ = (((X * ryuStepP d : Nat)) : Rat) *
          (10 : Rat) ^ (zigStep3Finite t d).e10 := by
          rw [<- Rat.natCast_mul]

private theorem rat_scale_reorder (a b c d : Rat) :
    a * (b * c) * d = a * (d * c) * b := by
  calc
    a * (b * c) * d = a * ((b * c) * d) := by rw [Rat.mul_assoc]
    _ = a * (b * (c * d)) := by rw [Rat.mul_assoc]
    _ = a * (b * (d * c)) := by rw [Rat.mul_comm c d]
    _ = a * ((b * d) * c) := by rw [<- Rat.mul_assoc b d c]
    _ = a * ((d * b) * c) := by rw [Rat.mul_comm b d]
    _ = a * (d * (b * c)) := by rw [Rat.mul_assoc d b c]
    _ = a * (d * (c * b)) := by rw [Rat.mul_comm b c]
    _ = a * ((d * c) * b) := by rw [<- Rat.mul_assoc d c b]
    _ = (a * (d * c)) * b := by rw [<- Rat.mul_assoc a (d * c) b]

private theorem scale_eval_decimal (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2ge : -1076 ≤ d.e2) (K n : Nat) :
    ((K : Rat) *
        (10 : Rat) ^ ((zigStep3Finite t d).e10 + (n : Int))) *
        (ryuStepD d : Rat) =
      (((K * (ryuStepD d * 10 ^ n) : Nat)) : Rat) *
        (10 : Rat) ^ (zigStep3Finite t d).e10 := by
  have hpow : (10 : Rat) ^ ((zigStep3Finite t d).e10 + (n : Int)) =
      (10 : Rat) ^ (zigStep3Finite t d).e10 *
        ((10 ^ n : Nat) : Rat) := by
    rw [Rat.zpow_add (by decide : (10 : Rat) ≠ 0), Rat.zpow_natCast,
      rat_pow_ten_nat n]
  calc
    ((K : Rat) *
        (10 : Rat) ^ ((zigStep3Finite t d).e10 + (n : Int))) *
        (ryuStepD d : Rat)
        = ((K : Rat) * ((10 : Rat) ^ (zigStep3Finite t d).e10 *
            ((10 ^ n : Nat) : Rat))) * (ryuStepD d : Rat) := by
          rw [hpow]
    _ = (((K * (ryuStepD d * 10 ^ n) : Nat)) : Rat) *
          (10 : Rat) ^ (zigStep3Finite t d).e10 := by
          simp only [Rat.natCast_mul]
          exact rat_scale_reorder (K : Rat)
            ((10 : Rat) ^ (zigStep3Finite t d).e10)
            ((10 ^ n : Nat) : Rat) (ryuStepD d : Rat)

private theorem exactInterval_iff_int_bounds (t : ZigRyu64Backend)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (K n : Nat) :
    let d := zigDecodeFiniteF64 bits
    let P := ryuStepP d
    let D := ryuStepD d
    let T := D * 10 ^ n
    let L := 4 * d.m2 - 1 - zigTrueMmShift d
    let U := 4 * d.m2 + 2
    ExactBinary64IntervalContains d K
        ((zigStep3Finite t d).e10 + (n : Int)) <->
      ((L * P < K * T ∧ K * T < U * P) ∨
        (L * P = K * T ∧ d.acceptBounds = true) ∨
        (U * P = K * T ∧ d.acceptBounds = true)) := by
  intro d P D T L U
  have he2ge : -1076 ≤ d.e2 :=
    (zigDecodeFiniteF64_e2_bounds bits hfin).1
  have hM : 0 < d.m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  have hmm : dpLowerMm d.m2 (d.e2 + 2) = zigTrueMmShift d :=
    decode_dpLowerMm_eq_true bits
  have hacc : d.acceptBounds = decide (d.m2 % 2 = 0) := rfl
  have hloVal : ((L : Nat) : Rat) * rp2 d.e2 =
      (d.m2 : Rat) * rp2 (d.e2 + 2) -
        dpLowerHalf d.m2 (d.e2 + 2) := by
    have h := trueInterval_lower_toRat d hM hmm
    dsimp only [L]
    rw [<- h, exactBinaryScaled_toRat, int_ofNat_cast_rat]
  have hhiVal : ((U : Nat) : Rat) * rp2 d.e2 =
      (d.m2 : Rat) * rp2 (d.e2 + 2) +
        dpUpperHalf (d.e2 + 2) := by
    have h := trueInterval_upper_toRat d
    dsimp only [U]
    rw [<- h, exactBinaryScaled_toRat, int_ofNat_cast_rat]
  have hDposNat : 0 < D := by
    dsimp only [D, ryuStepD]
    split <;> exact Nat.pow_pos (by decide)
  have hDpos : (0 : Rat) < (D : Rat) := Rat.natCast_pos.mpr hDposNat
  have hCpos : (0 : Rat) < (10 : Rat) ^ (zigStep3Finite t d).e10 :=
    Rat.zpow_pos (by decide : (0 : Rat) < (10 : Rat))
  have hAbinL : (((L : Nat) : Rat) * rp2 d.e2) * (D : Rat) =
      (((L * P : Nat)) : Rat) *
        (10 : Rat) ^ (zigStep3Finite t d).e10 := by
    simpa only [P, D] using scale_eval_binary t d he2ge L
  have hAbinU : (((U : Nat) : Rat) * rp2 d.e2) * (D : Rat) =
      (((U * P : Nat)) : Rat) *
        (10 : Rat) ^ (zigStep3Finite t d).e10 := by
    simpa only [P, D] using scale_eval_binary t d he2ge U
  have hBdec : ((K : Rat) *
        (10 : Rat) ^ ((zigStep3Finite t d).e10 + (n : Int))) *
        (D : Rat) =
      (((K * T : Nat)) : Rat) *
        (10 : Rat) ^ (zigStep3Finite t d).e10 := by
    simpa only [T, D] using scale_eval_decimal t d he2ge K n
  have hLtLo : ((L : Rat) * rp2 d.e2 <
        (K : Rat) * (10 : Rat) ^
          ((zigStep3Finite t d).e10 + (n : Int))) <->
      L * P < K * T := by
    have h := rat_lt_iff_mul_scale hDpos hCpos hAbinL hBdec
    rw [h]
    exact Rat.natCast_lt_natCast
  have hLtHi : ((K : Rat) * (10 : Rat) ^
          ((zigStep3Finite t d).e10 + (n : Int)) <
        (U : Rat) * rp2 d.e2) <-> K * T < U * P := by
    have h := rat_lt_iff_mul_scale hDpos hCpos hBdec hAbinU
    rw [h]
    exact Rat.natCast_lt_natCast
  have hEqLo : ((L : Rat) * rp2 d.e2 =
        (K : Rat) * (10 : Rat) ^
          ((zigStep3Finite t d).e10 + (n : Int))) <->
      L * P = K * T := by
    have h := rat_eq_iff_mul_scale hDpos hCpos hAbinL hBdec
    rw [h]
    exact Rat.natCast_inj
  have hEqHi : ((U : Rat) * rp2 d.e2 =
        (K : Rat) * (10 : Rat) ^
          ((zigStep3Finite t d).e10 + (n : Int))) <->
      U * P = K * T := by
    have h := rat_eq_iff_mul_scale hDpos hCpos hAbinU hBdec
    rw [h]
    exact Rat.natCast_inj
  have haccIff : d.acceptBounds = true <-> d.m2 % 2 = 0 := by
    rw [hacc, decide_eq_true_eq]
  rw [exactBinary64IntervalContains_iff_cell d K
    ((zigStep3Finite t d).e10 + (n : Int)) hM hmm hacc]
  rw [<- hloVal, <- hhiVal]
  simp only [hLtLo, hLtHi, hEqLo, hEqHi, haccIff]

/-- Endpoint/flag package expected from the concrete Step-4 shortest-grid
sharpness proof. -/
private def RyuStep4SharpEndpoints (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true ->
  (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) ->
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  let fin := zigStep4Fn (zigStep4Init iv)
  let P := ryuStepP d
  let D := ryuStepD d
  let N := 10 ^ fin.removed
  let L := 4 * d.m2 - 1 - d.mmShift
  let U := 4 * d.m2 + 2
  let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
  fin.vm = (L * P) / (D * N) ∧
  (fin.vp = (U * P) / (D * N) ∨
    (fin.vp = (U * P) / (D * N) - 1 ∧ D * N ∣ U * P)) ∧
  (d.acceptBounds = true -> fin.vp = (U * P) / (D * N)) ∧
  fin.vm ≤ fin.vp ∧
  fin.vp / 10 ≤ fin.vm / 10 ∧
  (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P < K * D * N ->
    fin.vm < K) ∧
  (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P = K * D * N ->
    d.acceptBounds = true ->
    fin.vm = K ∧ fin.vmIsTrailingZeros = true)

/-- The remaining lower-boundary/min-normal component of the Step-4 grid
sharpness package. -/
private def RyuStep4LowerSharp (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true ->
  (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) ->
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  let fin := zigStep4Fn (zigStep4Init iv)
  let P := ryuStepP d
  let D := ryuStepD d
  let N := 10 ^ fin.removed
  let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
  (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P < K * D * N ->
    fin.vm < K) ∧
  (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P = K * D * N ->
    d.acceptBounds = true ->
    fin.vm = K ∧ fin.vmIsTrailingZeros = true)

private theorem step4_vm_nondivisible_of_flag (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).vmIsTrailingZeros = true ->
    (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).vm % 10 ≠ 0 := by
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  intro hflag
  have hflag0 : iv.vmIsTrailingZeros = true := by
    have h := zigStep4Fn_vmIsTrailingZeros_imp (zigStep4Init iv)
      (by simpa [d, iv] using hflag)
    simpa [iv, zigStep4Init] using h
  have hshape : ZigRyu64BackendShape t := by
    rcases ht with rfl | rfl
    · exact zigRyu64FullBackend_shape
    · exact zigRyu64SmallBackend_shape
  have hinitpos : 0 < (zigStep4Init iv).vm := by
    dsimp only [zigStep4Init]
    have hp := hshape.step3_trailing_vm_positive bits hfin hnz (by simpa [d, iv] using hflag0)
    simpa [d, iv] using hp
  let t0 := zigShortestLoopFn (zigStep4Init iv)
  have hfn : zigStep4Fn (zigStep4Init iv) =
      if t0.vmIsTrailingZeros then zigTrailingLoopFn t0 else t0 := rfl
  rw [hfn] at hflag ⊢
  by_cases htr : t0.vmIsTrailingZeros = true
  · rw [if_pos htr] at hflag ⊢
    have hpos : 0 < t0.vm :=
      zigShortestLoopFn_vm_pos_of_initial (zigStep4Init iv) hinitpos (by simpa [t0] using htr)
    have hloop : ZigTrailingLoop t0 (zigTrailingLoopFn t0) :=
      zigTrailingLoopFn_run hpos
    exact zigTrailingLoop_final_vm_nondivisible hloop
  · have hfalse : t0.vmIsTrailingZeros = false := by
      cases h : t0.vmIsTrailingZeros <;> simp_all
    rw [if_neg htr] at hflag ⊢
    exact absurd hflag htr

private theorem no_multiple_ten_of_sharp (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hsharp : RyuStep4SharpEndpoints t)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (K : Nat) (hKpos : 0 < K) (hKmod : K % 10 = 0) :
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    ¬ ExactBinary64IntervalContains d K (iv.e10 + (fin.removed : Int)) := by
  intro d iv fin hcell
  let P := ryuStepP d
  let D := ryuStepD d
  let N := 10 ^ fin.removed
  let T := D * N
  let L := 4 * d.m2 - 1 - d.mmShift
  let U := 4 * d.m2 + 2
  let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
  have hTpos : 0 < T := by
    dsimp only [T, D, ryuStepD]
    split
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hsh0 := hsharp bits hfin hnz
  dsimp only at hsh0
  have hsh : fin.vm = (L * P) / (D * N) ∧
      (fin.vp = (U * P) / (D * N) ∨
        (fin.vp = (U * P) / (D * N) - 1 ∧ D * N ∣ U * P)) ∧
      (d.acceptBounds = true -> fin.vp = (U * P) / (D * N)) ∧
      fin.vm ≤ fin.vp ∧ fin.vp / 10 ≤ fin.vm / 10 ∧
      (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P < K * D * N ->
        fin.vm < K) ∧
      (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P = K * D * N ->
        d.acceptBounds = true ->
        fin.vm = K ∧ fin.vmIsTrailingZeros = true) := by
    simpa only [d, iv, fin, P, D, N, L, U, Ltrue] using hsh0
  obtain ⟨hvmEq, hvpDisj, hvpAcc, horder, hstop, hlowerStrict, hlowerEq⟩ := hsh
  have hK0 := (exactInterval_iff_int_bounds t bits hfin hnz K fin.removed).mp hcell
  have hKbounds' : (Ltrue * P < K * T ∧ K * T < U * P) ∨
      (Ltrue * P = K * T ∧ d.acceptBounds = true) ∨
      (U * P = K * T ∧ d.acceptBounds = true) := by
    simpa only [d, P, D, N, T, Ltrue, U] using hK0
  have hm2pos : 0 < d.m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  have hLleU : Ltrue ≤ U := by
    dsimp only [Ltrue, U]
    omega
  have hKupperLe : K * T ≤ U * P := by
    rcases hKbounds' with h | h | h
    · exact Nat.le_of_lt h.2
    · rw [<- h.1]
      exact Nat.mul_le_mul_right P hLleU
    · exact Nat.le_of_eq h.1.symm
  have hKlowerLe : Ltrue * P ≤ K * T := by
    rcases hKbounds' with h | h | h
    · exact Nat.le_of_lt h.1
    · exact Nat.le_of_eq h.1
    · rw [<- h.1]
      exact Nat.mul_le_mul_right P hLleU
  have hKupperAccept : K * T = U * P -> d.acceptBounds = true := by
    intro heq
    rcases hKbounds' with h | h | h
    · exact absurd heq (Nat.ne_of_lt h.2)
    · exact h.2
    · exact h.2
  have hKvp : K ≤ fin.vp := by
    by_cases heq : K * T = U * P
    · have hacc := hKupperAccept heq
      have hvpEq := hvpAcc hacc
      rw [hvpEq]
      have hTequ : D * N = T := rfl
      rw [hTequ, <- heq]
      exact Nat.le_of_eq (Nat.mul_div_cancel K hTpos).symm
    · have hlt : K * T < U * P := Nat.lt_of_le_of_ne hKupperLe heq
      rcases hvpDisj with hvpEq | ⟨hvpMinus, hTdvd⟩
      · rw [hvpEq]
        have hTequ : D * N = T := rfl
        rw [hTequ]
        exact (Nat.le_div_iff_mul_le hTpos).mpr (Nat.le_of_lt hlt)
      · obtain ⟨k, hk⟩ := hTdvd
        have hTequ : D * N = T := rfl
        have hdiv : (U * P) / (D * N) = k := by
          rw [hTequ, hk]
          have : T * k = k * T := Nat.mul_comm T k
          rw [this]
          exact Nat.mul_div_cancel k hTpos
        have hKltk : K < k := by
          have hlt' : K * T < k * T := by
            calc K * T < U * P := hlt
              _ = T * k := hk
              _ = k * T := Nat.mul_comm T k
          exact Nat.lt_of_mul_lt_mul_right hlt'
        have hKle : K ≤ k - 1 := by omega
        rw [hvpMinus, hdiv]
        exact hKle
  have hLtU : Ltrue < U := by
    dsimp only [Ltrue, U]
    have hm2ge : 1 ≤ d.m2 := hm2pos
    omega
  have hPposNat : 0 < P := by
    dsimp only [P, ryuStepP]
    split
    · exact Nat.pow_pos (by decide : 0 < 2)
    · exact Nat.pow_pos (by decide : 0 < 5)
  have hKassoc : K * D * N = K * T := by
    dsimp only [T]
    rw [Nat.mul_assoc]
  have hlow : fin.vm < K ∨ (fin.vm = K ∧ fin.vmIsTrailingZeros = true) := by
    rcases hKbounds' with h | h | h
    · exact Or.inl (hlowerStrict K hKpos hKmod (by rw [hKassoc]; exact h.1))
    · exact Or.inr (hlowerEq K hKpos hKmod (by rw [hKassoc]; exact h.1) h.2)
    · have hstrict : Ltrue * P < U * P :=
        Nat.mul_lt_mul_of_pos_right hLtU hPposNat
      have hstrict' : Ltrue * P < K * T := by
        rwa [h.1] at hstrict
      exact Or.inl (hlowerStrict K hKpos hKmod
        (by rw [hKassoc]; exact hstrict'))
  rcases hlow with hvmLtK | ⟨hvmEqK, hflag⟩
  · have hstopEq : fin.vp / 10 = fin.vm / 10 :=
      Nat.le_antisymm hstop (Nat.div_le_div_right horder)
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hKmod
    have hrleVp : r ≤ fin.vp / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
      have hKle : 10 * r ≤ fin.vp := by
        simpa only [hr] using hKvp
      omega
    have hrleVm : r ≤ fin.vm / 10 := by
      rw [<- hstopEq]
      exact hrleVp
    have hKleVm : K ≤ fin.vm := by
      rw [hr]
      have h1 : 10 * r ≤ 10 * (fin.vm / 10) := Nat.mul_le_mul_left 10 hrleVm
      have h2 : 10 * (fin.vm / 10) ≤ fin.vm := by
        simpa only [Nat.mul_comm] using Nat.div_mul_le_self fin.vm 10
      exact Nat.le_trans h1 h2
    omega
  · exact (step4_vm_nondivisible_of_flag t ht bits hfin hnz hflag)
      (by rw [hvmEqK]; exact hKmod)

private theorem nat_pred_div_eq (k M : Nat) (hM : 0 < M) :
    (k - 1) / M = k / M ∨ ((k - 1) / M = k / M - 1 ∧ M ∣ k) := by
  by_cases hk : k = 0
  · left
    rw [hk]
  · by_cases hd : M ∣ k
    · right
      refine ⟨?_, hd⟩
      obtain ⟨q, hq⟩ := hd
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | hp
        · subst q
          simp at hq
          exact absurd hq hk
        · exact hp
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos) with ⟨q', hq'⟩
      subst q
      rw [hq, Nat.mul_succ]
      have hsub : M * q' + M - 1 = (M - 1) + M * q' := by omega
      rw [hsub, Nat.add_mul_div_left (M - 1) q' hM,
        Nat.div_eq_of_lt (by omega : M - 1 < M)]
      have hdiv : (M * q' + M) / M = q' + 1 := by
        rw [<- Nat.mul_succ M q']
        exact Nat.mul_div_cancel_left (q' + 1) hM
      rw [hdiv]
      omega
    · left
      have hmod : k % M ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      have hmodpos : 0 < k % M := Nat.pos_of_ne_zero hmod
      have hdec := Nat.div_add_mod k M
      have hsub : k - 1 = (k % M - 1) + M * (k / M) := by
        calc
          k - 1 = (M * (k / M) + k % M) - 1 := by rw [hdec]
          _ = M * (k / M) + (k % M - 1) := by
            rw [Nat.add_sub_assoc hmodpos (M * (k / M))]
          _ = (k % M - 1) + M * (k / M) := by rw [Nat.add_comm]
      rw [hsub, Nat.add_mul_div_left (k % M - 1) (k / M) hM,
        Nat.div_eq_of_lt (by have := Nat.mod_lt k hM; omega :
          k % M - 1 < M), Nat.zero_add]

private theorem step4_sharp_core (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let P := ryuStepP d
    let D := ryuStepD d
    let N := 10 ^ fin.removed
    let L := 4 * d.m2 - 1 - d.mmShift
    let U := 4 * d.m2 + 2
    fin.vm = (L * P) / (D * N) ∧
      (fin.vp = (U * P) / (D * N) ∨
        (fin.vp = (U * P) / (D * N) - 1 ∧ D * N ∣ U * P)) ∧
      (d.acceptBounds = true → fin.vp = (U * P) / (D * N)) ∧
      fin.vm ≤ fin.vp ∧ fin.vp / 10 ≤ fin.vm / 10 := by
  intro d iv fin P D N L U
  have he2b : -1076 ≤ d.e2 ∧ d.e2 ≤ 969 := by
    simpa only [d] using zigDecodeFiniteF64_e2_bounds bits hfin
  have hm2lt : d.m2 < 2 ^ 53 := by
    simpa only [d] using decode_m2_lt' bits
  have hmm : d.mmShift ≤ 1 := by
    simpa only [d] using decode_mm_le' bits
  have hm2pos : 0 < d.m2 := by
    simpa only [d] using
      (Nat.lt_of_lt_of_le (by decide : 0 < 1)
        (decode_m2_pos_of_ne' bits hnz))
  have hstep := step3_exact_concrete t ht d he2b.1 he2b.2 hm2lt hmm hm2pos
  have hstep' : iv.vm = (L * P) / D ∧ iv.vr = (4 * d.m2 * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
    simpa only [P, D, L, U, iv] using hstep
  obtain ⟨hvm, hvr, hvp, haccVp⟩ := hstep'
  have hDpos : 0 < D := by
    dsimp only [D, ryuStepD]
    split <;> exact Nat.pow_pos (by decide : 0 < 10)
  have hPD : D ≤ P := by
    dsimp only [P, D, ryuStepP, ryuStepD]
    by_cases he2 : 0 ≤ d.e2
    · simp only [if_pos he2]
      refine (zigPosStep3Scale_bounds d.e2.toNat ?_).1
      have hval : (d.e2.toNat : Int) = d.e2 := Int.toNat_of_nonneg he2
      omega
    · simp only [if_neg he2]
      refine (zigNegStep3Scale_bounds (-d.e2).toNat ?_).1
      have hval : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
        Int.toNat_of_nonneg (by omega)
      omega
  have hvm_vr : iv.vm ≤ iv.vr := by
    rw [hvm, hvr]
    exact Nat.div_le_div_right
      (Nat.mul_le_mul_right P (by dsimp only [L]; omega))
  have hLpos : 0 < L := by dsimp only [L]; omega
  have hvr_vp : iv.vr ≤ iv.vp := by
    rcases hvp with h | ⟨h, hdv⟩
    · rw [hvr, h]
      exact Nat.div_le_div_right
        (Nat.mul_le_mul_right P (by dsimp only [U]; omega))
    · rw [hvr, h]
      have hle : (4 * d.m2 * P) / D + 1 ≤ (U * P) / D := by
        rw [Nat.le_div_iff_mul_le hDpos]
        have h1 : ((4 * d.m2 * P) / D) * D ≤ 4 * d.m2 * P :=
          Nat.div_mul_le_self _ _
        have hprod : U * P = 4 * d.m2 * P + 2 * P := by
          dsimp only [U]
          rw [Nat.add_mul]
        have h2 : D ≤ 2 * P := by omega
        rw [Nat.add_mul ((4 * d.m2 * P) / D) 1 D, Nat.one_mul, hprod]
        omega
      omega
  have hord0 : (zigStep4Init iv).vm ≤ (zigStep4Init iv).vp := by
    dsimp only [zigStep4Init]
    exact Nat.le_trans hvm_vr hvr_vp
  obtain ⟨n, hrem, _, hfinvp, hfinvm, hfinle, _⟩ :=
    zigStep4Fn_summary (zigStep4Init iv) hord0
  have hn : fin.removed = n := by
    simpa only [fin, zigStep4Init, Nat.zero_add] using hrem
  have hfinvp' : fin.vp = iv.vp / 10 ^ n := by
    simpa only [fin, zigStep4Init] using hfinvp
  have hfinvm' : fin.vm = iv.vm / 10 ^ n := by
    simpa only [fin, zigStep4Init] using hfinvm
  have hfinle' : fin.vm ≤ fin.vp := by simpa only [fin] using hfinle
  have hvmEq : fin.vm = (L * P) / (D * N) := by
    rw [hfinvm', hvm]
    dsimp only [N]
    rw [hn, Nat.div_div_eq_div_mul]
  have hvpEq : fin.vp = (U * P) / (D * N) ∨
      (fin.vp = (U * P) / (D * N) - 1 ∧ D * N ∣ U * P) := by
    rw [hfinvp']
    dsimp only [N]
    rw [hn]
    rcases hvp with h | ⟨h, hdv⟩
    · left
      rw [h, Nat.div_div_eq_div_mul]
    · have hDdiv : (U * P) / D * D = U * P :=
        Nat.div_mul_cancel hdv
      let k := (U * P) / D
      have hk : U * P = D * k := by
        dsimp only [k]
        rw [Nat.mul_comm D ((U * P) / D)]
        exact hDdiv.symm
      have hkdiv : D * k / D = k := Nat.mul_div_cancel_left k hDpos
      rw [h, hk, hkdiv, Nat.mul_div_mul_left k (10 ^ n) hDpos]
      have hp := nat_pred_div_eq k (10 ^ n)
        (Nat.pow_pos (by decide : 0 < 10))
      rcases hp with hp | ⟨hp, hMk⟩
      · left
        exact hp
      · right
        refine ⟨hp, ?_⟩
        obtain ⟨r, hr⟩ := hMk
        refine ⟨r, ?_⟩
        rw [hr, Nat.mul_assoc]
  have hAccFin : d.acceptBounds = true → fin.vp = (U * P) / (D * N) := by
    intro hacc
    rw [hfinvp', haccVp hacc]
    dsimp only [N]
    rw [hn, Nat.div_div_eq_div_mul]
  have hstop : fin.vp / 10 ≤ fin.vm / 10 := by
    dsimp only [fin, zigStep4Fn]
    let t0 := zigShortestLoopFn (zigStep4Init iv)
    change (if t0.vmIsTrailingZeros then zigTrailingLoopFn t0 else t0).vp / 10 ≤
      (if t0.vmIsTrailingZeros then zigTrailingLoopFn t0 else t0).vm / 10
    by_cases htr : t0.vmIsTrailingZeros = true
    · rw [if_pos htr]
      have hinitflag : (zigStep4Init iv).vmIsTrailingZeros = true := by
        have hsf := zigShortestLoopFn_vmIsTrailingZeros_imp
          (zigStep4Init iv) (by simpa [t0] using htr)
        simpa only [zigStep4Init] using hsf
      have hshape : ZigRyu64BackendShape t := by
        rcases ht with rfl | rfl
        · exact zigRyu64FullBackend_shape
        · exact zigRyu64SmallBackend_shape
      have hinitpos : 0 < (zigStep4Init iv).vm := by
        dsimp only [zigStep4Init]
        have hp := hshape.step3_trailing_vm_positive bits hfin hnz
          (by simpa only [d, iv, zigStep4Init] using hinitflag)
        simpa only [d, iv] using hp
      have hpos : 0 < t0.vm :=
        zigShortestLoopFn_vm_pos_of_initial (zigStep4Init iv) hinitpos
          (by simpa [t0] using htr)
      have hstop0 : t0.vp / 10 ≤ t0.vm / 10 := by
        simpa only [t0] using
          zigShortestLoop_final_no_further_reduction
            (zigShortestLoopFn_run (zigStep4Init iv))
      obtain ⟨n2, _, hvp2, hvm2, _, _, _⟩ :=
        zigTrailingLoop_step_digits (zigTrailingLoopFn_run hpos)
      rw [hvp2, hvm2]
      have hdiv := Nat.div_le_div_right (c := 10 ^ n2) hstop0
      have hLv : (t0.vp / 10) / 10 ^ n2 = (t0.vp / 10 ^ n2) / 10 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      have hLm : (t0.vm / 10) / 10 ^ n2 = (t0.vm / 10 ^ n2) / 10 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rwa [hLv, hLm] at hdiv
    · rw [if_neg htr]
      simpa only [t0] using zigShortestLoop_final_no_further_reduction
        (zigShortestLoopFn_run (zigStep4Init iv))
  exact ⟨hvmEq, hvpEq, hAccFin, hfinle', hstop⟩

private theorem decode_mmShift_zero_m2 (bits : UInt64) :
    (zigDecodeFiniteF64 bits).mmShift = 0 -> (zigDecodeFiniteF64 bits).m2 = 2 ^ 52 := by
  intro h
  unfold zigDecodeFiniteF64 at h ⊢
  dsimp only at h ⊢
  by_cases hm : zigIeeeMantissa bits = 0
  · by_cases he : zigIeeeExponent bits = 0
    · simp [hm, he] at h
    · simp [hm, he]
  · simp [hm] at h

private theorem decode_mm_ne_true_fields (bits : UInt64)
    (hne : (zigDecodeFiniteF64 bits).mmShift ≠
      zigTrueMmShift (zigDecodeFiniteF64 bits)) :
    (zigDecodeFiniteF64 bits).m2 = 2 ^ 52 ∧
    (zigDecodeFiniteF64 bits).e2 = -1076 ∧
    (zigDecodeFiniteF64 bits).mmShift = 0 ∧
    zigTrueMmShift (zigDecodeFiniteF64 bits) = 1 ∧
    (zigDecodeFiniteF64 bits).acceptBounds = true := by
  unfold zigDecodeFiniteF64 zigTrueMmShift at hne ⊢
  dsimp only at hne ⊢
  by_cases hm : zigIeeeMantissa bits = 0
  · by_cases he : zigIeeeExponent bits = 0
    · simp [hm, he] at hne
    · by_cases he1 : zigIeeeExponent bits = 1
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hm, he, he1]
      · have hge2 : 2 ≤ zigIeeeExponent bits := by omega
        simp [hm, he, hge2] at hne
  · simp [hm] at hne

private theorem step3_pos_vmTrailing_of_lower_eq
    (t : ZigRyu64Backend) (hb1 : t.bound1 = 21) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2)
    (hacc : d.acceptBounds = true)
    (haccParity : d.acceptBounds = decide (d.m2 % 2 = 0))
    (hmm0m2 : d.mmShift = 0 -> d.m2 = 2 ^ 52)
    (K n : Nat) (hKmod : K % 10 = 0)
    (heq : (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat =
      K * (10 ^ zigPosStep3Q d.e2.toNat) * 10 ^ n) :
    (zigStep3Finite t d).vmIsTrailingZeros = true := by
  let e := d.e2.toNat
  let q := zigPosStep3Q e
  let L := 4 * d.m2 - 1 - d.mmShift
  have hqrew : zigLog10Pow2 d.e2.toNat -
      (if 3 < d.e2 then 1 else 0) = q :=
    zigPosLog_eq_Step3Q d he2
  have hRHSdvd : 5 ^ (q + n + 1) ∣ L * 2 ^ e := by
    have hKdvd := Nat.dvd_of_mod_eq_zero hKmod
    obtain ⟨K', hK'v⟩ := hKdvd
    rw [heq, hK'v]
    have hpow : 10 * 10 ^ q * 10 ^ n = 10 ^ (q + n + 1) := by
      calc
        10 * 10 ^ q * 10 ^ n = 10 ^ ((1 + q) + n) := by
          rw [show (10 : Nat) = 10 ^ 1 by rw [Nat.pow_one],
            <- Nat.pow_add, <- Nat.pow_add]
        _ = 10 ^ (q + n + 1) := by
          congr 1
          omega
    have h10 : 10 ^ (q + n + 1) =
        2 ^ (q + n + 1) * 5 ^ (q + n + 1) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    refine ⟨K' * 2 ^ (q + n + 1), ?_⟩
    calc
      (10 * K') * 10 ^ q * 10 ^ n = K' * (10 * 10 ^ q * 10 ^ n) := by ac_rfl
      _ = K' * 10 ^ (q + n + 1) := by rw [hpow]
      _ = K' * (2 ^ (q + n + 1) * 5 ^ (q + n + 1)) := by rw [h10]
      _ = 5 ^ (q + n + 1) * (K' * 2 ^ (q + n + 1)) := by ac_rfl
  have hcop : Nat.Coprime (5 ^ (q + n + 1)) (2 ^ e) :=
    (by decide : Nat.Coprime 5 2).pow (q + n + 1) e
  have h5dvdL : 5 ^ (q + n + 1) ∣ L :=
    hcop.dvd_of_dvd_mul_right hRHSdvd
  have hm2ge : 1 ≤ d.m2 := Nat.succ_le_of_lt hm2pos
  have hLpos : 0 < L := by dsimp only [L]; omega
  have hLlt : L < 2 ^ 55 := by
    have hmul := Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hm2lt)
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rw [hconst] at hmul
    dsimp only [L]
    omega
  have h5_24 : (5 : Nat) ^ 24 = 59604644775390625 := by decide
  have h5_23 : (5 : Nat) ^ 23 = 11920928955078125 := by decide
  have h2_55 : (2 : Nat) ^ 55 = 36028797018963968 := by decide
  have hq_le22 : q ≤ 22 := by
    by_cases hle : q ≤ 22
    · exact hle
    · exfalso
      have hpow24 : 5 ^ 24 ∣ L := by
        have hle24 : 24 ≤ q + n + 1 := by omega
        exact Nat.dvd_trans (Nat.pow_dvd_pow 5 hle24) h5dvdL
      obtain ⟨c, hc⟩ := hpow24
      have hcpos : 1 ≤ c := by
        by_cases hc0 : c = 0
        · have : L = 0 := by rw [hc, hc0]
          omega
        · omega
      have hLge : 59604644775390625 ≤ L := by
        rw [hc, h5_24]
        have := Nat.mul_le_mul_left 59604644775390625 hcpos
        simpa only [Nat.mul_one] using this
      omega
  have hq_le21 : q ≤ 21 := by
    by_cases hle : q ≤ 21
    · exact hle
    · exfalso
      have hq22 : q = 22 := by omega
      have h5dvd23 : 5 ^ 23 ∣ L := by
        have : 23 ≤ q + n + 1 := by omega
        exact Nat.dvd_trans (Nat.pow_dvd_pow 5 this) h5dvdL
      have hn0 : n = 0 := by
        by_cases hn : n = 0
        · exact hn
        · exfalso
          have hle24 : 24 ≤ q + n + 1 := by omega
          have hpow24 : 5 ^ 24 ∣ L :=
            Nat.dvd_trans (Nat.pow_dvd_pow 5 hle24) h5dvdL
          obtain ⟨c, hc⟩ := hpow24
          have hcpos : 1 ≤ c := by
            by_cases h0 : c = 0
            · have : L = 0 := by rw [hc, h0]
              omega
            · omega
          have hLge : 59604644775390625 ≤ L := by
            rw [hc, h5_24]
            have := Nat.mul_le_mul_left 59604644775390625 hcpos
            simpa only [Nat.mul_one] using this
          omega
      obtain ⟨c, hc⟩ := h5dvd23
      have hcpos : 1 ≤ c := by
        by_cases h0 : c = 0
        · have : L = 0 := by rw [hc, h0]
          omega
        · omega
      have hcle : c ≤ 3 := by
        rw [hc, h5_23] at hLlt
        by_cases hle3 : c ≤ 3
        · exact hle3
        · exfalso
          have hcge : 4 ≤ c := by omega
          have hmul : 11920928955078125 * 4 ≤ 11920928955078125 * c :=
            Nat.mul_le_mul_left 11920928955078125 hcge
          omega
      have hc13 : c = 1 ∨ c = 2 ∨ c = 3 := by omega
      have hmm01 : d.mmShift = 0 ∨ d.mmShift = 1 := by omega
      rcases hmm01 with hm0 | hm1
      · have hLval : L = 4 * 2 ^ 52 - 1 := by
          dsimp only [L]
          rw [hm0, hmm0m2 hm0]
        have hL5 : 5 ∣ L :=
          Nat.dvd_trans (Nat.pow_dvd_pow 5
            (Nat.succ_le_succ (Nat.zero_le (q + n)))) h5dvdL
        have hmod5 := Nat.mod_eq_zero_of_dvd hL5
        rw [hLval] at hmod5
        have hbad : ((4 : Nat) * 2 ^ 52 - 1) % 5 ≠ 0 := by decide
        exact hbad hmod5
      · have hpar : d.m2 % 2 = 0 := by
          have h := haccParity
          rw [hacc] at h
          exact of_decide_eq_true h.symm
        have hLmod4 : L % 4 = 2 := by
          dsimp only [L]
          rw [hm1]
          have hLval : 4 * d.m2 - 1 - 1 = 4 * d.m2 - 2 := by
            rw [Nat.sub_sub]
          rw [hLval]
          have hrepr : 4 * d.m2 - 2 = 2 + 4 * (d.m2 - 1) := by
            have h1 : 4 * d.m2 = 4 + 4 * (d.m2 - 1) := by
              calc
                4 * d.m2 = 4 * ((d.m2 - 1) + 1) := by
                  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm2pos)]
                _ = 4 * (d.m2 - 1) + 4 := by rw [Nat.mul_add, Nat.mul_one]
                _ = 4 + 4 * (d.m2 - 1) := by rw [Nat.add_comm]
            calc
              4 * d.m2 - 2 = (4 + 4 * (d.m2 - 1)) - 2 := by rw [h1]
              _ = (2 + (2 + 4 * (d.m2 - 1))) - 2 := by
                rw [show (4 : Nat) = 2 + 2 by decide, Nat.add_assoc]
              _ = 2 + 4 * (d.m2 - 1) := by rw [Nat.add_sub_cancel_left]
          rw [hrepr, Nat.add_mul_mod_self_left]
        rcases hc13 with hc1 | hc2 | hc3
        · have hL1 : L = 11920928955078125 := by rw [hc, hc1, h5_23, Nat.mul_one]
          rw [hL1] at hLmod4
          have hbad : (11920928955078125 : Nat) % 4 ≠ 2 := by decide
          exact hbad hLmod4
        · have hL2 : L = 2 * 11920928955078125 := by rw [hc, hc2, h5_23]
          have hadd : 4 * d.m2 - 2 = L := by
            dsimp only [L]
            rw [hm1, Nat.sub_sub]
          have hadd2 : 4 * d.m2 - 2 = 23841857910156250 := by
            rw [hadd, hL2]
          have hge : 2 ≤ 4 * d.m2 :=
            Nat.le_trans (by decide : 2 ≤ 4 * 1)
              (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hm2pos))
          have h4eq : 4 * d.m2 = 23841857910156252 := by
            have := congrArg (fun x => x + 2) hadd2
            rwa [Nat.sub_add_cancel hge] at this
          have hm2eq : d.m2 = 5960464477539063 := by
            have hconst : 23841857910156252 = 4 * 5960464477539063 := by decide
            rw [hconst] at h4eq
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4eq
          have hbad : d.m2 % 2 = 1 := by rw [hm2eq]
          exact (by decide : (0 : Nat) ≠ 1) (hpar ▸ hbad)
        · have hL3 : L = 3 * 11920928955078125 := by rw [hc, hc3, h5_23]
          rw [hL3] at hLmod4
          have hbad : (3 * 11920928955078125 : Nat) % 4 ≠ 2 := by decide
          exact hbad hLmod4
  have h5dvdLq : 5 ^ q ∣ L := by
    have hle : q ≤ q + n + 1 := by
      simpa only [Nat.add_assoc] using Nat.le_add_right q (n + 1)
    exact Nat.dvd_trans (Nat.pow_dvd_pow 5 hle) h5dvdL
  have hmv_mod : 4 * d.m2 % 5 ≠ 0 := by
    intro h0
    have hL5 : 5 ∣ L :=
      Nat.dvd_trans (Nat.pow_dvd_pow 5
        (Nat.succ_le_succ (Nat.zero_le (q + n)))) h5dvdL
    have hmod5 : L % 5 = 0 := Nat.mod_eq_zero_of_dvd hL5
    have hadd : 4 * d.m2 = L + 1 + d.mmShift := by dsimp only [L]; omega
    rw [hadd] at h0
    have hmod : (L + 1 + d.mmShift) % 5 = (1 + d.mmShift) % 5 := by
      rw [Nat.add_assoc, Nat.add_mod, hmod5]
      simp
    rw [hmod] at h0
    have hmm01 : d.mmShift = 0 ∨ d.mmShift = 1 := by omega
    rcases hmm01 with hm0 | hm1
    · rw [hm0] at h0
      have hbad : ((1 : Nat) + 0) % 5 ≠ 0 := by decide
      exact hbad h0
    · rw [hm1] at h0
      have hbad : ((1 : Nat) + 1) % 5 ≠ 0 := by decide
      exact hbad h0
  unfold zigStep3Finite
  rw [if_pos he2]
  dsimp only
  rw [hqrew]
  have hbd : decide (q ≤ t.bound1) = true := by
    rw [hb1]
    exact decide_eq_true hq_le21
  rw [if_pos hbd]
  have hmvD : decide (4 * d.m2 % 5 ≠ 0) = true := decide_eq_true hmv_mod
  have hcond : (decide (4 * d.m2 % 5 ≠ 0) && d.acceptBounds) = true := by
    rw [Bool.and_eq_true]
    exact ⟨hmvD, hacc⟩
  rw [if_pos hcond]
  exact (zigMultipleOfPowerOf5_iff (v := L) (p := q)
    (Nat.ne_of_gt hLpos)).mpr h5dvdLq

private theorem step3_neg_vmTrailing_of_lower_eq
    (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2)
    (hacc : d.acceptBounds = true)
    (K n : Nat) (hKmod : K % 10 = 0)
    (heq : (4 * d.m2 - 1 - d.mmShift) * 5 ^ (-d.e2).toNat =
      K * (10 ^ zigNegStep3Q (-d.e2).toNat) * 10 ^ n) :
    (zigStep3Finite t d).vmIsTrailingZeros = true := by
  let N := (-d.e2).toNat
  let q := zigNegStep3Q N
  let L := 4 * d.m2 - 1 - d.mmShift
  have hNval : (N : Int) = -d.e2 := by
    dsimp only [N]
    exact Int.toNat_of_nonneg (by omega)
  have hn : N ≤ 1076 := by omega
  have hqDef : q = zigLog10Pow5 N - (if 1 < -d.e2 then 1 else 0) := by
    show zigNegStep3Q N = _
    unfold zigNegStep3Q
    congr 1
    have hiff : 1 < -d.e2 ↔ 1 < N := by omega
    by_cases h : 1 < -d.e2
    · have h' : 1 < N := hiff.mp h
      simp [h, h']
    · have h' : ¬ 1 < N := fun hh => h (hiff.mpr hh)
      simp [h, h']
  have hqrew : zigLog10Pow5 N - (if 1 < -d.e2 then 1 else 0) = q := hqDef.symm
  have hRHSdvd : 2 ^ (q + n + 1) ∣ L * 5 ^ N := by
    have hK' := Nat.dvd_of_mod_eq_zero hKmod
    obtain ⟨K', hK'v⟩ := hK'
    rw [heq, hK'v]
    have hpow : 10 * 10 ^ q * 10 ^ n = 10 ^ (q + n + 1) := by
      calc
        10 * 10 ^ q * 10 ^ n = 10 ^ ((1 + q) + n) := by
          rw [show (10 : Nat) = 10 ^ 1 by rw [Nat.pow_one],
            <- Nat.pow_add, <- Nat.pow_add]
        _ = 10 ^ (q + n + 1) := by
          congr 1
          omega
    have h10 : 10 ^ (q + n + 1) =
        2 ^ (q + n + 1) * 5 ^ (q + n + 1) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    refine ⟨K' * 5 ^ (q + n + 1), ?_⟩
    calc
      (10 * K') * 10 ^ q * 10 ^ n = K' * (10 * 10 ^ q * 10 ^ n) := by ac_rfl
      _ = K' * 10 ^ (q + n + 1) := by rw [hpow]
      _ = K' * (2 ^ (q + n + 1) * 5 ^ (q + n + 1)) := by rw [h10]
      _ = 2 ^ (q + n + 1) * (K' * 5 ^ (q + n + 1)) := by ac_rfl
  have hcop : Nat.Coprime (2 ^ (q + n + 1)) (5 ^ N) :=
    (by decide : Nat.Coprime 2 5).pow (q + n + 1) N
  have h2dvdL : 2 ^ (q + n + 1) ∣ L :=
    hcop.dvd_of_dvd_mul_right hRHSdvd
  have h2dvdL' : 2 ∣ L := by
    have hpow : 2 ^ 1 ∣ 2 ^ (q + n + 1) :=
      Nat.pow_dvd_pow 2 (by omega : 1 ≤ q + n + 1)
    exact Nat.dvd_trans (by simpa using hpow) h2dvdL
  have hm2ge : 1 ≤ d.m2 := Nat.succ_le_of_lt hm2pos
  have hLmod2_of_zero : d.mmShift = 0 -> L % 2 = 1 := by
    intro h0
    dsimp only [L]
    rw [h0]
    have hLval : 4 * d.m2 - 1 - 0 = 4 * d.m2 - 1 := by omega
    rw [hLval]
    have hrepr : 4 * d.m2 - 1 = 1 + 2 * (2 * d.m2 - 1) := by omega
    rw [hrepr, Nat.add_mul_mod_self_left]
  have hLmod4_of_one : d.mmShift = 1 -> L % 4 = 2 := by
    intro h1
    dsimp only [L]
    rw [h1]
    have hLval : 4 * d.m2 - 1 - 1 = 4 * d.m2 - 2 := by omega
    rw [hLval]
    have hrepr : 4 * d.m2 - 2 = 2 + 4 * (d.m2 - 1) := by omega
    rw [hrepr, Nat.add_mul_mod_self_left]
  have hmm1 : d.mmShift = 1 := by
    rcases (by omega : d.mmShift = 0 ∨ d.mmShift = 1) with h0 | h1
    · exfalso
      have hmod : L % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvdL'
      rw [hLmod2_of_zero h0] at hmod
      exact (by decide : (1 : Nat) ≠ 0) hmod
    · exact h1
  have hqle1 : q ≤ 1 := by
    by_cases hle : q ≤ 1
    · exact hle
    · exfalso
      have hq2 : 2 ≤ q := by omega
      have h4dvdL : 4 ∣ L := by
        have hpow : 2 ^ 2 ∣ 2 ^ (q + n + 1) :=
          Nat.pow_dvd_pow 2 (by omega : 2 ≤ q + n + 1)
        have h4pow : 4 ∣ 2 ^ (q + n + 1) := by
          simpa using hpow
        exact Nat.dvd_trans h4pow h2dvdL
      have hmod := Nat.mod_eq_zero_of_dvd h4dvdL
      rw [hLmod4_of_one hmm1] at hmod
      omega
  unfold zigStep3Finite
  rw [if_neg he2]
  dsimp only
  rw [hqrew]
  by_cases hqd : decide (q ≤ 1) = true
  · rw [if_pos hqd]
    have hmd : decide (d.mmShift = 1) = true := decide_eq_true hmm1
    rw [if_pos hacc]
    exact hmd
  · exfalso
    exact hqd (decide_eq_true hqle1)

private theorem minNormal_step4_values_fields (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hm2 : (zigDecodeFiniteF64 bits).m2 = 2 ^ 52)
    (he2 : (zigDecodeFiniteF64 bits).e2 = -1076)
    (hmm : (zigDecodeFiniteF64 bits).mmShift = 0)
    (hacc : (zigDecodeFiniteF64 bits).acceptBounds = true) :
    let d := zigDecodeFiniteF64 bits
    let fin := zigStep4Fn (zigStep4Init (zigStep3Finite t d))
    fin.removed = 1 ∧ fin.vm = 22250738585072012 ∧
      fin.vr = 22250738585072013 ∧ fin.vp = 22250738585072016 := by
  intro d fin
  let iv := zigStep3Finite t d
  have hm2d : d.m2 = 2 ^ 52 := by simpa only [d] using hm2
  have he2d : d.e2 = -1076 := by simpa only [d] using he2
  have hmmd : d.mmShift = 0 := by simpa only [d] using hmm
  have haccd : d.acceptBounds = true := by simpa only [d] using hacc
  have hd : d.m2 = 2 ^ 52 ∧ d.e2 = -1076 ∧ d.mmShift = 0 ∧
      d.acceptBounds = true := ⟨hm2d, he2d, hmmd, haccd⟩
  obtain ⟨hm2, he2, hmm, hacc⟩ := hd
  have hq751 : zigNegStep3Q 1076 = 751 := by decide
  have he2b : -1076 ≤ d.e2 ∧ d.e2 ≤ 969 := by omega
  have hm2lt : d.m2 < 2 ^ 53 := by rw [hm2]; decide
  have hmmle : d.mmShift ≤ 1 := by omega
  have hm2pos : 0 < d.m2 := by rw [hm2]; decide
  have hstep := step3_exact_concrete t ht d he2b.1 he2b.2 hm2lt hmmle hm2pos
  have hstep' : iv.vm = ((4 * d.m2 - 1 - d.mmShift) * ryuStepP d) / ryuStepD d ∧
      iv.vr = ((4 * d.m2) * ryuStepP d) / ryuStepD d ∧
      (iv.vp = ((4 * d.m2 + 2) * ryuStepP d) / ryuStepD d ∨
        (iv.vp = ((4 * d.m2 + 2) * ryuStepP d) / ryuStepD d - 1 ∧
          ryuStepD d ∣ (4 * d.m2 + 2) * ryuStepP d)) ∧
      (d.acceptBounds = true ->
        iv.vp = ((4 * d.m2 + 2) * ryuStepP d) / ryuStepD d) := by
    simpa only [iv] using hstep
  obtain ⟨hvmF, hvrF, hvpF, haccVpF⟩ := hstep'
  have hP : ryuStepP d = 5 ^ 1076 := by
    dsimp only [ryuStepP]
    rw [he2]
    rw [if_neg (by decide : ¬ (0 : Int) ≤ (-1076 : Int))]
    have hto : (-(-1076 : Int)).toNat = 1076 := by decide
    rw [hto]
  have hD : ryuStepD d = 10 ^ 751 := by
    dsimp only [ryuStepD]
    rw [he2]
    rw [if_neg (by decide : ¬ (0 : Int) ≤ (-1076 : Int))]
    have hto : (-(-1076 : Int)).toNat = 1076 := by decide
    rw [hto, hq751]
  have hivm : iv.vm = 222507385850720125 := by
    rw [hvmF, hm2, hmm, hP, hD]
  have hivr : iv.vr = 222507385850720138 := by
    rw [hvrF, hm2, hP, hD]
  have hivp : iv.vp = 222507385850720163 := by
    rw [haccVpF hacc, hm2, hP, hD]
  have he2neg : ¬ 0 ≤ d.e2 := by rw [he2]; decide
  have hivflag : iv.vmIsTrailingZeros = false := by
    dsimp only [iv]
    unfold zigStep3Finite
    rw [if_neg he2neg]
    dsimp only
    rw [zigNegLog_eq_Step3Q d he2neg]
    have hto : (-d.e2).toNat = 1076 := by rw [he2]; decide
    rw [hto, hq751]
    have hqnot : decide ((751 : Nat) ≤ 1) = false := by decide
    simp only [hqnot]
    rfl
  have hcond0 : (zigStep4Init iv).vp / 10 > (zigStep4Init iv).vm / 10 := by
    dsimp only [zigStep4Init]
    rw [hivp, hivm]
    decide
  have hcond1 : ¬ (zigStep4Step (zigStep4Init iv)).vp / 10 >
      (zigStep4Step (zigStep4Init iv)).vm / 10 := by
    dsimp only [zigStep4Step, zigStep4Init]
    rw [hivp, hivm]
    decide
  have hloop : zigShortestLoopFn (zigStep4Init iv) =
      zigStep4Step (zigStep4Init iv) := by
    rw [zigShortestLoopFn]
    rw [dif_pos hcond0]
    rw [zigShortestLoopFn]
    rw [dif_neg hcond1]
  have hstepflag : (zigStep4Step (zigStep4Init iv)).vmIsTrailingZeros = false := by
    dsimp only [zigStep4Step, zigStep4Init]
    rw [hivflag]
    simp
  have hfn : zigStep4Fn (zigStep4Init iv) =
      zigStep4Step (zigStep4Init iv) := by
    unfold zigStep4Fn
    rw [hloop]
    rw [if_neg (by simp [hstepflag])]
  have hfin_eq : fin = zigStep4Step (zigStep4Init iv) := by
    dsimp only [fin]
    exact hfn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfin_eq]
    dsimp only [zigStep4Step, zigStep4Init]
  · rw [hfin_eq]
    dsimp only [zigStep4Step, zigStep4Init]
    rw [hivm]
  · rw [hfin_eq]
    dsimp only [zigStep4Step, zigStep4Init]
    rw [hivr]
  · rw [hfin_eq]
    dsimp only [zigStep4Step, zigStep4Init]
    rw [hivp]

private theorem four_mul_sub_two_minNormal (m : Nat) (hm : 0 < m) :
    (4 * m - 2) % 4 = 2 := by
  have hrepr : 4 * m - 2 = 2 + 4 * (m - 1) := by omega
  rw [hrepr, Nat.add_mul_mod_self_left]

private theorem minNormal_lowerSharp_fields (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hm2 : (zigDecodeFiniteF64 bits).m2 = 2 ^ 52)
    (he2 : (zigDecodeFiniteF64 bits).e2 = -1076)
    (hmm : (zigDecodeFiniteF64 bits).mmShift = 0)
    (htrue : zigTrueMmShift (zigDecodeFiniteF64 bits) = 1)
    (hacc : (zigDecodeFiniteF64 bits).acceptBounds = true) :
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let P := ryuStepP d
    let D := ryuStepD d
    let N := 10 ^ fin.removed
    let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
    (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P < K * D * N -> fin.vm < K) ∧
    (∀ K : Nat, 0 < K -> K % 10 = 0 -> Ltrue * P = K * D * N ->
      d.acceptBounds = true -> fin.vm = K ∧ fin.vmIsTrailingZeros = true) := by
  intro d iv fin P D N Ltrue
  have hvals := minNormal_step4_values_fields t ht bits hm2 he2 hmm hacc
  have hvals' : fin.removed = 1 ∧ fin.vm = 22250738585072012 ∧
      fin.vr = 22250738585072013 ∧ fin.vp = 22250738585072016 := by
    simpa only [d, fin] using hvals
  have hP : P = 5 ^ 1076 := by
    dsimp only [P, ryuStepP]
    rw [he2]
    rw [if_neg (by decide : ¬ (0 : Int) ≤ (-1076 : Int))]
    have hto : (-(-1076 : Int)).toNat = 1076 := by decide
    rw [hto]
  have hD : D = 10 ^ 751 := by
    dsimp only [D, ryuStepD]
    rw [he2]
    rw [if_neg (by decide : ¬ (0 : Int) ≤ (-1076 : Int))]
    have hto : (-(-1076 : Int)).toNat = 1076 := by decide
    have hq751 : zigNegStep3Q 1076 = 751 := by decide
    rw [hto, hq751]
  have hN : N = 10 := by
    dsimp only [N]
    rw [hvals'.1]
  have hL : Ltrue = 18014398509481982 := by
    dsimp only [Ltrue]
    rw [hm2, htrue]
  have hT : D * N = 10 ^ 752 := by
    rw [hD, hN]
  have hpowfac : 5 ^ 1076 = 5 ^ 324 * 5 ^ 752 := by
    rw [show (1076 : Nat) = 324 + 752 by decide, Nat.pow_add]
  have hpow10 : 10 ^ 752 = 2 ^ 752 * 5 ^ 752 := by
    rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
  have hbound : 22250738585072010 * 2 ^ 752 ≤
      18014398509481982 * 5 ^ 324 := by decide
  have hbound10 : 22250738585072010 * 10 ^ 752 ≤
      18014398509481982 * 5 ^ 1076 := by
    have hmul := Nat.mul_le_mul_right (5 ^ 752) hbound
    calc
      22250738585072010 * 10 ^ 752
          = (22250738585072010 * 2 ^ 752) * 5 ^ 752 := by rw [hpow10]
      _ ≤ (18014398509481982 * 5 ^ 324) * 5 ^ 752 := hmul
      _ = 18014398509481982 * 5 ^ 1076 := by rw [hpowfac]
  have hKL : ∀ K : Nat, K % 10 = 0 -> K ≤ 22250738585072012 ->
      K ≤ 22250738585072010 := by
    intro K hKmod hle
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hKmod
    omega
  constructor
  · intro K hKpos hKmod hlow
    rw [hvals'.2.1]
    by_cases hle : K ≤ 22250738585072012
    · exfalso
      have hKle := hKL K hKmod hle
      have hlow' : 18014398509481982 * 5 ^ 1076 < K * 10 ^ 752 := by
        rw [hL, hP, hD, hN] at hlow
        have h10 : 10 ^ 751 * 10 = 10 ^ 752 := by
          rw [show (752 : Nat) = 751 + 1 by decide, Nat.pow_succ]
        simpa only [Nat.mul_assoc, h10] using hlow
      have hKleR : K * 10 ^ 752 ≤ 22250738585072010 * 10 ^ 752 :=
        Nat.mul_le_mul_right (10 ^ 752) hKle
      exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlow'
        (Nat.le_trans hKleR hbound10))
    · exact Nat.lt_of_not_le hle
  · intro K hKpos hKmod heq haccK
    exfalso
    have heq' : 18014398509481982 * 5 ^ 1076 = K * 10 ^ 752 := by
      rw [hL, hP, hD, hN] at heq
      have h10 : 10 ^ 751 * 10 = 10 ^ 752 := by
        rw [show (752 : Nat) = 751 + 1 by decide, Nat.pow_succ]
      simpa only [Nat.mul_assoc, h10] using heq
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hKmod
    rw [hr] at heq'
    have hRmod : (r * 10 ^ 753) % 4 = 0 := by
      have hdiv : 4 ∣ 10 ^ 753 := by
        refine ⟨25 * 10 ^ 751, ?_⟩
        have hp : (10 : Nat) ^ 753 = 10 ^ 2 * 10 ^ 751 := by
          rw [<- Nat.pow_add]
        rw [hp, show (10 : Nat) ^ 2 = 4 * 25 by decide]
      have hdvdR : 4 ∣ r * 10 ^ 753 := by
        obtain ⟨c, hc⟩ := hdiv
        refine ⟨r * c, ?_⟩
        rw [hc]
        ac_rfl
      exact Nat.mod_eq_zero_of_dvd hdvdR
    have hEqMod : (18014398509481982 * 5 ^ 1076) % 4 = 2 := by
      have h5 : 5 ^ 1076 % 4 = 1 := by
        rw [Nat.pow_mod, show (5 : Nat) % 4 = 1 by decide]
      calc
        (18014398509481982 * 5 ^ 1076) % 4
            = ((18014398509481982 % 4) * (5 ^ 1076 % 4)) % 4 := by
              rw [Nat.mul_mod]
        _ = (2 * 1) % 4 := by
          rw [h5]
        _ = 2 := by decide
    have hLmod : (18014398509481982 * 5 ^ 1076) % 4 = (r * 10 ^ 753) % 4 :=
      congrArg (fun x => x % 4) (by
        rwa [show (10 * r) * 10 ^ 752 = r * 10 ^ 753 by ac_rfl] at heq')
    rw [hRmod, hEqMod] at hLmod
    exact (by decide : (2 : Nat) ≠ 0) hLmod

private theorem step4_lower_strict_normal (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (K : Nat) :
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let P := ryuStepP d
    let D := ryuStepD d
    let N := 10 ^ fin.removed
    let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
    d.mmShift = zigTrueMmShift d ->
    Ltrue * P < K * D * N -> fin.vm < K := by
  intro d iv fin P D N Ltrue hmmEq hlow
  have hcore := step4_sharp_core t ht bits hfin hnz
  have hvmEq : fin.vm =
      ((4 * d.m2 - 1 - d.mmShift) * P) / (D * N) := by
    simpa only [d, iv, fin, P, D, N] using hcore.1
  have hTpos : 0 < D * N := by
    have hDpos : 0 < D := by
      dsimp only [D, ryuStepD]
      split <;> exact Nat.pow_pos (by decide : 0 < 10)
    have hNpos : 0 < N := Nat.pow_pos (by decide : 0 < 10)
    exact Nat.mul_pos hDpos hNpos
  have hLsrc : 4 * d.m2 - 1 - d.mmShift = Ltrue := by
    dsimp only [Ltrue]
    rw [hmmEq]
  have hfinEq : fin.vm = (Ltrue * P) / (D * N) := by
    rw [hvmEq, hLsrc]
  have hKassoc : K * D * N = K * (D * N) := Nat.mul_assoc K D N
  rw [hfinEq, Nat.div_lt_iff_lt_mul hTpos]
  rw [<- hKassoc]
  exact hlow

private theorem four_mul_sub_one_sub_pos {a b : Nat} (ha : 1 ≤ a) (hb : b ≤ 1) :
    0 < 4 * a - 1 - b := by
  omega

private theorem step4_lower_eq_normal (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (K : Nat) (hKmod : K % 10 = 0) :
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let P := ryuStepP d
    let D := ryuStepD d
    let N := 10 ^ fin.removed
    let Ltrue := 4 * d.m2 - 1 - zigTrueMmShift d
    d.mmShift = zigTrueMmShift d ->
    d.acceptBounds = true ->
    Ltrue * P = K * D * N ->
    fin.vm = K ∧ fin.vmIsTrailingZeros = true := by
  intro d iv fin P D N Ltrue hmmEq hacc heq
  have hcore := step4_sharp_core t ht bits hfin hnz
  have hvmEq : fin.vm =
      ((4 * d.m2 - 1 - d.mmShift) * P) / (D * N) := by
    simpa only [d, iv, fin, P, D, N] using hcore.1
  have hDpos : 0 < D := by
    dsimp only [D, ryuStepD]
    split <;> exact Nat.pow_pos (by decide : 0 < 10)
  have hNpos : 0 < N := Nat.pow_pos (by decide : 0 < 10)
  have hTpos : 0 < D * N := Nat.mul_pos hDpos hNpos
  have hLsrc : 4 * d.m2 - 1 - d.mmShift = Ltrue := by
    dsimp only [Ltrue]
    rw [hmmEq]
  have hfinEq : fin.vm = (Ltrue * P) / (D * N) := by
    rw [hvmEq, hLsrc]
  have hvmK : fin.vm = K := by
    rw [hfinEq, heq]
    have hKassoc : K * D * N = K * (D * N) := Nat.mul_assoc K D N
    rw [hKassoc, Nat.mul_div_cancel K hTpos]
  have he2b : -1076 ≤ d.e2 ∧ d.e2 ≤ 969 := by
    simpa only [d] using zigDecodeFiniteF64_e2_bounds bits hfin
  have hm2lt : d.m2 < 2 ^ 53 := by
    simpa only [d] using decode_m2_lt' bits
  have hmmle : d.mmShift ≤ 1 := by
    simpa only [d] using decode_mm_le' bits
  have hm2pos : 0 < d.m2 := by
    simpa only [d] using
      (Nat.lt_of_lt_of_le (by decide : 0 < 1)
        (decode_m2_pos_of_ne' bits hnz))
  have haccParity : d.acceptBounds = decide (d.m2 % 2 = 0) := by
    simpa only [d] using decode_accept_eq' bits
  have hmm0m2 : d.mmShift = 0 -> d.m2 = 2 ^ 52 := by
    intro h0
    simpa only [d] using decode_mmShift_zero_m2 bits h0
  have hshape : ZigRyu64BackendShape t := by
    rcases ht with rfl | rfl
    · exact zigRyu64FullBackend_shape
    · exact zigRyu64SmallBackend_shape
  have hstep := step3_exact_concrete t ht d he2b.1 he2b.2 hm2lt hmmle hm2pos
  have hivmF : iv.vm = ((4 * d.m2 - 1 - d.mmShift) * P) / D := by
    simpa only [d, iv, P, D] using hstep.1
  have hivmK : iv.vm = K * N := by
    rw [hivmF, hLsrc, heq]
    have hKassoc : K * D * N = (K * N) * D := by ac_rfl
    rw [hKassoc, Nat.mul_div_cancel (K * N) hDpos]
  have hm2ge : 1 ≤ d.m2 := Nat.succ_le_of_lt hm2pos
  have hLtruePos : 0 < Ltrue := by
    rw [<- hLsrc]
    exact four_mul_sub_one_sub_pos (Nat.succ_le_of_lt hm2pos) hmmle
  have hPpos : 0 < P := by
    dsimp only [P, ryuStepP]
    split
    · exact Nat.pow_pos (by decide : 0 < 2)
    · exact Nat.pow_pos (by decide : 0 < 5)
  have hKpos : 0 < K := by
    by_cases hK0 : K = 0
    · exfalso
      have hpos : 0 < K * D * N := by
        rw [<- heq]
        exact Nat.mul_pos hLtruePos hPpos
      rw [hK0] at hpos
      have h00 : (0 : Nat) < 0 := by simpa using hpos
      exact (Nat.lt_irrefl 0) h00
    · exact Nat.pos_of_ne_zero hK0
  have hsrc : iv.vmIsTrailingZeros = true := by
    change (zigStep3Finite t d).vmIsTrailingZeros = true
    by_cases he2 : 0 ≤ d.e2
    · have heqPos : (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat =
          K * (10 ^ zigPosStep3Q d.e2.toNat) * 10 ^ fin.removed := by
        simpa only [Ltrue, P, D, N, ryuStepP, ryuStepD, if_pos he2, hmmEq] using heq
      exact step3_pos_vmTrailing_of_lower_eq t hshape.bound1_eq d he2
        he2b.2 hm2lt hmmle hm2pos hacc haccParity hmm0m2 K fin.removed
        hKmod heqPos
    · have heqNeg : (4 * d.m2 - 1 - d.mmShift) * 5 ^ (-d.e2).toNat =
          K * (10 ^ zigNegStep3Q (-d.e2).toNat) * 10 ^ fin.removed := by
        simpa only [Ltrue, P, D, N, ryuStepP, ryuStepD, if_neg he2, hmmEq] using heq
      exact step3_neg_vmTrailing_of_lower_eq t d he2 he2b.1 hmmle
        hm2pos hacc K fin.removed hKmod heqNeg
  have hs0pos : 0 < (zigStep4Init iv).vm := by
    dsimp only [zigStep4Init]
    rw [hivmK]
    exact Nat.mul_pos hKpos hNpos
  let t0 := zigShortestLoopFn (zigStep4Init iv)
  have hremle : t0.removed ≤ fin.removed := by
    dsimp only [fin]
    unfold zigStep4Fn
    change t0.removed ≤ (if t0.vmIsTrailingZeros then zigTrailingLoopFn t0 else t0).removed
    by_cases htf : t0.vmIsTrailingZeros = true
    · rw [if_pos htf]
      have hpos : 0 < t0.vm :=
        zigShortestLoopFn_vm_pos_of_initial (zigStep4Init iv) hs0pos
          (by simpa [t0] using htf)
      obtain ⟨n2, _, _, _, hrem2, _, _⟩ :=
        zigTrailingLoop_step_digits (zigTrailingLoopFn_run hpos)
      rw [hrem2]
      exact Nat.le_add_right t0.removed n2
    · rw [if_neg htf]
      exact Nat.le_refl _
  have hdiv : 10 ^ (t0.removed - (zigStep4Init iv).removed) ∣
      (zigStep4Init iv).vm := by
    have hs0rem : (zigStep4Init iv).removed = 0 := rfl
    rw [hs0rem, Nat.sub_zero]
    have hs0vm : (zigStep4Init iv).vm = iv.vm := rfl
    rw [hs0vm, hivmK]
    have hpowdvd : 10 ^ t0.removed ∣ 10 ^ fin.removed :=
      Nat.pow_dvd_pow 10 hremle
    have hNdvd : 10 ^ fin.removed ∣ K * N := by
      refine ⟨K, ?_⟩
      dsimp only [N]
      ac_rfl
    exact Nat.dvd_trans hpowdvd hNdvd
  have ht0flag : t0.vmIsTrailingZeros = true :=
    zigShortestLoop_vmIsTrailingZeros_preserved
      (zigShortestLoopFn_run (zigStep4Init iv))
      (by simpa only [zigStep4Init] using hsrc) hdiv
  have hfinflag : fin.vmIsTrailingZeros = true := by
    dsimp only [fin]
    unfold zigStep4Fn
    change (if t0.vmIsTrailingZeros then zigTrailingLoopFn t0 else t0).vmIsTrailingZeros = true
    rw [if_pos (by simpa [t0] using ht0flag)]
    exact zigTrailingLoopFn_vmIsTrailingZeros_preserved t0 (by simpa [t0] using ht0flag)
  exact ⟨hvmK, hfinflag⟩

private theorem ryuStep4LowerSharp_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    RyuStep4LowerSharp t := by
  intro bits hfin hnz d iv fin P D N Ltrue
  have hdcode : zigDecodeFiniteF64 bits = d := rfl
  constructor
  · intro K hKpos hKmod hlow
    by_cases hmmEq : d.mmShift = zigTrueMmShift d
    · have hmmEq' : (zigDecodeFiniteF64 bits).mmShift =
          zigTrueMmShift (zigDecodeFiniteF64 bits) := by
        simpa only [d] using hmmEq
      have hlow' : (4 * (zigDecodeFiniteF64 bits).m2 - 1 -
            zigTrueMmShift (zigDecodeFiniteF64 bits)) * ryuStepP (zigDecodeFiniteF64 bits) <
          K * ryuStepD (zigDecodeFiniteF64 bits) * 10 ^
            (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed := by
        simpa only [d, iv, fin, P, D, N, Ltrue] using hlow
      have h := step4_lower_strict_normal t ht bits hfin hnz K hmmEq' hlow'
      simpa only [d, iv, fin, P, D, N, Ltrue] using h
    · have hne : (zigDecodeFiniteF64 bits).mmShift ≠
          zigTrueMmShift (zigDecodeFiniteF64 bits) := by
        simpa only [d] using hmmEq
      have hf := decode_mm_ne_true_fields bits hne
      have hlow' : (4 * (zigDecodeFiniteF64 bits).m2 - 1 -
            zigTrueMmShift (zigDecodeFiniteF64 bits)) * ryuStepP (zigDecodeFiniteF64 bits) <
          K * ryuStepD (zigDecodeFiniteF64 bits) * 10 ^
            (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed := by
        simpa only [d, iv, fin, P, D, N, Ltrue] using hlow
      have h := (minNormal_lowerSharp_fields t ht bits
        hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2).1 K hKpos hKmod hlow'
      simpa only [d, iv, fin, P, D, N, Ltrue] using h
  · intro K hKpos hKmod heq hacc
    by_cases hmmEq : d.mmShift = zigTrueMmShift d
    · have hmmEq' : (zigDecodeFiniteF64 bits).mmShift =
          zigTrueMmShift (zigDecodeFiniteF64 bits) := by
        simpa only [d] using hmmEq
      have heq' : (4 * (zigDecodeFiniteF64 bits).m2 - 1 -
            zigTrueMmShift (zigDecodeFiniteF64 bits)) * ryuStepP (zigDecodeFiniteF64 bits) =
          K * ryuStepD (zigDecodeFiniteF64 bits) * 10 ^
            (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed := by
        simpa only [d, iv, fin, P, D, N, Ltrue] using heq
      have h := step4_lower_eq_normal t ht bits hfin hnz K hKmod hmmEq' hacc heq'
      simpa only [d, iv, fin, P, D, N, Ltrue] using h
    · have hne : (zigDecodeFiniteF64 bits).mmShift ≠
          zigTrueMmShift (zigDecodeFiniteF64 bits) := by
        simpa only [d] using hmmEq
      have hf := decode_mm_ne_true_fields bits hne
      have heq' : (4 * (zigDecodeFiniteF64 bits).m2 - 1 -
            zigTrueMmShift (zigDecodeFiniteF64 bits)) * ryuStepP (zigDecodeFiniteF64 bits) =
          K * ryuStepD (zigDecodeFiniteF64 bits) * 10 ^
            (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed := by
        simpa only [d, iv, fin, P, D, N, Ltrue] using heq
      have h := (minNormal_lowerSharp_fields t ht bits
        hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2).2 K hKpos hKmod heq' hacc
      simpa only [d, iv, fin, P, D, N, Ltrue] using h

private theorem ryuStep4SharpEndpoints_of_core_and_lower (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hlower : RyuStep4LowerSharp t) :
    RyuStep4SharpEndpoints t := by
  intro bits hfin hnz
  have hcore := step4_sharp_core t ht bits hfin hnz
  have hlow := hlower bits hfin hnz
  dsimp only at hcore hlow
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1,
    hcore.2.2.2.2, hlow.1, hlow.2⟩

private theorem digitCount_pos {v : Nat} (hv : 0 < v) : 0 < digitCount v := by
  have hlen : (decSpelling v).length = digitCount v := by
    rw [decSpelling_eq_decimalDigitList, digitCount]
  have hne := (decSpelling_spec v).1
  cases h : digitCount v with
  | zero =>
      rw [h] at hlen
      exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | succ k => exact Nat.succ_pos k

private theorem digitCount_bounds {v : Nat} (hv : 0 < v) :
    10 ^ (digitCount v - 1) ≤ v ∧ v < 10 ^ (digitCount v) := by
  have hlen : (decSpelling v).length = digitCount v := by
    rw [decSpelling_eq_decimalDigitList, digitCount]
  have hk : 0 < digitCount v := digitCount_pos hv
  exact (decSpelling_length_eq_iff hv hk).mp hlen

private theorem rat_pow10_pos (e : Int) :
    (0 : Rat) < (10 : Rat) ^ e :=
  Rat.zpow_pos (by decide : (0 : Rat) < (10 : Rat))

private theorem rat_pow10_one_le {e : Int} (he : 0 ≤ e) :
    (1 : Rat) ≤ (10 : Rat) ^ e := by
  have he' : e = ((e.toNat : Nat) : Int) := (Int.toNat_of_nonneg he).symm
  rw [he', Rat.zpow_natCast]
  have h : ∀ n : Nat, (1 : Rat) ≤ (10 : Rat) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Rat.pow_succ]
        have hpow_nonneg : (0 : Rat) ≤ (10 : Rat) ^ n :=
          Rat.le_trans (by decide : (0 : Rat) ≤ 1) ih
        calc
          (1 : Rat) = 1 * 1 := by rw [Rat.mul_one]
          _ ≤ (10 : Rat) ^ n * 1 :=
              Rat.mul_le_mul_of_nonneg_right ih (by decide : (0 : Rat) ≤ 1)
          _ ≤ (10 : Rat) ^ n * 10 :=
              Rat.mul_le_mul_of_nonneg_left
                (by decide : (1 : Rat) ≤ 10) hpow_nonneg
  exact h e.toNat

private theorem rat_pow10_one_lt_pos {e : Int} (he : 0 < e) :
    (1 : Rat) < (10 : Rat) ^ e := by
  have he' : e = ((e.toNat : Nat) : Int) :=
    (Int.toNat_of_nonneg (by omega : 0 ≤ e)).symm
  rw [he', Rat.zpow_natCast]
  have hn : 0 < e.toNat := by omega
  cases h : e.toNat with
  | zero => omega
  | succ k =>
      rw [Rat.pow_succ]
      have hpow : (1 : Rat) ≤ (10 : Rat) ^ k := by
        simpa only [Rat.zpow_natCast] using
          rat_pow10_one_le (e := (k : Int)) (by omega : (0 : Int) ≤ (k : Int))
      have hle10 : (10 : Rat) ≤ (10 : Rat) ^ k * 10 := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hpow (by decide : (0 : Rat) ≤ 10)
        simpa only [Rat.one_mul] using h1
      exact rat_lt_of_lt_of_le (by decide : (1 : Rat) < 10) hle10

private theorem rat_pow10_lt {a b : Int} (h : a < b) :
    (10 : Rat) ^ a < (10 : Rat) ^ b := by
  have hd : 0 < b - a := by omega
  have hb : b = a + (b - a) := by omega
  rw [hb, Rat.zpow_add (by decide : (10 : Rat) ≠ 0) a (b - a)]
  have hp1 := rat_pow10_one_lt_pos hd
  have hpos := rat_pow10_pos a
  calc
    (10 : Rat) ^ a = (10 : Rat) ^ a * 1 := by rw [Rat.mul_one]
    _ < (10 : Rat) ^ a * (10 : Rat) ^ (b - a) :=
        Rat.mul_lt_mul_of_pos_left hp1 hpos

private theorem rat_decimal_shift_eq (M : Nat) (e : Int) (d : Nat) :
    (((M * 10 ^ d : Nat)) : Rat) * (10 : Rat) ^ e =
    (M : Rat) * (10 : Rat) ^ (e + (d : Int)) := by
  rw [Rat.zpow_add (by decide : (10 : Rat) ≠ 0) e (d : Int),
    Rat.zpow_natCast, rat_pow_ten_nat d]
  rw [Rat.natCast_mul]
  rw [Rat.mul_assoc, Rat.mul_comm ((10 ^ d : Nat) : Rat) ((10 : Rat) ^ e)]

private theorem cell_norm_of_cell {d : ZigDecodedF64} {lo hi r : Rat}
    (hlo_hi : lo ≤ hi)
    (hacc : d.acceptBounds = decide (d.m2 % 2 = 0))
    (hcell : (lo < r ∧ r < hi) ∨ (lo = r ∧ d.m2 % 2 = 0) ∨
      (hi = r ∧ d.m2 % 2 = 0)) :
    (d.acceptBounds = true ∧ lo ≤ r ∧ r ≤ hi) ∨
    (d.acceptBounds = false ∧ lo < r ∧ r < hi) := by
  have haccIff : d.acceptBounds = true <-> d.m2 % 2 = 0 := by
    rw [hacc, decide_eq_true_eq]
  by_cases ha : d.acceptBounds = true
  · left
    refine ⟨ha, ?_, ?_⟩
    · rcases hcell with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Rat.le_of_lt h.1
      · rw [h]; exact Rat.le_refl
      · rw [<- h]; exact hlo_hi
    · rcases hcell with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Rat.le_of_lt h.2
      · rw [<- h]; exact hlo_hi
      · rw [h]; exact Rat.le_refl
  · have hfalse : d.acceptBounds = false := by
      cases hb : d.acceptBounds <;> simp_all
    right
    refine ⟨hfalse, ?_, ?_⟩
    · rcases hcell with h | ⟨_, hmod⟩ | ⟨_, hmod⟩
      · exact h.1
      · exact absurd (haccIff.mpr hmod) ha
      · exact absurd (haccIff.mpr hmod) ha
    · rcases hcell with h | ⟨_, hmod⟩ | ⟨_, hmod⟩
      · exact h.2
      · exact absurd (haccIff.mpr hmod) ha
      · exact absurd (haccIff.mpr hmod) ha

private theorem cell_of_norm {d : ZigDecodedF64} {lo hi r : Rat}
    (haccIff : d.acceptBounds = true <-> d.m2 % 2 = 0)
    (hnorm : (d.acceptBounds = true ∧ lo ≤ r ∧ r ≤ hi) ∨
      (d.acceptBounds = false ∧ lo < r ∧ r < hi)) :
    (lo < r ∧ r < hi) ∨ (lo = r ∧ d.m2 % 2 = 0) ∨
    (hi = r ∧ d.m2 % 2 = 0) := by
  rcases hnorm with ⟨ha, hlo, hhi⟩ | ⟨_, hlo, hhi⟩
  · have hmod := haccIff.mp ha
    by_cases h1 : lo = r
    · right; left; exact ⟨h1, hmod⟩
    · have hlt1 : lo < r :=
        Rat.lt_of_le_of_ne hlo (fun h => h1 h)
      by_cases h2 : hi = r
      · right; right; exact ⟨h2, hmod⟩
      · have hlt2 : r < hi :=
          Rat.lt_of_le_of_ne hhi (fun h => h2 h.symm)
        left; exact ⟨hlt1, hlt2⟩
  · left; exact ⟨hlo, hhi⟩

private theorem cell_norm_between {d : ZigDecodedF64} {lo hi r r1 r2 : Rat}
    (h1 : (d.acceptBounds = true ∧ lo ≤ r1 ∧ r1 ≤ hi) ∨
      (d.acceptBounds = false ∧ lo < r1 ∧ r1 < hi))
    (h2 : (d.acceptBounds = true ∧ lo ≤ r2 ∧ r2 ≤ hi) ∨
      (d.acceptBounds = false ∧ lo < r2 ∧ r2 < hi))
    (hb : (r1 ≤ r ∧ r ≤ r2) ∨ (r2 ≤ r ∧ r ≤ r1)) :
    (d.acceptBounds = true ∧ lo ≤ r ∧ r ≤ hi) ∨
    (d.acceptBounds = false ∧ lo < r ∧ r < hi) := by
  rcases h1 with ⟨ha1, hlo1, hhi1⟩ | ⟨hf1, hlo1, hhi1⟩
  · rcases h2 with ⟨ha2, hlo2, hhi2⟩ | ⟨hf2, _, _⟩
    · left
      refine ⟨ha1, ?_, ?_⟩
      · rcases hb with hb | hb
        · exact Rat.le_trans hlo1 hb.1
        · exact Rat.le_trans hlo2 hb.1
      · rcases hb with hb | hb
        · exact Rat.le_trans hb.2 hhi2
        · exact Rat.le_trans hb.2 hhi1
    · rw [ha1] at hf2; simp at hf2
  · rcases h2 with ⟨ha2, _, _⟩ | ⟨hf2, hlo2, hhi2⟩
    · rw [hf1] at ha2; simp at ha2
    · right
      refine ⟨hf1, ?_, ?_⟩
      · rcases hb with hb | hb
        · exact rat_lt_of_lt_of_le hlo1 hb.1
        · exact rat_lt_of_lt_of_le hlo2 hb.1
      · rcases hb with hb | hb
        · exact rat_lt_of_le_of_lt hb.2 hhi2
        · exact rat_lt_of_le_of_lt hb.2 hhi1

/-- Step-4 shortest-grid obligation: no positive decimal in the exact
rounding interval of a finite nonzero input has fewer mantissa digits than
the Step-4 selected mantissa. -/
def RyuShortestGrid (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    let msel := zigStep4Mantissa iv.acceptBounds fin
    ∀ (M : Nat) (E' : Int), 0 < M →
      ExactBinary64IntervalContains d M E' →
      digitCount msel ≤ digitCount M

private theorem ryuShortestGrid_of_sharp (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hsharp : RyuStep4SharpEndpoints t) :
    RyuShortestGrid t := by
  intro bits hfin hnz
  dsimp only
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  let fin := zigStep4Fn (zigStep4Init iv)
  let msel := zigStep4Mantissa iv.acceptBounds fin
  intro M E' hMpos hExactComp
  apply Classical.byContradiction
  intro hnot
  let e := iv.e10 + (fin.removed : Int)
  have hM : 0 < d.m2 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1) (decode_m2_pos_of_ne' bits hnz)
  have hmm : dpLowerMm d.m2 (d.e2 + 2) = zigTrueMmShift d :=
    decode_dpLowerMm_eq_true bits
  have hacc : d.acceptBounds = decide (d.m2 % 2 = 0) := rfl
  have haccIff : d.acceptBounds = true <-> d.m2 % 2 = 0 := by
    rw [hacc, decide_eq_true_eq]
  have hlo_hi :
      (d.m2 : Rat) * rp2 (d.e2 + 2) - dpLowerHalf d.m2 (d.e2 + 2) ≤
      (d.m2 : Rat) * rp2 (d.e2 + 2) + dpUpperHalf (d.e2 + 2) := by
    have hL := dpLowerHalf_pos d.m2 (d.e2 + 2)
    have hU := dpUpperHalf_pos (d.e2 + 2)
    grind
  have hsel := hcont bits hfin hnz
  have hsel' : 1 ≤ msel ∧ ExactBinary64IntervalContains d msel e := by
    simpa only [d, iv, fin, msel, e] using hsel
  have hmSelPos : 0 < msel := by omega
  have hselRat := (exactBinary64IntervalContains_iff_cell d msel e
    hM hmm hacc).mp hsel'.2
  have hselN := cell_norm_of_cell hlo_hi hacc hselRat
  have hcompRat := (exactBinary64IntervalContains_iff_cell d M E'
    hM hmm hacc).mp hExactComp
  have hcompN := cell_norm_of_cell hlo_hi hacc hcompRat
  have hds : digitCount M < digitCount msel := Nat.lt_of_not_le hnot
  have hdMpos := digitCount_pos hMpos
  have hs2 : 2 ≤ digitCount msel := by omega
  rcases Int.lt_trichotomy E' e with hElt | hEeq | hEgt
  · let K := 10 ^ (digitCount msel - 1)
    have hKpos : 0 < K := Nat.pow_pos (by decide : 0 < 10)
    have hKmod : K % 10 = 0 := by
      have hdvd : 10 ∣ K := by
        refine ⟨10 ^ (digitCount msel - 2), ?_⟩
        dsimp only [K]
        rw [show digitCount msel - 1 =
          (digitCount msel - 2) + 1 by omega, Nat.pow_succ]
        rw [Nat.mul_comm]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hMB := digitCount_bounds hMpos
    have hSB := digitCount_bounds hmSelPos
    have hMltK : M < K := by
      have hle : digitCount M ≤ digitCount msel - 1 := by omega
      have hpowle : 10 ^ (digitCount M) ≤ 10 ^ (digitCount msel - 1) :=
        Nat.pow_le_pow_of_le (by decide : 1 < 10) hle
      exact Nat.lt_of_lt_of_le hMB.2 hpowle
    have hKleSel : K ≤ msel := by
      simpa only [K] using hSB.1
    have hcompLtK :
        (M : Rat) * (10 : Rat) ^ E' <
        (K : Rat) * (10 : Rat) ^ e := by
      have h1 : (M : Rat) * (10 : Rat) ^ E' <
          (K : Rat) * (10 : Rat) ^ E' :=
        Rat.mul_lt_mul_of_pos_right
          (Rat.natCast_lt_natCast.mpr hMltK) (rat_pow10_pos E')
      have h2 : (K : Rat) * (10 : Rat) ^ E' <
          (K : Rat) * (10 : Rat) ^ e :=
        Rat.mul_lt_mul_of_pos_left (rat_pow10_lt hElt)
          (Rat.natCast_pos.mpr hKpos)
      exact rat_lt_trans h1 h2
    have hKleSelVal :
        (K : Rat) * (10 : Rat) ^ e ≤
        (msel : Rat) * (10 : Rat) ^ e :=
      Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr hKleSel)
        (Rat.le_of_lt (rat_pow10_pos e))
    have hKN := cell_norm_between hcompN hselN
      (Or.inl ⟨Rat.le_of_lt hcompLtK, hKleSelVal⟩)
    have hExactK : ExactBinary64IntervalContains d K e := by
      apply (exactBinary64IntervalContains_iff_cell d K e
        hM hmm hacc).mpr
      exact cell_of_norm haccIff hKN
    exact (no_multiple_ten_of_sharp t ht hsharp bits hfin hnz K
      hKpos hKmod) hExactK
  · let K := 10 ^ (digitCount msel - 1)
    have hKpos : 0 < K := Nat.pow_pos (by decide : 0 < 10)
    have hKmod : K % 10 = 0 := by
      have hdvd : 10 ∣ K := by
        refine ⟨10 ^ (digitCount msel - 2), ?_⟩
        dsimp only [K]
        rw [show digitCount msel - 1 =
          (digitCount msel - 2) + 1 by omega, Nat.pow_succ]
        rw [Nat.mul_comm]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hMB := digitCount_bounds hMpos
    have hSB := digitCount_bounds hmSelPos
    have hMltK : M < K := by
      have hle : digitCount M ≤ digitCount msel - 1 := by omega
      have hpowle : 10 ^ (digitCount M) ≤ 10 ^ (digitCount msel - 1) :=
        Nat.pow_le_pow_of_le (by decide : 1 < 10) hle
      exact Nat.lt_of_lt_of_le hMB.2 hpowle
    have hKleSel : K ≤ msel := by
      simpa only [K] using hSB.1
    have hcompLeK :
        (M : Rat) * (10 : Rat) ^ E' ≤
        (K : Rat) * (10 : Rat) ^ e := by
      rw [hEeq]
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hMltK))
        (Rat.le_of_lt (rat_pow10_pos e))
    have hKleSelVal :
        (K : Rat) * (10 : Rat) ^ e ≤
        (msel : Rat) * (10 : Rat) ^ e :=
      Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr hKleSel)
        (Rat.le_of_lt (rat_pow10_pos e))
    have hKN := cell_norm_between hcompN hselN
      (Or.inl ⟨hcompLeK, hKleSelVal⟩)
    have hExactK : ExactBinary64IntervalContains d K e := by
      apply (exactBinary64IntervalContains_iff_cell d K e
        hM hmm hacc).mpr
      exact cell_of_norm haccIff hKN
    exact (no_multiple_ten_of_sharp t ht hsharp bits hfin hnz K
      hKpos hKmod) hExactK
  · let delta := (E' - e).toNat
    have hnon : 0 ≤ E' - e := by omega
    have hval : ((delta : Nat) : Int) = E' - e := by
      dsimp only [delta]
      exact Int.toNat_of_nonneg hnon
    have hdeltaPos : 0 < delta := by omega
    have hEeq' : E' = e + (delta : Int) := by omega
    let K := M * 10 ^ delta
    have hKpos : 0 < K :=
      Nat.mul_pos hMpos (Nat.pow_pos (by decide : 0 < 10))
    have hKmod : K % 10 = 0 := by
      have hdvd : 10 ∣ K := by
        refine ⟨M * 10 ^ (delta - 1), ?_⟩
        have hpow : 10 ^ delta = 10 * 10 ^ (delta - 1) := by
          have hd : delta = (delta - 1) + 1 := by omega
          calc
            10 ^ delta = 10 ^ ((delta - 1) + 1) :=
              congrArg (fun n => 10 ^ n) hd
            _ = 10 ^ (delta - 1) * 10 := Nat.pow_succ _ _
            _ = 10 * 10 ^ (delta - 1) := Nat.mul_comm _ _
        dsimp only [K]
        rw [hpow]
        ac_rfl
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hkval :
        (K : Rat) * (10 : Rat) ^ e =
        (M : Rat) * (10 : Rat) ^ E' := by
      dsimp only [K]
      rw [hEeq']
      exact rat_decimal_shift_eq M e delta
    have hcompN' := hcompN
    rw [<- hkval] at hcompN'
    have hExactK : ExactBinary64IntervalContains d K e := by
      apply (exactBinary64IntervalContains_iff_cell d K e
        hM hmm hacc).mpr
      exact cell_of_norm haccIff hcompN'
    exact (no_multiple_ten_of_sharp t ht hsharp bits hfin hnz K
      hKpos hKmod) hExactK

private theorem ryuShortestGrid_of_lowerSharp (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hlower : RyuStep4LowerSharp t) :
    RyuShortestGrid t :=
  ryuShortestGrid_of_sharp t ht hcont (ryuStep4SharpEndpoints_of_core_and_lower t ht hlower)

private theorem ryuShortestGrid_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t) :
    RyuShortestGrid t :=
  ryuShortestGrid_of_lowerSharp t ht hcont (ryuStep4LowerSharp_proved t ht)

private theorem competitor_mantissa_pos (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (neg : Bool) (m : Nat) (exp : Int)
    (hmodel :
      (if neg then
         -(Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (digitCount m) - 1))))
       else
         Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (digitCount m) - 1)))).toModel =
        (Float.ofBits bits).toModel) :
    0 < m := by
  apply Classical.byContradiction
  intro hnot
  have hm0 : m = 0 := by omega
  let e' := exp - (Int.ofNat (digitCount m) - 1)
  have hP0 : Float.Model.ofScientific 0 e' =
      Float.Model.pack (.zero .positive) := by
    unfold Float.Model.ofScientific UnpackedFloat.ofScientific
    simp
  have hzero_unpack : ∀ s : Sign, (Float.Model.pack (.zero s)).unpack = .zero s := by
    intro s
    rw [model_unpack_pack_apply]
    exact unpack_pack_of_canonical (by trivial : CanonicalBinary64 (.zero s))
  have hneg_unpack : (Float.Model.neg (Float.Model.pack (.zero .positive))).unpack =
      .zero .negative := by
    rw [model_neg_unpack, hzero_unpack .positive]
    rfl
  let d := zigDecodeFiniteF64 bits
  have hR : (Float.ofBits bits).toModel.unpack =
      .finite (if zigIeeeSign bits then Sign.negative else Sign.positive)
        d.m2 (d.e2 + 2)
        (by
          unfold d zigDecodeFiniteF64
          exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
            (decode_m2_pos_of_ne' bits hnz)) :=
    unpack_ofBits_finite_decomp bits hfin hnz
  have hunp := congrArg Float.Model.unpack hmodel
  rw [hm0] at hunp
  by_cases hneg : neg
  · rw [if_pos hneg] at hunp
    have hleft : (-(Float.ofModel (Float.Model.ofScientific 0
        (exp - (Int.ofNat (digitCount 0) - 1))))).toModel.unpack =
        .zero .negative := by
      have heq : exp - (Int.ofNat (digitCount 0) - 1) = e' := by
        dsimp only [e']; rw [hm0]
      rw [heq, hP0]
      have hneg_model : (-(Float.ofModel (Float.Model.pack (.zero .positive)))).toModel =
          Float.Model.neg (Float.Model.pack (.zero .positive)) := rfl
      rw [hneg_model, hneg_unpack]
    rw [hleft, hR] at hunp
    cases hunp
  · rw [if_neg hneg] at hunp
    have hleft : (Float.ofModel (Float.Model.ofScientific 0
        (exp - (Int.ofNat (digitCount 0) - 1)))).toModel.unpack =
        .zero .positive := by
      have heq : exp - (Int.ofNat (digitCount 0) - 1) = e' := by
        dsimp only [e']; rw [hm0]
      rw [heq, hP0]
      change (Float.Model.pack (.zero .positive)).unpack = .zero .positive
      rw [hzero_unpack .positive]
    rw [hleft, hR] at hunp
    cases hunp

private theorem ryuShortestBridge_of_grid_aux (t : ZigRyu64Backend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hgrid : RyuShortestGrid t)
    (habs : ∀ (m : Nat) (e : Int), 0 < m →
      Float.Model.abs (Float.Model.ofScientific m e) =
        Float.Model.ofScientific m e) :
    RyuShortestBridge t := by
  intro bits hfin hnz neg m exp sci hsci hmodel
  have hmpos : 0 < m := competitor_mantissa_pos bits hfin hnz neg m exp hmodel
  let k := digitCount m
  let e' := exp - (Int.ofNat k - 1)
  let P := Float.Model.ofScientific m e'
  have hPabs : Float.Model.abs P = P := habs m e' hmpos
  have hmodel_abs := congrArg Float.Model.abs hmodel
  have hmodel_abs' : Float.Model.abs P =
      Float.Model.abs (Float.ofBits bits).toModel := by
    by_cases hneg : neg
    · rw [if_pos hneg] at hmodel_abs
      change Float.Model.abs (Float.Model.neg P) =
        Float.Model.abs (Float.ofBits bits).toModel at hmodel_abs
      rwa [model_abs_neg_eq P] at hmodel_abs
    · rw [if_neg hneg] at hmodel_abs
      change Float.Model.abs P =
        Float.Model.abs (Float.ofBits bits).toModel at hmodel_abs
      exact hmodel_abs
  have hadj : Float.Model.pack ((Float.ofBits bits).toModel.unpack.abs) = P := by
    have h := hmodel_abs'
    rw [hPabs] at h
    exact h.symm
  have hdenV : 0 < (exactDecimalValue m e').2 := exactDecimalValue_den_pos m e'
  have hdenO : 0 < overflowBoundary.2 := by
    unfold overflowBoundary
    exact exactBinaryScaled_den_pos _ _
  have hltRat : (m : Rat) * (10 : Rat) ^ e' < overflowBoundaryRatDP := by
    by_cases hltR : (m : Rat) * (10 : Rat) ^ e' < overflowBoundaryRatDP
    · exact hltR
    · exfalso
      have hgeR : overflowBoundaryRatDP ≤ (m : Rat) * (10 : Rat) ^ e' :=
        Rat.not_lt.mp hltR
      have hge : exactRatLe overflowBoundary (exactDecimalValue m e') := by
        rw [exactRatLe_iff_toRat_le hdenO hdenV,
          overflowBoundary_toRatDP, exactDecimalValue_toRat]
        exact hgeR
      have hinf := floatModelOfScientific_eq_inf_of_ge_overflowBoundary m e' hmpos hge
      have hpackinf : Float.Model.pack ((Float.ofBits bits).toModel.unpack.abs) =
          Float.Model.inf := by
        exact hadj.trans hinf
      have hcan := unpack_abs_canonical_ofBits bits
      have hfinu := unpack_abs_isFinite_ofBits bits hfin
      have hinf_unpack : Float.Model.inf.unpack = .infinity .positive := by
        unfold Float.Model.inf
        rw [model_unpack_pack_apply]
        exact unpack_packedInfinity .positive
      have hlen := congrArg Float.Model.unpack hpackinf
      rw [model_unpack_pack_apply, unpack_pack_of_canonical hcan, hinf_unpack] at hlen
      rw [hlen] at hfinu
      exact absurd hfinu (by decide)
  have hltExact : exactRatLt (exactDecimalValue m e') overflowBoundary := by
    rw [exactRatLt_iff_toRat_lt hdenV hdenO,
      exactDecimalValue_toRat, overflowBoundary_toRatDP]
    exact hltRat
  have hNE : NearestEvenBinary64 (exactDecimalValue m e')
      ((Float.ofBits bits).toModel.unpack.abs) := by
    have hiff := floatModelOfScientificInterval_lt_overflowBoundary m e' hmpos hltExact
      ((Float.ofBits bits).toModel.unpack.abs)
      (unpack_abs_canonical_ofBits bits)
      (unpack_abs_isFinite_ofBits bits hfin)
    exact hiff.mp hadj
  have hExactComp : ExactBinary64IntervalContains (zigDecodeFiniteF64 bits) m e' :=
    exactIntervalContains_of_nearestEven bits hfin hnz m e' hmpos hNE hltExact
  have hgridApply := hgrid bits hfin hnz
  dsimp only at hgridApply
  have hle : digitCount (zigStep4Mantissa
      (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
      (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits))))) ≤
      digitCount m := by
    have h' := hgridApply m e' hmpos hExactComp
    simpa only [k] using h'
  have hmant : (zigBinaryToDecimalF64 t bits).mantissa =
      zigStep4Mantissa (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
        (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))) := by
    unfold zigBinaryToDecimalF64
    have hexpne := float_ofBits_ieeeExponent_ne_2047 bits hfin
    have hnotzero : ¬ (zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0) := by
      rintro ⟨h1, h2⟩
      rcases hnz with h1' | h2'
      · exact h1' h1
      · exact h2' h2
    simp [hnotzero, hexpne]
  rw [hmant]
  exact hle

theorem ryuShortestBridge_of_grid (t : ZigRyu64Backend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hgrid : RyuShortestGrid t) :
    RyuShortestBridge t :=
  ryuShortestBridge_of_grid_aux t hcont hgrid model_abs_ofScientific

/-- Zero-input bit patterns are exactly positive or negative zero. -/
private theorem zigIeee_bits_eq_zero_or_negZero (bits : UInt64)
    (hzero : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0) :
    bits = 0 ∨ bits = UInt64.ofNat (2 ^ 63) := by
  unfold zigIeeeExponent zigIeeeMantissa at hzero
  have hmod : bits.toNat % 2 ^ 52 = 0 := hzero.2
  have hdiv : (bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := hzero.1
  have hbitslt : bits.toNat < 2 ^ 64 := by
    have h := UInt64.toNat_lt_size bits
    simpa using h
  have hq : bits.toNat / 2 ^ 52 < 2 ^ 12 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)]
    have hpow : 2 ^ 12 * 2 ^ 52 = 2 ^ 64 := by
      rw [← Nat.pow_add]
    rw [hpow]
    exact hbitslt
  have hpow12 : 2 ^ 12 = 2 ^ 11 * 2 := by decide
  have hq' : bits.toNat / 2 ^ 52 = 0 ∨ bits.toNat / 2 ^ 52 = 2 ^ 11 := by
    rw [hpow12] at hq
    have hlt := Nat.mod_lt (bits.toNat / 2 ^ 52) (Nat.two_pow_pos 11)
    by_cases h : bits.toNat / 2 ^ 52 < 2 ^ 11
    · left
      rw [Nat.mod_eq_of_lt h] at hdiv
      exact hdiv
    · right
      have hge : 2 ^ 11 ≤ bits.toNat / 2 ^ 52 := Nat.le_of_not_lt h
      have hdecomp2 := Nat.div_add_mod (bits.toNat / 2 ^ 52) (2 ^ 11)
      rw [hdiv, Nat.add_zero] at hdecomp2
      have hqdiv : (bits.toNat / 2 ^ 52) / 2 ^ 11 = 1 := by
        have hltdiv : (bits.toNat / 2 ^ 52) / 2 ^ 11 < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 11)]
          have h2 : 2 ^ 11 * 2 = 2 * 2 ^ 11 := by decide
          rw [h2]
          exact hq
        have hgediv : 1 ≤ (bits.toNat / 2 ^ 52) / 2 ^ 11 := by
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos 11)]
          simpa using hge
        omega
      rw [hqdiv] at hdecomp2
      simpa using hdecomp2.symm
  have hdecomp := Nat.div_add_mod bits.toNat (2 ^ 52)
  have hbits : bits.toNat = (bits.toNat / 2 ^ 52) * 2 ^ 52 := by
    have h := Nat.div_add_mod bits.toNat (2 ^ 52)
    rw [hmod, Nat.add_zero] at h
    calc bits.toNat = 2 ^ 52 * (bits.toNat / 2 ^ 52) := h.symm
      _ = (bits.toNat / 2 ^ 52) * 2 ^ 52 := Nat.mul_comm _ _
  rcases hq' with hq0 | hq1
  · left
    apply UInt64.toNat_inj.mp
    have h0 : (0 : UInt64).toNat = 0 := by decide
    rw [h0, hbits, hq0, Nat.zero_mul]
  · right
    apply UInt64.toNat_inj.mp
    have h2 : UInt64.toNat (UInt64.ofNat (2 ^ 63)) = 2 ^ 63 := by
      have hlt : 2 ^ 63 < 2 ^ 64 := by decide
      exact UInt64.toNat_ofNat_of_lt hlt
    rw [h2, hbits, hq1]

/-- Zero-input scientific `DecimalModel` helper. -/
private theorem decimalModel_zero_bits (t : ZigRyu64Backend) (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hzero : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0) :
    DecimalModel
      (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)))
      (Float.ofBits bits) := by
  have hd0 : (zigBinaryToDecimalF64 t bits).mantissa = 0 := by
    unfold zigBinaryToDecimalF64
    simp [hzero.1, hzero.2]
  have hde0 : (zigBinaryToDecimalF64 t bits).exponent = 0 := by
    unfold zigBinaryToDecimalF64
    simp [hzero.1, hzero.2]
  have hd : zigBinaryToDecimalF64 t bits =
      { mantissa := 0, exponent := 0, sign := zigIeeeSign bits } := by
    unfold zigBinaryToDecimalF64
    simp [hzero.1, hzero.2]
  have hdsign : (zigBinaryToDecimalF64 t bits).sign = zigIeeeSign bits := by
    unfold zigBinaryToDecimalF64
    simp [hzero.1, hzero.2]
  have hdc0 : digitCount 0 = 1 := by
    unfold digitCount
    rw [← decSpelling_eq_decimalDigitList]
    rw [decSpelling_lt 0 (by decide)]
    simp
  have hmant : (zigBinaryToDecimalF64 t bits).mantissa < 100000000000000000 := by
    rw [hd0]; decide
  have hnorm : ((zigBinaryToDecimalF64 t bits).exponent +
      (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) - 1).natAbs <
      100000000000000000 := by
    rw [hd0, hde0]
    have hdc' : digitCount (0 : Nat) = 1 := hdc0
    rw [hdc']
    decide
  have hspell := zigFormatScientificPlain_scientificSpelling
    (zigBinaryToDecimalF64 t bits) hmant hnorm
  rw [hd0, hde0, hdc0] at hspell
  have hspell' : ZigScientificSpelling (zigIeeeSign bits) 0 0
      (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)) := by
    simpa [hdsign] using hspell
  have hparse := parseDecimal_zigScientificSpelling hspell'
  have hparse0 :
      parseDecimal? (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits))) =
        some (zigIeeeSign bits, 0, 0) := by
    simpa [hdc0] using hparse
  unfold DecimalModel
  rw [hparse0]
  have hofsci : Float.Model.ofScientific 0 0 = Float.Model.pack (.zero .positive) := by
    unfold Float.Model.ofScientific UnpackedFloat.ofScientific
    simp
  have hbitscases := zigIeee_bits_eq_zero_or_negZero bits hzero
  have hnegmodel : Float.Model.neg (Float.Model.pack (.zero .positive)) =
      Float.Model.pack (.zero .negative) := by
    unfold Float.Model.neg
    rw [model_unpack_pack_apply]
    change (Float.Model.pack (UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 (.zero .positive))).neg) =
      Float.Model.pack (.zero .negative)
    rw [unpack_pack_of_canonical (by simp [CanonicalBinary64])]
    rfl
  rcases hbitscases with h0 | hneg
  · subst h0
    have hsign : zigIeeeSign 0 = false := by decide
    have hbitsm : (Float.ofBits 0).toModel = (0 : Float).toModel := by decide
    simp only [hsign, Bool.false_eq_true, if_false]
    rw [hofsci, pack_zero_model, hbitsm]
  · subst hneg
    have hsign : zigIeeeSign (UInt64.ofNat (2 ^ 63)) = true := by decide
    have hbitsm : (Float.ofBits (UInt64.ofNat (2 ^ 63))).toModel =
        (-0.0 : Float).toModel := by decide
    simp only [hsign, if_true]
    change Float.Model.neg (Float.Model.ofScientific 0 0) =
      (Float.ofBits (UInt64.ofNat (2 ^ 63))).toModel
    rw [hofsci, hnegmodel, pack_negZero_model, hbitsm]

/-- Parameterized `ZigRyuDecimalModel` assembly from the pack bridge. -/
theorem zigRyuDecimalModel_of_bridge
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hpack : RyuDecimalPackBridge t) :
    ZigRyuDecimalModel t := by
  intro bits hfin
  by_cases hzn : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0
  · exact decimalModel_zero_bits t bits hfin hzn
  · have hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0 := by
      by_cases h1 : zigIeeeExponent bits ≠ 0
      · exact Or.inl h1
      · have he0 : zigIeeeExponent bits = 0 := by omega
        right
        intro hm0
        exact hzn ⟨he0, hm0⟩
    have hexpne := float_ofBits_ieeeExponent_ne_2047 bits hfin
    have hshape : ZigRyu64BackendShape t := by
      rcases ht with rfl | rfl
      · exact zigRyu64FullBackend_shape
      · exact zigRyu64SmallBackend_shape
    have hmant : (zigBinaryToDecimalF64 t bits).mantissa < 100000000000000000 := by
      rcases ht with rfl | rfl
      · exact zigRyu64FullBackend_mantissa_lt bits hfin
      · exact zigRyu64SmallBackend_mantissa_lt bits hfin
    have hnorm := zigBinaryToDecimalF64_normalized_exponent_bound hshape bits hfin hmant
    have hfmt := decimalModel_zigFormatScientificPlain_iff
      (zigBinaryToDecimalF64 t bits) (Float.ofBits bits) hmant hnorm
    rw [hfmt]
    have hd :
        zigBinaryToDecimalF64 t bits =
          { mantissa := zigStep4Mantissa
              (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
              (zigStep4Fn (zigStep4Init
                (zigStep3Finite t (zigDecodeFiniteF64 bits)))),
            exponent := (zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 +
              ((zigStep4Fn (zigStep4Init
                (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed : Int),
            sign := (zigDecodeFiniteF64 bits).sign } := by
      unfold zigBinaryToDecimalF64
      have hnotzero : ¬ (zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0) := hzn
      have hnotsp : zigIeeeExponent bits ≠ 2047 := hexpne
      simp [hnotzero, hnotsp, zigDecodeFiniteF64]
    rw [hd]
    have hp := hpack bits hfin hnz
    dsimp only at hp ⊢
    obtain ⟨hpacked, hsign⟩ := hp
    have hmodel :
        (if (zigDecodeFiniteF64 bits).sign then
           -(Float.ofModel (Float.Model.ofScientific
             (zigStep4Mantissa
               (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
               (zigStep4Fn (zigStep4Init
                 (zigStep3Finite t (zigDecodeFiniteF64 bits)))))
             ((zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 +
               ((zigStep4Fn (zigStep4Init
                 (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed : Int))))
         else
           Float.ofModel (Float.Model.ofScientific
             (zigStep4Mantissa
               (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
               (zigStep4Fn (zigStep4Init
                 (zigStep3Finite t (zigDecodeFiniteF64 bits)))))
             ((zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 +
               ((zigStep4Fn (zigStep4Init
                 (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed : Int)))).toModel =
        (Float.ofBits bits).toModel := by
      have hofsci : Float.Model.ofScientific
          (zigStep4Mantissa
            (zigStep3Finite t (zigDecodeFiniteF64 bits)).acceptBounds
            (zigStep4Fn (zigStep4Init
              (zigStep3Finite t (zigDecodeFiniteF64 bits)))))
          ((zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 +
            ((zigStep4Fn (zigStep4Init
              (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed : Int)) =
          Float.Model.pack
            (((Float.ofBits bits).toModel.unpack).abs) := by
        rw [← hpacked]
      by_cases hs : (zigDecodeFiniteF64 bits).sign = true
      · rw [if_pos hs]
        rw [hofsci]
        show Float.Model.neg (Float.Model.pack
            (((Float.ofBits bits).toModel.unpack).abs)) =
          (Float.ofBits bits).toModel
        simpa [hs] using hsign
      · rw [if_neg hs]
        rw [hofsci]
        show Float.Model.pack
            (((Float.ofBits bits).toModel.unpack).abs) =
          (Float.ofBits bits).toModel
        simpa [hs] using hsign
    exact hmodel

/-- Parameterized `ZigRyuShortestDecimal` assembly from the shortest bridge. -/
theorem zigRyuShortestDecimal_of_bridge
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hshort : RyuShortestBridge t) :
    ZigRyuShortestDecimal t := by
  intro bits hfin neg m exp sci hspell hmodel
  by_cases hzn : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0
  · have hd : (zigBinaryToDecimalF64 t bits).mantissa = 0 := by
      unfold zigBinaryToDecimalF64
      simp [hzn.1, hzn.2]
    rw [hd]
    have hd0 : digitCount 0 = 1 := by
      unfold digitCount
      rw [← decSpelling_eq_decimalDigitList]
      rw [decSpelling_lt 0 (by decide)]
      simp
    rw [hd0]
    exact digitCount_pos_dp m
  · have hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0 := by
      by_cases h1 : zigIeeeExponent bits ≠ 0
      · exact Or.inl h1
      · have he0 : zigIeeeExponent bits = 0 := by omega
        right
        intro hm0
        exact hzn ⟨he0, hm0⟩
    have hparse := decimalModel_zigScientificSpelling_iff hspell (Float.ofBits bits)
    have hmodel' := hparse.mp hmodel
    exact hshort bits hfin hnz neg m exp sci hspell hmodel'

/-- Parameterized `ZigRyuDecimalModel` from exact interval containment and the
`ofScientific` model hypothesis, conditional on the pack bridge. -/
theorem zigRyuDecimalModel_of_interval
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hms : FloatModelOfScientificInterval)
    (hpack : RyuDecimalPackBridge t) :
    ZigRyuDecimalModel t :=
  zigRyuDecimalModel_of_bridge t ht hcont hpack

/-- Assembly with the pack bridge proved from exact interval containment. -/
theorem zigRyuDecimalModel_of_interval_proved
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hms : FloatModelOfScientificInterval) :
    ZigRyuDecimalModel t :=
  zigRyuDecimalModel_of_bridge t ht hcont (ryuDecimalPackBridge_proved t hcont)

/-- Parameterized `ZigRyuShortestDecimal` from exact interval containment and
the `ofScientific` model hypothesis, conditional on the shortest bridge. -/
theorem zigRyuShortestDecimal_of_interval
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hms : FloatModelOfScientificInterval)
    (hshort : RyuShortestBridge t) :
    ZigRyuShortestDecimal t :=
  zigRyuShortestDecimal_of_bridge t ht hcont hshort

/-- Assembly from exact interval containment and the Step-4 shortest-grid
obligation. -/
theorem zigRyuShortestDecimal_of_interval_grid
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hms : FloatModelOfScientificInterval)
    (hgrid : RyuShortestGrid t) :
    ZigRyuShortestDecimal t :=
  zigRyuShortestDecimal_of_bridge t ht hcont
    (ryuShortestBridge_of_grid t hcont hgrid)

theorem zigRyuShortestGrid_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t) :
    RyuShortestGrid t :=
  ryuShortestGrid_proved t ht hcont

end Zjson.Theory.ZigSubset.Encoder
