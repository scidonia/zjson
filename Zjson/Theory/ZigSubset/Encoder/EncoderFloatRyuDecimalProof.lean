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
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuIntervalProof
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Python.FloatGlue
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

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
        rw [exactRatToRat_exactMulPow (-(Int.ofNat m)) 2 (by decide) e]
        rw [Rat.intCast_neg, Rat.neg_mul]
        unfold rp2
        rw [int_ofNat_cast_rat]
      · change exactRatToRat (exactBinaryScaled (Int.ofNat m) e) =
            (m : Rat) * rp2 e
        rw [exactRatToRat_exactMulPow (Int.ofNat m) 2 (by decide) e]
        unfold rp2
        rw [int_ofNat_cast_rat]

private theorem exactBinaryScaled_toRat (c : Int) (e : Int) :
    exactRatToRat (exactBinaryScaled c e) = (c : Rat) * rp2 e := by
  unfold exactBinaryScaled rp2
  rw [exactRatToRat_exactMulPow c 2 (by decide) e]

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

private theorem canonical_nonneg_cases {u : UnpackedFloat}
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

private theorem canonical_finite_lt_two_pow53 {n : Nat} {e : Int} (hn : 0 < n)
    (hshape : ((n.log2 = 52 ∧ (-1074 : Int) ≤ e ∧ e ≤ 971) ∨
      (n.log2 < 52 ∧ e = -1074))) : n < 2^53 := by
  rcases hshape with ⟨hlog, _⟩ | ⟨hlog, _⟩
  · exact ((Nat.log2_eq_iff (by omega)).mp hlog).2
  · have hlt := (Nat.log2_lt (n := n) (by omega)).mp hlog
    have hpow : (2 : Nat) ^ 52 < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_of_le_of_lt (Rat.le_of_lt h1) h2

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
  · rcases lt_or_gt_of_ne heE with hltE | hgtE
    · -- e < E: w lies strictly below V, contradicting hgt
      exfalso
      have hmR : (m : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by
        have h : m ≤ 2 ^ 53 - 1 := by omega
        exact Rat.natCast_le_natCast.mpr h
      have heR : rp2 e ≤ rp2 (E - 1) := rp2_le_of_le (by omega)
      have hwle : (m : Rat) * rp2 e ≤
          ((2 ^ 53 - 1 : Nat) : Rat) * rp2 (E - 1) :=
        rat_mul_le_mul hmR heR (Rat.le_of_lt hposm) (Rat.natCast_nonneg)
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
        rw [hnat, Rat.natCast_mul]
        simp [Rat.mul_assoc, mul_left_comm, Rat.mul_comm]
      have hmax : ((2 ^ 53 - 1 : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
        have : (2 ^ 53 - 1 : Nat) < 2 ^ 53 := by
          have hpow : (0 : Nat) < 2 ^ 53 := Nat.two_pow_pos 53
          omega
        exact Rat.natCast_lt_natCast.mpr this
      have hwlt : (m : Rat) * rp2 e <
          ((2 ^ 52 : Nat) : Rat) * rp2 E := by
        calc (m : Rat) * rp2 e
            ≤ ((2 ^ 53 - 1 : Nat) : Rat) * rp2 (E - 1) := hwle
          _ < ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) :=
              Rat.mul_lt_mul_of_pos_right hmax (rp2_pos (E - 1))
          _ ≤ ((2 ^ 52 : Nat) : Rat) * rp2 E := hbig
      exact Rat.lt_irrefl (lt_trans hgt (lt_of_lt_of_le hwlt hu_ge))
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
        rat_mul_le_mul hmge hge1 (Rat.natCast_nonneg) (Rat.le_of_lt hposm)
      have hpow : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) =
          ((2 ^ 53 : Nat) : Rat) * rp2 E := by
        have hsucc : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        rw [hsucc]
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul]
        simp [Rat.mul_assoc, mul_left_comm, Rat.mul_comm]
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
  · rcases lt_or_gt_of_ne heE with hltE | hgtE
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
          rw [if_pos (by exact ⟨hMeq, by omega⟩), Nat.add_zero, rat_natCast_one,
            Rat.one_mul, hMeq, rp2_pred E]
          rw [rat_sq_sub]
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
        exact rat_mul_le_mul hmR heR (Rat.le_of_lt hposm) (Rat.natCast_nonneg)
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
          rat_mul_le_mul hmR heR (Rat.le_of_lt hposm) (Rat.natCast_nonneg)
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
                simp [Rat.mul_assoc, mul_left_comm, Rat.mul_comm]
        have hmaxlt : ((2 ^ 53 - 1 : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
          have : (2 ^ 53 - 1 : Nat) < 2 ^ 53 := by
            have hpow : (0 : Nat) < 2 ^ 53 := Nat.two_pow_pos 53
            omega
          exact Rat.natCast_lt_natCast.mpr this
        have hwlt : (m : Rat) * rp2 e < ((2 ^ 53 : Nat) : Rat) * rp2 (E - 1) :=
          lt_of_le_of_lt hwle (Rat.mul_lt_mul_of_pos_right hmaxlt (rp2_pos (E - 1)))
        exact Rat.le_of_lt (lt_of_le_of_lt hwlt h2le)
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
        rat_mul_le_mul hmge hge1 (Rat.natCast_nonneg) (Rat.le_of_lt hposm)
      have hpow : ((2 ^ 52 : Nat) : Rat) * rp2 (E + 1) =
          ((2 ^ 53 : Nat) : Rat) * rp2 E := by
        have hsucc : rp2 (E + 1) = rp2 E * 2 := rp2_succ E
        rw [hsucc]
        have hnat : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by
          rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_succ]
        rw [hnat, Rat.natCast_mul]
        simp [Rat.mul_assoc, mul_left_comm, Rat.mul_comm]
      have hMltRat : (M : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr hMlt53
      have hVlt53 : (M : Rat) * rp2 E < ((2 ^ 53 : Nat) : Rat) * rp2 E :=
        Rat.mul_lt_mul_of_pos_right hMltRat hEpos
      have hVlt : (M : Rat) * rp2 E < (m : Rat) * rp2 e := by
        rw [← hpow] at hVlt53
        exact lt_of_lt_of_le hVlt53 hge52
      exact Rat.not_lt.mpr (Rat.le_of_lt hVlt) hlt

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
    rw [← hmod]
    omega
  rcases hq' with hq0 | hq1
  · left
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat, hbits, hq0, Nat.zero_mul]
    decide
  · right
    apply UInt64.toNat_inj.mp
    have h2 : UInt64.toNat (UInt64.ofNat (2 ^ 63)) = 2 ^ 63 := by
      have hlt : 2 ^ 63 < 2 ^ 64 := by decide
      exact UInt64.toNat_ofNat_of_lt hlt
    rw [h2, hbits, hq1]
    rw [show (2 ^ 11 : Nat) * 2 ^ 52 = 2 ^ 63 by
      rw [← Nat.pow_add]; decide]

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

/-- Parameterized `ZigRyuShortestDecimal` from exact interval containment and
the `ofScientific` model hypothesis, conditional on the shortest bridge. -/
theorem zigRyuShortestDecimal_of_interval
    (t : ZigRyu64Backend) (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (hcont : ZigRyuExactIntervalContainment t)
    (hms : FloatModelOfScientificInterval)
    (hshort : RyuShortestBridge t) :
    ZigRyuShortestDecimal t :=
  zigRyuShortestDecimal_of_bridge t ht hcont hshort

end Zjson.Theory.ZigSubset.Encoder
