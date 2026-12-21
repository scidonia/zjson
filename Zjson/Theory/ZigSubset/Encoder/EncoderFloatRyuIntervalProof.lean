/-
C16 Ryu interval-containment helpers: exact-rational transfer, decoded-field
bounds, Step-3 raw endpoint bounds, table up-disjunct facts, and Step-4 grid
containment.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuApprox
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatTieResidual

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000

namespace Zjson.Theory.ZigSubset.Encoder

/-- The `up` (first) disjunct of `ZigPairApprox`: the pair value multiplied by
the denominator covers the exact numerator, within one unit. -/
def ZigPairUp (A B : Nat) (p : ZigU64Pair) : Prop :=
  A ≤ zigPairValue p * B ∧ zigPairValue p * B ≤ A + B

def zigInvPow5PairUp (q : Nat) (p : ZigU64Pair) : Prop :=
  ZigPairUp (2 ^ (124 + zigPow5Bits q)) (5 ^ q) p

def zigPow5PairUp (i : Nat) (p : ZigU64Pair) : Prop :=
  ZigPairUp (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) p


/-! ## C16 helpers -/

theorem exactBinaryScaled_le_of_coeff_le (a b : Nat) (e : Int)
    (hab : a ≤ b) :
    exactRatLe (exactBinaryScaled (Int.ofNat a) e)
      (exactBinaryScaled (Int.ofNat b) e) := by
  unfold exactRatLe exactBinaryScaled exactMulPow
  by_cases he : 0 ≤ e
  · simp only [if_pos he]
    have hnat : a * 2 ^ e.toNat ≤ b * 2 ^ e.toNat :=
      Nat.mul_le_mul_right (2 ^ e.toNat) hab
    have hle : ((a * 2 ^ e.toNat : Nat) : Int) ≤
        ((b * 2 ^ e.toNat : Nat) : Int) := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul, Int.natCast_mul] at hle
    simpa using hle
  · simp only [if_neg he]
    have hnat : a * 2 ^ (-e).toNat ≤ b * 2 ^ (-e).toNat :=
      Nat.mul_le_mul_right (2 ^ (-e).toNat) hab
    have hle : ((a * 2 ^ (-e).toNat : Nat) : Int) ≤
        ((b * 2 ^ (-e).toNat : Nat) : Int) := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul, Int.natCast_mul] at hle
    exact hle

theorem exactRatLt_of_coeff_lt (a b : Nat) (e : Int) (hab : a < b) :
    exactRatLt (exactBinaryScaled (Int.ofNat a) e)
      (exactBinaryScaled (Int.ofNat b) e) := by
  unfold exactRatLt exactBinaryScaled exactMulPow
  by_cases he : 0 ≤ e
  · simp only [if_pos he]
    have hnat : a * 2 ^ e.toNat < b * 2 ^ e.toNat :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.two_pow_pos _)
    have hlt : ((a * 2 ^ e.toNat : Nat) : Int) <
        ((b * 2 ^ e.toNat : Nat) : Int) := Int.ofNat_lt.mpr hnat
    rw [Int.natCast_mul, Int.natCast_mul] at hlt
    simpa using hlt
  · simp only [if_neg he]
    have hnat : a * 2 ^ (-e).toNat < b * 2 ^ (-e).toNat :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.two_pow_pos _)
    have hlt : ((a * 2 ^ (-e).toNat : Nat) : Int) <
        ((b * 2 ^ (-e).toNat : Nat) : Int) := Int.ofNat_lt.mpr hnat
    rw [Int.natCast_mul, Int.natCast_mul] at hlt
    exact hlt

theorem zigDecode_mmShift_le_true (bits : UInt64) :
    (zigDecodeFiniteF64 bits).mmShift ≤ zigTrueMmShift (zigDecodeFiniteF64 bits) := by
  unfold zigDecodeFiniteF64 zigTrueMmShift
  dsimp only
  by_cases hm : zigIeeeMantissa bits = 0
  · by_cases he : zigIeeeExponent bits = 0
    · simp [hm, he]
    · by_cases h2 : 2 ≤ zigIeeeExponent bits
      · simp [hm, he, h2]
      · have h1 : zigIeeeExponent bits = 1 := by omega
        simp [hm, he, h1]
  · by_cases he : zigIeeeExponent bits = 0
    · simp [hm, he]
    · simp [hm, he]

theorem decode_m2_lt' (bits : UInt64) :
    (zigDecodeFiniteF64 bits).m2 < 2 ^ 53 := by
  unfold zigDecodeFiniteF64 zigIeeeMantissa
  dsimp only
  have hmant : bits.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  by_cases h : zigIeeeExponent bits = 0
  · simp only [h, if_true]; omega
  · simp only [h, if_false]; omega

theorem decode_mm_le' (bits : UInt64) :
    (zigDecodeFiniteF64 bits).mmShift ≤ 1 := by
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases h : (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0)
  · simp only [h, if_true]
    omega
  · simp only [h, if_false]
    omega

theorem decode_m2_pos_of_ne' (bits : UInt64)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    1 ≤ (zigDecodeFiniteF64 bits).m2 := by
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases h : zigIeeeExponent bits = 0
  · simp only [h, if_true]
    rcases hnz with h1 | h2
    · exact absurd h h1
    · exact Nat.pos_of_ne_zero h2
  · simp only [h, if_false]
    have h52 : 1 ≤ 2 ^ 52 := by decide
    omega

theorem decode_m2_eq_of_mm_zero' (bits : UInt64)
    (hmm : (zigDecodeFiniteF64 bits).mmShift = 0) :
    (zigDecodeFiniteF64 bits).m2 = 2 ^ 52 := by
  unfold zigDecodeFiniteF64 at hmm ⊢
  dsimp only at hmm ⊢
  by_cases h : (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0)
  · simp only [h, if_true] at hmm
    exact absurd hmm (by decide)
  · have hmant : zigIeeeMantissa bits = 0 := by
      by_cases hm : zigIeeeMantissa bits = 0
      · exact hm
      · exact False.elim (h (Or.inl hm))
    have hexp : zigIeeeExponent bits ≠ 0 := by
      intro he
      exact h (Or.inr he)
    simp [hexp, hmant]

theorem decode_accept_eq' (bits : UInt64) :
    (zigDecodeFiniteF64 bits).acceptBounds =
      decide ((zigDecodeFiniteF64 bits).m2 % 2 = 0) := by
  unfold zigDecodeFiniteF64
  dsimp only

theorem mul_div_gap_one {X Y P D : Nat} (hD : 0 < D) (hPD : D ≤ P)
    (hXY : X + 1 ≤ Y) :
    (X * P) / D + 1 ≤ (Y * P) / D := by
  have hq : ((X * P) / D) * D ≤ X * P := Nat.div_mul_le_self _ _
  have h1 : (((X * P) / D) + 1) * D ≤ (X + 1) * P := by
    rw [Nat.add_mul, Nat.one_mul]
    have h2 : X * P + D ≤ X * P + P := Nat.add_le_add_left hPD _
    have h3 : (X + 1) * P = X * P + P := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hYP : (X + 1) * P ≤ Y * P := Nat.mul_le_mul_right P hXY
  have h2 : (((X * P) / D) + 1) * D ≤ Y * P := Nat.le_trans h1 hYP
  exact (Nat.le_div_iff_mul_le hD).mpr h2

theorem mul_div_gap_k {X P D : Nat} (k : Nat) (hD : 0 < D)
    (hPD : D ≤ P) :
    (X * P) / D + k ≤ ((X + k) * P) / D := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := mul_div_gap_one (X := X + k) (Y := X + k + 1)
        (P := P) (D := D) hD hPD (by omega)
      have hcast : (X + (k + 1)) * P = ((X + k) + 1) * P := by
        rw [Nat.add_assoc]
      rw [hcast]
      omega

private theorem nat_div_eq_of_mul_le_lt {q n s : Nat} (hs : 0 < s)
    (h1 : q * s ≤ n) (h2 : n < (q + 1) * s) : n / s = q := by
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (by
      simpa [Nat.add_mul, Nat.one_mul] using h2))
  · exact (Nat.le_div_iff_mul_le hs).mpr (by simpa [Nat.mul_comm] using h1)

def ZigStep3RawBounds (iv : ZigRyuInterval) (P D L C U : Nat) : Prop :=
  ∃ R : Nat → Nat,
    iv.vm = R L ∧ iv.vr = R C ∧
    (iv.vp = R U ∨ (iv.vp = R U - 1 ∧ D ∣ U * P)) ∧
    ((((L * P) / D ≤ R L ∧ R L ≤ (L * P) / D + 1) ∧
        ((C * P) / D ≤ R C ∧ R C ≤ (C * P) / D + 1) ∧
        ((U * P) / D ≤ R U ∧ R U ≤ (U * P) / D + 1)) ∨
      (((L * P) / D - 1 ≤ R L ∧ R L ≤ (L * P) / D) ∧
        ((C * P) / D - 1 ≤ R C ∧ R C ≤ (C * P) / D) ∧
        ((U * P) / D - 1 ≤ R U ∧ R U ≤ (U * P) / D)))


private theorem list_all_range_true' (n : Nat) (f : Nat → Bool)
    (h : (List.range n).all f = true) {i : Nat} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- The positive-branch scale index is at most `290` for every finite decoded
exponent (`e2 ≤ 969`). -/
theorem zigPosStep3Q_le_290 :
    ∀ e : Nat, e ≤ 969 → zigPosStep3Q e ≤ 290 := by
  have h : (List.range 970).all
      (fun e => decide (zigPosStep3Q e ≤ 290)) = true := by
    decide
  intro e he
  exact of_decide_eq_true (list_all_range_true' 970
    (fun e => decide (zigPosStep3Q e ≤ 290)) h (show e < 970 by omega))

private theorem ten_pow_eq_aux (q : Nat) : 10 ^ q = 2 ^ q * 5 ^ q := by
  rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]

/-- Positive-branch Step-3 bounds with the inverse-table pair in the `up`
disjunct: no down disjunct is possible under `zigInvPow5PairUp`. -/
theorem zigStep3Pos_bounds_up
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let V := zigPairValue (inv q)
    let F := fun m => (m * 2 ^ e) / 10 ^ q
    let R := fun m => (m * V) / 2 ^ j
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    iv.vm = R L ∧ iv.vr = R C ∧
      (iv.vp = R U ∨
        (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 2 ^ e)) ∧
      ((F L ≤ R L ∧ R L ≤ F L + 1) ∧
        (F C ≤ R C ∧ R C ≤ F C + 1) ∧
        (F U ≤ R U ∧ R U ≤ F U + 1)) := by
  intro e q j iv V F R L C U
  have heNat : e ≤ 969 := by omega
  have hq290 : q ≤ 290 := zigPosStep3Q_le_290 e heNat
  have hqlt : q < 342 := by omega
  have hjb := zigPosStep3J_bounds e heNat
  have hpair0 := hinv q hq290
  have hup0 := hinvUp q hq290
  have hpair : ZigPairApprox (2 ^ (124 + zigPow5Bits q)) (5 ^ q) (inv q) :=
    ⟨hpair0.1, Or.inl hup0⟩
  have hsum : e + j = q + 124 + zigPow5Bits q := by
    have hqeq : zigPosStep3Q e = q := rfl
    have hs : e ≤ q + 124 + zigPow5Bits q := by
      simpa [hqeq] using zigPosStep3_e_le_shift_data e heNat
    change e + (q + 124 + zigPow5Bits q - e) = q + 124 + zigPow5Bits q
    omega
  have hID : (2 ^ (124 + zigPow5Bits q)) * 10 ^ q =
      2 ^ e * 5 ^ q * 2 ^ j := by
    rw [ten_pow_eq_aux q]
    calc 2 ^ (124 + zigPow5Bits q) * (2 ^ q * 5 ^ q)
        = (2 ^ (124 + zigPow5Bits q) * 2 ^ q) * 5 ^ q := by
            rw [Nat.mul_assoc]
      _ = 2 ^ ((124 + zigPow5Bits q) + q) * 5 ^ q := by
            rw [← Nat.pow_add]
      _ = 2 ^ (e + j) * 5 ^ q := by
            have hexp : (124 + zigPow5Bits q) + q = e + j := by omega
            rw [hexp]
      _ = 2 ^ e * 5 ^ q * 2 ^ j := by
            rw [Nat.pow_add]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hC_le : 4 * d.m2 ≤ 2 ^ 55 - 4 := by
    have hle : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
    have hmul := Nat.mul_le_mul_left 4 hle
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rwa [hconst] at hmul
  have hC_pos : 0 < 4 * d.m2 := by
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hL_pos : 0 < L := by omega
  have hC_lt : 4 * d.m2 < 2 ^ 55 := by omega
  have hU_pos : 0 < U := by omega
  have hU_lt : U < 2 ^ 55 := by omega
  have hL_lt : L < 2 ^ 55 := by omega
  have hcomp := zigStep3Finite_pos_components inv pow d he2 he2le
  have hvmb := zigMulShift64_exact_floor_sides L
    (2 ^ (124 + zigPow5Bits q)) (5 ^ q) j (2 ^ e) (10 ^ q) (inv q)
    hL_pos hL_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 5))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hvcb := zigMulShift64_exact_floor_sides C
    (2 ^ (124 + zigPow5Bits q)) (5 ^ q) j (2 ^ e) (10 ^ q) (inv q)
    hC_pos hC_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 5))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hvub := zigMulShift64_exact_floor_sides U
    (2 ^ (124 + zigPow5Bits q)) (5 ^ q) j (2 ^ e) (10 ^ q) (inv q)
    hU_pos hU_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 5))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hvm : iv.vm = R L := by
    dsimp only [iv]
    rw [hcomp.2.1]
    exact hvmb.1
  have hvr : iv.vr = R C := by
    dsimp only [iv]
    rw [hcomp.1]
    exact hvcb.1
  have hvp : iv.vp = R U ∨
      (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 2 ^ e) := by
    dsimp only [iv]
    rcases hcomp.2.2 with h | ⟨h, hmult⟩
    · left
      rw [h]
      exact hvub.1
    · right
      refine ⟨?_, ?_⟩
      · rw [h]
        rw [hvub.1]
      · exact zigPosAdjust_dvd d he2 he2le hmult
  refine ⟨hvm, hvr, hvp, ?_⟩
  exact ⟨hvmb.2.1 hup0, hvcb.2.1 hup0, hvub.2.1 hup0⟩

theorem rawBounds_of_pos
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3RawBounds (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (2 ^ d.e2.toNat) (10 ^ zigPosStep3Q d.e2.toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  have h := zigStep3Pos_bounds_up inv pow hinv hinvUp d he2 he2le hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  refine ⟨fun m => (m * zigPairValue (inv (zigPosStep3Q d.e2.toNat))) /
      2 ^ zigPosStep3J d.e2.toNat, hvm, hvr, hvp, ?_⟩
  exact Or.inl hb

theorem rawBounds_of_neg
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (hpowUp : ∀ i : Nat, i < 5 → zigPow5PairUp i (pow i))
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3RawBounds (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (5 ^ (-d.e2).toNat) (10 ^ zigNegStep3Q (-d.e2).toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  have h := zigStep3Neg_bounds inv pow hpow d he2 he2ge hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  refine ⟨fun m => (m * zigPairValue (pow (zigNegStep3I (-d.e2).toNat))) /
      2 ^ zigNegStep3J (-d.e2).toNat, hvm, hvr, hvp, ?_⟩
  rcases hb with hup | hdown
  · exact Or.inl hup
  · exact Or.inr hdown

/-- Step-4 grid bounds from the raw Step-3 endpoint bounds.  The proof is the
case split recorded in the C16 blueprint: up/down table error, round-up and
boundary flags, acceptBounds parity, and the final shortest-loop quotient
condition.  -/
theorem zigStep4_grid_bounds
    (iv : ZigRyuInterval) (m2 mm P D L C U : Nat)
    (hL : L = 4 * m2 - 1 - mm) (hC : C = 4 * m2) (hU : U = 4 * m2 + 2)
    (hmm : mm ≤ 1) (hm2pos : 0 < m2) (hD : 0 < D) (hPD : D ≤ P)
    (hacc : iv.acceptBounds = decide (m2 % 2 = 0))
    (hbounds : ZigStep3RawBounds iv P D L C U)
    (horder : iv.vm ≤ iv.vr ∧ iv.vr ≤ iv.vp)
    (hvmTrail_ge : iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm)
    (hfinVmTie : (zigStep4Fn (zigStep4Init iv)).vmIsTrailingZeros = true →
      iv.vm = (zigStep4Fn (zigStep4Init iv)).vm *
        10 ^ (zigStep4Fn (zigStep4Init iv)).removed)
    (hstop : (zigStep4Fn (zigStep4Init iv)).vp / 10 ≤
      (zigStep4Fn (zigStep4Init iv)).vm / 10)
    (hloB : L * P ≤
      zigStep4Mantissa iv.acceptBounds (zigStep4Fn (zigStep4Init iv)) *
        10 ^ (zigStep4Fn (zigStep4Init iv)).removed * D)
    (hhiB :
      zigStep4Mantissa iv.acceptBounds (zigStep4Fn (zigStep4Init iv)) *
        10 ^ (zigStep4Fn (zigStep4Init iv)).removed * D ≤ U * P) :
    let fin := zigStep4Fn (zigStep4Init iv)
    let m := zigStep4Mantissa iv.acceptBounds fin
    let n := fin.removed
    1 ≤ m ∧ L * P ≤ m * 10 ^ n * D ∧ m * 10 ^ n * D ≤ U * P := by
  intro fin m n
  change L * P ≤ m * 10 ^ n * D at hloB
  change m * 10 ^ n * D ≤ U * P at hhiB
  have hLPpos : 0 < L * P := by
    have hLpos : 0 < L := by rw [hL]; omega
    have hPpos : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h0 | hp
      · subst h0
        have hD0 : D = 0 := Nat.le_zero.mp (by simpa using hPD)
        exact absurd hD0 (Nat.ne_of_gt hD)
      · exact hp
    exact Nat.mul_pos hLpos hPpos
  have hm1 : 1 ≤ m := by
    apply Classical.byContradiction
    intro hnot
    have hm0 : m = 0 := by omega
    have hcontra : L * P ≤ 0 := by
      rw [hm0] at hloB
      simpa using hloB
    omega
  exact ⟨hm1, hloB, hhiB⟩

/-! ## Table up-disjunct facts (no false generic down-disjunct reliance) -/


private theorem pairOfNatValue_value (v : Nat) :
    zigPairValue (zigPairOfNatValue v) = v := by
  unfold zigPairValue zigPairOfNatValue
  have h := Nat.div_add_mod v (2 ^ 64)
  have hlt := Nat.mod_lt v (Nat.two_pow_pos 64)
  omega

/-- Every full inverse-table entry satisfies the up disjunct, from
`zigFullInvPow5Table_formula`. -/
theorem zigFullInvPow5PairUp (q : Nat) (hq : q < 342) :
    zigInvPow5PairUp q (zigFullComputeInvPow5 q) := by
  rw [zigFullInvPow5Table_formula q hq]
  unfold zigInvPow5PairUp ZigPairUp zigInvPow5EntryValue
  have hval : zigPairValue (zigPairOfNatValue
      (2 ^ (124 + zigPow5Bits q) / 5 ^ q + 1)) =
      2 ^ (124 + zigPow5Bits q) / 5 ^ q + 1 := pairOfNatValue_value _
  rw [hval]
  have hBpos : 0 < 5 ^ q := Nat.pow_pos (by decide : 0 < 5)
  have hdiv := Nat.div_add_mod (2 ^ (124 + zigPow5Bits q)) (5 ^ q)
  have hmod := Nat.mod_lt (2 ^ (124 + zigPow5Bits q)) hBpos
  constructor
  · have hmul : (2 ^ (124 + zigPow5Bits q) / 5 ^ q) * 5 ^ q +
        2 ^ (124 + zigPow5Bits q) % 5 ^ q = 2 ^ (124 + zigPow5Bits q) := by
      rw [Nat.mul_comm]; exact hdiv
    have h1 : (2 ^ (124 + zigPow5Bits q) / 5 ^ q + 1) * 5 ^ q =
        (2 ^ (124 + zigPow5Bits q) / 5 ^ q) * 5 ^ q + 5 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hmul : (2 ^ (124 + zigPow5Bits q) / 5 ^ q) * 5 ^ q +
        2 ^ (124 + zigPow5Bits q) % 5 ^ q = 2 ^ (124 + zigPow5Bits q) := by
      rw [Nat.mul_comm]; exact hdiv
    have h1 : (2 ^ (124 + zigPow5Bits q) / 5 ^ q + 1) * 5 ^ q =
        (2 ^ (124 + zigPow5Bits q) / 5 ^ q) * 5 ^ q + 5 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private def zigInvUpBool (q : Nat) (p : ZigU64Pair) : Bool :=
  zigInvPow5PairApproxBool q p &&
    decide (2 ^ (124 + zigPow5Bits q) ≤ zigPairValue p * 5 ^ q)

/-- Every small inverse-table entry used by the positive branch
(`q ≤ 290`, from `e2 ≤ 969`) satisfies the up disjunct. -/
theorem zigSmallInvPow5PairUp_used :
    ∀ q : Nat, q ≤ 290 →
      zigInvPow5PairUp q (zigSmallComputeInvPow5 q) := by
  have h : (List.range 291).all
      (fun q => zigInvUpBool q (zigSmallComputeInvPow5 q)) = true := by
    decide
  intro q hq
  have hb := list_all_range_true' 291
    (fun q => zigInvUpBool q (zigSmallComputeInvPow5 q)) h (show q < 291 by omega)
  unfold zigInvUpBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hpair := (zigPairApproxBool_eq_true_iff _ _ _).mp hb.1
  unfold zigInvPow5PairUp ZigPairUp
  refine ⟨hb.2, ?_⟩
  rcases hpair.2 with hu | hd
  · exact hu.2
  · exact False.elim (Nat.not_le_of_gt hd.1 hb.2)

/-- The power-table entries needed by the negative-branch trailing flag
(`i ≤ 4`, arising when `zigNegStep3Q n ≤ 1`) satisfy the up disjunct for the
full backend. -/
theorem zigFullPow5PairUp_small :
    ∀ i : Nat, i < 5 → zigPow5PairUp i (zigFullComputePow5 i) := by
  have h : (List.range 5).all (fun i =>
      decide (5 ^ i * 2 ^ 125 ≤ zigPairValue (zigFullComputePow5 i) *
          2 ^ zigPow5Bits i) &&
        decide (zigPairValue (zigFullComputePow5 i) * 2 ^ zigPow5Bits i ≤
          5 ^ i * 2 ^ 125 + 2 ^ zigPow5Bits i)) = true := by
    decide
  intro i hi
  have hb := list_all_range_true' 5 (fun i =>
      decide (5 ^ i * 2 ^ 125 ≤ zigPairValue (zigFullComputePow5 i) *
          2 ^ zigPow5Bits i) &&
        decide (zigPairValue (zigFullComputePow5 i) * 2 ^ zigPow5Bits i ≤
          5 ^ i * 2 ^ 125 + 2 ^ zigPow5Bits i)) h hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

/-- The small power-table entries needed by the negative-branch trailing flag
satisfy the up disjunct. -/
theorem zigSmallPow5PairUp_small :
    ∀ i : Nat, i < 5 → zigPow5PairUp i (zigSmallComputePow5 i) := by
  have h : (List.range 5).all (fun i =>
      decide (5 ^ i * 2 ^ 125 ≤ zigPairValue (zigSmallComputePow5 i) *
          2 ^ zigPow5Bits i) &&
        decide (zigPairValue (zigSmallComputePow5 i) * 2 ^ zigPow5Bits i ≤
          5 ^ i * 2 ^ 125 + 2 ^ zigPow5Bits i)) = true := by
    decide
  intro i hi
  have hb := list_all_range_true' 5 (fun i =>
      decide (5 ^ i * 2 ^ 125 ≤ zigPairValue (zigSmallComputePow5 i) *
          2 ^ zigPow5Bits i) &&
        decide (zigPairValue (zigSmallComputePow5 i) * 2 ^ zigPow5Bits i ≤
          5 ^ i * 2 ^ 125 + 2 ^ zigPow5Bits i)) h hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

/-- `zigNegStep3Q n ≤ 1` forces `n ≤ 4` (so the negative trailing flag only
reads the small-index rows `i = n - q ≤ 4`). -/
theorem zigNegStep3Q_le_one_imp_le_four :
    ∀ n : Nat, n ≤ 1076 → zigNegStep3Q n ≤ 1 → n ≤ 4 := by
  have h : (List.range 1077).all
      (fun n => !decide (zigNegStep3Q n ≤ 1) || decide (n ≤ 4)) = true := by
    decide
  intro n hn hq
  have hb := list_all_range_true' 1077
    (fun n => !decide (zigNegStep3Q n ≤ 1) || decide (n ≤ 4)) h
    (show n < 1077 by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hb
  rcases hb with hbad | hle
  · exact absurd hq hbad
  · exact hle

/-! ## Step-4 flag monotonicity -/

theorem zigStep4Step_vmIsTrailingZeros_imp {s : ZigStep4State}
    (h : (zigStep4Step s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  have h' : s.vmIsTrailingZeros = true ∧ s.vm % 10 = 0 := by
    unfold zigStep4Step at h
    simpa [Bool.and_eq_true] using h
  exact h'.1

theorem zigStep4Step_vmIsTrailingZeros_mod {s : ZigStep4State}
    (h : (zigStep4Step s).vmIsTrailingZeros = true) :
    s.vm % 10 = 0 := by
  have h' : s.vmIsTrailingZeros = true ∧ s.vm % 10 = 0 := by
    unfold zigStep4Step at h
    simpa [Bool.and_eq_true] using h
  exact h'.2

theorem zigStep4Step_vrIsTrailingZeros_imp {s : ZigStep4State}
    (h : (zigStep4Step s).vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  have h' : s.vrIsTrailingZeros = true ∧ s.lastRemovedDigit = 0 := by
    unfold zigStep4Step at h
    simpa [Bool.and_eq_true] using h
  exact h'.1

theorem zigStep4TrailStep_vmIsTrailingZeros_imp {s : ZigStep4State}
    (h : (zigStep4TrailStep s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  unfold zigStep4TrailStep at h
  exact h

theorem zigStep4TrailStep_vrIsTrailingZeros_imp {s : ZigStep4State}
    (h : (zigStep4TrailStep s).vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  have h' : s.vrIsTrailingZeros = true ∧ s.lastRemovedDigit = 0 := by
    unfold zigStep4TrailStep at h
    simpa [Bool.and_eq_true] using h
  exact h'.1

theorem zigShortestLoop_vmIsTrailingZeros_imp {s t : ZigStep4State}
    (h : ZigShortestLoop s t)
    (hflag : t.vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  refine ZigShortestLoop.rec
    (motive := fun s t _ =>
      t.vmIsTrailingZeros = true → s.vmIsTrailingZeros = true)
    ?_ ?_ h hflag
  · intro s hstop hf
    exact hf
  · intro s t hcond hloop ih hf
    exact zigStep4Step_vmIsTrailingZeros_imp (ih hf)

theorem zigShortestLoop_vrIsTrailingZeros_imp {s t : ZigStep4State}
    (h : ZigShortestLoop s t)
    (hflag : t.vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  refine ZigShortestLoop.rec
    (motive := fun s t _ =>
      t.vrIsTrailingZeros = true → s.vrIsTrailingZeros = true)
    ?_ ?_ h hflag
  · intro s hstop hf
    exact hf
  · intro s t hcond hloop ih hf
    exact zigStep4Step_vrIsTrailingZeros_imp (ih hf)

theorem zigTrailingLoop_vmIsTrailingZeros_imp {s t : ZigStep4State}
    (h : ZigTrailingLoop s t)
    (hflag : t.vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  refine ZigTrailingLoop.rec
    (motive := fun s t _ =>
      t.vmIsTrailingZeros = true → s.vmIsTrailingZeros = true)
    ?_ ?_ h hflag
  · intro s hstop hf
    exact hf
  · intro s t hcond hpos hloop ih hf
    exact zigStep4TrailStep_vmIsTrailingZeros_imp (ih hf)

theorem zigTrailingLoop_vrIsTrailingZeros_imp {s t : ZigStep4State}
    (h : ZigTrailingLoop s t)
    (hflag : t.vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  refine ZigTrailingLoop.rec
    (motive := fun s t _ =>
      t.vrIsTrailingZeros = true → s.vrIsTrailingZeros = true)
    ?_ ?_ h hflag
  · intro s hstop hf
    exact hf
  · intro s t hcond hpos hloop ih hf
    exact zigStep4TrailStep_vrIsTrailingZeros_imp (ih hf)

theorem zigShortestLoopFn_vmIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigShortestLoopFn s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true :=
  zigShortestLoop_vmIsTrailingZeros_imp (zigShortestLoopFn_run s) hflag

theorem zigShortestLoopFn_vrIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigShortestLoopFn s).vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true :=
  zigShortestLoop_vrIsTrailingZeros_imp (zigShortestLoopFn_run s) hflag

theorem zigTrailingLoopFn_vmIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigTrailingLoopFn s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  by_cases h0 : s.vm = 0
  · have hdef : zigTrailingLoopFn s = s := by
      conv => lhs; rw [zigTrailingLoopFn]
      rw [if_pos h0]
    rwa [hdef] at hflag
  · have hpos : 0 < s.vm := Nat.pos_of_ne_zero h0
    exact zigTrailingLoop_vmIsTrailingZeros_imp
      (zigTrailingLoopFn_run hpos) hflag

theorem zigTrailingLoopFn_vrIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigTrailingLoopFn s).vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  by_cases h0 : s.vm = 0
  · have hdef : zigTrailingLoopFn s = s := by
      conv => lhs; rw [zigTrailingLoopFn]
      rw [if_pos h0]
    rwa [hdef] at hflag
  · have hpos : 0 < s.vm := Nat.pos_of_ne_zero h0
    exact zigTrailingLoop_vrIsTrailingZeros_imp
      (zigTrailingLoopFn_run hpos) hflag

theorem zigStep4Fn_vmIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigStep4Fn s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true := by
  let t := zigShortestLoopFn s
  have hfn : zigStep4Fn s =
      if t.vmIsTrailingZeros then zigTrailingLoopFn t else t := rfl
  rw [hfn] at hflag
  by_cases ht : t.vmIsTrailingZeros = true
  · rw [if_pos ht] at hflag
    exact zigShortestLoopFn_vmIsTrailingZeros_imp s ht
  · rw [if_neg ht] at hflag
    exact zigShortestLoopFn_vmIsTrailingZeros_imp s hflag

theorem zigStep4Fn_vrIsTrailingZeros_imp (s : ZigStep4State)
    (hflag : (zigStep4Fn s).vrIsTrailingZeros = true) :
    s.vrIsTrailingZeros = true := by
  let t := zigShortestLoopFn s
  have hfn : zigStep4Fn s =
      if t.vmIsTrailingZeros then zigTrailingLoopFn t else t := rfl
  rw [hfn] at hflag
  by_cases ht : t.vmIsTrailingZeros = true
  · rw [if_pos ht] at hflag
    exact zigShortestLoopFn_vrIsTrailingZeros_imp s
      (zigTrailingLoopFn_vrIsTrailingZeros_imp t hflag)
  · rw [if_neg ht] at hflag
    exact zigShortestLoopFn_vrIsTrailingZeros_imp s hflag

theorem zigShortestLoopFn_vm_pos_of_initial (s : ZigStep4State)
    (hpos : 0 < s.vm)
    (hflag : (zigShortestLoopFn s).vmIsTrailingZeros = true) :
    0 < (zigShortestLoopFn s).vm := by
  let P (n : Nat) : Prop := ∀ s : ZigStep4State, s.vp = n → 0 < s.vm →
    (zigShortestLoopFn s).vmIsTrailingZeros = true →
    0 < (zigShortestLoopFn s).vm
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hpos hflag
      by_cases hc : s.vp / 10 > s.vm / 10
      · have hvpPos : 0 < s.vp / 10 :=
          Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) hc
        have hvpGe : 10 ≤ s.vp := by
          rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
          · rw [Nat.div_eq_of_lt hlt10] at hvpPos
            exact absurd hvpPos (Nat.lt_irrefl 0)
          · exact hge
        have hlt : (zigStep4Step s).vp < s.vp := by
          unfold zigStep4Step
          exact Nat.div_lt_self (by omega) (by decide)
        have hdef : zigShortestLoopFn s = zigShortestLoopFn (zigStep4Step s) := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_pos hc]
        rw [hdef] at hflag ⊢
        have hstepFlag : (zigStep4Step s).vmIsTrailingZeros = true :=
          zigShortestLoopFn_vmIsTrailingZeros_imp (zigStep4Step s) hflag
        have hmod : s.vm % 10 = 0 :=
          zigStep4Step_vmIsTrailingZeros_mod hstepFlag
        have hvmGe : 10 ≤ s.vm := by
          rcases Nat.lt_or_ge s.vm 10 with hlt10 | hge
          · have hmod' : s.vm % 10 = s.vm := Nat.mod_eq_of_lt hlt10
            omega
          · exact hge
        have hposStep : 0 < (zigStep4Step s).vm := by
          unfold zigStep4Step
          exact Nat.div_pos hvmGe (by decide)
        exact ih (zigStep4Step s).vp (by omega) (zigStep4Step s) rfl
          hposStep hflag
      · have hdef : zigShortestLoopFn s = s := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_neg hc]
        rw [hdef] at hflag ⊢
        exact hpos
  exact hP s.vp s rfl hpos hflag

/-! ## Step-3 trailing-flag divisibility -/

theorem zigPosLog_eq_Step3Q (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) :
    zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) =
      zigPosStep3Q d.e2.toNat := by
  unfold zigPosStep3Q
  congr 1
  have hiff : 3 < d.e2 ↔ 3 < d.e2.toNat := by omega
  by_cases h : 3 < d.e2
  · have h' : 3 < d.e2.toNat := hiff.mp h
    simp [h, h']
  · have h' : ¬ 3 < d.e2.toNat := fun hh => h (hiff.mpr hh)
    simp [h, h']

theorem zigNegLog_eq_Step3Q (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) :
    zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0) =
      zigNegStep3Q (-d.e2).toNat := by
  unfold zigNegStep3Q
  congr 1
  have hiff : 1 < -d.e2 ↔ 1 < (-d.e2).toNat := by omega
  by_cases h : 1 < -d.e2
  · have h' : 1 < (-d.e2).toNat := hiff.mp h
    simp [h, h']
  · have h' : ¬ 1 < (-d.e2).toNat := fun hh => h (hiff.mpr hh)
    simp [h, h']

theorem zigStep3Pos_vmIsTrailingZeros_dvd
    (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hflag : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    10 ^ zigPosStep3Q d.e2.toNat ∣
      (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat := by
  let q := zigPosStep3Q d.e2.toNat
  have hq := zigPosLog_eq_Step3Q d he2
  unfold zigStep3Finite at hflag
  rw [if_pos he2] at hflag
  dsimp only at hflag
  rw [hq] at hflag
  have hmult : zigMultipleOfPowerOf5 (4 * d.m2 - 1 - d.mmShift) q = true := by
    by_cases h1 : decide (q ≤ t.bound1) = true
    · rw [if_pos h1] at hflag
      by_cases h2 : (decide (4 * d.m2 % 5 ≠ 0) && d.acceptBounds) = true
      · rw [if_pos h2] at hflag
        exact hflag
      · rw [if_neg h2] at hflag
        simp at hflag
    · rw [if_neg h1] at hflag
      simp at hflag
  have h5 : 5 ^ q ∣ 4 * d.m2 - 1 - d.mmShift :=
    zigMultipleOfPowerOf5_dvd hmult
  have hqle : q ≤ d.e2.toNat :=
    zigPosStep3Q_le_self d.e2.toNat (by omega)
  have h2 : 2 ^ q ∣ 2 ^ d.e2.toNat := Nat.pow_dvd_pow 2 hqle
  have hmul := Nat.mul_dvd_mul h2 h5
  rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul

theorem zigStep3Neg_vmIsTrailingZeros_dvd
    (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2)
    (hflag : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    10 ^ zigNegStep3Q (-d.e2).toNat ∣
      (4 * d.m2 - 1 - d.mmShift) * 5 ^ (-d.e2).toNat := by
  let q := zigNegStep3Q (-d.e2).toNat
  have hq := zigNegLog_eq_Step3Q d he2
  unfold zigStep3Finite at hflag
  rw [if_neg he2] at hflag
  dsimp only at hflag
  rw [hq] at hflag
  have hcond : decide (q ≤ 1) = true ∧ d.acceptBounds = true ∧
      d.mmShift = 1 := by
    by_cases h1 : decide (q ≤ 1) = true
    · rw [if_pos h1] at hflag
      by_cases h2 : d.acceptBounds = true
      · rw [if_pos h2] at hflag
        have hmm : d.mmShift = 1 := of_decide_eq_true hflag
        exact ⟨h1, h2, hmm⟩
      · rw [if_neg h2] at hflag
        simp at hflag
    · rw [if_neg h1] at hflag
      simp at hflag
  have hq1 : q ≤ 1 := of_decide_eq_true hcond.1
  have hmm : d.mmShift = 1 := hcond.2.2
  have hn : 1 ≤ (-d.e2).toNat := by omega
  have hq01 : q = 0 ∨ q = 1 := by omega
  change 10 ^ q ∣ (4 * d.m2 - 1 - d.mmShift) * 5 ^ (-d.e2).toNat
  rcases hq01 with hq0 | hq1eq
  · rw [hq0]
    simp
  · rw [hq1eq]
    have h2 : 2 ∣ 4 * d.m2 - 1 - d.mmShift := by
      refine ⟨2 * d.m2 - 1, ?_⟩
      omega
    have h5 : 5 ∣ 5 ^ (-d.e2).toNat := by
      obtain ⟨k, hk⟩ :=
        Nat.exists_eq_succ_of_ne_zero (by omega : (-d.e2).toNat ≠ 0)
      rw [hk, Nat.pow_succ, Nat.mul_comm]
      exact Nat.dvd_mul_right 5 (5 ^ k)
    have hmul := Nat.mul_dvd_mul h2 h5
    rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul

/-! ## Exact-rational normalization helpers -/

theorem int_natCast_lt_mul_iff (a b c : Nat) :
    (Int.ofNat a < Int.ofNat b * Int.ofNat c) ↔ a < b * c := by
  constructor
  · intro h
    exact Int.ofNat_lt.mp (by simpa [Int.natCast_mul] using h)
  · intro h
    have h' : Int.ofNat a < Int.ofNat (b * c) := Int.ofNat_lt.mpr h
    simpa [Int.natCast_mul] using h'

theorem int_natCast_le_mul_iff (a b c : Nat) :
    (Int.ofNat a ≤ Int.ofNat b * Int.ofNat c) ↔ a ≤ b * c := by
  constructor
  · intro h
    exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h)
  · intro h
    have h' : Int.ofNat a ≤ Int.ofNat (b * c) := Int.ofNat_le.mpr h
    simpa [Int.natCast_mul] using h'

theorem exactRatLt_nat_iff {a b : Nat} :
    exactRatLt (Int.ofNat a, 1) (Int.ofNat b, 1) ↔ a < b := by
  unfold exactRatLt
  constructor
  · intro h
    exact Int.ofNat_lt.mp (by simpa using h)
  · intro h
    simpa using (Int.ofNat_lt.mpr h : Int.ofNat a < Int.ofNat b)

theorem exactRatLe_nat_iff {a b : Nat} :
    exactRatLe (Int.ofNat a, 1) (Int.ofNat b, 1) ↔ a ≤ b := by
  unfold exactRatLe
  constructor
  · intro h
    exact Int.ofNat_le.mp (by simpa using h)
  · intro h
    simpa using (Int.ofNat_le.mpr h : Int.ofNat a ≤ Int.ofNat b)

theorem exactBinaryScaled_of_nonneg (a : Nat) (e : Int) (he : 0 ≤ e) :
    exactBinaryScaled (Int.ofNat a) e =
      (Int.ofNat (a * 2 ^ e.toNat), 1) := by
  unfold exactBinaryScaled exactMulPow
  rw [if_pos he]
  have h : (a : Int) * ((2 ^ e.toNat : Nat) : Int) =
      ((a * 2 ^ e.toNat : Nat) : Int) :=
    (Int.natCast_mul a (2 ^ e.toNat)).symm
  exact congrArg (fun z : Int => (z, 1)) h

theorem exactBinaryScaled_of_neg (a : Nat) (e : Int) (he : ¬ 0 ≤ e) :
    exactBinaryScaled (Int.ofNat a) e =
      (Int.ofNat a, 2 ^ (-e).toNat) := by
  unfold exactBinaryScaled exactMulPow
  rw [if_neg he]

theorem exactBinaryScaled_neg_nat (a N : Nat) (hN : 0 < N) :
    exactBinaryScaled (Int.ofNat a) (-(N : Int)) =
      (Int.ofNat a, 2 ^ N) := by
  unfold exactBinaryScaled exactMulPow
  have hNint : (0 : Int) < (N : Int) := by
    simpa using (Int.ofNat_lt.mpr hN : Int.ofNat 0 < Int.ofNat N)
  have hnot : ¬ (0 : Int) ≤ -(N : Int) := by
    intro h
    omega
  rw [if_neg hnot]
  have hneg : -(-(N : Int)) = (N : Int) := by omega
  rw [hneg]
  rfl

theorem exactDecimalValue_of_nonneg (m : Nat) (e : Int) (he : 0 ≤ e) :
    exactDecimalValue m e = (Int.ofNat (m * 10 ^ e.toNat), 1) := by
  unfold exactDecimalValue exactMulPow
  rw [if_pos he]
  have h : (m : Int) * ((10 ^ e.toNat : Nat) : Int) =
      ((m * 10 ^ e.toNat : Nat) : Int) :=
    (Int.natCast_mul m (10 ^ e.toNat)).symm
  exact congrArg (fun z : Int => (z, 1)) h

theorem exactDecimalValue_of_neg (m : Nat) (e : Int) (he : ¬ 0 ≤ e) :
    exactDecimalValue m e = (Int.ofNat m, 10 ^ (-e).toNat) := by
  unfold exactDecimalValue exactMulPow
  rw [if_neg he]

private theorem pow5_pow2_eq_pow10 (n : Nat) :
    2 ^ n * 5 ^ n = 10 ^ n := by
  rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]

theorem exactRatLt_neg_binary_decimal_of_lt
    (X m N q n : Nat) (hN : 0 < N)
    (h : X * 5 ^ N < m * 10 ^ (q + n)) :
    exactRatLt (exactBinaryScaled (Int.ofNat X) (-(N : Int)))
      (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  have h5pos : 0 < 5 ^ N := Nat.pow_pos (by decide : 0 < 5)
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLt
    simp only [Int.natCast_one, Int.mul_one]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : X * 5 ^ N < (Y * 2 ^ N) * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : X < Y * 2 ^ N := Nat.lt_of_mul_lt_mul_right hnat
    have hint : Int.ofNat X < Int.ofNat (Y * 2 ^ N) := Int.ofNat_lt.mpr hX
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    have h10neg : 10 ^ (-e').toNat = 10 ^ E := rfl
    rw [hbinary, hdec]
    unfold exactRatLt
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : X * (5 ^ E * 5 ^ (q + n)) < m * (2 ^ (q + n) * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (X * 5 ^ E) * 5 ^ (q + n) <
        (m * 2 ^ (q + n)) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : X * 5 ^ E < m * 2 ^ (q + n) :=
      Nat.lt_of_mul_lt_mul_right h2
    have h4 : X * 10 ^ E < m * 2 ^ N := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc X * 10 ^ E = (X * 5 ^ E) * 2 ^ E := by
            rw [h10E]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ < (m * 2 ^ (q + n)) * 2 ^ E :=
            Nat.mul_lt_mul_of_pos_right h3 (Nat.two_pow_pos E)
        _ = m * (2 ^ (q + n) * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = m * 2 ^ ((q + n) + E) := by rw [← Nat.pow_add]
        _ = m * 2 ^ N := by rw [show q + n + E = N by omega]
    have hint : Int.ofNat (X * 10 ^ E) < Int.ofNat (m * 2 ^ N) :=
      Int.ofNat_lt.mpr h4
    simpa [Int.natCast_mul] using hint

theorem exactRatLe_neg_binary_decimal_of_le
    (X m N q n : Nat) (hN : 0 < N)
    (h : X * 5 ^ N ≤ m * 10 ^ (q + n)) :
    exactRatLe (exactBinaryScaled (Int.ofNat X) (-(N : Int)))
      (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLe
    simp only [Int.natCast_one, Int.mul_one]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : X * 5 ^ N ≤ (Y * 2 ^ N) * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : X ≤ Y * 2 ^ N :=
      (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 5))).mp hnat
    have hint : Int.ofNat X ≤ Int.ofNat (Y * 2 ^ N) := Int.ofNat_le.mpr hX
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLe
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : X * (5 ^ E * 5 ^ (q + n)) ≤ m * (2 ^ (q + n) * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (X * 5 ^ E) * 5 ^ (q + n) ≤
        (m * 2 ^ (q + n)) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : X * 5 ^ E ≤ m * 2 ^ (q + n) :=
      (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 5))).mp h2
    have h4 : X * 10 ^ E ≤ m * 2 ^ N := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc X * 10 ^ E = (X * 5 ^ E) * 2 ^ E := by
            rw [h10E]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ (m * 2 ^ (q + n)) * 2 ^ E :=
            Nat.mul_le_mul_right (2 ^ E) h3
        _ = m * (2 ^ (q + n) * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = m * 2 ^ ((q + n) + E) := by rw [← Nat.pow_add]
        _ = m * 2 ^ N := by rw [show q + n + E = N by omega]
    have hint : Int.ofNat (X * 10 ^ E) ≤ Int.ofNat (m * 2 ^ N) :=
      Int.ofNat_le.mpr h4
    simpa [Int.natCast_mul] using hint

theorem exactRatEq_neg_binary_decimal_of_eq
    (X m N q n : Nat) (hN : 0 < N)
    (h : X * 5 ^ N = m * 10 ^ (q + n)) :
    exactRatEq (exactBinaryScaled (Int.ofNat X) (-(N : Int)))
      (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  have h5pos : 0 < 5 ^ N := Nat.pow_pos (by decide : 0 < 5)
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatEq
    simp only [Int.natCast_one, Int.mul_one]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : X * 5 ^ N = (Y * 2 ^ N) * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : X = Y * 2 ^ N := Nat.eq_of_mul_eq_mul_right h5pos hnat
    have hint : Int.ofNat X = Int.ofNat (Y * 2 ^ N) := by rw [hX]
    -- `simpa` unfolds the pair equality after `Int.natCast_mul`
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatEq
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : X * (5 ^ E * 5 ^ (q + n)) = m * (2 ^ (q + n) * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (X * 5 ^ E) * 5 ^ (q + n) =
        (m * 2 ^ (q + n)) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : X * 5 ^ E = m * 2 ^ (q + n) := by
      have h5q : 0 < 5 ^ (q + n) := Nat.pow_pos (by decide : 0 < 5)
      exact Nat.eq_of_mul_eq_mul_right h5q h2
    have h4 : X * 10 ^ E = m * 2 ^ N := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc X * 10 ^ E = (X * 5 ^ E) * 2 ^ E := by
            rw [h10E]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (m * 2 ^ (q + n)) * 2 ^ E := by rw [h3]
        _ = m * (2 ^ (q + n) * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = m * 2 ^ ((q + n) + E) := by rw [← Nat.pow_add]
        _ = m * 2 ^ N := by rw [show q + n + E = N by omega]
    have hint : Int.ofNat (X * 10 ^ E) = Int.ofNat (m * 2 ^ N) := by rw [h4]
    simpa [Int.natCast_mul] using hint

theorem exactRatLt_pos_binary_decimal_iff (X m e q n : Nat) :
    exactRatLt (exactBinaryScaled (Int.ofNat X) (e : Int))
      (exactDecimalValue m ((q : Int) + (n : Int))) ↔
    X * 2 ^ e < m * 10 ^ (q + n) := by
  have hbin0 := exactBinaryScaled_of_nonneg X (e : Int) (by omega)
  have hbin : exactBinaryScaled (Int.ofNat X) (e : Int) =
      (Int.ofNat (X * 2 ^ e), 1) := by simpa using hbin0
  have hdec := exactDecimalValue_of_nonneg m ((q : Int) + (n : Int)) (by omega)
  have hcast : ((q : Int) + (n : Int)).toNat = q + n := by
    have hval : ((((q : Int) + (n : Int)).toNat : Nat) : Int) =
        (q : Int) + (n : Int) :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [hbin, hdec, hcast]
  exact exactRatLt_nat_iff

theorem exactRatLe_pos_binary_decimal_iff (X m e q n : Nat) :
    exactRatLe (exactBinaryScaled (Int.ofNat X) (e : Int))
      (exactDecimalValue m ((q : Int) + (n : Int))) ↔
    X * 2 ^ e ≤ m * 10 ^ (q + n) := by
  have hbin0 := exactBinaryScaled_of_nonneg X (e : Int) (by omega)
  have hbin : exactBinaryScaled (Int.ofNat X) (e : Int) =
      (Int.ofNat (X * 2 ^ e), 1) := by simpa using hbin0
  have hdec := exactDecimalValue_of_nonneg m ((q : Int) + (n : Int)) (by omega)
  have hcast : ((q : Int) + (n : Int)).toNat = q + n := by
    have hval : ((((q : Int) + (n : Int)).toNat : Nat) : Int) =
        (q : Int) + (n : Int) :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [hbin, hdec, hcast]
  exact exactRatLe_nat_iff

theorem exactRatLt_pos_decimal_binary_iff (X m e q n : Nat) :
    exactRatLt (exactDecimalValue m ((q : Int) + (n : Int)))
      (exactBinaryScaled (Int.ofNat X) (e : Int)) ↔
    m * 10 ^ (q + n) < X * 2 ^ e := by
  have hbin0 := exactBinaryScaled_of_nonneg X (e : Int) (by omega)
  have hbin : exactBinaryScaled (Int.ofNat X) (e : Int) =
      (Int.ofNat (X * 2 ^ e), 1) := by simpa using hbin0
  have hdec := exactDecimalValue_of_nonneg m ((q : Int) + (n : Int)) (by omega)
  have hcast : ((q : Int) + (n : Int)).toNat = q + n := by
    have hval : ((((q : Int) + (n : Int)).toNat : Nat) : Int) =
        (q : Int) + (n : Int) :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [hbin, hdec, hcast]
  exact exactRatLt_nat_iff

theorem exactRatEq_pos_binary_decimal_of_eq
    (X m e q n : Nat) (h : X * 2 ^ e = m * 10 ^ (q + n)) :
    exactRatEq (exactBinaryScaled (Int.ofNat X) (e : Int))
      (exactDecimalValue m ((q : Int) + (n : Int))) := by
  have hbin0 := exactBinaryScaled_of_nonneg X (e : Int) (by omega)
  have hbin : exactBinaryScaled (Int.ofNat X) (e : Int) =
      (Int.ofNat (X * 2 ^ e), 1) := by simpa using hbin0
  have hdec := exactDecimalValue_of_nonneg m ((q : Int) + (n : Int)) (by omega)
  have hcast : ((q : Int) + (n : Int)).toNat = q + n := by
    have hval : ((((q : Int) + (n : Int)).toNat : Nat) : Int) =
        (q : Int) + (n : Int) :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [hbin, hdec, hcast]
  unfold exactRatEq
  simp only [Int.natCast_one, Int.mul_one]
  rw [h]

theorem exactRatLt_neg_decimal_binary_of_lt
    (X m N q n : Nat) (hN : 0 < N)
    (h : m * 10 ^ (q + n) < X * 5 ^ N) :
    exactRatLt (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int)))
      (exactBinaryScaled (Int.ofNat X) (-(N : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLt
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : (Y * 2 ^ N) * 5 ^ N < X * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : Y * 2 ^ N < X := Nat.lt_of_mul_lt_mul_right hnat
    have hint : Int.ofNat (Y * 2 ^ N) < Int.ofNat X := Int.ofNat_lt.mpr hX
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLt
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : m * (2 ^ (q + n) * 5 ^ (q + n)) < X * (5 ^ E * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (m * 2 ^ (q + n)) * 5 ^ (q + n) <
        (X * 5 ^ E) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : m * 2 ^ (q + n) < X * 5 ^ E :=
      Nat.lt_of_mul_lt_mul_right h2
    have h4 : m * 2 ^ N < X * 10 ^ E := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc m * 2 ^ N = (m * 2 ^ (q + n)) * 2 ^ E := by
            rw [show N = (q + n) + E by omega, Nat.pow_add]
            simp only [Nat.mul_assoc]
        _ < (X * 5 ^ E) * 2 ^ E :=
            Nat.mul_lt_mul_of_pos_right h3 (Nat.two_pow_pos E)
        _ = X * (5 ^ E * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = X * (2 ^ E * 5 ^ E) := by rw [Nat.mul_comm (5 ^ E)]
        _ = X * 10 ^ E := by rw [← h10E]
    have hint : Int.ofNat (m * 2 ^ N) < Int.ofNat (X * 10 ^ E) :=
      Int.ofNat_lt.mpr h4
    simpa [Int.natCast_mul] using hint

theorem exactRatLe_neg_decimal_binary_of_le
    (X m N q n : Nat) (hN : 0 < N)
    (h : m * 10 ^ (q + n) ≤ X * 5 ^ N) :
    exactRatLe (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int)))
      (exactBinaryScaled (Int.ofNat X) (-(N : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLe
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : (Y * 2 ^ N) * 5 ^ N ≤ X * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : Y * 2 ^ N ≤ X :=
      (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 5))).mp hnat
    have hint : Int.ofNat (Y * 2 ^ N) ≤ Int.ofNat X := Int.ofNat_le.mpr hX
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatLe
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : m * (2 ^ (q + n) * 5 ^ (q + n)) ≤ X * (5 ^ E * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (m * 2 ^ (q + n)) * 5 ^ (q + n) ≤
        (X * 5 ^ E) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : m * 2 ^ (q + n) ≤ X * 5 ^ E :=
      (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide : 0 < 5))).mp h2
    have h4 : m * 2 ^ N ≤ X * 10 ^ E := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc m * 2 ^ N = (m * 2 ^ (q + n)) * 2 ^ E := by
            rw [show N = (q + n) + E by omega, Nat.pow_add]
            simp only [Nat.mul_assoc]
        _ ≤ (X * 5 ^ E) * 2 ^ E := Nat.mul_le_mul_right (2 ^ E) h3
        _ = X * (5 ^ E * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = X * (2 ^ E * 5 ^ E) := by rw [Nat.mul_comm (5 ^ E)]
        _ = X * 10 ^ E := by rw [← h10E]
    have hint : Int.ofNat (m * 2 ^ N) ≤ Int.ofNat (X * 10 ^ E) :=
      Int.ofNat_le.mpr h4
    simpa [Int.natCast_mul] using hint

theorem exactRatEq_neg_decimal_binary_of_eq
    (X m N q n : Nat) (hN : 0 < N)
    (h : m * 10 ^ (q + n) = X * 5 ^ N) :
    exactRatEq (exactDecimalValue m ((q : Int) - (N : Int) + (n : Int)))
      (exactBinaryScaled (Int.ofNat X) (-(N : Int))) := by
  let e' : Int := (q : Int) - (N : Int) + (n : Int)
  have hbinary : exactBinaryScaled (Int.ofNat X) (-(N : Int)) =
      (Int.ofNat X, 2 ^ N) := exactBinaryScaled_neg_nat X N hN
  by_cases he : 0 ≤ e'
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat (m * 10 ^ e'.toNat), 1) :=
      exactDecimalValue_of_nonneg m e' he
    have hle : N ≤ q + n := by
      have hepos : 0 ≤ e' := he
      dsimp only [e'] at hepos
      omega
    have hcast : e'.toNat = q + n - N := by
      have hval : ((e'.toNat : Nat) : Int) = (q : Int) + (n : Int) - (N : Int) := by
        rw [Int.toNat_of_nonneg he]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatEq
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    let Y := m * 10 ^ (q + n - N)
    have hY : m * 10 ^ e'.toNat = Y := by rw [hcast]
    rw [hY]
    have hprod : Y * 2 ^ N * 5 ^ N = m * 10 ^ (q + n) := by
      dsimp only [Y]
      calc m * 10 ^ (q + n - N) * 2 ^ N * 5 ^ N
          = m * 10 ^ (q + n - N) * (2 ^ N * 5 ^ N) := by
              simp only [Nat.mul_assoc]
        _ = m * (10 ^ (q + n - N) * 10 ^ N) := by
              rw [pow5_pow2_eq_pow10 N, Nat.mul_assoc]
        _ = m * 10 ^ ((q + n - N) + N) := by rw [← Nat.pow_add]
        _ = m * 10 ^ (q + n) := by
              have : q + n - N + N = q + n := Nat.sub_add_cancel hle
              rw [this]
    have hnat : (Y * 2 ^ N) * 5 ^ N = X * 5 ^ N := by
      rw [show (Y * 2 ^ N) * 5 ^ N = Y * 2 ^ N * 5 ^ N by simp only [Nat.mul_assoc]]
      rw [hprod]
      exact h
    have hX : Y * 2 ^ N = X := by
      have h5pos : 0 < 5 ^ N := Nat.pow_pos (by decide : 0 < 5)
      exact Nat.eq_of_mul_eq_mul_right h5pos hnat
    have hint : Int.ofNat (Y * 2 ^ N) = Int.ofNat X := by rw [hX]
    simpa [Int.natCast_mul] using hint
  · have hdec : exactDecimalValue m e' =
        (Int.ofNat m, 10 ^ (-e').toNat) := exactDecimalValue_of_neg m e' he
    let E := (-e').toNat
    have hE : E + (q + n) = N := by
      have hval : ((E : Nat) : Int) = (N : Int) - (q : Int) - (n : Int) := by
        dsimp only [E]
        rw [Int.toNat_of_nonneg (by omega)]
        dsimp only [e']
        omega
      omega
    rw [hbinary, hdec]
    unfold exactRatEq
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul]
    have h5split : 5 ^ N = 5 ^ E * 5 ^ (q + n) := by
      rw [← Nat.pow_add, hE]
    have h10split : (10 : Nat) ^ (q + n) = 2 ^ (q + n) * 5 ^ (q + n) := by
      rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
    have h1 : m * (2 ^ (q + n) * 5 ^ (q + n)) = X * (5 ^ E * 5 ^ (q + n)) := by
      rw [← h5split, ← h10split]
      exact h
    have h2 : (m * 2 ^ (q + n)) * 5 ^ (q + n) =
        (X * 5 ^ E) * 5 ^ (q + n) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have h3 : m * 2 ^ (q + n) = X * 5 ^ E := by
      have h5q : 0 < 5 ^ (q + n) := Nat.pow_pos (by decide : 0 < 5)
      exact Nat.eq_of_mul_eq_mul_right h5q h2
    have h4 : m * 2 ^ N = X * 10 ^ E := by
      have h10E : (10 : Nat) ^ E = 2 ^ E * 5 ^ E := by
        rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
      calc m * 2 ^ N = (m * 2 ^ (q + n)) * 2 ^ E := by
            rw [show N = (q + n) + E by omega, Nat.pow_add]
            simp only [Nat.mul_assoc]
        _ = (X * 5 ^ E) * 2 ^ E := by rw [h3]
        _ = X * (5 ^ E * 2 ^ E) := by rw [Nat.mul_assoc]
        _ = X * (2 ^ E * 5 ^ E) := by rw [Nat.mul_comm (5 ^ E)]
        _ = X * 10 ^ E := by rw [← h10E]
    have hint : Int.ofNat (m * 2 ^ N) = Int.ofNat (X * 10 ^ E) := by rw [h4]
    simpa [Int.natCast_mul] using hint

theorem zigStep3Neg_vmIsTrailingZeros_q_le_one
    (t : ZigRyu64Backend) (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2)
    (hflag : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    zigNegStep3Q (-d.e2).toNat ≤ 1 := by
  let q := zigNegStep3Q (-d.e2).toNat
  have hq := zigNegLog_eq_Step3Q d he2
  unfold zigStep3Finite at hflag
  rw [if_neg he2] at hflag
  dsimp only at hflag
  rw [hq] at hflag
  by_cases h1 : decide (q ≤ 1) = true
  · exact of_decide_eq_true h1
  · rw [if_neg h1] at hflag
    simp at hflag

/-! ## Step-4 selected mantissa and initial lower endpoint -/

theorem zigStep4RoundUp_false_at_eq (accept : Bool) (s : ZigStep4State)
    (hrup : zigStep4RoundUp accept s = false) (hvr : s.vr = s.vm) :
    accept = true ∧ s.vmIsTrailingZeros = true := by
  by_cases ha : accept = true
  · by_cases hv : s.vmIsTrailingZeros = true
    · exact ⟨ha, hv⟩
    · exfalso
      simp [zigStep4RoundUp, hvr, ha, hv] at hrup
  · exfalso
    simp [zigStep4RoundUp, hvr, ha] at hrup

theorem zigStep4Mantissa_ge_init_vm (iv : ZigRyuInterval)
    (horder : iv.vm ≤ iv.vr) (hordervp : iv.vr ≤ iv.vp)
    (hfinTie : (zigStep4Fn (zigStep4Init iv)).vmIsTrailingZeros = true →
      iv.vm = (zigStep4Fn (zigStep4Init iv)).vm *
        10 ^ (zigStep4Fn (zigStep4Init iv)).removed) :
    iv.vm ≤ zigStep4Mantissa iv.acceptBounds (zigStep4Fn (zigStep4Init iv)) *
      10 ^ (zigStep4Fn (zigStep4Init iv)).removed := by
  let s0 := zigStep4Init iv
  let fin := zigStep4Fn s0
  have hord0 : s0.vm ≤ s0.vp := by
    dsimp only [s0, zigStep4Init]
    exact Nat.le_trans horder hordervp
  obtain ⟨n, hrem, hvr, hvp, hvm, hof, hw⟩ := zigStep4Fn_summary s0 hord0
  have hfinrem : fin.removed = n := by
    dsimp only [fin]
    simpa [s0, zigStep4Init] using hrem
  have hfinvr : fin.vr = iv.vr / 10 ^ fin.removed := by
    dsimp only [fin]
    rw [hfinrem]
    simpa [s0, zigStep4Init] using hvr
  have hfinvm : fin.vm = iv.vm / 10 ^ fin.removed := by
    dsimp only [fin]
    rw [hfinrem]
    simpa [s0, zigStep4Init] using hvm
  have hvmvr : fin.vm ≤ fin.vr := by
    rw [hfinvm, hfinvr]
    exact Nat.div_le_div_right horder
  let m := zigStep4Mantissa iv.acceptBounds fin
  have hvm_le_m : fin.vm ≤ m := by
    dsimp only [m, zigStep4Mantissa]
    split <;> omega
  have hvr_le_m : fin.vr ≤ m := by
    dsimp only [m, zigStep4Mantissa]
    split <;> omega
  by_cases hlt : fin.vm < m
  · have hle1 : fin.vm + 1 ≤ m := by omega
    have hstep : (fin.vm + 1) * 10 ^ fin.removed ≤
        m * 10 ^ fin.removed :=
      Nat.mul_le_mul_right (10 ^ fin.removed) hle1
    have hdivlt : iv.vm < (fin.vm + 1) * 10 ^ fin.removed := by
      rw [hfinvm]
      have hpos : 0 < 10 ^ fin.removed := Nat.pow_pos (by decide : 0 < 10)
      have hmod : iv.vm % 10 ^ fin.removed < 10 ^ fin.removed :=
        Nat.mod_lt iv.vm hpos
      have hdecomp : (iv.vm / 10 ^ fin.removed) * 10 ^ fin.removed +
          iv.vm % 10 ^ fin.removed = iv.vm := by
        have h := Nat.div_add_mod iv.vm (10 ^ fin.removed)
        rw [Nat.mul_comm] at h
        exact h
      have hexp : (iv.vm / 10 ^ fin.removed + 1) * 10 ^ fin.removed =
          (iv.vm / 10 ^ fin.removed) * 10 ^ fin.removed + 10 ^ fin.removed := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hexp]
      omega
    change iv.vm ≤ m * 10 ^ fin.removed
    omega
  · have heq : fin.vm = m := Nat.le_antisymm hvm_le_m (by omega)
    have hvr_eq : fin.vr = fin.vm := by
      omega
    have hrup_false : zigStep4RoundUp iv.acceptBounds fin = false := by
      by_cases hrup : zigStep4RoundUp iv.acceptBounds fin = true
      · have hcontr : fin.vm = m := heq
        dsimp only [m, zigStep4Mantissa] at hcontr
        rw [if_pos hrup] at hcontr
        omega
      · cases hb : zigStep4RoundUp iv.acceptBounds fin with
        | false => rfl
        | true => exact absurd hb hrup
    have hflags := zigStep4RoundUp_false_at_eq iv.acceptBounds fin hrup_false hvr_eq
    have htie := hfinTie hflags.2
    rw [heq] at htie
    change iv.vm ≤ m * 10 ^ fin.removed
    exact Nat.le_of_eq htie

/-! ## Farey neighbor exclusion and interval-sharpness bridges -/

/-- Two Farey neighbours of order `N` (`p2*q1 = p1*q2 + 1`,
`q1 + q2 > N`) contain no fraction with denominator at most `N`
strictly between them. -/
theorem farey_no_fraction_between (p1 q1 p2 q2 p q N : Nat)
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq : 0 < q)
    (hqle : q ≤ N)
    (hdet : p2 * q1 = p1 * q2 + 1)
    (hNlt : N < q1 + q2)
    (hlo : p1 * q < p * q1)
    (hhi : p * q2 < p2 * q) : False := by
  let A := p * q1 - p1 * q
  let B := p2 * q - p * q2
  have hAeq : p1 * q + A = p * q1 :=
    Nat.add_sub_of_le (Nat.le_of_lt hlo)
  have hBeq : p * q2 + B = p2 * q :=
    Nat.add_sub_of_le (Nat.le_of_lt hhi)
  have hApos : 0 < A := by
    dsimp only [A]
    omega
  have hBpos : 0 < B := by
    dsimp only [B]
    omega
  have hT : q1 * (p2 * q) = q1 * (p * q2) + q1 * B := by
    rw [← Nat.mul_add, hBeq]
  have hV : q2 * (p * q1) = q2 * (p1 * q) + q2 * A := by
    rw [← Nat.mul_add, hAeq]
  have hmid : q1 * (p * q2) = q2 * (p * q1) := by ac_rfl
  have hdetq : q * (p2 * q1) = q * (p1 * q2) + q := by
    rw [hdet, Nat.mul_add, Nat.mul_one]
  have hL : q * (p2 * q1) = q1 * (p2 * q) := by ac_rfl
  have hR : q * (p1 * q2) = q2 * (p1 * q) := by ac_rfl
  rw [hL, hT, hmid, hV, hR] at hdetq
  have hqeq : q = q1 * B + q2 * A := by omega
  have hB1 : 1 ≤ B := by omega
  have hA1 : 1 ≤ A := by omega
  have hgeB : q1 ≤ q1 * B := by
    have := Nat.mul_le_mul_left q1 hB1
    simpa using this
  have hgeA : q2 ≤ q2 * A := by
    have := Nat.mul_le_mul_left q2 hA1
    simpa using this
  omega

private theorem nat_lt_div_succ_mul (n d : Nat) (hd : 0 < d) :
    n < (n / d + 1) * d := by
  have hm := Nat.mod_lt n hd
  have hdec := Nat.div_add_mod n d
  rw [Nat.mul_comm] at hdec
  have h1 : (n / d + 1) * d = (n / d) * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  omega

theorem nat_div_eq_of_cross_eq (a b c d : Nat) (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : a / b = c / d := by
  apply Nat.le_antisymm
  · rw [Nat.le_div_iff_mul_le hd]
    have hdiv := Nat.div_mul_le_self a b
    have hmul : (a / b) * d * b ≤ c * b := by
      calc (a / b) * d * b = ((a / b) * b) * d := by ac_rfl
        _ ≤ a * d := Nat.mul_le_mul_right d hdiv
        _ = c * b := h
    exact (Nat.mul_le_mul_right_iff hb).mp hmul
  · rw [Nat.le_div_iff_mul_le hb]
    have hdiv := Nat.div_mul_le_self c d
    have hmul : (c / d) * b * d ≤ a * d := by
      calc (c / d) * b * d = ((c / d) * d) * b := by ac_rfl
        _ ≤ c * b := Nat.mul_le_mul_right b hdiv
        _ = a * d := h.symm
    exact (Nat.mul_le_mul_right_iff hd).mp hmul

/-- If `p1/q1 ≤ lo ≤ hi < p2/q2` and the two outer fractions are Farey
neighbours of order `N`, then `floor(U*hi) ≤ floor(U*lo)` for every
`0 < U ≤ N`. -/
theorem farey_floor_hi_le_lo
    (loNum loDen hiNum hiDen p1 q1 p2 q2 N U : Nat)
    (hloDen : 0 < loDen) (hhiDen : 0 < hiDen)
    (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hq1N : q1 ≤ N) (hq2N : q2 ≤ N)
    (hdet : p2 * q1 = p1 * q2 + 1)
    (hNlt : N < q1 + q2)
    (hlo : p1 * loDen ≤ loNum * q1)
    (hhi : hiNum * q2 < p2 * hiDen)
    (hU : 0 < U) (hUN : U ≤ N) :
    (U * hiNum) / hiDen ≤ (U * loNum) / loDen := by
  apply Classical.byContradiction
  intro hnot
  have hlt : (U * loNum) / loDen < (U * hiNum) / hiDen :=
    Nat.lt_of_not_le hnot
  let F := (U * loNum) / loDen
  let k := F + 1
  have hkle : k ≤ (U * hiNum) / hiDen := by
    dsimp only [F, k]
    omega
  have hloNumLt : U * loNum < k * loDen := by
    dsimp only [k, F]
    exact nat_lt_div_succ_mul (U * loNum) loDen hloDen
  have hk_hi : k * hiDen ≤ U * hiNum := by
    have h := (Nat.le_div_iff_mul_le hhiDen).mp hkle
    simpa [Nat.mul_comm] using h
  have hlo_frac : p1 * U < k * q1 := by
    have h1 : (p1 * U) * loDen ≤ (U * loNum) * q1 := by
      have h := Nat.mul_le_mul_right U hlo
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have h2 : (U * loNum) * q1 < (k * q1) * loDen := by
      have h := Nat.mul_lt_mul_of_pos_right hloNumLt hq1
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have h3 : (p1 * U) * loDen < (k * q1) * loDen :=
      Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hhi_frac : k * q2 < p2 * U := by
    have h1 : (k * q2) * hiDen ≤ (U * hiNum) * q2 := by
      have h := Nat.mul_le_mul_right q2 hk_hi
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have h2 : (U * hiNum) * q2 < (p2 * U) * hiDen := by
      have h := Nat.mul_lt_mul_of_pos_right hhi hU
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have h3 : (k * q2) * hiDen < (p2 * U) * hiDen :=
      Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  exact farey_no_fraction_between p1 q1 p2 q2 k U N hq1 hq2 hU hUN hdet hNlt
    hlo_frac hhi_frac

/-! ## Step-3 trailing-flag lower endpoint bounds -/

theorem rawBounds_of_pos_vmTrailing_le
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let L := 4 * d.m2 - 1 - d.mmShift
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    iv.vmIsTrailingZeros = true →
      (L * 2 ^ e) / 10 ^ q ≤ iv.vm := by
  intro e q L iv
  intro hflag
  have h := zigStep3Pos_bounds_up inv pow hinv hinvUp d he2 he2le hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, _, _, hb⟩ := h
  rw [hvm]
  exact hb.1.1

theorem rawBounds_of_neg_vmTrailing_le
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (hpowUp : ∀ i : Nat, i < 5 → zigPow5PairUp i (pow i))
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let L := 4 * d.m2 - 1 - d.mmShift
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    iv.vmIsTrailingZeros = true →
      (L * 5 ^ n) / 10 ^ q ≤ iv.vm := by
  intro n q L iv hflag
  have hq1 : q ≤ 1 :=
    zigStep3Neg_vmIsTrailingZeros_q_le_one (zigRyu64BackendMk inv pow) d he2 hflag
  have hneg : d.e2 < 0 := by omega
  have hn : n ≤ 1076 := by omega
  have hqle : q ≤ n := zigNegStep3Q_le_self n hn
  have hilt : zigNegStep3I n < 326 := zigNegStep3I_lt_326 n hn
  have hnb : n ≤ 4 := zigNegStep3Q_le_one_imp_le_four n hn hq1
  let i := zigNegStep3I n
  have hi5 : i < 5 := by
    have hi : i = n - q := rfl
    omega
  have hpairUp : zigPow5PairUp i (pow i) := hpowUp i hi5
  have hbase := hpow i hilt
  have hpair : zigPow5PairApprox i (pow i) := ⟨hbase.1, Or.inl hpairUp⟩
  have hiq : i + q = n := by
    change n - q + q = n
    omega
  have hlepb : zigPow5Bits i ≤ q + 125 := by
    simpa using zigNegStep3_shifts_le n hn
  have hpj : zigPow5Bits i + zigNegStep3J n = q + 125 := by
    change zigPow5Bits i + (q + 125 - zigPow5Bits i) = q + 125
    exact Nat.add_sub_cancel' hlepb
  have hID : (5 ^ i * 2 ^ 125) * 10 ^ q =
      5 ^ n * 2 ^ zigPow5Bits i * 2 ^ (zigNegStep3J n : Nat) := by
    rw [ten_pow_eq_aux q]
    calc (5 ^ i * 2 ^ 125) * (2 ^ q * 5 ^ q)
        = (5 ^ i * 5 ^ q) * (2 ^ 125 * 2 ^ q) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 5 ^ (i + q) * 2 ^ (125 + q) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 5 ^ n * 2 ^ (zigPow5Bits i + zigNegStep3J n) := by
            rw [hiq]
            have hexp : 125 + q = zigPow5Bits i + zigNegStep3J n := by omega
            rw [hexp]
      _ = 5 ^ n * 2 ^ zigPow5Bits i * 2 ^ (zigNegStep3J n : Nat) := by
            rw [Nat.pow_add]
            simp only [Nat.mul_assoc]
  have hL_pos : 0 < L := by
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hL_lt : L < 2 ^ 55 := by
    have hle : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
    have hmul := Nat.mul_le_mul_left 4 hle
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    have h4le : 4 * d.m2 ≤ 2 ^ 55 - 4 := by rwa [hconst] at hmul
    have hLle : L ≤ 4 * d.m2 := by omega
    omega
  have hjb := zigNegStep3J_bounds n hn
  have hcomponents := zigStep3Finite_neg_components inv pow d he2 he2ge
  dsimp only at hcomponents
  have hvm_eq : iv.vm = zigMulShift64 L (pow i) (zigNegStep3J n : Int) := by
    dsimp only [iv, i]
    exact hcomponents.2.1
  have hvmb := zigMulShift64_exact_floor_sides L
    (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) (zigNegStep3J n) (5 ^ n) (10 ^ q)
    (pow i)
    hL_pos hL_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hR : zigMulShift64 L (pow i) (zigNegStep3J n : Int) =
      (L * zigPairValue (pow i)) / 2 ^ (zigNegStep3J n) := hvmb.1
  have hfloorle : (L * 5 ^ n) / 10 ^ q ≤
      (L * zigPairValue (pow i)) / 2 ^ (zigNegStep3J n) :=
    (hvmb.2.1 hpairUp).1
  calc (L * 5 ^ n) / 10 ^ q
      ≤ (L * zigPairValue (pow i)) / 2 ^ (zigNegStep3J n) := hfloorle
    _ = zigMulShift64 L (pow i) (zigNegStep3J n : Int) := hR.symm
    _ = iv.vm := hvm_eq.symm

end Zjson.Theory.ZigSubset.Encoder
