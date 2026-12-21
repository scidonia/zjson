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

end Zjson.Theory.ZigSubset.Encoder
