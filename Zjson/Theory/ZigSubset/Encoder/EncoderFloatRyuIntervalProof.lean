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
        ((U * P) / D - 1 ≤ R U ∧ R U ≤ (U * P) / D))) ∧
    iv.vr - iv.vm ≤ iv.vp - iv.vr + 2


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

private theorem div_add_eq_div_add (n h m : Nat) (hm : 0 < m) :
    (n + h) / m = n / m + h / m + (n % m + h % m) / m := by
  have hn := Nat.div_add_mod n m
  have hh := Nat.div_add_mod h m
  have hsum : n + h = m * (n / m + h / m) + (n % m + h % m) := by
    conv =>
      lhs
      rw [← hn, ← hh]
    rw [Nat.mul_add]
    omega
  rw [hsum, Nat.mul_add_div hm (n / m + h / m) (n % m + h % m)]

private theorem floor_equal_step_gap (a H m : Nat) (hm : 0 < m) :
    2 * ((a + H) / m) ≤ a / m + (a + 2 * H) / m + 1 := by
  have hmoda := Nat.mod_lt a hm
  have hmodH := Nat.mod_lt H hm
  have hc1 : (a % m + H % m) / m ≤ 1 := by
    have hlt : (a % m + H % m) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have h2 : (2 : Nat) * m = m + m := by rw [Nat.two_mul]
      rw [h2]
      omega
    omega
  have h1 : (a + H) / m = a / m + H / m + (a % m + H % m) / m :=
    div_add_eq_div_add a H m hm
  have h2 : (a + 2 * H) / m =
      (a + H) / m + H / m + ((a + H) % m + H % m) / m := by
    have h := div_add_eq_div_add (a + H) H m hm
    have hsum2 : a + H + H = a + 2 * H := by omega
    rw [hsum2] at h
    exact h
  rw [h2, h1]
  clear h1 h2
  have hc2 : 0 ≤ ((a + H) % m + H % m) / m := Nat.zero_le _
  omega

private theorem floor_step_half_gap (a H m : Nat) (hm : 0 < m) :
    2 * ((a + H) / m) ≤ a / m + (a + 3 * H) / m + 1 := by
  have hmoda := Nat.mod_lt a hm
  have hmodH := Nat.mod_lt H hm
  have hc1 : (a % m + H % m) / m ≤ 1 := by
    have hlt : (a % m + H % m) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have h2 : (2 : Nat) * m = m + m := by rw [Nat.two_mul]
      rw [h2]
      omega
    omega
  have h1 : (a + H) / m = a / m + H / m + (a % m + H % m) / m :=
    div_add_eq_div_add a H m hm
  have h2 : (a + 3 * H) / m =
      (a + H) / m + (2 * H) / m + ((a + H) % m + (2 * H) % m) / m := by
    have h := div_add_eq_div_add (a + H) (2 * H) m hm
    have hsum2 : a + H + 2 * H = a + 3 * H := by omega
    rw [hsum2] at h
    exact h
  have h2H : 2 * (H / m) ≤ (2 * H) / m := by
    have hh := div_add_eq_div_add H H m hm
    have hsumH : H + H = 2 * H := by omega
    rw [hsumH] at hh
    rw [hh]
    clear hh
    have hc2 : 0 ≤ (H % m + H % m) / m := Nat.zero_le _
    omega
  rw [h2, h1]
  clear h1 h2
  have hc2 : 0 ≤ ((a + H) % m + (2 * H) % m) / m := Nat.zero_le _
  omega

private theorem div_gap_of_two_mul_le {a b c : Nat} (hab : a ≤ b)
    (hbc : b ≤ c) (h : 2 * b ≤ a + c + 1) :
    b - a ≤ c - b + 1 := by
  omega

private theorem raw_gap_of_common_R (iv : ZigRyuInterval) (R : Nat → Nat)
    (L C U V M : Nat) (hvm : iv.vm = R L) (hvr : iv.vr = R C)
    (hCcases : C = L + 1 ∨ C = L + 2) (hU : U = C + 2)
    (hvp : iv.vp = R U ∨ iv.vp = R U - 1)
    (hV : 0 < V) (hM : 0 < M)
    (hR : ∀ m : Nat, R m = (m * V) / M) :
    iv.vr - iv.vm ≤ iv.vp - iv.vr + 2 := by
  have hLCle : L ≤ C := by omega
  have hCUle : C ≤ U := by omega
  have hmono : ∀ {a b : Nat}, a ≤ b → R a ≤ R b := by
    intro a b hab
    rw [hR a, hR b]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right V hab)
  have hRLRC : R L ≤ R C := hmono hLCle
  have hRCRU : R C ≤ R U := hmono hCUle
  have hgapAdd : 2 * R C ≤ R L + R U + 1 := by
    rcases hCcases with hC1 | hC2
    · have hCmul : C * V = L * V + V := by
        rw [hC1, Nat.add_mul, Nat.one_mul]
      have hUmul : U * V = L * V + 3 * V := by
        have hUL : U = L + 3 := by omega
        rw [hUL, Nat.add_mul]
      have h := floor_step_half_gap (L * V) V M hM
      have hCH : L * V + V = C * V := hCmul.symm
      rw [hCH] at h
      have hUH : L * V + 3 * V = U * V := hUmul.symm
      rw [hUH] at h
      simpa [hR L, hR C, hR U] using h
    · have hCmul : C * V = L * V + 2 * V := by
        rw [hC2, Nat.add_mul]
      have hUmul : U * V = L * V + 2 * (2 * V) := by
        have hUL : U = L + 4 := by omega
        have h4 : (4 : Nat) * V = 2 * (2 * V) := by
          rw [← Nat.mul_assoc]
        rw [hUL, Nat.add_mul, h4]
      have h := floor_equal_step_gap (L * V) (2 * V) M hM
      have hCH : L * V + 2 * V = C * V := hCmul.symm
      rw [hCH] at h
      have hUH : L * V + 2 * (2 * V) = U * V := hUmul.symm
      rw [hUH] at h
      simpa [hR L, hR C, hR U] using h
  have hgapSub : R C - R L ≤ R U - R C + 1 := by
    have h := div_gap_of_two_mul_le hRLRC hRCRU hgapAdd
    -- h uses R directly already (hgapAdd rewritten with hR? wait hgapAdd is in R C terms)
    exact h
  rcases hvp with hvpU | hvpU
  · rw [hvm, hvr, hvpU]
    omega
  · rw [hvm, hvr, hvpU]
    omega

theorem rawBounds_of_pos
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3RawBounds (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (2 ^ d.e2.toNat) (10 ^ zigPosStep3Q d.e2.toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  let q := zigPosStep3Q d.e2.toNat
  let j := zigPosStep3J d.e2.toNat
  let L := 4 * d.m2 - 1 - d.mmShift
  let C := 4 * d.m2
  let U := 4 * d.m2 + 2
  let V := zigPairValue (inv q)
  let M := 2 ^ j
  let R : Nat → Nat := fun m => (m * V) / M
  let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
  have h := zigStep3Pos_bounds_up inv pow hinv hinvUp d he2 he2le hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  have heNat : d.e2.toNat ≤ 969 := by
    have hcast : ((d.e2.toNat : Nat) : Int) = d.e2 := Int.toNat_of_nonneg he2
    omega
  have hq290 : q ≤ 290 := zigPosStep3Q_le_290 d.e2.toNat heNat
  have hVpos : 0 < V := by
    have hp := (hinv q hq290).1.1
    dsimp only [V]
    omega
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hCcases : C = L + 1 ∨ C = L + 2 := by
    rcases Nat.eq_zero_or_pos d.mmShift with h0 | hpos
    · left
      dsimp only [L, C]
      omega
    · have h1 : d.mmShift = 1 := by omega
      right
      dsimp only [L, C]
      omega
  have hUeq : U = C + 2 := by
    dsimp only [C, U]
  have hvmR : iv.vm = R L := by
    simpa only [iv, R, L, V, M, q, j] using hvm
  have hvrR : iv.vr = R C := by
    simpa only [iv, R, C, V, M, q, j] using hvr
  have hvpEq : iv.vp = R U ∨ iv.vp = R U - 1 := by
    rcases hvp with h | ⟨h, _⟩
    · exact Or.inl (by simpa only [iv, R, U, V, M, q, j] using h)
    · exact Or.inr (by simpa only [iv, R, U, V, M, q, j] using h)
  have hvpOut : iv.vp = R U ∨
      (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 2 ^ d.e2.toNat) := by
    rcases hvp with h | ⟨h, hd⟩
    · exact Or.inl (by simpa only [iv, R, U, V, M, q, j] using h)
    · have hd' : 10 ^ q ∣ U * 2 ^ d.e2.toNat := by
        simpa only [U, q] using hd
      exact Or.inr ⟨by simpa only [iv, R, U, V, M, q, j] using h, hd'⟩
  refine ⟨R, hvmR, hvrR, hvpOut, ?_, ?_⟩
  · exact Or.inl (by simpa only [R, L, C, U, V, M, q, j] using hb)
  · exact raw_gap_of_common_R iv R L C U V M hvmR hvrR hCcases hUeq hvpEq
      hVpos hMpos (fun m => rfl)

theorem rawBounds_of_neg
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (hpowUp : ∀ i : Nat, i < 5 → zigPow5PairUp i (pow i))
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3RawBounds (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (5 ^ (-d.e2).toNat) (10 ^ zigNegStep3Q (-d.e2).toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  let n := (-d.e2).toNat
  let i := zigNegStep3I n
  let q := zigNegStep3Q n
  let j := zigNegStep3J n
  let L := 4 * d.m2 - 1 - d.mmShift
  let C := 4 * d.m2
  let U := 4 * d.m2 + 2
  let V := zigPairValue (pow i)
  let M := 2 ^ j
  let R : Nat → Nat := fun m => (m * V) / M
  let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
  have h := zigStep3Neg_bounds inv pow hpow d he2 he2ge hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  have hn : n ≤ 1076 := by
    have hcast : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hilt : i < 326 := zigNegStep3I_lt_326 n hn
  have hVpos : 0 < V := by
    have hp := (hpow i hilt).1.1
    dsimp only [V]
    omega
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hCcases : C = L + 1 ∨ C = L + 2 := by
    rcases Nat.eq_zero_or_pos d.mmShift with h0 | hpos
    · left
      dsimp only [L, C]
      omega
    · have h1 : d.mmShift = 1 := by omega
      right
      dsimp only [L, C]
      omega
  have hUeq : U = C + 2 := by
    dsimp only [C, U]
  have hvmR : iv.vm = R L := by
    simpa only [iv, R, L, V, M, i, n, j] using hvm
  have hvrR : iv.vr = R C := by
    simpa only [iv, R, C, V, M, i, n, j] using hvr
  have hvpEq : iv.vp = R U ∨ iv.vp = R U - 1 := by
    rcases hvp with h | ⟨h, _⟩
    · exact Or.inl (by simpa only [iv, R, U, V, M, i, n, j] using h)
    · exact Or.inr (by simpa only [iv, R, U, V, M, i, n, j] using h)
  have hvpOut : iv.vp = R U ∨
      (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 5 ^ n) := by
    rcases hvp with h | ⟨h, hd⟩
    · exact Or.inl (by simpa only [iv, R, U, V, M, i, n, j] using h)
    · have hd' : 10 ^ q ∣ U * 5 ^ n := by
        simpa only [U, q] using hd
      exact Or.inr ⟨by simpa only [iv, R, U, V, M, i, n, j] using h, hd'⟩
  refine ⟨R, hvmR, hvrR, hvpOut, ?_, ?_⟩
  · rcases hb with hup | hdown
    · exact Or.inl (by simpa only [R, L, C, U, V, M, q, i, n, j] using hup)
    · exact Or.inr (by simpa only [R, L, C, U, V, M, q, i, n, j] using hdown)
  · exact raw_gap_of_common_R iv R L C U V M hvmR hvrR hCcases hUeq hvpEq
      hVpos hMpos (fun m => rfl)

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

/-! ## Exact Step-3 floor grid and Step-4 tie wiring -/

/-- The exact-floor endpoint gap for the source interval coefficients:
with `C = 4*m2`, `L = C - 1 - mm`, `U = C + 2`, the two consecutive floor
steps from `L` to `C` and from `C` to `U` satisfy
`2 * floor(C*P/D) ≤ floor(L*P/D) + floor(U*P/D) + 1`. -/
theorem zigStep3_exact_floor_gap
    (m2 mm P D : Nat) (hm2pos : 0 < m2) (hmm : mm ≤ 1) (hD : 0 < D) :
    2 * ((4 * m2 * P) / D) ≤
      ((4 * m2 - 1 - mm) * P) / D +
        ((4 * m2 + 2) * P) / D + 1 := by
  have hmm01 : mm = 0 ∨ mm = 1 := by omega
  rcases hmm01 with rfl | rfl
  · have hsub : 4 * m2 - 1 + 1 = 4 * m2 := by omega
    have hsub3 : 4 * m2 - 1 + 3 = 4 * m2 + 2 := by omega
    have h := floor_step_half_gap ((4 * m2 - 1) * P) P D hD
    have hC : (4 * m2 - 1) * P + P = (4 * m2) * P := by
      calc
        (4 * m2 - 1) * P + P = (4 * m2 - 1) * P + 1 * P := by
          rw [Nat.one_mul]
        _ = ((4 * m2 - 1) + 1) * P := by rw [Nat.add_mul]
        _ = (4 * m2) * P := by rw [hsub]
    have hU : (4 * m2 - 1) * P + 3 * P = (4 * m2 + 2) * P := by
      rw [← Nat.add_mul, hsub3]
    rw [hC, hU] at h
    simpa using h
  · have hsub : 4 * m2 - 1 - 1 = 4 * m2 - 2 := by omega
    have hsub2 : 4 * m2 - 2 + 2 = 4 * m2 := by omega
    have hsub4 : 4 * m2 - 2 + 4 = 4 * m2 + 2 := by omega
    have h := floor_equal_step_gap ((4 * m2 - 2) * P) (2 * P) D hD
    have hC : (4 * m2 - 2) * P + 2 * P = (4 * m2) * P := by
      rw [← Nat.add_mul, hsub2]
    have h2P : 2 * (2 * P) = 4 * P := by
      rw [← Nat.mul_assoc]
    have hU : (4 * m2 - 2) * P + 2 * (2 * P) = (4 * m2 + 2) * P := by
      rw [h2P, ← Nat.add_mul, hsub4]
    rw [hC, hU] at h
    simpa [hsub] using h

/-- A shortest loop with at least one step exits with `vp > vm`. -/
theorem zigShortestLoop_vp_gt_vm {s t : ZigStep4State}
    (h : ZigShortestLoop s t) (hne : s ≠ t) : t.vp > t.vm := by
  refine ZigShortestLoop.rec
    (motive := fun s t _ => s ≠ t → t.vp > t.vm) ?_ ?_ h hne
  · intro s hstop hne
    exact absurd rfl hne
  · intro s u hcond hloop ih hne
    by_cases heq : zigStep4Step s = u
    · subst heq
      simpa [zigStep4Step, zigStep4Cond] using hcond
    · exact ih heq

/-- If the trailing loop of Step 4 is invoked, it preserves a true
`vmIsTrailingZeros` flag. -/
theorem zigTrailingLoopFn_vmIsTrailingZeros_preserved (s : ZigStep4State)
    (hflag : s.vmIsTrailingZeros = true) :
    (zigTrailingLoopFn s).vmIsTrailingZeros = true := by
  by_cases h0 : s.vm = 0
  · have hdef : zigTrailingLoopFn s = s := by
      conv => lhs; rw [zigTrailingLoopFn]
      rw [if_pos h0]
    rwa [hdef]
  · have hpos : 0 < s.vm := Nat.pos_of_ne_zero h0
    obtain ⟨n, _, _, _, _, hvmT, _⟩ :=
      zigTrailingLoop_step_digits (zigTrailingLoopFn_run hpos)
    rw [hvmT]
    exact hflag

/-- An all-equal final Step-4 state can only arise from the trailing loop, so
its `vmIsTrailingZeros` flag is true. -/
theorem zigStep4_all_equal_imp_vmIsTrailingZeros (iv : ZigRyuInterval)
    (hBA : iv.vm < iv.vr) :
    let fin := zigStep4Fn (zigStep4Init iv)
    fin.vm = fin.vr → fin.vr = fin.vp → fin.vmIsTrailingZeros = true := by
  intro fin hvmvr hvrvp
  let s0 := zigStep4Init iv
  let t := zigShortestLoopFn s0
  have hfinDef : zigStep4Fn s0 =
      if t.vmIsTrailingZeros then zigTrailingLoopFn t else t := rfl
  by_cases ht : t.vmIsTrailingZeros = true
  · have hfinTrail : fin = zigTrailingLoopFn t := by
      dsimp only [fin]
      rw [hfinDef, if_pos ht]
    rw [hfinTrail]
    exact zigTrailingLoopFn_vmIsTrailingZeros_preserved t ht
  · have hfinT : fin = t := by
      dsimp only [fin]
      rw [hfinDef, if_neg ht]
    have htvmvr : t.vm = t.vr := by rw [← hfinT]; exact hvmvr
    have htvrvp : t.vr = t.vp := by rw [← hfinT]; exact hvrvp
    have hrun := zigShortestLoop_step_digits (zigShortestLoopFn_run s0)
    obtain ⟨n1, hvr1, hvp1, hvm1, hrem1, _⟩ := hrun
    by_cases hn0 : n1 = 0
    · have hvm1' : t.vm = iv.vm := by
        dsimp only [t]
        rw [hvm1, hn0]
        simp [s0, zigStep4Init]
      have hvr1' : t.vr = iv.vr := by
        dsimp only [t]
        rw [hvr1, hn0]
        simp [s0, zigStep4Init]
      omega
    · have hne : s0 ≠ t := by
        intro heq
        have hremt : t.removed = n1 := by
          have h := hrem1
          dsimp only [t]
          simpa [s0, zigStep4Init] using h
        rw [← heq] at hremt
        simp [s0, zigStep4Init] at hremt
        omega
      have hgt : t.vp > t.vm :=
        zigShortestLoop_vp_gt_vm (zigShortestLoopFn_run s0) hne
      omega

/-- A true `vmIsTrailingZeros` flag in Step 3 forces `acceptBounds = true`. -/
theorem zigStep3_vmIsTrailingZeros_accept (t : ZigRyu64Backend) (d : ZigDecodedF64)
    (h : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    d.acceptBounds = true := by
  unfold zigStep3Finite at h
  split at h
  · dsimp only at h
    by_cases hb : decide (zigLog10Pow2 d.e2.toNat -
        (if 3 < d.e2 then 1 else 0) ≤ t.bound1) = true
    · rw [if_pos hb] at h
      by_cases hc : (decide (4 * d.m2 % 5 ≠ 0) && d.acceptBounds) = true
      · rw [if_pos hc] at h
        exact (Bool.and_eq_true _ _).mp hc |>.2
      · rw [if_neg hc] at h
        simp at h
    · rw [if_neg hb] at h
      simp at h
  · dsimp only at h
    by_cases hq : decide (zigLog10Pow5 (-d.e2).toNat -
        (if 1 < -d.e2 then 1 else 0) ≤ 1) = true
    · rw [if_pos hq] at h
      by_cases ha : d.acceptBounds = true
      · exact ha
      · rw [if_neg ha] at h
        simp at h
    · rw [if_neg hq] at h
      simp at h

/-- In the positive branch, an accepted upper bound takes the unadjusted
`mulShift64` value. -/
theorem zigStep3Finite_pos_vp_eq_of_accept
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hacc : d.acceptBounds = true) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    (zigStep3Finite (zigRyu64BackendMk inv pow) d).vp =
      zigMulShift64 (4 * d.m2 + 2) (inv q) (j : Int) := by
  intro e q j
  have heInt : (e : Int) = d.e2 := Int.toNat_of_nonneg he2
  have hqDef : q = zigLog10Pow2 e - (if 3 < d.e2 then 1 else 0) := by
    show zigPosStep3Q e = _
    unfold zigPosStep3Q
    congr 1
    have hiff : 3 < d.e2 ↔ 3 < e := by omega
    by_cases h : 3 < d.e2
    · have h' : 3 < e := hiff.mp h
      simp [h, h']
    · have h' : ¬ 3 < e := fun hh => h (hiff.mpr hh)
      simp [h, h']
  have heNat : e ≤ 969 := by omega
  have hJ := zigPosStep3J_int_eq e heNat
  rw [heInt] at hJ
  have hJ3 : ((j : Nat) : Int) =
      -d.e2 + (q : Int) +
        (((125 : Nat) : Int) + (zigPow5Bits q : Int) - 1) := by
    change ((zigPosStep3J e : Nat) : Int) =
      -d.e2 + (zigPosStep3Q e : Int) +
        ((125 : Int) + (zigPow5Bits (zigPosStep3Q e) : Int) - 1)
    exact hJ
  have hqrew : zigLog10Pow2 d.e2.toNat -
      (if 3 < d.e2 then 1 else 0) = q := hqDef.symm
  unfold zigStep3Finite
  rw [if_pos he2]
  dsimp only
  rw [hqrew]
  rw [show (zigRyu64BackendMk inv pow).pow5InvBitCount = 125 from rfl]
  rw [← hJ3]
  by_cases h1 : decide (q ≤ (zigRyu64BackendMk inv pow).bound1) = true
  · rw [if_pos h1]
    by_cases h2 : (decide (4 * d.m2 % 5 ≠ 0) && !d.acceptBounds) = true
    · simp [hacc] at h2
    · rw [if_neg h2]
      rfl
  · rw [if_neg h1]
    rfl

/-- In the negative branch, an accepted upper bound takes the unadjusted
`mulShift64` value. -/
theorem zigStep3Finite_neg_vp_eq_of_accept
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hacc : d.acceptBounds = true) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    (zigStep3Finite (zigRyu64BackendMk inv pow) d).vp =
      zigMulShift64 (4 * d.m2 + 2) (pow i) (j : Int) := by
  intro n q i j
  have hneg : d.e2 < 0 := by omega
  have heInt : (n : Int) = -d.e2 := Int.toNat_of_nonneg (by omega)
  have hn : n ≤ 1076 := by omega
  have hqDef : q = zigLog10Pow5 n - (if 1 < -d.e2 then 1 else 0) := by
    show zigNegStep3Q n = _
    unfold zigNegStep3Q
    congr 1
    have hiff : 1 < -d.e2 ↔ 1 < n := by omega
    by_cases h : 1 < -d.e2
    · have h' : 1 < n := hiff.mp h
      simp [h, h']
    · have h' : ¬ 1 < n := fun hh => h (hiff.mpr hh)
      simp [h, h']
  have hiDef : i = n - (zigLog10Pow5 n - (if 1 < -d.e2 then 1 else 0)) := by
    show n - q = _
    rw [hqDef]
  have hJ := zigNegStep3J_int_eq n hn
  have hJ' : ((j : Nat) : Int) =
      (q : Int) - ((zigPow5Bits i : Int) - ((125 : Nat) : Int)) := by
    change ((zigNegStep3J n : Nat) : Int) =
      (zigNegStep3Q n : Int) -
        ((zigPow5Bits (zigNegStep3I n) : Int) - 125)
    simpa using hJ
  have hqrew : zigLog10Pow5 (-d.e2).toNat -
      (if 1 < -d.e2 then 1 else 0) = q := hqDef.symm
  have hirew : (-d.e2).toNat - q = i := rfl
  unfold zigStep3Finite
  rw [if_neg he2]
  dsimp only
  rw [hqrew, hirew]
  rw [show (zigRyu64BackendMk inv pow).pow5BitCount = 125 from rfl]
  rw [← hJ']
  by_cases h1 : decide (q ≤ 1) = true
  · rw [if_pos h1]
    by_cases h2 : (!d.acceptBounds) = true
    · simp [hacc] at h2
    · rw [if_neg h2]
      rfl
  · rw [if_neg h1]
    rfl

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := Nat.lt_of_not_le hnot
  have := Nat.mul_lt_mul_of_pos_right hlt hc
  omega

/-- The upper-tie boundary configuration contradicts the exact floor gap. -/
private theorem zigStep4_upper_tie_boundary_impossible
    (m2 mm P D L C U W b : Nat)
    (hm2pos : 0 < m2) (hmm : mm ≤ 1) (hD : 0 < D)
    (hL : L = 4 * m2 - 1 - mm) (hC : C = 4 * m2)
    (hU : U = 4 * m2 + 2)
    (hWeven : W = W / 2 + W / 2) (hWpos : 0 < W)
    (hA : (L * P) / D + 1 = b * W)
    (hB : (C * P) / D = b * W + W / 2)
    (hQ : (U * P) / D = b * W + W)
    (hDvd : D ∣ U * P) : False := by
  let Q := (U * P) / D
  have hQeq : Q = b * W + W := hQ
  have hQpow : Q * D = U * P := by
    dsimp only [Q]
    exact Nat.div_mul_cancel hDvd
  have hUL : U = L + (3 + mm) := by
    have hm2ge : 1 ≤ m2 := hm2pos
    have h4ge : 4 * 1 ≤ 4 * m2 := Nat.mul_le_mul_left 4 hm2ge
    omega
  have hk4 : 3 + mm ≤ 4 := by omega
  have hBD : (b * W + W / 2) * D ≤ C * P := by
    have h := Nat.div_mul_le_self (C * P) D
    rw [hB] at h
    exact h
  have hCplus : C * P + 2 * P = U * P := by
    have hC2 : C + 2 = U := by omega
    rw [← hC2, Nat.add_mul]
  have hBDplus : (b * W + W / 2) * D + 2 * P ≤ (b * W + W) * D := by
    calc
      (b * W + W / 2) * D + 2 * P ≤ C * P + 2 * P :=
        Nat.add_le_add_right hBD _
      _ = U * P := hCplus
      _ = Q * D := hQpow.symm
      _ = (b * W + W) * D := by rw [hQeq, Nat.add_mul]
  let X := (W / 2) * D
  have hsum : (b * W) * D + X + 2 * P ≤ (b * W) * D + W * D := by
    have hl : (b * W + W / 2) * D + 2 * P = (b * W) * D + X + 2 * P := by
      rw [Nat.add_mul]
    have hr : (b * W + W) * D = (b * W) * D + W * D := by
      rw [Nat.add_mul]
    rw [hl, hr] at hBDplus
    exact hBDplus
  have hX2P : X + 2 * P ≤ W * D := by
    have hsum' : (b * W) * D + (X + 2 * P) ≤
        (b * W) * D + W * D := by
      simpa [Nat.add_assoc] using hsum
    exact Nat.add_le_add_iff_left.mp hsum'
  have hWD : W * D = X + X := by
    calc
      W * D = (W / 2 + W / 2) * D := congrArg (fun x => x * D) hWeven
      _ = (W / 2) * D + (W / 2) * D := Nat.add_mul _ _ _
      _ = X + X := rfl
  have h2P : 2 * P ≤ X := by
    have h := hX2P
    rw [hWD] at h
    exact Nat.add_le_add_iff_left.mp h
  have hkP : (3 + mm) * P ≤ W * D := by
    have h4P : 4 * P = 2 * P + 2 * P := by
      rw [show (4 : Nat) = 2 + 2 by decide, Nat.add_mul]
    have h4le : 4 * P ≤ W * D := by
      rw [h4P, hWD]
      exact Nat.add_le_add h2P h2P
    exact Nat.le_trans (Nat.mul_le_mul_right P hk4) h4le
  have hLP : L * P + (3 + mm) * P = Q * D := by
    rw [← Nat.add_mul, ← hUL, hQpow]
  have hWQ : W ≤ Q := by
    rw [hQeq]
    exact Nat.le_add_left W (b * W)
  have hleLP : (Q - W) * D ≤ L * P := by
    have hle1 : (Q - W) * D + (3 + mm) * P ≤
        L * P + (3 + mm) * P := by
      calc
        (Q - W) * D + (3 + mm) * P ≤ (Q - W) * D + W * D :=
          Nat.add_le_add_left hkP _
        _ = Q * D := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hWQ]
        _ = L * P + (3 + mm) * P := hLP.symm
    have hcomm : (3 + mm) * P + (Q - W) * D ≤
        (3 + mm) * P + L * P := by
      simpa [Nat.add_comm] using hle1
    exact Nat.add_le_add_iff_left.mp hcomm
  have hAle : Q - W ≤ (L * P) / D :=
    (Nat.le_div_iff_mul_le hD).mpr hleLP
  have hQsub : Q - W = b * W := by omega
  rw [hQsub] at hAle
  omega

/-- If `W = 10 * W10` and `l = (B / W10) % 10`, then `l` is the digit
of `B % W` at scale `W10`. -/
private theorem last_digit_eq_rem_div
    (B b W W10 l : Nat) (hW : W = 10 * W10) (hW10 : 0 < W10)
    (hB : B = b * W + B % W)
    (hl : l = (B / W10) % 10) :
    l = (B % W) / W10 := by
  let r := B % W
  have hWpos : 0 < W := by omega
  have hB' : B = b * W + r := hB
  have hBW : B = W10 * (b * 10) + r := by
    rw [hB']
    have hmul : b * W = W10 * (b * 10) := by
      rw [hW]
      ac_rfl
    rw [hmul]
  have hdiv : B / W10 = b * 10 + r / W10 := by
    rw [hBW, Nat.mul_add_div hW10]
  have hmodlt : r < W := Nat.mod_lt B hWpos
  have hlt : r / W10 < 10 := by
    rw [Nat.div_lt_iff_lt_mul hW10]
    omega
  change l = r / W10
  rw [hl, hdiv]
  rw [Nat.mul_comm b 10, Nat.add_comm (10 * b), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]

/-- In a final all-equal Step-4 state, the round-up decision is false: the
last removed digit is at most four and both the tie flag and trailing flag
prevent the `vr = vm` branch. -/
private theorem zigStep4_all_equal_roundUp_false
    (iv : ZigRyuInterval) (fin : ZigStep4State) (m2 mm P D L C U : Nat)
    (hL : L = 4 * m2 - 1 - mm) (hC : C = 4 * m2)
    (hU : U = 4 * m2 + 2)
    (hm2pos : 0 < m2) (hmm : mm ≤ 1) (hD : 0 < D)
    (hA : iv.vm = (L * P) / D) (hB : iv.vr = (C * P) / D)
    (hQ : iv.vp = (U * P) / D)
    (hfin_vm : fin.vm = iv.vm / 10 ^ fin.removed)
    (hfin_vr : fin.vr = iv.vr / 10 ^ fin.removed)
    (hfin_vp : fin.vp = iv.vp / 10 ^ fin.removed)
    (heqvm : fin.vm = fin.vr) (heqvp : fin.vr = fin.vp)
    (hvmTie : fin.vmIsTrailingZeros = true →
      iv.vm = fin.vm * 10 ^ fin.removed)
    (hvmT : fin.vmIsTrailingZeros = true)
    (hacc : iv.acceptBounds = true)
    (hDvd : D ∣ L * P)
    (hn : fin.removed ≠ 0)
    (hlast : fin.lastRemovedDigit =
      (iv.vr / 10 ^ (fin.removed - 1)) % 10) :
    zigStep4RoundUp iv.acceptBounds fin = false := by
  let n := fin.removed
  let W := 10 ^ n
  let W10 := 10 ^ (n - 1)
  have hWpos : 0 < W := Nat.pow_pos (by decide : 0 < 10)
  have hW10pos : 0 < W10 := Nat.pow_pos (by decide : 0 < 10)
  have hW : W = 10 * W10 := by
    dsimp only [W, W10, n]
    conv => lhs; rw [show fin.removed = (fin.removed - 1) + 1 by omega]
    rw [Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hfin_vm' : fin.vm = iv.vm / W := hfin_vm
  have hfin_vr' : fin.vr = iv.vr / W := hfin_vr
  have hfin_vp' : fin.vp = iv.vp / W := hfin_vp
  have hivvm : iv.vm = fin.vm * W := hvmTie hvmT
  have hra_eq : iv.vm % W = 0 := by
    rw [hivvm]
    let rem := (fin.vm * W) % W
    have hdivmod := Nat.div_add_mod (fin.vm * W) W
    have hdiv : (fin.vm * W) / W = fin.vm := by
      rw [Nat.mul_comm fin.vm W]
      exact Nat.mul_div_cancel_left fin.vm hWpos
    rw [hdiv] at hdivmod
    have h' : fin.vm * W + rem = fin.vm * W + 0 := by
      rw [Nat.add_zero]
      calc
        fin.vm * W + rem = W * fin.vm + rem := by rw [Nat.mul_comm fin.vm W]
        _ = fin.vm * W := hdivmod
    exact Nat.add_left_cancel h'
  have hAval : (L * P) / D = fin.vm * W := by
    rw [← hA, hivvm]
  have hLP : L * P = (fin.vm * W) * D := by
    have h := Nat.div_mul_cancel hDvd
    rw [← hA, hivvm] at h
    exact h.symm
  have hCL : C = L + (1 + mm) := by
    have hm2ge : 1 ≤ m2 := hm2pos
    have h4ge : 4 * 1 ≤ 4 * m2 := Nat.mul_le_mul_left 4 hm2ge
    omega
  have hUL : U = L + (3 + mm) := by
    have hm2ge : 1 ≤ m2 := hm2pos
    have h4ge : 4 * 1 ≤ 4 * m2 := Nat.mul_le_mul_left 4 hm2ge
    omega
  let k := 1 + mm
  have hk2 : k ≤ 2 := by omega
  have hCk : C = L + k := hCL
  have hUk : U = L + (k + 2) := by
    have : k + 2 = 3 + mm := by omega
    rw [this]
    exact hUL
  let q0 := (k * P) / D
  have hBcalc : iv.vr = fin.vm * W + q0 := by
    rw [hB]
    have hCmul : C * P = D * (fin.vm * W) + k * P := by
      rw [hCk, Nat.add_mul, hLP, Nat.mul_comm (fin.vm * W) D]
    rw [hCmul, Nat.mul_add_div hD]
  have hb_eq : fin.vr = fin.vm + q0 / W := by
    rw [hfin_vr', hBcalc]
    have hcomm : fin.vm * W + q0 = W * fin.vm + q0 := by
      rw [Nat.mul_comm]
    rw [hcomm, Nat.mul_add_div hWpos]
  have hq0W0 : q0 / W = 0 := by
    omega
  have hq0lt : q0 < W := by
    apply Classical.byContradiction
    intro hnot
    have hWle : W ≤ q0 := Nat.le_of_not_lt hnot
    have hpos : 1 ≤ q0 / W := by
      rw [Nat.le_div_iff_mul_le hWpos]
      simpa using hWle
    omega
  have hrb : iv.vr % W = q0 := by
    rw [hBcalc, Nat.add_comm (fin.vm * W) q0, Nat.mul_comm fin.vm W,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0lt]
  let q2 := ((k + 2) * P) / D
  have hVcalc : iv.vp = fin.vm * W + q2 := by
    rw [hQ]
    have hUmul : (U * P) = D * (fin.vm * W) + (k + 2) * P := by
      rw [hUk, Nat.add_mul, hLP, Nat.mul_comm (fin.vm * W) D]
    rw [hUmul, Nat.mul_add_div hD]
  have hVdecomp : iv.vp = fin.vp * W + iv.vp % W := by
    have h := Nat.div_add_mod iv.vp W
    rw [← hfin_vp'] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  have hq2eq : q2 = iv.vp % W := by
    have h2 : iv.vp = fin.vm * W + iv.vp % W := by
      have h := hVdecomp
      rw [← heqvp, ← heqvm] at h
      exact h
    have heq : fin.vm * W + q2 = fin.vm * W + iv.vp % W := by
      rw [← hVcalc]
      exact h2
    exact Nat.add_left_cancel heq
  have hq2lt : q2 < W := by
    rw [hq2eq]
    exact Nat.mod_lt _ hWpos
  have hUP : (k + 2) * P < W * D := by
    have h := hq2lt
    dsimp only [q2] at h
    exact (Nat.div_lt_iff_lt_mul hD).mp h
  have hW10half : W / 2 = 5 * W10 := by
    have hW2 : W = 2 * (5 * W10) := by
      rw [hW]
      omega
    rw [hW2]
    exact Nat.mul_div_cancel_left (5 * W10) (by decide : 0 < 2)
  have hq0half : q0 < W / 2 := by
    rw [show q0 = (k * P) / D from rfl]
    rw [Nat.div_lt_iff_lt_mul hD]
    have hWeven : W = W / 2 + W / 2 := by
      have hW2 : W = 2 * (5 * W10) := by rw [hW]; omega
      have hhalf : W / 2 = 5 * W10 := by
        rw [hW2]
        exact Nat.mul_div_cancel_left (5 * W10) (by decide : 0 < 2)
      omega
    have hWD2 : W * D = (W / 2) * D + (W / 2) * D := by
      calc
        W * D = (W / 2 + W / 2) * D := congrArg (fun x => x * D) hWeven
        _ = (W / 2) * D + (W / 2) * D := Nat.add_mul _ _ _
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with hk1 | hk2
    · rw [hk1]
      have h3 : 3 * P < W * D := by simpa [hk1] using hUP
      rw [hWD2] at h3
      omega
    · rw [hk2]
      have h4 : 4 * P < W * D := by simpa [hk2, Nat.add_assoc] using hUP
      rw [hWD2] at h4
      omega
  have hl_le4 : fin.lastRemovedDigit ≤ 4 := by
    have hlval : fin.lastRemovedDigit = (iv.vr % W) / W10 := by
      have hBmod : iv.vr = fin.vr * W + iv.vr % W := by
        have h := Nat.div_add_mod iv.vr W
        rw [← hfin_vr'] at h
        rw [Nat.mul_comm] at h
        exact h.symm
      exact last_digit_eq_rem_div iv.vr fin.vr W W10 fin.lastRemovedDigit
        hW hW10pos hBmod (by simpa [W, W10, n] using hlast)
    rw [hlval, hrb]
    have hlt5 : q0 / W10 < 5 := by
      rw [Nat.div_lt_iff_lt_mul hW10pos]
      rw [← hW10half]
      exact hq0half
    omega
  have h1 : (decide (fin.vr = fin.vm) &&
      (!iv.acceptBounds || !fin.vmIsTrailingZeros)) = false := by
    have hvr : fin.vr = fin.vm := heqvm.symm
    simp [hvr, hacc, hvmT]
  have h2 : decide (5 ≤ zigStep4TieLast fin) = false := by
    have htie : zigStep4TieLast fin ≤ 4 := by
      unfold zigStep4TieLast
      split <;> omega
    apply decide_eq_false
    omega
  unfold zigStep4RoundUp
  rw [h1, h2]
  rfl

/-- If Step 4 rounds up, the final `vr` is strictly below the final `vp`.
This is the source-side upper-tie exclusion: the only configuration where an
up-round could meet the upper endpoint is reduced by the gap field to an
impossible exact-floor boundary, and the all-equal case stays below five. -/
theorem zigStep4_roundUp_true_vr_lt_vp
    (iv : ZigRyuInterval) (fin : ZigStep4State)
    (m2 mm P D L C U : Nat)
    (hL : L = 4 * m2 - 1 - mm) (hC : C = 4 * m2)
    (hU : U = 4 * m2 + 2)
    (hm2pos : 0 < m2) (hmm : mm ≤ 1) (hD : 0 < D) (hPD : D ≤ P)
    (hA : iv.vm = (L * P) / D) (hB : iv.vr = (C * P) / D)
    (hQcases : iv.vp = (U * P) / D ∨
      (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P))
    (hgap : iv.vr - iv.vm ≤ iv.vp - iv.vr + 2)
    (horder : iv.vm ≤ iv.vr ∧ iv.vr ≤ iv.vp)
    (hfin_vm : fin.vm = iv.vm / 10 ^ fin.removed)
    (hfin_vr : fin.vr = iv.vr / 10 ^ fin.removed)
    (hfin_vp : fin.vp = iv.vp / 10 ^ fin.removed)
    (hfin_order : fin.vm ≤ fin.vr ∧ fin.vr ≤ fin.vp)
    (hvmTie : fin.vmIsTrailingZeros = true →
      iv.vm = fin.vm * 10 ^ fin.removed)
    (hlast0 : fin.removed = 0 → fin.lastRemovedDigit = 0)
    (hlast : fin.removed ≠ 0 → fin.lastRemovedDigit =
      (iv.vr / 10 ^ (fin.removed - 1)) % 10)
    (hvmDvd : fin.vmIsTrailingZeros = true → D ∣ L * P)
    (hvmAcc : fin.vmIsTrailingZeros = true → iv.acceptBounds = true)
    (hAccVp : iv.acceptBounds = true → iv.vp = (U * P) / D)
    (hallTrail : fin.vm = fin.vr → fin.vr = fin.vp →
      fin.vmIsTrailingZeros = true) :
    zigStep4RoundUp iv.acceptBounds fin = true → fin.vr < fin.vp := by
  intro hru
  apply Classical.byContradiction
  intro hnot
  have hvp_le_vr : fin.vp ≤ fin.vr := Nat.le_of_not_lt hnot
  have hbc : fin.vr = fin.vp := by
    have := hfin_order.2
    omega
  have hCgeL : L + 1 ≤ C := by omega
  have hBA : iv.vm < iv.vr := by
    have h := mul_div_gap_one (X := L) (Y := C) (P := P) (D := D)
      hD hPD hCgeL
    rw [← hA, ← hB] at h
    omega
  have hgfloor : 2 * iv.vr ≤ iv.vm + (U * P) / D + 1 := by
    have h := zigStep3_exact_floor_gap m2 mm P D hm2pos hmm hD
    have h4ge : 1 + mm ≤ 4 * m2 := by
      have hm2ge : 1 ≤ m2 := hm2pos
      have h4 : 4 * 1 ≤ 4 * m2 := Nat.mul_le_mul_left 4 hm2ge
      omega
    have hL' : 4 * m2 - 1 - mm = L := hL.symm
    have hC' : 4 * m2 = C := hC.symm
    have hU' : 4 * m2 + 2 = U := hU.symm
    rw [hL', hU', hC'] at h
    rw [hA, hB]
    exact h
  have hQle : iv.vp ≤ (U * P) / D := by
    rcases hQcases with h | ⟨h, _⟩
    · rw [h]
      omega
    · rw [h]
      exact Nat.sub_le _ _
  let n := fin.removed
  let W := 10 ^ n
  have hWpos : 0 < W := Nat.pow_pos (by decide : 0 < 10)
  let a := fin.vm
  let b := fin.vr
  let ra := iv.vm % W
  let rb := iv.vr % W
  let rc := iv.vp % W
  have hWfin_vm : fin.vm = iv.vm / W := hfin_vm
  have hWfin_vr : fin.vr = iv.vr / W := hfin_vr
  have hWfin_vp : fin.vp = iv.vp / W := hfin_vp
  have hAdec : a * W + ra = iv.vm := by
    have h := Nat.div_add_mod iv.vm W
    rw [← hWfin_vm, Nat.mul_comm] at h
    exact h
  have hBdec : b * W + rb = iv.vr := by
    have h := Nat.div_add_mod iv.vr W
    rw [← hWfin_vr, Nat.mul_comm] at h
    exact h
  have hVdec : iv.vp = fin.vp * W + rc := by
    have h := Nat.div_add_mod iv.vp W
    rw [← hWfin_vp, Nat.mul_comm] at h
    exact h.symm
  have hra_lt : ra < W := Nat.mod_lt _ hWpos
  have hrb_lt : rb < W := Nat.mod_lt _ hWpos
  have hrc_lt : rc < W := Nat.mod_lt _ hWpos
  have hgap2 : 2 * iv.vr ≤ iv.vm + iv.vp + 2 := by
    have h1 := horder.1
    omega
  by_cases hab : fin.vm = fin.vr
  · -- all equal
    have heq_all : fin.vm = fin.vr ∧ fin.vr = fin.vp := ⟨hab, hbc⟩
    have hvmT : fin.vmIsTrailingZeros = true :=
      hallTrail heq_all.1 heq_all.2
    have hacc : iv.acceptBounds = true := hvmAcc hvmT
    have hQeq : iv.vp = (U * P) / D := hAccVp hacc
    have hn : fin.removed ≠ 0 := by
      intro h0
      have hW1 : W = 1 := by
        dsimp only [W, n]
        rw [h0, Nat.pow_zero]
      have hfm : fin.vm = iv.vm := by
        have h := hWfin_vm
        rw [hW1, Nat.div_one] at h
        exact h
      have hfr : fin.vr = iv.vr := by
        have h := hWfin_vr
        rw [hW1, Nat.div_one] at h
        exact h
      have : iv.vm = iv.vr := by
        rw [← hfm, ← hfr, hab]
      omega
    have hru_false := zigStep4_all_equal_roundUp_false iv fin m2 mm P D L C U
      hL hC hU hm2pos hmm hD hA hB hQeq
      hWfin_vm hWfin_vr hWfin_vp hab hbc hvmTie hvmT hacc
      (hvmDvd hvmT) hn (hlast hn)
    rw [hru_false] at hru
    contradiction
  · -- a < b, round-up comes from the last removed digit, forcing boundary
    have hablt : fin.vm < fin.vr := by
      have := hfin_order.1
      omega
    have hru_tie : 5 ≤ zigStep4TieLast fin := by
      have hcases := hru
      unfold zigStep4RoundUp at hcases
      rcases (Bool.or_eq_true _ _).mp hcases with hfirst | hsecond
      · exfalso
        have hvrne : ¬ fin.vr = fin.vm := by
          intro he
          exact hab he.symm
        have hfalse : (decide (fin.vr = fin.vm) &&
            (!iv.acceptBounds || !fin.vmIsTrailingZeros)) = false := by
          simp [hvrne]
        rw [hfalse] at hfirst
        contradiction
      · exact of_decide_eq_true hsecond
    have hlast_ge5 : 5 ≤ fin.lastRemovedDigit := by
      unfold zigStep4TieLast at hru_tie
      split at hru_tie
      · omega
      · exact hru_tie
    have hn : fin.removed ≠ 0 := by
      intro h0
      have := hlast0 h0
      omega
    have hW10 : W = 10 * 10 ^ (n - 1) := by
      dsimp only [W, n]
      conv => lhs; rw [show fin.removed = (fin.removed - 1) + 1 by omega]
      rw [Nat.pow_succ]
      exact Nat.mul_comm _ _
    have hW10pos : 0 < 10 ^ (n - 1) := Nat.pow_pos (by decide : 0 < 10)
    have hl : fin.lastRemovedDigit =
        (iv.vr % W) / (10 ^ (n - 1)) := by
      have hBmod : iv.vr = b * W + iv.vr % W := by
        have h := Nat.div_add_mod iv.vr W
        rw [← hWfin_vr, Nat.mul_comm] at h
        exact h.symm
      have hl0 : fin.lastRemovedDigit =
          (iv.vr / 10 ^ (n - 1)) % 10 := by simpa [n] using hlast hn
      exact last_digit_eq_rem_div iv.vr b W (10 ^ (n - 1))
        fin.lastRemovedDigit hW10 hW10pos hBmod hl0
    have hrbl : rb = fin.lastRemovedDigit * (10 ^ (n - 1)) +
        rb % (10 ^ (n - 1)) := by
      have h := Nat.div_add_mod rb (10 ^ (n - 1))
      have hdiv : rb / (10 ^ (n - 1)) = fin.lastRemovedDigit := hl.symm
      rw [hdiv, Nat.mul_comm] at h
      exact h.symm
    have hrb_ge : W / 2 ≤ rb := by
      have hW10half : W = 2 * (5 * 10 ^ (n - 1)) := by
        rw [hW10]
        omega
      have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
        rw [hW10half]
        exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
      rw [hhalf]
      have h1 : 5 * 10 ^ (n - 1) ≤
          fin.lastRemovedDigit * 10 ^ (n - 1) :=
        Nat.mul_le_mul_right (10 ^ (n - 1)) hlast_ge5
      omega
    have hsum2 : (b - a) * W + 2 * rb ≤ ra + rc + 2 := by
      have h1 : 2 * (b * W + rb) ≤ (a * W + ra) +
          (b * W + rc) + 2 := by
        have h := hgap2
        rw [← hAdec, ← hBdec, hVdec, ← hbc] at h
        exact h
      have hbge : a ≤ b := by omega
      have h1' : 2 * (b * W) + 2 * rb ≤
          (a * W + b * W) + (ra + rc + 2) := by
        have h2 := h1
        rw [Nat.mul_add] at h2
        have h3 : (a * W + ra) + (b * W + rc) + 2 =
            (a * W + b * W) + (ra + rc + 2) := by ac_rfl
        rw [h3] at h2
        exact h2
      rw [Nat.two_mul (b * W), Nat.two_mul rb] at h1'
      have hsub : (b - a) * W = b * W - a * W :=
        Nat.sub_mul b a W
      have h4 : a * W ≤ b * W := Nat.mul_le_mul_right W hbge
      rw [hsub]
      omega
    have hd1 : b - a = 1 := by
      have hbge : a ≤ b := by omega
      have hpos : 1 ≤ b - a := by omega
      have hrab : ra + rc + 2 ≤ 2 * W := by omega
      have hle : (b - a) * W ≤ 2 * W := by
        have h1 : (b - a) * W ≤ (b - a) * W + 2 * rb := by omega
        exact Nat.le_trans h1 (Nat.le_trans hsum2 hrab)
      have hle' : b - a ≤ 2 := by
        have := nat_le_of_mul_le_mul_right (a := b - a) (b := 2) (c := W) hWpos hle
        exact this
      by_cases h2 : b - a = 2
      · exfalso
        have hrb0 : rb = 0 := by
          have hrab : ra + rc + 2 ≤ 2 * W := by omega
          -- with b-a=2, 2W+2rb ≤2W -> rb=0
          have h := hsum2
          rw [h2] at h
          omega
        rw [hrb0] at hrb_ge
        omega
      · omega
    have hrb_le : 2 * rb ≤ W := by
      have hrab : ra + rc + 2 ≤ 2 * W := by omega
      have h := hsum2
      rw [hd1] at h
      omega
    have hrb_eq : rb = W / 2 := by
      have hge := hrb_ge
      have hle := hrb_le
      have hW2 : W = W / 2 + W / 2 := by
        have : W = 2 * (5 * 10 ^ (n - 1)) := by rw [hW10]; omega
        have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
          rw [this]
          exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
        omega
      omega
    have hra_eq : ra = W - 1 := by
      have hrab : ra + rc + 2 ≤ 2 * W := by omega
      have h1 : W + 2 * rb ≤ ra + rc + 2 := by
        have h := hsum2
        rw [hd1, hrb_eq] at h
        -- 1*W + 2*(W/2) = W+W
        have hW2 : W = W / 2 + W / 2 := by
          have : W = 2 * (5 * 10 ^ (n - 1)) := by rw [hW10]; omega
          have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
            rw [this]
            exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
          omega
        rw [hW2] at h
        omega
      have h2 : 2 * W ≤ ra + rc + 2 := by
        have hW2 : W = W / 2 + W / 2 := by
          have : W = 2 * (5 * 10 ^ (n - 1)) := by rw [hW10]; omega
          have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
            rw [this]
            exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
          omega
        rw [hW2, hrb_eq] at h1
        omega
      omega
    have hrc_eq : rc = W - 1 := by
      have hrab : ra + rc + 2 ≤ 2 * W := by omega
      have h2 : 2 * W ≤ ra + rc + 2 := by
        have h := hsum2
        have hW2 : W = W / 2 + W / 2 := by
          have : W = 2 * (5 * 10 ^ (n - 1)) := by rw [hW10]; omega
          have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
            rw [this]
            exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
          omega
        rw [hd1, hrb_eq, hW2] at h
        omega
      omega
    have hBval : (C * P) / D = b * W + W / 2 := by
      rw [← hB, ← hBdec, hrb_eq]
    have hAval : (L * P) / D + 1 = b * W := by
      rw [← hA, ← hAdec, hra_eq]
      have hWpos2 : 1 ≤ W := by omega
      have hb1 : b = a + 1 := by omega
      rw [hb1, Nat.add_mul]
      omega
    have hWevenW : W = W / 2 + W / 2 := by
      have hW2 : W = 2 * (5 * 10 ^ (n - 1)) := by rw [hW10]; omega
      have hhalf : W / 2 = 5 * 10 ^ (n - 1) := by
        rw [hW2]
        exact Nat.mul_div_cancel_left (5 * 10 ^ (n - 1)) (by decide : 0 < 2)
      omega
    rcases hQcases with hv | ⟨hv, hdvd⟩
    · exfalso
      have h2B : 2 * iv.vr = 2 * (b * W) + W := by
        rw [← hBdec, hrb_eq]
        have h2 : 2 * (b * W + W / 2) = 2 * (b * W) + 2 * (W / 2) :=
          Nat.mul_add _ _ _
        have h2W : 2 * (W / 2) = W := by omega
        rw [h2, h2W]
      have hAval' : iv.vm = b * W - 1 := by
        rw [← hAdec, hra_eq]
        have hb1 : b = a + 1 := by omega
        rw [hb1, Nat.add_mul]
        have hWpos2 : 1 ≤ W := by omega
        omega
      have hg := hgfloor
      rw [h2B, hAval'] at hg
      have hbWpos : 1 ≤ b * W := by
        have hb : 1 ≤ b := by omega
        exact Nat.mul_pos hb hWpos
      have hQge : b * W + W ≤ (U * P) / D := by omega
      have hQle : (U * P) / D ≤ b * W + W - 1 := by
        rw [← hv]
        have : iv.vp = b * W + W - 1 := by
          rw [hVdec, ← hbc, hrc_eq]
          change b * W + (W - 1) = b * W + W - 1
          omega
        rw [this]
        omega
      omega
    · have hVval : iv.vp = b * W + W - 1 := by
        rw [hVdec, ← hbc, hrc_eq]
        change b * W + (W - 1) = b * W + W - 1
        omega
      have hQval : (U * P) / D = b * W + W := by
        have : (U * P) / D - 1 = iv.vp := hv.symm
        have hv2 : iv.vp = b * W + W - 1 := hVval
        omega
      exact zigStep4_upper_tie_boundary_impossible m2 mm P D L C U W b
        hm2pos hmm hD hL hC hU hWevenW hWpos hAval hBval hQval hdvd

/-- Exact-Step-3-floor Step-4 grid bounds: the selected mantissa times the
removed power of ten lies between the lower and upper exact Step-3 endpoints,
and is strictly above the lower endpoint when `acceptBounds` is false. -/
theorem zigStep4_grid_bounds_exact
    (iv : ZigRyuInterval) (finS : ZigStep4State)
    (m2 mm P D L C U : Nat)
    (hL : L = 4 * m2 - 1 - mm) (hC : C = 4 * m2)
    (hU : U = 4 * m2 + 2)
    (hm2pos : 0 < m2) (hmm : mm ≤ 1) (hD : 0 < D) (hPD : D ≤ P)
    (hA : iv.vm = (L * P) / D) (hB : iv.vr = (C * P) / D)
    (hQcases : iv.vp = (U * P) / D ∨
      (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P))
    (hgap : iv.vr - iv.vm ≤ iv.vp - iv.vr + 2)
    (horder : iv.vm ≤ iv.vr ∧ iv.vr ≤ iv.vp)
    (hfin_vm : finS.vm = iv.vm / 10 ^ finS.removed)
    (hfin_vr : finS.vr = iv.vr / 10 ^ finS.removed)
    (hfin_vp : finS.vp = iv.vp / 10 ^ finS.removed)
    (hfin_order : finS.vm ≤ finS.vr ∧ finS.vr ≤ finS.vp)
    (hvmTie : finS.vmIsTrailingZeros = true →
      iv.vm = finS.vm * 10 ^ finS.removed)
    (hlast0 : finS.removed = 0 → finS.lastRemovedDigit = 0)
    (hlast : finS.removed ≠ 0 → finS.lastRemovedDigit =
      (iv.vr / 10 ^ (finS.removed - 1)) % 10)
    (hvmDvd : finS.vmIsTrailingZeros = true → D ∣ L * P)
    (hvmAcc : finS.vmIsTrailingZeros = true → iv.acceptBounds = true)
    (hAccVp : iv.acceptBounds = true → iv.vp = (U * P) / D)
    (hallTrail : finS.vm = finS.vr → finS.vr = finS.vp →
      finS.vmIsTrailingZeros = true) :
    let m := zigStep4Mantissa iv.acceptBounds finS
    let n := finS.removed
    1 ≤ m ∧ L * P ≤ m * 10 ^ n * D ∧
      m * 10 ^ n * D ≤ U * P ∧
      (iv.acceptBounds = false → L * P < m * 10 ^ n * D) := by
  intro m n
  let W := 10 ^ n
  have hWpos : 0 < W := Nat.pow_pos (by decide : 0 < 10)
  have hAmod : L * P = D * iv.vm + (L * P) % D := by
    have h := Nat.div_add_mod (L * P) D
    rw [← hA] at h
    exact h.symm
  have hLP_lt : L * P < (iv.vm + 1) * D := by
    have hmod := Nat.mod_lt (L * P) hD
    have h1 : (iv.vm + 1) * D = iv.vm * D + D := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : D * iv.vm = iv.vm * D := Nat.mul_comm D iv.vm
    omega
  have hiv_lt_pred : iv.vm < (finS.vm + 1) * W := by
    have hdivmod := Nat.div_add_mod iv.vm W
    rw [← hfin_vm] at hdivmod
    have hmod := Nat.mod_lt iv.vm hWpos
    have h1 : (finS.vm + 1) * W = finS.vm * W + W := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : W * finS.vm = finS.vm * W := Nat.mul_comm W finS.vm
    omega
  have hmge_vr : finS.vr ≤ m := by
    unfold m zigStep4Mantissa
    split <;> omega
  have hcover : iv.vm + 1 ≤ m * W ∨
      (iv.vm = m * W ∧ D ∣ L * P ∧ iv.acceptBounds = true) := by
    by_cases hab : finS.vm = finS.vr
    · by_cases hru : zigStep4RoundUp iv.acceptBounds finS = true
      · left
        have hmval : m = finS.vr + 1 := by
          unfold m zigStep4Mantissa
          simp [hru]
        have h1 : iv.vm + 1 ≤ (finS.vm + 1) * W := by omega
        have hmul : (finS.vm + 1) * W = m * W := by
          rw [hab, ← hmval]
        omega
      · right
        have hruf : zigStep4RoundUp iv.acceptBounds finS = false := by
          cases h : zigStep4RoundUp iv.acceptBounds finS with
          | false => rfl
          | true => exact absurd h hru
        have hfirst : (decide (finS.vr = finS.vm) &&
            (!iv.acceptBounds || !finS.vmIsTrailingZeros)) = false := by
          unfold zigStep4RoundUp at hruf
          rw [Bool.or_eq_false_iff] at hruf
          exact hruf.1
        have h1 : (!iv.acceptBounds || !finS.vmIsTrailingZeros) = false := by
          have hvrm : finS.vr = finS.vm := hab.symm
          simpa [hvrm] using hfirst
        have hacc : iv.acceptBounds = true ∧
            finS.vmIsTrailingZeros = true := by
          cases ha : iv.acceptBounds with
          | true =>
            cases hvt : finS.vmIsTrailingZeros with
            | true => exact ⟨rfl, rfl⟩
            | false =>
              rw [ha, hvt] at h1
              simp at h1
          | false =>
            cases hvt : finS.vmIsTrailingZeros <;>
              (rw [ha, hvt] at h1; simp at h1)
        have hmval : m = finS.vm := by
          unfold m zigStep4Mantissa
          rw [if_neg hru]
          have hvm : finS.vr = finS.vm := hab.symm
          rw [Nat.add_zero]
          exact hvm
        have hivvm : iv.vm = m * W := by
          rw [hmval]
          exact hvmTie hacc.2
        exact ⟨hivvm, hvmDvd hacc.2, hacc.1⟩
    · left
      have hablt : finS.vm < finS.vr := by
        have := hfin_order.1
        omega
      have hle : (finS.vm + 1) * W ≤ finS.vr * W :=
        Nat.mul_le_mul_right W (by omega)
      have hmul : finS.vr * W ≤ m * W :=
        Nat.mul_le_mul_right W hmge_vr
      have h1 : iv.vm + 1 ≤ (finS.vm + 1) * W := by omega
      exact Nat.le_trans h1 (Nat.le_trans hle hmul)
  have hloB : L * P ≤ m * 10 ^ n * D := by
    rcases hcover with hle | ⟨heq, hDvd, _⟩
    · have h1 : (iv.vm + 1) * D ≤ (m * W) * D :=
        Nat.mul_le_mul_right D hle
      have h3 : m * 10 ^ n * D = (m * W) * D := rfl
      rw [h3]
      omega
    · have hLP : L * P = iv.vm * D := by
        have h := Nat.div_mul_cancel hDvd
        rw [← hA] at h
        exact h.symm
      have h3 : m * 10 ^ n * D = iv.vm * D := by
        rw [show m * 10 ^ n = m * W from rfl, heq]
      rw [hLP, h3]
      omega
  have hlo_strict : iv.acceptBounds = false → L * P < m * 10 ^ n * D := by
    intro haccf
    have hle : iv.vm + 1 ≤ m * W := by
      rcases hcover with hle | ⟨_, _, hacc⟩
      · exact hle
      · rw [hacc] at haccf
        contradiction
    have h1 : (iv.vm + 1) * D ≤ (m * W) * D :=
      Nat.mul_le_mul_right D hle
    have h3 : m * 10 ^ n * D = (m * W) * D := rfl
    rw [h3]
    omega
  have hhiB : m * 10 ^ n * D ≤ U * P := by
    have hru_lt := zigStep4_roundUp_true_vr_lt_vp iv finS m2 mm P D L C U
      hL hC hU hm2pos hmm hD hPD hA hB hQcases hgap horder
      hfin_vm hfin_vr hfin_vp hfin_order hvmTie hlast0 hlast
      hvmDvd hvmAcc hAccVp hallTrail
    have hm_le_vp : m ≤ finS.vp := by
      by_cases hru : zigStep4RoundUp iv.acceptBounds finS = true
      · have hlt := hru_lt hru
        unfold m zigStep4Mantissa
        rw [if_pos hru]
        omega
      · have hruf : zigStep4RoundUp iv.acceptBounds finS = false := by
          cases h : zigStep4RoundUp iv.acceptBounds finS with
          | false => rfl
          | true => exact absurd h hru
        unfold m zigStep4Mantissa
        rw [if_neg hru]
        omega
    have hmW_le_vp : m * W ≤ iv.vp := by
      have h1 : m * W ≤ finS.vp * W := Nat.mul_le_mul_right W hm_le_vp
      have h2 : finS.vp * W ≤ iv.vp := by
        rw [show finS.vp = iv.vp / W from hfin_vp]
        exact Nat.div_mul_le_self iv.vp W
      exact Nat.le_trans h1 h2
    have hvp_le_Q : iv.vp ≤ (U * P) / D := by
      rcases hQcases with h | ⟨h, _⟩
      · rw [h]
        omega
      · rw [h]
        exact Nat.sub_le _ _
    have hQD_le : ((U * P) / D) * D ≤ U * P := Nat.div_mul_le_self (U * P) D
    calc
      m * 10 ^ n * D = (m * W) * D := rfl
      _ ≤ iv.vp * D := Nat.mul_le_mul_right D hmW_le_vp
      _ ≤ ((U * P) / D) * D :=
        Nat.mul_le_mul_right D hvp_le_Q
      _ ≤ U * P := hQD_le
  have hm1 : 1 ≤ m := by
    have hLpos : 0 < L := by
      have hm2ge : 1 ≤ m2 := hm2pos
      have h4 : 4 * 1 ≤ 4 * m2 := Nat.mul_le_mul_left 4 hm2ge
      omega
    have hPpos : 0 < P := Nat.lt_of_lt_of_le hD hPD
    have hLPpos : 0 < L * P := Nat.mul_pos hLpos hPpos
    apply Classical.byContradiction
    intro hnot
    have hm0 : m = 0 := by omega
    rw [hm0] at hloB
    rw [Nat.zero_mul, Nat.zero_mul] at hloB
    omega
  exact ⟨hm1, hloB, hhiB, hlo_strict⟩

private theorem zigPow5Factor_le_of_pow_dvd_aux :
    ∀ (p v : Nat), 0 < v → 5 ^ p ∣ v → p ≤ zigPow5Factor v := by
  intro p
  induction p with
  | zero =>
      intro v hv h
      omega
  | succ p ih =>
      intro v hv h
      have h5pow : 5 ∣ 5 ^ (p + 1) :=
        ⟨5 ^ p, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have h5 : 5 ∣ v := Nat.dvd_trans h5pow h
      have hvmod : v % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      have hvne : v ≠ 0 := Nat.ne_of_gt hv
      have hstep : zigPow5Factor v = 1 + zigPow5Factor (v / 5) := by
        rw [zigPow5Factor.eq_1]
        simp [hvne, hvmod]
      have hdiv : 5 ^ p ∣ v / 5 := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hk, Nat.pow_succ]
        rw [show 5 ^ p * 5 * k = 5 * (5 ^ p * k) by ac_rfl]
        rw [Nat.mul_div_cancel_left (5 ^ p * k) (by decide : 0 < 5)]
      have hv5pos : 0 < v / 5 := by
        apply Nat.pos_of_ne_zero
        intro h0
        have hle : v < 5 := by
          have := Nat.div_mul_le_self v 5
          rw [h0, Nat.zero_mul] at this
          omega
        have hmodv : v % 5 = v := Nat.mod_eq_of_lt hle
        rw [hmodv] at hvmod
        omega
      have := ih (v / 5) hv5pos hdiv
      omega

theorem zigPow5Factor_ge_of_pow_dvd {v p : Nat} (hv : 0 < v)
    (h : 5 ^ p ∣ v) : p ≤ zigPow5Factor v :=
  zigPow5Factor_le_of_pow_dvd_aux p v hv h

/-- Converse of `zigMultipleOfPowerOf5_dvd` for nonzero values. -/
theorem zigMultipleOfPowerOf5_iff {v p : Nat} (hv : v ≠ 0) :
    zigMultipleOfPowerOf5 v p = true <-> 5 ^ p ∣ v := by
  constructor
  · exact zigMultipleOfPowerOf5_dvd
  · intro h
    unfold zigMultipleOfPowerOf5
    exact decide_eq_true (zigPow5Factor_ge_of_pow_dvd (Nat.pos_of_ne_zero hv) h)

/-- Concrete minimum-normal negative-branch Step-3 indices (`d=2^52`,
`e2=-1076`). These avoid evaluating the large table entries for the purely
index-level side conditions. -/
theorem zigNegStep3Q_minNormal : zigNegStep3Q 1076 = 751 := by decide

theorem zigNegStep3I_minNormal : zigNegStep3I 1076 = 325 := by decide

theorem zigNegStep3J_minNormal : zigNegStep3J 1076 = 121 := by decide

/-- Forward preservation of `vmIsTrailingZeros` along the shortest-decimal
loop: if the initial flag is set and every removed digit leaves `vm` divisible
by the removed power of ten, the final flag stays set. -/
theorem zigShortestLoop_vmIsTrailingZeros_preserved {s t : ZigStep4State}
    (h : ZigShortestLoop s t)
    (hs : s.vmIsTrailingZeros = true)
    (hdiv : 10 ^ (t.removed - s.removed) ∣ s.vm) :
    t.vmIsTrailingZeros = true := by
  revert hs hdiv
  induction h with
  | stop hstop =>
      intro hs hdiv
      exact hs
  | @step s t hcond hloop ih =>
      intro hs hdiv
      obtain ⟨n, hvr, hvp, hvm, hrem, _⟩ := zigShortestLoop_step_digits hloop
      have hk : t.removed - s.removed = n + 1 := by
        have hrem' : t.removed = s.removed + 1 + n := by
          simpa [zigStep4Step] using hrem
        omega
      rw [hk] at hdiv
      have hdiv10 : 10 ∣ s.vm := by
        have hpow : 10 ∣ 10 ^ (n + 1) := by
          rw [Nat.pow_succ]
          exact ⟨10 ^ n, by rw [Nat.mul_comm]⟩
        exact Nat.dvd_trans hpow hdiv
      have hstepFlag : (zigStep4Step s).vmIsTrailingZeros = true := by
        have hmod : s.vm % 10 = 0 := Nat.mod_eq_zero_of_dvd hdiv10
        have hdec : decide (s.vm % 10 = 0) = true := decide_eq_true hmod
        simp [zigStep4Step, hs, hdec]
      apply ih hstepFlag
      have hexp : t.removed - (zigStep4Step s).removed = n := by
        have hrem' : t.removed = (zigStep4Step s).removed + n := hrem
        omega
      rw [hexp]
      rcases hdiv with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      dsimp only [zigStep4Step]
      rw [hc, Nat.pow_succ]
      rw [show 10 ^ n * 10 * c = 10 * (10 ^ n * c) by ac_rfl]
      exact Nat.mul_div_cancel_left (10 ^ n * c) (by decide : 0 < 10)

end Zjson.Theory.ZigSubset.Encoder
