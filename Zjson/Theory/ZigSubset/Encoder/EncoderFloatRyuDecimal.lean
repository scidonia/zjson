/-
Exact Ryu interval containment, decimal round trip, shortest-decimal
minimality, selected-mantissa bound and scientific render specification for
both concrete binary64 backends.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuModel
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuApprox
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatTieResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuIntervalProof
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuSharpEndpoints
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuDecimalProof

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

private theorem zigPosExactFacts
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let P := 2 ^ e
    let D := 10 ^ q
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    iv.vm = (L * P) / D ∧ iv.vr = (C * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
  intro e q P D L C U iv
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

private theorem zigNegExactFacts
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
    let P := 5 ^ n
    let D := 10 ^ q
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    iv.vm = (L * P) / D ∧ iv.vr = (C * P) / D ∧
      (iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P)) ∧
      (d.acceptBounds = true → iv.vp = (U * P) / D) := by
  intro n q P D L C U iv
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
      · simpa only [P, D, q] using hdvd
  · intro hacc
    have hvp0 := zigStep3Finite_neg_vp_eq_of_accept inv pow d he2 he2ge hacc
    have hpairRange := (hpow (zigNegStep3I n) hilt).1
    have hjb := zigNegStep3J_bounds n hn
    have hU_lt : U < 2 ^ 55 := by
      dsimp only [U]
      have hmul := Nat.mul_le_mul_left 4 hleM2
      have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
      rw [hconst] at hmul
      omega
    have hmul := zigMulShift64_eq_floor_of_range U (pow (zigNegStep3I n))
      (zigNegStep3J n) hjb.1 hjb.2 hpairRange hU_lt
    have hmul' : zigMulShift64 (4 * d.m2 + 2) (pow (zigNegStep3I (-d.e2).toNat))
        (zigNegStep3J (-d.e2).toNat) = (U * P) / D :=
      hmul.trans (by simpa only [P, D, n, q, U] using hvpExact)
    exact hvp0.trans hmul'

private theorem five_dvd_mul {a b : Nat} (h : 5 ∣ a * b) :
    5 ∣ a ∨ 5 ∣ b := by
  have hm : (a * b) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  have hm' : (a % 5) * (b % 5) % 5 = 0 := by
    rw [Nat.mul_mod] at hm
    exact hm
  have ha0 : 0 < 5 := by decide
  have hb0 : 0 < 5 := by decide
  have ha_lt := Nat.mod_lt a ha0
  have hb_lt := Nat.mod_lt b hb0
  by_cases hza : a % 5 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hza)
  by_cases hzb : b % 5 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hzb)
  exfalso
  have hdev : 5 ∣ (a % 5) * (b % 5) := Nat.dvd_of_mod_eq_zero hm'
  rcases hdev with ⟨k, hk⟩
  have ha4 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb4 : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases ha4 with ha | ha | ha | ha
  all_goals rcases hb4 with hb | hb | hb | hb
  all_goals (rw [ha] at hk; rw [hb] at hk; omega)

private theorem not_five_dvd_two_pow : ∀ e : Nat, ¬ 5 ∣ 2 ^ e := by
  intro e
  induction e with
  | zero =>
      intro h
      rcases h with ⟨k, hk⟩
      omega
  | succ e ih =>
      intro h
      have h2 : 5 ∣ 2 * 2 ^ e := by
        have h' := h
        rw [Nat.pow_succ, Nat.mul_comm] at h'
        exact h'
      rcases five_dvd_mul h2 with h5 | hp
      · rcases h5 with ⟨k, hk⟩
        omega
      · exact ih hp

private theorem pow5_dvd_of_dvd_mul_two :
    ∀ (q e U : Nat), 5 ^ q ∣ U * 2 ^ e → 5 ^ q ∣ U := by
  intro q
  induction q with
  | zero =>
      intro e U h
      simpa using h
  | succ q ih =>
      intro e U h
      have h5 : 5 ∣ U * 2 ^ e := by
        have hpow : 5 ∣ 5 ^ (q + 1) :=
          ⟨5 ^ q, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans hpow h
      rcases five_dvd_mul h5 with hU | h2e
      · rcases hU with ⟨U1, hU1⟩
        have h' : 5 ^ q ∣ U1 * 2 ^ e := by
          rcases h with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have hc' : 5 * (U1 * 2 ^ e) = 5 * (5 ^ q * c) := by
            calc
              5 * (U1 * 2 ^ e) = (5 * U1) * 2 ^ e := by ac_rfl
              _ = U * 2 ^ e := by rw [← hU1]
              _ = 5 ^ (q + 1) * c := hc
              _ = (5 * 5 ^ q) * c := by
                rw [Nat.pow_succ]
                exact congrArg (fun x => x * c) (Nat.mul_comm (5 ^ q) 5)
              _ = 5 * (5 ^ q * c) := by rw [Nat.mul_assoc]
          have hc'' : (U1 * 2 ^ e) * 5 = (5 ^ q * c) * 5 := by
            rw [Nat.mul_comm (U1 * 2 ^ e) 5, Nat.mul_comm (5 ^ q * c) 5]
            exact hc'
          exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5) hc''
        obtain ⟨d, hd⟩ := ih e U1 h'
        refine ⟨d, ?_⟩
        rw [hU1, hd, Nat.pow_succ]
        ac_rfl
      · exact False.elim (not_five_dvd_two_pow e h2e)

private theorem five_pow_mod_four : ∀ n : Nat, 5 ^ n % 4 = 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem zigStep3Finite_acceptBounds_eq (t : ZigRyu64Backend)
    (d : ZigDecodedF64) :
    (zigStep3Finite t d).acceptBounds = d.acceptBounds := by
  unfold zigStep3Finite
  split <;> rfl

private theorem sub_one_lt_self_pos {n : Nat} (h : 0 < n) : n - 1 < n := by
  omega

private theorem hr0_upper_contra {m fv vr Q : Nat}
    (hmle : m ≤ fv + 1) (hfv : fv = vr) (hQ : m = Q)
    (hB : vr + 2 ≤ Q) : False := by
  omega

private theorem four_mul_add_two_eq (m2 : Nat) :
    4 * m2 + 2 = (2 * m2 + 1) * 2 := by
  omega

private theorem four_mul_add_two_pos (m2 : Nat) (h : 0 < m2) :
    0 < 4 * m2 + 2 := by
  omega

private theorem pos_k7_U (m2 : Nat) (h : 2 * m2 + 1 = 7 * 5 ^ 22) :
    4 * m2 + 2 = 14 * 5 ^ 22 := by
  omega

private theorem int_toNat_le_of_le {x : Int} {n : Nat} (h0 : 0 ≤ x)
    (h : x ≤ n) : x.toNat ≤ n := by
  omega

private theorem sub_ge_of_ge_add {a b c : Nat} (h : b + c ≤ a) :
    c ≤ a - b := by
  omega

private theorem not_five_dvd_fourteen : ¬ 5 ∣ 14 := by
  intro h
  rcases h with ⟨c, hc⟩
  omega

private theorem eq_add_sub_of_le {a b : Nat} (h : b ≤ a) :
    a = b + (a - b) := by
  omega

private theorem zigStep4Mantissa_le_succ (accept : Bool) (s : ZigStep4State) :
    zigStep4Mantissa accept s ≤ s.vr + 1 := by
  unfold zigStep4Mantissa
  split <;> omega

private theorem fourteen_pow_lt {m k : Nat} (hm : m = 14 * 2 ^ k)
    (hk : 55 ≤ k) : 100000000000000000 < m := by
  have hpowle : 2 ^ 55 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have h14 := Nat.mul_le_mul_left 14 hpowle
  have hbig : (100000000000000000 : Nat) < 14 * 2 ^ 55 := by decide
  rw [hm]
  omega

private theorem m2_of_two_mul_add_one_5_23 {m2 : Nat}
    (h : 2 * m2 + 1 = 11920928955078125) : m2 = 5960464477539062 := by
  omega

private theorem pos_q_ge_22_normal (m2 e q : Nat)
    (hm2ge : 2 ^ 52 ≤ m2) (hm2lt : m2 < 2 ^ 53) (hm2odd : m2 % 2 ≠ 0)
    (hqdef : zigPosStep3Q e = q) (hqge : 22 ≤ q)
    (h5q : 5 ^ q ∣ 2 * m2 + 1) :
    q = 22 ∧ 2 * m2 + 1 = 7 * 5 ^ 22 := by
  have hRge : 2 ^ 53 + 1 ≤ 2 * m2 + 1 := by omega
  have hRlt : 2 * m2 + 1 < 2 ^ 54 := by omega
  rcases h5q with ⟨k, hk⟩
  have hkpos : 0 < k := by
    cases k with
    | zero =>
        rw [Nat.mul_zero] at hk
        have : (0 : Nat) < 2 ^ 53 + 1 := by decide
        omega
    | succ _ => exact Nat.succ_pos _
  have hk1 : 1 ≤ k := hkpos
  have h5q_le : 5 ^ q ≤ 2 * m2 + 1 := by
    have hmul := Nat.mul_le_mul_left (5 ^ q) hk1
    rw [Nat.mul_one] at hmul
    rw [← hk] at hmul
    exact hmul
  have hqle23 : q ≤ 23 := by
    apply Classical.byContradiction
    intro hnot
    have hq24 : 24 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
    have hpowle : 5 ^ 24 ≤ 5 ^ q :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 5) hq24
    have hbig : (2 : Nat) ^ 54 < 5 ^ 24 := by decide
    have h1 : 5 ^ 24 < 2 ^ 54 := Nat.lt_of_le_of_lt (Nat.le_trans hpowle h5q_le) hRlt
    exact Nat.lt_irrefl _ (Nat.lt_trans h1 hbig)
  have hqcases : q = 22 ∨ q = 23 := by
    rcases Nat.lt_or_ge q 23 with hlt23 | hge23
    · left
      exact Nat.le_antisymm (Nat.le_of_lt_succ hlt23) hqge
    · right
      exact Nat.le_antisymm hqle23 hge23
  have hRodd : (2 * m2 + 1) % 2 = 1 := by
    rw [Nat.add_comm (2 * m2) 1, Nat.add_mul_mod_self_left]
  have roddeven : ∀ C : Nat, C % 2 = 0 → 2 * m2 + 1 = C → False := by
    intro C hC hEq
    have h := congrArg (fun x => x % 2) hEq
    rw [hRodd, hC] at h
    exact absurd h (by decide : (1 : Nat) ≠ 0)
  have h522 : (5 : Nat) ^ 22 = 2384185791015625 := by decide
  have h523 : (5 : Nat) ^ 23 = 11920928955078125 := by decide
  rcases hqcases with hq22 | hq23
  · rw [hq22, h522] at hk
    have hk_ge4 : 4 ≤ k := by
      apply Classical.byContradiction
      intro hnot
      have hk3 : k ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_le hnot)
      have hmul := Nat.mul_le_mul_left (2384185791015625 : Nat) hk3
      rw [← hk] at hmul
      have hconst : (2384185791015625 : Nat) * 3 = 7152557373046875 := by decide
      rw [hconst] at hmul
      have hltc : (7152557373046875 : Nat) < 2 ^ 53 + 1 := by decide
      exact (Nat.not_le.mpr hltc) (Nat.le_trans hRge hmul)
    have hk_le7 : k ≤ 7 := by
      apply Classical.byContradiction
      intro hnot
      have hk8 : 8 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_le hnot)
      have hmul := Nat.mul_le_mul_left (2384185791015625 : Nat) hk8
      rw [← hk] at hmul
      have hconst : (2384185791015625 : Nat) * 8 = 19073486328125000 := by decide
      rw [hconst] at hmul
      have hltc : (2 : Nat) ^ 54 < 2384185791015625 * 8 := by decide
      exact Nat.lt_irrefl _
        (Nat.lt_trans (Nat.lt_of_le_of_lt hmul hRlt) hltc)
    have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      rcases Nat.lt_or_ge k 5 with hlt5 | hge5
      · left
        exact Nat.le_antisymm (Nat.le_of_lt_succ hlt5) hk_ge4
      · rcases Nat.lt_or_ge k 6 with hlt6 | hge6
        · right; left
          exact Nat.le_antisymm (Nat.le_of_lt_succ hlt6) hge5
        · rcases Nat.lt_or_ge k 7 with hlt7 | hge7
          · right; right; left
            exact Nat.le_antisymm (Nat.le_of_lt_succ hlt7) hge6
          · right; right; right
            exact Nat.le_antisymm hk_le7 hge7
    rcases hk_cases with hk4 | hk5 | hk6 | hk7
    · have hEq := hk
      rw [hk4] at hEq
      exact False.elim (roddeven (2384185791015625 * 4) (by decide) hEq)
    · have hEq := hk
      rw [hk5] at hEq
      have hh : 2 * m2 + 1 = 11920928955078125 := by
        rw [hEq]
      exact False.elim (hm2odd (by rw [m2_of_two_mul_add_one_5_23 hh]))
    · have hEq := hk
      rw [hk6] at hEq
      exact False.elim (roddeven (2384185791015625 * 6) (by decide) hEq)
    · rw [hk7] at hk
      have hk7' : 2 * m2 + 1 = 7 * 5 ^ 22 := by
        have h7 : (2384185791015625 : Nat) * 7 = 7 * 5 ^ 22 := by
          rw [← h522]
        exact hk.trans h7
      exact ⟨hq22, hk7'⟩
  · rw [hq23, h523] at hk
    have hk_lt2 : k < 2 := by
      apply Classical.byContradiction
      intro hnot
      have hk2 : 2 ≤ k := Nat.le_of_not_lt hnot
      have hmul := Nat.mul_le_mul_left (11920928955078125 : Nat) hk2
      rw [← hk] at hmul
      have hconst : (11920928955078125 : Nat) * 2 = 23841857910156250 := by decide
      rw [hconst] at hmul
      have hltc : (2 : Nat) ^ 54 < 11920928955078125 * 2 := by decide
      exact Nat.lt_irrefl _
        (Nat.lt_trans (Nat.lt_of_le_of_lt hmul hRlt) hltc)
    have hk1eq : k = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk_lt2) hk1
    rw [hk1eq, Nat.mul_one] at hk
    have hm2eq : m2 = 5960464477539062 := m2_of_two_mul_add_one_5_23 hk
    exact False.elim (hm2odd (by rw [hm2eq]))

private theorem zigPosMulShiftEqFloor
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    let P := 2 ^ e
    let D := 10 ^ q
    let U := 4 * d.m2 + 2
    zigMulShift64 U (inv q) (j : Int) = (U * P) / D := by
  intro e q j P D U
  have heNat : e ≤ 969 := by omega
  have hleM2 : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
  have hU_pos : 0 < U := by
    dsimp only [U]
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hU_le_N : U ≤ zigTableCertN := by
    dsimp only [U, zigTableCertN]
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rw [hconst] at hmul
    omega
  have hU_lt : U < 2 ^ 55 := by
    dsimp only [U]
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rw [hconst] at hmul
    omega
  have hq290 : q ≤ 290 := zigPosStep3Q_le_290 e heNat
  have hjb := zigPosStep3J_bounds e heNat
  have hpairRange := (hinv q hq290).1
  have hmul := zigMulShift64_eq_floor_of_range U (inv q) (zigPosStep3J e)
    hjb.1 hjb.2 hpairRange hU_lt
  have hex := zigPosPairExactFloor inv pow hinv hinvUp e heNat U hU_pos hU_le_N
  exact hmul.trans (by simpa only [P, D, e, q, U] using hex)

private theorem zigNegMulShiftEqFloor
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
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    let P := 5 ^ n
    let D := 10 ^ q
    let U := 4 * d.m2 + 2
    zigMulShift64 U (pow i) (j : Int) = (U * P) / D := by
  intro n q i j P D U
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
  have hU_pos : 0 < U := by
    dsimp only [U]
    have h1 : 4 * 1 ≤ 4 * d.m2 := Nat.mul_le_mul_left 4 hm2pos
    omega
  have hU_le_N : U ≤ zigTableCertN := by
    dsimp only [U, zigTableCertN]
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rw [hconst] at hmul
    omega
  have hU_lt : U < 2 ^ 55 := by
    dsimp only [U]
    have hmul := Nat.mul_le_mul_left 4 hleM2
    have hconst : 4 * (2 ^ 53 - 1) = 2 ^ 55 - 4 := by decide
    rw [hconst] at hmul
    omega
  have hilt : zigNegStep3I n < 326 := zigNegStep3I_lt_326 n hn
  have hpairRange := (hpow (zigNegStep3I n) hilt).1
  have hjb := zigNegStep3J_bounds n hn
  have hVlo := hpowLo (zigNegStep3I n) hilt
  have hVhi := hpowHi (zigNegStep3I n) hilt
  have hmul := zigMulShift64_eq_floor_of_range U (pow (zigNegStep3I n))
    (zigNegStep3J n) hjb.1 hjb.2 hpairRange hU_lt
  have hex := zigNegPairExactFloor n hn1 hn U hU_pos hU_le_N
    (zigPairValue (pow (zigNegStep3I n))) hVlo hVhi
  exact hmul.trans (by simpa only [P, D, n, q, i, j, U] using hex)

private theorem zigPosVpAdjustEq
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hbnd : zigPosStep3Q d.e2.toNat ≤ 21)
    (hmv : 4 * d.m2 % 5 ≠ 0)
    (hacc : d.acceptBounds = false)
    (hmult : zigMultipleOfPowerOf5 (4 * d.m2 + 2)
      (zigPosStep3Q d.e2.toNat) = true) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    (zigStep3Finite (zigRyu64BackendMk inv pow) d).vp =
      zigMulShift64 (4 * d.m2 + 2) (inv q) (j : Int) - 1 := by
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
  have h1 : decide (q ≤ (zigRyu64BackendMk inv pow).bound1) = true := by
    have hb : q ≤ (zigRyu64BackendMk inv pow).bound1 := by
      simpa only [zigRyu64BackendMk] using hbnd
    exact decide_eq_true hb
  rw [if_pos h1]
  have hmvdec : decide (4 * d.m2 % 5 ≠ 0) = true := decide_eq_true hmv
  have h2 : (decide (4 * d.m2 % 5 ≠ 0) && !d.acceptBounds) = true := by
    rw [hmvdec, hacc]
    rfl
  rw [if_pos h2]
  have hmult' : zigMultipleOfPowerOf5 (4 * d.m2 + 2) q = true := by
    simpa only [q, e] using hmult
  rw [if_pos hmult']
  rfl

private theorem zigNegVpAdjustEq
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hq : zigNegStep3Q (-d.e2).toNat ≤ 1)
    (hacc : d.acceptBounds = false) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    (zigStep3Finite (zigRyu64BackendMk inv pow) d).vp =
      zigMulShift64 (4 * d.m2 + 2) (pow i) (j : Int) - 1 := by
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
  have h1 : decide (q ≤ 1) = true := by
    have hq' : q ≤ 1 := by simpa only [q, n] using hq
    exact decide_eq_true hq'
  rw [if_pos h1]
  have h2 : (!d.acceptBounds) = true := by
    rw [hacc]
    rfl
  rw [if_pos h2]
  rfl

private theorem decode_m2_ge_52_of_e2_nonneg (bits : UInt64)
    (h : 0 ≤ (zigDecodeFiniteF64 bits).e2) :
    2 ^ 52 ≤ (zigDecodeFiniteF64 bits).m2 := by
  unfold zigDecodeFiniteF64 at h ⊢
  dsimp only at h ⊢
  by_cases he : zigIeeeExponent bits = 0
  · simp [he] at h
  · simp [he]

private theorem zigPosStep3Q_eq_22_imp_e2_ge_77 :
    ∀ e : Nat, e ≤ 969 → zigPosStep3Q e = 22 → 77 ≤ e := by
  intro e he hq
  apply Classical.byContradiction
  intro hnot
  have he76 : e ≤ 76 := by omega
  have hmul : e * 169464822037455 ≤ 76 * 169464822037455 :=
    Nat.mul_le_mul_right _ he76
  have hconst : 76 * 169464822037455 < 23 * 2 ^ 49 := by decide
  have hlt : e * 169464822037455 < 23 * 2 ^ 49 :=
    Nat.lt_of_le_of_lt hmul hconst
  have hloglt : zigLog10Pow2 e < 23 := by
    unfold zigLog10Pow2
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 49)]
    exact hlt
  have hlogle : zigLog10Pow2 e ≤ 22 := Nat.le_of_lt_succ hloglt
  by_cases h3 : 3 < e
  · have h3dec : decide (3 < e) = true := decide_eq_true h3
    unfold zigPosStep3Q at hq
    simp only [h3dec, if_true] at hq
    omega
  · have he3 : e ≤ 3 := by omega
    have hmul3 : e * 169464822037455 ≤ 3 * 169464822037455 :=
      Nat.mul_le_mul_right _ he3
    have hconst3 : 3 * 169464822037455 < 2 ^ 49 := by decide
    have hlt3 : e * 169464822037455 < 2 ^ 49 :=
      Nat.lt_of_le_of_lt hmul3 hconst3
    have hlog0 : zigLog10Pow2 e = 0 := by
      unfold zigLog10Pow2
      exact Nat.div_eq_of_lt hlt3
    have h3dec : decide (3 < e) = false := decide_eq_false_iff_not.mpr h3
    unfold zigPosStep3Q at hq
    rw [hlog0, h3dec] at hq
    omega

private theorem five_dvd_mul_eq_zero_aux (a b : Nat) (ha : a % 5 = 2)
    (hb : ¬ 5 ∣ b) : ¬ 5 ∣ a * b := by
  intro h
  rcases five_dvd_mul h with h1 | h2
  · have hmod := Nat.mod_eq_zero_of_dvd h1
    omega
  · exact hb h2

private theorem neg_q_le_one_of_dvd (m2 N q : Nat)
    (hD : 10 ^ q ∣ (4 * m2 + 2) * 5 ^ N) : q ≤ 1 := by
  apply Classical.byContradiction
  intro hnot
  have hq2 : 2 ≤ q := by omega
  have hten : 10 ^ q = 2 ^ q * 5 ^ q := by
    rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
  have h4pow : 2 ^ 2 ∣ 2 ^ q := Nat.pow_dvd_pow 2 hq2
  have h4ten : 4 ∣ 10 ^ q := by
    rw [hten]
    have h4 : 4 ∣ 2 ^ q := by simpa using h4pow
    rcases h4 with ⟨c, hc⟩
    exact ⟨c * 5 ^ q, by rw [hc, Nat.mul_assoc]⟩
  have h4D : 4 ∣ (4 * m2 + 2) * 5 ^ N :=
    Nat.dvd_trans h4ten hD
  have hUmod4 : (4 * m2 + 2) % 4 = 2 := by
    rw [Nat.add_comm (4 * m2) 2, Nat.add_mul_mod_self_left]
  have h5mod4 := five_pow_mod_four N
  have hmod4 : ((4 * m2 + 2) * 5 ^ N) % 4 = 2 := by
    rw [Nat.mul_mod, hUmod4, h5mod4]
  have hmod0 := Nat.mod_eq_zero_of_dvd h4D
  rw [hmod4] at hmod0
  exact absurd hmod0 (by decide)

private theorem zigStep3ExactFacts (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (d : ZigDecodedF64) (he2b : -1076 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let P := if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat
    let D := if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
      else 10 ^ zigNegStep3Q (-d.e2).toNat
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
      have h := zigPosExactFacts zigFullComputeInvPow5
        zigFullComputePow5 hinv hinvUp d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, he2, zigRyu64FullBackend] using h
    · have h := zigNegExactFacts zigFullComputeInvPow5 zigFullComputePow5
        zigFullPow5PairApprox
        (fun i hi => zigFullPow5_floor_le (i := i) hi)
        (fun i hi => zigFullPow5_le_succ_floor (i := i) hi)
        d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, he2, zigRyu64FullBackend] using h
  · by_cases he2 : 0 ≤ d.e2
    · have hinv : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairApprox q (zigSmallComputeInvPow5 q) :=
        fun q hq => zigSmallInvPow5PairApprox q (by omega)
      have hinvUp : ∀ q : Nat, q ≤ 290 →
          zigInvPow5PairUp q (zigSmallComputeInvPow5 q) :=
        fun q hq => zigSmallInvPow5PairUp_used q hq
      have h := zigPosExactFacts zigSmallComputeInvPow5
        zigSmallComputePow5 hinv hinvUp d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, he2, zigRyu64SmallBackend] using h
    · have h := zigNegExactFacts zigSmallComputeInvPow5 zigSmallComputePow5
        zigSmallPow5PairApprox
        (fun i hi => zigSmallPow5_floor_le (i := i) hi)
        (fun i hi => zigSmallPow5_le_succ_floor (i := i) hi)
        d he2 (by omega) hm2lt hmm hm2pos
      simpa [P, D, L, C, U, iv, he2, zigRyu64SmallBackend] using h

theorem zigBinaryToDecimalF64_mantissa_bound_backends :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 zigRyu64FullBackend bits).mantissa <
          100000000000000000 ∧
        (zigBinaryToDecimalF64 zigRyu64SmallBackend bits).mantissa <
          100000000000000000 := by
  intro bits hfin
  exact ⟨zigRyu64FullBackend_mantissa_lt bits hfin,
    zigRyu64SmallBackend_mantissa_lt bits hfin⟩

theorem zigRyuExactIntervalContainment_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuExactIntervalContainment t := by
  intro bits hfin hnz
  let d := zigDecodeFiniteF64 bits
  let iv := zigStep3Finite t d
  let fin := zigStep4Fn (zigStep4Init iv)
  let m := zigStep4Mantissa iv.acceptBounds fin
  let e := iv.e10 + (fin.removed : Int)
  let P : Nat := if 0 ≤ d.e2 then 2 ^ d.e2.toNat
    else 5 ^ (-d.e2).toNat
  let D : Nat := if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
    else 10 ^ zigNegStep3Q (-d.e2).toNat
  let L : Nat := 4 * d.m2 - 1 - d.mmShift
  let C : Nat := 4 * d.m2
  let U : Nat := 4 * d.m2 + 2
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
  have hacc : iv.acceptBounds = decide (d.m2 % 2 = 0) := by
    dsimp only [iv, zigStep3Finite]
    split <;> rfl
  have hmmTrue : d.mmShift ≤ zigTrueMmShift d := by
    simpa only [d] using zigDecode_mmShift_le_true bits
  have htie := zigRyuTieFlagSpecCorrected_proved t bits hfin hnz
  obtain ⟨_, hlast0T, hlastT, hvrTie, hvmTie⟩ := htie
  have hfinVmTie : fin.vmIsTrailingZeros = true →
      iv.vm = fin.vm * 10 ^ fin.removed := by
    simpa only [fin, iv, d] using hvmTie
  have hlast0fin : fin.removed = 0 → fin.lastRemovedDigit = 0 := by
    simpa only [fin, iv, d] using hlast0T
  have hlastfin : fin.removed ≠ 0 → fin.lastRemovedDigit =
      (iv.vr / 10 ^ (fin.removed - 1)) % 10 := by
    simpa only [fin, iv, d] using hlastT
  have hgrid_all :
      ZigStep3RawBounds iv P D L C U →
      (iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm) →
      1 ≤ m ∧ L * P ≤ m * 10 ^ fin.removed * D ∧
        m * 10 ^ fin.removed * D ≤ U * P ∧
        (iv.acceptBounds = false →
          L * P < m * 10 ^ fin.removed * D) ∧
        (m * 10 ^ fin.removed * D = U * P → iv.acceptBounds = true) := by
    intro hb hvmTrail
    have hDpos : 0 < D := by
      dsimp only [D]
      split <;> exact Nat.pow_pos (by decide)
    have hPD : D ≤ P := by
      dsimp only [P, D]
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
    have hbKeep : ZigStep3RawBounds iv P D L C U := hb
    rcases hb with ⟨R, hmR, hrR, hpR, hbounds, hgapRaw⟩
    have hLC : L + 1 ≤ C := by
      dsimp only [L, C]; omega
    have hUC : U = C + 2 := by
      dsimp only [C, U]
    have hfloorLC : (L * P) / D + 1 ≤ (C * P) / D :=
      mul_div_gap_one (X := L) (Y := C) hDpos hPD hLC
    have hfloorCU : (C * P) / D + 2 ≤ (U * P) / D := by
      have h := mul_div_gap_k (X := C) (P := P) (D := D) 2 hDpos hPD
      simpa [hUC] using h
    have hRC_RU : R C + 1 ≤ R U := by
      rcases hbounds with hup | hdown
      · rcases hup with ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩
        omega
      · rcases hdown with ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩
        omega
    have hord : iv.vm ≤ iv.vr ∧ iv.vr ≤ iv.vp := by
      constructor
      · rw [hmR, hrR]
        rcases hbounds with hup | hdown
        · rcases hup with ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩
          omega
        · rcases hdown with ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩
          omega
      · rw [hrR]
        rcases hpR with hpU | ⟨hpU, hdvd⟩
        · rw [hpU]; omega
        · rw [hpU]; omega
    have hstop : fin.vp / 10 ≤ fin.vm / 10 := by
      have hord0 : (zigStep4Init iv).vm ≤ (zigStep4Init iv).vp :=
        Nat.le_trans hord.1 hord.2
      have hshort := zigShortestLoop_final_no_further_reduction
        (zigShortestLoopFn_run (zigStep4Init iv))
      by_cases htr : (zigShortestLoopFn (zigStep4Init iv)).vmIsTrailingZeros = true
      · have hfinEq : fin =
            zigTrailingLoopFn (zigShortestLoopFn (zigStep4Init iv)) := by
          dsimp only [fin, zigStep4Fn]
          rw [if_pos htr]
        have hpos : 0 < (zigShortestLoopFn (zigStep4Init iv)).vm := by
          have hs3 :
              (zigStep3Finite t (zigDecodeFiniteF64 bits)).vmIsTrailingZeros = true :=
            zigShortestLoopFn_vmIsTrailingZeros_imp (zigStep4Init iv) htr
          have hinitPos : 0 < (zigStep4Init iv).vm := by
            rcases ht with rfl | rfl
            · have hp := zigRyu64FullBackend_shape.step3_trailing_vm_positive
                bits hfin hnz (by simpa using hs3)
              simpa [iv, zigStep4Init, zigRyu64FullBackend, d] using hp
            · have hp := zigRyu64SmallBackend_shape.step3_trailing_vm_positive
                bits hfin hnz (by simpa using hs3)
              simpa [iv, zigStep4Init, zigRyu64SmallBackend, d] using hp
          exact zigShortestLoopFn_vm_pos_of_initial (zigStep4Init iv)
            hinitPos htr
        have htrRun := zigTrailingLoopFn_run hpos
        obtain ⟨n2, hvr2, hvp2, hvm2, hrem2, _, _⟩ :=
          zigTrailingLoop_step_digits htrRun
        have hdiv : (zigShortestLoopFn (zigStep4Init iv)).vp / 10 ^ n2 / 10 ≤
            (zigShortestLoopFn (zigStep4Init iv)).vm / 10 ^ n2 / 10 := by
          have h := Nat.div_le_div_right (c := 10 ^ n2) hshort
          simpa [Nat.div_div_eq_div_mul, Nat.mul_comm] using h
        rw [hfinEq, hvp2, hvm2]
        exact hdiv
      · have hfinEq : fin = zigShortestLoopFn (zigStep4Init iv) := by
          dsimp only [fin, zigStep4Fn]
          rw [if_neg htr]
        rw [hfinEq]
        exact hshort
    have hex := zigStep3ExactFacts t ht d he2b.1 he2b.2 hm2lt hmm hm2pos
    dsimp only at hex
    obtain ⟨hAex, hBex, hQcasesEx, hAccVpEx⟩ := hex
    have hAexact : iv.vm = (L * P) / D := by
      simpa only [P, D, L, iv] using hAex
    have hBexact : iv.vr = (C * P) / D := by
      simpa only [P, D, C, iv] using hBex
    have hQcases : iv.vp = (U * P) / D ∨
        (iv.vp = (U * P) / D - 1 ∧ D ∣ U * P) := by
      simpa only [P, D, U, iv] using hQcasesEx
    have hAccVp : iv.acceptBounds = true → iv.vp = (U * P) / D := by
      intro hacc_iv
      have hdacc : d.acceptBounds = true := by
        have h := hacc_iv
        dsimp only [iv] at h
        rwa [zigStep3Finite_acceptBounds_eq t d] at h
      simpa only [P, D, U, iv] using hAccVpEx hdacc
    have hsumm := zigStep4Fn_summary (zigStep4Init iv)
      (Nat.le_trans hord.1 hord.2)
    dsimp only at hsumm
    obtain ⟨n4, hrem4, hvr4, hvp4, hvm4, hord4, _⟩ := hsumm
    have hn4 : n4 = fin.removed := by
      simpa [fin, zigStep4Init] using hrem4.symm
    have hfin_vm4 : fin.vm = iv.vm / 10 ^ fin.removed := by
      have h := hvm4
      dsimp only [zigStep4Init] at h
      rw [hn4] at h
      exact h
    have hfin_vr4 : fin.vr = iv.vr / 10 ^ fin.removed := by
      have h := hvr4
      dsimp only [zigStep4Init] at h
      rw [hn4] at h
      exact h
    have hfin_vp4 : fin.vp = iv.vp / 10 ^ fin.removed := by
      have h := hvp4
      dsimp only [zigStep4Init] at h
      rw [hn4] at h
      exact h
    have hfin_order : fin.vm ≤ fin.vr ∧ fin.vr ≤ fin.vp := by
      constructor
      · have h := Nat.div_le_div_right (c := 10 ^ fin.removed) hord.1
        rw [hfin_vm4, hfin_vr4]
        exact h
      · have h := Nat.div_le_div_right (c := 10 ^ fin.removed) hord.2
        rw [hfin_vr4, hfin_vp4]
        exact h
    have hvmDvd : fin.vmIsTrailingZeros = true → D ∣ L * P := by
      intro hf
      have hivflag : iv.vmIsTrailingZeros = true := by
        have hs := zigStep4Fn_vmIsTrailingZeros_imp (zigStep4Init iv) hf
        exact hs
      by_cases he2 : 0 ≤ d.e2
      · have hivf' : (zigStep3Finite t d).vmIsTrailingZeros = true := hivflag
        have hdvd := zigStep3Pos_vmIsTrailingZeros_dvd t d he2 he2b.2 hivf'
        simpa [P, D, L, d, he2] using hdvd
      · have hivf' : (zigStep3Finite t d).vmIsTrailingZeros = true := hivflag
        have hdvd := zigStep3Neg_vmIsTrailingZeros_dvd t d he2 hivf'
        simpa [P, D, L, d, he2] using hdvd
    have hvmAcc : fin.vmIsTrailingZeros = true → iv.acceptBounds = true := by
      intro hf
      have hivflag : iv.vmIsTrailingZeros = true := by
        have hs := zigStep4Fn_vmIsTrailingZeros_imp (zigStep4Init iv) hf
        exact hs
      have hivf' : (zigStep3Finite t d).vmIsTrailingZeros = true := hivflag
      have hdacc := zigStep3_vmIsTrailingZeros_accept t d hivf'
      have hivdef : iv.acceptBounds = d.acceptBounds :=
        zigStep3Finite_acceptBounds_eq t d
      rw [hivdef]
      exact hdacc
    have hBA : iv.vm < iv.vr := by
      have h := mul_div_gap_one (X := L) (Y := C) hDpos hPD hLC
      rw [← hAexact, ← hBexact] at h
      exact Nat.lt_iff_add_one_le.mpr h
    have hallTrail : fin.vm = fin.vr → fin.vr = fin.vp →
        fin.vmIsTrailingZeros = true := by
      simpa only [fin] using
        zigStep4_all_equal_imp_vmIsTrailingZeros iv hBA
    have hru_lt := zigStep4_roundUp_true_vr_lt_vp iv fin d.m2 d.mmShift P D L C U
      rfl rfl rfl hm2pos hmm hDpos hPD hAexact hBexact hQcases
      hgapRaw hord hfin_vm4 hfin_vr4 hfin_vp4 hfin_order
      hfinVmTie hlast0fin hlastfin hvmDvd hvmAcc hAccVp hallTrail
    have hm_le_vp : m ≤ fin.vp := by
      by_cases hru : zigStep4RoundUp iv.acceptBounds fin = true
      · have hlt := hru_lt hru
        unfold m zigStep4Mantissa
        rw [if_pos hru]
        exact Nat.succ_le_of_lt hlt
      · unfold m zigStep4Mantissa
        rw [if_neg hru, Nat.add_zero]
        exact hfin_order.2
    have hmW_le_vp : m * 10 ^ fin.removed ≤ iv.vp := by
      have h1 : m * 10 ^ fin.removed ≤ fin.vp * 10 ^ fin.removed :=
        Nat.mul_le_mul_right (10 ^ fin.removed) hm_le_vp
      have h2 : fin.vp * 10 ^ fin.removed ≤ iv.vp := by
        rw [hfin_vp4]
        exact Nat.div_mul_le_self iv.vp (10 ^ fin.removed)
      exact Nat.le_trans h1 h2
    have hmant_eq : m = (zigBinaryToDecimalF64 t bits).mantissa := by
      have hnotboth : ¬ (zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0) := by
        intro hboth
        rcases hnz with h0 | h0
        · exact h0 hboth.1
        · exact h0 hboth.2
      have hexpne : zigIeeeExponent bits ≠ 2047 :=
        float_ofBits_ieeeExponent_ne_2047 bits hfin
      dsimp only [m, zigBinaryToDecimalF64]
      rw [if_neg hnotboth, if_neg hexpne]
    have hmant_lt : m < 100000000000000000 := by
      rw [hmant_eq]
      rcases ht with rfl | rfl
      · exact zigRyu64FullBackend_mantissa_lt bits hfin
      · exact zigRyu64SmallBackend_mantissa_lt bits hfin
    have hres := zigStep4_grid_bounds_exact iv fin d.m2 d.mmShift P D L C U
      rfl rfl rfl hm2pos hmm hDpos hPD hAexact hBexact hQcases
      hgapRaw hord hfin_vm4 hfin_vr4 hfin_vp4 hfin_order
      hfinVmTie hlast0fin hlastfin hvmDvd hvmAcc hAccVp hallTrail
    dsimp only at hres
    obtain ⟨hm1, hlo, hhi, hstrict⟩ := hres
    have hUpperEq : m * 10 ^ fin.removed * D = U * P →
        iv.acceptBounds = true := by
      intro hEq
      apply Classical.byContradiction
      intro hnotTrue
      have haccf : iv.acceptBounds = false := by
        cases h : iv.acceptBounds with
        | false => rfl
        | true => exact absurd h hnotTrue
      have hdf : d.acceptBounds = false := by
        have h := haccf
        dsimp only [iv] at h
        rw [zigStep3Finite_acceptBounds_eq t d] at h
        exact h
      have hDvd : D ∣ U * P :=
        ⟨m * 10 ^ fin.removed,
          hEq.symm.trans (Nat.mul_comm (m * 10 ^ fin.removed) D)⟩
      let Q := (U * P) / D
      have hQD : Q * D = U * P := Nat.div_mul_cancel hDvd
      have hQeq : Q = m * 10 ^ fin.removed := by
        have h1 : Q * D = (m * 10 ^ fin.removed) * D := by
          rw [hQD, hEq]
        exact Nat.eq_of_mul_eq_mul_right hDpos h1
      have hVle : iv.vp ≤ Q := by
        rcases hQcases with h | ⟨h, _⟩
        · rw [h]
          exact Nat.le_of_eq rfl
        · rw [h]
          exact Nat.sub_le _ _
      have hVQ : iv.vp = Q := by
        apply Nat.le_antisymm hVle
        rw [hQeq]
        exact hmW_le_vp
      have hQpos : 0 < Q := by
        rw [hQeq]
        exact Nat.mul_pos hm1 (Nat.pow_pos (by decide : 0 < 10))
      have hBle : iv.vr + 2 ≤ Q := by
        have h := mul_div_gap_k (X := C) (P := P) (D := D) 2 hDpos hPD
        rw [← hUC] at h
        rw [← hBexact] at h
        simpa [Q] using h
      by_cases he2 : 0 ≤ d.e2
      · let q := zigPosStep3Q d.e2.toNat
        have hDq : D = 10 ^ q := by
          dsimp only [D]
          rw [if_pos he2]
        have hPq : P = 2 ^ d.e2.toNat := by
          dsimp only [P]
          rw [if_pos he2]
        have hten : 10 ^ q = 2 ^ q * 5 ^ q := by
          rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
        have h5qD : 5 ^ q ∣ D := by
          refine ⟨2 ^ q, ?_⟩
          rw [hDq, hten]
          exact Nat.mul_comm (2 ^ q) (5 ^ q)
        have h5qUP : 5 ^ q ∣ U * 2 ^ d.e2.toNat := by
          have h := Nat.dvd_trans h5qD hDvd
          have hp := hPq
          rw [hp] at h
          exact h
        have hUeq4 : U = (4 * d.m2 + 2) := rfl
        have h5qU : 5 ^ q ∣ U :=
          pow5_dvd_of_dvd_mul_two q d.e2.toNat U (by simpa [hUeq4] using h5qUP)
        have hUpos : 0 < U := by
          simpa only [U] using four_mul_add_two_pos d.m2 hm2pos
        by_cases hq21 : q ≤ 21
        · by_cases hmv : 4 * d.m2 % 5 ≠ 0
          · have hmult : zigMultipleOfPowerOf5 (4 * d.m2 + 2) q = true := by
              unfold zigMultipleOfPowerOf5
              have hle : q ≤ zigPow5Factor U :=
                zigPow5Factor_ge_of_pow_dvd (v := U) (p := q) hUpos h5qU
              have hle' : q ≤ zigPow5Factor (4 * d.m2 + 2) := by
                simpa only [U] using hle
              exact decide_eq_true hle'
            have hAdjVp : iv.vp = Q - 1 := by
              rcases ht with rfl | rfl
              · have hinv : ∀ q : Nat, q ≤ 290 →
                    zigInvPow5PairApprox q (zigFullComputeInvPow5 q) :=
                  fun q hq => zigFullInvPow5PairApprox q (by omega)
                have hinvUp : ∀ q : Nat, q ≤ 290 →
                    zigInvPow5PairUp q (zigFullComputeInvPow5 q) :=
                  fun q hq => zigFullInvPow5PairUp q (by omega)
                have hadj := zigPosVpAdjustEq zigFullComputeInvPow5 zigFullComputePow5
                  d he2 he2b.2 (by simpa only [q] using hq21) hmv hdf hmult
                have hfloor := zigPosMulShiftEqFloor
                  zigFullComputeInvPow5 zigFullComputePow5 hinv hinvUp
                  d he2 he2b.2 hm2lt hmm hm2pos
                have hadj' : iv.vp = zigMulShift64 (4 * d.m2 + 2)
                    (zigFullComputeInvPow5 q) (zigPosStep3J d.e2.toNat : Int) - 1 := by
                  simpa [iv, zigRyu64FullBackend, q] using hadj
                have hfloor' : zigMulShift64 (4 * d.m2 + 2)
                    (zigFullComputeInvPow5 q) (zigPosStep3J d.e2.toNat : Int) =
                    (U * P) / D := by
                  simpa [P, D, U, he2, q] using hfloor
                rw [hfloor'] at hadj'
                simpa [Q] using hadj'
              · have hinv : ∀ q : Nat, q ≤ 290 →
                    zigInvPow5PairApprox q (zigSmallComputeInvPow5 q) :=
                  fun q hq => zigSmallInvPow5PairApprox q (by omega)
                have hinvUp : ∀ q : Nat, q ≤ 290 →
                    zigInvPow5PairUp q (zigSmallComputeInvPow5 q) :=
                  fun q hq => zigSmallInvPow5PairUp_used q hq
                have hadj := zigPosVpAdjustEq zigSmallComputeInvPow5 zigSmallComputePow5
                  d he2 he2b.2 (by simpa only [q] using hq21) hmv hdf hmult
                have hfloor := zigPosMulShiftEqFloor
                  zigSmallComputeInvPow5 zigSmallComputePow5 hinv hinvUp
                  d he2 he2b.2 hm2lt hmm hm2pos
                have hadj' : iv.vp = zigMulShift64 (4 * d.m2 + 2)
                    (zigSmallComputeInvPow5 q) (zigPosStep3J d.e2.toNat : Int) - 1 := by
                  simpa [iv, zigRyu64SmallBackend, q] using hadj
                have hfloor' : zigMulShift64 (4 * d.m2 + 2)
                    (zigSmallComputeInvPow5 q) (zigPosStep3J d.e2.toNat : Int) =
                    (U * P) / D := by
                  simpa [P, D, U, he2, q] using hfloor
                rw [hfloor'] at hadj'
                simpa [Q] using hadj'
            have hQsub : Q = Q - 1 := hVQ.symm.trans hAdjVp
            exact absurd hQsub.symm (Nat.ne_of_lt (sub_one_lt_self_pos hQpos))
          · have hmv0 : 4 * d.m2 % 5 = 0 := by
              apply Classical.byContradiction
              intro h
              exact hmv h
            have hnot5U2 : ¬ 5 ∣ U * 2 ^ d.e2.toNat := by
              intro h5
              rcases five_dvd_mul h5 with h5U | h5two
              · have hUmod : (4 * d.m2 + 2) % 5 = 0 := by
                  have h := Nat.mod_eq_zero_of_dvd h5U
                  simpa only [U] using h
                have hUbad : (4 * d.m2 + 2) % 5 = 2 := by
                  rw [Nat.add_mod, hmv0]
                rw [hUbad] at hUmod
                exact absurd hUmod (by decide)
              · exact not_five_dvd_two_pow _ h5two
            by_cases hr0 : fin.removed = 0
            · have hW1 : 10 ^ fin.removed = 1 := by rw [hr0, Nat.pow_zero]
              have hQm : m = Q := by
                have hq := hQeq
                rw [hW1, Nat.mul_one] at hq
                exact hq.symm
              have hfinvr : fin.vr = iv.vr := by
                rw [hfin_vr4, hW1, Nat.div_one]
              have hmle : m ≤ fin.vr + 1 :=
                zigStep4Mantissa_le_succ iv.acceptBounds fin
              exact hr0_upper_contra hmle hfinvr hQm hBle
            · have h5W : 5 ∣ 10 ^ fin.removed := by
                obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
                rw [hs, Nat.pow_succ]
                refine ⟨10 ^ s * 2, ?_⟩
                rw [show (10 : Nat) = 5 * 2 by decide]
                ac_rfl
              have h5mW : 5 ∣ m * 10 ^ fin.removed := by
                rcases h5W with ⟨c, hc⟩
                refine ⟨m * c, ?_⟩
                rw [hc]
                ac_rfl
              have h5UP : 5 ∣ U * P := by
                have h5mWD : 5 ∣ m * 10 ^ fin.removed * D := by
                  rcases h5mW with ⟨c, hc⟩
                  refine ⟨c * D, ?_⟩
                  rw [hc]
                  ac_rfl
                have h5 := h5mWD
                rwa [hEq] at h5
              have h5UP2 : 5 ∣ U * 2 ^ d.e2.toNat := by
                have h := h5UP
                rw [hPq] at h
                exact h
              exact hnot5U2 h5UP2
        · have q22le : 22 ≤ q :=
            Nat.succ_le_of_lt (Nat.lt_of_not_le hq21)
          have hm2odd : d.m2 % 2 ≠ 0 := by
            have hdec : decide (d.m2 % 2 = 0) = false := by
              have hh := hacc
              rw [haccf] at hh
              exact hh.symm
            exact of_decide_eq_false hdec
          have hRdef : U = (2 * d.m2 + 1) * 2 ^ 1 := by
            dsimp only [U]
            simpa using four_mul_add_two_eq d.m2
          have h5qR : 5 ^ q ∣ 2 * d.m2 + 1 := by
            have h := h5qU
            rw [hRdef] at h
            exact pow5_dvd_of_dvd_mul_two q 1 (2 * d.m2 + 1) h
          obtain ⟨hq22eq, hk7'⟩ :=
            pos_q_ge_22_normal d.m2 d.e2.toNat q
              (decode_m2_ge_52_of_e2_nonneg bits he2) hm2lt hm2odd
              rfl q22le h5qR
          have hqexpr22 : zigPosStep3Q d.e2.toNat = 22 := by
            simpa only [q] using hq22eq
          have hU14 : U = 14 * 5 ^ 22 := by
            simpa only [U] using pos_k7_U d.m2 hk7'
          have hD22 : D = 2 ^ 22 * 5 ^ 22 := by
            rw [hDq, hq22eq, show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
          have hEq5 : (m * 10 ^ fin.removed * 2 ^ 22) * 5 ^ 22 =
              (14 * 2 ^ d.e2.toNat) * 5 ^ 22 := by
            have h := hEq
            rw [hD22, hU14, hPq] at h
            calc
              (m * 10 ^ fin.removed * 2 ^ 22) * 5 ^ 22 =
                  m * 10 ^ fin.removed * (2 ^ 22 * 5 ^ 22) := by ac_rfl
              _ = 14 * 5 ^ 22 * 2 ^ d.e2.toNat := h
              _ = (14 * 2 ^ d.e2.toNat) * 5 ^ 22 := by ac_rfl
          have hEqc := Nat.eq_of_mul_eq_mul_right
            (Nat.pow_pos (by decide : 0 < 5)) hEq5
          by_cases hr0 : fin.removed = 0
          · have hW1 : 10 ^ fin.removed = 1 := by rw [hr0, Nat.pow_zero]
            have hm2eq : m * 2 ^ 22 = 14 * 2 ^ d.e2.toNat := by
              have h := hEqc
              rw [hW1, Nat.mul_one] at h
              exact h
            have he2ge77 : 77 ≤ d.e2.toNat :=
              zigPosStep3Q_eq_22_imp_e2_ge_77 d.e2.toNat
                (int_toNat_le_of_le he2 he2b.2) hqexpr22
            have h22e : 22 ≤ d.e2.toNat :=
              Nat.le_trans (by decide : 22 ≤ 77) he2ge77
            have hpow : 2 ^ d.e2.toNat =
                2 ^ 22 * 2 ^ (d.e2.toNat - 22) := by
              rw [← Nat.pow_add]
              congr 1
              exact eq_add_sub_of_le h22e
            have hmcalc : m = 14 * 2 ^ (d.e2.toNat - 22) := by
              have h := hm2eq
              rw [hpow] at h
              have h2 : m * 2 ^ 22 =
                  (14 * 2 ^ (d.e2.toNat - 22)) * 2 ^ 22 := by
                rw [h]
                ac_rfl
              exact Nat.eq_of_mul_eq_mul_right
                (Nat.pow_pos (by decide : 0 < 2)) h2
            have hsub55 : 55 ≤ d.e2.toNat - 22 := by
              apply sub_ge_of_ge_add
              have h77 : 22 + 55 ≤ d.e2.toNat := by simpa using he2ge77
              exact h77
            have hmlt : 100000000000000000 < m :=
              fourteen_pow_lt hmcalc hsub55
            exact Nat.lt_irrefl _
              (Nat.lt_trans hmlt hmant_lt)
          · have h5W : 5 ∣ 10 ^ fin.removed := by
              obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
              rw [hs, Nat.pow_succ]
              refine ⟨10 ^ s * 2, ?_⟩
              rw [show (10 : Nat) = 5 * 2 by decide]
              ac_rfl
            have h5L : 5 ∣ m * 10 ^ fin.removed * 2 ^ 22 := by
              rcases h5W with ⟨c, hc⟩
              refine ⟨m * c * 2 ^ 22, ?_⟩
              rw [hc]
              ac_rfl
            have h5R : 5 ∣ 14 * 2 ^ d.e2.toNat := by
              have h := h5L
              rw [hEqc] at h
              exact h
            rcases five_dvd_mul h5R with h14 | h2p
            · exact not_five_dvd_fourteen h14
            · exact not_five_dvd_two_pow _ h2p
      · have hDq : D = 10 ^ zigNegStep3Q (-d.e2).toNat := by
          dsimp only [D]
          rw [if_neg he2]
        have hPq : P = 5 ^ (-d.e2).toNat := by
          dsimp only [P]
          rw [if_neg he2]
        have hDvd' : 10 ^ zigNegStep3Q (-d.e2).toNat ∣
            (4 * d.m2 + 2) * 5 ^ (-d.e2).toNat := by
          have h := hDvd
          rw [hDq, hPq] at h
          simpa only [U] using h
        have hqle1 : zigNegStep3Q (-d.e2).toNat ≤ 1 :=
          neg_q_le_one_of_dvd d.m2 (-d.e2).toNat
            (zigNegStep3Q (-d.e2).toNat) hDvd'
        have hAdjVp : iv.vp = Q - 1 := by
          rcases ht with rfl | rfl
          · have hadj := zigNegVpAdjustEq zigFullComputeInvPow5 zigFullComputePow5
              d he2 he2b.1 hqle1 hdf
            have hfloor := zigNegMulShiftEqFloor
              zigFullComputeInvPow5 zigFullComputePow5
              zigFullPow5PairApprox
              (fun i hi => zigFullPow5_floor_le (i := i) hi)
              (fun i hi => zigFullPow5_le_succ_floor (i := i) hi)
              d he2 he2b.1 hm2lt hmm hm2pos
            have hadj' : iv.vp = zigMulShift64 (4 * d.m2 + 2)
                (zigFullComputePow5 (zigNegStep3I (-d.e2).toNat))
                (zigNegStep3J (-d.e2).toNat : Int) - 1 := by
              simpa [iv, zigRyu64FullBackend] using hadj
            have hfloor' : zigMulShift64 (4 * d.m2 + 2)
                (zigFullComputePow5 (zigNegStep3I (-d.e2).toNat))
                (zigNegStep3J (-d.e2).toNat : Int) = (U * P) / D := by
              simpa [P, D, U, he2] using hfloor
            rw [hfloor'] at hadj'
            simpa [Q] using hadj'
          · have hadj := zigNegVpAdjustEq zigSmallComputeInvPow5 zigSmallComputePow5
              d he2 he2b.1 hqle1 hdf
            have hfloor := zigNegMulShiftEqFloor
              zigSmallComputeInvPow5 zigSmallComputePow5
              zigSmallPow5PairApprox
              (fun i hi => zigSmallPow5_floor_le (i := i) hi)
              (fun i hi => zigSmallPow5_le_succ_floor (i := i) hi)
              d he2 he2b.1 hm2lt hmm hm2pos
            have hadj' : iv.vp = zigMulShift64 (4 * d.m2 + 2)
                (zigSmallComputePow5 (zigNegStep3I (-d.e2).toNat))
                (zigNegStep3J (-d.e2).toNat : Int) - 1 := by
              simpa [iv, zigRyu64SmallBackend] using hadj
            have hfloor' : zigMulShift64 (4 * d.m2 + 2)
                (zigSmallComputePow5 (zigNegStep3I (-d.e2).toNat))
                (zigNegStep3J (-d.e2).toNat : Int) = (U * P) / D := by
              simpa [P, D, U, he2] using hfloor
            rw [hfloor'] at hadj'
            simpa [Q] using hadj'
        have hQsub : Q = Q - 1 := hVQ.symm.trans hAdjVp
        exact absurd hQsub.symm (Nat.ne_of_lt (sub_one_lt_self_pos hQpos))
    exact ⟨hm1, hlo, hhi, hstrict, hUpperEq⟩
  have hgrid : 1 ≤ m ∧ L * P ≤ m * 10 ^ fin.removed * D ∧
      m * 10 ^ fin.removed * D ≤ U * P ∧
      (iv.acceptBounds = false →
        L * P < m * 10 ^ fin.removed * D) ∧
      (m * 10 ^ fin.removed * D = U * P → iv.acceptBounds = true) := by
    rcases ht with rfl | rfl
    · by_cases he2 : 0 ≤ d.e2
      · have he2le : d.e2 ≤ 969 := he2b.2
        have hinv : ∀ q : Nat, q ≤ 290 →
            zigInvPow5PairApprox q (zigFullComputeInvPow5 q) :=
          fun q hq => zigFullInvPow5PairApprox q (by omega)
        have hinvUp : ∀ q : Nat, q ≤ 290 →
            zigInvPow5PairUp q (zigFullComputeInvPow5 q) :=
          fun q hq => zigFullInvPow5PairUp q (by omega)
        have hb := rawBounds_of_pos zigFullComputeInvPow5 zigFullComputePow5
          hinv hinvUp d he2 he2le hm2lt hmm hm2pos
        have hb' : ZigStep3RawBounds iv P D L C U := by
          simpa [iv, P, D, L, C, U, he2, zigRyu64FullBackend] using hb
        have hvmt : iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm := by
          intro hfl
          have hfl' : (zigStep3Finite
              (zigRyu64BackendMk zigFullComputeInvPow5 zigFullComputePow5) d
              ).vmIsTrailingZeros = true := by
            simpa [iv, zigRyu64FullBackend] using hfl
          have h := rawBounds_of_pos_vmTrailing_le
            zigFullComputeInvPow5 zigFullComputePow5 hinv hinvUp
            d he2 he2le hm2lt hmm hm2pos hfl'
          simpa [iv, P, D, L, C, U, he2, zigRyu64FullBackend] using h
        exact hgrid_all hb' hvmt
      · have he2ge : -1076 ≤ d.e2 := he2b.1
        have hb := rawBounds_of_neg zigFullComputeInvPow5 zigFullComputePow5
          zigFullPow5PairApprox zigFullPow5PairUp_small
          d he2 he2ge hm2lt hmm hm2pos
        have hb' : ZigStep3RawBounds iv P D L C U := by
          simpa [iv, P, D, L, C, U, he2, zigRyu64FullBackend] using hb
        have hvmt : iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm := by
          intro hfl
          have hfl' : (zigStep3Finite
              (zigRyu64BackendMk zigFullComputeInvPow5 zigFullComputePow5) d
              ).vmIsTrailingZeros = true := by
            simpa [iv, zigRyu64FullBackend] using hfl
          have h := rawBounds_of_neg_vmTrailing_le
            zigFullComputeInvPow5 zigFullComputePow5
            zigFullPow5PairApprox zigFullPow5PairUp_small
            d he2 he2ge hm2lt hmm hm2pos hfl'
          simpa [iv, P, D, L, C, U, he2, zigRyu64FullBackend] using h
        exact hgrid_all hb' hvmt
    · by_cases he2 : 0 ≤ d.e2
      · have he2le : d.e2 ≤ 969 := he2b.2
        have hinv : ∀ q : Nat, q ≤ 290 →
            zigInvPow5PairApprox q (zigSmallComputeInvPow5 q) :=
          fun q hq => zigSmallInvPow5PairApprox q (by omega)
        have hinvUp : ∀ q : Nat, q ≤ 290 →
            zigInvPow5PairUp q (zigSmallComputeInvPow5 q) :=
          fun q hq => zigSmallInvPow5PairUp_used q hq
        have hb := rawBounds_of_pos zigSmallComputeInvPow5 zigSmallComputePow5
          hinv hinvUp d he2 he2le hm2lt hmm hm2pos
        have hb' : ZigStep3RawBounds iv P D L C U := by
          simpa [iv, P, D, L, C, U, he2, zigRyu64SmallBackend] using hb
        have hvmt : iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm := by
          intro hfl
          have hfl' : (zigStep3Finite
              (zigRyu64BackendMk zigSmallComputeInvPow5 zigSmallComputePow5) d
              ).vmIsTrailingZeros = true := by
            simpa [iv, zigRyu64SmallBackend] using hfl
          have h := rawBounds_of_pos_vmTrailing_le
            zigSmallComputeInvPow5 zigSmallComputePow5 hinv hinvUp
            d he2 he2le hm2lt hmm hm2pos hfl'
          simpa [iv, P, D, L, C, U, he2, zigRyu64SmallBackend] using h
        exact hgrid_all hb' hvmt
      · have he2ge : -1076 ≤ d.e2 := he2b.1
        have hb := rawBounds_of_neg zigSmallComputeInvPow5 zigSmallComputePow5
          zigSmallPow5PairApprox zigSmallPow5PairUp_small
          d he2 he2ge hm2lt hmm hm2pos
        have hb' : ZigStep3RawBounds iv P D L C U := by
          simpa [iv, P, D, L, C, U, he2, zigRyu64SmallBackend] using hb
        have hvmt : iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm := by
          intro hfl
          have hfl' : (zigStep3Finite
              (zigRyu64BackendMk zigSmallComputeInvPow5 zigSmallComputePow5) d
              ).vmIsTrailingZeros = true := by
            simpa [iv, zigRyu64SmallBackend] using hfl
          have h := rawBounds_of_neg_vmTrailing_le
            zigSmallComputeInvPow5 zigSmallComputePow5
            zigSmallPow5PairApprox zigSmallPow5PairUp_small
            d he2 he2ge hm2lt hmm hm2pos hfl'
          simpa [iv, P, D, L, C, U, he2, zigRyu64SmallBackend] using h
        exact hgrid_all hb' hvmt
  obtain ⟨hm1, hlo, hhi, hloStrict, hUpperEq⟩ := hgrid
  refine ⟨hm1, ?_⟩
  have hLtrue_le : 4 * d.m2 - 1 - zigTrueMmShift d ≤ L := by
    dsimp only [L]; omega
  unfold ExactBinary64IntervalContains
  dsimp only
  change (exactRatLt
        (exactBinaryScaled (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2)
        (exactDecimalValue m e) ∧
      exactRatLt (exactDecimalValue m e)
        (exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2)) ∨
    (exactRatEq
        (exactBinaryScaled (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2)
        (exactDecimalValue m e) ∧ d.acceptBounds = true) ∨
    (exactRatEq
        (exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2)
        (exactDecimalValue m e) ∧ d.acceptBounds = true)
  by_cases he2 : 0 ≤ d.e2
  · let q := zigPosStep3Q d.e2.toNat
    have he10 : iv.e10 = (q : Int) := by
      have hq : zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) =
          q := zigPosLog_eq_Step3Q d he2
      dsimp only [iv, zigStep3Finite]
      rw [if_pos he2]
      dsimp only
      rw [hq]
    have heeq : e = (q : Int) + (fin.removed : Int) := by
      dsimp only [e]
      rw [he10]
    have h2eq : d.e2 = (d.e2.toNat : Int) :=
      (Int.toNat_of_nonneg he2).symm
    have hloQ : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat ≤
        m * 10 ^ fin.removed * 10 ^ q := by
      have hloP : L * 2 ^ d.e2.toNat ≤ m * 10 ^ fin.removed * D := by
        simpa [P, D, he2] using hlo
      have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_pos he2]
      have hloL : L * 2 ^ d.e2.toNat ≤ m * 10 ^ fin.removed * 10 ^ q := by
        simpa [hDq] using hloP
      exact Nat.le_trans (Nat.mul_le_mul_right _ hLtrue_le) hloL
    have hhiQ : m * 10 ^ fin.removed * 10 ^ q ≤
        U * 2 ^ d.e2.toNat := by
      simpa [P, D, he2] using hhi
    have hmul10 : m * 10 ^ fin.removed * 10 ^ q =
        m * 10 ^ (q + fin.removed) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hloN : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat ≤
        m * 10 ^ (q + fin.removed) := by
      have : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat ≤
          m * 10 ^ fin.removed * 10 ^ q := hloQ
      rw [hmul10] at this
      exact this
    have hhiN : m * 10 ^ (q + fin.removed) ≤ U * 2 ^ d.e2.toNat := by
      have : m * 10 ^ fin.removed * 10 ^ q ≤ U * 2 ^ d.e2.toNat := hhiQ
      rw [hmul10] at this
      exact this
    rw [h2eq, heeq]
    by_cases hstrictL : (4 * d.m2 - 1 - zigTrueMmShift d) *
        2 ^ d.e2.toNat < m * 10 ^ (q + fin.removed)
    · by_cases hstrictU : m * 10 ^ (q + fin.removed) <
          U * 2 ^ d.e2.toNat
      · left
        constructor
        · exact (exactRatLt_pos_binary_decimal_iff
            (4 * d.m2 - 1 - zigTrueMmShift d) m d.e2.toNat
            q fin.removed).mpr hstrictL
        · exact (exactRatLt_pos_decimal_binary_iff U m d.e2.toNat
            q fin.removed).mpr hstrictU
      · right; right
        have heqU : m * 10 ^ (q + fin.removed) =
            U * 2 ^ d.e2.toNat :=
          Nat.le_antisymm hhiN (Nat.le_of_not_lt hstrictU)
        constructor
        · exact exactRatEq_pos_binary_decimal_of_eq U m d.e2.toNat
            q fin.removed heqU.symm
        · have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_pos he2]
          have hPq : P = 2 ^ d.e2.toNat := by
            dsimp only [P]; rw [if_pos he2]
          have hEq : m * 10 ^ fin.removed * D = U * P := by
            rw [hDq, hPq, hmul10]
            exact heqU
          have hivacc := hUpperEq hEq
          have hiv_eq : iv.acceptBounds = d.acceptBounds :=
            zigStep3Finite_acceptBounds_eq t d
          rw [hiv_eq] at hivacc
          exact hivacc
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat =
          m * 10 ^ (q + fin.removed) :=
        Nat.le_antisymm hloN (Nat.le_of_not_lt hstrictL)
      constructor
      · exact exactRatEq_pos_binary_decimal_of_eq
          (4 * d.m2 - 1 - zigTrueMmShift d) m d.e2.toNat
          q fin.removed heqL
      · apply Classical.byContradiction
        intro hnot
        have hfalse : d.acceptBounds = false := by
          cases hb : d.acceptBounds with
          | false => rfl
          | true => exact absurd hb hnot
        have hivfalse : iv.acceptBounds = false := by
          have hiv_eq : iv.acceptBounds = d.acceptBounds :=
            zigStep3Finite_acceptBounds_eq t d
          rw [hiv_eq, hfalse]
        have hstrict := hloStrict hivfalse
        have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_pos he2]
        have hPq : P = 2 ^ d.e2.toNat := by
          dsimp only [P]; rw [if_pos he2]
        rw [hDq, hPq] at hstrict
        have hleT : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat ≤
            L * 2 ^ d.e2.toNat := Nat.mul_le_mul_right _ hLtrue_le
        have hstrictT : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat <
            m * 10 ^ fin.removed * 10 ^ q :=
          Nat.lt_of_le_of_lt hleT hstrict
        have heqM : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat =
            m * 10 ^ fin.removed * 10 ^ q := by
          rw [heqL, ← hmul10]
        rw [heqM] at hstrictT
        exact Nat.lt_irrefl _ hstrictT
  · let nabs := (-d.e2).toNat
    let q := zigNegStep3Q nabs
    have hncast : (nabs : Int) = -d.e2 := Int.toNat_of_nonneg (by omega)
    have he10 : iv.e10 = (q : Int) + d.e2 := by
      have hq : zigLog10Pow5 (-d.e2).toNat -
          (if 1 < -d.e2 then 1 else 0) = q := zigNegLog_eq_Step3Q d he2
      dsimp only [iv, zigStep3Finite]
      rw [if_neg he2]
      dsimp only
      rw [hq]
    have heeq : e = (q : Int) - (nabs : Int) + (fin.removed : Int) := by
      dsimp only [e]
      rw [he10]
      omega
    have hloQ : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs ≤
        m * 10 ^ fin.removed * 10 ^ q := by
      have hloP : L * 5 ^ nabs ≤ m * 10 ^ fin.removed * D := by
        simpa [P, D, L, he2, nabs] using hlo
      have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_neg he2]
      have hloL : L * 5 ^ nabs ≤ m * 10 ^ fin.removed * 10 ^ q := by
        simpa [hDq] using hloP
      exact Nat.le_trans (Nat.mul_le_mul_right _ hLtrue_le) hloL
    have hhiQ : m * 10 ^ fin.removed * 10 ^ q ≤
        U * 5 ^ nabs := by
      simpa [P, D, U, he2, nabs] using hhi
    have hmul10 : m * 10 ^ fin.removed * 10 ^ q =
        m * 10 ^ (q + fin.removed) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hloN : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs ≤
        m * 10 ^ (q + fin.removed) := by
      have : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs ≤
          m * 10 ^ fin.removed * 10 ^ q := hloQ
      rw [hmul10] at this
      exact this
    have hhiN : m * 10 ^ (q + fin.removed) ≤ U * 5 ^ nabs := by
      have : m * 10 ^ fin.removed * 10 ^ q ≤ U * 5 ^ nabs := hhiQ
      rw [hmul10] at this
      exact this
    have hdneg : d.e2 < 0 := by omega
    have hNpos : 0 < nabs := by omega
    have hd : d.e2 = -(nabs : Int) := by omega
    rw [hd, heeq]
    by_cases hstrictL : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs <
        m * 10 ^ (q + fin.removed)
    · by_cases hstrictU : m * 10 ^ (q + fin.removed) <
          U * 5 ^ nabs
      · left
        constructor
        · exact exactRatLt_neg_binary_decimal_of_lt
            (4 * d.m2 - 1 - zigTrueMmShift d) m nabs q fin.removed
            hNpos hstrictL
        · exact exactRatLt_neg_decimal_binary_of_lt U m nabs q fin.removed
            hNpos hstrictU
      · right; right
        have heqU : m * 10 ^ (q + fin.removed) = U * 5 ^ nabs :=
          Nat.le_antisymm hhiN (Nat.le_of_not_lt hstrictU)
        constructor
        · exact exactRatEq_neg_binary_decimal_of_eq U m nabs
            q fin.removed hNpos heqU.symm
        · have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_neg he2]
          have hPq : P = 5 ^ nabs := by
            dsimp only [P]; rw [if_neg he2]
          have hEq : m * 10 ^ fin.removed * D = U * P := by
            rw [hDq, hPq, hmul10]
            exact heqU
          have hivacc := hUpperEq hEq
          have hiv_eq : iv.acceptBounds = d.acceptBounds :=
            zigStep3Finite_acceptBounds_eq t d
          rw [hiv_eq] at hivacc
          exact hivacc
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs =
          m * 10 ^ (q + fin.removed) :=
        Nat.le_antisymm hloN (Nat.le_of_not_lt hstrictL)
      constructor
      · exact exactRatEq_neg_binary_decimal_of_eq
          (4 * d.m2 - 1 - zigTrueMmShift d) m nabs q fin.removed
          hNpos heqL
      · apply Classical.byContradiction
        intro hnot
        have hfalse : d.acceptBounds = false := by
          cases hb : d.acceptBounds with
          | false => rfl
          | true => exact absurd hb hnot
        have hivfalse : iv.acceptBounds = false := by
          have hiv_eq : iv.acceptBounds = d.acceptBounds :=
            zigStep3Finite_acceptBounds_eq t d
          rw [hiv_eq, hfalse]
        have hstrict := hloStrict hivfalse
        have hDq : D = 10 ^ q := by dsimp only [D]; rw [if_neg he2]
        have hPq : P = 5 ^ nabs := by
          dsimp only [P]; rw [if_neg he2]
        rw [hDq, hPq] at hstrict
        have hleT : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs ≤
            L * 5 ^ nabs := Nat.mul_le_mul_right _ hLtrue_le
        have hstrictT : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs <
            m * 10 ^ fin.removed * 10 ^ q :=
          Nat.lt_of_le_of_lt hleT hstrict
        have heqM : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs =
            m * 10 ^ fin.removed * 10 ^ q := by
          rw [heqL, ← hmul10]
        rw [heqM] at hstrictT
        exact Nat.lt_irrefl _ hstrictT

theorem zigRyuDecimalModel_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuDecimalModel t :=
  zigRyuDecimalModel_of_interval_proved t ht
    (zigRyuExactIntervalContainment_proved t ht)
    floatModelOfScientificInterval_proved

theorem zigRyuShortestDecimal_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuShortestDecimal t :=
  zigRyuShortestDecimal_of_interval_grid t ht
    (zigRyuExactIntervalContainment_proved t ht)
    floatModelOfScientificInterval_proved
    (zigRyuShortestGrid_proved t ht
      (zigRyuExactIntervalContainment_proved t ht))

theorem zigRenderScientific_scientificSpec_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) (f : Float)
    (hfin : Float.isFinite f = true) :
    ScientificRenderSpec (zigRenderScientific t f) f := by
  rcases ht with rfl | rfl
  · exact zigRenderScientific_scientificSpec_of_shape
      zigRyu64FullBackend_shape
      (fun bits h => (zigBinaryToDecimalF64_mantissa_bound_backends bits h).1)
      (zigRyuDecimalModel_proved zigRyu64FullBackend (Or.inl rfl))
      (zigRyuShortestDecimal_proved zigRyu64FullBackend (Or.inl rfl)) hfin
  · exact zigRenderScientific_scientificSpec_of_shape
      zigRyu64SmallBackend_shape
      (fun bits h => (zigBinaryToDecimalF64_mantissa_bound_backends bits h).2)
      (zigRyuDecimalModel_proved zigRyu64SmallBackend (Or.inr rfl))
      (zigRyuShortestDecimal_proved zigRyu64SmallBackend (Or.inr rfl)) hfin

#print axioms zigRyuExactIntervalContainment_proved
#print axioms zigRyuDecimalModel_proved
#print axioms zigRyuShortestDecimal_proved
#print axioms zigBinaryToDecimalF64_mantissa_bound_backends
#print axioms zigRenderScientific_scientificSpec_proved

end Zjson.Theory.ZigSubset.Encoder
