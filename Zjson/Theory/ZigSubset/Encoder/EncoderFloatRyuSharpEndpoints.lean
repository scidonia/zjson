/-
Exact-floor endpoint theorems for the concrete Step-3 table approximations,
built from the Farey floor-sharpness certificates and the concrete pow5
floor-range facts.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTableCertMaster
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTablePow5Range
set_option autoImplicit false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1000
set_option maxRecDepth 1000000
namespace Zjson.Theory.ZigSubset.Encoder

private theorem mul3 (a b c : Nat) : (a * b) * c = (a * c) * b := by
  ac_rfl

private theorem mul4swap (a b c d : Nat) :
    (a * b) * (c * d) = (a * d) * (b * c) := by
  ac_rfl

private theorem nat_lt_div_succ_mul' (n d : Nat) (hd : 0 < d) :
    n < (n / d + 1) * d := by
  have hm := Nat.mod_lt n hd
  have hdec := Nat.div_add_mod n d
  rw [Nat.mul_comm] at hdec
  have h1 : (n / d + 1) * d = (n / d) * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  omega

theorem nat_div_le_div_of_cross_le (a b c d : Nat) (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have hdiv := Nat.div_mul_le_self a b
  have hmul : (a / b) * d * b ≤ c * b := by
    calc (a / b) * d * b = ((a / b) * b) * d := by ac_rfl
      _ ≤ a * d := Nat.mul_le_mul_right d hdiv
      _ ≤ c * b := h
  exact (Nat.mul_le_mul_right_iff hb).mp hmul

private theorem ten_pow_factor (q : Nat) : 10 ^ q = 2 ^ q * 5 ^ q := by
  rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]

private theorem pos_identity (e : Nat) (he : e ≤ 969) :
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    (2 ^ (124 + zigPow5Bits q)) * 10 ^ q =
      2 ^ e * 5 ^ q * 2 ^ j := by
  dsimp only
  rw [ten_pow_factor]
  have hle : e ≤ zigPosStep3Q e + 124 + zigPow5Bits (zigPosStep3Q e) := by
    have hj := (zigPosStep3J_bounds e he).1
    unfold zigPosStep3J at hj
    omega
  calc
    2 ^ (124 + zigPow5Bits (zigPosStep3Q e)) *
        (2 ^ zigPosStep3Q e * 5 ^ zigPosStep3Q e)
      = (2 ^ (124 + zigPow5Bits (zigPosStep3Q e)) * 2 ^ zigPosStep3Q e) *
          5 ^ zigPosStep3Q e := (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ ((124 + zigPow5Bits (zigPosStep3Q e)) + zigPosStep3Q e) *
          5 ^ zigPosStep3Q e := by
        rw [← Nat.pow_add]
    _ = 2 ^ (e + zigPosStep3J e) * 5 ^ zigPosStep3Q e := by
        have hexp : (124 + zigPow5Bits (zigPosStep3Q e)) + zigPosStep3Q e =
            e + zigPosStep3J e := by
          unfold zigPosStep3J
          omega
        rw [hexp]
    _ = 2 ^ e * 5 ^ zigPosStep3Q e * 2 ^ zigPosStep3J e := by
        rw [Nat.pow_add]
        exact mul3 (2 ^ e) (2 ^ zigPosStep3J e) (5 ^ zigPosStep3Q e)

private theorem neg_identity (n : Nat) (hn : n ≤ 1076) :
    let q := zigNegStep3Q n
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    (5 ^ i * 2 ^ 125) * 10 ^ q = 5 ^ n * 2 ^ zigPow5Bits i * 2 ^ j := by
  dsimp only
  rw [ten_pow_factor]
  have hqle : zigNegStep3Q n ≤ n := zigNegStep3Q_le_self n hn
  have hiq : zigNegStep3I n + zigNegStep3Q n = n := by
    change n - zigNegStep3Q n + zigNegStep3Q n = n
    exact Nat.sub_add_cancel hqle
  have hlepb : zigPow5Bits (zigNegStep3I n) ≤ zigNegStep3Q n + 125 := by
    simpa using zigNegStep3_shifts_le n hn
  have hexp : 125 + zigNegStep3Q n =
      zigPow5Bits (zigNegStep3I n) + zigNegStep3J n := by
    have hcomm : 125 + zigNegStep3Q n = zigNegStep3Q n + 125 := by omega
    rw [hcomm]
    unfold zigNegStep3J
    exact (Nat.add_sub_cancel' hlepb).symm
  calc
    (5 ^ zigNegStep3I n * 2 ^ 125) *
        (2 ^ zigNegStep3Q n * 5 ^ zigNegStep3Q n)
      = (5 ^ zigNegStep3I n * 5 ^ zigNegStep3Q n) *
          (2 ^ 125 * 2 ^ zigNegStep3Q n) :=
        mul4swap (5 ^ zigNegStep3I n) (2 ^ 125) (2 ^ zigNegStep3Q n) (5 ^ zigNegStep3Q n)
    _ = 5 ^ (zigNegStep3I n + zigNegStep3Q n) * 2 ^ (125 + zigNegStep3Q n) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
    _ = 5 ^ n * 2 ^ (125 + zigNegStep3Q n) := by rw [hiq]
    _ = 5 ^ n * 2 ^ (zigPow5Bits (zigNegStep3I n) + zigNegStep3J n) := by
        rw [hexp]
    _ = 5 ^ n * 2 ^ zigPow5Bits (zigNegStep3I n) * 2 ^ zigNegStep3J n := by
        rw [Nat.pow_add]
        exact (Nat.mul_assoc _ _ _).symm

theorem zigPosPairExactFloor
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q ≤ 290 → zigInvPow5PairApprox q (inv q))
    (hinvUp : ∀ q : Nat, q ≤ 290 → zigInvPow5PairUp q (inv q))
    (e : Nat) (he : e ≤ 969) (m : Nat) (hmpos : 0 < m)
    (hm : m ≤ zigTableCertN) :
    (m * zigPairValue (inv (zigPosStep3Q e))) / 2 ^ zigPosStep3J e =
      (m * 2 ^ e) / 10 ^ zigPosStep3Q e := by
  let q := zigPosStep3Q e
  let j := zigPosStep3J e
  let A := 2 ^ (124 + zigPow5Bits q)
  let B := 5 ^ q
  let M := 2 ^ j
  let D := 10 ^ q
  let P := 2 ^ e
  let V := zigPairValue (inv q)
  have hq290 : q ≤ 290 := zigPosStep3Q_le_290 e he
  have hqlt : q < 342 := by omega
  have hpair := hinv q hq290
  have hup := hinvUp q hq290
  have hBpos : 0 < B := Nat.pow_pos (by decide : 0 < 5)
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hDpos : 0 < D := Nat.pow_pos (by decide : 0 < 10)
  have hdivA : A / B * B ≤ A := Nat.div_mul_le_self A B
  have hdivAlt : A < (A / B + 1) * B := nat_lt_div_succ_mul' A B hBpos
  have hup1 : A ≤ V * B := hup.1
  have hup2 : V * B ≤ A + B := hup.2
  have hq0leV : A / B ≤ V := by
    apply Classical.byContradiction
    intro hnot
    have hlt : V < A / B := Nat.lt_of_not_le hnot
    have : V * B < (A / B) * B :=
      Nat.mul_lt_mul_of_pos_right hlt hBpos
    omega
  have hVleq : V ≤ A / B + 1 := by
    apply Classical.byContradiction
    intro hnot
    have hlt : A / B + 1 < V := Nat.lt_of_not_le hnot
    have hge : (A / B + 2) * B ≤ V * B := by
      have h2 : A / B + 2 ≤ V := by omega
      exact Nat.mul_le_mul_right B h2
    have hlt2 : (A / B + 2) * B = (A / B + 1) * B + B := by
      have hsucc : A / B + 2 = (A / B + 1) + 1 := by omega
      rw [hsucc, Nat.add_mul, Nat.one_mul]
    have : A + B < (A / B + 2) * B := by omega
    omega
  have hcases : V = A / B ∨ V = A / B + 1 := by omega
  have hID : A * D = P * B * M := by
    simpa only [A, B, D, M, P, q, j] using pos_identity e he
  have hQ : (m * A) / (B * M) = (m * P) / D := by
    apply nat_div_eq_of_cross_eq _ _ _ _ (Nat.mul_pos hBpos hMpos) hDpos
    calc
      (m * A) * D = m * (A * D) := by ac_rfl
      _ = m * (P * B * M) := by rw [hID]
      _ = (m * P) * (B * M) := by ac_rfl
  rcases hcases with hVq | hVq
  · have hAeq : A = (A / B) * B := by
      apply Nat.le_antisymm _ hdivA
      have hle : A ≤ (A / B) * B := by
        simpa [hVq] using hup1
      exact hle
    have hqID : (A / B) * B * D = P * B * M := by
      have h := hID
      rwa [hAeq] at h
    have hcancel : (A / B) * D = P * M := by
      have hmul : ((A / B) * D) * B = (P * M) * B := by
        calc
          ((A / B) * D) * B = ((A / B) * B) * D := by ac_rfl
          _ = P * B * M := hqID
          _ = (P * M) * B := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_right hBpos hmul
    have hcross : (m * (A / B)) * D = (m * P) * M := by
      calc
        (m * (A / B)) * D = m * ((A / B) * D) := by ac_rfl
        _ = m * (P * M) := by rw [hcancel]
        _ = (m * P) * M := by ac_rfl
    have hdiv := nat_div_eq_of_cross_eq (m * (A / B)) M (m * P) D
      hMpos hDpos hcross
    have hR : (m * V) / M = (m * (A / B)) / M := by rw [hVq]
    exact hR.trans hdiv
  · have hsharp : (m * (A / B + 1)) / M ≤ (m * A) / (B * M) :=
      zigPosSharp_all e he m hmpos hm
    have hmono : (m * A) / (B * M) ≤ (m * (A / B + 1)) / M := by
      have hle : A ≤ (A / B + 1) * B := by
        have hlt := nat_lt_div_succ_mul' A B hBpos
        omega
      have hcross : (m * A) * M ≤ (m * (A / B + 1)) * (B * M) := by
        calc
          (m * A) * M = m * (A * M) := by ac_rfl
          _ ≤ m * (((A / B + 1) * B) * M) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right M hle)
          _ = (m * (A / B + 1)) * (B * M) := by ac_rfl
      exact nat_div_le_div_of_cross_le (m * A) (B * M)
        (m * (A / B + 1)) M (Nat.mul_pos hBpos hMpos) hMpos hcross
    have hEq : (m * (A / B + 1)) / M = (m * A) / (B * M) :=
      Nat.le_antisymm hsharp hmono
    have hgoal : (m * V) / M = (m * (A / B + 1)) / M := by rw [hVq]
    exact hgoal.trans (hEq.trans hQ)

theorem zigNegPairExactFloor
    (n : Nat) (hn : 1 ≤ n) (hnle : n ≤ 1076)
    (m : Nat) (hmpos : 0 < m) (hm : m ≤ zigTableCertN)
    (V : Nat)
    (hVlo : (5 ^ zigNegStep3I n * 2 ^ 125) / 2 ^ zigPow5Bits (zigNegStep3I n) ≤ V)
    (hVhi : V ≤ (5 ^ zigNegStep3I n * 2 ^ 125) /
      2 ^ zigPow5Bits (zigNegStep3I n) + 1) :
    (m * V) / 2 ^ zigNegStep3J n =
      (m * 5 ^ n) / 10 ^ zigNegStep3Q n := by
  let q := zigNegStep3Q n
  let i := zigNegStep3I n
  let j := zigNegStep3J n
  let A := 5 ^ i * 2 ^ 125
  let B := 2 ^ zigPow5Bits i
  let M := 2 ^ j
  let D := 10 ^ q
  let P := 5 ^ n
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hDpos : 0 < D := Nat.pow_pos (by decide : 0 < 10)
  have hq0 : A / B = (5 ^ zigNegStep3I n * 2 ^ 125) /
      2 ^ zigPow5Bits (zigNegStep3I n) := rfl
  have hcases : V = A / B ∨ V = A / B + 1 := by
    rw [hq0]
    omega
  have hID : A * D = P * B * M := by
    simpa only [A, B, D, M, P, q, i, j] using neg_identity n hnle
  have hQ : (m * A) / (B * M) = (m * P) / D := by
    apply nat_div_eq_of_cross_eq _ _ _ _ (Nat.mul_pos hBpos hMpos) hDpos
    calc
      (m * A) * D = m * (A * D) := by ac_rfl
      _ = m * (P * B * M) := by rw [hID]
      _ = (m * P) * (B * M) := by ac_rfl
  rcases hcases with hVq | hVq
  · have hdown := zigNegSharp_down_all n hn (by omega) m hmpos hm
    have hmono : (m * (A / B)) / M ≤ (m * A) / (B * M) := by
      have hdivB : A / B * B ≤ A := Nat.div_mul_le_self A B
      have hcross : (m * (A / B)) * (B * M) ≤ (m * A) * M := by
        calc
          (m * (A / B)) * (B * M) = (m * ((A / B) * B)) * M := by ac_rfl
          _ ≤ (m * A) * M := Nat.mul_le_mul_right M
            (Nat.mul_le_mul_left m hdivB)
      exact nat_div_le_div_of_cross_le (m * (A / B)) M (m * A) (B * M)
        hMpos (Nat.mul_pos hBpos hMpos) hcross
    -- hdown has (m*A)/(B*M) ≤ (m*(A/B))/M
    have hEq : (m * (A / B)) / M = (m * A) / (B * M) :=
      Nat.le_antisymm hmono (by
        -- hdown, with q definitional
        simpa only [A, B, M, q, i, j] using hdown)
    have hgoal : (m * V) / M = (m * (A / B)) / M := by rw [hVq]
    exact hgoal.trans (hEq.trans hQ)
  · have hup := zigNegSharp_up_all n hn (by omega) m hmpos hm
    have hmono : (m * A) / (B * M) ≤ (m * (A / B + 1)) / M := by
      have hle : A ≤ (A / B + 1) * B := by
        have hdivAlt : A < (A / B + 1) * B :=
          nat_lt_div_succ_mul' A B hBpos
        omega
      have hcross : (m * A) * M ≤ (m * (A / B + 1)) * (B * M) := by
        calc
          (m * A) * M = m * (A * M) := by ac_rfl
          _ ≤ m * (((A / B + 1) * B) * M) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right M hle)
          _ = (m * (A / B + 1)) * (B * M) := by ac_rfl
      exact nat_div_le_div_of_cross_le (m * A) (B * M) (m * (A / B + 1)) M
        (Nat.mul_pos hBpos hMpos) hMpos hcross
    have hup' : (m * (A / B + 1)) / M ≤ (m * A) / (B * M) := by
      simpa only [A, B, M, q, i, j] using hup
    have hEq : (m * (A / B + 1)) / M = (m * A) / (B * M) :=
      Nat.le_antisymm hup' hmono
    have hgoal : (m * V) / M = (m * (A / B + 1)) / M := by rw [hVq]
    exact hgoal.trans (hEq.trans hQ)

end Zjson.Theory.ZigSubset.Encoder
