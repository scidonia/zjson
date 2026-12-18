/-
Kernel-checked Ryu binary64 table approximation bounds and the `mulShift64`
exact-floor error comparison.

Every used `FLOAT64_POW5_SPLIT`/`FLOAT64_POW5_INV_SPLIT` entry and both small
table computations are checked against their exact scaled-power value with the
single-unit error interval (`zigPairApproxBool`).  `zigMulShift64_eq_floor_of_range`
turns the pinned `mulShift64` into the exact natural floor once the shift lies
in `[118, 125]`, the pair value is in `[2^124, 2^126)`, and `m < 2^55`; and
`nat_div_floor_bounds_of_pair` converts a single-unit table error into a
one-unit floor comparison against `(m * P) / D` when the exact rational identity
`A * D = P * B * 2^j` holds with `m < 2^j`, `0 < m`, `0 < B`, `0 < D`.  It also
exports the Step-3 index, shift and
scale-range bounds (`zigPosStep3Q`, `zigPosStep3J`, `zigNegStep3Q`,
`zigNegStep3I`, `zigNegStep3J`) consumed by `EncoderFloatRyuInterval`, where
the Step-3/Step-4 endpoint and mantissa theorems live.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTables

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Table approximation predicates -/

/-- A pair value `V` approximates the exact rational `A / B` within one unit,
together with the shared `[2^124, 2^126)` scale range. -/
def ZigPairApprox (A B : Nat) (p : ZigU64Pair) : Prop :=
  ZigPairInRange p ∧
    ((A ≤ zigPairValue p * B ∧ zigPairValue p * B ≤ A + B) ∨
      (zigPairValue p * B < A ∧ A ≤ (zigPairValue p + 1) * B))

def zigPairApproxBool (A B : Nat) (p : ZigU64Pair) : Bool :=
  zigPairInRangeBool p &&
    (if decide (A ≤ zigPairValue p * B) then
      decide (zigPairValue p * B ≤ A + B)
     else
      decide (A ≤ (zigPairValue p + 1) * B))

theorem zigPairApproxBool_eq_true_iff (A B : Nat) (p : ZigU64Pair) :
    zigPairApproxBool A B p = true ↔ ZigPairApprox A B p := by
  unfold zigPairApproxBool ZigPairApprox
  rw [Bool.and_eq_true, zigPairInRangeBool_eq_true_iff]
  by_cases h : A ≤ zigPairValue p * B
  · have hif : (if decide (A ≤ zigPairValue p * B) then
        decide (zigPairValue p * B ≤ A + B)
      else decide (A ≤ (zigPairValue p + 1) * B)) = true ↔
        zigPairValue p * B ≤ A + B := by
      simp [h]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨hp, Or.inl ⟨h, hif.mp h2⟩⟩
    · rintro ⟨hp, hc⟩
      rcases hc with hc | ⟨hlt, _⟩
      · exact ⟨hp, hif.mpr hc.2⟩
      · exact absurd h (Nat.not_le_of_gt hlt)
  · have hlt : zigPairValue p * B < A := (Nat.not_le).mp h
    have hif : (if decide (A ≤ zigPairValue p * B) then
        decide (zigPairValue p * B ≤ A + B)
      else decide (A ≤ (zigPairValue p + 1) * B)) = true ↔
        A ≤ (zigPairValue p + 1) * B := by
      simp [h]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨hp, Or.inr ⟨hlt, hif.mp h2⟩⟩
    · rintro ⟨hp, hc⟩
      rcases hc with hc | ⟨_, hle⟩
      · exact False.elim (absurd hc.1 h)
      · exact ⟨hp, hif.mpr hle⟩

/-- The scaled `POW5_SPLIT` table entry at index `i` approximates
`5^i * 2^(125 - pow5Bits i)`. -/
def zigPow5PairApprox (i : Nat) (p : ZigU64Pair) : Prop :=
  ZigPairApprox (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) p

def zigPow5PairApproxBool (i : Nat) (p : ZigU64Pair) : Bool :=
  zigPairApproxBool (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) p

/-- The scaled `POW5_INV_SPLIT` table entry at index `q` approximates
`2^(124 + pow5Bits q) / 5^q`. -/
def zigInvPow5PairApprox (q : Nat) (p : ZigU64Pair) : Prop :=
  ZigPairApprox (2 ^ (124 + zigPow5Bits q)) (5 ^ q) p

def zigInvPow5PairApproxBool (q : Nat) (p : ZigU64Pair) : Bool :=
  zigPairApproxBool (2 ^ (124 + zigPow5Bits q)) (5 ^ q) p

private theorem list_all_range_of_lt_true {n : Nat} {f : Nat → Bool}
    (h : (List.range n).all f = true) {i : Nat} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem zigFullPow5PairApprox :
    ∀ i : Nat, i < 326 → zigPow5PairApprox i (zigFullComputePow5 i) := by
  have h : (List.range 326).all
      (fun i => zigPow5PairApproxBool i (zigFullComputePow5 i)) = true := by
    decide
  intro i hi
  exact (zigPairApproxBool_eq_true_iff _ _ _).mp
    (list_all_range_of_lt_true h hi)

theorem zigSmallPow5PairApprox :
    ∀ i : Nat, i < 326 → zigPow5PairApprox i (zigSmallComputePow5 i) := by
  have h : (List.range 326).all
      (fun i => zigPow5PairApproxBool i (zigSmallComputePow5 i)) = true := by
    decide
  intro i hi
  exact (zigPairApproxBool_eq_true_iff _ _ _).mp
    (list_all_range_of_lt_true h hi)

theorem zigFullInvPow5PairApprox :
    ∀ q : Nat, q < 342 → zigInvPow5PairApprox q (zigFullComputeInvPow5 q) := by
  have h : (List.range 342).all
      (fun q => zigInvPow5PairApproxBool q (zigFullComputeInvPow5 q)) = true := by
    decide
  intro q hq
  exact (zigPairApproxBool_eq_true_iff _ _ _).mp
    (list_all_range_of_lt_true h hq)

theorem zigSmallInvPow5PairApprox :
    ∀ q : Nat, q < 342 → zigInvPow5PairApprox q (zigSmallComputeInvPow5 q) := by
  have h : (List.range 342).all
      (fun q => zigInvPow5PairApproxBool q (zigSmallComputeInvPow5 q)) = true := by
    decide
  intro q hq
  exact (zigPairApproxBool_eq_true_iff _ _ _).mp
    (list_all_range_of_lt_true h hq)

/-! ## Exact `mulShift64` floor and pair error comparison -/

/-- On the Ryu shift range `118 ≤ j ≤ 125` with pair value in
`[2^124, 2^126)` and multiplier below `2^55`, the `u64` cast in `mulShift64`
does not wrap and the result is the exact natural floor. -/
theorem zigMulShift64_eq_floor_of_range (m : Nat) (p : ZigU64Pair) (j : Nat)
    (hj118 : 118 ≤ j) (hj125 : j ≤ 125)
    (hp : 2 ^ 124 ≤ zigPairValue p ∧ zigPairValue p < 2 ^ 126)
    (hm : m < 2 ^ 55) :
    zigMulShift64 m p (j : Int) =
      (m * zigPairValue p) / 2 ^ j := by
  obtain ⟨lo, hi⟩ := p
  have hj128 : j < 128 := by omega
  have hk : j - 64 < 64 := by omega
  have hpair := zigMulShift64_pairValue m lo hi (j - 64) hk
  have hjEq : ((64 + (j - 64) : Nat) : Int) = (j : Int) := by omega
  have hpowEq : 64 + (j - 64) = j := by omega
  rw [hjEq] at hpair
  have hV : zigPairValue (lo, hi) = lo + hi * 2 ^ 64 := rfl
  rw [hV] at hp ⊢
  have hprod : m * (lo + hi * 2 ^ 64) < 2 ^ (55 + 126) := by
    have hmle : m ≤ 2 ^ 55 - 1 := Nat.le_sub_one_of_lt hm
    have hVle : lo + hi * 2 ^ 64 ≤ 2 ^ 126 - 1 := Nat.le_sub_one_of_lt hp.2
    have hmul : m * (lo + hi * 2 ^ 64) ≤
        (2 ^ 55 - 1) * (2 ^ 126 - 1) := Nat.mul_le_mul hmle hVle
    have hconst : (2 ^ 55 - 1) * (2 ^ 126 - 1) < 2 ^ (55 + 126) := by decide
    exact Nat.lt_of_le_of_lt hmul hconst
  have hlt64 : (m * (lo + hi * 2 ^ 64)) / 2 ^ j < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)]
    have hp1 : (2 : Nat) ^ 64 * 2 ^ j = 2 ^ (64 + j) := by
      rw [← Nat.pow_add]
    rw [hp1]
    have hj118' : 55 + 126 < 64 + j := by omega
    exact Nat.lt_of_lt_of_le hprod
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [hpair, hpowEq, Nat.mod_eq_of_lt hlt64]

/-- The one-unit table error translates to an exact-floor comparison against
`(m * P) / D` whenever `A * D = P * B * 2^j`, `m < 2^j`, `0 < m`, `0 < B`
and `0 < D`. -/
theorem nat_div_floor_bounds_of_pair
    (m A B V j P D : Nat)
    (hm0 : 0 < m)
    (hB : 0 < B) (hD : 0 < D) (hmj : m < 2 ^ j)
    (hID : A * D = P * B * 2 ^ j)
    (hpair : (A ≤ V * B ∧ V * B ≤ A + B) ∨
      (V * B < A ∧ A ≤ (V + 1) * B)) :
    let qN := (m * P) / D
    let R := (m * V) / 2 ^ j
    ((A ≤ V * B ∧ V * B ≤ A + B) → qN ≤ R ∧ R ≤ qN + 1) ∧
      ((V * B < A ∧ A ≤ (V + 1) * B) → qN - 1 ≤ R ∧ R ≤ qN) := by
  intro qN R
  have hpowPos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hmulD : qN * D ≤ m * P := Nat.div_mul_le_self (m * P) D
  have hltD : m * P < (qN + 1) * D := by
    have hmod := Nat.mod_lt (m * P) hD
    have hdiv := Nat.div_add_mod (m * P) D
    have h1 : m * P = qN * D + (m * P) % D := by
      rw [Nat.mul_comm] at hdiv
      rw [hdiv]
    have h2 : qN * D + (m * P) % D < qN * D + D := by omega
    have h3 : qN * D + D = (qN + 1) * D := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hqA : qN * 2 ^ j * B ≤ m * A := by
    have h1 : qN * D * (B * 2 ^ j) ≤ m * P * (B * 2 ^ j) :=
      Nat.mul_le_mul_right _ hmulD
    have h2 : m * P * (B * 2 ^ j) = m * A * D := by
      calc m * P * (B * 2 ^ j) = m * (P * (B * 2 ^ j)) := by rw [Nat.mul_assoc]
        _ = m * ((P * B) * 2 ^ j) := by rw [Nat.mul_assoc]
        _ = m * (A * D) := by rw [← hID]
        _ = m * A * D := by rw [Nat.mul_assoc]
    have h3 : qN * D * (B * 2 ^ j) = qN * 2 ^ j * B * D := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h2, h3] at h1
    exact (Nat.mul_le_mul_right_iff hD).mp h1
  have hmulA : m * A < ((qN + 1) * 2 ^ j) * B := by
    have h1 : m * P * (B * 2 ^ j) <
        (qN + 1) * D * (B * 2 ^ j) :=
      Nat.mul_lt_mul_of_pos_right hltD (Nat.mul_pos hB hpowPos)
    have h2 : m * P * (B * 2 ^ j) = (m * A) * D := by
      calc m * P * (B * 2 ^ j) = m * (P * (B * 2 ^ j)) := by rw [Nat.mul_assoc]
        _ = m * ((P * B) * 2 ^ j) := by rw [Nat.mul_assoc]
        _ = m * (A * D) := by rw [← hID]
        _ = m * A * D := by rw [Nat.mul_assoc]
    have h3 : (qN + 1) * D * (B * 2 ^ j) =
        (((qN + 1) * 2 ^ j) * B) * D := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h2, h3] at h1
    exact (Nat.mul_lt_mul_right hD).mp h1
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have hA : m * A ≤ m * V * B := by
        have h := Nat.mul_le_mul_left m hlo
        simpa [Nat.mul_assoc] using h
      have hBle : qN * 2 ^ j * B ≤ m * V * B :=
        Nat.le_trans hqA hA
      have hqV : qN * 2 ^ j ≤ m * V :=
        (Nat.mul_le_mul_right_iff hB).mp hBle
      exact (Nat.le_div_iff_mul_le hpowPos).mpr (by simpa [Nat.mul_comm] using hqV)
    · have hmB : m * B < 2 ^ j * B :=
        Nat.mul_lt_mul_of_pos_right hmj hB
      have hVB : m * V * B ≤ m * A + m * B := by
        have h := Nat.mul_le_mul_left m hhi
        have h2 : m * (V * B) = m * V * B := (Nat.mul_assoc m V B).symm
        have h3 : m * (A + B) = m * A + m * B := Nat.mul_add m A B
        rw [h2, h3] at h
        exact h
      have hsum : m * V * B < (((qN + 1) * 2 ^ j) + 2 ^ j) * B := by
        have hsum0 : m * A + m * B <
            (((qN + 1) * 2 ^ j) * B) + (2 ^ j) * B :=
          Nat.add_lt_add hmulA hmB
        rw [← Nat.add_mul] at hsum0
        exact Nat.lt_of_le_of_lt hVB hsum0
      have hcomb : ((qN + 1) * 2 ^ j) + 2 ^ j = (qN + 2) * 2 ^ j := by
        have hsucc : qN + 2 = (qN + 1) + 1 := by omega
        calc ((qN + 1) * 2 ^ j) + 2 ^ j
            = ((qN + 1) * 2 ^ j) + 1 * 2 ^ j := by rw [Nat.one_mul]
          _ = ((qN + 1) + 1) * 2 ^ j :=
              (Nat.add_mul (qN + 1) 1 (2 ^ j)).symm
          _ = (qN + 2) * 2 ^ j := by rw [hsucc]
      have hlt : m * V * B < ((qN + 2) * 2 ^ j) * B := by
        rwa [hcomb] at hsum
      have hlt2 : m * V < (qN + 2) * 2 ^ j :=
        Nat.lt_of_mul_lt_mul_right hlt
      have hRlt : R < qN + 2 :=
        (Nat.div_lt_iff_lt_mul hpowPos).mpr hlt2
      omega
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_cases hq0 : qN = 0
      · simp [hq0]
      · have hA : m * A ≤ m * (V + 1) * B := by
          have h := Nat.mul_le_mul_left m hhi
          calc m * A ≤ m * ((V + 1) * B) := h
            _ = m * (V + 1) * B := by rw [Nat.mul_assoc]
        have hqVB : qN * 2 ^ j ≤ m * (V + 1) := by
          have hBle : qN * 2 ^ j * B ≤ m * (V + 1) * B :=
            Nat.le_trans hqA hA
          exact (Nat.mul_le_mul_right_iff hB).mp hBle
        have hmVB : m * (V + 1) = m * V + m := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hmVB] at hqVB
        obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        rw [hq'] at hqVB
        have hqVB' : (q' + 1) * 2 ^ j ≤ m * V + m := by
          simpa [Nat.succ_eq_add_one] using hqVB
        rw [Nat.add_mul, Nat.one_mul] at hqVB'
        rw [hq'] at ⊢
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hstep : q' * 2 ^ j ≤ m * V := by omega
        exact (Nat.le_div_iff_mul_le hpowPos).mpr hstep
    · have h1 : m * V * B < m * A := by
        have h := Nat.mul_lt_mul_of_pos_left hlo hm0
        have h2 : m * (V * B) = m * V * B := (Nat.mul_assoc m V B).symm
        simpa [h2] using h
      have hlt : m * V * B < ((qN + 1) * 2 ^ j) * B :=
        Nat.lt_trans h1 hmulA
      have hlt2 : m * V < (qN + 1) * 2 ^ j :=
        Nat.lt_of_mul_lt_mul_right hlt
      have hRlt : R < qN + 1 :=
        (Nat.div_lt_iff_lt_mul hpowPos).mpr hlt2
      omega

/-! ## Scale, index and shift range bounds -/

def zigPosStep3Q (e : Nat) : Nat :=
  zigLog10Pow2 e - (if decide (3 < e) then 1 else 0)

def zigNegStep3Q (n : Nat) : Nat :=
  zigLog10Pow5 n - (if decide (1 < n) then 1 else 0)

def zigPosStep3J (e : Nat) : Nat :=
  zigPosStep3Q e + 124 + zigPow5Bits (zigPosStep3Q e) - e

def zigNegStep3I (n : Nat) : Nat := n - zigNegStep3Q n

def zigNegStep3J (n : Nat) : Nat :=
  zigNegStep3Q n + 125 - zigPow5Bits (zigNegStep3I n)

theorem zigPosStep3Q_lt_342 :
    ∀ e : Nat, e ≤ 969 → zigPosStep3Q e < 342 := by
  have h : (List.range 970).all
      (fun e => decide (zigPosStep3Q e < 342)) = true := by decide
  intro e he
  exact of_decide_eq_true
    (List.all_eq_true.mp h e (List.mem_range.mpr (by omega)))

theorem zigNegStep3I_lt_326 :
    ∀ n : Nat, n ≤ 1076 → zigNegStep3I n < 326 := by
  have h : (List.range 1077).all
      (fun n => decide (zigNegStep3I n < 326)) = true := by decide
  intro n hn
  exact of_decide_eq_true
    (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))

theorem zigPosStep3J_bounds :
    ∀ e : Nat, e ≤ 969 → 118 ≤ zigPosStep3J e ∧ zigPosStep3J e ≤ 125 := by
  have h : (List.range 970).all
      (fun e => decide (118 ≤ zigPosStep3J e) &&
        decide (zigPosStep3J e ≤ 125)) = true := by decide
  intro e he
  have hb := List.all_eq_true.mp h e (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

theorem zigNegStep3J_bounds :
    ∀ n : Nat, n ≤ 1076 → 118 ≤ zigNegStep3J n ∧ zigNegStep3J n ≤ 125 := by
  have h : (List.range 1077).all
      (fun n => decide (118 ≤ zigNegStep3J n) &&
        decide (zigNegStep3J n ≤ 125)) = true := by decide
  intro n hn
  have hb := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

theorem zigPosStep3Scale_bounds :
    ∀ e : Nat, e ≤ 969 →
      10 ^ zigPosStep3Q e ≤ 2 ^ e ∧ 2 ^ e < 100 * 10 ^ zigPosStep3Q e := by
  have h : (List.range 970).all
      (fun e => decide (10 ^ zigPosStep3Q e ≤ 2 ^ e) &&
        decide (2 ^ e < 100 * 10 ^ zigPosStep3Q e)) = true := by decide
  intro e he
  have hb := List.all_eq_true.mp h e (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

theorem zigNegStep3Scale_bounds :
    ∀ n : Nat, n ≤ 1076 →
      10 ^ zigNegStep3Q n ≤ 5 ^ n ∧ 5 ^ n < 100 * 10 ^ zigNegStep3Q n := by
  have h : (List.range 1077).all
      (fun n => decide (10 ^ zigNegStep3Q n ≤ 5 ^ n) &&
        decide (5 ^ n < 100 * 10 ^ zigNegStep3Q n)) = true := by decide
  intro n hn
  have hb := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

#print axioms zigPairApproxBool_eq_true_iff
#print axioms zigFullPow5PairApprox
#print axioms zigSmallPow5PairApprox
#print axioms zigFullInvPow5PairApprox
#print axioms zigSmallInvPow5PairApprox
#print axioms zigMulShift64_eq_floor_of_range
#print axioms nat_div_floor_bounds_of_pair
#print axioms zigPosStep3Q_lt_342
#print axioms zigNegStep3I_lt_326
#print axioms zigPosStep3J_bounds
#print axioms zigNegStep3J_bounds
#print axioms zigPosStep3Scale_bounds
#print axioms zigNegStep3Scale_bounds

end Zjson.Theory.ZigSubset.Encoder
