/-
Step-3 exact-floor endpoint bounds and the Step-4 selected-mantissa bound for
the concrete `Backend64_TablesFull` and `Backend64_TablesSmall` Ryu backends.

This module connects `EncoderFloatRyuApprox`'s kernel-checked table
approximation bounds to `zigStep3Finite`, and proves the Step-4 endpoint
width/selected-mantissa theorem for concrete decoded binary64 values.  The
Step-3 endpoint bounds are one-unit floor approximations around the exact
scaled endpoints.  The exact rational rounding-interval containment of the
selected decimal, its `DecimalModel` round-trip, and the shortest-digit clause
are proved for both concrete shipped backends in `EncoderFloatRyuDecimal`
(`zigRyuExactIntervalContainment_proved`, `zigRyuDecimalModel_proved`,
`zigRyuShortestDecimal_proved`).
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuApprox

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Small arithmetic helpers -/

private theorem ten_pow_eq (q : Nat) : 10 ^ q = 2 ^ q * 5 ^ q := by
  rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]

theorem zigPow5Factor_dvd (v : Nat) : 5 ^ zigPow5Factor v ∣ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h0 : v = 0
    · subst h0
      have hf : zigPow5Factor 0 = 0 := by
        rw [zigPow5Factor.eq_1]
        simp
      rw [hf]
      exact Nat.one_dvd 0
    · by_cases hmod : v % 5 = 0
      · have hstep : zigPow5Factor v = 1 + zigPow5Factor (v / 5) := by
          rw [zigPow5Factor.eq_1]
          simp [h0, hmod]
        have hlt : v / 5 < v :=
          Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hdvd : 5 ^ zigPow5Factor (v / 5) ∣ v / 5 := ih (v / 5) hlt
        have hpow : 5 ^ zigPow5Factor v = 5 ^ zigPow5Factor (v / 5) * 5 := by
          rw [hstep, show 1 + zigPow5Factor (v / 5) =
            zigPow5Factor (v / 5) + 1 by omega, Nat.pow_succ]
        rw [hpow]
        have hmul : 5 ^ zigPow5Factor (v / 5) * 5 ∣ v / 5 * 5 :=
          Nat.mul_dvd_mul_right hdvd 5
        have hv : v = v / 5 * 5 := by
          have := Nat.div_add_mod v 5
          omega
        have hv2 : v / 5 * 5 = v := hv.symm
        rw [hv2] at hmul
        exact hmul
      · have hstep : zigPow5Factor v = 0 := by
          rw [zigPow5Factor.eq_1]
          simp [h0, hmod]
        rw [hstep]
        exact Nat.one_dvd v

theorem zigMultipleOfPowerOf5_dvd {v p : Nat}
    (h : zigMultipleOfPowerOf5 v p = true) : 5 ^ p ∣ v := by
  unfold zigMultipleOfPowerOf5 at h
  have hp : p ≤ zigPow5Factor v := of_decide_eq_true h
  exact Nat.dvd_trans (Nat.pow_dvd_pow 5 hp) (zigPow5Factor_dvd v)

private theorem list_all_range_true (n : Nat) (f : Nat → Bool)
    (h : (List.range n).all f = true) {i : Nat} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- The positive Step-3 scale index agrees with the `EncoderFloatRyuShape`
definition `zigStep3PosQ`. -/
theorem zigPosStep3Q_eq_shape (e : Nat) :
    zigPosStep3Q e = zigStep3PosQ e := by
  unfold zigPosStep3Q zigStep3PosQ
  congr 1
  by_cases h : 3 < e
  · have h' : decide (3 < e) = true := decide_eq_true h
    simp [h, h']
  · have h' : decide (3 < e) = false := decide_eq_false h
    simp [h, h']

/-- The positive Step-3 scale index is at most the decoded exponent `e`. -/
theorem zigPosStep3Q_le_self :
    ∀ e : Nat, e ≤ 969 → zigPosStep3Q e ≤ e := by
  have h : (List.range 970).all
      (fun e => decide (zigPosStep3Q e ≤ e)) = true := by decide
  intro e he
  exact of_decide_eq_true (list_all_range_true 970 _ h (by omega))

theorem zigPosStep3_e_le_shift_data :
    ∀ e : Nat, e ≤ 969 →
      e ≤ zigPosStep3Q e + 124 + zigPow5Bits (zigPosStep3Q e) := by
  have h : (List.range 970).all
      (fun e => decide (e ≤ zigPosStep3Q e + 124 +
        zigPow5Bits (zigPosStep3Q e))) = true := by decide
  intro e he
  exact of_decide_eq_true (list_all_range_true 970 _ h (by omega))

theorem zigNegStep3Q_le_self :
    ∀ n : Nat, n ≤ 1076 → zigNegStep3Q n ≤ n := by
  have h : (List.range 1077).all
      (fun n => decide (zigNegStep3Q n ≤ n)) = true := by decide
  intro n hn
  exact of_decide_eq_true (list_all_range_true 1077 _ h (by omega))

theorem zigNegStep3_shifts_le :
    ∀ n : Nat, n ≤ 1076 →
      zigPow5Bits (zigNegStep3I n) ≤ zigNegStep3Q n + 125 := by
  have h : (List.range 1077).all
      (fun n => decide (zigPow5Bits (zigNegStep3I n) ≤
        zigNegStep3Q n + 125)) = true := by decide
  intro n hn
  exact of_decide_eq_true (list_all_range_true 1077 _ h (by omega))

theorem zigPosStep3J_int_eq (e : Nat) (he : e ≤ 969) :
    ((zigPosStep3J e : Nat) : Int) =
      -((e : Nat) : Int) + (zigPosStep3Q e : Int) +
        ((125 : Int) + (zigPow5Bits (zigPosStep3Q e) : Int) - 1) := by
  have hsum := zigPosStep3_e_le_shift_data e he
  unfold zigPosStep3J
  omega

theorem zigNegStep3J_int_eq (n : Nat) (hn : n ≤ 1076) :
    ((zigNegStep3J n : Nat) : Int) =
      (zigNegStep3Q n : Int) -
        ((zigPow5Bits (zigNegStep3I n) : Int) - 125) := by
  have hle := zigNegStep3_shifts_le n hn
  unfold zigNegStep3J
  omega

/-- The positive Step-3 Int shift agrees with `zigStep3PosI`. -/
theorem zigPosStep3J_int_eq_shape (e : Nat) (he : e ≤ 969) :
    ((zigPosStep3J e : Nat) : Int) = zigStep3PosI e := by
  rw [zigPosStep3J_int_eq e he]
  unfold zigStep3PosI
  rw [zigPosStep3Q_eq_shape]

/-- The positive Step-3 record components: `vr` and `vm` are the exact
`mulShift64` values, and `vp` is the upper `mulShift64` value or that value
minus one when the open-boundary multiple-of-five adjustment is taken. -/
theorem zigStep3Finite_pos_components
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969) :
    let e := d.e2.toNat
    let q := zigPosStep3Q e
    let j := zigPosStep3J e
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let pow5 := inv q
    let vp0 := zigMulShift64 (4 * d.m2 + 2) pow5 (j : Int)
    iv.vr = zigMulShift64 (4 * d.m2) pow5 (j : Int) ∧
      iv.vm = zigMulShift64 (4 * d.m2 - 1 - d.mmShift) pow5 (j : Int) ∧
      (iv.vp = vp0 ∨
        (iv.vp = vp0 - 1 ∧
          zigMultipleOfPowerOf5 (4 * d.m2 + 2) q = true)) := by
  intro e q j iv pow5 vp0
  have heInt : (e : Int) = d.e2 := Int.toNat_of_nonneg he2
  have heNat : e ≤ 969 := by omega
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
  have hJ := zigPosStep3J_int_eq e heNat
  rw [heInt] at hJ
  have hJ' : ((j : Nat) : Int) =
      -d.e2 + (q : Int) +
        ((125 : Int) + (zigPow5Bits q : Int) - 1) := by
    change ((zigPosStep3J e : Nat) : Int) =
      -d.e2 + (zigPosStep3Q e : Int) +
        ((125 : Int) + (zigPow5Bits (zigPosStep3Q e) : Int) - 1)
    exact hJ
  have hJ3 : ((j : Nat) : Int) =
      -d.e2 + (q : Int) +
        (((125 : Nat) : Int) + (zigPow5Bits q : Int) - 1) := by
    simpa using hJ'
  have hqrew : zigLog10Pow2 d.e2.toNat -
      (if 3 < d.e2 then 1 else 0) = q := hqDef.symm
  have hvr : iv.vr = zigMulShift64 (4 * d.m2) (inv q) (j : Int) := by
    dsimp only [iv]
    unfold zigStep3Finite
    rw [if_pos he2]
    dsimp only
    rw [hqrew]
    rw [show (zigRyu64BackendMk inv pow).pow5InvBitCount = 125 from rfl]
    rw [← hJ3]
    rfl
  have hvm : iv.vm =
      zigMulShift64 (4 * d.m2 - 1 - d.mmShift) (inv q) (j : Int) := by
    dsimp only [iv]
    unfold zigStep3Finite
    rw [if_pos he2]
    dsimp only
    rw [hqrew]
    rw [show (zigRyu64BackendMk inv pow).pow5InvBitCount = 125 from rfl]
    rw [← hJ3]
    rfl
  have hvp : iv.vp = vp0 ∨
      (iv.vp = vp0 - 1 ∧
        zigMultipleOfPowerOf5 (4 * d.m2 + 2) q = true) := by
    dsimp only [iv, vp0]
    unfold zigStep3Finite
    rw [if_pos he2]
    dsimp only
    rw [hqrew]
    rw [show (zigRyu64BackendMk inv pow).pow5InvBitCount = 125 from rfl]
    rw [← hJ3]
    by_cases h1 : decide (q ≤ (zigRyu64BackendMk inv pow).bound1) = true
    · rw [if_pos h1]
      by_cases h2 : (decide (4 * d.m2 % 5 ≠ 0) && !d.acceptBounds) = true
      · rw [if_pos h2]
        by_cases h3 : zigMultipleOfPowerOf5 (4 * d.m2 + 2) q = true
        · rw [if_pos h3]
          exact Or.inr ⟨rfl, h3⟩
        · rw [if_neg h3]
          exact Or.inl rfl
      · rw [if_neg h2]
        exact Or.inl rfl
    · rw [if_neg h1]
      exact Or.inl rfl
  exact ⟨hvr, hvm, hvp⟩

theorem zigStep3Finite_neg_components
    (inv pow : Nat → ZigU64Pair) (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let pow5 := pow i
    let vp0 := zigMulShift64 (4 * d.m2 + 2) pow5 (j : Int)
    iv.vr = zigMulShift64 (4 * d.m2) pow5 (j : Int) ∧
      iv.vm = zigMulShift64 (4 * d.m2 - 1 - d.mmShift) pow5 (j : Int) ∧
      (iv.vp = vp0 ∨
        (iv.vp = vp0 - 1 ∧
          decide (q ≤ 1) = true ∧ decide d.acceptBounds = false)) := by
  intro n q i j iv pow5 vp0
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
  have hvr : iv.vr = zigMulShift64 (4 * d.m2) (pow i) (j : Int) := by
    dsimp only [iv]
    unfold zigStep3Finite
    rw [if_neg he2]
    dsimp only
    rw [hqrew, hirew]
    rw [show (zigRyu64BackendMk inv pow).pow5BitCount = 125 from rfl]
    rw [← hJ']
    rfl
  have hvm : iv.vm =
      zigMulShift64 (4 * d.m2 - 1 - d.mmShift) (pow i) (j : Int) := by
    dsimp only [iv]
    unfold zigStep3Finite
    rw [if_neg he2]
    dsimp only
    rw [hqrew, hirew]
    rw [show (zigRyu64BackendMk inv pow).pow5BitCount = 125 from rfl]
    rw [← hJ']
    rfl
  have hvp : iv.vp = vp0 ∨
      (iv.vp = vp0 - 1 ∧
        decide (q ≤ 1) = true ∧ decide d.acceptBounds = false) := by
    dsimp only [iv, pow5, vp0]
    unfold zigStep3Finite
    rw [if_neg he2]
    dsimp only
    rw [hqrew, hirew]
    rw [show (zigRyu64BackendMk inv pow).pow5BitCount = 125 from rfl]
    rw [← hJ']
    by_cases h1 : decide (q ≤ 1) = true
    · rw [if_pos h1]
      by_cases h2 : (!d.acceptBounds) = true
      · rw [if_pos h2]
        have hacc : decide d.acceptBounds = false := by
          cases ha : d.acceptBounds <;> simp_all
        exact Or.inr ⟨rfl, h1, hacc⟩
      · rw [if_neg h2]
        exact Or.inl rfl
    · rw [if_neg h1]
      exact Or.inl rfl
  exact ⟨hvr, hvm, hvp⟩

theorem zigMulShift64_exact_floor_sides
    (m A B j P D : Nat) (p : ZigU64Pair)
    (hm0 : 0 < m) (hm55 : m < 2 ^ 55)
    (hj118 : 118 ≤ j) (hj125 : j ≤ 125)
    (hB : 0 < B) (hD : 0 < D)
    (hID : A * D = P * B * 2 ^ j)
    (hpair : ZigPairApprox A B p) :
    let F := (m * P) / D
    let R := (m * zigPairValue p) / 2 ^ j
    zigMulShift64 m p (j : Int) = R ∧
      ((A ≤ zigPairValue p * B ∧ zigPairValue p * B ≤ A + B) →
          F ≤ R ∧ R ≤ F + 1) ∧
        ((zigPairValue p * B < A ∧
            A ≤ (zigPairValue p + 1) * B) → F - 1 ≤ R ∧ R ≤ F) := by
  intro F R
  have hEq := zigMulShift64_eq_floor_of_range m p j hj118 hj125 hpair.1 hm55
  have hmj : m < 2 ^ j := by
    have hpow : 2 ^ 55 < 2 ^ j :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact Nat.lt_trans hm55 hpow
  have hbounds := nat_div_floor_bounds_of_pair m A B (zigPairValue p) j P D
    hm0 hB hD hmj hID hpair.2
  exact ⟨hEq, hbounds.1, hbounds.2⟩

theorem zigPosAdjust_dvd (d : ZigDecodedF64)
    (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hmult : zigMultipleOfPowerOf5 (4 * d.m2 + 2)
      (zigPosStep3Q d.e2.toNat) = true) :
    10 ^ zigPosStep3Q d.e2.toNat ∣
      (4 * d.m2 + 2) * 2 ^ d.e2.toNat := by
  let e := d.e2.toNat
  let q := zigPosStep3Q e
  have heNat : e ≤ 969 := by omega
  have hqle : q ≤ e := zigPosStep3Q_le_self e heNat
  have h5 : 5 ^ q ∣ 4 * d.m2 + 2 := zigMultipleOfPowerOf5_dvd hmult
  have h2 : 2 ^ q ∣ 2 ^ e := Nat.pow_dvd_pow 2 hqle
  have hmul := Nat.mul_dvd_mul h2 h5
  rw [ten_pow_eq q]
  rw [Nat.mul_comm (4 * d.m2 + 2) (2 ^ e)]
  exact hmul

theorem zigNegAdjust_dvd (d : ZigDecodedF64)
    (he2 : ¬ 0 ≤ d.e2) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    q ≤ 1 → 10 ^ q ∣ (4 * d.m2 + 2) * 5 ^ n := by
  intro n q hq1
  have hneg : d.e2 < 0 := by omega
  have hn1 : 1 ≤ n := by omega
  have hq01 : q = 0 ∨ q = 1 := by omega
  rcases hq01 with hq0 | hq1eq
  · rw [hq0]
    simp
  · rw [hq1eq]
    have h2 : 2 ∣ 4 * d.m2 + 2 := by
      refine ⟨2 * d.m2 + 1, ?_⟩
      omega
    have h5 : 5 ∣ 5 ^ n := by
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hn', Nat.pow_succ, Nat.mul_comm]
      exact Nat.dvd_mul_right 5 (5 ^ n')
    have hmul := Nat.mul_dvd_mul h2 h5
    change (10 : Nat) ∣ (4 * d.m2 + 2) * 5 ^ n
    rw [show (10 : Nat) = 2 * 5 by decide]
    exact hmul

/-- Concrete Step-3 endpoint bounds for the positive-exponent branch over the
pinned `POW5_INV_SPLIT` approximation pair. -/
theorem zigStep3Pos_bounds
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q < 342 → zigInvPow5PairApprox q (inv q))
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
      (((F L ≤ R L ∧ R L ≤ F L + 1) ∧
          (F C ≤ R C ∧ R C ≤ F C + 1) ∧
          (F U ≤ R U ∧ R U ≤ F U + 1)) ∨
        ((F L - 1 ≤ R L ∧ R L ≤ F L) ∧
          (F C - 1 ≤ R C ∧ R C ≤ F C) ∧
          (F U - 1 ≤ R U ∧ R U ≤ F U))) := by
  intro e q j iv V F R L C U
  have heNat : e ≤ 969 := by omega
  have hqlt : q < 342 := zigPosStep3Q_lt_342 e heNat
  have hjb := zigPosStep3J_bounds e heNat
  have hpair := hinv q hqlt
  have hsum : e + j = q + 124 + zigPow5Bits q := by
    have hqeq : zigPosStep3Q e = q := rfl
    have hs : e ≤ q + 124 + zigPow5Bits q := by
      simpa [hqeq] using zigPosStep3_e_le_shift_data e heNat
    change e + (q + 124 + zigPow5Bits q - e) = q + 124 + zigPow5Bits q
    omega
  have hID : (2 ^ (124 + zigPow5Bits q)) * 10 ^ q =
      2 ^ e * 5 ^ q * 2 ^ j := by
    rw [ten_pow_eq q]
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
  rcases hpair.2 with hup | hdown
  · left
    exact ⟨hvmb.2.1 hup, hvcb.2.1 hup, hvub.2.1 hup⟩
  · right
    exact ⟨hvmb.2.2 hdown, hvcb.2.2 hdown, hvub.2.2 hdown⟩

/-- Concrete Step-3 endpoint bounds for the negative-exponent branch over the
pinned `POW5_SPLIT` approximation pair. -/
theorem zigStep3Neg_bounds
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    let n := (-d.e2).toNat
    let q := zigNegStep3Q n
    let i := zigNegStep3I n
    let j := zigNegStep3J n
    let iv := zigStep3Finite (zigRyu64BackendMk inv pow) d
    let V := zigPairValue (pow i)
    let F := fun m => (m * 5 ^ n) / 10 ^ q
    let R := fun m => (m * V) / 2 ^ j
    let L := 4 * d.m2 - 1 - d.mmShift
    let C := 4 * d.m2
    let U := 4 * d.m2 + 2
    iv.vm = R L ∧ iv.vr = R C ∧
      (iv.vp = R U ∨
        (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 5 ^ n)) ∧
      (((F L ≤ R L ∧ R L ≤ F L + 1) ∧
          (F C ≤ R C ∧ R C ≤ F C + 1) ∧
          (F U ≤ R U ∧ R U ≤ F U + 1)) ∨
        ((F L - 1 ≤ R L ∧ R L ≤ F L) ∧
          (F C - 1 ≤ R C ∧ R C ≤ F C) ∧
          (F U - 1 ≤ R U ∧ R U ≤ F U))) := by
  intro n q i j iv V F R L C U
  have hneg : d.e2 < 0 := by omega
  have hn : n ≤ 1076 := by omega
  have hqle : q ≤ n := zigNegStep3Q_le_self n hn
  have hilt : i < 326 := zigNegStep3I_lt_326 n hn
  have hjb := zigNegStep3J_bounds n hn
  have hpair := hpow i hilt
  have hiq : i + q = n := by
    change n - q + q = n
    omega
  have hlepb : zigPow5Bits i ≤ q + 125 := by
    simpa using zigNegStep3_shifts_le n hn
  have hpj : zigPow5Bits i + j = q + 125 := by
    change zigPow5Bits i + (q + 125 - zigPow5Bits i) = q + 125
    exact Nat.add_sub_cancel' hlepb
  have hID : (5 ^ i * 2 ^ 125) * 10 ^ q =
      5 ^ n * 2 ^ zigPow5Bits i * 2 ^ j := by
    rw [ten_pow_eq q]
    calc (5 ^ i * 2 ^ 125) * (2 ^ q * 5 ^ q)
        = (5 ^ i * 5 ^ q) * (2 ^ 125 * 2 ^ q) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 5 ^ (i + q) * 2 ^ (125 + q) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 5 ^ n * 2 ^ (zigPow5Bits i + j) := by
            rw [hiq]
            have hexp : 125 + q = zigPow5Bits i + j := by omega
            rw [hexp]
      _ = 5 ^ n * 2 ^ zigPow5Bits i * 2 ^ j := by
            rw [Nat.pow_add]
            simp only [Nat.mul_assoc]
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
  have hcomp := zigStep3Finite_neg_components inv pow d he2 he2ge
  have hvmb := zigMulShift64_exact_floor_sides L
    (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) j (5 ^ n) (10 ^ q) (pow i)
    hL_pos hL_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hvcb := zigMulShift64_exact_floor_sides C
    (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) j (5 ^ n) (10 ^ q) (pow i)
    hC_pos hC_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by decide : 0 < 10)) hID hpair
  have hvub := zigMulShift64_exact_floor_sides U
    (5 ^ i * 2 ^ 125) (2 ^ zigPow5Bits i) j (5 ^ n) (10 ^ q) (pow i)
    hU_pos hU_lt hjb.1 hjb.2 (Nat.pow_pos (by decide : 0 < 2))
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
      (iv.vp = R U - 1 ∧ 10 ^ q ∣ U * 5 ^ n) := by
    dsimp only [iv]
    rcases hcomp.2.2 with h | ⟨h, hcond, hacc⟩
    · left
      rw [h]
      exact hvub.1
    · right
      refine ⟨?_, ?_⟩
      · rw [h]
        rw [hvub.1]
      · have hq1 : q ≤ 1 := of_decide_eq_true hcond
        exact zigNegAdjust_dvd d he2 hq1
  refine ⟨hvm, hvr, hvp, ?_⟩
  rcases hpair.2 with hup | hdown
  · left
    exact ⟨hvmb.2.1 hup, hvcb.2.1 hup, hvub.2.1 hup⟩
  · right
    exact ⟨hvmb.2.2 hdown, hvcb.2.2 hdown, hvub.2.2 hdown⟩

private theorem nat_width_le_mul_of_dvd {U L P D : Nat}
    (hD : 0 < D) (hL : L ≤ U) (hdvd : D ∣ U * P) :
    (U - L) * P ≤ (U * P / D - L * P / D) * D := by
  obtain ⟨k, hk⟩ := hdvd
  have hUP : U * P / D = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k hD
  have hLP := Nat.div_add_mod (L * P) D
  rw [hUP]
  have hmul : (k - L * P / D) * D =
      D * k - D * (L * P / D) := by
    rw [Nat.mul_comm (k - L * P / D) D,
      Nat.mul_sub_left_distrib D k (L * P / D)]
  rw [hmul, ← hk, Nat.sub_mul]
  omega

private theorem nat_div_sub_div_ge_div_sub (a b d : Nat)
    (hba : b ≤ a) (hd : 0 < d) :
    (a - b) / d ≤ a / d - b / d := by
  have hb : b / d * d ≤ b := Nat.div_mul_le_self b d
  have hx : (a - b) / d * d ≤ a - b := Nat.div_mul_le_self (a - b) d
  have hsum : b / d * d + (a - b) / d * d ≤ b + (a - b) :=
    Nat.add_le_add hb hx
  have hsum2 : (b / d + (a - b) / d) * d ≤ a := by
    have hmul : (b / d + (a - b) / d) * d =
        b / d * d + (a - b) / d * d := Nat.add_mul _ _ _
    have hsub : b + (a - b) = a := Nat.add_sub_of_le hba
    omega
  have hdiv : b / d + (a - b) / d ≤ a / d :=
    (Nat.le_div_iff_mul_le hd).mpr hsum2
  omega

private theorem width_lt_ten_of_quot_eq {a b : Nat}
    (hba : b ≤ a) (h : a / 10 ≤ b / 10) :
    a - b < 10 := by
  have hq : a / 10 = b / 10 :=
    Nat.le_antisymm h (Nat.div_le_div_right hba)
  have ha := Nat.div_add_mod a 10
  have hb := Nat.div_add_mod b 10
  have hma := Nat.mod_lt a (by decide : 0 < 10)
  have hmb := Nat.mod_lt b (by decide : 0 < 10)
  rw [hq] at ha
  omega

private theorem div_div_swap (a b c : Nat) :
    (a / b) / c = (a / c) / b := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The Step-4 loops divide all three scaled endpoints by the same power of ten,
preserve endpoint order, and stop with interval width below ten. -/
theorem zigStep4Fn_summary (s : ZigStep4State) (horder : s.vm ≤ s.vp) :
    let fin := zigStep4Fn s
    ∃ n : Nat, fin.removed = s.removed + n ∧
      fin.vr = s.vr / 10 ^ n ∧ fin.vp = s.vp / 10 ^ n ∧
      fin.vm = s.vm / 10 ^ n ∧
      fin.vm ≤ fin.vp ∧ fin.vp - fin.vm < 10 := by
  intro fin
  let t := zigShortestLoopFn s
  obtain ⟨n1, hvr1, hvp1, hvm1, hrem1, hstop⟩ :=
    zigShortestLoop_step_digits (zigShortestLoopFn_run s)
  have hvr1' : t.vr = s.vr / 10 ^ n1 := by
    dsimp only [t]; exact hvr1
  have hvp1' : t.vp = s.vp / 10 ^ n1 := by
    dsimp only [t]; exact hvp1
  have hvm1' : t.vm = s.vm / 10 ^ n1 := by
    dsimp only [t]; exact hvm1
  have hrem1' : t.removed = s.removed + n1 := by
    dsimp only [t]; exact hrem1
  have horder_t : t.vm ≤ t.vp := by
    rw [hvm1', hvp1']
    exact Nat.div_le_div_right horder
  have hstop' : t.vp / 10 ≤ t.vm / 10 := by
    dsimp only [t]
    exact zigShortestLoop_final_no_further_reduction (zigShortestLoopFn_run s)
  have hwidth_t : t.vp - t.vm < 10 :=
    width_lt_ten_of_quot_eq horder_t hstop'
  dsimp only [fin]
  unfold zigStep4Fn
  dsimp only
  by_cases htr : t.vmIsTrailingZeros = true
  · rw [if_pos htr]
    by_cases hvm0 : t.vm = 0
    · have htrail : zigTrailingLoopFn t = t := by
        conv => lhs; rw [zigTrailingLoopFn]
        rw [if_pos hvm0]
      rw [htrail]
      exact ⟨n1, hrem1', hvr1', hvp1', hvm1', horder_t, hwidth_t⟩
    · have hpos : 0 < t.vm := Nat.pos_of_ne_zero hvm0
      obtain ⟨n2, hvr2, hvp2, hvm2, hrem2, _, hstop2⟩ :=
        zigTrailingLoop_step_digits (zigTrailingLoopFn_run hpos)
      have horder_f : (zigTrailingLoopFn t).vm ≤ (zigTrailingLoopFn t).vp := by
        rw [hvm2, hvp2]
        exact Nat.div_le_div_right horder_t
      have hstop_f : (zigTrailingLoopFn t).vp / 10 ≤
          (zigTrailingLoopFn t).vm / 10 := by
        have hdiv := Nat.div_le_div_right (c := 10 ^ n2) hstop'
        rw [div_div_swap t.vp 10 (10 ^ n2),
            div_div_swap t.vm 10 (10 ^ n2)] at hdiv
        rw [hvp2, hvm2]
        exact hdiv
      refine ⟨n1 + n2, ?_, ?_, ?_, ?_, horder_f,
        width_lt_ten_of_quot_eq horder_f hstop_f⟩
      · rw [hrem2, hrem1']
        omega
      · rw [hvr2, hvr1', Nat.div_div_eq_div_mul, ← Nat.pow_add]
      · rw [hvp2, hvp1', Nat.div_div_eq_div_mul, ← Nat.pow_add]
      · rw [hvm2, hvm1', Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · have htr' : ¬ t.vmIsTrailingZeros = true := htr
    rw [if_neg htr']
    exact ⟨n1, hrem1', hvr1', hvp1', hvm1', horder_t, hwidth_t⟩

/-- The endpoint facts from the Step-3 bounds that the Step-4 mantissa bound
consumes, stated without the table pair and shift. -/
def ZigStep3EndpointFacts (iv : ZigRyuInterval) (P D L C U : Nat) : Prop :=
  (iv.vm ≤ (L * P) / D + 1 ∧ iv.vr ≤ (C * P) / D + 1 ∧
      (U * P) / D ≤ iv.vp) ∨
  (iv.vm ≤ (L * P) / D + 1 ∧ iv.vr ≤ (C * P) / D + 1 ∧
      (U * P) / D - 1 ≤ iv.vp ∧ D ∣ U * P) ∨
  (iv.vm ≤ (L * P) / D ∧ iv.vr ≤ (C * P) / D ∧
      (U * P) / D - 1 ≤ iv.vp) ∨
  (iv.vm ≤ (L * P) / D ∧ iv.vr ≤ (C * P) / D ∧
      (U * P) / D - 2 ≤ iv.vp ∧ D ∣ U * P)

theorem zigStep3EndpointFacts_of_parts
    (iv : ZigRyuInterval) (P D L C U : Nat)
    (R : Nat → Nat)
    (hvm : iv.vm = R L) (hvr : iv.vr = R C)
    (hvp : iv.vp = R U ∨ (iv.vp = R U - 1 ∧ D ∣ U * P))
    (hb :
      (((L * P) / D ≤ R L ∧ R L ≤ (L * P) / D + 1) ∧
        ((C * P) / D ≤ R C ∧ R C ≤ (C * P) / D + 1) ∧
        ((U * P) / D ≤ R U ∧ R U ≤ (U * P) / D + 1)) ∨
      (((L * P) / D - 1 ≤ R L ∧ R L ≤ (L * P) / D) ∧
        ((C * P) / D - 1 ≤ R C ∧ R C ≤ (C * P) / D) ∧
        ((U * P) / D - 1 ≤ R U ∧ R U ≤ (U * P) / D))) :
    ZigStep3EndpointFacts iv P D L C U := by
  unfold ZigStep3EndpointFacts
  rcases hb with
    ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩ |
    ⟨⟨hLl, hLu⟩, ⟨hCl, hCu⟩, ⟨hUl, hUu⟩⟩
  · rcases hvp with hv | ⟨hv, hdvd⟩
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [hvm]; exact hLu
      · rw [hvr]; exact hCu
      · rw [hv]; exact hUl
    · right; left
      refine ⟨?_, ?_, ?_, hdvd⟩
      · rw [hvm]; exact hLu
      · rw [hvr]; exact hCu
      · rw [hv]
        change (U * P) / D - 1 ≤ R U - 1
        omega
  · rcases hvp with hv | ⟨hv, hdvd⟩
    · right; right; left
      refine ⟨?_, ?_, ?_⟩
      · rw [hvm]; exact hLu
      · rw [hvr]; exact hCu
      · rw [hv]
        change (U * P) / D - 1 ≤ R U
        omega
    · right; right; right
      refine ⟨?_, ?_, ?_, hdvd⟩
      · rw [hvm]; exact hLu
      · rw [hvr]; exact hCu
      · rw [hv]
        change (U * P) / D - 2 ≤ R U - 1
        omega

private theorem nat_lt_div_succ_mul (m d : Nat) (hd : 0 < d) :
    m < (m / d + 1) * d := by
  have h := Nat.div_add_mod m d
  have hr := Nat.mod_lt m hd
  have h' : m = (m / d) * d + m % d := by
    rw [Nat.mul_comm d (m / d)] at h
    exact h.symm
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem zigStep4_selected_mantissa_lt_of_endpointFacts
    (iv : ZigRyuInterval) (m2 mm P D : Nat)
    (hm2lt : m2 < 2 ^ 53) (hm2pos : 0 < m2) (hmm : mm ≤ 1)
    (hmm0 : mm = 0 → m2 = 2 ^ 52)
    (hD : 0 < D) (hscale : D ≤ P)
    (hfacts : ZigStep3EndpointFacts iv P D
      (4 * m2 - 1 - mm) (4 * m2) (4 * m2 + 2)) :
    zigStep4Mantissa iv.acceptBounds
      (zigStep4Fn (zigStep4Init iv)) < 100000000000000000 := by
  let L : Nat := 4 * m2 - 1 - mm
  let C : Nat := 4 * m2
  let U : Nat := 4 * m2 + 2
  have hUL_eq : U - L = 3 + mm := by
    dsimp only [L, U]
    omega
  have hLU : L ≤ U := by omega
  let Q : Nat := (U * P) / D - (L * P) / D
  have hQdef : Q = (U * P) / D - (L * P) / D := rfl
  have hQge : (3 + mm) * P / D ≤ Q := by
    have hdiv := nat_div_sub_div_ge_div_sub (U * P) (L * P) D
      (Nat.mul_le_mul_right P hLU) hD
    have hsubmul : U * P - L * P = (3 + mm) * P := by
      rw [← Nat.sub_mul, hUL_eq]
    rw [hQdef]
    have hdiv' : (U * P - L * P) / D ≤ U * P / D - L * P / D := hdiv
    rwa [hsubmul] at hdiv'
  have hQge3 : 3 ≤ Q := by
    have h3D : 3 * D ≤ (3 + mm) * P := by
      have h1 : 3 * D ≤ 3 * P := Nat.mul_le_mul_left 3 hscale
      have h2 : 3 * P ≤ (3 + mm) * P :=
        Nat.mul_le_mul_right P (by omega)
      exact Nat.le_trans h1 h2
    have h3div : 3 ≤ (3 + mm) * P / D := by
      rw [Nat.le_div_iff_mul_le hD]
      exact h3D
    exact Nat.le_trans h3div hQge
  dsimp only [ZigStep3EndpointFacts] at hfacts
  have hdelta : (Q ≤ iv.vp - iv.vm + 1) ∨
      (Q ≤ iv.vp - iv.vm + 2 ∧ D ∣ U * P) := by
    rcases hfacts with h1 | h2 | h3 | h4
    · left
      rcases h1 with ⟨hvm, hvr, hvp⟩
      have hlin : (4 * m2 + 2) * P / D + iv.vm ≤
          iv.vp + (4 * m2 - 1 - mm) * P / D + 1 := by
        omega
      change (4 * m2 + 2) * P / D - (4 * m2 - 1 - mm) * P / D ≤
        iv.vp - iv.vm + 1
      omega
    · right
      rcases h2 with ⟨hvm, hvr, hvp, hdvd⟩
      refine ⟨?_, hdvd⟩
      have hlin : (4 * m2 + 2) * P / D + iv.vm ≤
          iv.vp + (4 * m2 - 1 - mm) * P / D + 2 := by
        omega
      change (4 * m2 + 2) * P / D - (4 * m2 - 1 - mm) * P / D ≤
        iv.vp - iv.vm + 2
      omega
    · left
      rcases h3 with ⟨hvm, hvr, hvp⟩
      have hlin : (4 * m2 + 2) * P / D + iv.vm ≤
          iv.vp + (4 * m2 - 1 - mm) * P / D + 1 := by
        omega
      change (4 * m2 + 2) * P / D - (4 * m2 - 1 - mm) * P / D ≤
        iv.vp - iv.vm + 1
      omega
    · right
      rcases h4 with ⟨hvm, hvr, hvp, hdvd⟩
      refine ⟨?_, hdvd⟩
      have hlin : (4 * m2 + 2) * P / D + iv.vm ≤
          iv.vp + (4 * m2 - 1 - mm) * P / D + 2 := by
        omega
      change (4 * m2 + 2) * P / D - (4 * m2 - 1 - mm) * P / D ≤
        iv.vp - iv.vm + 2
      omega
  have horder : iv.vm ≤ iv.vp := by
    rcases hdelta with h | ⟨h, _⟩ <;> omega
  let s0 : ZigStep4State := zigStep4Init iv
  let fin : ZigStep4State := zigStep4Fn s0
  -- Use a fixed exponent `n` from the Step-4 summary.
  have horder0 : s0.vm ≤ s0.vp := by
    dsimp only [s0, zigStep4Init]
    exact horder
  obtain ⟨n, hrem, hvrdiv, hvpdiv, hvmdiv, horderf, hwf⟩ :=
    zigStep4Fn_summary s0 horder0
  let p10 : Nat := 10 ^ n
  have hdNpos : 0 < p10 := Nat.pow_pos (by decide : 0 < 10)
  have hvr_fin : fin.vr = iv.vr / p10 := by
    have h : fin.vr = s0.vr / 10 ^ n := by
      dsimp only [fin, p10, s0]
      exact hvrdiv
    simpa only [s0, zigStep4Init] using h
  have hvp_fin : fin.vp = iv.vp / p10 := by
    have h : fin.vp = s0.vp / 10 ^ n := by
      dsimp only [fin, p10, s0]
      exact hvpdiv
    simpa only [s0, zigStep4Init] using h
  have hvm_fin : fin.vm = iv.vm / p10 := by
    have h : fin.vm = s0.vm / 10 ^ n := by
      dsimp only [fin, p10, s0]
      exact hvmdiv
    simpa only [s0, zigStep4Init] using h
  have hΔdiv : (iv.vp - iv.vm) / p10 ≤ fin.vp - fin.vm := by
    have hdiv := nat_div_sub_div_ge_div_sub iv.vp iv.vm p10 horder hdNpos
    rw [hvp_fin, hvm_fin]
    exact hdiv
  have hwle : fin.vp - fin.vm ≤ 9 := by
    have h := hwf
    dsimp only [fin] at h ⊢
    omega
  have hΔdiv_le9 : (iv.vp - iv.vm) / p10 ≤ 9 :=
    Nat.le_trans hΔdiv hwle
  have hNbound : (3 + mm) * P ≤ (10 * p10 + 1) * D := by
    rcases hdelta with h | ⟨h, hdvd⟩
    · have hΔge : Q - 1 ≤ iv.vp - iv.vm := by omega
      have hle_div : (Q - 1) / p10 ≤ 9 :=
        Nat.le_trans (Nat.div_le_div_right (c := p10) hΔge) hΔdiv_le9
      have hQle : Q ≤ 10 * p10 := by
        have hlt : (Q - 1) / p10 < 10 := by omega
        rw [Nat.div_lt_iff_lt_mul hdNpos] at hlt
        omega
      have hNdivQ : (3 + mm) * P / D ≤ Q := hQge
      have hNlt := nat_lt_div_succ_mul ((3 + mm) * P) D hD
      have hmul : ((3 + mm) * P / D + 1) * D ≤ (10 * p10 + 1) * D :=
        Nat.mul_le_mul_right D (by omega)
      omega
    · have hΔge : Q - 2 ≤ iv.vp - iv.vm := by omega
      have hle_div : (Q - 2) / p10 ≤ 9 :=
        Nat.le_trans (Nat.div_le_div_right (c := p10) hΔge) hΔdiv_le9
      have hQle : Q ≤ 10 * p10 + 1 := by
        have hlt : (Q - 2) / p10 < 10 := by omega
        rw [Nat.div_lt_iff_lt_mul hdNpos] at hlt
        omega
      have hQw : (3 + mm) * P ≤ Q * D := by
        have hw := nat_width_le_mul_of_dvd (U := U) (L := L) (P := P)
          (D := D) hD hLU hdvd
        have hQeq : Q = (U * P) / D - (L * P) / D := hQdef
        rw [hQeq]
        rwa [hUL_eq] at hw
      exact Nat.le_trans hQw (Nat.mul_le_mul_right D hQle)
  have hvr_le : iv.vr ≤ (C * P) / D + 1 := by
    rcases hfacts with h1 | h2 | h3 | h4
    · exact h1.2.1
    · exact h2.2.1
    · exact Nat.le_trans h3.2.1 (Nat.le_add_right _ 1)
    · exact Nat.le_trans h4.2.1 (Nat.le_add_right _ 1)
  have hvrD : iv.vr * D ≤ C * P + D := by
    have h1 : ((C * P) / D) * D ≤ C * P := Nat.div_mul_le_self (C * P) D
    have h2 := Nat.mul_le_mul_right D hvr_le
    have h3 : (((C * P) / D + 1) * D) = ((C * P) / D) * D + D := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hfin_vr1 : (fin.vr + 1) * (D * p10) ≤ C * P + D + D * p10 := by
    have hbasis : fin.vr * p10 ≤ iv.vr := by
      rw [hvr_fin]
      exact Nat.div_mul_le_self iv.vr p10
    have h1 : (fin.vr + 1) * p10 ≤ iv.vr + p10 := by
      have heq : (fin.vr + 1) * p10 = fin.vr * p10 + p10 := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 := Nat.mul_le_mul_right D h1
    have h3 : ((fin.vr + 1) * p10) * D = (fin.vr + 1) * (D * p10) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h4 : (iv.vr + p10) * D = iv.vr * D + p10 * D := Nat.add_mul _ _ _
    have h5 : p10 * D = D * p10 := Nat.mul_comm p10 D
    calc (fin.vr + 1) * (D * p10) = ((fin.vr + 1) * p10) * D := h3.symm
      _ ≤ (iv.vr + p10) * D := h2
      _ = iv.vr * D + p10 * D := h4
      _ = iv.vr * D + D * p10 := by rw [h5]
      _ ≤ C * P + D + D * p10 := by omega
  have hdNge : 1 ≤ p10 := Nat.one_le_pow n 10 (by decide)
  have htotal_aux :
      C * P + D + D * p10 < 100000000000000000 * (D * p10) := by
    have hDsum : D + D * p10 ≤ 2 * (D * p10) := by
      have hle : D ≤ D * p10 := by
        have := Nat.mul_le_mul_left D hdNge
        simpa using this
      omega
    have hcase : mm = 0 ∨ mm = 1 := by omega
    rcases hcase with hmm0' | hmm1
    · have hN3 : 3 * P ≤ (10 * p10 + 1) * D := by
        simpa [hmm0'] using hNbound
      have h3P : 3 * P ≤ 11 * (D * p10) := by
        have hle1 : 10 * p10 + 1 ≤ 11 * p10 := by omega
        have hle2 := Nat.mul_le_mul_right D hle1
        have heq : (11 * p10) * D = 11 * (D * p10) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        exact Nat.le_trans hN3 (by rwa [heq] at hle2)
      have hCval : C = 2 ^ 54 := by
        dsimp only [C]
        rw [hmm0 hmm0']
      have hC11 : C * 11 = 198158383604301824 := by
        rw [hCval]
      have h3CP : 3 * (C * P) ≤ 198158383604301824 * (D * p10) := by
        have hC3P : C * (3 * P) = 3 * (C * P) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have hmul := Nat.mul_le_mul_left C h3P
        rw [← hC3P]
        calc C * (3 * P) ≤ C * (11 * (D * p10)) := hmul
          _ = (C * 11) * (D * p10) := (Nat.mul_assoc C 11 (D * p10)).symm
          _ = 198158383604301824 * (D * p10) := by rw [hC11]
      have hMpos : 0 < D * p10 := Nat.mul_pos hD hdNpos
      have h3CP_lt : 3 * (C * P) <
          3 * (70000000000000000 * (D * p10)) := by
        calc 3 * (C * P) ≤ 198158383604301824 * (D * p10) := h3CP
          _ < 210000000000000000 * (D * p10) :=
              Nat.mul_lt_mul_of_pos_right (by decide) hMpos
          _ = 3 * (70000000000000000 * (D * p10)) := by
              rw [show (210000000000000000 : Nat) =
                3 * 70000000000000000 by decide, Nat.mul_assoc]
      have hCP_lt : C * P < 70000000000000000 * (D * p10) :=
        Nat.lt_of_mul_lt_mul_left h3CP_lt
      have hconst : (70000000000000000 + 2) * (D * p10) <
          100000000000000000 * (D * p10) :=
        Nat.mul_lt_mul_of_pos_right (by decide) hMpos
      have hsum_eq : C * P + D + D * p10 <
          (70000000000000000 + 2) * (D * p10) := by
        have harr : C * P + D + D * p10 =
            C * P + (D + D * p10) := Nat.add_assoc _ _ _
        rw [harr]
        have hstep1 := Nat.add_lt_add_right hCP_lt (D + D * p10)
        have hstep2 := Nat.add_le_add_left hDsum (70000000000000000 * (D * p10))
        have hstep3 := Nat.lt_of_lt_of_le hstep1 hstep2
        have heq : 70000000000000000 * (D * p10) + 2 * (D * p10) =
            (70000000000000000 + 2) * (D * p10) :=
          (Nat.add_mul 70000000000000000 2 (D * p10)).symm
        rwa [heq] at hstep3
      exact Nat.lt_trans hsum_eq hconst
    · have hN4 : 4 * P ≤ (10 * p10 + 1) * D := by
        simpa [hmm1] using hNbound
      have h4P : 4 * P ≤ 11 * (D * p10) := by
        have hle1 : 10 * p10 + 1 ≤ 11 * p10 := by omega
        have hle2 := Nat.mul_le_mul_right D hle1
        have heq : (11 * p10) * D = 11 * (D * p10) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        exact Nat.le_trans hN4 (by rwa [heq] at hle2)
      have hm2le : m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
      have hCPeq : C * P = m2 * (4 * P) := by
        dsimp only [C]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hCPle : C * P ≤ 99079191802150901 * (D * p10) := by
        rw [hCPeq]
        calc m2 * (4 * P) ≤ (2 ^ 53 - 1) * (11 * (D * p10)) :=
              Nat.mul_le_mul hm2le h4P
          _ = ((2 ^ 53 - 1) * 11) * (D * p10) := by rw [Nat.mul_assoc]
          _ = 99079191802150901 * (D * p10) := by
              rw [show (2 ^ 53 - 1) * 11 = 99079191802150901 by decide]
      have hMpos : 0 < D * p10 := Nat.mul_pos hD hdNpos
      have hsum_le : C * P + D + D * p10 ≤
          (99079191802150901 + 2) * (D * p10) := by
        have harr : C * P + D + D * p10 =
            C * P + (D + D * p10) := Nat.add_assoc _ _ _
        rw [harr]
        have hstep1 := Nat.add_le_add hCPle hDsum
        have heq : 99079191802150901 * (D * p10) + 2 * (D * p10) =
            (99079191802150901 + 2) * (D * p10) :=
          (Nat.add_mul 99079191802150901 2 (D * p10)).symm
        rwa [heq] at hstep1
      have hconst : (99079191802150901 + 2) * (D * p10) <
          100000000000000000 * (D * p10) :=
        Nat.mul_lt_mul_of_pos_right (by decide) hMpos
      exact Nat.lt_of_le_of_lt hsum_le hconst
  have hfinlt : (fin.vr + 1) * (D * p10) <
      100000000000000000 * (D * p10) :=
    Nat.lt_of_le_of_lt hfin_vr1 htotal_aux
  have hMpos : 0 < D * p10 := Nat.mul_pos hD hdNpos
  have hvrlt : fin.vr + 1 < 100000000000000000 :=
    Nat.lt_of_mul_lt_mul_right hfinlt
  have hrun : fin = zigStep4Fn (zigStep4Init iv) := rfl
  rw [← hrun]
  unfold zigStep4Mantissa
  have hle : fin.vr + (if zigStep4RoundUp iv.acceptBounds fin then 1 else 0) ≤
      fin.vr + 1 := by
    split <;> omega
  omega

/-- Mirror of `EncoderFloatRyuShape`'s private decoded-mantissa range fact. -/
private theorem decode_m2_lt (bits : UInt64) :
    (zigDecodeFiniteF64 bits).m2 < 2 ^ 53 := by
  unfold zigDecodeFiniteF64 zigIeeeMantissa
  dsimp only
  have hmant : bits.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  by_cases h : zigIeeeExponent bits = 0
  · simp only [h, if_true]; omega
  · simp only [h, if_false]; omega

private theorem decode_mm_le (bits : UInt64) :
    (zigDecodeFiniteF64 bits).mmShift ≤ 1 := by
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases h : (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0)
  · simp only [h, if_true]; omega
  · simp only [h, if_false]; omega

private theorem decode_m2_pos_of_ne (bits : UInt64)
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

private theorem decode_m2_eq_of_mm_zero (bits : UInt64)
    (hmm : (zigDecodeFiniteF64 bits).mmShift = 0) :
    (zigDecodeFiniteF64 bits).m2 = 2 ^ 52 := by
  unfold zigDecodeFiniteF64 at hmm ⊢
  dsimp only at hmm ⊢
  by_cases h : (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0)
  · simp only [h, if_true] at hmm
    exact absurd hmm (by decide)
  · have hne : ¬ (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0) := h
    have hmant : zigIeeeMantissa bits = 0 := by
      by_cases hm : zigIeeeMantissa bits = 0
      · exact hm
      · exact False.elim (hne (Or.inl hm))
    have hexp : zigIeeeExponent bits ≠ 0 := by
      intro he
      exact hne (Or.inr he)
    simp [hexp, hmant]

private theorem endpointFacts_of_pos_bounds
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q < 342 → zigInvPow5PairApprox q (inv q))
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) (he2le : d.e2 ≤ 969)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3EndpointFacts (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (2 ^ d.e2.toNat) (10 ^ zigPosStep3Q d.e2.toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  have h := zigStep3Pos_bounds inv pow hinv d he2 he2le hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  apply zigStep3EndpointFacts_of_parts
    (zigStep3Finite (zigRyu64BackendMk inv pow) d)
    (2 ^ d.e2.toNat) (10 ^ zigPosStep3Q d.e2.toNat)
    (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2)
    (fun m => (m * zigPairValue (inv (zigPosStep3Q d.e2.toNat))) /
      2 ^ zigPosStep3J d.e2.toNat)
  · exact hvm
  · exact hvr
  · exact hvp
  · exact hb

private theorem endpointFacts_of_neg_bounds
    (inv pow : Nat → ZigU64Pair)
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) (he2ge : -1076 ≤ d.e2)
    (hm2lt : d.m2 < 2 ^ 53) (hmm : d.mmShift ≤ 1) (hm2pos : 0 < d.m2) :
    ZigStep3EndpointFacts (zigStep3Finite (zigRyu64BackendMk inv pow) d)
      (5 ^ (-d.e2).toNat) (10 ^ zigNegStep3Q (-d.e2).toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2) := by
  have h := zigStep3Neg_bounds inv pow hpow d he2 he2ge hm2lt hmm hm2pos
  dsimp only at h
  obtain ⟨hvm, hvr, hvp, hb⟩ := h
  apply zigStep3EndpointFacts_of_parts
    (zigStep3Finite (zigRyu64BackendMk inv pow) d)
    (5 ^ (-d.e2).toNat) (10 ^ zigNegStep3Q (-d.e2).toNat)
    (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2)
    (fun m => (m * zigPairValue (pow (zigNegStep3I (-d.e2).toNat))) /
      2 ^ zigNegStep3J (-d.e2).toNat)
  · exact hvm
  · exact hvr
  · exact hvp
  · exact hb

/-- For any backend whose inverse and power table pairs satisfy the checked
scaled-power approximation bounds, every finite binary64 bit pattern yields a
selected decimal mantissa below `10^17`. -/
private theorem zigBinaryToDecimalF64_mantissa_lt_mk
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q < 342 → zigInvPow5PairApprox q (inv q))
    (hpow : ∀ i : Nat, i < 326 → zigPow5PairApprox i (pow i))
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    (zigBinaryToDecimalF64 (zigRyu64BackendMk inv pow) bits).mantissa <
      100000000000000000 := by
  let d := zigDecodeFiniteF64 bits
  have hsp : zigIeeeExponent bits ≠ 2047 :=
    float_ofBits_ieeeExponent_ne_2047 bits hfin
  unfold zigBinaryToDecimalF64
  dsimp only
  by_cases hzero : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0
  · rw [if_pos hzero]
    change (0 : Nat) < 100000000000000000
    decide
  · rw [if_neg hzero, if_neg hsp]
    have he2b := zigDecodeFiniteF64_e2_bounds bits hfin
    have hm2lt : d.m2 < 2 ^ 53 := decode_m2_lt bits
    have hmm : d.mmShift ≤ 1 := decode_mm_le bits
    have hnz' : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0 := by
      by_cases h1 : zigIeeeExponent bits = 0
      · right
        intro h2
        exact hzero ⟨h1, h2⟩
      · left
        exact h1
    have hm2pos : 0 < d.m2 := by
      dsimp only [d]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
        (decode_m2_pos_of_ne bits hnz')
    have hmm0 : d.mmShift = 0 → d.m2 = 2 ^ 52 :=
      fun h => decode_m2_eq_of_mm_zero bits h
    by_cases he2 : 0 ≤ d.e2
    · have he2le : d.e2 ≤ 969 := by
        dsimp only [d]; exact he2b.2
      have heNat : d.e2.toNat ≤ 969 := by
        have hcast : ((d.e2.toNat : Nat) : Int) = d.e2 :=
          Int.toNat_of_nonneg he2
        omega
      have hscale := (zigPosStep3Scale_bounds d.e2.toNat heNat).1
      have hD : 0 < 10 ^ zigPosStep3Q d.e2.toNat :=
        Nat.pow_pos (by decide : 0 < 10)
      have hfac := endpointFacts_of_pos_bounds inv pow hinv d he2 he2le
        hm2lt hmm hm2pos
      exact zigStep4_selected_mantissa_lt_of_endpointFacts
        (zigStep3Finite (zigRyu64BackendMk inv pow) d)
        d.m2 d.mmShift (2 ^ d.e2.toNat)
        (10 ^ zigPosStep3Q d.e2.toNat)
        hm2lt hm2pos hmm hmm0 hD hscale hfac
    · have he2ge : -1076 ≤ d.e2 := by
        dsimp only [d]; exact he2b.1
      have hn : (-d.e2).toNat ≤ 1076 := by
        have hcast : (((-d.e2).toNat : Nat) : Int) = -d.e2 :=
          Int.toNat_of_nonneg (by omega)
        omega
      have hscale := (zigNegStep3Scale_bounds (-d.e2).toNat hn).1
      have hD : 0 < 10 ^ zigNegStep3Q (-d.e2).toNat :=
        Nat.pow_pos (by decide : 0 < 10)
      have hfac := endpointFacts_of_neg_bounds inv pow hpow d he2 he2ge
        hm2lt hmm hm2pos
      exact zigStep4_selected_mantissa_lt_of_endpointFacts
        (zigStep3Finite (zigRyu64BackendMk inv pow) d)
        d.m2 d.mmShift (5 ^ (-d.e2).toNat)
        (10 ^ zigNegStep3Q (-d.e2).toNat)
        hm2lt hm2pos hmm hmm0 hD hscale hfac

/-- The pinned `Backend64_TablesFull` Ryu backend selects mantissas below
`10^17` for every finite binary64 bit pattern. -/
theorem zigRyu64FullBackend_mantissa_lt :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 zigRyu64FullBackend bits).mantissa <
        100000000000000000 :=
  fun bits hfin => zigBinaryToDecimalF64_mantissa_lt_mk
    zigFullComputeInvPow5 zigFullComputePow5
    zigFullInvPow5PairApprox zigFullPow5PairApprox bits hfin

/-- The pinned `Backend64_TablesSmall` Ryu backend selects mantissas below
`10^17` for every finite binary64 bit pattern. -/
theorem zigRyu64SmallBackend_mantissa_lt :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 zigRyu64SmallBackend bits).mantissa <
        100000000000000000 :=
  fun bits hfin => zigBinaryToDecimalF64_mantissa_lt_mk
    zigSmallComputeInvPow5 zigSmallComputePow5
    zigSmallInvPow5PairApprox zigSmallPow5PairApprox bits hfin

private theorem int_sub_shift_of_add_eq {a b c : Int}
    (h : a + c - 1 = b) : a = b - (c - 1) := by
  omega

private theorem int_add_sub_shift_self (a c : Int) :
    (a + c - 1) - (c - 1) = a := by
  omega

/-- `parseDecimal?` reads a restricted scientific spelling as the decimal
`±m × 10^(exp - (digitCount m - 1))` denoted by the normalized spelling. -/
theorem parseDecimal_zigScientificSpelling {neg : Bool} {m : Nat} {exp : Int}
    {sci : List UInt8} (h : ZigScientificSpelling neg m exp sci) :
    Zjson.Python.Dumps.parseDecimal?
        (LeanLLVM.JSON.ByteString.literal sci) =
      some (neg, m,
        exp - (Int.ofNat (Zjson.Python.Dumps.digitCount m) - 1)) := by
  have hk := ScientificSpelling_keyParts (h.toScientificSpelling)
  unfold Zjson.Python.Dumps.keyParts? at hk
  cases hd : Zjson.Python.Dumps.parseDecimal?
      (LeanLLVM.JSON.ByteString.literal sci) with
  | none =>
      simp only [hd] at hk ⊢
      cases hk
  | some p =>
      rcases p with ⟨neg', m', e'⟩
      simp only [hd] at hk ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨hneg, hm, hexp⟩
      subst hneg
      subst hm
      exact congrArg some (Prod.ext rfl (Prod.ext rfl
        (int_sub_shift_of_add_eq hexp)))

/-- `parseDecimal?` reads the default-precision finite scientific bytes of a
decimal as exactly that decimal's sign, mantissa and exponent. -/
theorem parseDecimal_zigFormatScientificPlain (d : ZigFloatDecimal)
    (hm : d.mantissa < 100000000000000000)
    (hexp : (d.exponent +
      (Zjson.Python.Dumps.digitCount d.mantissa : Int) - 1).natAbs <
        100000000000000000) :
    Zjson.Python.Dumps.parseDecimal?
        (LeanLLVM.JSON.ByteString.literal (zigFormatScientificPlain d)) =
      some (d.sign, d.mantissa, d.exponent) := by
  have hsp := zigFormatScientificPlain_scientificSpelling d hm hexp
  have hp := parseDecimal_zigScientificSpelling hsp
  rw [hp]
  have hidx : (d.exponent +
        (Zjson.Python.Dumps.digitCount d.mantissa : Int) - 1) -
      (Int.ofNat (Zjson.Python.Dumps.digitCount d.mantissa) - 1) =
        d.exponent := by
    rw [show (Zjson.Python.Dumps.digitCount d.mantissa : Int) =
        Int.ofNat (Zjson.Python.Dumps.digitCount d.mantissa) from rfl]
    exact int_add_sub_shift_self d.exponent
      (Int.ofNat (Zjson.Python.Dumps.digitCount d.mantissa))
  rw [hidx]

/-- Byte-level `DecimalModel` of the default-precision scientific bytes is the
exact `Float.Model.ofScientific` model equation for the parsed decimal. -/
theorem decimalModel_zigFormatScientificPlain_iff
    (d : ZigFloatDecimal) (f : Float)
    (hm : d.mantissa < 100000000000000000)
    (hexp : (d.exponent +
      (Zjson.Python.Dumps.digitCount d.mantissa : Int) - 1).natAbs <
        100000000000000000) :
    Zjson.Python.Dumps.DecimalModel
        (LeanLLVM.JSON.ByteString.literal (zigFormatScientificPlain d)) f ↔
      (if d.sign then
         -(Float.ofModel (Float.Model.ofScientific d.mantissa d.exponent))
       else
         Float.ofModel (Float.Model.ofScientific d.mantissa d.exponent)).toModel =
        f.toModel := by
  unfold Zjson.Python.Dumps.DecimalModel
  rw [parseDecimal_zigFormatScientificPlain d hm hexp]

/-- Byte-level `DecimalModel` of a restricted scientific spelling is the
`Float.Model.ofScientific` equation for its normalized mantissa and exponent. -/
theorem decimalModel_zigScientificSpelling_iff
    {neg : Bool} {m : Nat} {exp : Int} {sci : List UInt8}
    (hsci : ZigScientificSpelling neg m exp sci) (f : Float) :
    Zjson.Python.Dumps.DecimalModel (LeanLLVM.JSON.ByteString.literal sci) f ↔
      (if neg then
         -(Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (Zjson.Python.Dumps.digitCount m) - 1))))
       else
         Float.ofModel (Float.Model.ofScientific m
           (exp - (Int.ofNat (Zjson.Python.Dumps.digitCount m) - 1)))).toModel =
        f.toModel := by
  unfold Zjson.Python.Dumps.DecimalModel
  rw [parseDecimal_zigScientificSpelling hsci]

/-! ## Concrete scientific witnesses -/

open Zjson.Python.Dumps
open LeanLLVM.JSON.ByteString

private theorem zigBinaryToDecimalF64_zero_backend (t : ZigRyu64Backend) :
    zigBinaryToDecimalF64 t 0 =
      { mantissa := 0, exponent := 0, sign := false } := by
  unfold zigBinaryToDecimalF64
  have hs : zigIeeeSign 0 = false := by decide
  have hm : zigIeeeMantissa 0 = 0 := by decide
  have he : zigIeeeExponent 0 = 0 := by decide
  simp [hs, hm, he]

private theorem zigRenderScientific_zero_bytes (t : ZigRyu64Backend) :
    zigRenderScientific t (Float.ofBits 0) =
      literal [0x30, 0x65, 0x30] := by
  apply eq_of_data_toList_eq
  have hbits : Float.toBits (Float.ofBits 0) = 0 := by decide
  simp only [zigRenderScientific, data_toList_literal, hbits,
    zigBinaryToDecimalF64_zero_backend]
  decide

private theorem zigRenderScientific_zero_spec (t : ZigRyu64Backend) :
    ScientificRenderSpec (zigRenderScientific t (Float.ofBits 0))
      (Float.ofBits 0) := by
  have hbytes := zigRenderScientific_zero_bytes t
  unfold ScientificRenderSpec
  refine ⟨false, 0, 0, ?_, ?_, ?_⟩
  · have hlist : (zigRenderScientific t (Float.ofBits 0)).data.toList =
        [0x30, 0x65, 0x30] := by
      rw [hbytes]
      rfl
    rw [hlist]
    unfold ZigScientificSpelling
    decide
  · rw [hbytes]
    unfold DecimalModel
    rw [show parseDecimal? (literal [0x30, 0x65, 0x30]) =
      some (false, 0, 0) by decide]
    decide
  · intro neg' m' exp' sci' _ _
    have hd0 : digitCount 0 = 1 := by
      rw [digitCount, ← decSpelling_eq_decimalDigitList,
        decSpelling_lt 0 (by decide)]
      simp
    have hpos : 1 ≤ digitCount m' := by
      rw [digitCount, ← decSpelling_eq_decimalDigitList]
      exact List.length_pos_iff.mpr (decSpelling_spec m').1
    omega

theorem witness_zigRyu64Full_zero_scientific :
    Float.isFinite (Float.ofBits 0) = true ∧
      zigRenderScientific zigRyu64FullBackend (Float.ofBits 0) =
        literal [0x30, 0x65, 0x30] ∧
      ScientificRenderSpec (zigRenderScientific zigRyu64FullBackend
        (Float.ofBits 0)) (Float.ofBits 0) :=
  ⟨by decide,
    zigRenderScientific_zero_bytes zigRyu64FullBackend,
    zigRenderScientific_zero_spec zigRyu64FullBackend⟩

theorem witness_zigRyu64Small_zero_scientific :
    Float.isFinite (Float.ofBits 0) = true ∧
      zigRenderScientific zigRyu64SmallBackend (Float.ofBits 0) =
        literal [0x30, 0x65, 0x30] ∧
      ScientificRenderSpec (zigRenderScientific zigRyu64SmallBackend
        (Float.ofBits 0)) (Float.ofBits 0) :=
  ⟨by decide,
    zigRenderScientific_zero_bytes zigRyu64SmallBackend,
    zigRenderScientific_zero_spec zigRyu64SmallBackend⟩

#print axioms zigPow5Factor_dvd
#print axioms zigMultipleOfPowerOf5_dvd
#print axioms zigPosStep3Q_eq_shape
#print axioms zigPosStep3J_int_eq_shape
#print axioms zigPosStep3Q_le_self
#print axioms zigPosStep3_e_le_shift_data
#print axioms zigNegStep3Q_le_self
#print axioms zigNegStep3_shifts_le
#print axioms zigPosStep3J_int_eq
#print axioms zigNegStep3J_int_eq
#print axioms zigStep3Finite_pos_components
#print axioms zigStep3Finite_neg_components
#print axioms zigMulShift64_exact_floor_sides
#print axioms zigPosAdjust_dvd
#print axioms zigNegAdjust_dvd
#print axioms zigStep3Pos_bounds
#print axioms zigStep3Neg_bounds
#print axioms zigStep4Fn_summary
#print axioms zigStep3EndpointFacts_of_parts
#print axioms zigBinaryToDecimalF64_mantissa_lt_mk
#print axioms zigRyu64FullBackend_mantissa_lt
#print axioms zigRyu64SmallBackend_mantissa_lt
#print axioms witness_zigRyu64Full_zero_scientific
#print axioms witness_zigRyu64Small_zero_scientific
#print axioms int_sub_shift_of_add_eq
#print axioms int_add_sub_shift_self
#print axioms parseDecimal_zigScientificSpelling
#print axioms parseDecimal_zigFormatScientificPlain
#print axioms decimalModel_zigFormatScientificPlain_iff
#print axioms decimalModel_zigScientificSpelling_iff

end Zjson.Theory.ZigSubset.Encoder
