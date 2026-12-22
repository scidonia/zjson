/-
Concrete binary64 Ryu backend shape for the pinned Zig 0.17.1 tables.

This module instantiates `ZigRyu64BackendShape` for the exact
`Backend64_TablesFull` and `Backend64_TablesSmall` table computations of
`EncoderFloatRyuTables`, proving the structural constants, the `mulShift64`
`u64` range, and the Step-3 trailing-flagged lower-endpoint positivity from
the kernel-checked table value bounds.  Ryu interval containment, decimal
round trip and shortest-digit correctness are proved for both concrete
shipped backends in `EncoderFloatRyuDecimal`
(`zigRyuExactIntervalContainment_proved`, `zigRyuDecimalModel_proved`,
`zigRyuShortestDecimal_proved`).
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuTables

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Concrete Ryu backend shape -/

/-- The Step-3 positive-exponent scale `q = log10Pow2(e) - [e > 3]`. -/
def zigStep3PosQ (e : Nat) : Nat :=
  zigLog10Pow2 e - (if 3 < e then 1 else 0)

/-- The Step-3 positive-exponent shift `i = -e + q + (125 + pow5Bits q - 1)`. -/
def zigStep3PosI (e : Nat) : Int :=
  -(e : Int) + (zigStep3PosQ e : Int) +
    ((125 : Int) + (zigPow5Bits (zigStep3PosQ e) : Int) - 1)

/-- Every `e < 77` giving a trailing-flagged positive-exponent Step-3 result
has shift `i` in `[118, 125]`. -/
theorem zigStep3PosI_bounds :
    ∀ e : Nat, e < 77 →
      118 ≤ zigStep3PosI e ∧ zigStep3PosI e ≤ 125 := by
  have h : (List.range 77).all (fun e =>
      decide (118 ≤ zigStep3PosI e) &&
        decide (zigStep3PosI e ≤ 125)) = true := by
    decide
  intro e he
  have hmem : e ∈ List.range 77 := List.mem_range.mpr he
  have hb := List.all_eq_true.mp h e hmem
  simpa using hb

private theorem int_shift_eq_of_bounds {i : Int} (hlo : 118 ≤ i) (hhi : i ≤ 125) :
    i = ((64 + (i.toNat - 64) : Nat) : Int) ∧
      54 ≤ i.toNat - 64 ∧ i.toNat - 64 ≤ 61 := by
  have hnn : 0 ≤ i := by omega
  have hcast : ((i.toNat : Nat) : Int) = i := Int.toNat_of_nonneg hnn
  constructor
  · omega
  · constructor <;> omega

private theorem zigDecodeFiniteF64_m2_lt (bits : UInt64) :
    (zigDecodeFiniteF64 bits).m2 < 2 ^ 53 := by
  unfold zigDecodeFiniteF64 zigIeeeMantissa
  dsimp only
  have hmant : bits.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  by_cases h : zigIeeeExponent bits = 0
  · simp [h]
    omega
  · simp [h]
    omega

private theorem zigDecodeFiniteF64_mmShift_le (bits : UInt64) :
    (zigDecodeFiniteF64 bits).mmShift ≤ 1 := by
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases h : (zigIeeeMantissa bits ≠ 0 ∨ zigIeeeExponent bits = 0)
  · simp only [if_pos h]
    decide
  · simp only [if_neg h]
    decide

private theorem zigDecodeFiniteF64_m2_pos_of_ne (bits : UInt64)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    1 ≤ (zigDecodeFiniteF64 bits).m2 := by
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases h : zigIeeeExponent bits = 0
  · simp only [if_pos h]
    rcases hnz with h1 | h2
    · exact absurd h h1
    · exact Nat.pos_of_ne_zero h2
  · simp only [if_neg h]
    have h52 : 1 ≤ 2 ^ 52 := by decide
    omega

private theorem zigDecodeFiniteF64_m2_eq_of_e2_nonneg (bits : UInt64)
    (he2 : 0 ≤ (zigDecodeFiniteF64 bits).e2) :
    zigIeeeExponent bits ≠ 0 ∧
      (zigDecodeFiniteF64 bits).m2 = 2 ^ 52 + zigIeeeMantissa bits ∧
      (zigDecodeFiniteF64 bits).e2 = (zigIeeeExponent bits : Int) - 1077 := by
  by_cases h : zigIeeeExponent bits = 0
  · simp [zigDecodeFiniteF64, h] at he2
  · refine ⟨h, ?_, ?_⟩ <;> simp [zigDecodeFiniteF64, h]

private theorem zigStep3Finite_e2_nonneg_vm_eq (t : ZigRyu64Backend)
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2) :
    (zigStep3Finite t d).vm =
      t.mulShift (4 * d.m2 - 1 - d.mmShift)
        (t.computeInvPow5 (zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0)))
        (-d.e2 + ((zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) : Nat) : Int) +
          ((t.pow5InvBitCount : Int) +
            (zigPow5Bits (zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0)) : Int) - 1)) := by
  simp [zigStep3Finite, he2]

private theorem zigStep3Finite_e2_neg_vm_eq (t : ZigRyu64Backend)
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2) :
    (zigStep3Finite t d).vm =
      t.mulShift (4 * d.m2 - 1 - d.mmShift)
        (t.computePow5 ((-d.e2).toNat -
          (zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0))))
        (((zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0) : Nat) : Int) -
          ((zigPow5Bits ((-d.e2).toNat -
              (zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0))) : Int) -
            (t.pow5BitCount : Int))) := by
  simp [zigStep3Finite, he2]

private theorem zigStep3Finite_e2_nonneg_q_le (t : ZigRyu64Backend)
    (d : ZigDecodedF64) (he2 : 0 ≤ d.e2)
    (h : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) ≤ t.bound1 := by
  unfold zigStep3Finite at h
  simp only [if_pos he2] at h
  by_cases hb : decide (zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) ≤ t.bound1) = true
  · exact of_decide_eq_true hb
  · simp [hb] at h
    rw [Nat.sub_le_iff_le_add]
    exact h.1

private theorem zigStep3Finite_e2_neg_trailing (t : ZigRyu64Backend)
    (d : ZigDecodedF64) (he2 : ¬ 0 ≤ d.e2)
    (h : (zigStep3Finite t d).vmIsTrailingZeros = true) :
    zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0) ≤ 1 ∧
      d.acceptBounds = true ∧ d.mmShift = 1 := by
  unfold zigStep3Finite at h
  simp only [if_neg he2] at h
  by_cases hq : decide (zigLog10Pow5 (-d.e2).toNat - (if 1 < -d.e2 then 1 else 0) ≤ 1) = true
  · have hqle := of_decide_eq_true hq
    simp only [if_pos hq] at h
    by_cases ha : d.acceptBounds = true
    · simp only [if_pos ha] at h
      have hmm : d.mmShift = 1 := of_decide_eq_true h
      exact ⟨hqle, ha, hmm⟩
    · simp only [if_neg ha] at h
      exact absurd h (by decide)
  · simp [hq] at h
    rw [Nat.sub_le_iff_le_add]
    exact ⟨h.1, h.2⟩

theorem zigStep3Finite_mk_trailing_vm_positive
    (inv pow : Nat → ZigU64Pair)
    (hinv : ∀ q : Nat, q < 22 → ZigPairInRange (inv q))
    (hpow : ∀ i : Nat, i < 4 → ZigPairInRange (pow i))
    (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0)
    (hflag : (zigStep3Finite (zigRyu64BackendMk inv pow)
        (zigDecodeFiniteF64 bits)).vmIsTrailingZeros = true) :
    0 < (zigStep3Finite (zigRyu64BackendMk inv pow)
        (zigDecodeFiniteF64 bits)).vm := by
  let d := zigDecodeFiniteF64 bits
  let t := zigRyu64BackendMk inv pow
  have hflag' : (zigStep3Finite t d).vmIsTrailingZeros = true := by
    simpa [t, d] using hflag
  have hm2lt : d.m2 < 2 ^ 53 := zigDecodeFiniteF64_m2_lt bits
  have hmmle : d.mmShift ≤ 1 := zigDecodeFiniteF64_mmShift_le bits
  have h4m2 : 4 * d.m2 < 2 ^ 55 := by
    have hmle : d.m2 ≤ 2 ^ 53 - 1 := Nat.le_sub_one_of_lt hm2lt
    have hmul : 4 * d.m2 ≤ 4 * (2 ^ 53 - 1) := Nat.mul_le_mul (Nat.le_refl 4) hmle
    have hconst : 4 * (2 ^ 53 - 1) < 2 ^ 55 := by decide
    exact Nat.lt_of_le_of_lt hmul hconst
  have hm55 : 4 * d.m2 - 1 - d.mmShift < 2 ^ 55 := by
    omega
  by_cases he2 : 0 ≤ d.e2
  · have hqle := zigStep3Finite_e2_nonneg_q_le t d he2 hflag'
    have hdec := zigDecodeFiniteF64_m2_eq_of_e2_nonneg bits he2
    have hq21 : zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) ≤ 21 := by
      simpa [t, zigRyu64BackendMk] using hqle
    have he2le : d.e2 ≤ 76 := by
      by_cases hle : d.e2 ≤ 76
      · exact hle
      · exfalso
        have hgt : 76 < d.e2 := by omega
        have hgt3 : 3 < d.e2 := by omega
        have hqlog : zigLog10Pow2 d.e2.toNat ≤ 22 := by
          rw [if_pos hgt3] at hq21
          omega
        have htoNat : ((d.e2.toNat : Nat) : Int) = d.e2 :=
          Int.toNat_of_nonneg he2
        have hn77 : 77 ≤ d.e2.toNat := by omega
        unfold zigLog10Pow2 at hqlog
        have hlt23 : d.e2.toNat * 169464822037455 < 23 * 2 ^ 49 := by
          have hlt : d.e2.toNat * 169464822037455 / 2 ^ 49 < 23 := by omega
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 49)).mp hlt
        have hge : 77 * 169464822037455 ≤ d.e2.toNat * 169464822037455 := by
          exact Nat.mul_le_mul_right _ hn77
        have hconst : 23 * 2 ^ 49 ≤ 77 * 169464822037455 := by decide
        have hcontra : d.e2.toNat * 169464822037455 <
            d.e2.toNat * 169464822037455 :=
          Nat.lt_of_lt_of_le hlt23 (Nat.le_trans hconst hge)
        exact Nat.lt_irrefl _ hcontra
    let e := d.e2.toNat
    have hde : (e : Int) = d.e2 := Int.toNat_of_nonneg he2
    have hqdef : zigStep3PosQ e =
        zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) := by
      unfold zigStep3PosQ
      congr 1
      by_cases h : 3 < d.e2
      · have h' : 3 < e := by omega
        simp [h, h']
      · have h' : ¬ 3 < e := by omega
        simp [h, h']
    have hq22 : zigStep3PosQ e < 22 := by
      rw [hqdef]
      omega
    have hi_eq :
        (-d.e2 + ((zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0) : Nat) : Int) +
          ((t.pow5InvBitCount : Int) +
            (zigPow5Bits (zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0)) : Int) - 1)) =
        zigStep3PosI e := by
      have hneg : -d.e2 = -(e : Int) := by rw [hde]
      simp only [t, zigRyu64BackendMk]
      rw [hneg, ← hqdef]
      unfold zigStep3PosI
      rfl
    have hvb : (zigStep3Finite t d).vm =
        zigMulShift64 (4 * d.m2 - 1 - d.mmShift)
          (inv (zigStep3PosQ e)) (zigStep3PosI e) := by
      rw [zigStep3Finite_e2_nonneg_vm_eq t d he2]
      rw [hi_eq]
      simp only [t, zigRyu64BackendMk]
      rw [← hqdef]
    change 0 < (zigStep3Finite t d).vm
    rw [hvb]
    have hm2ge : 2 ≤ d.m2 := by
      rw [hdec.2.1]
      have h52 : 2 ≤ 2 ^ 52 := by decide
      omega
    have hm6 : 6 ≤ 4 * d.m2 - 1 - d.mmShift := by omega
    have he_lt : e < 77 := by omega
    have hib := zigStep3PosI_bounds e he_lt
    have hshift := int_shift_eq_of_bounds hib.1 hib.2
    have hk61 : (zigStep3PosI e).toNat - 64 ≤ 61 := hshift.2.2
    have hk54 : 54 ≤ (zigStep3PosI e).toNat - 64 := hshift.2.1
    have hk64 : (zigStep3PosI e).toNat - 64 < 64 := by omega
    rw [hshift.1]
    exact zigMulShift64_of_pairRange_pos (4 * d.m2 - 1 - d.mmShift)
      (inv (zigStep3PosQ e)) ((zigStep3PosI e).toNat - 64)
      hk64 hk61 hk54 hm6 hm55 (hinv (zigStep3PosQ e) hq22)
  · have htrail := zigStep3Finite_e2_neg_trailing t d he2 hflag'
    have hacc : d.acceptBounds = true := htrail.2.1
    have hmm1 : d.mmShift = 1 := htrail.2.2
    have hm2even : d.m2 % 2 = 0 := by
      have h := hacc
      change (zigDecodeFiniteF64 bits).acceptBounds = true at h
      unfold zigDecodeFiniteF64 at h
      dsimp only at h
      simpa [d, zigDecodeFiniteF64] using h
    have hm2pos : 1 ≤ d.m2 := zigDecodeFiniteF64_m2_pos_of_ne bits hnz
    have hm2ge : 2 ≤ d.m2 := by omega
    have hm6 : 6 ≤ 4 * d.m2 - 1 - d.mmShift := by omega
    let n := (-d.e2).toNat
    have hn_def : n = (-d.e2).toNat := rfl
    have hncast : ((n : Nat) : Int) = -d.e2 := by
      rw [hn_def]
      exact Int.toNat_of_nonneg (by omega)
    have hn1 : 1 ≤ n := by omega
    have hif : (if (1 : Int) < -d.e2 then 1 else 0) =
        (if (1 : Nat) < n then 1 else 0) := by
      by_cases h : (1 : Int) < -d.e2
      · have h' : 1 < n := by omega
        simp [h, h']
      · have h' : ¬ 1 < n := by omega
        simp [h, h']
    have hn4 : n ≤ 4 := by
      by_cases hle : n ≤ 4
      · exact hle
      · exfalso
        have hn5 : 5 ≤ n := by omega
        have hq1 := htrail.1
        rw [← hn_def, hif] at hq1
        have hlt : (if (1 : Nat) < n then 1 else 0) = 1 := by
          have hgt : 1 < n := by omega
          simp [hgt]
        rw [hlt] at hq1
        have hqlog : zigLog10Pow5 n ≤ 2 := by omega
        unfold zigLog10Pow5 at hqlog
        have hlt3 : n * 196742565691928 < 3 * 2 ^ 48 := by
          have hlt : n * 196742565691928 / 2 ^ 48 < 3 := by omega
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 48)).mp hlt
        have hge : 5 * 196742565691928 ≤ n * 196742565691928 := by
          exact Nat.mul_le_mul_right _ hn5
        have hconst : 3 * 2 ^ 48 ≤ 5 * 196742565691928 := by decide
        have hcontra : n * 196742565691928 < n * 196742565691928 :=
          Nat.lt_of_lt_of_le hlt3 (Nat.le_trans hconst hge)
        exact Nat.lt_irrefl _ hcontra
    have hncases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    change 0 < (zigStep3Finite t d).vm
    rw [zigStep3Finite_e2_neg_vm_eq t d he2]
    simp only [t, zigRyu64BackendMk]
    rw [← hn_def, hif]
    rcases hncases with h1 | h2 | h3 | h4
    · rw [h1]
      change 0 < zigMulShift64 (4 * d.m2 - 1 - d.mmShift)
        (pow 1) ((64 + 58 : Nat) : Int)
      exact zigMulShift64_of_pairRange_pos _ _ 58
        (by decide) (by decide) (by decide) hm6 hm55 (hpow 1 (by decide))
    · rw [h2]
      change 0 < zigMulShift64 (4 * d.m2 - 1 - d.mmShift)
        (pow 2) ((64 + 56 : Nat) : Int)
      exact zigMulShift64_of_pairRange_pos _ _ 56
        (by decide) (by decide) (by decide) hm6 hm55 (hpow 2 (by decide))
    · rw [h3]
      change 0 < zigMulShift64 (4 * d.m2 - 1 - d.mmShift)
        (pow 2) ((64 + 57 : Nat) : Int)
      exact zigMulShift64_of_pairRange_pos _ _ 57
        (by decide) (by decide) (by decide) hm6 hm55 (hpow 2 (by decide))
    · rw [h4]
      change 0 < zigMulShift64 (4 * d.m2 - 1 - d.mmShift)
        (pow 3) ((64 + 55 : Nat) : Int)
      exact zigMulShift64_of_pairRange_pos _ _ 55
        (by decide) (by decide) (by decide) hm6 hm55 (hpow 3 (by decide))

/-- Concrete non-vacuity witness for the conditional Step-3 positivity
contract: the finite nonzero bit pattern `0x4350000000000002` has the
trailing-zero Step-3 flag set and a positive lower endpoint for both the full
and small concrete backends. -/
theorem witness_zigRyu64_trailing_vm :
    let bits : UInt64 := UInt64.ofNat 0x4350000000000002
    let d := zigDecodeFiniteF64 bits
    Float.isFinite (Float.ofBits bits) = true ∧
      (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) ∧
      (zigStep3Finite zigRyu64FullBackend d).vmIsTrailingZeros = true ∧
      0 < (zigStep3Finite zigRyu64FullBackend d).vm ∧
      (zigStep3Finite zigRyu64SmallBackend d).vmIsTrailingZeros = true ∧
      0 < (zigStep3Finite zigRyu64SmallBackend d).vm := by
  decide

/-- The pinned `Backend64_TablesFull` backend satisfies the structural backend
shape, including `mulShift` range and Step-3 trailing-endpoint positivity. -/
theorem zigRyu64FullBackend_shape :
    ZigRyu64BackendShape zigRyu64FullBackend :=
  { pow5InvBitCount_eq := rfl
    pow5BitCount_eq := rfl
    bound1_eq := rfl
    bound2_eq := rfl
    adjustQ_eq := rfl
    mulShift_lt := fun m p j => zigMulShift64_lt m p j
    step3_trailing_vm_positive := fun bits hfin hnz hflag =>
      zigStep3Finite_mk_trailing_vm_positive
        zigFullComputeInvPow5 zigFullComputePow5
        zigFullInvPow5_range zigFullPow5_range bits hfin hnz hflag }

/-- The pinned `Backend64_TablesSmall` backend satisfies the structural backend
shape with the small-table computation functions. -/
theorem zigRyu64SmallBackend_shape :
    ZigRyu64BackendShape zigRyu64SmallBackend :=
  { pow5InvBitCount_eq := rfl
    pow5BitCount_eq := rfl
    bound1_eq := rfl
    bound2_eq := rfl
    adjustQ_eq := rfl
    mulShift_lt := fun m p j => zigMulShift64_lt m p j
    step3_trailing_vm_positive := fun bits hfin hnz hflag =>
      zigStep3Finite_mk_trailing_vm_positive
        zigSmallComputeInvPow5 zigSmallComputePow5
        zigSmallInvPow5_range zigSmallPow5_range bits hfin hnz hflag }


#print axioms zigStep3PosI_bounds
#print axioms zigStep3Finite_mk_trailing_vm_positive
#print axioms witness_zigRyu64_trailing_vm
#print axioms zigRyu64FullBackend_shape
#print axioms zigRyu64SmallBackend_shape

end Zjson.Theory.ZigSubset.Encoder
