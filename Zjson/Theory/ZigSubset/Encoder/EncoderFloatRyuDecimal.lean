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

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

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
  obtain ⟨_, _, _, hvrTie, hvmTie⟩ := htie
  have hfinVmTie : fin.vmIsTrailingZeros = true →
      iv.vm = fin.vm * 10 ^ fin.removed := by
    simpa only [fin, iv, d] using hvmTie
  have hgrid_all :
      ZigStep3RawBounds iv P D L C U →
      (iv.vmIsTrailingZeros = true → (L * P) / D ≤ iv.vm) →
      1 ≤ m ∧ L * P ≤ m * 10 ^ fin.removed * D ∧
        m * 10 ^ fin.removed * D ≤ U * P := by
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
    rcases hb with ⟨R, hmR, hrR, hpR, hbounds⟩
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
    exact zigStep4_grid_bounds iv d.m2 d.mmShift P D L C U
      rfl rfl rfl hmm hm2pos hDpos hPD hacc hbKeep hord
      hvmTrail hfinVmTie hstop
      (by omega) (by omega)
  have hgrid : 1 ≤ m ∧ L * P ≤ m * 10 ^ fin.removed * D ∧
      m * 10 ^ fin.removed * D ≤ U * P := by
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
  obtain ⟨hm1, hlo, hhi⟩ := hgrid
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
        · omega
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat =
          m * 10 ^ (q + fin.removed) :=
        Nat.le_antisymm hloN (Nat.le_of_not_lt hstrictL)
      constructor
      · exact exactRatEq_pos_binary_decimal_of_eq
          (4 * d.m2 - 1 - zigTrueMmShift d) m d.e2.toNat
          q fin.removed heqL
      · omega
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
        · omega
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs =
          m * 10 ^ (q + fin.removed) :=
        Nat.le_antisymm hloN (Nat.le_of_not_lt hstrictL)
      constructor
      · exact exactRatEq_neg_binary_decimal_of_eq
          (4 * d.m2 - 1 - zigTrueMmShift d) m nabs q fin.removed
          hNpos heqL
      · omega

theorem zigRyuDecimalModel_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuDecimalModel t := by
  sorry

theorem zigRyuShortestDecimal_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuShortestDecimal t := by
  sorry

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
