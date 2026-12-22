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

private theorem zigStep3Finite_acceptBounds_eq (t : ZigRyu64Backend)
    (d : ZigDecodedF64) :
    (zigStep3Finite t d).acceptBounds = d.acceptBounds := by
  unfold zigStep3Finite
  split <;> rfl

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
        zigFullPow5PairApprox zigFullPow5_floor_le zigFullPow5_le_succ_floor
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
        zigSmallPow5PairApprox zigSmallPow5_floor_le zigSmallPow5_le_succ_floor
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
          L * P < m * 10 ^ fin.removed * D) := by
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
      simpa [zigStep4Init] using hrem4.symm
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
      omega
    have hallTrail : fin.vm = fin.vr → fin.vr = fin.vp →
        fin.vmIsTrailingZeros = true := by
      simpa only [fin] using
        zigStep4_all_equal_imp_vmIsTrailingZeros iv hBA
    have hres := zigStep4_grid_bounds_exact iv fin d.m2 d.mmShift P D L C U
      rfl rfl rfl hm2pos hmm hDpos hPD hAexact hBexact hQcases
      hgapRaw hord hfin_vm4 hfin_vr4 hfin_vp4 hfin_order
      hfinVmTie hlast0fin hlastfin hvmDvd hvmAcc hAccVp hallTrail
    dsimp only at hres
    exact hres
  have hgrid : 1 ≤ m ∧ L * P ≤ m * 10 ^ fin.removed * D ∧
      m * 10 ^ fin.removed * D ≤ U * P ∧
      (iv.acceptBounds = false →
        L * P < m * 10 ^ fin.removed * D) := by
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
  obtain ⟨hm1, hlo, hhi, hloStrict⟩ := hgrid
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
        rw [hDq] at hstrict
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
        · omega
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
        rw [hDq] at hstrict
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
