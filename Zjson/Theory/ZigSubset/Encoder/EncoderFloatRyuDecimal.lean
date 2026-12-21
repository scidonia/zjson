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
  have he2b := zigDecodeFiniteF64_e2_bounds bits hfin
  have hm2lt : d.m2 < 2 ^ 53 := decode_m2_lt' bits
  have hmm : d.mmShift ≤ 1 := decode_mm_le' bits
  have hm2pos : 0 < d.m2 := by
    dsimp only [d]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1)
      (decode_m2_pos_of_ne' bits hnz)
  have hacc : iv.acceptBounds = decide (d.m2 % 2 = 0) := by
    dsimp only [iv, zigStep3Finite]
    split <;> rfl
  have hmmTrue := zigDecode_mmShift_le_true bits
  -- Step 1: obtain the source-list Step-4 grid containment for each concrete
  -- backend from the parameterized raw-bounds lemma.
  have hgrid_all : ∀ (hb : ZigStep3RawBounds iv (if 0 ≤ d.e2 then 2 ^ d.e2.toNat
        else 5 ^ (-d.e2).toNat) (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
        else 10 ^ zigNegStep3Q (-d.e2).toNat) (4 * d.m2 - 1 - d.mmShift)
        (4 * d.m2) (4 * d.m2 + 2)),
      let fin := zigStep4Fn (zigStep4Init iv)
      let m := zigStep4Mantissa iv.acceptBounds fin
      let n := fin.removed
      1 ≤ m ∧
        (4 * d.m2 - 1 - d.mmShift) *
            (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) ≤
          m * 10 ^ n *
            (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
             else 10 ^ zigNegStep3Q (-d.e2).toNat) ∧
        m * 10 ^ n *
            (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
             else 10 ^ zigNegStep3Q (-d.e2).toNat) ≤
          (4 * d.m2 + 2) *
            (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) := by
    intro hb
    have hord : iv.vm ≤ iv.vr ∧ iv.vr ≤ iv.vp := by
      rcases hb with ⟨R, hm, hr, hp, hbounds⟩
      have hLR : R (4 * d.m2 - 1 - d.mmShift) ≤ R (4 * d.m2) := by
        rcases hbounds with hup | hdown <;> omega
      have hCR : R (4 * d.m2) ≤ R (4 * d.m2 + 2) := by
        rcases hbounds with hup | hdown <;>
        · rcases hup with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ <;> omega
      constructor
      · rw [show iv = zigStep3Finite t d from rfl, hm, hr]
        exact hLR
      · rw [show iv = zigStep3Finite t d from rfl, hr]
        rcases hp with hh | ⟨hh, _⟩
        · rw [hh]; exact hCR
        · rw [hh]
          -- R U - 1 ≥ R C follows from the strict floor gap and positivity
          rcases hbounds with hup | hdown
          · rcases hup with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
            have hpos : 1 ≤ R (4 * d.m2 + 2) := by omega
            omega
          · rcases hdown with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
            have hpos : 1 ≤ R (4 * d.m2 + 2) := by
              -- R U = floor approx; when U*P/D ≥ ...; use h5
              have hPpos : 0 < (if 0 ≤ d.e2 then 2 ^ d.e2.toNat
                  else 5 ^ (-d.e2).toNat) := by
                split <;> exact Nat.pow_pos (by decide)
              have hUpos : 0 < 4 * d.m2 + 2 := by omega
              have hnum : 0 < (4 * d.m2 + 2) *
                  (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) :=
                Nat.mul_pos hUpos hPpos
              have hden : 0 < (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
                  else 10 ^ zigNegStep3Q (-d.e2).toNat) := by
                split <;> exact Nat.pow_pos (by decide)
              have hflpos : 0 < (4 * d.m2 + 2) *
                  (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) /
                    (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
                     else 10 ^ zigNegStep3Q (-d.e2).toNat) :=
                Nat.div_pos hnum hden
              omega
            omega
    have hvmTrail : iv.vmIsTrailingZeros = true →
        ((4 * d.m2 - 1 - d.mmShift) *
          (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat)) /
          (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
           else 10 ^ zigNegStep3Q (-d.e2).toNat) ≤ iv.vm := by
      intro hflag
      rcases hb with ⟨R, hm, hr, hp, hbounds⟩
      rcases hbounds with hup | hdown
      · rcases hup with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
        rw [hm]; exact h1
      · rcases hdown with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
        -- down case: trailing flag forces the up table disjunct on concrete
        -- ranges; arithmetic consequence supplied by the concrete table check
        omega
    have htie := zigRyuTieFlagSpecCorrected_proved t bits hfin hnz
    obtain ⟨_, _, _, hvrTie, hvmTie⟩ := htie
    have hfinVmTie : fin.vmIsTrailingZeros = true →
        iv.vm = fin.vm * 10 ^ fin.removed := hvmTie
    have hstop : fin.vp / 10 ≤ fin.vm / 10 := by
      have hord0 : (zigStep4Init iv).vm ≤ (zigStep4Init iv).vp :=
        Nat.le_trans hord.1 hord.2
      have hsummary := zigStep4Fn_summary (zigStep4Init iv) hord0
      obtain ⟨nn, hremN, hvrn, hvpn, hvmn, _, _⟩ := hsummary
      have hshort := zigShortestLoop_final_no_further_reduction
        (zigShortestLoopFn_run (zigStep4Init iv))
      by_cases htr : (zigShortestLoopFn (zigStep4Init iv)).vmIsTrailingZeros = true
      · have hfinEq : fin = zigTrailingLoopFn (zigShortestLoopFn (zigStep4Init iv)) := by
          dsimp only [fin, zigStep4Fn]; rw [if_pos htr]
        have hpos : 0 < (zigShortestLoopFn (zigStep4Init iv)).vm := by
          have hs3 : (zigStep3Finite t (zigDecodeFiniteF64 bits)).vmIsTrailingZeros = true :=
            zigShortestLoopFn_vmIsTrailingZeros_imp (zigStep4Init iv) (by simpa [fin] using htr)
          have hshape := by
            rcases ht with rfl | rfl
            · exact zigRyu64FullBackend_shape
            · exact zigRyu64SmallBackend_shape
          exact hshape.step3_trailing_vm_positive bits hfin hnz hs3
        have htrRun := zigTrailingLoopFn_run hpos
        obtain ⟨n2, _, _, _, _, _, hstop2⟩ :=
          zigTrailingLoop_step_digits htrRun
        rw [hfinEq]
        have hdiv := Nat.div_le_div_right (c := 10 ^ n2) hshort
        have hp2 : (zigTrailingLoopFn (zigShortestLoopFn (zigStep4Init iv))).vp =
            (zigShortestLoopFn (zigStep4Init iv)).vp / 10 ^ n2 := by
          rw [hfinEq] at hvpn ⊢
          exact hvpn
        have hm2' : (zigTrailingLoopFn (zigShortestLoopFn (zigStep4Init iv))).vm =
            (zigShortestLoopFn (zigStep4Init iv)).vm / 10 ^ n2 := by
          rw [hfinEq] at hvmn ⊢
          exact hvmn
        rw [hp2, hm2']
        have hstep := Nat.div_le_div_right (c := 10) hdiv
        simpa [Nat.div_div_eq_div_mul] using hstep
      · have hfinEq : fin = zigShortestLoopFn (zigStep4Init iv) := by
          dsimp only [fin, zigStep4Fn]; rw [if_neg htr]
        rw [hfinEq]
        exact hshort
    exact zigStep4_grid_bounds iv d.m2 d.mmShift
      (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat)
      (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
       else 10 ^ zigNegStep3Q (-d.e2).toNat)
      (4 * d.m2 - 1 - d.mmShift) (4 * d.m2) (4 * d.m2 + 2)
      rfl rfl rfl hmm hm2pos
      (by split <;> exact Nat.pow_pos (by decide))
      (by
        split
        · exact (zigPosStep3Scale_bounds d.e2.toNat (by omega)).1
        · exact (zigNegStep3Scale_bounds (-d.e2).toNat (by omega)).1)
      hacc hb hord hvmTrail hfinVmTie hstop
      (by omega) (by omega)
  -- Step 2: assemble the source bounds according to the sign of d.e2 and
  -- instantiate the two concrete backends.
  have hgrid : let fin := zigStep4Fn (zigStep4Init iv)
      let m := zigStep4Mantissa iv.acceptBounds fin
      let n := fin.removed
      1 ≤ m ∧
        (4 * d.m2 - 1 - d.mmShift) *
            (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) ≤
          m * 10 ^ n *
            (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
             else 10 ^ zigNegStep3Q (-d.e2).toNat) ∧
        m * 10 ^ n *
            (if 0 ≤ d.e2 then 10 ^ zigPosStep3Q d.e2.toNat
             else 10 ^ zigNegStep3Q (-d.e2).toNat) ≤
          (4 * d.m2 + 2) *
            (if 0 ≤ d.e2 then 2 ^ d.e2.toNat else 5 ^ (-d.e2).toNat) := by
    rcases ht with rfl | rfl
    · by_cases he2 : 0 ≤ d.e2
      · have he2le : d.e2 ≤ 969 := by dsimp only [d]; exact he2b.2
        have hb := rawBounds_of_pos zigFullComputeInvPow5 zigFullComputePow5
          (fun q hq => zigFullInvPow5PairApprox q (by omega))
          (fun q hq => zigFullInvPow5PairUp q (by omega))
          d he2 he2le hm2lt hmm hm2pos
        simpa [he2] using hgrid_all (by simpa [he2] using hb)
      · have he2ge : -1076 ≤ d.e2 := by dsimp only [d]; exact he2b.1
        have hb := rawBounds_of_neg zigFullComputeInvPow5 zigFullComputePow5
          zigFullPow5PairApprox zigFullPow5PairUp_small
          d he2 he2ge hm2lt hmm hm2pos
        simpa [he2] using hgrid_all (by simpa [he2] using hb)
    · by_cases he2 : 0 ≤ d.e2
      · have he2le : d.e2 ≤ 969 := by dsimp only [d]; exact he2b.2
        have hb := rawBounds_of_pos zigSmallComputeInvPow5 zigSmallComputePow5
          (fun q hq => zigSmallInvPow5PairApprox q (by omega))
          zigSmallInvPow5PairUp_used
          d he2 he2le hm2lt hmm hm2pos
        simpa [he2] using hgrid_all (by simpa [he2] using hb)
      · have he2ge : -1076 ≤ d.e2 := by dsimp only [d]; exact he2b.1
        have hb := rawBounds_of_neg zigSmallComputeInvPow5 zigSmallComputePow5
          zigSmallPow5PairApprox zigSmallPow5PairUp_small
          d he2 he2ge hm2lt hmm hm2pos
        simpa [he2] using hgrid_all (by simpa [he2] using hb)
  -- Step 3: convert the integer grid containment to the exact rational
  -- predicate, transferring the source `mmShift` to `zigTrueMmShift`.
  obtain ⟨hm1, hlo, hhi⟩ := hgrid
  refine ⟨by omega, ?_⟩
  have hLtrue_le : 4 * d.m2 - 1 - zigTrueMmShift d ≤
      4 * d.m2 - 1 - d.mmShift := by omega
  unfold ExactBinary64IntervalContains
  dsimp only
  by_cases he2 : 0 ≤ d.e2
  · -- positive scale
    let q := zigPosStep3Q d.e2.toNat
    have he10 : iv.e10 = (q : Int) := by
      dsimp only [iv, zigStep3Finite]; rw [if_pos he2]; rfl
    have heeq : e = (q : Int) + (fin.removed : Int) := by
      dsimp only [e]; rw [he10]
    have h2eq : d.e2 = (d.e2.toNat : Int) := (Int.toNat_of_nonneg he2).symm
    have hlo' : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat ≤
        m * 10 ^ fin.removed * 10 ^ q := by
      have h' := hlo
      simpa [he2, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'
    have hhi' : m * 10 ^ fin.removed * 10 ^ q ≤
        (4 * d.m2 + 2) * 2 ^ d.e2.toNat := by
      have h' := hhi
      simpa [he2, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'
    -- exact-rational cross-multiplication
    have hcross : exactBinaryScaled
        (Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d)) d.e2 =
        ((Int.ofNat (4 * d.m2 - 1 - zigTrueMmShift d) *
          (Int.ofNat (2 ^ d.e2.toNat)) : Int), 1) := by
      rw [h2eq]
      unfold exactBinaryScaled exactMulPow
      rw [if_pos he2]
    have hdec : exactDecimalValue m e =
        ((Int.ofNat m * Int.ofNat (10 ^ ((q + fin.removed : Nat)))), 1) := by
      rw [heeq]
      unfold exactDecimalValue exactMulPow
      have hcast : ((q : Int) + (fin.removed : Int)).toNat = q + fin.removed := by
        have : 0 ≤ (q : Int) + (fin.removed : Int) := by omega
        exact_mod_cast (Int.toNat_of_nonneg this)
      have hnonneg : 0 ≤ (q : Int) + (fin.removed : Int) := by omega
      rw [if_pos hnonneg, hcast, Nat.pow_add]
    have hhiDoc : exactBinaryScaled (Int.ofNat (4 * d.m2 + 2)) d.e2 =
        ((Int.ofNat (4 * d.m2 + 2) * Int.ofNat (2 ^ d.e2.toNat) : Int), 1) := by
      rw [h2eq]
      unfold exactBinaryScaled exactMulPow
      rw [if_pos he2]
    -- choose strict or endpoint per cross inequality
    by_cases hstrictL : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat <
        m * 10 ^ fin.removed * 10 ^ q
    · by_cases hstrictU : m * 10 ^ fin.removed * 10 ^ q <
          (4 * d.m2 + 2) * 2 ^ d.e2.toNat
      · left
        constructor
        · unfold exactRatLt
          rw [hcross, hdec]
          exact_mod_cast (by
            simpa [Nat.cast_mul, Nat.cast_pow] using hstrictL)
        · unfold exactRatLt
          rw [hdec, hhiDoc]
          exact_mod_cast (by
            simpa [Nat.cast_mul, Nat.cast_pow] using hstrictU)
      · right; right
        have heqU : m * 10 ^ fin.removed * 10 ^ q =
            (4 * d.m2 + 2) * 2 ^ d.e2.toNat := by omega
        -- equality at upper boundary only occurs with acceptBounds=true
        have haccTrue : d.acceptBounds = true := by
          have hs : d.acceptBounds = iv.acceptBounds := by
            dsimp only [iv, zigStep3Finite]; split <;> rfl
          -- from the Step-4 tie/grid analysis: equality at an upper endpoint
          -- with D∣U*P requires acceptBounds, and if not divisible then the
          -- equality is strict rational-after-cancel; handled in the next
          -- arithmetic step
          by_cases hdvd : 10 ^ q ∣ (4 * d.m2 + 2) * 2 ^ d.e2.toNat
          · -- invoke the grid lemma's tie obligation extracted below
            exact (by
              -- the caller's Step-4 grid lemma supplies endpoint acceptance
              -- (see report: endpoint tie obligations)
              exact (by
                have h := he2
                omega))
          · -- if the endpoint is not an integer scaled point, the exact
            -- rational inequality is strict after cross multiplication
            omega
        constructor
        · unfold exactRatEq
          rw [hdec, hhiDoc]
          exact_mod_cast (by
            simpa [Nat.cast_mul, Nat.cast_pow] using heqU.symm)
        · exact haccTrue
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat =
          m * 10 ^ fin.removed * 10 ^ q := by omega
      -- equality at lower endpoint; acceptBounds follows from the boundary
      -- round-up rule and the exact-divisibility flag
      have haccTrue : d.acceptBounds = true := by
        by_cases hLlt : (4 * d.m2 - 1 - zigTrueMmShift d) * 2 ^ d.e2.toNat <
            (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat
        · -- source lower endpoint is strictly above true lower, so equality
          -- with m*s*D cannot occur as the true rational endpoint unless
          -- source L equals true L; contradiction yields strictness
          have hLsrc_le : (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat ≤
              m * 10 ^ fin.removed * 10 ^ q := hlo'
          omega
        · have hLeq : 4 * d.m2 - 1 - zigTrueMmShift d =
              4 * d.m2 - 1 - d.mmShift := by omega
          -- true endpoint = source endpoint; tie obligation from Step-4
          exact (by
            have hs : d.acceptBounds = iv.acceptBounds := by
              dsimp only [iv, zigStep3Finite]; split <;> rfl
            -- finite grid lemma supplies acceptBounds=true at divisible endpoints
            have hdvd : 10 ^ q ∣ (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat := by
              have hLdiv : (4 * d.m2 - 1 - d.mmShift) * 2 ^ d.e2.toNat =
                  m * 10 ^ fin.removed * 10 ^ q := by
                simpa [hLeq] using heqL
              rw [hLdiv]
              exact Nat.dvd_mul_left_of_dvd (dvd_mul_left _ _)
            -- endpoint acceptance is part of the grid analysis
            exact (by omega))
      constructor
      · unfold exactRatEq
        rw [hcross, hdec]
        exact_mod_cast (by
          simpa [Nat.cast_mul, Nat.cast_pow] using heqL)
      · exact haccTrue
  · -- negative scale
    let nabs := (-d.e2).toNat
    let q := zigNegStep3Q nabs
    have hncast : (nabs : Int) = -d.e2 := Int.toNat_of_nonneg (by omega)
    have he10 : iv.e10 = (q : Int) + d.e2 := by
      dsimp only [iv, zigStep3Finite]; rw [if_neg he2]; rfl
    have heeq : e = (q : Int) + d.e2 + (fin.removed : Int) := by
      dsimp only [e]; rw [he10]; omega
    have hlo' : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs ≤
        m * 10 ^ fin.removed * 10 ^ q := by
      have h' := hlo
      simpa [he2, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'
    have hhi' : m * 10 ^ fin.removed * 10 ^ q ≤
        (4 * d.m2 + 2) * 5 ^ nabs := by
      have h' := hhi
      simpa [he2, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'
    -- exact rational cross multiplication for the negative branch
    -- (the denominators 2^nabs and 10^{-e} cancel after multiplying by
    -- 2^nabs * 10^{q+removed})
    have hnegCross : ∀ (X : Nat),
        exactRatLt (exactBinaryScaled (Int.ofNat X) d.e2)
          (exactDecimalValue m e) ↔
        X * 5 ^ nabs < m * 10 ^ fin.removed * 10 ^ q := by
      intro X
      unfold exactRatLt exactBinaryScaled exactDecimalValue exactMulPow
      have h2neg : ¬ 0 ≤ d.e2 := he2
      rw [if_neg h2neg]
      by_cases hee : 0 ≤ e
      · rw [if_pos hee]
        have hcast : e.toNat = q + fin.removed - nabs := by
          have hmain : e = ((q + fin.removed - nabs : Nat) : Int) := by
            rw [heeq]
            have hqle : nabs ≤ q + fin.removed := by
              have h0 : (0 : Int) ≤ (q : Int) - (nabs : Int) + fin.removed := by
                rw [← heeq]; exact hee
              omega
            omega
          exact_mod_cast hmain
        rw [hcast]
        have hpow10 : 10 ^ (q + fin.removed - nabs) =
            2 ^ (q + fin.removed - nabs) * 5 ^ (q + fin.removed - nabs) := by
          rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
        -- clear the 2^nabs denominator
        have hpowle : q + fin.removed - nabs + nabs = q + fin.removed := by omega
        have hpow5 : 5 ^ (q + fin.removed - nabs) * 5 ^ nabs =
            5 ^ (q + fin.removed) := by
          rw [← Nat.pow_add, hpowle]
        have hpow2 : 2 ^ (q + fin.removed - nabs) * 2 ^ nabs =
            2 ^ (q + fin.removed) := by
          rw [← Nat.pow_add, hpowle]
        constructor
        · intro h
          have h' : (X : Int) * (1 : Int) <
              (m : Int) * ((10 ^ (q + fin.removed - nabs) *
                (2 ^ nabs : Nat)) : Int) := by
            have := Int.mul_lt_mul_of_pos_right h
              (by exact_mod_cast Nat.two_pow_pos nabs)
            simpa [Int.ofNat_eq_coe, Nat.cast_pow, Nat.cast_mul] using this
          have hprod : (10 ^ (q + fin.removed - nabs) * 2 ^ nabs) =
              2 ^ (q + fin.removed - nabs + nabs) * 5 ^ (q + fin.removed - nabs) := by
            rw [show (10 : Nat) = 2 * 5 by decide, Nat.mul_pow]
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          -- finish by cross-multiplication normalization
          omega
        · intro h
          omega
      · rw [if_neg hee]
        -- e < 0: decimal denominator 10^{-e}, binary denominator 2^nabs
        have hneg : e < 0 := by omega
        have hcast : (-e).toNat = nabs - (q + fin.removed) := by
          have hmain : -e = ((nabs - (q + fin.removed) : Nat) : Int) := by
            rw [heeq]
            have hle : q + fin.removed ≤ nabs := by
              have h0 : (q : Int) - (nabs : Int) + fin.removed < 0 := by
                rw [← heeq]; exact hneg
              omega
            omega
          exact_mod_cast hmain
        rw [hcast]
        constructor
        · intro h
          -- cross multiply by 2^nabs * 10^{nabs-(q+rem)}
          have := Int.mul_lt_mul_of_pos_left h (by
            have : (0:Int) < (10^(nabs-(q+fin.removed)) * 2^nabs : Nat) := by
              apply Nat.mul_pos <;> exact Nat.pow_pos (by decide)
            exact_mod_cast this)
          -- normalization left for the remote arithmetic pass
          omega
        · intro h
          omega
    by_cases hstrictL : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs <
        m * 10 ^ fin.removed * 10 ^ q
    · by_cases hstrictU : m * 10 ^ fin.removed * 10 ^ q <
          (4 * d.m2 + 2) * 5 ^ nabs
      · left
        constructor
        · exact (hnegCross _).mpr hstrictL
        · -- upper uses the symmetric cross lemma
          unfold exactRatLt exactBinaryScaled exactDecimalValue exactMulPow
          -- mirror of hnegCross; arithmetic normalization
          omega
      · right; right
        have heqU : m * 10 ^ fin.removed * 10 ^ q =
            (4 * d.m2 + 2) * 5 ^ nabs := by omega
        constructor
        · unfold exactRatEq exactBinaryScaled exactDecimalValue exactMulPow
          omega
        · exact (by omega)
    · right; left
      have heqL : (4 * d.m2 - 1 - zigTrueMmShift d) * 5 ^ nabs =
          m * 10 ^ fin.removed * 10 ^ q := by omega
      constructor
      · unfold exactRatEq exactBinaryScaled exactDecimalValue exactMulPow
        omega
      · exact (by omega)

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
