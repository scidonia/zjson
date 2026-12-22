/-
Corrected Step-4 tie and trailing-zero invariant for the binary64 Ryu
backends, with the concrete counterexample refuting the earlier vr trailing
equality clause at `0x42dff12c6e4e4aa8`.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-- Corrected Step-4 tie and trailing-zero invariant: when the vr trailing flag
is set, the original `vr` is the final `vr` scaled by the removed digits plus
the last removed digit in its place. -/
def ZigRyuTieFlagSpecCorrected (t : ZigRyu64Backend) : Prop :=
  ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    d.acceptBounds = decide (d.m2 % 2 = 0) ∧
      (fin.removed = 0 → fin.lastRemovedDigit = 0) ∧
      (fin.removed ≠ 0 →
        fin.lastRemovedDigit = (iv.vr / 10 ^ (fin.removed - 1)) % 10) ∧
      (fin.vrIsTrailingZeros = true →
        iv.vr = fin.vr * 10 ^ fin.removed +
          (if fin.removed = 0 then 0
           else fin.lastRemovedDigit * 10 ^ (fin.removed - 1))) ∧
      (fin.vmIsTrailingZeros = true →
        iv.vm = fin.vm * 10 ^ fin.removed)

private theorem zigShortestLoop_reconstruct {sInit tInit : ZigStep4State}
    (h : ZigShortestLoop sInit tInit) :
    ∃ n : Nat,
      tInit.vr = sInit.vr / 10 ^ n ∧
      tInit.vm = sInit.vm / 10 ^ n ∧
      tInit.removed = sInit.removed + n ∧
      (n = 0 → tInit.lastRemovedDigit = sInit.lastRemovedDigit) ∧
      (n ≠ 0 → tInit.lastRemovedDigit = (sInit.vr / 10 ^ (n - 1)) % 10) ∧
      (tInit.vrIsTrailingZeros = true →
        sInit.vrIsTrailingZeros = true ∧
        sInit.vr = tInit.vr * 10 ^ n +
          (if n = 0 then 0 else tInit.lastRemovedDigit * 10 ^ (n - 1)) ∧
        (n ≠ 0 → sInit.lastRemovedDigit = 0)) ∧
      (tInit.vmIsTrailingZeros = true →
        sInit.vmIsTrailingZeros = true ∧ sInit.vm = tInit.vm * 10 ^ n) := by
  refine ZigShortestLoop.rec
    (motive := fun s t _ =>
      ∃ n : Nat,
        t.vr = s.vr / 10 ^ n ∧
        t.vm = s.vm / 10 ^ n ∧
        t.removed = s.removed + n ∧
        (n = 0 → t.lastRemovedDigit = s.lastRemovedDigit) ∧
        (n ≠ 0 → t.lastRemovedDigit = (s.vr / 10 ^ (n - 1)) % 10) ∧
        (t.vrIsTrailingZeros = true →
          s.vrIsTrailingZeros = true ∧
          s.vr = t.vr * 10 ^ n +
            (if n = 0 then 0 else t.lastRemovedDigit * 10 ^ (n - 1)) ∧
          (n ≠ 0 → s.lastRemovedDigit = 0)) ∧
        (t.vmIsTrailingZeros = true →
          s.vmIsTrailingZeros = true ∧ s.vm = t.vm * 10 ^ n)) ?_ ?_ h
  · intro s hstop
    refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro _; simp
    · intro hne; exact absurd rfl hne
    · intro hflag
      refine ⟨hflag, ?_, ?_⟩
      · simp
      · intro hne; exact absurd rfl hne
    · intro hflag
      exact ⟨hflag, by simp⟩
  · intro s t hcond hloop ih
    obtain ⟨n, hvr, hvm, hrem, hlast0, hlastNz, hvrFlag, hvmFlag⟩ := ih
    simp only [zigStep4Step] at hvr hvm hrem
    have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨n + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvr, hpow, Nat.div_div_eq_div_mul]
    · rw [hvm, hpow, Nat.div_div_eq_div_mul]
    · rw [hrem]
      omega
    · intro h0
      exact absurd h0 (Nat.succ_ne_zero n)
    · intro hne
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      by_cases hn : n = 0
      · rw [hlast0 hn, hn]
        simp only [zigStep4Step, Nat.pow_zero, Nat.div_one]
      · have hpowm : 10 ^ n = 10 * 10 ^ (n - 1) := by
          conv => lhs; rw [show n = (n - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : ((zigStep4Step s).vr / 10 ^ (n - 1)) =
            s.vr / 10 ^ n := by
          simp only [zigStep4Step]
          rw [Nat.div_div_eq_div_mul, ← hpowm]
        rw [hlastNz hn, hdiv]
    · intro hflag
      obtain ⟨huFlag, huRec, huLastZero⟩ := hvrFlag hflag
      have hsParts : s.vrIsTrailingZeros = true ∧ s.lastRemovedDigit = 0 := by
        have h' := huFlag
        unfold zigStep4Step at h'
        simpa [Bool.and_eq_true, decide_eq_true_eq] using h'
      have hrecS : s.vr = 10 * (zigStep4Step s).vr +
          (zigStep4Step s).lastRemovedDigit := by
        unfold zigStep4Step
        dsimp only
        exact (Nat.div_add_mod s.vr 10).symm
      have hsub : n + 1 - 1 = n := by omega
      refine ⟨hsParts.1, ?_, ?_⟩
      · rw [if_neg (Nat.succ_ne_zero n), hsub]
        by_cases hn : n = 0
        · have huvr : (zigStep4Step s).vr = t.vr := by
            have h := huRec
            rw [hn] at h
            simpa using h
          have htlast : t.lastRemovedDigit =
              (zigStep4Step s).lastRemovedDigit := hlast0 hn
          calc
            s.vr = 10 * (zigStep4Step s).vr +
                (zigStep4Step s).lastRemovedDigit := hrecS
            _ = 10 * t.vr + t.lastRemovedDigit := by
                  rw [huvr, ← htlast]
            _ = t.vr * 10 ^ (n + 1) +
                  t.lastRemovedDigit * 10 ^ n := by
                  simp only [hn, Nat.zero_add, Nat.pow_one, Nat.pow_zero,
                    Nat.mul_one]
                  rw [Nat.mul_comm 10 t.vr]
        · have huRec' : (zigStep4Step s).vr =
              t.vr * 10 ^ n + t.lastRemovedDigit * 10 ^ (n - 1) := by
            simpa [hn] using huRec
          have hulast0 : (zigStep4Step s).lastRemovedDigit = 0 :=
            huLastZero hn
          have hpowm : 10 ^ n = 10 * 10 ^ (n - 1) := by
            conv => lhs; rw [show n = (n - 1) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          have h10 : 10 * (t.vr * 10 ^ n) = t.vr * 10 ^ (n + 1) := by
            rw [show 10 ^ (n + 1) = 10 * 10 ^ n by
              rw [Nat.pow_succ, Nat.mul_comm]]
            rw [Nat.mul_left_comm]
          have h20 : 10 * (t.lastRemovedDigit * 10 ^ (n - 1)) =
              t.lastRemovedDigit * 10 ^ n := by
            rw [hpowm, Nat.mul_left_comm]
          calc
            s.vr = 10 * (zigStep4Step s).vr +
                (zigStep4Step s).lastRemovedDigit := hrecS
            _ = 10 * (zigStep4Step s).vr := by
                  rw [hulast0, Nat.add_zero]
            _ = 10 * (t.vr * 10 ^ n + t.lastRemovedDigit * 10 ^ (n - 1)) := by
                  rw [huRec']
            _ = 10 * (t.vr * 10 ^ n) +
                  10 * (t.lastRemovedDigit * 10 ^ (n - 1)) := by
                  rw [Nat.mul_add]
            _ = t.vr * 10 ^ (n + 1) +
                  t.lastRemovedDigit * 10 ^ n := by
                  rw [h10, h20]
      · intro _
        exact hsParts.2
    · intro hflag
      obtain ⟨huFlag, huM⟩ := hvmFlag hflag
      have hsVmParts : s.vmIsTrailingZeros = true ∧ s.vm % 10 = 0 := by
        have h' := huFlag
        unfold zigStep4Step at h'
        simpa [Bool.and_eq_true, decide_eq_true_eq] using h'
      have hrecM : s.vm = 10 * (zigStep4Step s).vm + s.vm % 10 := by
        unfold zigStep4Step
        dsimp only
        exact (Nat.div_add_mod s.vm 10).symm
      refine ⟨hsVmParts.1, ?_⟩
      calc
        s.vm = 10 * (zigStep4Step s).vm + s.vm % 10 := hrecM
        _ = 10 * (zigStep4Step s).vm := by rw [hsVmParts.2, Nat.add_zero]
        _ = 10 * (t.vm * 10 ^ n) := by rw [huM]
        _ = t.vm * 10 ^ (n + 1) := by
              rw [show 10 ^ (n + 1) = 10 * 10 ^ n by
                rw [Nat.pow_succ, Nat.mul_comm]]
              rw [Nat.mul_left_comm]

private theorem zigTrailingLoop_reconstruct {sInit tInit : ZigStep4State}
    (h : ZigTrailingLoop sInit tInit) :
    ∃ n : Nat,
      tInit.vr = sInit.vr / 10 ^ n ∧
      tInit.vm = sInit.vm / 10 ^ n ∧
      tInit.removed = sInit.removed + n ∧
      (n = 0 → tInit.lastRemovedDigit = sInit.lastRemovedDigit) ∧
      (n ≠ 0 → tInit.lastRemovedDigit = (sInit.vr / 10 ^ (n - 1)) % 10) ∧
      (tInit.vrIsTrailingZeros = true →
        sInit.vrIsTrailingZeros = true ∧
        sInit.vr = tInit.vr * 10 ^ n +
          (if n = 0 then 0 else tInit.lastRemovedDigit * 10 ^ (n - 1)) ∧
        (n ≠ 0 → sInit.lastRemovedDigit = 0)) ∧
      (tInit.vmIsTrailingZeros = true →
        sInit.vmIsTrailingZeros = true ∧ sInit.vm = tInit.vm * 10 ^ n) := by
  refine ZigTrailingLoop.rec
    (motive := fun s t _ =>
      ∃ n : Nat,
        t.vr = s.vr / 10 ^ n ∧
        t.vm = s.vm / 10 ^ n ∧
        t.removed = s.removed + n ∧
        (n = 0 → t.lastRemovedDigit = s.lastRemovedDigit) ∧
        (n ≠ 0 → t.lastRemovedDigit = (s.vr / 10 ^ (n - 1)) % 10) ∧
        (t.vrIsTrailingZeros = true →
          s.vrIsTrailingZeros = true ∧
          s.vr = t.vr * 10 ^ n +
            (if n = 0 then 0 else t.lastRemovedDigit * 10 ^ (n - 1)) ∧
          (n ≠ 0 → s.lastRemovedDigit = 0)) ∧
        (t.vmIsTrailingZeros = true →
          s.vmIsTrailingZeros = true ∧ s.vm = t.vm * 10 ^ n)) ?_ ?_ h
  · intro s hstop
    refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro _; simp
    · intro hne; exact absurd rfl hne
    · intro hflag
      refine ⟨hflag, ?_, ?_⟩
      · simp
      · intro hne; exact absurd rfl hne
    · intro hflag
      exact ⟨hflag, by simp⟩
  · intro s t hcond hpos hloop ih
    obtain ⟨n, hvr, hvm, hrem, hlast0, hlastNz, hvrFlag, hvmFlag⟩ := ih
    simp only [zigStep4TrailStep] at hvr hvm hrem
    have hmod : s.vm % 10 = 0 := by
      unfold zigStep4TrailCond at hcond
      exact hcond
    have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨n + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvr, hpow, Nat.div_div_eq_div_mul]
    · rw [hvm, hpow, Nat.div_div_eq_div_mul]
    · rw [hrem]
      omega
    · intro h0
      exact absurd h0 (Nat.succ_ne_zero n)
    · intro hne
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      by_cases hn : n = 0
      · rw [hlast0 hn, hn]
        simp only [zigStep4TrailStep, Nat.pow_zero, Nat.div_one]
      · have hpowm : 10 ^ n = 10 * 10 ^ (n - 1) := by
          conv => lhs; rw [show n = (n - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : ((zigStep4TrailStep s).vr / 10 ^ (n - 1)) =
            s.vr / 10 ^ n := by
          simp only [zigStep4TrailStep]
          rw [Nat.div_div_eq_div_mul, ← hpowm]
        rw [hlastNz hn, hdiv]
    · intro hflag
      obtain ⟨huFlag, huRec, huLastZero⟩ := hvrFlag hflag
      have hsParts : s.vrIsTrailingZeros = true ∧ s.lastRemovedDigit = 0 := by
        have h' := huFlag
        unfold zigStep4TrailStep at h'
        simpa [Bool.and_eq_true, decide_eq_true_eq] using h'
      have hrecS : s.vr = 10 * (zigStep4TrailStep s).vr +
          (zigStep4TrailStep s).lastRemovedDigit := by
        unfold zigStep4TrailStep
        dsimp only
        exact (Nat.div_add_mod s.vr 10).symm
      have hsub : n + 1 - 1 = n := by omega
      refine ⟨hsParts.1, ?_, ?_⟩
      · rw [if_neg (Nat.succ_ne_zero n), hsub]
        by_cases hn : n = 0
        · have huvr : (zigStep4TrailStep s).vr = t.vr := by
            have h := huRec
            rw [hn] at h
            simpa using h
          have htlast : t.lastRemovedDigit =
              (zigStep4TrailStep s).lastRemovedDigit := hlast0 hn
          calc
            s.vr = 10 * (zigStep4TrailStep s).vr +
                (zigStep4TrailStep s).lastRemovedDigit := hrecS
            _ = 10 * t.vr + t.lastRemovedDigit := by
                  rw [huvr, ← htlast]
            _ = t.vr * 10 ^ (n + 1) +
                  t.lastRemovedDigit * 10 ^ n := by
                  simp only [hn, Nat.zero_add, Nat.pow_one, Nat.pow_zero,
                    Nat.mul_one]
                  rw [Nat.mul_comm 10 t.vr]
        · have huRec' : (zigStep4TrailStep s).vr =
              t.vr * 10 ^ n + t.lastRemovedDigit * 10 ^ (n - 1) := by
            simpa [hn] using huRec
          have hulast0 : (zigStep4TrailStep s).lastRemovedDigit = 0 :=
            huLastZero hn
          have hpowm : 10 ^ n = 10 * 10 ^ (n - 1) := by
            conv => lhs; rw [show n = (n - 1) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          have h10 : 10 * (t.vr * 10 ^ n) = t.vr * 10 ^ (n + 1) := by
            rw [show 10 ^ (n + 1) = 10 * 10 ^ n by
              rw [Nat.pow_succ, Nat.mul_comm]]
            rw [Nat.mul_left_comm]
          have h20 : 10 * (t.lastRemovedDigit * 10 ^ (n - 1)) =
              t.lastRemovedDigit * 10 ^ n := by
            rw [hpowm, Nat.mul_left_comm]
          calc
            s.vr = 10 * (zigStep4TrailStep s).vr +
                (zigStep4TrailStep s).lastRemovedDigit := hrecS
            _ = 10 * (zigStep4TrailStep s).vr := by
                  rw [hulast0, Nat.add_zero]
            _ = 10 * (t.vr * 10 ^ n + t.lastRemovedDigit * 10 ^ (n - 1)) := by
                  rw [huRec']
            _ = 10 * (t.vr * 10 ^ n) +
                  10 * (t.lastRemovedDigit * 10 ^ (n - 1)) := by
                  rw [Nat.mul_add]
            _ = t.vr * 10 ^ (n + 1) +
                  t.lastRemovedDigit * 10 ^ n := by
                  rw [h10, h20]
      · intro _
        exact hsParts.2
    · intro hflag
      obtain ⟨huFlag, huM⟩ := hvmFlag hflag
      have hsFlag : s.vmIsTrailingZeros = true := by
        simpa only [zigStep4TrailStep] using huFlag
      have hrecM : s.vm = 10 * (zigStep4TrailStep s).vm + s.vm % 10 := by
        unfold zigStep4TrailStep
        dsimp only
        exact (Nat.div_add_mod s.vm 10).symm
      refine ⟨hsFlag, ?_⟩
      calc
        s.vm = 10 * (zigStep4TrailStep s).vm + s.vm % 10 := hrecM
        _ = 10 * (zigStep4TrailStep s).vm := by rw [hmod, Nat.add_zero]
        _ = 10 * (t.vm * 10 ^ n) := by rw [huM]
        _ = t.vm * 10 ^ (n + 1) := by
              rw [show 10 ^ (n + 1) = 10 * 10 ^ n by
                rw [Nat.pow_succ, Nat.mul_comm]]
              rw [Nat.mul_left_comm]

private theorem zigStep4Fn_tie_facts (iv : ZigRyuInterval) :
    let fin := zigStep4Fn (zigStep4Init iv)
    (fin.removed = 0 → fin.lastRemovedDigit = 0) ∧
      (fin.removed ≠ 0 →
        fin.lastRemovedDigit = (iv.vr / 10 ^ (fin.removed - 1)) % 10) ∧
      (fin.vrIsTrailingZeros = true →
        iv.vr = fin.vr * 10 ^ fin.removed +
          (if fin.removed = 0 then 0
           else fin.lastRemovedDigit * 10 ^ (fin.removed - 1))) ∧
      (fin.vmIsTrailingZeros = true →
        iv.vm = fin.vm * 10 ^ fin.removed) := by
  dsimp only
  let s0 := zigStep4Init iv
  let t := zigShortestLoopFn s0
  let fin := zigStep4Fn s0
  change (fin.removed = 0 → fin.lastRemovedDigit = 0) ∧
      (fin.removed ≠ 0 →
        fin.lastRemovedDigit = (iv.vr / 10 ^ (fin.removed - 1)) % 10) ∧
      (fin.vrIsTrailingZeros = true →
        iv.vr = fin.vr * 10 ^ fin.removed +
          (if fin.removed = 0 then 0
           else fin.lastRemovedDigit * 10 ^ (fin.removed - 1))) ∧
      (fin.vmIsTrailingZeros = true →
        iv.vm = fin.vm * 10 ^ fin.removed)
  have hfin_if : fin = if t.vmIsTrailingZeros then zigTrailingLoopFn t else t := rfl
  have ht_run : ZigShortestLoop s0 t := zigShortestLoopFn_run s0
  obtain ⟨n1, hvr1, hvm1, hrem1, hlast0_1, hlastNz_1, hvrFlag1, hvmFlag1⟩ :=
    zigShortestLoop_reconstruct ht_run
  have hs0_rem : s0.removed = 0 := rfl
  have hs0_vr : s0.vr = iv.vr := rfl
  have hs0_vm : s0.vm = iv.vm := rfl
  have hs0_last : s0.lastRemovedDigit = 0 := rfl
  have ht_rem : t.removed = n1 := by
    rw [hrem1, hs0_rem, Nat.zero_add]
  by_cases hsame : fin = t
  · rw [hsame]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hn1 : n1 = 0 := by omega
      rw [hlast0_1 hn1, hs0_last]
    · intro hne
      have hn1 : n1 ≠ 0 := by omega
      rw [hlastNz_1 hn1, ht_rem, hs0_vr]
    · intro hflag
      have hrec := (hvrFlag1 hflag).2.1
      rw [← hs0_vr, ht_rem]
      exact hrec
    · intro hflag
      have hrec := (hvmFlag1 hflag).2
      rw [← hs0_vm, ht_rem]
      exact hrec
  · have ht : t.vmIsTrailingZeros = true := by
      by_cases h : t.vmIsTrailingZeros = true
      · exact h
      · exact absurd (by rw [hfin_if, if_neg h]) hsame
    have hfin_trail : fin = zigTrailingLoopFn t := by
      rw [hfin_if, if_pos ht]
    have hvm_ne : t.vm ≠ 0 := by
      intro h0
      apply hsame
      rw [hfin_trail]
      conv => lhs; rw [zigTrailingLoopFn]
      rw [if_pos h0]
    have hpos : 0 < t.vm := Nat.pos_of_ne_zero hvm_ne
    obtain ⟨n2, hvr2, hvm2, hrem2, hlast0_2, hlastNz_2, hvrFlag2, hvmFlag2⟩ :=
      zigTrailingLoop_reconstruct (zigTrailingLoopFn_run hpos)
    rw [← hfin_trail] at hvr2 hvm2 hrem2 hlast0_2 hlastNz_2 hvrFlag2 hvmFlag2
    have hN : fin.removed = n1 + n2 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hn2 : n2 = 0 := by omega
      have hn1 : n1 = 0 := by omega
      rw [hlast0_2 hn2, hlast0_1 hn1, hs0_last]
    · intro hne
      by_cases hn2 : n2 = 0
      · have hn1 : n1 ≠ 0 := by omega
        have hfn : fin.removed = n1 := by omega
        rw [hlast0_2 hn2, hlastNz_1 hn1, hfn, hs0_vr]
      · have hdiv : t.vr / 10 ^ (n2 - 1) =
            iv.vr / 10 ^ (fin.removed - 1) := by
          rw [hvr1, hs0_vr, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          rw [show n1 + (n2 - 1) = fin.removed - 1 by omega]
        rw [hlastNz_2 hn2, hdiv]
    · intro hfinFlag
      obtain ⟨htFlag, htRec, htLastZero⟩ := hvrFlag2 hfinFlag
      have hsRec := (hvrFlag1 htFlag).2.1
      by_cases hn2 : n2 = 0
      · have htv : t.vr = fin.vr := by
          have h := htRec
          rw [hn2] at h
          simpa using h
        have hlast : fin.lastRemovedDigit = t.lastRemovedDigit := hlast0_2 hn2
        have hfn : fin.removed = n1 := by omega
        rw [← hs0_vr, hsRec, htv, hlast, hfn]
      · have htRec' : t.vr = fin.vr * 10 ^ n2 +
            fin.lastRemovedDigit * 10 ^ (n2 - 1) := by
          simpa [if_neg hn2] using htRec
        have htlast0 : t.lastRemovedDigit = 0 := htLastZero hn2
        by_cases hn1 : n1 = 0
        · have hs0t : s0.vr = t.vr := by
            have h := hsRec
            rw [hn1] at h
            simpa using h
          have hfn : fin.removed = n2 := by omega
          rw [← hs0_vr, hs0t, hfn, if_neg hn2]
          exact htRec'
        · have hs0_eq : s0.vr = t.vr * 10 ^ n1 := by
            have h := hsRec
            rw [if_neg hn1, htlast0, Nat.zero_mul, Nat.add_zero] at h
            exact h
          have hp1 : 10 ^ n2 * 10 ^ n1 = 10 ^ (n1 + n2) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have hp2 : 10 ^ (n2 - 1) * 10 ^ n1 = 10 ^ (n1 + n2 - 1) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have hNpos : n1 + n2 ≠ 0 := by omega
          have hrec : s0.vr = fin.vr * 10 ^ (n1 + n2) +
              fin.lastRemovedDigit * 10 ^ (n1 + n2 - 1) := by
            calc
              s0.vr = t.vr * 10 ^ n1 := hs0_eq
              _ = (fin.vr * 10 ^ n2 +
                    fin.lastRemovedDigit * 10 ^ (n2 - 1)) * 10 ^ n1 := by
                    rw [htRec']
              _ = fin.vr * (10 ^ n2 * 10 ^ n1) +
                    fin.lastRemovedDigit * (10 ^ (n2 - 1) * 10 ^ n1) := by
                    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
              _ = fin.vr * 10 ^ (n1 + n2) +
                    fin.lastRemovedDigit * 10 ^ (n1 + n2 - 1) := by
                    rw [hp1, hp2]
          rw [← hs0_vr, hN, if_neg hNpos]
          exact hrec
    · intro hfinVmFlag
      obtain ⟨htVmFlag, htVmRec⟩ := hvmFlag2 hfinVmFlag
      obtain ⟨_, hs0VmRec⟩ := hvmFlag1 htVmFlag
      have hp : 10 ^ n2 * 10 ^ n1 = 10 ^ (n1 + n2) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      calc
        iv.vm = s0.vm := hs0_vm.symm
        _ = t.vm * 10 ^ n1 := hs0VmRec
        _ = (fin.vm * 10 ^ n2) * 10 ^ n1 := by rw [htVmRec]
        _ = fin.vm * (10 ^ n2 * 10 ^ n1) := by rw [Nat.mul_assoc]
        _ = fin.vm * 10 ^ (n1 + n2) := by rw [hp]
        _ = fin.vm * 10 ^ fin.removed := by rw [hN]

private theorem zigRyuTieWitness_decode :
    zigDecodeFiniteF64 (UInt64.ofNat 0x42dff12c6e4e4aa8) =
      ({ sign := false,
         ieeeMantissa := 4487297782139560,
         ieeeExponent := 1069,
         m2 := 8990897409510056,
         e2 := -8,
         acceptBounds := true,
         mmShift := 1 } : ZigDecodedF64) := by
  unfold zigDecodeFiniteF64 zigIeeeSign zigIeeeMantissa zigIeeeExponent
  dsimp only
  simp only [ZigDecodedF64.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem zigRyuTieWitness_step3 :
    zigStep3Finite zigRyu64FullBackend
      (zigDecodeFiniteF64 (UInt64.ofNat 0x42dff12c6e4e4aa8)) =
      ({ e10 := -4,
         vr := 1404827720235946250,
         vp := 1404827720235946328,
         vm := 1404827720235946171,
         vrIsTrailingZeros := true,
         vmIsTrailingZeros := false,
         acceptBounds := true } : ZigRyuInterval) := by
  rw [zigRyuTieWitness_decode]
  unfold zigStep3Finite zigRyu64FullBackend zigRyu64BackendMk
  dsimp only
  simp only [if_neg (by decide : ¬ ((0 : Int) ≤ (-8)))]
  simp only [ZigRyuInterval.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private theorem zigRyuTieWitness_step4 :
    zigStep4Fn (zigStep4Init (zigStep3Finite zigRyu64FullBackend
      (zigDecodeFiniteF64 (UInt64.ofNat 0x42dff12c6e4e4aa8)))) =
      ({ vr := 14048277202359462,
         vp := 14048277202359463,
         vm := 14048277202359461,
         vrIsTrailingZeros := true,
         vmIsTrailingZeros := false,
         removed := 2,
         lastRemovedDigit := 5 } : ZigStep4State) := by
  rw [zigRyuTieWitness_step3]
  let s0 : ZigStep4State := {
    vr := 1404827720235946250,
    vp := 1404827720235946328,
    vm := 1404827720235946171,
    vrIsTrailingZeros := true,
    vmIsTrailingZeros := false,
    removed := 0,
    lastRemovedDigit := 0 }
  let s1 : ZigStep4State := {
    vr := 140482772023594625,
    vp := 140482772023594632,
    vm := 140482772023594617,
    vrIsTrailingZeros := true,
    vmIsTrailingZeros := false,
    removed := 1,
    lastRemovedDigit := 0 }
  let s2 : ZigStep4State := {
    vr := 14048277202359462,
    vp := 14048277202359463,
    vm := 14048277202359461,
    vrIsTrailingZeros := true,
    vmIsTrailingZeros := false,
    removed := 2,
    lastRemovedDigit := 5 }
  change zigStep4Fn s0 = s2
  have hc0 : s0.vp / 10 > s0.vm / 10 := by
    dsimp only [s0]
    decide
  have hstep0 : zigStep4Step s0 = s1 := by
    dsimp only [s0, s1]
    decide
  have hc1 : s1.vp / 10 > s1.vm / 10 := by
    dsimp only [s1]
    decide
  have hstep1 : zigStep4Step s1 = s2 := by
    dsimp only [s1, s2]
    decide
  have hc2 : ¬ s2.vp / 10 > s2.vm / 10 := by
    dsimp only [s2]
    decide
  have hs : zigShortestLoopFn s0 = s2 := by
    calc
      zigShortestLoopFn s0 = zigShortestLoopFn (zigStep4Step s0) := by
        conv => lhs; rw [zigShortestLoopFn]
        rw [dif_pos hc0]
      _ = zigShortestLoopFn s1 := by rw [hstep0]
      _ = zigShortestLoopFn (zigStep4Step s1) := by
        conv => lhs; rw [zigShortestLoopFn]
        rw [dif_pos hc1]
      _ = zigShortestLoopFn s2 := by rw [hstep1]
      _ = s2 := by
        conv => lhs; rw [zigShortestLoopFn]
        rw [dif_neg hc2]
  have hfin : zigStep4Fn s0 = s2 := by
    unfold zigStep4Fn
    dsimp only
    rw [hs]
    have htr : ¬ s2.vmIsTrailingZeros = true := by
      dsimp only [s2]
      decide
    rw [if_neg htr]
  exact hfin

theorem zigRyuTieFlagSpec_refuted :
    ¬ ZigRyuTieFlagSpec zigRyu64FullBackend ∧
      (let bits : UInt64 := UInt64.ofNat 0x42dff12c6e4e4aa8
       let d := zigDecodeFiniteF64 bits
       let iv := zigStep3Finite zigRyu64FullBackend d
       let fin := zigStep4Fn (zigStep4Init iv)
       let _ := bits
       Float.isFinite (Float.ofBits bits) = true ∧
         fin.vrIsTrailingZeros = true ∧
         iv.vr = fin.vr * 10 ^ fin.removed +
           (if fin.removed = 0 then 0
            else fin.lastRemovedDigit * 10 ^ (fin.removed - 1)) ∧
         iv.vr ≠ fin.vr * 10 ^ fin.removed) := by
  have hfinBits :
      Float.isFinite
        (Float.ofBits (UInt64.ofNat 0x42dff12c6e4e4aa8)) = true := by
    decide
  have hcex :
      (let bits : UInt64 := UInt64.ofNat 0x42dff12c6e4e4aa8
       let d := zigDecodeFiniteF64 bits
       let iv := zigStep3Finite zigRyu64FullBackend d
       let fin := zigStep4Fn (zigStep4Init iv)
       let _ := bits
       Float.isFinite (Float.ofBits bits) = true ∧
         fin.vrIsTrailingZeros = true ∧
         iv.vr = fin.vr * 10 ^ fin.removed +
           (if fin.removed = 0 then 0
            else fin.lastRemovedDigit * 10 ^ (fin.removed - 1)) ∧
         iv.vr ≠ fin.vr * 10 ^ fin.removed) := by
    dsimp only
    refine ⟨hfinBits, ?_⟩
    rw [zigRyuTieWitness_step4, zigRyuTieWitness_step3]
    dsimp only
    refine ⟨rfl, ?_, ?_⟩
    · decide
    · decide
  have hnot : ¬ ZigRyuTieFlagSpec zigRyu64FullBackend := by
    intro hspec
    have hnonzero :
        zigIeeeExponent (UInt64.ofNat 0x42dff12c6e4e4aa8) ≠ 0 ∨
          zigIeeeMantissa (UInt64.ofNat 0x42dff12c6e4e4aa8) ≠ 0 := by
      left
      decide
    have hs := hspec (UInt64.ofNat 0x42dff12c6e4e4aa8) hfinBits hnonzero
    dsimp only at hs
    dsimp only at hcex
    exact hcex.2.2.2 (hs.2.2.2.1 hcex.2.1)
  exact ⟨hnot, hcex⟩

theorem zigRyuTieFlagSpecCorrected_proved (t : ZigRyu64Backend) :
    ZigRyuTieFlagSpecCorrected t := by
  intro bits hfin hnonzero
  dsimp only
  exact ⟨rfl, zigStep4Fn_tie_facts
    (zigStep3Finite t (zigDecodeFiniteF64 bits))⟩

#print axioms zigRyuTieFlagSpec_refuted
#print axioms zigRyuTieFlagSpecCorrected_proved

end Zjson.Theory.ZigSubset.Encoder
