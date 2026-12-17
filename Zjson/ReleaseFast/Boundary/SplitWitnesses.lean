/-
# Non-vacuity witnesses for the narrowed boundary surface

The clean branch is inhabited by the closed control-character body, the skipping
path by the accepting `"abc"` fixture, and the scanning refusal branch by the raw
noncharacter pol fixture.
-/
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Boundary.Witnesses
import Zjson.ReleaseFast.Body.SplitWitnesses

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Diagnostics
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body

/-! ## `docBodyCtl` entry geometry -/

private theorem ctl_stage1_length : (stage1Positions (docU8 docBodyCtl 3)).length = 2 := by
  with_unfolding_all decide

private theorem ctl_ep_length : stBodyCtl.ep.length = 11 := by
  simp [stBodyCtl, entryArray_length]

private theorem ctl_ep_zero : ModelFull.epAt (stagedBase stBodyCtl) 0 = 0 := by
  with_unfolding_all decide

private theorem ctl_ep_one : ModelFull.epAt (stagedBase stBodyCtl) 1 = 2 := by
  with_unfolding_all decide

private theorem ctl_ep_sentinel {k : Nat} (hk : 2 ≤ k) :
    ModelFull.epAt (stagedBase stBodyCtl) k = 3 := by
  rw [stagedBase]
  by_cases hlt : k < stBodyCtl.ep.length
  · rw [ModelFull.epAt_of_lt hlt]
    change (entryArray docBodyCtl 3).getD k 0 = 3
    rw [entryArray_sentinel docBodyCtl 3 k (by rw [ctl_stage1_length]; exact hk)
      (by rw [ctl_ep_length] at hlt; omega)]
  · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hlt)]
    rfl

private theorem ctl_opening_eq_zero {k : Nat} (hk : k < stBodyCtl.ep.length)
    (hc : (alignCarry (docU8 stBodyCtl.doc stBodyCtl.n)
      (ModelFull.epAt (stagedBase stBodyCtl) k)).inside = false)
    (hq : stBodyCtl.doc.getD (ModelFull.epAt (stagedBase stBodyCtl) k) 0 = 0x22) :
    k = 0 := by
  match k with
  | 0 => rfl
  | 1 => exact absurd hc (by with_unfolding_all decide)
  | k + 2 =>
      have hep := ctl_ep_sentinel (k := k + 2) (by omega)
      rw [hep] at hq
      exact absurd hq (by with_unfolding_all decide)

/-- `stBodyCtl` is body-clean. -/
theorem stBodyCtl_clean : StagedBodyClean stBodyCtl := by
  refine ⟨⟨?spanOk⟩, ?utf8⟩
  · intro k hk hc hq
    have hk0 := ctl_opening_eq_zero hk hc hq
    subst hk0
    rw [ctl_ep_zero, ctl_ep_one]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro j hj
    have hj3 : j < 3 := by simpa [stBodyCtl] using hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 => omega
  · intro k hk hc hq
    have hk0 := ctl_opening_eq_zero hk hc hq
    subst hk0
    rw [ctl_ep_zero, ctl_ep_one]
    with_unfolding_all decide

/-- The clean branch is inhabited by a rejecting body. -/
theorem stBodyCtl_agrees : StagedBodyStepAgrees stBodyCtl 0 := by
  have hk : (0 : Nat) < stBodyCtl.ep.length := by
    simp [stBodyCtl, entryArray_length]
  have hc : (alignCarry (docU8 stBodyCtl.doc stBodyCtl.n)
      (ModelFull.epAt (stagedBase stBodyCtl) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stBodyCtl.doc.getD (ModelFull.epAt (stagedBase stBodyCtl) 0) 0 = 0x22 := by
    with_unfolding_all decide
  have hsome : ModelFull.bodyVerdict stBodyCtl.doc (StagedBodyQuote stBodyCtl 0)
      (StagedBodyClose stBodyCtl 0) = some (.controlCharacter, 1) := by
    with_unfolding_all decide
  rcases stagedBody_step_split stBodyCtl_clean (k := 0) hk hc hq with h | h
  · exact h
  · exact absurd h.1 (by rw [hsome]; simp)

/-- The skipping path recovers the old boundary on `"abc"`. -/
theorem stAbc_narrowed_skip : PublicBoundary aAbc stAbc :=
  (publicBoundary_split aAbc_pre stAbc_run stAbc_clean stAbc_prefilterSound).2 rfl

/-- The scanning path reaches the refusal branch at the pol fixture's single
opening entry. -/
theorem stNoncharacterPol_narrowed_scan :
    ((policyArmBody stagedCfgPol stNoncharacterPol
          (StagedBodyQuote stNoncharacterPol 0) (StagedBodyClose stNoncharacterPol 0) 0 =
        stringCoreFull (stagedBase stNoncharacterPol)
          (StagedBodyQuote stNoncharacterPol 0) (StagedBodyClose stNoncharacterPol 0) 0
          (stagedState stNoncharacterPol) ∧
      ReferenceFull.BodyVerdictAt stNoncharacterPol.doc stNoncharacterPol.n
        (StagedBodyQuote stNoncharacterPol 0) (StagedBodyClose stNoncharacterPol 0)) ∨
     (StagedBodyStepRefuses stNoncharacterPol 0 ∧
      policyArmBody stagedCfgPol stNoncharacterPol
          (StagedBodyQuote stNoncharacterPol 0) (StagedBodyClose stNoncharacterPol 0) 0 =
        policyBodyFull (stagedBase stNoncharacterPol)
          (StagedBodyQuote stNoncharacterPol 0) (StagedBodyClose stNoncharacterPol 0) 0
          (stagedState stNoncharacterPol))) :=
  Or.inr ⟨stNoncharacterPol_refuses, stagedBody_pol_step rfl 0⟩

end Zjson.ReleaseFast.Boundary
