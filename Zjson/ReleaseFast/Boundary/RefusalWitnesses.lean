/-
# Non-vacuity witnesses for the composed public refusal

The at = 1 staged fixture built on N1's `atPosData` separates the internal
sink-abort offset from the public refusal offset numerically; the at = 0 raw
noncharacter pol fixture witnesses the constructor/cell distinction; and the
composed surface is applied on both its skip and scan branches.
-/
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Boundary.SplitWitnesses
import Zjson.ReleaseFast.Body.SplitWitnesses
import Zjson.ReleaseFast.Policy.Refusal
import Zjson.ReleaseFast.Policy.Adapter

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
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.JsonSurface.Writer (packedWord)

/-- A staged state mirroring N1's `atPos` body fixture: the document as its own
view, the opening and closing entries `0` and `5`, and the policy dispatch. -/
def stAtPosPolicy : Staged :=
  { n := 6, doc := atPosData, win := atPosData, ep := [0, 5], xp := [], nxp := 0,
    asciiOk := false, noncharHi := true, anyHi := true, capacity := 7,
    depthLimit := 0 }

private theorem atPosPolicy_ep_zero : ModelFull.epAt (stagedBase stAtPosPolicy) 0 = 0 := by
  with_unfolding_all decide

private theorem atPosPolicy_ep_one : ModelFull.epAt (stagedBase stAtPosPolicy) 1 = 5 := by
  with_unfolding_all decide

private theorem atPosPolicy_hspan : RawSpanOk stAtPosPolicy.doc stAtPosPolicy.n 0 5 :=
  policyBodyFull_offset_separation_witness.1

private theorem atPosPolicy_hb : ModelFull.bodyVerdict stAtPosPolicy.doc 0 5 = none :=
  policyBodyFull_offset_separation_witness.2.1

private theorem atPosPolicy_hscan :
    policyScan stAtPosPolicy.doc 0 5 = ⟨true, false, 1, 18446744073709551615⟩ :=
  policyBodyFull_offset_separation_witness.2.2.1

private theorem atPosPolicy_nonchar :
    (twBodyScan (bodyList stAtPosPolicy.doc 0 5)).nonchar = true := by
  have h : (policyScan stAtPosPolicy.doc 0 5).nonchar = true := by
    rw [atPosPolicy_hscan]
  simpa [policyScan] using h

private theorem atPosPolicy_abort :
    policyBodyFull (stagedBase stAtPosPolicy) 0 5 0 (stagedState stAtPosPolicy) =
      abortOut (stagedState stAtPosPolicy) 0 2 1 :=
  policyBodyFull_of_noncharacter (base := stagedBase stAtPosPolicy)
    (s := stagedState stAtPosPolicy) atPosPolicy_hspan atPosPolicy_hb atPosPolicy_hscan

/-- The staged at = 1 fixture is body-clean: entry 0 is the terminated raw span
`0 … 5`, whose body `[0x61,0xEF,0xB7,0x90]` is valid UTF-8; entry 1 is the
closing quote and is excluded by the carry. -/
theorem stAtPosPolicy_clean : StagedBodyClean stAtPosPolicy := by
  refine ⟨?_, ?_⟩
  · refine ⟨?spanOk⟩
    intro k hk hc hq
    have hk2 : k < 2 := by simpa [stAtPosPolicy] using hk
    match k with
    | 0 =>
        show RawSpanOk stAtPosPolicy.doc stAtPosPolicy.n 0 5
        exact atPosPolicy_hspan
    | 1 => exact absurd hc (by with_unfolding_all decide)
    | k + 2 => omega
  · intro k hk hc hq
    have hk2 : k < 2 := by simpa [stAtPosPolicy] using hk
    match k with
    | 0 =>
        show utf8Ok (bodyList stAtPosPolicy.doc 0 5) = true
        with_unfolding_all decide
    | 1 => exact absurd hc (by with_unfolding_all decide)
    | k + 2 => omega

/-- The staged at = 1 fixture refuses at entry 0, with the scan tuple
`⟨true, false, 1, _⟩`, the abort at `(2, 1)`, and the reference `scanCharsEnd`
error. -/
theorem stAtPosPolicy_refuses : StagedBodyStepRefuses stAtPosPolicy 0 := by
  have hq : StagedBodyQuote stAtPosPolicy 0 = 0 := atPosPolicy_ep_zero
  have hc : StagedBodyClose stAtPosPolicy 0 = 5 := atPosPolicy_ep_one
  unfold StagedBodyStepRefuses
  rw [hq, hc]
  refine ⟨atPosPolicy_hb, 1, false, 18446744073709551615, atPosPolicy_hscan, ?_, ?_, ?_, ?_⟩
  · exact atPosPolicy_abort
  · rw [atPosPolicy_abort]; simp [abortOut]
  · rw [atPosPolicy_abort]; simp [abortOut]
  · exact policy_noncharacter_refuses atPosPolicy_hspan atPosPolicy_nonchar

/-- The staged at = 1 refusal exposes the public pair and separates offsets:
`error = some ⟨.aborted, .sinkAbort, 1⟩`,
`refusal = some ⟨TAPE_REJECT_NONCHARACTER, 2⟩`,
`adapterOut = some ⟨.invalid, .noncharacter, 2⟩`, and `1 ≠ 2`. -/
theorem stAtPosPolicy_exposed : PolicyRefusalBoundary stAtPosPolicy 0 := by
  have hq : StagedBodyQuote stAtPosPolicy 0 = 0 := atPosPolicy_ep_zero
  have hc : StagedBodyClose stAtPosPolicy 0 = 5 := atPosPolicy_ep_one
  have hpol : policyArmBody stagedCfgPol stAtPosPolicy 0 5 0 =
      policyBodyFull (stagedBase stAtPosPolicy) 0 5 0 (stagedState stAtPosPolicy) := by
    simpa [hq, hc] using stagedBody_pol_step (st := stAtPosPolicy) rfl 0
  unfold PolicyRefusalBoundary
  rw [hq, hc]
  refine ⟨1, false, 18446744073709551615, stAtPosPolicy_refuses, atPosPolicy_hscan,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpol]; exact atPosPolicy_abort
  · rw [hpol, atPosPolicy_abort]; simp [abortOut]
  · rw [hpol, atPosPolicy_abort]; simp [abortOut]
  · rw [hpol, atPosPolicy_abort]; simp [abortOut]
  · rw [hpol]
    exact adapterOut_policyBodyFull (base := stagedBase stAtPosPolicy)
      (s := stagedState stAtPosPolicy) atPosPolicy_hspan atPosPolicy_hb atPosPolicy_hscan
  · exact policy_noncharacter_refuses atPosPolicy_hspan atPosPolicy_nonchar
  · exact stringCoreFull_not_invalid_of_bodyVerdict_none
      (base := stagedBase stAtPosPolicy) (s := stagedState stAtPosPolicy)
      (by with_unfolding_all decide) atPosPolicy_hb

theorem stAtPosPolicy_offsets :
    (policyArmBody stagedCfgPol stAtPosPolicy 0 5 0).state.error =
        some ⟨.aborted, .sinkAbort, 1⟩ ∧
    (policyArmBody stagedCfgPol stAtPosPolicy 0 5 0).state.refusal =
        some ⟨TAPE_REJECT_NONCHARACTER, 2⟩ ∧
    adapterOut (policyArmBody stagedCfgPol stAtPosPolicy 0 5 0) =
        some ⟨.invalid, .noncharacter, 2⟩ ∧
    1 ≠ 2 := by
  have hq : StagedBodyQuote stAtPosPolicy 0 = 0 := atPosPolicy_ep_zero
  have hc : StagedBodyClose stAtPosPolicy 0 = 5 := atPosPolicy_ep_one
  have hpol : policyArmBody stagedCfgPol stAtPosPolicy 0 5 0 =
      policyBodyFull (stagedBase stAtPosPolicy) 0 5 0 (stagedState stAtPosPolicy) := by
    simpa [hq, hc] using stagedBody_pol_step (st := stAtPosPolicy) rfl 0
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [hpol, atPosPolicy_abort]; simp [abortOut]
  · rw [hpol, atPosPolicy_abort]; simp [abortOut]
  · rw [hpol, atPosPolicy_abort]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]

/-- The at = 0 fixture exposes the refusal at the boundary: its public offset is
`1` and its internal offset is `1`, so it witnesses the constructor/cell
distinction without the numeric one. -/
theorem stNoncharacterPol_exposed : PolicyRefusalBoundary stNoncharacterPol 0 := by
  have hk : (0 : Nat) < stNoncharacterPol.ep.length := by
    simp [stNoncharacterPol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterPol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  exact scanPath_refusal_exposed (st := stNoncharacterPol) (k := 0)
    stNoncharacterPol_clean rfl hk hc hq stNoncharacterPol_refuses

/-- The composed surface is inhabited on the skip branch by `"abc"`. -/
theorem stAbc_composed_skip : PublicBoundary aAbc stAbc := by
  exact (composedBoundary (a := aAbc) (st := stAbc) aAbc_pre stAbc_run stAbc_clean
    stAbc_prefilterSound).1 rfl

/-- The composed surface is inhabited on the scan branch by the raw noncharacter
fixture, which is not `StagedBodySafe`. -/
theorem stNoncharacterPol_composed_scan :
    (stagedWalk stNoncharacterPol).res ≠ .aborted ∧
      (StagedBodyStepAgrees stNoncharacterPol 0 ∨
        PolicyRefusalBoundary stNoncharacterPol 0) := by
  have hk : (0 : Nat) < stNoncharacterPol.ep.length := by
    simp [stNoncharacterPol, entryArray_length]
  have hc : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0)).inside = false := by
    with_unfolding_all decide
  have hq : stNoncharacterPol.doc.getD
      (ModelFull.epAt (stagedBase stNoncharacterPol) 0) 0 = 0x22 := by
    with_unfolding_all decide
  have hcomp := composedBoundary (a := aNoncharacter) (st := stNoncharacterPol)
    aNoncharacter_pre stNoncharacterPol_run stNoncharacterPol_clean
    stNoncharacterPol_prefilterSound
  refine ⟨(hcomp.2 rfl).1, ?_⟩
  rcases (hcomp.2 rfl).2 0 hk hc hq with h | h
  · exact Or.inl ⟨(stagedBody_pol_step (st := stNoncharacterPol) rfl 0).symm.trans h.1, h.2⟩
  · exact Or.inr h

/-- The enlarged-domain no-abort witness: on `stNoncharacterPol` (not
`StagedBodySafe`), the composed walk is not aborted while the pol arm's body step
refuses. -/
theorem stNoncharacterPol_scan :
    (stagedWalk stNoncharacterPol).res ≠ .aborted ∧
      PolicyRefusalBoundary stNoncharacterPol 0 :=
  ⟨stagedWalk_noAbort aNoncharacter_pre stNoncharacterPol_run,
    stNoncharacterPol_exposed⟩

end Zjson.ReleaseFast.Boundary
