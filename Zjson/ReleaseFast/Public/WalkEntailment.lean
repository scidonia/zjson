/-
# The repaired walk's soundness

`pinnedWalk_modelAccepts` turns an accepting policy-aware walk into the model
acceptance the reference proofs consume: the walk is the staged walk (it did not
abort), and every guarded entry it consumed has a policy scan free of a
noncharacter, which `pinnedWalk_covers` supplies on the policy arm and the
staged prefilter supplies on the skipping arm.

`WalkSound` composes that with the derived per-body UTF-8 form and the existing
model-to-reference agreement: an accepting `pinnedWalk` at a produced staging
means the reference parser accepts the same bytes.

`noncharBytes_pinnedWalk_aborted` is the historical raw-U+FDD0 regression: the
repaired walk reaches the policy refusal the old model walk could not.
-/
import Zjson.ReleaseFast.Public.WalkCoverage
import Zjson.ReleaseFast.Public.WalkShape
import Zjson.ReleaseFast.Public.TermBranch
import Zjson.ReleaseFast.Public.Utf8Body
import Zjson.ReleaseFast.Public.Repaired

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Boundary

/-- An accepting pinned walk means model acceptance. -/
theorem pinnedWalk_modelAccepts {st : Staged}
    (hwf : StagedWellFormed st) (hpref : StagedPrefilterSound st)
    (hok : (pinnedWalk st).res = .ok) : ModelAccepts st := by
  have hnotAborted : (pinnedWalk st).res ≠ .aborted := by
    rw [hok]; simp
  have hstaged : (stagedWalk st).res = .ok := by
    have heq := pinnedWalk_eq_stagedWalk_of_not_aborted hnotAborted
    have hok' := hok
    rwa [heq] at hok'
  refine ⟨hstaged, ?_⟩
  intro k hk hcarry hquote hrefuse
  by_cases hany : st.anyHi = true
  · have hnc := pinnedWalk_covers hwf hany hok k ⟨hk, hcarry, hquote⟩
    unfold StagedBodyStepRefuses at hrefuse
    obtain ⟨-, ncAt, sur, surIdx, hscan, -⟩ := hrefuse
    rw [hscan] at hnc
    cases hnc
  · have hfalse : st.anyHi = false := by
      cases h : st.anyHi with
      | false => rfl
      | true => exact absurd h hany
    have hnc := stagedBodyNoNoncharacter_of_skip hpref hfalse k hk hcarry hquote
    have hnc' : (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = false := by
      simpa [policyScan, StagedBodyQuote, StagedBodyClose] using hnc
    unfold StagedBodyStepRefuses at hrefuse
    obtain ⟨-, ncAt, sur, surIdx, hscan, -⟩ := hrefuse
    rw [hscan] at hnc'
    cases hnc'

/-- The public walk-soundness target, verbatim. -/
def WalkSound : Prop :=
  ∀ (bs : ByteArray) (st : Staged),
    (producedExecution bs).staging = .staged st →
    (pinnedWalk st).res = .ok → refOk bs

/-- The adapter precondition at a produced staged branch. -/
private theorem adapterPre_of_producedStaged {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) :
    AdapterPre (adapterOf bs) := by
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]
    exact (producedExecution bs).stageRun
  cases hrun with
  | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact adapterPre_adapterOf (by
        simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)

/-- Every accepting pinned walk at a produced staging is a reference acceptance. -/
theorem walkSound : WalkSound := by
  intro bs st hst hok
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]
    exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := adapterPre_of_producedStaged hst
  have hutf : StagedBodyUtf8 st := producedExecution_utf8 bs st hst
  have hpref : StagedPrefilterSound st :=
    producedExecution_prefilterSound bs (fun st hst => producedExecution_utf8 bs st hst) st hst
  have hwf := stagedWellFormed_of_staged hpre hrun
  have hma := pinnedWalk_modelAccepts hwf hpref hok
  obtain ⟨rt, hp⟩ := modelAccepts_refOk_branch hpre hrun hutf hpref hma
  rw [docBytes_staged_eq hrun, bytesOf_adapterOf] at hp
  exact ⟨rt, hp⟩

/-! ## The raw U+FDD0 pinned refusal -/

/-- The produced staged payload at the raw U+FDD0 document: the repaired walk
reaches the policy refusal. The old model walk accepts there
(`noncharBytes_stagedWalk_ok`), which is the historical counterexample. -/
theorem noncharBytes_pinnedWalk_aborted :
    (pinnedWalk (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))).res =
      .aborted := by
  with_unfolding_all decide

/-- The refusal is the policy body's sink abort at the noncharacter offset. -/
theorem noncharBytes_pinnedWalk_refusal :
    ∃ off : Nat, (pinnedWalk (stagedOf (adapterOf noncharBytes)
      (producedRuntime noncharBytes))).state.refusal =
        some (⟨TAPE_REJECT_NONCHARACTER, off⟩ : Zjson.ParserProof.Core.Refusal) :=
  pinnedWalk_abort_refusal noncharBytes_pinnedWalk_aborted

#print axioms pinnedWalk_modelAccepts
#print axioms walkSound
#print axioms noncharBytes_pinnedWalk_aborted
#print axioms noncharBytes_pinnedWalk_refusal

end Zjson.ReleaseFast.Public
