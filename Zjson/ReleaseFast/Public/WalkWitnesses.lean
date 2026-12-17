/-
# Non-vacuity witnesses for the repaired-walk results

Concrete instances for the four targets: an accepting produced skip-arm walk at
a non-ASCII string (`eAcuteBytes`), a hand-built accepting policy-arm walk
(`stHi`, a valid UTF-8 string with the policy dispatch flag set), the empty-arm
marker (`stAbc`), and the raw U+FDD0 refusal. The U+FDD0 case is the negative
control for the soundness antecedent.
-/
import Zjson.ReleaseFast.Public.WalkEntailment
import Zjson.ReleaseFast.Public.WalkComplete
import Zjson.ReleaseFast.Public.Utf8Body
import Zjson.ReleaseFast.Public.Composition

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
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Boundary

/-- The produced staged payload at the non-ASCII string `é`. -/
def eAcuteStaged : Staged :=
  stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)

theorem eAcute_pre : AdapterPre (adapterOf eAcuteBytes) := by
  apply adapterPre_adapterOf
  with_unfolding_all decide

theorem eAcute_run : StageRun (adapterOf eAcuteBytes) (.staged eAcuteStaged) := by
  have h := (producedExecution eAcuteBytes).stageRun
  rwa [eAcute_staged] at h

theorem eAcute_wellFormed : StagedWellFormed eAcuteStaged :=
  stagedWellFormed_of_staged eAcute_pre eAcute_run

theorem eAcute_ok : (pinnedWalk eAcuteStaged).res = .ok := by
  with_unfolding_all decide

theorem eAcute_modelAccepts : ModelAccepts eAcuteStaged :=
  pinnedWalk_modelAccepts eAcute_wellFormed
    (producedExecution_prefilterSound eAcuteBytes
      (fun st hst => producedExecution_utf8 eAcuteBytes st hst) eAcuteStaged eAcute_staged)
    eAcute_ok

/-- `WalkSound` is inhabited at a produced accepting input. -/
theorem eAcute_refOk : refOk eAcuteBytes :=
  walkSound eAcuteBytes eAcuteStaged eAcute_staged eAcute_ok

theorem eAcute_eq_stagedWalk : pinnedWalk eAcuteStaged = stagedWalk eAcuteStaged :=
  pinnedWalk_eq_stagedWalk_of_modelAccepts eAcute_wellFormed
    (stagedBodySpanBranch eAcute_pre eAcute_run) eAcute_modelAccepts

/-! ## A hand-built accepting policy-arm walk -/

def hiDoc : List Nat := [0x22, 0x41, 0x22]

/-- A valid UTF-8 string whose policy dispatch flag is set: the body scan finds
no noncharacter, so the policy arm accepts. -/
def stHi : Staged :=
  { n := 3, doc := hiDoc, win := paddedWindow hiDoc 3, ep := entryArray hiDoc 3,
    xp := [], nxp := 0, asciiOk := false, noncharHi := true, anyHi := true,
    capacity := Limits.default.maxTokens, depthLimit := Limits.default.maxDepth }

theorem stHi_wellFormed : StagedWellFormed stHi := by
  refine ⟨rfl, rfl, ?_⟩
  intro j hj
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, hk => exfalso; have hn : stHi.n = 3 := rfl; omega

theorem stHi_ok : (pinnedWalk stHi).res = .ok := by
  with_unfolding_all rfl

/-- The policy arm's coverage is non-vacuous: an accepting walk with the
noncharacter prefilter flag set leaves every guarded body scan clean. -/
theorem stHi_covers :
    ∀ j, StagedGuarded stHi j →
      (policyScan stHi.doc (StagedBodyQuote stHi j) (StagedBodyClose stHi j)).nonchar =
        false :=
  pinnedWalk_covers stHi_wellFormed rfl stHi_ok

/-- The empty-arm marker also exercises the simulation equality. -/
theorem stAbc_wellFormed : StagedWellFormed stAbc :=
  stagedWellFormed_of_staged aAbc_pre stAbc_run

theorem stAbc_pinned_ok : (pinnedWalk stAbc).res = .ok := by
  with_unfolding_all decide

theorem stAbc_modelAccepts : ModelAccepts stAbc :=
  pinnedWalk_modelAccepts stAbc_wellFormed stAbc_prefilterSound stAbc_pinned_ok

theorem stAbc_eq_stagedWalk : pinnedWalk stAbc = stagedWalk stAbc :=
  pinnedWalk_eq_stagedWalk_of_modelAccepts stAbc_wellFormed
    (stagedBodySpanBranch aAbc_pre stAbc_run) stAbc_modelAccepts

/-- The raw U+FDD0 refusal is the negative control: the policy walk aborts and
the model walk accepts at the same produced payload. -/
theorem noncharBytes_pinnedWalk_not_ok :
    (pinnedWalk (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))).res ≠
      .ok := by
  rw [noncharBytes_pinnedWalk_aborted]
  simp

theorem noncharBytes_modelAccepts_fails :
    ¬ ModelAccepts
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) :=
  noncharBytes_not_modelAccepts


#print axioms eAcute_ok
#print axioms eAcute_modelAccepts
#print axioms eAcute_refOk
#print axioms eAcute_eq_stagedWalk
#print axioms stHi_ok
#print axioms stHi_covers
#print axioms stAbc_modelAccepts
#print axioms stAbc_eq_stagedWalk
#print axioms noncharBytes_pinnedWalk_not_ok

end Zjson.ReleaseFast.Public
