import Zjson.ReleaseFast.Public.WalkComplete
import Zjson.ReleaseFast.Public.WalkEntailment
import Zjson.ReleaseFast.Public.Composition
import Zjson.ReleaseFast.Public.Alloc
import Zjson.ParserProof.Safety.Entry
import Zjson.ParserProof.Agreement.ContractEntry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Safety
open Zjson.ParserProof.Safety

noncomputable section

/-- The repaired walk's policy-abort exit: the result is the abort, and its
refusal is the policy scan's noncharacter refusal. -/
def PinnedWalkAborts (st : Staged) : Prop :=
  (pinnedWalk st).res = .aborted ∧
    ∃ off, (pinnedWalk st).state.refusal =
      some (⟨TAPE_REJECT_NONCHARACTER, off⟩ : Zjson.ParserProof.Core.Refusal)

/-- The repaired walk's ordinary exit: it is the model walk, with the
instrumented step bound, a realized run, and the pinned fuel equation at every
larger fuel. -/
def PinnedWalkBounded (st : Staged) : Prop :=
  pinnedWalk st = stagedWalk st ∧
    (walkM (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)).steps ≤ 2 * st.n + 6 ∧
    (∃ s' r, walkRun (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) = some (s', r)) ∧
    ∀ m, pinnedWalk st = walkFuel (2 * (st.n + 9) + 4 + m)
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st)

/-- The abort exit is a `PinnedWalkAborts`. -/
theorem pinnedWalk_aborts_of_res {st : Staged}
    (h : (pinnedWalk st).res = .aborted) : PinnedWalkAborts st :=
  ⟨h, pinnedWalk_abort_refusal h⟩

/-- On the skipping arms the repaired walk is the model walk, abort or not. -/
theorem pinnedWalk_skip (st : Staged) (hany : st.anyHi = false) :
    pinnedWalk st = stagedWalk st := by
  have hB : stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)) = coreBody := by
    funext base quote close k s
    exact stagedBody_eq_core hany base quote close k s
  simp only [pinnedWalk, stagedWalk]
  rw [hB, walkG_core_eq]

/-- A non-aborting repaired walk is bounded: it is the model walk, with the
instrumented run's bound and the pinned fuel equation. -/
theorem pinnedWalk_bounded_of_not_aborted {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hnab : (pinnedWalk st).res ≠ .aborted) : PinnedWalkBounded st := by
  have heq : pinnedWalk st = stagedWalk st :=
    pinnedWalk_eq_stagedWalk_of_not_aborted hnab
  have hpre' : walkContract.pre
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) :=
    ⟨staged_phasePre hpre hrun, rfl, rfl, rfl, rfl⟩
  obtain ⟨hsteps, hrunex⟩ := walk_terminates hpre'
  refine ⟨heq, ?_, hrunex, ?_⟩
  · simpa [stagedEntryInput, stagedBase] using hsteps
  · intro m
    rw [heq]
    exact staged_walkFuel_adequate hrun (armConfig (dispatchArm st.nxp st.anyHi)) m

/-- The repaired walk terminates at a staged payload: either it takes the
policy-abort exit, or it is the bounded model walk. -/
theorem pinnedWalk_terminates {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    PinnedWalkAborts st ∨ PinnedWalkBounded st := by
  by_cases h : (pinnedWalk st).res = .aborted
  · exact Or.inl (pinnedWalk_aborts_of_res h)
  · exact Or.inr (pinnedWalk_bounded_of_not_aborted hpre hrun h)

/-- Fuel adequacy: at every larger fuel the repaired walk is the model walk,
unless it aborts; the abort is the policy body's terminal refusal, not a
fuel-zero outcome. -/
theorem pinnedWalk_fuel_adequate_or_aborts {a : AdapterInput} {st : Staged}
    (hrun : StageRun a (.staged st)) (m : Nat) :
    pinnedWalk st = walkFuel (2 * (st.n + 9) + 4 + m)
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) ∨
      (pinnedWalk st).res = .aborted := by
  by_cases h : (pinnedWalk st).res = .aborted
  · exact Or.inr h
  · exact Or.inl (by
      rw [pinnedWalk_eq_stagedWalk_of_not_aborted h]
      exact staged_walkFuel_adequate hrun (armConfig (dispatchArm st.nxp st.anyHi)) m)

/-- On the skipping arms the fuel equation holds unconditionally, including
when the walk aborts. -/
theorem pinnedWalk_skip_fuel {a : AdapterInput} {st : Staged}
    (hrun : StageRun a (.staged st)) (hany : st.anyHi = false) (m : Nat) :
    pinnedWalk st = walkFuel (2 * (st.n + 9) + 4 + m)
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) := by
  rw [pinnedWalk_skip st hany]
  exact staged_walkFuel_adequate hrun (armConfig (dispatchArm st.nxp st.anyHi)) m

/-- The source execution's reachable exits: the two early adapter refusals, or
the staged payload whose repaired walk terminates. -/
def Execution.SourceReturns (e : Execution) : Prop :=
  e.staging = .byteOrderMark ∨
    (∃ off, e.staging = .badUtf8 off) ∨
    ∃ st, e.staging = .staged st ∧ (PinnedWalkAborts st ∨ PinnedWalkBounded st)

/-- Every permitted, resource-sufficient source execution returns: the adapter
exits early on a byte-order mark or bad UTF-8, and on the staged exit the
repaired walk takes its abort or ordinary exit. -/
theorem sourceExecution_returns (e : Execution)
    (hpre : AdapterPre (adapterOf e.input)) (halloc : e.AllocationSufficient) :
    e.SourceReturns := by
  rcases e.outcome_trichotomy hpre halloc with ⟨st, hst⟩ | hbom | ⟨off, hoff⟩
  · refine Or.inr (Or.inr ⟨st, hst, ?_⟩)
    have hrun : StageRun (adapterOf e.input) (.staged st) := by
      rw [← hst]
      exact e.stageRun
    exact pinnedWalk_terminates hpre hrun
  · exact Or.inl hbom
  · exact Or.inr (Or.inl ⟨off, hoff⟩)

/-- The produced source call returns at every input within the default input
limit. -/
theorem producedCall_returns {bs : ByteArray}
    (hfit : bs.size ≤ Limits.default.maxInput) :
    (producedExecution bs).SourceReturns :=
  sourceExecution_returns (producedExecution bs)
    (adapterPre_adapterOf hfit) (producedExecution_sufficient bs)

/-- The stock-compiler/extern progress transfer: at every input whose pinned
source call returns, the boundary-supplied compiled-return predicate holds.
The predicate is a parameter because the repository models neither the
compiled walk's machine nor divergence: the opaque `nativeTapeRun` is a total
Lean function, so its returned bytes do not state that the compiled object
halts. `NativeObjectRealization` fixes the bytes of a returned object and
does not imply this.

This is the stock-compiler trust row (`zigCompilerFidelity`): the transfer is
assumed, and no Lean witness is provided. -/
def CompilerProgressTransfer (CompiledReturns : ByteArray → Prop) : Prop :=
  ∀ bs : ByteArray, (producedExecution bs).SourceReturns → CompiledReturns bs

/-- The transfer, composed with the source theorem: under the trusted compiler
and extern, every permitted, resource-sufficient input's compiled call returns. -/
theorem compiledCall_progress
    (CompiledReturns : ByteArray → Prop)
    (transfer : CompilerProgressTransfer CompiledReturns)
    {bs : ByteArray}
    (hfit : bs.size ≤ Limits.default.maxInput) : CompiledReturns bs :=
  transfer bs (producedCall_returns hfit)

end

end Zjson.ReleaseFast.Public

namespace Zjson.ReleaseFast.Public

open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Pin

#check @PinnedWalkAborts
#check @PinnedWalkBounded
#check @pinnedWalk_aborts_of_res
#check @pinnedWalk_skip
#check @pinnedWalk_bounded_of_not_aborted
#check @pinnedWalk_terminates
#check @pinnedWalk_fuel_adequate_or_aborts
#check @pinnedWalk_skip_fuel
#check @Execution.SourceReturns
#check @sourceExecution_returns
#check @producedCall_returns
#check @CompilerProgressTransfer
#check @compiledCall_progress

example : AdapterPre aObj ∧ StageRun aObj (.staged stObj) := ⟨aObj_pre, stObj_run⟩

example : PinnedWalkAborts (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) :=
  pinnedWalk_aborts_of_res noncharBytes_pinnedWalk_aborted

example : PinnedWalkBounded stObj :=
  pinnedWalk_bounded_of_not_aborted aObj_pre stObj_run (by with_unfolding_all decide)

example : ∃ off, (pinnedWalk (stagedOf (adapterOf noncharBytes)
    (producedRuntime noncharBytes))).state.refusal =
      some (⟨Zjson.ParserProof.Core.TAPE_REJECT_NONCHARACTER, off⟩ :
        Zjson.ParserProof.Core.Refusal) :=
  (pinnedWalk_aborts_of_res noncharBytes_pinnedWalk_aborted).2

example : pinnedWalk stObj = stagedWalk stObj :=
  pinnedWalk_skip stObj rfl

example : PinnedWalkBounded stObj :=
  (pinnedWalk_terminates aObj_pre stObj_run).resolve_left (fun h =>
    (by with_unfolding_all decide : (pinnedWalk stObj).res ≠ .aborted) h.1)

example : PinnedWalkAborts stObj ∨ PinnedWalkBounded stObj :=
  pinnedWalk_terminates aObj_pre stObj_run

example : pinnedWalk stObj =
    ParserProof.ReferenceFull.walkFuel (2 * (stObj.n + 9) + 4 + 0)
      (stagedEntryInput (armConfig (dispatchArm stObj.nxp stObj.anyHi)) stObj)
      (stagedState stObj) ∨ (pinnedWalk stObj).res = .aborted :=
  pinnedWalk_fuel_adequate_or_aborts stObj_run 0

example : pinnedWalk stObj =
    ParserProof.ReferenceFull.walkFuel (2 * (stObj.n + 9) + 4 + 0)
      (stagedEntryInput (armConfig (dispatchArm stObj.nxp stObj.anyHi)) stObj)
      (stagedState stObj) :=
  pinnedWalk_skip_fuel stObj_run rfl 0

example : Execution.SourceReturns (producedExecution emptyBytes) :=
  producedCall_returns (bs := emptyBytes) (by simp [emptyBytes])

example : (producedExecution emptyBytes).SourceReturns :=
  sourceExecution_returns (producedExecution emptyBytes)
    (adapterPre_adapterOf (by simp [producedExecution, Execution.ofCall, emptyBytes]))
    (producedExecution_sufficient emptyBytes)

example : (producedExecution emptyBytes).SourceReturns :=
  producedCall_returns (by simp [emptyBytes])

example : (producedExecution emptyBytes).SourceReturns :=
  compiledCall_progress (bs := emptyBytes)
    (fun bs => (producedExecution bs).SourceReturns)
    (fun _ h => h) (by simp [emptyBytes])

#print axioms PinnedWalkAborts
#print axioms PinnedWalkBounded
#print axioms pinnedWalk_aborts_of_res
#print axioms pinnedWalk_skip
#print axioms pinnedWalk_bounded_of_not_aborted
#print axioms pinnedWalk_terminates
#print axioms pinnedWalk_fuel_adequate_or_aborts
#print axioms pinnedWalk_skip_fuel
#print axioms Execution.SourceReturns
#print axioms sourceExecution_returns
#print axioms producedCall_returns
#print axioms CompilerProgressTransfer
#print axioms compiledCall_progress

end Zjson.ReleaseFast.Public
