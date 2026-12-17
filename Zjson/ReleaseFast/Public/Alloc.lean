/-
# Allocation sufficiency and the JSON agreement target

The public JSON agreement target `publicTargetAt` is claimed under a runtime
precondition: an execution whose adapter and staging allocations both succeed
cannot take the `.adapterNoMemory` or `.allocFail` staging branch. Allocation
failure remains representable on executions whose runtime records an exhausted
site. The pinned entry makes no parse claim at either allocation-failure branch,
so no parse result is promised under allocation exhaustion.
-/
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Target
import Zjson.ReleaseFast.Staging.Run

set_option autoImplicit false

open Classical
open Zjson.ReleaseFast.Staging

namespace Zjson.ReleaseFast.Public

/-- Runtime allocation sufficiency: both allocation sites returned memory. -/
def RuntimeState.AllocationSufficient (rt : RuntimeState) : Prop :=
  rt.adapterAlloc = .sufficient ∧ rt.stagingAlloc = .sufficient

/-- The execution's runtime is allocation-sufficient. -/
def Execution.AllocationSufficient (e : Execution) : Prop :=
  e.runtime.AllocationSufficient

/-- The stored allocator outcome records both sites as sufficient. -/
theorem Execution.allocator_eq_sufficient (e : Execution)
    (h : e.AllocationSufficient) :
    e.allocator.adapter = .sufficient ∧ e.allocator.staging = .sufficient := by
  rw [e.allocatorEq]
  simpa [Execution.AllocationSufficient, RuntimeState.AllocationSufficient,
    RuntimeState.allocator] using h

/-- The adapter allocation branch is guarded by the adapter site. -/
theorem stageOutcomeOf_ne_adapterNoMemory {a : AdapterInput} {rt : RuntimeState}
    (h : rt.adapterAlloc ≠ .exhausted) :
    stageOutcomeOf a rt ≠ .adapterNoMemory := by
  intro heq
  unfold stageOutcomeOf at heq
  repeat' split at heq
  all_goals simp_all

/-- The staging allocation branch is guarded by the staging site. -/
theorem stageOutcomeOf_ne_allocFail {a : AdapterInput} {rt : RuntimeState}
    (h : rt.stagingAlloc ≠ .exhausted) :
    stageOutcomeOf a rt ≠ .allocFail := by
  intro heq
  unfold stageOutcomeOf at heq
  repeat' split at heq
  all_goals simp_all

/-- A sufficient execution's staging outcome is not `.adapterNoMemory`. -/
theorem Execution.staging_ne_adapterNoMemory (e : Execution)
    (h : e.AllocationSufficient) :
    e.staging ≠ .adapterNoMemory := by
  unfold Execution.AllocationSufficient RuntimeState.AllocationSufficient at h
  rw [e.stagingEq]
  apply stageOutcomeOf_ne_adapterNoMemory
  rw [h.1]
  decide

/-- A sufficient execution's staging outcome is not `.allocFail`. -/
theorem Execution.staging_ne_allocFail (e : Execution)
    (h : e.AllocationSufficient) :
    e.staging ≠ .allocFail := by
  unfold Execution.AllocationSufficient RuntimeState.AllocationSufficient at h
  rw [e.stagingEq]
  apply stageOutcomeOf_ne_allocFail
  rw [h.2]
  decide

/-- A sufficient execution's outcome is neither allocation failure. -/
theorem Execution.no_alloc_failure (e : Execution)
    (h : e.AllocationSufficient) :
    e.staging ≠ .adapterNoMemory ∧ e.staging ≠ .allocFail := by
  exact ⟨e.staging_ne_adapterNoMemory h, e.staging_ne_allocFail h⟩

/-- The induced `StageRun` comes with both exclusions. -/
theorem Execution.stageRun_no_alloc_failure (e : Execution)
    (h : e.AllocationSufficient) :
    StageRun (adapterOf e.input) e.staging ∧
      e.staging ≠ .adapterNoMemory ∧ e.staging ≠ .allocFail := by
  exact ⟨e.stageRun, e.staging_ne_adapterNoMemory h, e.staging_ne_allocFail h⟩

/-- Under `AdapterPre` and sufficiency the outcome is staged, BOM, or bad UTF-8. -/
theorem Execution.outcome_trichotomy (e : Execution)
    (hpre : AdapterPre (adapterOf e.input))
    (h : e.AllocationSufficient) :
    (∃ st, e.staging = .staged st) ∨ e.staging = .byteOrderMark ∨
      ∃ off, e.staging = .badUtf8 off := by
  rcases stageRun_outcomes_of_adapterPre hpre e.stageRun with
    ⟨st, hst⟩ | hbom | ⟨off, hutf8⟩ | halloc | hnomem
  · exact Or.inl ⟨st, hst⟩
  · exact Or.inr (Or.inl hbom)
  · exact Or.inr (Or.inr ⟨off, hutf8⟩)
  · exact absurd halloc (e.staging_ne_allocFail h)
  · exact absurd hnomem (e.staging_ne_adapterNoMemory h)

/-- A non-refusal sufficient execution has a staged payload. -/
theorem Execution.staged?_ne_none_of_allocSufficient (e : Execution)
    (hpre : AdapterPre (adapterOf e.input))
    (h : e.AllocationSufficient)
    (hbom : e.staging ≠ .byteOrderMark)
    (hutf8 : ∀ off, e.staging ≠ .badUtf8 off) :
    e.staged? ≠ none := by
  rcases e.outcome_trichotomy hpre h with ⟨st, hst⟩ | hbom' | ⟨off, hoff⟩
  · simp [Execution.staged?, hst]
  · exact absurd hbom' hbom
  · exact absurd hoff (hutf8 off)

/-- The target at an execution under the runtime precondition. -/
def allocationSufficientTargetAt (e : Execution) : Prop :=
  e.AllocationSufficient → publicTargetAt e.input

/-- The quantified preconditioned target. -/
def allocationSufficientTarget : Prop :=
  ∀ (e : Execution), allocationSufficientTargetAt e

/-- Under the precondition the conditioned target is `publicTargetAt e.input`. -/
theorem allocationSufficientTargetAt_iff (e : Execution)
    (h : e.AllocationSufficient) :
    allocationSufficientTargetAt e ↔ publicTargetAt e.input := by
  unfold allocationSufficientTargetAt
  exact ⟨fun hT => hT h, fun hT _ => hT⟩

/-- The quantified preconditioned target is equivalent to `publicTarget`. -/
theorem allocationSufficientTarget_iff_publicTarget :
    allocationSufficientTarget ↔ publicTarget := by
  constructor
  · intro h bs
    have hsuff : (Execution.ofCall bs sufficientRuntime).AllocationSufficient :=
      ⟨rfl, rfl⟩
    have ht : publicTargetAt (Execution.ofCall bs sufficientRuntime).input :=
      h (Execution.ofCall bs sufficientRuntime) hsuff
    simpa [Execution.ofCall] using ht
  · intro h e hsufficient
    exact h e.input

/-- The runtime whose staging allocation site is exhausted. -/
def stagingExhaustedRuntime : RuntimeState :=
  { sufficientRuntime with stagingAlloc := .exhausted }

/-- The empty input takes `.allocFail` when the staging site is exhausted. -/
theorem empty_stagingExhausted_allocFail :
    (Execution.ofCall emptyBytes stagingExhaustedRuntime).staging = .allocFail := by
  unfold Execution.ofCall
  exact stageOutcomeOf_allocFail empty_adapterCheck empty_capGuard (by decide)
    empty_fallback empty_stagingCheck empty_bom empty_allocPasses (by decide)

/-- That `.allocFail` execution is produced by `StageRun`. -/
theorem empty_stagingExhausted_run :
    StageRun (adapterOf emptyBytes) .allocFail := by
  have h := (Execution.ofCall emptyBytes stagingExhaustedRuntime).stageRun
  rwa [empty_stagingExhausted_allocFail] at h

/-- The adapter-exhausted execution is not allocation-sufficient. -/
theorem empty_exhausted_not_sufficient :
    ¬ (Execution.ofCall emptyBytes exhaustedRuntime).AllocationSufficient := by
  intro h
  unfold Execution.AllocationSufficient RuntimeState.AllocationSufficient at h
  exact absurd h.1 (by decide)

/-- The staging-exhausted execution is not allocation-sufficient. -/
theorem empty_stagingExhausted_not_sufficient :
    ¬ (Execution.ofCall emptyBytes stagingExhaustedRuntime).AllocationSufficient := by
  intro h
  unfold Execution.AllocationSufficient RuntimeState.AllocationSufficient at h
  exact absurd h.2 (by decide)

/-- The same empty input has a sufficient staged execution. -/
theorem empty_sufficient_staged_and_sufficient :
    (Execution.ofCall emptyBytes sufficientRuntime).AllocationSufficient ∧
      (Execution.ofCall emptyBytes sufficientRuntime).staging =
        .staged (stagedOf (adapterOf emptyBytes) sufficientRuntime) := by
  exact ⟨⟨rfl, rfl⟩, empty_sufficient_staged⟩

/-- The theorem-level scope sentence. -/
def allocationScope : String :=
  "The JSON agreement target is stated under the runtime precondition that the adapter and staging allocations both succeed; under that precondition both allocation-failure staging branches are excluded, and no parse result is claimed when either allocation is exhausted."

/-- The README scope sentence: the public README's coverage limits copy this
sentence verbatim. -/
def readmeAllocationScope : String :=
  "The public JSON agreement target is stated for executions whose adapter and staging allocations both succeed: under that precondition the call cannot take either allocation-failure staging branch. Allocation failure remains representable on other executions, and the pinned entry makes no parse claim there — adapter exhaustion is a runtime panic and staging exhaustion reports no memory — so no parse result is promised under allocation exhaustion."

#print axioms Execution.allocator_eq_sufficient
#print axioms stageOutcomeOf_ne_adapterNoMemory
#print axioms stageOutcomeOf_ne_allocFail
#print axioms Execution.staging_ne_adapterNoMemory
#print axioms Execution.staging_ne_allocFail
#print axioms Execution.no_alloc_failure
#print axioms Execution.stageRun_no_alloc_failure
#print axioms Execution.outcome_trichotomy
#print axioms Execution.staged?_ne_none_of_allocSufficient
#print axioms allocationSufficientTargetAt_iff
#print axioms allocationSufficientTarget_iff_publicTarget
#print axioms empty_stagingExhausted_allocFail
#print axioms empty_stagingExhausted_run
#print axioms empty_exhausted_not_sufficient
#print axioms empty_stagingExhausted_not_sufficient
#print axioms empty_sufficient_staged_and_sufficient

end Zjson.ReleaseFast.Public
