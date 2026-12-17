/-
# The returning-call side of the adapter relation

`AdapterReturns` names the positive half of the adapter relation: some execution
at an input returns an object.  The relation is not a function: `allocPanic`
inhabits every input, so a return and the out-of-memory panic are both available
at the same input, and the relation alone does not select the compiled call's
outcome.  The per-call premise `NativeObjectModeledAt` supplies that selection
for the compiled object; `AdapterReturns` is its model-only consequence.  A
returning execution is exactly the input-too-long refusal or a common-path
producer return with a status other than 5.

`Execution.AllocationSufficient` records the two staging allocation sites and
excludes their `StageOutcome` branches; it is not a fact about `AdapterRun`,
which carries no runtime, and it does not exclude the adapter's own
out-of-memory panic, including on the input-too-long branch, whose output
allocation has no runtime site.  `NativeObjectRealization` and `publicTarget`
are total statements about total functions; they presuppose a returned value
rather than witness a return.
-/
import Zjson.ReleaseFast.Public.AdapterModel
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Alloc
import Zjson.ReleaseFast.Public.InputTooLongImage

set_option autoImplicit false

open Zjson.ReleaseFast.Staging

namespace Zjson.ReleaseFast.Public

/-! ## The positive returning predicate -/

/-- The model admits a returning execution at `a`: some execution at `a`
returns an object.  The result shape excludes the out-of-memory panic without
excluding it from the relation. -/
def AdapterReturns (a : AdapterInput) : Prop :=
  ∃ o : AdapterObject, AdapterRun a (.returned o)

/-- Under a failing input guard, the input-too-long constructor is a return. -/
theorem adapterReturns_inputTooLong {a : AdapterInput} (h : ¬ adapterCheckPasses a) :
    AdapterReturns a := by
  exact ⟨_, AdapterRun.inputTooLong h⟩

/-- Under a passing input guard and a producer outcome within the capacity
bound, the common-path constructor is a return. -/
theorem adapterReturns_common {a : AdapterInput} (hcheck : adapterCheckPasses a)
    (t : TapeOutcome) (recs : List Nat) (hlen : recs.length = t.count)
    (hstat : t.status ≠ 5) (hcount : t.count ≤ a.cap) :
    AdapterReturns a := by
  exact ⟨_, AdapterRun.returnedOutcome hcheck
    (capGuardPasses_of_adapterCheckPasses hcheck) t recs hlen hstat hcount⟩

/-- Every input has a returning model execution. -/
theorem adapterReturns_always (a : AdapterInput) : AdapterReturns a := by
  by_cases h : adapterCheckPasses a
  · exact ⟨_, AdapterRun.returnedOutcome h
      (capGuardPasses_of_adapterCheckPasses h) emptyOutcome [] rfl (by decide)
      (Nat.zero_le _)⟩
  · exact ⟨_, AdapterRun.inputTooLong h⟩

/-- Every input has the out-of-memory panic as a model execution. -/
theorem adapterPanics_always (a : AdapterInput) : AdapterRun a .panicOutOfMemory := by
  exact AdapterRun.allocPanic

/-- At every input two distinct results are available, one returned and one the
panic; the relation alone neither forces nor excludes a return. -/
theorem adapterRun_nondeterministic (a : AdapterInput) :
    ∃ r₁ r₂ : AdapterResult, r₁ ≠ r₂ ∧ AdapterRun a r₁ ∧ AdapterRun a r₂ := by
  obtain ⟨o, hrun⟩ := adapterReturns_always a
  refine ⟨.returned o, .panicOutOfMemory, ?_, hrun, AdapterRun.allocPanic⟩
  intro h
  cases h

/-- Every returning execution is the input-too-long refusal or a common-path
producer return with the producer premise. -/
theorem adapterRun_returned_branches {a : AdapterInput} {o : AdapterObject}
    (hrun : AdapterRun a (.returned o)) :
    (¬ adapterCheckPasses a ∧ o = ⟨refusalImage a.n, 16, true⟩) ∨
      (adapterCheckPasses a ∧ ∃ (t : TapeOutcome) (recs : List Nat),
        o.out = outcomeImage t recs ∧ o.capacity = 16 + 8 * a.cap ∧
          o.inputReleased = true ∧ t.status ≠ 5 ∧ recs.length = t.count ∧
            t.count ≤ a.cap) := by
  by_cases h : adapterCheckPasses a
  · exact Or.inr ⟨h, adapterRun_returned_common h hrun⟩
  · exact Or.inl ⟨h, adapterRun_inputTooLong h hrun⟩

/-- The per-call selected-return premise implies the model predicate. -/
theorem adapterReturns_of_nativeObjectModeledAt {bs : ByteArray}
    (hm : NativeObjectModeledAt bs) : AdapterReturns (adapterOf bs) := by
  obtain ⟨o, hrun, _⟩ := hm
  exact ⟨o, hrun⟩

/-- The produced execution is allocation-sufficient and the adapter relation
still admits the out-of-memory panic at the same input. -/
theorem allocationSufficient_allocPanic (bs : ByteArray) :
    (producedExecution bs).AllocationSufficient ∧
      AdapterRun (adapterOf bs) .panicOutOfMemory := by
  exact ⟨⟨rfl, rfl⟩, AdapterRun.allocPanic⟩

/-- At an over-long input the guard fails, the produced execution is
allocation-sufficient, and the adapter relation still permits the panic. -/
theorem tooLong_allocationSufficient_allocPanic :
    ¬ adapterCheckPasses (adapterOf largeInput) ∧
      (producedExecution largeInput).AllocationSufficient ∧
        AdapterRun (adapterOf largeInput) .panicOutOfMemory := by
  exact ⟨largeInput_guard, allocationSufficient_allocPanic largeInput⟩

/-! ## Checks -/

#check AdapterReturns
#print axioms AdapterReturns

#check adapterReturns_inputTooLong
#print axioms adapterReturns_inputTooLong

#check adapterReturns_common
#print axioms adapterReturns_common

#check adapterReturns_always
#print axioms adapterReturns_always

#check adapterPanics_always
#print axioms adapterPanics_always

#check adapterRun_nondeterministic
#print axioms adapterRun_nondeterministic

#check adapterRun_returned_branches
#print axioms adapterRun_returned_branches

#check adapterReturns_of_nativeObjectModeledAt
#print axioms adapterReturns_of_nativeObjectModeledAt

#check allocationSufficient_allocPanic
#print axioms allocationSufficient_allocPanic

#check tooLong_allocationSufficient_allocPanic
#print axioms tooLong_allocationSufficient_allocPanic

end Zjson.ReleaseFast.Public
