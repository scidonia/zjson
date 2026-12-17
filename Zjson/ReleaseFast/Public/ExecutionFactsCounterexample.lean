import Zjson.ReleaseFast.Public.Repaired

/-!
Counterexamples to two universal premises of publicTarget_of_executionFacts.
Checked at scidonia/zigolean cd76e296c3b45c115dda032909c658ef3205b368
with Lean 4.35.0, built as
Zjson.ReleaseFast.Public.ExecutionFactsCounterexample.

The lone double quote (`22`) refutes universal `clean`; the quoted raw U+FDD0
(`22 EF B7 90 22`) refutes universal `prefilter`. Both counterexamples use
`sufficientRuntime`, a runtime with sufficient allocation. The public
`#print axioms` lines report only `propext`, `Classical.choice` and
`Quot.sound`.
-/

open LeanLLVM LeanLLVM.JSON Zjson.ParserProof.Stage1 Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Public Zjson.ReleaseFast.Staging Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Public
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- A document containing only its opening double quote. -/
private def quoteBytes := ByteString.literal [34]
private def quoteInput : AdapterInput :=
  { data := [34], maxInput := Limits.default.maxInput, maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }
private theorem quote_adapter : adapterOf quoteBytes = quoteInput := by
  simp [adapterOf, quoteBytes, quoteInput]
private noncomputable def quoteExecution := Execution.ofCall quoteBytes sufficientRuntime
private noncomputable def quoteState := stagedOf quoteInput sufficientRuntime
private theorem quote_staged : quoteExecution.staging = .staged quoteState := by
  change stageOutcomeOf (adapterOf quoteBytes) sufficientRuntime = _
  rw [quote_adapter]
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses, stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

theorem singleQuote_refutes_clean : ¬ StagedBodyClean quoteState := by
  intro hc
  have hs := hc.span.spanOk 0 (by with_unfolding_all decide)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
  have impossible := hs.2.2.1
  exact (by with_unfolding_all decide : ¬ (Zjson.ParserProof.ModelFull.epAt (stagedBase quoteState) (0+1) < quoteState.n)) impossible

theorem noUniversalExecutionFacts : ¬ (∀ e : Execution, ExecutionFacts e) := by
  intro all
  exact singleQuote_refutes_clean ((all quoteExecution).clean quoteState quote_staged)

theorem noUniversalCleanEvenWithAllocation :
    ¬ (∀ e : Execution, e.AllocationSufficient → ∀ st,
      e.staging = .staged st → StagedBodyClean st) := by
  intro all
  exact singleQuote_refutes_clean (all quoteExecution ⟨rfl, rfl⟩ quoteState quote_staged)

#print axioms singleQuote_refutes_clean
#print axioms noUniversalExecutionFacts
#print axioms noUniversalCleanEvenWithAllocation

/-- A quoted raw U+FDD0. The supplied runtime allows the prefilter carry to be false. -/
private def auditNoncharBytes := ByteString.literal [34, 239, 183, 144, 34]
private def noncharInput : AdapterInput :=
  { data := [34, 239, 183, 144, 34], maxInput := Limits.default.maxInput, maxDepth := Limits.default.maxDepth,
    maxTokens := Limits.default.maxTokens }
private theorem nonchar_adapter : adapterOf auditNoncharBytes = noncharInput := by
  simp [adapterOf, auditNoncharBytes, noncharInput]
private noncomputable def noncharExecution := Execution.ofCall auditNoncharBytes sufficientRuntime
private noncomputable def noncharState := stagedOf noncharInput sufficientRuntime
private theorem nonchar_staged : noncharExecution.staging = .staged noncharState := by
  change stageOutcomeOf (adapterOf auditNoncharBytes) sufficientRuntime = _
  rw [nonchar_adapter]
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses, stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

theorem nonchar_refutes_prefilter : ¬ StagedPrefilterSound noncharState := by
  intro hp
  have observed := hp (by with_unfolding_all decide) 0 (by with_unfolding_all decide)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
  revert observed
  with_unfolding_all decide

theorem noUniversalPrefilterEvenWithAllocation :
    ¬ (∀ e : Execution, e.AllocationSufficient → ∀ st,
      e.staging = .staged st → StagedPrefilterSound st) := by
  intro all
  exact nonchar_refutes_prefilter (all noncharExecution ⟨rfl, rfl⟩ noncharState nonchar_staged)

#print axioms nonchar_refutes_prefilter
#print axioms noUniversalPrefilterEvenWithAllocation
end Zjson.ReleaseFast.Public
