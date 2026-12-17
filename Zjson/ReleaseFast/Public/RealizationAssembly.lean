/-
# The conditional realization assembly

`NativeObjectRealization` is the statement that the compiled call returns the
source adapter's write image at every input. This module assembles it from two
per-input premises: on the failing-input-guard branch the compiled call returned
the model's object (`NativeObjectModeledAt`), and on the passing branch the
model's returned object writes a producer result whose status word and record
words are the source walk's (`ProducerResultAt`). Under those premises the
per-input residual `NativeObjectResidual` holds, the universal form gives
`NativeObjectRealization`, and `publicTarget_of_realization` composes the public
target.

The producer premise is a hypothesis, not a consequence of the adapter relation:
`AdapterRun.returnedOutcome` admits any record list of the stated length, so the
relation does not determine the producer result, and two different results inhabit
the same input. The compiled object's equality to the model object is likewise the
opaque extern's, not a Lean equation. Neither premise states the conclusion; each
names a model object and a producer result.

What is not claimed here: the realization is not asserted unconditionally, the
out-of-memory path stays outside the returning premise, and `publicTarget` follows
only when the package is supplied at every input. The first missing operation is
the bridge from the produced execution's staging run to the adapter's producer
result: a total producer result read off `producedExecution` would make
`ProducerResultAt` a theorem instead of a hypothesis.
-/
import Zjson.ReleaseFast.Public.AdapterModel
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Public.Output
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Public.ImageRealization
import Zjson.ReleaseFast.Public.InputTooLongImage
import Zjson.ReleaseFast.Public.CommonReturnImage
import Zjson.ReleaseFast.Public.ReturningCall
import Zjson.ReleaseFast.Public.Target
import Zjson.ReleaseFast.Public.RealizationAudit
import Zjson.ReleaseFast.Public.RealizationWiring

set_option autoImplicit false

open Zjson.ReleaseFast.Staging

namespace Zjson.ReleaseFast.Public

/-! ## The per-input premise -/

def CommonProducerAt (bs : ByteArray) : Prop :=
  ∃ (o : AdapterObject) (t : TapeOutcome) (recs : List Nat),
    AdapterRun (adapterOf bs) (.returned o) ∧ nativeObject bs = o.out ∧
      o.out = outcomeImage t recs ∧ ProducerResultAt bs t recs

structure SourceRealizationAt (bs : ByteArray) : Prop where
  tooLong : ¬ adapterCheckPasses (adapterOf bs) → NativeObjectModeledAt bs
  common : adapterCheckPasses (adapterOf bs) → CommonProducerAt bs

/-! ## The residual, the realization and the target -/

theorem nativeObjectResidual_of_sourceRealizationAt {bs : ByteArray}
    (h : SourceRealizationAt bs) : NativeObjectResidual bs := by
  by_cases hcheck : adapterCheckPasses (adapterOf bs)
  · obtain ⟨o, t, recs, hrun, hout, hwrites, hprod⟩ := h.common hcheck
    exact ⟨t.headerWord / 256, t.offset,
      nativeObject_eq_sourceImage_common hrun hout hwrites hprod⟩
  · exact nativeObjectResidual_tooLong (h.tooLong hcheck) hcheck

theorem nativeObjectResidual_forall_of_sourceRealization
    (h : ∀ bs : ByteArray, SourceRealizationAt bs) :
    ∀ bs : ByteArray, NativeObjectResidual bs :=
  fun bs => nativeObjectResidual_of_sourceRealizationAt (h bs)

theorem nativeObjectRealization_of_sourceRealization
    (h : ∀ bs : ByteArray, SourceRealizationAt bs) : NativeObjectRealization :=
  realization_iff_forall_residual.mpr (nativeObjectResidual_forall_of_sourceRealization h)

theorem publicTargetAt_of_sourceRealization
    (h : ∀ bs : ByteArray, SourceRealizationAt bs) (bs : ByteArray) :
    publicTargetAt bs :=
  publicTargetAt_of_realization (nativeObjectRealization_of_sourceRealization h) bs

theorem publicTarget_of_sourceRealization
    (h : ∀ bs : ByteArray, SourceRealizationAt bs) : publicTarget :=
  publicTarget_of_realization (nativeObjectRealization_of_sourceRealization h)

theorem adapterReturns_of_sourceRealizationAt {bs : ByteArray}
    (h : SourceRealizationAt bs) : AdapterReturns (adapterOf bs) := by
  by_cases hcheck : adapterCheckPasses (adapterOf bs)
  · obtain ⟨o, _, _, hrun, _, _, _⟩ := h.common hcheck
    exact ⟨o, hrun⟩
  · exact adapterReturns_of_nativeObjectModeledAt (h.tooLong hcheck)

theorem adapterReturns_of_sourceRealization
    (h : ∀ bs : ByteArray, SourceRealizationAt bs) :
    ∀ bs : ByteArray, AdapterReturns (adapterOf bs) :=
  fun bs => adapterReturns_of_sourceRealizationAt (h bs)

theorem sourceRealizationAt_largeInput (hm : NativeObjectModeledAt largeInput) :
    SourceRealizationAt largeInput :=
  ⟨fun _ => hm, fun hcheck => absurd hcheck largeInput_guard⟩

/-! ## Checks -/

#check CommonProducerAt
#print axioms CommonProducerAt
#check SourceRealizationAt
#print axioms SourceRealizationAt
#check nativeObjectResidual_of_sourceRealizationAt
#print axioms nativeObjectResidual_of_sourceRealizationAt
#check nativeObjectResidual_forall_of_sourceRealization
#print axioms nativeObjectResidual_forall_of_sourceRealization
#check nativeObjectRealization_of_sourceRealization
#print axioms nativeObjectRealization_of_sourceRealization
#check publicTargetAt_of_sourceRealization
#print axioms publicTargetAt_of_sourceRealization
#check publicTarget_of_sourceRealization
#print axioms publicTarget_of_sourceRealization
#check adapterReturns_of_sourceRealizationAt
#print axioms adapterReturns_of_sourceRealizationAt
#check adapterReturns_of_sourceRealization
#print axioms adapterReturns_of_sourceRealization
#check sourceRealizationAt_largeInput
#print axioms sourceRealizationAt_largeInput

end Zjson.ReleaseFast.Public
