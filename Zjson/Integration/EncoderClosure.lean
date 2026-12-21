/-
# Shipped-encoder closure integration (encoder/Options lane)

This module exposes the already proved shipped-encoder closure at the
integration boundary.  It lives apart from `Zjson.Integration.Memory` and
`Zjson.Integration.EndToEnd` because the repository's CPython heavy-API
lane (`Zjson.CPython.Options`/`ShippedEncoderClosure`) and its
C3/C7/Contract lane (`Zjson.CPython.Contract` through
`Zjson.MemoryBridge.Register`) define distinct `CallResult` vocabularies and
are never imported together.  Keeping the two lanes separate preserves that
existing module boundary.

Proved components exposed here:

* `shippedEncoder_source_closure` (`Zjson.CPython`);
* `snapshotTarget_holds` (`Zjson.Theory.ZigSubset.Encoder`) as the adapter
  snapshot capture/release capacity target;
* the source option-bit reader refinement `shippedEncoder_option_fromBits_refinement`;
* `guardPush_contract` from the encoder obligation register.

The encoder source manifest (`r8Walls`) and float-realization gap manifest
(`floatRealizationGaps`) are empty (0 rows each), recorded in
`Zjson.Integration.Walls`.
-/
import Zjson.CPython.ShippedEncoderClosure
import Zjson.CPython.AdapterRefinement
import Zjson.Theory.ZigSubset.Encoder.Obligations

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

/-- The shipped-encoder source closure bundle proved at the base, with the
current wall manifests and wall coordinates recorded separately in
`Zjson.Integration.Walls`. -/
theorem shippedEncoder_closure_proved :
    Zjson.CPython.ShippedEncoderSourceClosure :=
  Zjson.CPython.shippedEncoder_source_closure

/-- The shipped-encoder snapshot capacity obligation is discharged by the M1
snapshot target. -/
theorem encoder_snapshot_capacity :
    Zjson.Theory.ZigSubset.Encoder.SnapshotTarget
      Zjson.Theory.ZigSubset.Encoder.snapshotOp :=
  Zjson.Theory.ZigSubset.Encoder.snapshotTarget_holds

/-- The proved source-option bit reader refinement exposed through the closure
bundle. -/
theorem shippedEncoder_optionBits_refines (bits : Nat) :
    (Zjson.Theory.ZigSubset.Encoder.SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits :=
  Zjson.CPython.shippedEncoder_option_fromBits_refinement bits

/-- The encoder guard push contract proved in the C3 obligations module. -/
theorem encoder_guard_push_contract :
    Zjson.Theory.ZigSubset.Encoder.GuardPushContract :=
  Zjson.Theory.ZigSubset.Encoder.guardPush_contract

#print axioms shippedEncoder_closure_proved
#print axioms encoder_snapshot_capacity
#print axioms shippedEncoder_optionBits_refines
#print axioms encoder_guard_push_contract

end Zjson.Integration
