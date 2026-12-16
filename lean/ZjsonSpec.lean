/-
  zjson's Lean correctness check.

  The implementation and its reference specification live in the pinned
  zigolean library.  This file checks the public codec, encoder,
  memory-safety bridge, and model-level integration laws that define the zjson
  JSON behaviour.
-/
import Zigolean.JsonCodec.Laws
import Zigolean.Python.DumpsLaws
import Zigolean.Integration.ModelEndToEnd
import Zigolean.Integration.EndToEnd
import Zigolean.Integration.Walls
import Zigolean.MemoryBridge.ShippedFaultFreedom

open Zigolean.JsonCodec

#check @Zigolean.JsonCodec.encode_valid
#check @Zigolean.JsonCodec.decode_encode
#check @Zigolean.JsonCodec.canonical_encode
#check @Zigolean.JsonCodec.canonical_idem
#check @Zigolean.Python.DumpsLaws.dumps_valid
#check @Zigolean.Python.DumpsLaws.dumps_roundtrip
#check @Zigolean.Python.DumpsLaws.S8.float_value_roundtrip
#check @Zigolean.Integration.loads_dumps_value
#check @Zigolean.Integration.loads_dumps_roundTrips_pyValue
#check @Zigolean.Integration.dumps_loads_roundtrip
#check @Zigolean.Integration.dumps_loads_of_entry
#check @Zigolean.Integration.implemented_loads_dumps_value
#check @Zigolean.Integration.implemented_loads_dumps_roundtrip
#check @Zigolean.Integration.implemented_dumps_loads_canonical
#check @Zigolean.MemoryBridge.fusedBoundary_fault_free
#check @Zigolean.MemoryBridge.imageOps_fusedBoundary_fault_free
#check @Zigolean.Integration.endToEnd_walls_nonempty

#print axioms Zigolean.JsonCodec.encode_valid
#print axioms Zigolean.JsonCodec.decode_encode
#print axioms Zigolean.JsonCodec.canonical_encode
#print axioms Zigolean.JsonCodec.canonical_idem
#print axioms Zigolean.Python.DumpsLaws.dumps_valid
#print axioms Zigolean.Python.DumpsLaws.dumps_roundtrip
#print axioms Zigolean.Python.DumpsLaws.S8.float_value_roundtrip
#print axioms Zigolean.Integration.loads_dumps_value
#print axioms Zigolean.Integration.dumps_loads_roundtrip
#print axioms Zigolean.MemoryBridge.fusedBoundary_fault_free
