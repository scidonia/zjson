/-
  zjson's Lean correctness check.

  The implementation lives in the pinned zigolean library; the proof corpus
  lives in this repository under `Zjson/`.  This file checks the public codec,
  encoder, memory-safety bridge, and model-level integration laws that define
  the zjson JSON behaviour.
-/
import Zjson.JsonCodec.Laws
import Zjson.Python.DumpsLaws
import Zjson.Integration.ModelEndToEnd
import Zjson.Integration.EndToEnd
import Zjson.Integration.Walls
import Zjson.Integration.ShippedMemorySafety
import Zjson.Integration.FinalNorthStar
import Zjson.MemoryBridge.ShippedFaultFreedom

open Zjson.JsonCodec

#check @Zjson.JsonCodec.encode_valid
#check @Zjson.JsonCodec.decode_encode
#check @Zjson.JsonCodec.canonical_encode
#check @Zjson.JsonCodec.canonical_idem
#check @Zjson.Python.DumpsLaws.dumps_valid
#check @Zjson.Python.DumpsLaws.dumps_roundtrip
#check @Zjson.Python.DumpsLaws.S8.float_value_roundtrip
#check @Zjson.Integration.loads_dumps_value
#check @Zjson.Integration.loads_dumps_roundTrips_pyValue
#check @Zjson.Integration.dumps_loads_roundtrip
#check @Zjson.Integration.dumps_loads_of_entry
#check @Zjson.Integration.implemented_loads_dumps_value
#check @Zjson.Integration.implemented_loads_dumps_roundtrip
#check @Zjson.Integration.implemented_dumps_loads_canonical
#check @Zjson.Integration.endToEnd_model_assembly
#check @Zjson.Integration.loadsModelImplementation_entry
#check @Zjson.Integration.dumpsModelImplementation_compact
#check @Zjson.MemoryBridge.fusedBoundary_fault_free
#check @Zjson.MemoryBridge.imageOps_fusedBoundary_fault_free
#check @Zjson.Integration.endToEnd_walls_nonempty
#check @Zjson.Integration.unconditional_shipped_memory_safety
#check @Zjson.Integration.unconditional_shipped_memory_safety_claims
#check @Zjson.Integration.witness_shipped_memory_safety_certificate
#check @Zjson.Integration.unconditional_shipped_correctness_and_memory_safety
#check @Zjson.Integration.witness_finalNorthStar

#print axioms Zjson.JsonCodec.encode_valid
#print axioms Zjson.JsonCodec.decode_encode
#print axioms Zjson.JsonCodec.canonical_encode
#print axioms Zjson.JsonCodec.canonical_idem
#print axioms Zjson.Python.DumpsLaws.dumps_valid
#print axioms Zjson.Python.DumpsLaws.dumps_roundtrip
#print axioms Zjson.Python.DumpsLaws.S8.float_value_roundtrip
#print axioms Zjson.Integration.loads_dumps_value
#print axioms Zjson.Integration.dumps_loads_roundtrip
#print axioms Zjson.Integration.endToEnd_model_assembly
#print axioms Zjson.MemoryBridge.fusedBoundary_fault_free
#print axioms Zjson.Integration.unconditional_shipped_memory_safety
#print axioms Zjson.Integration.unconditional_shipped_memory_safety_claims
#print axioms Zjson.Integration.witness_shipped_memory_safety_certificate
#print axioms Zjson.Integration.unconditional_shipped_correctness_and_memory_safety
#print axioms Zjson.Integration.witness_finalNorthStar
