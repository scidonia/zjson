/-
  zjson's Lean correctness check.

  The implementation and its reference specification live in the pinned
  zigolean library.  This file checks the public codec and encoder laws that
  define the zjson JSON behaviour.
-/
import Zigolean.JsonCodec.Laws
import Zigolean.Python.DumpsLaws

open Zigolean.JsonCodec

#check @Zigolean.JsonCodec.encode_valid
#check @Zigolean.JsonCodec.decode_encode
#check @Zigolean.JsonCodec.canonical_encode
#check @Zigolean.JsonCodec.canonical_idem
#check @Zigolean.Python.DumpsLaws.dumps_valid
#check @Zigolean.Python.DumpsLaws.dumps_roundtrip
#check @Zigolean.Python.DumpsLaws.S8.float_value_roundtrip

#print axioms Zigolean.JsonCodec.encode_valid
#print axioms Zigolean.JsonCodec.decode_encode
#print axioms Zigolean.JsonCodec.canonical_encode
#print axioms Zigolean.JsonCodec.canonical_idem
#print axioms Zigolean.Python.DumpsLaws.dumps_valid
#print axioms Zigolean.Python.DumpsLaws.dumps_roundtrip
#print axioms Zigolean.Python.DumpsLaws.S8.float_value_roundtrip
