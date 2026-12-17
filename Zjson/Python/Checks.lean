/-
The axiom report for the Python builder targets. The targets are definitions, so
`#print axioms` is the check that no declaration imported an unexpected axiom;
the output is the evidence quoted in the P0 record. Not a proof and not a test
of the CPython contracts.
-/
import Zjson.Python.Target

open Zjson.Python

#print axioms PyStr
#print axioms PyValue
#print axioms PyDict.insert
#print axioms numberHasFloatSyntax
#print axioms PyErr.memory
#print axioms Heap.lookup
#print axioms Heap.set
#print axioms CallerFrame.framed
#print axioms ParserPremises
#print axioms ParserTarget
#print axioms ArrayAppendSuccess
#print axioms ArrayAppendFailure
#print axioms ExactListSetSuccess
#print axioms ExactListSetFailure
#print axioms DictSetSuccess
#print axioms DictSetFailure
#print axioms AllocSuccess
#print axioms AllocFailure
#print axioms NestedAppendSuccess
#print axioms NestedUnwind
#print axioms DocumentSuccess
#print axioms DocumentFailure
