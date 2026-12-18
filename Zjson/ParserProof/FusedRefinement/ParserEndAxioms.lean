/-
Axiom census for the strengthened `Fused.end` contract, the parser end
post-data and adapter modules, the concrete end witnesses, and the source-pin
row and anchor checks.  The repository allows only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` and no `native_decide`.
-/
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.ParserProof.FusedRefinement.ParserEndPostData
import Zjson.ParserProof.FusedRefinement.ParserEndAdapters
import Zjson.ParserProof.FusedRefinement.ParserEndWitnesses
import Zjson.ParserProof.FusedRefinement.ParserEndSourcePins

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.MemoryBridge

#print axioms Fused_end_contract_kc
#print axioms Fused_end_contract
#print axioms endPostData_of_denotes
#print axioms endPostData_depthBad
#print axioms endPostData_frameMismatch
#print axioms endPostData_oddObject
#print axioms endPostData_frameFailed
#print axioms endPostData_listOk
#print axioms endPostData_listFail
#print axioms endPostData_dictOk
#print axioms endPostData_dictFail
#print axioms endPostData_noMemory
#print axioms endAdapter
#print axioms endArrayAdapter
#print axioms endObjectAdapter
#print axioms endAdapter_denotes_some
#print axioms endAdapter_eq_fallback_of_not_exists
#print axioms endOutcomeSpec_badTape_self
#print axioms endArrayAdapter_spec
#print axioms endObjectAdapter_spec
#print axioms witnessEndCache_facts
#print axioms witness_end_depthBad
#print axioms witness_end_frameMismatch
#print axioms witness_end_oddObject
#print axioms witness_end_frameFailed
#print axioms witness_end_listOk
#print axioms witness_end_listFail
#print axioms witness_end_dictOk
#print axioms witness_end_dictFail
#print axioms witness_end_noMemory
#print axioms witness_endArrayAdapter_listOk
#print axioms fusedEndSourceSliceTexts_pinRows
#print axioms parserSourceSlices_endCallSitePins

end Zjson.ParserProof.FusedRefinement
