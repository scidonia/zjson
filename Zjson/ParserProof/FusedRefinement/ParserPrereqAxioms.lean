/-
Axiom census for the parser prerequisite source model and concrete witnesses.
-/
import Zjson.ParserProof.FusedRefinement.ParserPrereqWitnesses

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

#print axioms runParserMethod_spec
#print axioms parseValueHere_source_contract
#print axioms parseArray_source_contract
#print axioms parseObject_source_contract
#print axioms parserRun_source_contract
#print axioms NewEmptyListCall.facts
#print axioms NewEmptyDictCall.facts
#print axioms sinkPushBuiltCall_contract
#print axioms sinkBeginCall_contract
#print axioms endCall_contract
#print axioms parserRememberKey_gate
#print axioms pushBuilt_newEmptyList_composition
#print axioms pushBuilt_newEmptyList_dom_composition
#print axioms pushBuilt_newEmptyDict_dom_composition
#print axioms witness_parseValueHere_depth_refusal
#print axioms witness_parseValueHere_empty_array
#print axioms witness_parseArray_empty
#print axioms witness_parseObject_empty
#print axioms witness_parseArray_bad_lead_refusal
#print axioms witness_run_empty_document_refusal
#print axioms witness_run_empty_array_accepts

end Zjson.ParserProof.FusedRefinement
