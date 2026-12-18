/-
Axiom census for the composed parser invariant layer, its helper adapters, and
its concrete witnesses.  The repository allows only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` and no `native_decide`.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

#print axioms parserHelperSourcePinShape
#print axioms ParserComposedOutcome.trans_ok
#print axioms ParserSawHighFrame.symm
#print axioms parserRememberKeyInv_preserves_ParserInv
#print axioms parserRememberKeyInv_contract
#print axioms parserRememberKeyInv_cachePtr_cell
#print axioms keyCacheBeginInv_contract
#print axioms keyCacheLookupInv_contract
#print axioms parserSkipWsInv
#print axioms parserFailSource_composed
#print axioms parserFailDepthSource_composed
#print axioms NewEmptyListCall.inv_and_facts
#print axioms NewEmptyDictCall.inv_and_facts
#print axioms sinkBeginCallInv
#print axioms sinkPushBuiltCallInv
#print axioms sinkPushCachedCallInv
#print axioms endCallInv
#print axioms endArrayInv
#print axioms endObjectInv
#print axioms parseLiteralAdapter_spec
#print axioms parseLiteralAdapter_singletons
#print axioms literalRunKeyCachePost_of_run
#print axioms parseLiteralRunAdapter_spec
#print axioms parseLiteralRunAdapter_singletons
#print axioms parseLiteralAdapter_helperOutcome
#print axioms parseLiteralRunAdapter_helperOutcome
#print axioms runParserMethodInv_spec
#print axioms parseValueHereSourceInv_contract
#print axioms parseArraySourceInv_contract
#print axioms parseObjectSourceInv_contract
#print axioms parserRunInitInv_parserInv
#print axioms parserRunSourceInv_contract
#print axioms witnessSink_domInv
#print axioms witnessRootSink_parserInv
#print axioms witness_newEmptyList_dom_ok
#print axioms witness_newEmptyDict_dom_ok
#print axioms witness_initial_parserInv
#print axioms witness_newEmptyList_push_ok
#print axioms witness_newEmptyDict_push_ok
#print axioms witnessNewEmptyListCall
#print axioms witnessNewEmptyDictCall
#print axioms witness_parseString_spec
#print axioms witness_parseNumber_spec
#print axioms witness_parseLiteral_spec
#print axioms witness_parseLiteralRun_spec
#print axioms witness_endOutcomeSpec
#print axioms witness_newEmptyList_spec
#print axioms witness_newEmptyDict_spec
#print axioms witness_endArray_spec
#print axioms witness_endObject_spec
#print axioms witness_rememberKey_spec
#print axioms witness_parseValueHere_depth_refuse
#print axioms witness_parserRun_unexpected_byte_refuse
#print axioms witness_parserRun_empty_array_accept
#print axioms witness_parserRun_trailing_data_refuse
#print axioms witness_parseLiteralAdapter_accept
#print axioms witness_parseLiteralAdapter_refusal
#print axioms witness_parseLiteralRunAdapter_spec
#print axioms witness_parseValueHere_contract_instance
#print axioms witness_parseArray_contract_instance
#print axioms witness_parseObject_contract_instance
#print axioms witness_parserRun_contract_instance

end Zjson.ParserProof.FusedRefinement
