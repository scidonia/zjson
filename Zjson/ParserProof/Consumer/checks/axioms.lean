/-
Axiom report for the consumer runner's imported result theorems.

`ModelRunner` imports `ModelFull.GapTrailing`, `Stage1.Defs`, and
`BodyOracle.Producer`. This file asks Lean for the axioms of the root walk's
outcome lemmas, the stage-1 entry-array facts, and the body-oracle producer and
its boundary, so `checks/verify.sh` can require the allowed set (`propext`,
`Classical.choice`, `Quot.sound`) and the absence of `sorryAx`.
-/
import Zjson.ParserProof.BodyOracle.Producer
import Zjson.ParserProof.Consumer.BodyOracleCheck
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Stage1.Defs

#print axioms Zjson.ParserProof.Consumer.bodyOracle_object
#print axioms Zjson.ParserProof.Stage1.entryArray_length
#print axioms Zjson.ParserProof.Stage1.entryArray_sentinel
#print axioms Zjson.ParserProof.Stage1.entryArray_stagingLink
#print axioms Zjson.ParserProof.ModelFull.walk_ok_final
#print axioms Zjson.ParserProof.ModelFull.walk_invalid_reject
#print axioms Zjson.ParserProof.ModelFull.walk_limit_reject
#print axioms Zjson.ParserProof.ModelFull.walk_abort_reject
#print axioms Zjson.ParserProof.BodyOracle.rawBodySpan_iff_scanCharsEnd
#print axioms Zjson.ParserProof.BodyOracle.bodyOracle_of_rawBodySpan
#print axioms Zjson.ParserProof.BodyOracle.not_bodyOracle_of_not_bodyVerdictAt
