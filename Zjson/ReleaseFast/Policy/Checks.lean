/-
# Axiom census for the policy-arm modules

Every public theorem in the policy-arm modules with its axiom set. Each public
theorem gets `#print axioms`; only `propext`, `Classical.choice` and
`Quot.sound` are allowed, and `sorryAx` is a rejection.
-/
import Zjson.ReleaseFast.Policy.Defs
import Zjson.ReleaseFast.Policy.Refusal
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ReleaseFast.Policy.Divergences

set_option autoImplicit false

namespace Zjson.ReleaseFast.Policy

#print axioms Zjson.ReleaseFast.Policy.policyArm_stagedCfgPol
#print axioms Zjson.ReleaseFast.Policy.policyArm_iff_anyHi
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_of_noncharacter
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_of_invalid
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_of_clean
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_of_unterminated
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_noncharacter_outcome
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_invalid_preserves_refusal
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_ok_of_clean_push
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_offset_separation_witness
#print axioms Zjson.ReleaseFast.Policy.malformedEscape_precedes_policy
#print axioms Zjson.ReleaseFast.Policy.publicRefusal_policyBodyFull
#print axioms Zjson.ReleaseFast.Policy.adapterOut_policyBodyFull
#print axioms Zjson.ReleaseFast.Policy.policyBodyFull_internal_error_distinct
#print axioms Zjson.ReleaseFast.Policy.policyArm_exposure
#print axioms Zjson.ReleaseFast.Policy.policyArm_stAtPos
#print axioms Zjson.ReleaseFast.Policy.rawNoncharacterFffe_target
#print axioms Zjson.ReleaseFast.Policy.rawNoncharacterFdd0_target
#print axioms Zjson.ReleaseFast.Policy.rawNoncharacterKey_target
#print axioms Zjson.ReleaseFast.Policy.namedDivergences_targeted
#print axioms Zjson.ReleaseFast.Policy.namedDivergences_length
#check Zjson.ReleaseFast.Policy.policyScan
#check Zjson.ReleaseFast.Policy.policyBodyFull
#check Zjson.ReleaseFast.Policy.policyArmBody
#check Zjson.ReleaseFast.Policy.atPosData
#check Zjson.ReleaseFast.Policy.atPosBase
#check Zjson.ReleaseFast.Policy.atPosState
#check Zjson.ReleaseFast.Policy.escapeBeforeNoncharData
#check Zjson.ReleaseFast.Policy.escapeBeforeNoncharBase
#check Zjson.ReleaseFast.Policy.escapeBeforeNoncharState
#check Zjson.ReleaseFast.Policy.stAtPos
#check Zjson.ReleaseFast.Policy.PolicyArm
#check Zjson.ReleaseFast.Policy.policyArm_stagedCfgPol
#check Zjson.ReleaseFast.Policy.policyArm_iff_anyHi
#check Zjson.ReleaseFast.Policy.publicRefusal
#check Zjson.ReleaseFast.Policy.exposeNoncharacter
#check Zjson.ReleaseFast.Policy.adapterOut
#check Zjson.ReleaseFast.Policy.fixtureBase
#check Zjson.ReleaseFast.Policy.fixtureState
#check Zjson.ReleaseFast.Policy.DivergenceTarget
#check Zjson.ReleaseFast.Policy.NamedDivergence
#check Zjson.ReleaseFast.Policy.NamedDivergence.name
#check Zjson.ReleaseFast.Policy.NamedDivergence.target
#check Zjson.ReleaseFast.Policy.namedDivergences

end Zjson.ReleaseFast.Policy
