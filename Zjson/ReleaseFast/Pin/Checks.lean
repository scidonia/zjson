import Zjson.ReleaseFast.Pin.Interface

open Zjson.ReleaseFast.Pin

#print axioms scoredSourcePin_wf
#print axioms scoredSourcePin_reference
#print axioms scoredBuild_walkFlags
#print axioms inputBound_eq
#print axioms scoredStaging_derivation
#print axioms scoredStaging_fields
#print axioms stagedDefines_length
#print axioms scoredExternSymbols_eq
#print axioms undefinedSymbolGate_recorded
#print axioms dispatchArm_true
#print axioms dispatchArm_false_zero
#print axioms dispatchArm_false_pos
#print axioms scoredExports_symbols
#print axioms scoredExports_arms
#print axioms scoredExports_no_general_walk
#print axioms scoredExports_cfg
#print axioms scoredCallTrace_length
#print axioms scoredCallTrace_steps
#print axioms scoredCallTrace_noFallback
#print axioms fallback_detected
#print axioms branchRows_complete
#print axioms branchRows_wf
#print axioms branchRows_targets_assigned
#print axioms branchRows_ids_distinct
#print axioms branchRows_phases_cover
#print axioms branchRows_phases_sound
#print axioms externalAssumptions_count
#print axioms externalAssumptions_named
#print axioms inputBound_compatible
#print axioms default_limits_maxTokens
#print axioms capacity_fallback_excluded
#print axioms coveredPre_iff_scoredPre
#print axioms walkFull_cfg_irrel
#print axioms scored_reduction
#print axioms scoredPre_covered
#print axioms scored_accepts_iff
#print axioms scored_accept_tape
#print axioms scored_reject_class
#print axioms scoredPre_inhabited
#print axioms scoredEntryInterface
#check ScoredPre
#check ScoredEntryInterface
#print ScoredEntryInterface
#check ExternalAssumption
#check externalAssumptions
#print externalAssumptions
#check scoredSourcePin
#check scoredBuild
#check scoredStaging
#check scoredExports
#check branchRows
