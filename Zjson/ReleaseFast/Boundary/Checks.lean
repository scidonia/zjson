/-
# Axiom census for the boundary composition

Every public declaration is checked and every public theorem's axiom set is
printed.  No output may list an unapproved axiom: only `propext`,
`Classical.choice`, and `Quot.sound` are permitted.
-/
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Boundary.Witnesses
import Zjson.ReleaseFast.Boundary.Register
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Boundary.SplitWitnesses
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Boundary.RefusalWitnesses

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

#check @stagedWalk
#check @PublicSuccess
#check @PublicBoundary
#check @AdapterReplay
#check @TrustedRow
#check @ExcludedRow
#check @BenchmarkNonClaim
#check @TrustedCore
#check @CrossSurface
#check BenchmarkNonClaim.statement
#check benchmarkNonClaims
#check TrustedRow.statement
#check trustedRows
#check r1Relied
#check ExcludedRow.statement
#check excludedRows
#check stBodyCtl

#print axioms walkFull_staged_cfg_irrel
#print axioms stagedWalk_cfgCovered
#print axioms publicBoundary
#print axioms publicBoundary_selectedArm
#print axioms publicExactRejection
#print axioms earlyRefusal
#print axioms crossSurface
#print axioms publicBoundary_crossSurface
#print axioms stTrue_safe
#print axioms publicBoundary_witness
#print axioms publicBoundary_witness_accepts
#print axioms publicBoundary_witness_success
#print axioms stBodyCtl_tokenAligned
#print axioms publicExactRejection_witness
#print axioms publicExactRejection_witness_values
#print axioms adapterReplay_badUtf8
#print axioms trustedCore
#print axioms trustedRows_complete
#print axioms trustedRows_named
#print axioms r1Relied_subset
#print axioms r1Relied_mem
#print axioms r1Relied_named
#print axioms excludedRows_complete
#print axioms excludedRows_named
#print axioms benchmarkNonClaims_length
#print axioms benchmarkNonClaims_statements
#print axioms publicBoundary_of_trustedCore

#print axioms publicBoundary_split
#print axioms narrowedBoundarySurface
#print axioms stBodyCtl_clean
#print axioms stBodyCtl_agrees
#print axioms stAbc_narrowed_skip
#print axioms stNoncharacterPol_narrowed_scan
#check Zjson.ReleaseFast.Boundary.NarrowedBoundarySurface
#check Zjson.ReleaseFast.Body.StagedBodyClean
#check Zjson.ReleaseFast.Body.StagedBodyStepAgrees
#check Zjson.ReleaseFast.Body.StagedBodyStepRefuses

/-! ## The composed public refusal -/

#check @PolicyRefusalBoundary
#check @PolicyRefusalBoundary.ncharAt
#check @ComposedBoundarySurface
#check @scanPath_refusal_exposed
#check @adapterOut_eq_none_of_not_aborted
#check @policyRefusal_channels_distinct
#check @stagedWalk_noAbort
#check @composedBoundary
#check @stAtPosPolicy
#check @stAtPosPolicy_clean
#check @stAtPosPolicy_refuses
#check @stAtPosPolicy_exposed
#check @stAtPosPolicy_offsets
#check @stNoncharacterPol_exposed
#check @stAbc_composed_skip
#check @stNoncharacterPol_composed_scan
#check @stNoncharacterPol_scan

#print axioms stringCoreFull_not_invalid_of_bodyVerdict_none
#print axioms scanPath_refusal_exposed
#print axioms adapterOut_eq_none_of_not_aborted
#print axioms policyRefusal_channels_distinct
#print axioms stagedWalk_noAbort
#print axioms composedBoundary
#print axioms stAtPosPolicy_clean
#print axioms stAtPosPolicy_refuses
#print axioms stAtPosPolicy_exposed
#print axioms stAtPosPolicy_offsets
#print axioms stNoncharacterPol_exposed
#print axioms stAbc_composed_skip
#print axioms stNoncharacterPol_composed_scan
#print axioms stNoncharacterPol_scan

end Zjson.ReleaseFast.Boundary
