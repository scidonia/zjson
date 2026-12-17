/-
# Axiom report for the body modules

Every public theorem in the ReleaseFast body path, with its axiom set, plus the named premise definitions. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed; `sorryAx` is a
rejection.
-/
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Body.Clean
import Zjson.ReleaseFast.Body.Oracle
import Zjson.ReleaseFast.Body.Policy
import Zjson.ReleaseFast.Body.Branches
import Zjson.ReleaseFast.Body.Fixtures
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Body.SplitWitnesses

#print axioms Zjson.ReleaseFast.Body.stagedBodySafe_of_prefilter
#print axioms Zjson.ReleaseFast.Body.twScanFrom_surrogate_false_of_utf8Ok
#print axioms Zjson.ReleaseFast.Body.twBodyScan_surrogate_false_of_utf8Ok
#check Zjson.ReleaseFast.Body.StagedBodySpan
#check Zjson.ReleaseFast.Body.StagedBodyUtf8
#check Zjson.ReleaseFast.Body.StagedBodyNoNoncharacter
#check Zjson.ReleaseFast.Body.StagedBodySafe
#check Zjson.ReleaseFast.Body.StagedPrefilterSound
#print axioms Zjson.ReleaseFast.Body.bodyVerdictAt_of_rawSpanOk_safe
#print axioms Zjson.ReleaseFast.Body.bodyVerdictAt_of_stagedBodySafe
#print axioms Zjson.ReleaseFast.Body.bodyOracle_of_stagedBodySafe
#print axioms Zjson.ReleaseFast.Body.bodyOracle_congr
#print axioms Zjson.ReleaseFast.Body.policy_noncharacter_refuses
#print axioms Zjson.ReleaseFast.Body.staging_to_walk_pol
#print axioms Zjson.ReleaseFast.Body.staging_to_walk_nopol
#print axioms Zjson.ReleaseFast.Body.aAbc_pre
#print axioms Zjson.ReleaseFast.Body.stAbc_run
#print axioms Zjson.ReleaseFast.Body.abc_opening_eq_zero
#print axioms Zjson.ReleaseFast.Body.stAbc_span
#print axioms Zjson.ReleaseFast.Body.stAbc_utf8
#print axioms Zjson.ReleaseFast.Body.stAbc_noNonchar
#print axioms Zjson.ReleaseFast.Body.stAbc_bodySafe
#print axioms Zjson.ReleaseFast.Body.stAbc_prefilterSound
#print axioms Zjson.ReleaseFast.Body.stAbc_ep_length
#print axioms Zjson.ReleaseFast.Body.abc_ep_zero
#print axioms Zjson.ReleaseFast.Body.abc_ep_one
#print axioms Zjson.ReleaseFast.Body.abc_ep_sentinel
#print axioms Zjson.ReleaseFast.Body.stAbc_witness
#print axioms Zjson.ReleaseFast.Body.surrogate_witness
#print axioms Zjson.ReleaseFast.Body.surrogate_input_exists
#print axioms Zjson.ReleaseFast.Body.ctl_span
#print axioms Zjson.ReleaseFast.Body.ctl_witness
#print axioms Zjson.ReleaseFast.Body.aNoncharacter_pre
#print axioms Zjson.ReleaseFast.Body.stNoncharacterPol_run
#print axioms Zjson.ReleaseFast.Body.stNoncharacterNopol_run
#print axioms Zjson.ReleaseFast.Body.policy_flag_nonchar
#print axioms Zjson.ReleaseFast.Body.noncharacter_not_safe_pol
#print axioms Zjson.ReleaseFast.Body.noncharacter_pol_witness
#print axioms Zjson.ReleaseFast.Body.noncharacter_not_prefix_sound
#print axioms Zjson.ReleaseFast.Body.noncharacter_nopol_witness
#print axioms Zjson.ReleaseFast.Body.stagedBodySafe_of_stagedBodyClean
#print axioms Zjson.ReleaseFast.Body.stagedBodyNoNoncharacter_of_skip
#print axioms Zjson.ReleaseFast.Body.staged_dispatch_skip
#print axioms Zjson.ReleaseFast.Body.bodyVerdictAt_of_rawSpanOk_reject
#print axioms Zjson.ReleaseFast.Body.stagedBody_step_split
#print axioms Zjson.ReleaseFast.Body.stagedBody_pol_step
#print axioms Zjson.ReleaseFast.Body.stAbc_clean
#print axioms Zjson.ReleaseFast.Body.stAbc_noNonchar_of_skip
#print axioms Zjson.ReleaseFast.Body.stAbc_safe_of_clean
#print axioms Zjson.ReleaseFast.Body.stNoncharacterPol_clean
#print axioms Zjson.ReleaseFast.Body.stNoncharacterPol_refuses
#print axioms Zjson.ReleaseFast.Body.stNoncharacterPol_prefilterSound
#print axioms Zjson.ReleaseFast.Body.stNoncharacterNopol_clean
#print axioms Zjson.ReleaseFast.Body.stNoncharacterNopol_not_noNonchar
#print axioms Zjson.ReleaseFast.Body.stNoncharacterNopol_clean_not_safe
#print axioms Zjson.ReleaseFast.Body.stNoncharacterPol_split
#check Zjson.ReleaseFast.Body.StagedBodyClean
#check Zjson.ReleaseFast.Body.StagedBodyQuote
#check Zjson.ReleaseFast.Body.StagedBodyClose
#check Zjson.ReleaseFast.Body.StagedBodyStepAgrees
#check Zjson.ReleaseFast.Body.StagedBodyStepRefuses
