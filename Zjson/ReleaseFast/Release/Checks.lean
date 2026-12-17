/-
# Axiom census for the ReleaseFast release claim

Every public declaration is checked and every public theorem's axiom set is
printed.  No output may list an unapproved axiom: only `propext`,
`Classical.choice`, and `Quot.sound` are permitted.  Declares nothing new.
-/
import Zjson.ReleaseFast.Release.Claim

set_option autoImplicit false

namespace Zjson.ReleaseFast.Release

#check @Disposition
#check Disposition.named
#check @Tally
#check coverageRows
#check coverageTally
#check MeasuredBuild
#check measuredFast
#check measuredSafe
#check PinnedBuild
#check pinnedBuild
#check ReleaseClaim
#check releaseClaim
#check branchRows_length
#check coverage_complete
#check coverage_ids
#check coverage_named
#check named_rejects_empty
#check named_accepts_anchor
#check coverage_length
#check coverage_tally
#check measuredFast_walk
#check measuredSafe_walk
#check r1_r7_objects_differ

#print axioms branchRows_length
#print axioms coverage_complete
#print axioms coverage_ids
#print axioms coverage_named
#print axioms named_rejects_empty
#print axioms named_accepts_anchor
#print axioms coverage_length
#print axioms coverage_tally
#print axioms measuredFast_walk
#print axioms measuredSafe_walk
#print axioms r1_r7_objects_differ
#print axioms pinnedBuild
#print axioms releaseClaim

end Zjson.ReleaseFast.Release
