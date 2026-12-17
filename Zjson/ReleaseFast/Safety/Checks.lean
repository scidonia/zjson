/-
# ReleaseFast safety: kernel and axiom checks

One `#print axioms` per theorem of the four safety modules, plus the
`#check`s that keep the boundary vocabulary and the three headline theorems
elaborated. This module is the axiom census: every listed theorem must report
only `propext`, `Classical.choice`, and `Quot.sound` (or no axioms).
-/
import Zjson.ReleaseFast.Safety.Fuel
import Zjson.ReleaseFast.Safety.Access
import Zjson.ReleaseFast.Safety.Alloc
import Zjson.ReleaseFast.Safety.Boundary

set_option autoImplicit false

namespace Zjson.ReleaseFast.Safety

#print axioms staged_machineFuel
#print axioms staged_root_threshold
#print axioms valueFuelAt_step_dec
#print axioms staged_walkFuel_adequate
#print axioms staged_entry_step
#print axioms staged_readable_bytes
#print axioms staged_entry_read_bound
#print axioms staged_epAt_le
#print axioms staged_epAt_byte
#print axioms staged_walkFrame
#print axioms staged_mem_safe
#print axioms staged_allocPasses
#print axioms staged_capGuardPasses
#print axioms staged_abort_free
#print axioms sink_abort_channel
#print axioms staged_writer_push
#print axioms boundaryItem_explicit
#print axioms boundaryItems_statements
#print axioms boundaryItem_r1
#print axioms boundaryRecord
#print axioms aObj_pre
#print axioms stObj_run
#print axioms r4InitLink
#print axioms r4WriterPre
#print axioms r4Staged_tapeRep
#print axioms r4Staged_push

#check BoundaryItem
#check boundaryItems
#check BoundaryRecord
#check staged_machineFuel
#check staged_mem_safe
#check staged_writer_push

end Zjson.ReleaseFast.Safety
