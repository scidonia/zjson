import Zjson.ReleaseFast.Staging.Branch

open Zjson.ReleaseFast.Staging

#print axioms paddedWindow_length
#print axioms paddedWindow_getD_pad
#print axioms paddedWindow_take
#print axioms staged_fields
#print axioms adapterPre_inputBound
#print axioms adapter_too_long_excluded
#print axioms sizeMax64_capBound
#print axioms adapter_cap_guard_uninhabited
#print axioms staging_fallback_excluded
#print axioms staging_input_too_long_uninhabited
#print axioms stageBytes_le
#print axioms alloc_overflow_uninhabited
#print axioms stageRun_outcomes_of_adapterPre
#print axioms byteOrderMark_refuses

#print axioms scoredExports_armConfig
#print axioms staged_doc_length
#print axioms staged_ep_spec
#print axioms staged_root_skip
#print axioms staged_readable
#print axioms staged_docBytes_length
#print axioms staged_capacity_depth
#print axioms staged_depth_clamp
#print axioms staged_phasePre
#print axioms staged_scoredPre
#print axioms staged_anyHi_of_ascii
#print axioms staged_pol_nonascii
#print axioms staged_arm_cases
#print axioms staged_dispatch_empty
#print axioms staged_dispatch_pol
#print axioms staged_dispatch_nopol

#print axioms staging_to_walk_empty
#print axioms aTrue_pre
#print axioms stTrue_run
#print axioms stTrue_docBytes
#print axioms stTrue_body
#print axioms stTrue_model
#print axioms stTrue_ref
#print axioms staging_to_walk_empty_true_iff
#print axioms staging_to_walk_empty_true
#print axioms aBom_pre
#print axioms bom_run
#print axioms bom_refuses
#print axioms aBadUtf8_pre
#print axioms badUtf8_run
#print axioms badUtf8_refuses
#print axioms remainingBranches_complete
#print axioms remainingBranches_named

#check AdapterPre
#check StageRun
#check staged_scoredPre
#check staging_to_walk_empty
#check remainingBranches
