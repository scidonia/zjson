/-
Concrete non-vacuity proof for `sink.materializeWith`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeWitnessData
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeWitnessDeep

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (PtrDesc AllocId Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

set_option maxHeartbeats 4000000

theorem sinkMaterializeWith_witnesses :
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessNestedObjectDoc 10
        sinkWitnessSinkOps sinkWitnessNestedExternOps)
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessStructuralInvalidDoc 1
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusInvalid 2 1 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessUnterminatedStringDoc 1
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusInvalid 1 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault (sinkWitnessDeepDoc 1300) 2600
        sinkWitnessSinkOps sinkWitnessDeepExternOps)
      sinkStatusDepthExceeded 0 1024 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessNoncharDoc 5
        sinkWitnessNoncharSinkOps sinkWitnessNoncharExternOps)
      sinkStatusInvalid 9 1 ∧
    sinkWitnessFailResult
      (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
        sinkWitnessSinkFailOps sinkWitnessExternOps)
      .badTape ∧
    sinkWitnessFailResult
      (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
        sinkWitnessSinkNoMemOps sinkWitnessExternOps)
      .noMemory ∧
    sinkWitnessValueResult
      (sinkWitnessDefault [] (sinkMaxInput + 1)
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusInputTooLong sinkRejectNone (sinkMaxInput + 1) ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessBomDoc 3
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusInvalid sinkRejectByteOrderMark 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessBadUtf8Doc 3
        sinkWitnessSinkOps sinkWitnessUtf8FailExternOps)
      sinkStatusInvalid sinkReasonBadUtf8 3 ∧
    sinkWitnessFailResult
      (sinkWitnessRun sinkFailingAlloc sinkFailingAlloc_admissible
        sinkWitnessEmptyArrayDoc 2 sinkWitnessSinkOps sinkWitnessExternOps)
      .noMemory ∧
    sinkWitnessValueResult
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 63) 63
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 62))
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 64) 64
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 63))
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 65) 65
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 64))
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 128) 128
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 127))
      sinkStatusOk sinkRejectNone 0 ∧
    sinkWitnessValueResult
      (sinkWitnessDefault sinkWitnessNonAsciiDoc 4
        sinkWitnessSinkOps sinkWitnessNonAsciiExternOps)
      sinkStatusOk sinkRejectNone 0 ∧
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkOps ∧
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkFailOps ∧
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkNoMemOps ∧
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessNoncharSinkOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessExternOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNestedExternOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 62) ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 63) ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 64) ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 127) ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessDeepExternOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNonAsciiExternOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNoncharExternOps ∧
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessUtf8FailExternOps := by
  have hext01 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessExternOps := by
    simpa [sinkWitnessExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 1] (by decide) (by decide) (by decide)
  have hextNested : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNestedExternOps := by
    simpa [sinkWitnessNestedExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 1, 3, 4, 5, 6, 7, 8, 9]
        (by decide) (by decide) (by decide)
  have hext62 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 62) := by
    simpa [sinkWitnessPaddedExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 62] (by decide) (by decide) (by decide)
  have hext63 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 63) := by
    simpa [sinkWitnessPaddedExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 63] (by decide) (by decide) (by decide)
  have hext64 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 64) := by
    simpa [sinkWitnessPaddedExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 64] (by decide) (by decide) (by decide)
  have hext127 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessPaddedExternOps 127) := by
    simpa [sinkWitnessPaddedExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 127] (by decide) (by decide) (by decide)
  have hextDeep : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessDeepExternOps := by
    simpa [sinkWitnessDeepExternOps] using
      sinkWitnessExternOpsFor_spec (List.range 1025)
        (by rw [List.length_range]; decide)
        (sinkAllLtB_sound (List.range 1025) (2 ^ 32)
          (sinkRangeAllLt 1025 (2 ^ 32) (by decide)))
        sinkWitnessDeepEntries_sorted
  have hextNonAscii : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNonAsciiExternOps := by
    simpa [sinkWitnessNonAsciiExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 3] (by decide) (by decide) (by decide)
  have hextNonchar : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessNoncharExternOps := by
    simpa [sinkWitnessNoncharExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 4] (by decide) (by decide) (by decide)
  have hextUtf8 : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      sinkWitnessUtf8FailExternOps := by
    simpa [sinkWitnessUtf8FailExternOps] using
      sinkWitnessExternOpsFor_spec' [0, 1] (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext01
      sinkWitnessEmptyArrayDoc 2
      (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
        sinkWitnessSinkOps sinkWitnessExternOps)
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hextNested
      sinkWitnessNestedObjectDoc 10
      (sinkWitnessDefault sinkWitnessNestedObjectDoc 10
        sinkWitnessSinkOps sinkWitnessNestedExternOps)
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext01
      sinkWitnessStructuralInvalidDoc 1
      (sinkWitnessDefault sinkWitnessStructuralInvalidDoc 1
        sinkWitnessSinkOps sinkWitnessExternOps)
      rfl sinkStatusInvalid 2 1 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext01
      sinkWitnessUnterminatedStringDoc 1
      (sinkWitnessDefault sinkWitnessUnterminatedStringDoc 1
        sinkWitnessSinkOps sinkWitnessExternOps)
      rfl sinkStatusInvalid 1 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hextDeep
      (sinkWitnessDeepDoc 1300) 2600
      (sinkWitnessDefault (sinkWitnessDeepDoc 1300) 2600
        sinkWitnessSinkOps sinkWitnessDeepExternOps)
      rfl sinkStatusDepthExceeded 0 1024 sinkWitnessDeepShape
        (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessNoncharSinkOps_spec
      hextNonchar sinkWitnessNoncharDoc 5
      (sinkWitnessDefault sinkWitnessNoncharDoc 5
        sinkWitnessNoncharSinkOps sinkWitnessNoncharExternOps)
      rfl sinkStatusInvalid 9 1 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessFailResult_of_shape
      (by decide +kernel : sinkWitnessFailShape
        (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
          sinkWitnessSinkFailOps sinkWitnessExternOps) .badTape = true)
  · exact sinkWitnessFailResult_of_shape
      (by decide +kernel : sinkWitnessFailShape
        (sinkWitnessDefault sinkWitnessEmptyArrayDoc 2
          sinkWitnessSinkNoMemOps sinkWitnessExternOps) .noMemory = true)
  · exact sinkWitnessITResult
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext01
      sinkWitnessBomDoc 3
      (sinkWitnessDefault sinkWitnessBomDoc 3
        sinkWitnessSinkOps sinkWitnessExternOps)
      rfl sinkStatusInvalid sinkRejectByteOrderMark 0
        (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hextUtf8
      sinkWitnessBadUtf8Doc 3
      (sinkWitnessDefault sinkWitnessBadUtf8Doc 3
        sinkWitnessSinkOps sinkWitnessUtf8FailExternOps)
      rfl sinkStatusInvalid sinkReasonBadUtf8 3 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessFailResult_of_shape
      (by decide +kernel : sinkWitnessFailShape
        (sinkWitnessRun sinkFailingAlloc sinkFailingAlloc_admissible
          sinkWitnessEmptyArrayDoc 2 sinkWitnessSinkOps
          sinkWitnessExternOps) .noMemory = true)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext62
      (sinkWitnessPaddedArrayDoc 63) 63
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 63) 63
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 62))
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext63
      (sinkWitnessPaddedArrayDoc 64) 64
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 64) 64
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 63))
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext64
      (sinkWitnessPaddedArrayDoc 65) 65
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 65) 65
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 64))
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hext127
      (sinkWitnessPaddedArrayDoc 128) 128
      (sinkWitnessDefault (sinkWitnessPaddedArrayDoc 128) 128
        sinkWitnessSinkOps (sinkWitnessPaddedExternOps 127))
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessValueResult_of_source sinkWitnessSinkOps_spec hextNonAscii
      sinkWitnessNonAsciiDoc 4
      (sinkWitnessDefault sinkWitnessNonAsciiDoc 4
        sinkWitnessSinkOps sinkWitnessNonAsciiExternOps)
      rfl sinkStatusOk sinkRejectNone 0 (by decide +kernel) (by decide) (by decide)
  · exact sinkWitnessSinkOps_spec
  · exact sinkWitnessSinkFailOps_spec
  · exact sinkWitnessSinkNoMemOps_spec
  · exact sinkWitnessNoncharSinkOps_spec
  · exact hext01
  · exact hextNested
  · exact hext62
  · exact hext63
  · exact hext64
  · exact hext127
  · exact hextDeep
  · exact hextNonAscii
  · exact hextNonchar
  · exact hextUtf8


#print axioms sinkMaterializeWith_witnesses

end Zjson.ParserProof.FusedRefinement
