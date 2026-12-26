/-
# Integration axiom census and non-vacuity witnesses

Every integration theorem in this module's import closure is listed in the
`#print axioms` census below.  `Zjson.Integration.EncoderClosure` carries its
own census because the existing CPython Options/ShippedEncoderClosure lane and
the CPython Contract lane cannot be imported together.  The repository allows
only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` and no
`native_decide` are used anywhere in the integration layer.

The witnesses instantiate the C4/C5 construction relation with the existing
closed C5 graph `jsonSamplePyJson` and the lifted `Python.PyValue` tree, and
exercise the shipped model round-trip and canonicalisation consequences.  The
direct shipped source-semantics boundary is recorded by
`sourceBoundaryCounts` and `endToEnd_source_boundary_counts`; the C6 performance
gate is checked here in `Checks` and is intentionally decoupled from
`Zjson.Integration.EndToEnd` (Z6 is closed on the recorded benchmark dispositions).
-/
import Zjson.Integration.EndToEnd
import Zjson.Integration.ShippedRefinement
import Zjson.Integration.Performance
import Zjson.CPython.PyJsonChecks
import Zjson.CPython.BufferProtocolChecks

set_option autoImplicit false

open LeanLLVM.JSON
open Zjson.Integration

/-! ## Wall-coordinate check -/

#eval do
  for w in wallLines do
    let src ← IO.FS.readFile w.source
    let lines := src.splitOn "\n"
    match lines[w.line - 1]? with
    | none =>
        throw (IO.userError
          s!"wall line out of range: {w.source}:{w.line} for {w.theoremName}")
    | some line =>
        if (line.splitOn w.theoremName).length ≤ 1 then
          throw (IO.userError
            s!"wall coordinate mismatch: {w.source}:{w.line} lacks {w.theoremName}")
  IO.println s!"integration wall coordinates: {wallLines.length} rows checked"

/-! ## Closed non-vacuity witnesses -/

theorem witness_pyJsonConstruction :
    PyJsonConstruction Zjson.CPython.jsonSampleFloatText
      Zjson.CPython.jsonSamplePyJson Zjson.CPython.jsonSampleValue :=
  pyJsonConstruction_of_encodable Zjson.CPython.jsonSampleEncodable

theorem witness_loads_dumps_value :
    Zjson.ParserProof.ModelFused.entry
        (Zjson.Python.Dumps.encodeShipped
          Zjson.CPython.jsonSampleValue) =
      .ok Zjson.CPython.jsonSampleValue :=
  loads_dumps_value witness_pyJsonConstruction (by decide)

/-- The shipped model end-to-end `loads_dumps` correctness theorem at the
closed sample graph, with no remaining-wall, carrier or Z0-program premise. -/
theorem witness_endToEnd_loads_dumps_value :
    shippedModelLoads
        (Zjson.Python.Dumps.encodeShipped
          Zjson.CPython.jsonSampleValue) =
      .ok Zjson.CPython.jsonSampleValue :=
  endToEnd_loads_dumps_value witness_pyJsonConstruction (by decide)

theorem witness_pyValue_roundTrips_parses_back :
    Zjson.ParserProof.ModelFused.entry
        (Zjson.Python.Dumps.encodeShipped
          (pyValueValue Zjson.CPython.jsonSampleFloatText
            (Zjson.Python.PyValue.bool true))) =
      .ok (pyValueValue Zjson.CPython.jsonSampleFloatText
        (Zjson.Python.PyValue.bool true)) := by
  apply pyValue_roundTrips_parses_back Zjson.CPython.jsonSampleFloatText
    (Zjson.Python.PyValue.bool true)
  · unfold Zjson.Python.Dumps.RoundTrips
    rw [Zjson.Python.Dumps.TreeOk.eq_2]
    trivial
  · unfold pyValueValue floatRenderersOfText
    rw [Zjson.Python.Dumps.toJson.eq_2]
    decide

theorem witness_canonical_roundtrip_bool :
    let v := pyValueValue Zjson.CPython.jsonSampleFloatText
      (Zjson.Python.PyValue.bool true)
    let bs := Zjson.Python.Dumps.encodeShipped v
    bs = Zjson.Python.Dumps.canonicalShipped bs ∧
      Zjson.JsonCodec.decode bs = some v := by
  dsimp only
  have hdec := Zjson.Python.DumpsLaws.S12.decode_encodeShipped
    (pyValueValue Zjson.CPython.jsonSampleFloatText
      (Zjson.Python.PyValue.bool true))
    (pyValue_encodable_of_roundTrips Zjson.CPython.jsonSampleFloatText
      (Zjson.Python.PyValue.bool true) (by
        unfold Zjson.Python.Dumps.RoundTrips
        rw [Zjson.Python.Dumps.TreeOk.eq_2]
        trivial))
  constructor
  · unfold Zjson.Python.Dumps.canonicalShipped
    rw [hdec]
  · exact hdec

/-- The shipped model `dumps`/`loads` canonicalisation consequence at a concrete
boolean tree, unconditional over the shipped model carriers. -/
theorem witness_endToEnd_dumps_loads_canonical_bool :
    let ft := Zjson.CPython.jsonSampleFloatText
    let pv := Zjson.Python.PyValue.bool true
    let v := pyValueValue ft pv
    let bs := Zjson.Python.Dumps.encodeShipped v
    shippedModelDumps ft pv = .ok bs ∧
      Zjson.JsonCodec.decode bs = some v →
      bs = Zjson.Python.Dumps.canonicalShipped bs := by
  intro ft pv v bs hok
  refine endToEnd_dumps_loads_canonical (ft := Zjson.CPython.jsonSampleFloatText)
    (pv := Zjson.Python.PyValue.bool true) ?_ bs bs ?_ hok.2
  · unfold Zjson.Python.Dumps.RoundTrips
    rw [Zjson.Python.Dumps.TreeOk.eq_2]
    trivial
  · simpa [shippedModelDumps, pyValueValue, floatRenderersOfText] using hok.1

theorem witness_wall_counts :
    wallCounts =
      { parserSource := 0, z0Source := 0, builderInput := 0,
        encoderSource := 0, rawPayload := 0, floatGaps := 0 } :=
  wallCounts_exact

/-- The exact source-boundary counts: zero Z0 Program/RefinesSource claims and
zero open Z4 source-carrier obligations. -/
theorem witness_sourceBoundaryCounts :
    sourceBoundaryCounts =
      { z0ProgramClaims := 0, refinesSourceClaims := 0,
        sourceParserCarriers := 1, tinyAcceptAgreements := 1,
        materializeFrames := 1, memoryBridgeComponents := 1,
        encoderCarriers := 1, openSourceCarrierObligations := 0 } :=
  sourceBoundaryCounts_exact

/-- The C6 performance gate status is closed on the recorded benchmark
dispositions; this check lives in `Checks` rather than `EndToEnd` so Z4
correctness stays decoupled from Z6. -/
theorem witness_performance_gate_closed :
    performanceGateStatus = .closed ∧
    runtimeSourcePins.all (fun p => decide (p.sha256.length = 64)) = true ∧
    c6cMeasuredRuntimeDigests.all (fun d =>
      runtimeSourcePins.any
        (fun p => decide (p.path = d.1 ∧ p.sha256 = d.2))) = true :=
  ⟨rfl, runtimeSourcePins_sha_shape, runtimeSourcePins_match_c6c⟩

/-! ## Direct source-boundary assertions -/

#check @Zjson.Integration.ShippedRefinementInterface
#check @Zjson.Integration.ShippedRefinementCarriers
#check @Zjson.Integration.shippedRefinementInterface_witness
#check @Zjson.Integration.endToEnd_source_boundary
#check @Zjson.Integration.endToEnd_loads_dumps_value
#check @Zjson.Integration.endToEnd_loads_dumps_roundtrip
#check @Zjson.Integration.endToEnd_dumps_loads_canonical
#check @Zjson.Integration.endToEnd_correctness
#check @Zjson.Integration.endToEnd_source_boundary_counts
#check @Zjson.Integration.sourceBoundaryCounts_result
#check @Zjson.Integration.endToEnd_source_parser_entry_agreement
#check @Zjson.Integration.endToEnd_source_tiny_accept_agreement
#check @Zjson.Integration.endToEnd_source_materialize_frame

/-! ## Axiom census -/

#print axioms pyValueValue
#print axioms floatRenderersOfText
#print axioms PyJsonConstruction
#print axioms pyJsonConstruction_of_encodable
#print axioms pyValueConstruction_of_encodable
#print axioms pyValueConstruction_of_pyJsonConstruction
#print axioms PyValueConstruction.pyJsonConstruction
#print axioms PyJsonConstruction.encodable
#print axioms PyJsonConstruction.decode_encodeShipped
#print axioms PyJsonConstruction.parses_back
#print axioms PyJsonConstruction.utf8
#print axioms PyValueConstruction
#print axioms PyValueConstruction.valueEncodable
#print axioms pyValue_encodable_of_roundTrips
#print axioms pyValue_decode_encodeShipped
#print axioms pyValue_roundTrips_parses_back
#print axioms pyValue_encodePyValue_eq_encodeShipped
#print axioms pyValue_dumps_roundtrip
#print axioms wallLines
#print axioms wallLines_length
#print axioms wallLines_lines_nonzero
#print axioms wallCounts
#print axioms wallCounts_exact
#print axioms wallCounts_closed
#print axioms sourceBoundaryCounts
#print axioms sourceBoundaryCounts_exact
#print axioms sourceBoundaryCounts_result
#print axioms memoryBridge_has_unproved_obligation
#print axioms memoryBridge_northStar_incomplete
#print axioms cpython_externalBoundary_open_and_refuted
#print axioms RemainingWallPackage
#print axioms remainingWallPackage
#print axioms memoryBridge_externalAssumptions_shape
#print axioms memoryBridge_sourceSlices_count
#print axioms memoryBridge_jsonExt_fusedExt_contracts
#print axioms memoryBridge_keyCache_closed
#print axioms builderInputResidual_census
#print axioms memoryBridge_tinyBuilder_source_closed
#print axioms LoadsBoundaryContract
#print axioms loadsBoundary_preserves
#print axioms loadsBoundary_parser_admissible_of_transition
#print axioms not_all_boundaries_parser_admissible
#print axioms memorySafety_not_frame_property
#print axioms c3_clauses_imply_inputOps
#print axioms entry_depthExceeded_of_decode_deep
#print axioms entry_ok_or_depth_of_decode
#print axioms entry_invalid_classification
#print axioms entry_invalid_offset_le_length
#print axioms entry_depthExceeded_site
#print axioms loads_refusal_limits_utf8
#print axioms loads_utf8_noncharacter
#print axioms loads_dumps_value
#print axioms loads_dumps_pyValue
#print axioms loads_dumps_roundTrips_pyValue
#print axioms dumps_loads_roundtrip
#print axioms dumps_loads_of_entry
#print axioms canonicalShipped_stable_of_decode
#print axioms dumps_refusal_side
#print axioms terminalExternalBoundary
#print axioms terminalExternalBoundary_shape
#print axioms terminalExternalBoundary_covers_systems
#print axioms ShippedLoadsRefinement
#print axioms ShippedLoadsRefinement.boundaryContract
#print axioms ShippedLoadsRefinement.source_memory_safety
#print axioms ShippedLoadsRefinement.source_document_agreement
#print axioms LoadsModelImplementation
#print axioms DumpsModelImplementation
#print axioms implemented_loads_dumps_value
#print axioms implemented_loads_dumps_roundtrip
#print axioms implemented_dumps_loads_canonical
#print axioms loadsModelImplementation_entry
#print axioms dumpsModelImplementation_compact
#print axioms shippedModelLoads
#print axioms shippedModelDumps
#print axioms shippedModelLoads_implementation
#print axioms shippedModelDumps_implementation
#print axioms endToEnd_model_assembly_of_carriers
#print axioms endToEnd_loads_dumps_value
#print axioms endToEnd_loads_dumps_roundtrip
#print axioms endToEnd_dumps_loads_canonical
#print axioms endToEnd_correctness
#print axioms endToEnd_model_assembly
#print axioms endToEnd_source_boundary
#print axioms endToEnd_source_parser_entry_agreement
#print axioms endToEnd_source_tiny_accept_agreement
#print axioms endToEnd_source_materialize_frame
#print axioms endToEnd_walls_nonempty
#print axioms endToEnd_source_boundary_counts
#print axioms endToEnd_pyJson_codec_subcomponent
#print axioms ShippedSourceParserCarrier
#print axioms shippedSourceParserCarrier_holds
#print axioms ShippedMaterializeCarrier
#print axioms shippedTinyOps_admissible
#print axioms shippedSourceMaterializeCarrier_holds
#print axioms ShippedMemoryBridgeCarrier
#print axioms shippedSourceMemoryBridgeCarrier_holds
#print axioms ShippedBuilderCarrier
#print axioms shippedBuilderCarrier_holds
#print axioms ShippedSourceCarriers
#print axioms shippedSourceCarriers_holds
#print axioms CurrentWallPackage
#print axioms currentWallPackage
#print axioms currentWallPackage_counts
#print axioms raw_c3_residual_empty
#print axioms ExternalX3X5Package
#print axioms externalX3X5Package
#print axioms externalX3X5_x3_x4_x5
#print axioms ShippedFloatSourceContract
#print axioms shippedFloatSourceFunctions
#print axioms shippedFloatRenderers
#print axioms ShippedEncoderRefinement
#print axioms ShippedEncoderRefinement.float_primitives
#print axioms ShippedEncoderRefinement.float_policies
#print axioms ShippedEncoderCarrier
#print axioms shippedEncoderCarrier_holds
#print axioms shippedFloatSourceContract_witness
#print axioms shippedEncoderRefinement_witness
#print axioms ShippedRefinementCarriers
#print axioms ShippedRefinementInterface
#print axioms shippedRefinementCarriers_holds
#print axioms shippedRefinementInterface_witness
#print axioms shippedRefinementCarriers_witness
#print axioms ShippedRefinementInterface.toCarriers
#print axioms ShippedRefinementCarriers.toInterface
#print axioms shippedRefinementInterface_iff_carriers
#print axioms ShippedRefinementInterface.loads_dumps_value
#print axioms ShippedRefinementInterface.loads_dumps_roundtrip
#print axioms ShippedRefinementInterface.dumps_loads_canonical
#print axioms ShippedRefinementInterface.source_parser_entry_agreement_total
#print axioms ShippedRefinementInterface.source_tiny_accept_agreement
#print axioms ShippedRefinementInterface.source_materialize_frame
#print axioms ShippedRefinementInterface.memory_bridge_components
#print axioms ShippedRefinementInterface.materialize_boundary_fault_free
#print axioms ShippedRefinementInterface.tiny_materialize_contract
#print axioms shippedRefinementCarriers_conditional
#print axioms shipped_tiny_materialize_contract
#print axioms shippedRefinement_source_boundary
#print axioms witness_pyJsonConstruction
#print axioms witness_loads_dumps_value
#print axioms witness_endToEnd_loads_dumps_value
#print axioms witness_pyValue_roundTrips_parses_back
#print axioms witness_canonical_roundtrip_bool
#print axioms witness_endToEnd_dumps_loads_canonical_bool
#print axioms witness_wall_counts
#print axioms witness_sourceBoundaryCounts
#print axioms witness_performance_gate_closed
