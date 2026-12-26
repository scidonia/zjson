/-
# Shipped source-semantics refinement assembly

This module assembles the user-authorized source-semantics shipped refinement.
The unimplemented full-parser Z0 `Program`/`RefinesSource` premise is replaced
by the direct shipped source carriers in `Zjson.Integration.SourceCarrier`
(P5/P7 source parser run contract and entry agreement, P25 unconditional
`shippedTiny_tinyAccept_agreement` and source entry agreement, P6 materialize
frame, M7 memory/CPython bridge components and builder/input carriers) and the
E5 shipped encoder carrier in `Zjson.Integration.EncoderCarrier`.

`ShippedRefinementCarriers` is the no-premise carrier bundle: direct shipped
source carriers plus the E5 compact-dumps/CPython float linkage and float source
contract.  `ShippedRefinementInterface` adds the kernel-checked wall package
and external X3-X5 trust record.  Both are inhabited unconditionally
(`shippedRefinementCarriers_holds`, `shippedRefinementInterface_witness`); no
remaining-wall, open-carrier or Z0-program premise remains in the interface,
and no Z0 `Program`/`RefinesSource` instance is claimed.

The correctness consequences (`loads_dumps_value`, `loads_dumps_roundtrip`,
`dumps_loads_canonical`), source parser/tiny agreement, materialize frame,
materialize boundary fault-freedom and tiny-builder contract are exposed from
the closed interface.  Z5 terminal memory safety, the external X3-X5 trust
record and the Z6 C6 performance gate (closed on recorded benchmark
dispositions) are recorded separately; this module does not import or depend on
`performanceGateStatus`.
-/
import Zjson.Integration.EndToEnd
import Zjson.Integration.SourceCarrier
import Zjson.Integration.EncoderCarrier
import Zjson.ParserProof.FusedRefinement.ParserEntryClosures
import Zjson.MemoryBridge.KeyCacheLayout
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSourceContract

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open ByteString
open Zjson.CPython
open Zjson.Python.Dumps
open Zjson.ParserProof.ModelFused
open Zjson.ParserProof.FusedRefinement
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.SourceClosure

abbrev ZSpan := Zjson.MemoryBridge.Span
abbrev ZParseResult := Zjson.MemoryBridge.ParseResult

/-! ## Exact current wall package -/

/-- The exact current wall manifest shape: every wall manifest is empty
(0 rows each), the raw-payload/C3 residual list is empty, and `wallLines` has
the 13 kernel-checked coordinates. -/
structure CurrentWallPackage : Prop where
  remaining : RemainingWallPackage
  parser_rows : Zjson.ParserProof.FusedRefinement.parserSourceWalls.length = 0
  z0_rows : Zjson.Theory.ZigSubset.SourceClosure.wallRows.length = 0
  builder_rows : Zjson.MemoryBridge.builderInputWalls.length = 0
  encoder_rows : Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 0
  float_gaps : Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 0
  raw_c3_empty : Zjson.MemoryBridge.rawPayloadResidualWalls = []
  raw_c3_rows : Zjson.MemoryBridge.rawPayloadResidualWalls.length = 0
  lines_length : wallLines.length = 13

theorem currentWallPackage : CurrentWallPackage where
  remaining := remainingWallPackage
  parser_rows := Zjson.ParserProof.FusedRefinement.parserSourceWalls_count
  z0_rows := Zjson.Theory.ZigSubset.SourceClosure.wallRows_length
  builder_rows := Zjson.MemoryBridge.builderInputWalls_count
  encoder_rows := Zjson.Theory.ZigSubset.Encoder.r8Walls_length
  float_gaps := Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps_length
  raw_c3_empty := rfl
  raw_c3_rows := Zjson.MemoryBridge.rawPayloadResidualWalls_length
  lines_length := wallLines_length

theorem currentWallPackage_counts :
    wallCounts =
      { parserSource := 0, z0Source := 0, builderInput := 0,
        encoderSource := 0, rawPayload := 0, floatGaps := 0 } :=
  currentWallPackage.remaining.counts

theorem raw_c3_residual_empty :
    Zjson.MemoryBridge.rawPayloadResidualWalls = [] ∧
      Zjson.MemoryBridge.rawPayloadResidualWalls.length = 0 :=
  ⟨rfl, Zjson.MemoryBridge.rawPayloadResidualWalls_length⟩

/-! ## External X3-X5 trust record -/

/-- The external X3-X5 trust record: the five named systems and the CPython
open/refuted boundary entries.  This is the repository's existing trust list,
not a theorem about any external system. -/
structure ExternalX3X5Package : Prop where
  systems_cover : ∀ x : Zjson.MemoryBridge.ExternalSystem,
    Zjson.MemoryBridge.externalAssumptions.any
      (fun a => a.system == x) = true
  statements_nonempty : Zjson.MemoryBridge.externalAssumptions.all
    (fun a => decide (a.statement ≠ "")) = true
  cpython_entries_nodup :
    (Zjson.CPython.externalBoundary.map (fun e => e.id)).Nodup
  cpython_open :
    Zjson.CPython.externalBoundary.any (fun e => e.status == .open) = true
  cpython_hash_refuted :
    Zjson.CPython.externalBoundary.any
      (fun e => e.id == "X4-hash" && e.status == .refuted) = true

theorem externalX3X5Package : ExternalX3X5Package where
  systems_cover := Zjson.MemoryBridge.externalSystems_cover
  statements_nonempty := Zjson.MemoryBridge.external_statements_nonempty
  cpython_entries_nodup := Zjson.CPython.boundary_ids_distinct
  cpython_open := Zjson.CPython.boundary_has_open_external
  cpython_hash_refuted := Zjson.CPython.boundary_hash_refuted

theorem externalX3X5_x3_x4_x5 :
    (Zjson.MemoryBridge.externalAssumptions.any
        (fun a => a.system == .zigCompilerLLVM)) = true ∧
    (Zjson.MemoryBridge.externalAssumptions.any
        (fun a => a.system == .cpythonInterpreter)) = true ∧
    (Zjson.MemoryBridge.externalAssumptions.any
        (fun a => a.system == .platformAllocatorLibc)) = true ∧
    (Zjson.MemoryBridge.externalAssumptions.any
        (fun a => a.system == .machine)) = true ∧
    (Zjson.MemoryBridge.externalAssumptions.any
        (fun a => a.system == .stockZigTranscription)) = true :=
  ⟨Zjson.MemoryBridge.externalSystems_cover .zigCompilerLLVM,
   Zjson.MemoryBridge.externalSystems_cover .cpythonInterpreter,
   Zjson.MemoryBridge.externalSystems_cover .platformAllocatorLibc,
   Zjson.MemoryBridge.externalSystems_cover .machine,
   Zjson.MemoryBridge.externalSystems_cover .stockZigTranscription⟩

/-! ## Encoder refinement (E5 carrier and proved float source contract) -/

/-- Explicit source identity for the proved float renderer contract: `src` and
`renderers` are the concrete `zigFloatSourceFunctions backend ops` and
`floatRenderersOf` bundle over a pinned Ryu backend and primitive record, and
that concrete bundle satisfies `FloatRendererSourceContract`. -/
def ShippedFloatSourceContract
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop :=
  ∃ (backend : Zjson.Theory.ZigSubset.Encoder.ZigRyu64Backend)
    (ops : Zjson.Theory.ZigSubset.Encoder.FloatPrimitiveOps),
    (backend = Zjson.Theory.ZigSubset.Encoder.zigRyu64FullBackend ∨
      backend = Zjson.Theory.ZigSubset.Encoder.zigRyu64SmallBackend) ∧
    src = Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions backend ops ∧
    renderers =
      Zjson.Theory.ZigSubset.Encoder.floatRenderersOf
        (Zjson.Theory.ZigSubset.Encoder.zigRenderScientific backend)
        (Zjson.Theory.ZigSubset.Encoder.zigShortFormBytes ops) ∧
    Zjson.Theory.ZigSubset.Encoder.FloatRendererSourceContract backend ops
      renderers

/-- The proved shipped float source bundle: the pinned full Ryu backend and
Lean primitive record, with its `floatRenderersOf` renderer record. -/
def shippedFloatSourceFunctions :
    Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions :=
  Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions
    Zjson.Theory.ZigSubset.Encoder.zigRyu64FullBackend
    Zjson.Theory.ZigSubset.Encoder.leanFloatOps

def shippedFloatRenderers : Zjson.Python.Dumps.FloatRenderers :=
  Zjson.Theory.ZigSubset.Encoder.floatRenderersOf
    (Zjson.Theory.ZigSubset.Encoder.zigRenderScientific
      Zjson.Theory.ZigSubset.Encoder.zigRyu64FullBackend)
    (Zjson.Theory.ZigSubset.Encoder.zigShortFormBytes
      Zjson.Theory.ZigSubset.Encoder.leanFloatOps)

/-- The shipped encoder refinement interface: the compact-dumps value carrier
agrees with the pure encoder (`DumpsModelImplementation`) and the shipped float
source bundle satisfies the proved corrected `FloatRendererSourceContract`
(with explicit source identity in `ShippedFloatSourceContract`). -/
structure ShippedEncoderRefinement
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  implementation : DumpsModelImplementation dumps
  source_contract : ShippedFloatSourceContract src renderers

theorem ShippedEncoderRefinement.float_primitives
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (h : ShippedEncoderRefinement dumps src renderers) :
    Zjson.Theory.ZigSubset.Encoder.FloatX3CompilerBoundary src.ops ∧
      Zjson.Theory.ZigSubset.Encoder.FloatPrimitiveWall src.ops ∧
      Zjson.Theory.ZigSubset.Encoder.RoundToIntegerRealization src.ops.round := by
  obtain ⟨backend, ops, _backend_case, hsrc_eq, _hren_eq, hc⟩ := h.source_contract
  have hsrc_ops : src.ops = ops := by
    rw [hsrc_eq]
    rfl
  have hx3 : Zjson.Theory.ZigSubset.Encoder.FloatX3CompilerBoundary src.ops := by
    simpa [hsrc_ops] using hc.x3
  have hop : Zjson.Theory.ZigSubset.Encoder.ZigF64OperationLowering src.ops := by
    simpa [hsrc_ops] using hc.x3.2
  have hprim :=
    Zjson.Theory.ZigSubset.Encoder.floatPrimitiveWall_of_operationLowering hop
  have hround :
      Zjson.Theory.ZigSubset.Encoder.RoundToIntegerRealization src.ops.round := by
    intro value hfin hlt
    exact hop.round_large_integral value hfin hlt
  exact ⟨hx3, hprim, hround⟩

theorem ShippedEncoderRefinement.float_policies
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (h : ShippedEncoderRefinement dumps src renderers) :
    (∀ f : Float, Float.isFinite f = true →
      Zjson.Theory.ZigSubset.Encoder.ScientificRenderSpec
        (src.renderScientific f) f) ∧
    Zjson.Theory.ZigSubset.Encoder.ShortFormObservationRealization
      src.writeShortFloat ∧
    (∀ f : Float, Float.isFinite f = true →
      src.floatValueText f =
        match src.writeShortFloat f with
        | some t => t
        | none => src.renderScientific f) ∧
    (∀ f : Float, Float.isFinite f = true →
      src.keyFloatText f =
        Zjson.Python.Dumps.keyTextFromScientific (src.renderScientific f)) ∧
    (∀ f : Float, Float.isFinite f = true →
      renderers.scientific f = src.renderScientific f) ∧
    (∀ f : Float, Float.isFinite f = true →
      renderers.shortForm f = src.writeShortFloat f) ∧
    (∀ f : Float, Float.isFinite f = true →
      renderers.valueText f = src.floatValueText f) ∧
    (∀ f : Float, Float.isFinite f = true →
      renderers.keyText f = src.keyFloatText f) ∧
    Zjson.Theory.ZigSubset.Encoder.ShortFormBound renderers ∧
    Zjson.Python.Dumps.ValueTextPolicy renderers ∧
    Zjson.Python.Dumps.KeyTextPolicy renderers := by
  obtain ⟨backend, ops, _backend_case, hsrc_eq, _hren_eq, hc⟩ := h.source_contract
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.shortBound, hc.valuePolicy,
    hc.keyPolicy⟩
  · intro f hf
    rw [hsrc_eq]
    simpa [Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions] using
      hc.scientific_spec f hf
  · rw [hsrc_eq]
    simpa [Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions] using
      hc.shortForm_observation
  · intro f hf
    rw [hsrc_eq]
    exact Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions_valueText_composition
      backend ops f
  · intro f hf
    rw [hsrc_eq]
    exact Zjson.Theory.ZigSubset.Encoder.zigFloatSourceFunctions_keyText_composition
      backend ops f
  · intro f hf
    rw [hsrc_eq]
    change renderers.scientific f =
      Zjson.Theory.ZigSubset.Encoder.zigRenderScientific backend f
    exact hc.scientific_eq f hf
  · intro f hf
    rw [hsrc_eq]
    change renderers.shortForm f =
      Zjson.Theory.ZigSubset.Encoder.zigShortFormBytes ops f
    exact hc.shortForm_eq f hf
  · intro f hf
    rw [hsrc_eq]
    change renderers.valueText f =
      Zjson.Theory.ZigSubset.Encoder.zigValueText backend ops f
    exact hc.valueText_composition f hf
  · intro f hf
    rw [hsrc_eq]
    change renderers.keyText f =
      Zjson.Theory.ZigSubset.Encoder.zigKeyFloatText backend f
    exact hc.keyText_composition f hf

/-- The concrete E5 shipped encoder carrier facts at the pinned full Ryu
backend and Lean primitive record. -/
structure ShippedEncoderCarrier : Prop where
  implementation : DumpsModelImplementation shippedCompactDumps
  source_contract :
    Zjson.Theory.ZigSubset.Encoder.FloatRendererSourceContract
      shippedFloatBackend shippedFloatOps cpythonShippedFloatRenderers
  float_text_valueText :
    (floatRenderersOfText cpythonShippedFloatText).valueText =
      cpythonShippedFloatRenderers.valueText
  rfc_zero : RfcNumber (cpythonShippedFloatText.render 0.0)
  compact_bool :
    shippedCompactDumps cpythonShippedFloatText (.bool true) =
      .ok (ByteString.literal [0x74, 0x72, 0x75, 0x65])

theorem shippedEncoderCarrier_holds : ShippedEncoderCarrier where
  implementation := shippedDumpsModelImplementation
  source_contract := cpythonShippedFloatText_source_contract
  float_text_valueText := floatRenderersOfText_cpythonShippedFloatText_valueText
  rfc_zero := cpythonShippedFloatText_rfc 0.0 (by decide)
  compact_bool := shippedCompactDumps_bool_true cpythonShippedFloatText

theorem shippedFloatSourceContract_witness :
    ShippedFloatSourceContract shippedFloatSourceFunctions shippedFloatRenderers :=
  ⟨Zjson.Theory.ZigSubset.Encoder.zigRyu64FullBackend,
    Zjson.Theory.ZigSubset.Encoder.leanFloatOps,
    Or.inl rfl,
    rfl,
    rfl,
    Zjson.Theory.ZigSubset.Encoder.zigFloatRendererSourceContract_proved
      Zjson.Theory.ZigSubset.Encoder.zigRyu64FullBackend (Or.inl rfl)
      ⟨Zjson.Theory.ZigSubset.Encoder.zigCompilerLoweringAssumption_mem,
        Zjson.Theory.ZigSubset.Encoder.zigF64OperationLowering_lean⟩⟩

theorem shippedEncoderRefinement_witness :
    ShippedEncoderRefinement shippedCompactDumps
      shippedFloatSourceFunctions shippedFloatRenderers :=
  { implementation := shippedDumpsModelImplementation
    source_contract := shippedFloatSourceContract_witness }

/-! ## Closed shipped refinement carriers and interface -/

/-- The no-premise direct shipped-refinement carrier bundle: the direct shipped
source-semantics carriers (P5/P7/P25 parser, P6 materialize frame, M7
memory/CPython bridge, builder/input) plus the E5 encoder carrier and proved
float source contract.  No Z0 `Program`/`RefinesSource` premise, no open wall
predicate and no open carrier equivalence is assumed. -/
structure ShippedRefinementCarriers : Prop where
  source : ShippedSourceCarriers
  encoder : ShippedEncoderRefinement shippedCompactDumps
    shippedFloatSourceFunctions shippedFloatRenderers
  encoder_carrier : ShippedEncoderCarrier

/-- The full closed shipped-refinement interface: the wall package, external
X3-X5 trust record and the direct shipped carriers.  It is a bundle of
kernel-checked facts, not an open assumption over a Z0 program. -/
structure ShippedRefinementInterface : Prop where
  wall_package : CurrentWallPackage
  external_x3_x5 : ExternalX3X5Package
  source : ShippedSourceCarriers
  encoder : ShippedEncoderRefinement shippedCompactDumps
    shippedFloatSourceFunctions shippedFloatRenderers
  encoder_carrier : ShippedEncoderCarrier

theorem shippedRefinementCarriers_holds : ShippedRefinementCarriers where
  source := shippedSourceCarriers_holds
  encoder := shippedEncoderRefinement_witness
  encoder_carrier := shippedEncoderCarrier_holds

/-- Closed non-hypothetical shipped-refinement interface witness. -/
theorem shippedRefinementInterface_witness : ShippedRefinementInterface where
  wall_package := currentWallPackage
  external_x3_x5 := externalX3X5Package
  source := shippedSourceCarriers_holds
  encoder := shippedEncoderRefinement_witness
  encoder_carrier := shippedEncoderCarrier_holds

/-- Closed non-hypothetical carrier bundle witness. -/
theorem shippedRefinementCarriers_witness : ShippedRefinementCarriers :=
  shippedRefinementCarriers_holds

theorem ShippedRefinementInterface.toCarriers
    (h : ShippedRefinementInterface) : ShippedRefinementCarriers :=
  ⟨h.source, h.encoder, h.encoder_carrier⟩

theorem ShippedRefinementCarriers.toInterface
    (h : ShippedRefinementCarriers) : ShippedRefinementInterface :=
  { wall_package := currentWallPackage
    external_x3_x5 := externalX3X5Package
    source := h.source
    encoder := h.encoder
    encoder_carrier := h.encoder_carrier }

theorem shippedRefinementInterface_iff_carriers :
    ShippedRefinementInterface ↔ ShippedRefinementCarriers :=
  ⟨ShippedRefinementInterface.toCarriers,
   ShippedRefinementCarriers.toInterface⟩

/-! ## Correctness, source agreement and materialize consequences -/

theorem ShippedRefinementInterface.loads_dumps_value
    (h : ShippedRefinementInterface)
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value}
    (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    shippedModelLoads (Zjson.Python.Dumps.encodeShipped v) = .ok v :=
  endToEnd_loads_dumps_value hc hdepth

theorem ShippedRefinementInterface.loads_dumps_roundtrip
    (h : ShippedRefinementInterface)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : shippedCompactDumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zjson.ParserProof.ModelFused.maxDepth) :
    shippedModelLoads bs = .ok (pyValueValue ft pv) ∧
      bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  endToEnd_loads_dumps_roundtrip hr bs hok hdepth

theorem ShippedRefinementInterface.dumps_loads_canonical
    (h : ShippedRefinementInterface)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : shippedCompactDumps ft pv = .ok bs)
    (hload : Zjson.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zjson.Python.Dumps.canonicalShipped b :=
  endToEnd_dumps_loads_canonical hr bs b hok hload

theorem ShippedRefinementInterface.source_parser_entry_agreement_total
    (h : ShippedRefinementInterface) (bs : Bytes) (hnoBOM : ¬ HasBOMB bs) :
    (∀ t, shippedParserSourceRun bs = .ok t →
      ∃ p : Zjson.ParserProof.ModelFused.Parsed 0,
        Zjson.ParserProof.ModelFused.entry bs = .ok p.value ∧
          ∃ slot : Option ObjId,
            ParserRootSlot t.snk slot ∧
            (ParserValueDenotes sampleSingletons t.mem t.snk slot p.value ∨
              ParserNullPlaceholder t.snk slot)) ∧
    (∀ t, shippedParserSourceRun bs = .error t .refused →
      (Zjson.ParserProof.ModelFused.strictUtf8 bs = true ∧
        ∃ out, Zjson.ParserProof.ModelFused.entry bs = out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))) ∨
      (Zjson.ParserProof.ModelFused.strictUtf8 bs = false ∧
        Zjson.ParserProof.ModelFused.entry bs = .invalid ⟨.badUtf8, bs.length⟩)) ∧
    (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t) :=
  h.source.parser.entry_agreement_total bs hnoBOM

theorem ShippedRefinementInterface.source_tiny_accept_agreement
    (h : ShippedRefinementInterface)
    (bs : List UInt8) (v : Value)
    (hacc : Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  h.source.parser.tiny_accept_agreement bs v hacc

theorem ShippedRefinementInterface.source_materialize_frame
    (h : ShippedRefinementInterface)
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp) :
    Zjson.ParserProof.FusedRefinement.TinyCallCellFrame
        Zjson.ParserProof.FusedRefinement.shippedTinyOps ∧
      MaterializeTransitionAdmissible
        (fun m span res m' =>
          Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u m span =
            (res, m')) ∧
      ParserAdmissible
        (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) :=
  ⟨h.source.materialize.tiny_cell_frame,
    h.source.materialize.witness_materialize_transition u,
    h.source.materialize.witness_parser_admissible u⟩

theorem ShippedRefinementInterface.memory_bridge_components
    (h : ShippedRefinementInterface) :
    MemoryBridgeComponentCertificates :=
  h.source.memory.component_certificates

theorem ShippedRefinementInterface.materialize_boundary_fault_free
    (h : ShippedRefinementInterface)
    (kindOf : Zjson.CPython.ObjId → InputKind)
    (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary (imageOpsWith kindOf descOf)
          (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) empty m o =
        some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c →
        m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        m'.cells empty.prov.id = some c) ∧
      (∀ c : Cell, m.cells o.prov.id = some c → c.owner ≠ .zig →
        ∃ f : Fault, m'.free? o = .error f) ∧
      (∃ f : Fault, m'.free? empty = .error f) ∧
      (view = none ∨ ∃ v : DocView, view = some v ∧
        ∀ i, i < v.span.len → v.span.ptr.Readable m' i) :=
  (h.source.memory.shipped_memory_carrier kindOf descOf u)
    |>.loads_boundary_fault_free hwf hempty hinput hdist

/-- The tiny-materialize ABI match and guarded call contract for the shipped
tiny builder (`shippedTinyOps`), from its P6/M7 admissibility carrier. -/
theorem ShippedRefinementInterface.tiny_materialize_contract
    (h : ShippedRefinementInterface)
    (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    tinyMaterializeAbiMatch ∧
    tinyDocumentBytes = 64 ∧
    materializeInnerTinyCall shippedTinyOps m doc n =
      shippedTinyOps.call m doc n ∧
    (shippedTinyOps.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (shippedTinyOps.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v : Ptr, (shippedTinyOps.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (shippedTinyOps.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) :=
  Zjson.MemoryBridge.zigolean_tiny_materialize_contract shippedTinyOps
    h.source.materialize.tiny_admissible m doc n hwf hread hnpos hnle

/-- Carrier-only bundle: direct source carriers and E5 encoder carrier with no
wall-package or external-trust premise. -/
theorem shippedRefinementCarriers_conditional
    (h : ShippedRefinementCarriers) :
    ShippedSourceCarriers ∧
      ShippedEncoderRefinement shippedCompactDumps
        shippedFloatSourceFunctions shippedFloatRenderers ∧
      ShippedEncoderCarrier :=
  ⟨h.source, h.encoder, h.encoder_carrier⟩

/-- Top-level tiny-materialize contract for the shipped tiny builder. -/
theorem shipped_tiny_materialize_contract
    (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    tinyMaterializeAbiMatch ∧
    tinyDocumentBytes = 64 ∧
    materializeInnerTinyCall shippedTinyOps m doc n =
      shippedTinyOps.call m doc n ∧
    (shippedTinyOps.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (shippedTinyOps.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v : Ptr, (shippedTinyOps.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (shippedTinyOps.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) :=
  shippedRefinementInterface_witness.tiny_materialize_contract
    m doc n hwf hread hnpos hnle

/-- The exact source-boundary result on the closed interface: zero Z0
`Program`/`RefinesSource` claims and zero open Z4 source-carrier obligations. -/
theorem shippedRefinement_source_boundary :
    sourceBoundaryCounts.z0ProgramClaims = 0 ∧
    sourceBoundaryCounts.refinesSourceClaims = 0 ∧
    sourceBoundaryCounts.sourceParserCarriers = 1 ∧
    sourceBoundaryCounts.tinyAcceptAgreements = 1 ∧
    sourceBoundaryCounts.materializeFrames = 1 ∧
    sourceBoundaryCounts.memoryBridgeComponents = 1 ∧
    sourceBoundaryCounts.encoderCarriers = 1 ∧
    sourceBoundaryCounts.openSourceCarrierObligations = 0 :=
  sourceBoundaryCounts_result

/-! ## Axiom census -/

#print axioms currentWallPackage
#print axioms currentWallPackage_counts
#print axioms raw_c3_residual_empty
#print axioms externalX3X5Package
#print axioms externalX3X5_x3_x4_x5
#print axioms ShippedFloatSourceContract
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

end Zjson.Integration
