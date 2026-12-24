/-
# Conditional shipped parser/encoder refinement and materialize instantiation

This module packages the current remaining wall manifests and the interfaces
that a complete shipped parser/encoder refinement must supply.  It does not
close, remove, weaken or re-count any wall row: the exact current manifests are
imported and restated unchanged (the builder/input row is closed by
`BuilderSourceWalls/TinyRunClosure.lean` and absent from the manifest):

* parser source walls: 0 rows (`parserSourceWalls = []`, `SourceParser.lean`;
  the eight retired symbols and closure modules are recorded by
  `retiredParserSourceSymbols`);
* Z0 feature/source walls: 0 rows (`wallRows = []`, `SourceClosure/Walls.lean`;
  the three retired rows are discharged at the named X3 boundary in
  `FloatExternalDischarges.lean`);
* builder/input walls: 0 rows (`builderInputWalls = []`; the former
  `zigolean_tiny_materialize` row is closed by
  `BuilderSourceWalls/TinyRunClosure.lean` and recorded in
  `closedBuilderTinyMaterializeWalls`);
* encoder source walls: 0 rows (`r8Walls = []`, the float-format wall being
  discharged by the encoder float proofs);
* float-realization gaps: 0 rows (`floatRealizationGaps = []`);
* raw-payload/C3 walls: 0 rows (`rawPayloadResidualWalls = []`).

`CurrentWallPackage` records this exact shape: every wall manifest is empty
(0 rows).  The conditional interfaces below then separate the six wall groups:

* `ShippedSourceClosure` carries the completion-indexed source refinement
  `RefinesSource p oracle model` (the parser source-closure target) together
  with the proved Z0 gap/obstacle censuses (`Z0GapCoverage`,
  `ReductionCoverage`); these censuses are separate from the now-empty
  `wallRows` manifest, whose exact count is recorded in `CurrentWallPackage`;
* `ShippedMaterializeInstantiation` carries the input boundary and the named
  M1 materialize transition frame obligation (hence `ParserAdmissible`);
* `ShippedBuilderInputRefinement` tracks the builder/input refinement components:
  the supplied admissible `KeyCache` layout prerequisite and the closed
  tiny-builder interface (`TinyMaterializeOps.Admissible`, whose complete source
  semantics and row closure are recorded by
  `BuilderSourceWalls/TinyRunClosure.lean` and
  `closedBuilderTinyMaterializeWalls`);
* `ShippedEncoderRefinement` carries the compact-dumps value-carrier interface
  `DumpsModelImplementation` and the proved `FloatRendererSourceContract` over
  a concrete `zigFloatSourceFunctions t ops` source and `floatRenderersOf`
  renderer record (explicitly recorded by `ShippedFloatSourceContract`); the
  gap manifests `r8Walls` and `floatRealizationGaps` are empty (0 rows each).
  The former `FloatRendererWall` is refuted for the shipped Lean float source
  (`not_floatRendererWall_shipped`), and the corrected source contract is
  proved by `zigFloatRendererSourceContract_proved`.  Linking the CPython
  `FloatText` renderer to a concrete renderer record is the separate CPython
  Options-lane closure.

`ShippedRefinementInterface` combines these with `CurrentWallPackage` and the
external X3-X5 trust record `ExternalX3X5Package`.  The conditional theorems
below derive the shipped `loads_dumps` / `dumps_loads` consequences, the source
document/memory-safety consequences, the materialize adapter closure, the tiny
materialize call contract and the fused `loads` boundary fault-freedom.

Non-vacuity witnesses instantiate the completion-indexed source refinement
(`w_refinesSource_completion`), the materialize transition and frame
(`allocParser`), the fallback tiny builder
(`witness_fallbackTinyOps_admissible`), the supplied KeyCache layout
(`keyCacheLayoutLP64_Admissible`), the compact-dumps carrier, and the proved
encoder float source contract for
`zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps` and its
`floatRenderersOf` renderer record (`zigFloatRendererSourceContract_proved`).
`shippedRefinementInterface_witness` is therefore non-hypothetical for the
encoder float source contract; its parser, materializer, input-boundary and
compact-dumps carrier remain the toy/pure-model witnesses, not the shipped
Zig/CPython implementations.  `ShippedRefinementCarriers` is the equivalent
carrier-only core (`shippedRefinementInterface_iff_carriers`): the closed wall
package and external trust record are kernel-checked theorems, not premises of
the carrier-level end-to-end consequences (`ShippedRefinementCarriers.*`).

Lane note: the parser/memory integration lane imports `Zjson.CPython.Contract`
(through the CPython API lane), while `Zjson.CPython.ShippedEncoderClosure`
imports `Zjson.CPython.Options`; both lanes define a distinct `CallResult`
inductive and cannot be imported together.  This module stays in the parser
lane, so it exposes the shipped encoder refinement through
`DumpsModelImplementation`, the `Encoder` theory contracts, and the exact
`RefinementWalls` / `EncoderFloatBoundary` / `EncoderFloatRealization`
manifests.  The CPython Options-lane capstone remains
`Zjson.Integration.EncoderClosure`.
-/
import Zjson.Integration.EndToEnd
import Zjson.ParserProof.FusedRefinement.Completion
import Zjson.ParserProof.FusedRefinement.ParserEntryClosures
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.ParserFrame
import Zjson.MemoryBridge.ShippedFaultFreedom
import Zjson.MemoryBridge.KeyCacheLayout
import Zjson.CPython.PyJsonChecks
import Zjson.Theory.ZigSubset.Encoder.Obligations
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSourceContract

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.ParserProof.ModelFused
open Zjson.ParserProof.FusedRefinement
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.SourceClosure

abbrev ZSpan := Zjson.MemoryBridge.Span
abbrev ZParseResult := Zjson.MemoryBridge.ParseResult

/-! ## Exact current remaining wall package -/

/-- The exact current remaining wall manifest shape, including the now-empty
parser and Z0 source manifests (0 rows each; the eight parser rows and three Z0
rows are retired with closure/discharge theorems in their source-wall modules),
0 builder/input rows (the `zigolean_tiny_materialize` row is closed by
`BuilderSourceWalls/TinyRunClosure.lean` and recorded in
`closedBuilderTinyMaterializeWalls`), 0 encoder rows, 0 float-realization
gaps, 13 wall-line coordinates and an empty raw-payload/C3 residual list.
Every field is the kernel-checked
manifest fact. -/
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

/-- The external X3-X5 trust record: the five named systems (Zig compiler/LLVM,
CPython interpreter, platform allocator/libc, machine ABI, stock transcription)
and the CPython open/refuted boundary entries.  This is the repository's
existing trust list, not a theorem about any external system. -/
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

/-! ## Parser, builder/input and materialize interfaces -/

/-- The parser/Z0 source-closure interface: a completion-indexed source
refinement for a Z0 program, oracle and fused source model, together with the
proved Z0 gap/obstacle coverage censuses.  The completion-indexed refinement is
the parser source-closure target; the now-empty `wallRows` manifest is
separately recorded in `CurrentWallPackage`, while the Z0 gap and
reduction-obstacle censuses cover the Z0 feature forms. -/
structure ShippedSourceClosure
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : FusedSourceModel) : Prop where
  parser_refines : RefinesSource p oracle model
  z0_gaps : Z0GapCoverage
  z0_reductions : ReductionCoverage

/-- The builder/input refinement components: a supplied admissible `KeyCache`
layout fact (the compiler-layout/pointer-field prerequisite) and the closed
tiny-builder interface `TinyMaterializeOps.Admissible` for
`zigolean_tiny_materialize` after `BuilderSourceWalls/TinyRunClosure.lean`
(empty builder/input manifest). -/
structure ShippedBuilderInputRefinement
    (layout : KeyCacheLayout)
    (tiny : TinyMaterializeOps) : Prop where
  key_cache_layout : KeyCacheLayout.Admissible layout
  tiny_materialize : TinyMaterializeOps.Admissible tiny

/-- The materialize transition interface for the shipped loads boundary: the
input boundary is admissible and every parser transition satisfies the named
M1 materialize frame obligation. -/
structure ShippedMaterializeInstantiation
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem) : Prop where
  input_boundary : InputOps.Admissible ops
  materialize_transition :
    MaterializeTransitionAdmissible
      (fun m span res m' => run m span = (res, m'))

theorem ShippedMaterializeInstantiation.parser_frame
    {ops : InputOps} {run : Mem → ZSpan → ZParseResult × Mem}
    (h : ShippedMaterializeInstantiation ops run) :
    ParserAdmissible run :=
  parserAdmissible_of_materializeTransition h.materialize_transition

theorem ShippedMaterializeInstantiation.boundary_contract
    {ops : InputOps} {run : Mem → ZSpan → ZParseResult × Mem}
    (h : ShippedMaterializeInstantiation ops run) :
    LoadsBoundaryContract ops run :=
  ⟨h.input_boundary, h.parser_frame⟩

/-- The parser package used by the integration layer: source refinement, the
value-carrier implementation agreement (`LoadsModelImplementation`), the
materialize transition instantiation, and the builder/input wall-closure
package (empty builder/input manifest after
`BuilderSourceWalls/TinyRunClosure.lean`, with its supplied `KeyCache` layout
prerequisite). -/
structure ShippedParserRefinement
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout)
    (tiny : TinyMaterializeOps) : Prop where
  source : ShippedSourceClosure p oracle model
  loads_model : LoadsModelImplementation loads
  materialize : ShippedMaterializeInstantiation ops run
  builder : ShippedBuilderInputRefinement layout tiny

theorem ShippedParserRefinement.toShippedLoadsRefinement
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    (h : ShippedParserRefinement p oracle model loads ops run layout tiny) :
    ShippedLoadsRefinement p oracle model ops run :=
  ⟨h.source.parser_refines, h.materialize.input_boundary,
    h.materialize.parser_frame⟩

/-! ## Encoder refinement interface -/

/-- Explicit source identity for the proved float renderer contract: `src` and
`renderers` are the concrete `zigFloatSourceFunctions backend ops` and
`floatRenderersOf` bundle over a pinned Ryu backend and primitive record, and
that concrete bundle satisfies `FloatRendererSourceContract`.  This replaces
the refuted `FloatRendererWall` hypothesis while keeping the exported
`ShippedEncoderRefinement` parameters unchanged. -/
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

/-- The shipped encoder refinement interface: the compact-dumps value carrier
agrees with the pure encoder (`DumpsModelImplementation`) and the shipped float
source bundle satisfies the proved corrected `FloatRendererSourceContract`
(with explicit source identity in `ShippedFloatSourceContract`).  The encoder
and float gap manifests are empty (0 rows each).  The carrier and float source
contract are independent obligations: the CPython Options lane links the
`FloatText` carrier to a concrete renderer record, while this interface records
the carrier and the proved source contract separately. -/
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

/-! ## Combined conditional interface -/

/-- The full conditional shipped-refinement interface.  It records the exact
unchanged current wall package, the external X3-X5 trust record, the parser /
builder / materialize interfaces, and the encoder interface. -/
structure ShippedRefinementInterface
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout)
    (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  wall_package : CurrentWallPackage
  external_x3_x5 : ExternalX3X5Package
  parser : ShippedParserRefinement p oracle model loads ops run layout tiny
  encoder : ShippedEncoderRefinement dumps src renderers

/-- The shipped-refinement carrier obligations without the closed wall package
and external trust record: only the parser/builder/materializer and encoder
realization interfaces remain.  The wall manifests are already kernel-checked
(`currentWallPackage`) and the trust record is `externalX3X5Package`, so this
is the equivalent core of `ShippedRefinementInterface` with no remaining-wall
predicate as a premise. -/
structure ShippedRefinementCarriers
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout)
    (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  parser : ShippedParserRefinement p oracle model loads ops run layout tiny
  encoder : ShippedEncoderRefinement dumps src renderers

section ConditionalConsequences

variable {p : Zjson.Theory.ZigSubset.Program}
  {oracle : Zjson.Theory.ZigSubset.ExternOracle}
  {model : FusedSourceModel}
  {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
  {ops : InputOps}
  {run : Mem → ZSpan → ZParseResult × Mem}
  {layout : KeyCacheLayout}
  {tiny : TinyMaterializeOps}
  {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
    Except Zjson.Python.Dumps.DumpsError Bytes}
  {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
  {renderers : Zjson.Python.Dumps.FloatRenderers}

theorem ShippedRefinementInterface.boundary_contract
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers) :
    LoadsBoundaryContract ops run :=
  h.parser.materialize.boundary_contract

theorem ShippedRefinementInterface.loads_dumps_value
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value}
    (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    loads (Zjson.Python.Dumps.encodeShipped v) = .ok v :=
  implemented_loads_dumps_value h.parser.loads_model hc hdepth

theorem ShippedRefinementInterface.loads_dumps_roundtrip
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    loads bs = .ok (pyValueValue ft pv) ∧
      bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  implemented_loads_dumps_roundtrip h.parser.loads_model
    h.encoder.implementation ft pv hr bs hok hdepth

theorem ShippedRefinementInterface.dumps_loads_canonical
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hload : Zjson.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zjson.Python.Dumps.canonicalShipped b :=
  implemented_dumps_loads_canonical h.encoder.implementation
    ft pv hr bs b hok hload

theorem ShippedRefinementInterface.source_document_agreement
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation} {out : Zjson.ParserProof.ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    out = Zjson.ParserProof.ModelFused.entry bs :=
  Zjson.ParserProof.FusedRefinement.refines_entry_agreement
    h.parser.source.parser_refines hadm hdone hout

theorem ShippedRefinementInterface.source_memory_safety
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs) :
    MemorySafety model.boundary d m obs.finalMem bs obs.events
      obs.verdict.kind obs.initialError obs.finalError :=
  Zjson.ParserProof.FusedRefinement.refines_memory_safety
    h.parser.source.parser_refines hadm hdone

theorem ShippedRefinementInterface.materialize_boundary_fault_free
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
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
  Zjson.MemoryBridge.fusedBoundary_fault_free
    h.parser.materialize.input_boundary
    h.parser.materialize.parser_frame hwf hempty hinput hdist

theorem shippedRefinement_conditional
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers) :
    CurrentWallPackage ∧ ExternalX3X5Package ∧
      ShippedLoadsRefinement p oracle model ops run ∧
      ShippedEncoderRefinement dumps src renderers ∧
      MaterializeTransitionAdmissible
        (fun m span res m' => run m span = (res, m')) ∧
      TinyMaterializeOps.Admissible tiny :=
  ⟨h.wall_package, h.external_x3_x5,
   h.parser.toShippedLoadsRefinement, h.encoder,
   h.parser.materialize.materialize_transition,
   h.parser.builder.tiny_materialize⟩

/-! ## Carrier-only interface and consequences (no remaining-wall predicate) -/

/-- The full interface is equivalent to the carrier-only core because both the
wall package and the external trust record are kernel-checked theorems. -/
theorem ShippedRefinementInterface.toCarriers
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers) :
    ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers :=
  ⟨h.parser, h.encoder⟩

/-- The carrier-only core reconstructs the full interface using the proved
`currentWallPackage` and `externalX3X5Package`. -/
theorem ShippedRefinementCarriers.toInterface
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers) :
    ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers :=
  { wall_package := currentWallPackage
    external_x3_x5 := externalX3X5Package
    parser := h.parser
    encoder := h.encoder }

theorem shippedRefinementInterface_iff_carriers :
    ShippedRefinementInterface p oracle model loads ops run layout tiny
        dumps src renderers ↔
      ShippedRefinementCarriers p oracle model loads ops run layout tiny
        dumps src renderers :=
  ⟨ShippedRefinementInterface.toCarriers,
   ShippedRefinementCarriers.toInterface⟩

theorem ShippedRefinementCarriers.boundary_contract
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers) :
    LoadsBoundaryContract ops run :=
  h.parser.materialize.boundary_contract

theorem ShippedRefinementCarriers.loads_dumps_value
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value}
    (hc : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    loads (Zjson.Python.Dumps.encodeShipped v) = .ok v :=
  implemented_loads_dumps_value h.parser.loads_model hc hdepth

theorem ShippedRefinementCarriers.loads_dumps_roundtrip
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zjson.ParserProof.ModelFused.maxDepth) :
    loads bs = .ok (pyValueValue ft pv) ∧
      bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  implemented_loads_dumps_roundtrip h.parser.loads_model
    h.encoder.implementation ft pv hr bs hok hdepth

theorem ShippedRefinementCarriers.dumps_loads_canonical
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : dumps ft pv = .ok bs)
    (hload : Zjson.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zjson.Python.Dumps.canonicalShipped b :=
  implemented_dumps_loads_canonical h.encoder.implementation
    ft pv hr bs b hok hload

theorem ShippedRefinementCarriers.source_document_agreement
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    {out : Zjson.ParserProof.ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    out = Zjson.ParserProof.ModelFused.entry bs :=
  Zjson.ParserProof.FusedRefinement.refines_entry_agreement
    h.parser.source.parser_refines hadm hdone hout

theorem ShippedRefinementCarriers.source_memory_safety
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat} {args : List Val}
    {r : RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs) :
    MemorySafety model.boundary d m obs.finalMem bs obs.events
      obs.verdict.kind obs.initialError obs.finalError :=
  Zjson.ParserProof.FusedRefinement.refines_memory_safety
    h.parser.source.parser_refines hadm hdone

theorem ShippedRefinementCarriers.materialize_boundary_fault_free
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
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
  Zjson.MemoryBridge.fusedBoundary_fault_free
    h.parser.materialize.input_boundary
    h.parser.materialize.parser_frame hwf hempty hinput hdist

theorem ShippedRefinementCarriers.tiny_materialize_contract
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    tinyMaterializeAbiMatch ∧
    tinyDocumentBytes = 64 ∧
    materializeInnerTinyCall tiny m doc n = tiny.call m doc n ∧
    (tiny.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (tiny.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v : Ptr, (tiny.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (tiny.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) :=
  Zjson.MemoryBridge.zigolean_tiny_materialize_contract tiny
    h.parser.builder.tiny_materialize m doc n hwf hread hnpos hnle

/-- Carrier-only conditional bundle: the parser/builder/materializer and
encoder obligations with no wall package or external trust premise. -/
theorem shippedRefinementCarriers_conditional
    (h : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers) :
    ShippedLoadsRefinement p oracle model ops run ∧
      ShippedEncoderRefinement dumps src renderers ∧
      MaterializeTransitionAdmissible
        (fun m span res m' => run m span = (res, m')) ∧
      TinyMaterializeOps.Admissible tiny :=
  ⟨h.parser.toShippedLoadsRefinement, h.encoder,
   h.parser.materialize.materialize_transition,
   h.parser.builder.tiny_materialize⟩

/-! ## Materialize adapter and tiny-materialize instantiation -/

/-- The closed fused `materialize` wrapper (the adapter around the still-walled
`materializeInner` callee) is source-encoded, WF, C-ABI and export-declared. -/
theorem shipped_materialize_wrapper_wf_and_abi :
    Zjson.Theory.ZigSubset.SourceClosure.materializeProgram.wf = true ∧
    Zjson.Theory.ZigSubset.SourceClosure.materializeExportProgram.wf = true ∧
    Zjson.Theory.ZigSubset.SourceClosure.materializeFunc.callconv = .c ∧
    Zjson.Theory.ZigSubset.SourceClosure.materializeExportProgram.export?
        "zigolean_fused_materialize" =
      some Zjson.Theory.ZigSubset.SourceClosure.materializeExportDecl ∧
    Zjson.Theory.ZigSubset.ExportDecl.wf
        Zjson.Theory.ZigSubset.SourceClosure.materializeExportProgram
        Zjson.Theory.ZigSubset.SourceClosure.materializeExportDecl = true := by
  rcases materialize_source_closure with
    ⟨h1, h2, h3, _h4, h5, h6, _h7, _h8, _h9⟩
  exact ⟨h1, h2, h3, h5, h6⟩

/-- The success branch of the closed `materialize` adapter wrapper. -/
theorem shipped_materialize_wrapper_success
    (o : Zjson.Theory.ZigSubset.ExternOracle)
    (docVal nVal outVal payload : Zjson.Theory.ZigSubset.Val)
    (st : Zjson.Theory.ZigSubset.State) (h' : Zjson.Semantics.Model.Heap)
    (hpayload : payload.hasTy
        Zjson.Theory.ZigSubset.SourceClosure.materializeRetTy = true)
    (hcall : o.call 1000 [docVal, nVal, outVal] st.heap =
      some (.ok (.ok
          Zjson.Theory.ZigSubset.SourceClosure.materializeInnerRetTy
          payload, h'))) :
    Zjson.Theory.ZigSubset.call
        Zjson.Theory.ZigSubset.SourceClosure.materializeProgram o 100 0
        [docVal, nVal, outVal] st =
      .ok payload { st with heap := h' } :=
  materialize_program_success o docVal nVal outVal payload st h' hpayload hcall

/-- The fused `materialize` adapter has concrete non-vacuity witnesses for its
direct success outcome, all three error codes and exported-symbol dispatch. -/
theorem shipped_materialize_wrapper_witnesses :
    Zjson.Theory.ZigSubset.call materializeProgram materializeSuccessOracle 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 0) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 102 0 0 } ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 1) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 100 0 0 } ∧
    Zjson.Theory.ZigSubset.call materializeProgram (materializeErrorOracle 2) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 101 0 0 } ∧
    Zjson.Theory.ZigSubset.runExportFrom materializeExportProgram
        materializeSuccessOracle 100 "zigolean_fused_materialize"
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState := by
  rcases materialize_source_witnesses with
    ⟨hs, he0, he1, he2, hexs, _hex0⟩
  exact ⟨hs, he0, he1, he2, hexs⟩

/-- The tiny-materialize ABI match and guarded call contract, using the
tiny-builder interface (`TinyMaterializeOps.Admissible`); the `KeyCache` row
is the separate layout component of `ShippedBuilderInputRefinement`. -/
theorem shipped_tiny_materialize_contract
    (h : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    tinyMaterializeAbiMatch ∧
    tinyDocumentBytes = 64 ∧
    materializeInnerTinyCall tiny m doc n = tiny.call m doc n ∧
    (tiny.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (tiny.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v : Ptr, (tiny.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (tiny.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) :=
  Zjson.MemoryBridge.zigolean_tiny_materialize_contract tiny
    h.parser.builder.tiny_materialize m doc n hwf hread hnpos hnle

end ConditionalConsequences

/-- The `zigolean_fused_materialize` call-site contract: ABI match, zeroed
outcome and the materialize memory/ownership contract on a readable span. -/
theorem shipped_materialize_call_contract
    {fo : FusedLoadsOps} {input empty : Ptr}
    (hfo : fo.Admissible input empty)
    {m : Mem} (hwf : m.WF) {view : DocView}
    (hspan : ∀ i, i < view.span.len → view.span.ptr.Readable m i) :
    fusedMaterializeAbiMatch ∧
    SinkOutcome.zero = ⟨0, 0, 0⟩ ∧
    (∀ out0, out0 = SinkOutcome.zero →
      MaterializeContract input empty m
        (fo.materialize m view.span.ptr view.span.len out0)) :=
  Zjson.MemoryBridge.zigolean_fused_materialize_contract hfo hwf hspan

/-- The shipped `fusedLoads` materialize path preserves the input and static
empty cells, keeps well-formedness, and returns a live value distinct from
both on success. -/
theorem shipped_fusedLoads_boundary_contract
    {fo : FusedLoadsOps} {empty o : Ptr} {m : Mem}
    (hfo : fo.Admissible o empty)
    (hwf : m.WF) (hempty : StaticEmpty m empty)
    (hinput : InputLive m o) (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res : FusedLoadsResult,
      fusedLoadsDenotes fo empty m o = some res ∧
      res.mem.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c →
        res.mem.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        res.mem.cells empty.prov.id = some c) ∧
      (∀ v : Ptr, res.value = some v →
        v.prov.id ≠ o.prov.id ∧ v.prov.id ≠ empty.prov.id ∧
          ∃ c : Cell, res.mem.cells v.prov.id = some c ∧
            c.gen = v.prov.gen) ∧
      (res.failure = none ∨
        ∃ out : SinkOutcome,
          res.failure = some (raiseFusedFailureAction out)) ∧
      (∀ (view : DocView) (m1 : Mem),
        docView fo.input empty m o = .ok view m1 →
        docViewDeinit fo.input view (fusedLoadsBody fo view m1).mem =
          some res.mem) := by
  obtain ⟨res, hres, hwf', hpresO, hpresE, hval, hfail, hrel⟩ :=
    Zjson.MemoryBridge.fusedLoads_contract hfo hwf hempty hinput hdist
  exact ⟨res, hres, hwf', hpresO, hpresE, hval, hfail, hrel⟩

/-! ## Proved encoder fragments and refined float-realization consequences -/

/-- Encoder fragments proved without importing the CPython Options lane: the
source option-bit reader and the cycle/depth guard push contract. -/
theorem shippedEncoder_proved_components :
    (∀ bits : Nat,
      (Zjson.Theory.ZigSubset.Encoder.SourceOptions.fromBits bits).toModel =
        Zjson.Python.Dumps.Options.ofBits bits) ∧
    Zjson.Theory.ZigSubset.Encoder.GuardPushContract :=
  ⟨Zjson.Theory.ZigSubset.Encoder.sourceOptions_fromBits_refines,
   Zjson.Theory.ZigSubset.Encoder.guardPush_contract⟩

/-- The refined float-realization wall transports its named residual facts to
the proved scientific, rounding and short-form conclusions. -/
theorem shippedEncoder_refined_float_wall_consequences
    {t : Zjson.Theory.ZigSubset.Encoder.ZigRyu64Backend}
    {ops' : Zjson.Theory.ZigSubset.Encoder.FloatPrimitiveOps}
    {r : Zjson.Python.Dumps.FloatRenderers}
    (h : Zjson.Theory.ZigSubset.Encoder.ZigFloatRealizationWall t ops' r) :
    (∀ f : Float, Float.isFinite f = true →
      Zjson.Theory.ZigSubset.Encoder.ScientificRenderSpec
        (Zjson.Theory.ZigSubset.Encoder.zigRenderScientific t f) f) ∧
    Zjson.Theory.ZigSubset.Encoder.RoundToIntegerRealization
      (Zjson.Theory.ZigSubset.Encoder.zigRoundToIntegerFromOps ops') ∧
    Zjson.Theory.ZigSubset.Encoder.ShortFormObservationRealization
      (Zjson.Theory.ZigSubset.Encoder.zigShortFormBytes ops') :=
  ⟨fun f hf =>
      Zjson.Theory.ZigSubset.Encoder.zigFloatRealization_scientific_spec h hf,
   Zjson.Theory.ZigSubset.Encoder.zigFloatRealization_roundToInteger h,
   Zjson.Theory.ZigSubset.Encoder.zigFloatRealization_shortForm_observation h⟩

/-! ## Non-vacuity witnesses -/

theorem allocParser_materializeTransition :
    MaterializeTransitionAdmissible
      (fun m span res m' => allocParser m span = (res, m')) := by
  intro m span res m' hstep hwf hread
  simp only [allocParser, Prod.mk.injEq] at hstep
  obtain ⟨_, hm'⟩ := hstep
  subst m'
  have h := allocSteps_wf_and_preserves hwf [(1, .cpython)]
  simpa [allocSteps] using h

theorem shippedMaterializeInstantiation_witness :
    ShippedMaterializeInstantiation (sampleOps .unicode) allocParser :=
  ⟨Zjson.MemoryBridge.sampleOps_admissible .unicode,
   allocParser_materializeTransition⟩

/-- The concrete payload-image input boundary with any kind classifier is
admissible and carries the allocation-only parser frame. -/
theorem shippedMaterializeInstantiation_imageWitness
    (kindOf : Zjson.CPython.ObjId → Zjson.MemoryBridge.InputKind) :
    ShippedMaterializeInstantiation (Zjson.MemoryBridge.imageOps kindOf)
      allocParser :=
  ⟨(Zjson.MemoryBridge.imageOps_c3_bridge kindOf).1,
   allocParser_materializeTransition⟩

theorem shippedDumpsModelImplementation_witness :
    DumpsModelImplementation
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv) :=
  ⟨fun _ _ => rfl⟩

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
    ShippedEncoderRefinement
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv)
      shippedFloatSourceFunctions shippedFloatRenderers :=
  { implementation := shippedDumpsModelImplementation_witness
    source_contract := shippedFloatSourceContract_witness }

theorem shippedParserRefinement_witness :
    ShippedParserRefinement
      Zjson.ParserProof.FusedRefinement.completionProgram
      ExternOracle.never
      Zjson.ParserProof.FusedRefinement.completionRefiningModel
      Zjson.ParserProof.ModelFused.entry (sampleOps .unicode) allocParser
      keyCacheLayoutLP64
      Zjson.MemoryBridge.witnessesFallbackTinyOps :=
  { source :=
      { parser_refines := Zjson.ParserProof.FusedRefinement.w_refinesSource_completion
        z0_gaps := Zjson.ParserProof.FusedRefinement.z0GapCoverage_holds
        z0_reductions :=
          Zjson.ParserProof.FusedRefinement.reductionCoverage_holds }
    loads_model := ⟨fun _ => rfl⟩
    materialize := shippedMaterializeInstantiation_witness
    builder :=
      { key_cache_layout := Zjson.MemoryBridge.keyCacheLayoutLP64_Admissible
        tiny_materialize :=
          Zjson.MemoryBridge.witness_fallbackTinyOps_admissible } }

/-- The full interface is non-vacuously inhabited with the proved encoder
float source contract for `shippedFloatSourceFunctions` and
`shippedFloatRenderers`, without a `FloatRendererWall` hypothesis.  The parser,
materializer, input-boundary, tiny-builder and compact-dumps carrier remain the
explicit toy/pure-model witnesses; this demonstrates logical inhabitation and
the proved encoder float source contract, not realization by the shipped Zig /
CPython parser or dumps implementation. -/
theorem shippedRefinementInterface_witness :
    ShippedRefinementInterface
      Zjson.ParserProof.FusedRefinement.completionProgram
      ExternOracle.never
      Zjson.ParserProof.FusedRefinement.completionRefiningModel
      Zjson.ParserProof.ModelFused.entry (sampleOps .unicode) allocParser
      keyCacheLayoutLP64
      Zjson.MemoryBridge.witnessesFallbackTinyOps
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv)
      shippedFloatSourceFunctions shippedFloatRenderers :=
  { wall_package := currentWallPackage
    external_x3_x5 := externalX3X5Package
    parser := shippedParserRefinement_witness
    encoder := shippedEncoderRefinement_witness }

/-- The carrier-only witness: same toy/pure-model parser and encoder carriers,
with no wall-package field. -/
theorem shippedRefinementCarriers_witness :
    ShippedRefinementCarriers
      Zjson.ParserProof.FusedRefinement.completionProgram
      ExternOracle.never
      Zjson.ParserProof.FusedRefinement.completionRefiningModel
      Zjson.ParserProof.ModelFused.entry (sampleOps .unicode) allocParser
      keyCacheLayoutLP64
      Zjson.MemoryBridge.witnessesFallbackTinyOps
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv)
      shippedFloatSourceFunctions shippedFloatRenderers :=
  shippedRefinementInterface_witness.toCarriers

/-! ## Axiom census -/

#print axioms currentWallPackage
#print axioms currentWallPackage_counts
#print axioms raw_c3_residual_empty
#print axioms externalX3X5Package
#print axioms externalX3X5_x3_x4_x5
#print axioms ShippedSourceClosure
#print axioms ShippedBuilderInputRefinement
#print axioms ShippedMaterializeInstantiation
#print axioms ShippedMaterializeInstantiation.parser_frame
#print axioms ShippedMaterializeInstantiation.boundary_contract
#print axioms ShippedParserRefinement
#print axioms ShippedParserRefinement.toShippedLoadsRefinement
#print axioms ShippedEncoderRefinement
#print axioms ShippedEncoderRefinement.float_primitives
#print axioms ShippedEncoderRefinement.float_policies
#print axioms ShippedRefinementInterface
#print axioms ShippedRefinementInterface.boundary_contract
#print axioms ShippedRefinementInterface.loads_dumps_value
#print axioms ShippedRefinementInterface.loads_dumps_roundtrip
#print axioms ShippedRefinementInterface.dumps_loads_canonical
#print axioms ShippedRefinementInterface.source_document_agreement
#print axioms ShippedRefinementInterface.source_memory_safety
#print axioms ShippedRefinementInterface.materialize_boundary_fault_free
#print axioms shippedRefinement_conditional
#print axioms shipped_materialize_wrapper_wf_and_abi
#print axioms shipped_materialize_wrapper_success
#print axioms shipped_materialize_wrapper_witnesses
#print axioms shipped_tiny_materialize_contract
#print axioms shipped_materialize_call_contract
#print axioms shipped_fusedLoads_boundary_contract
#print axioms shippedEncoder_proved_components
#print axioms shippedEncoder_refined_float_wall_consequences
#print axioms allocParser_materializeTransition
#print axioms shippedMaterializeInstantiation_witness
#print axioms ShippedFloatSourceContract
#print axioms shippedFloatSourceFunctions
#print axioms shippedFloatRenderers
#print axioms shippedFloatSourceContract_witness
#print axioms shippedDumpsModelImplementation_witness
#print axioms shippedEncoderRefinement_witness
#print axioms shippedParserRefinement_witness
#print axioms shippedRefinementInterface_witness
#print axioms ShippedRefinementCarriers
#print axioms ShippedRefinementInterface.toCarriers
#print axioms ShippedRefinementCarriers.toInterface
#print axioms shippedRefinementInterface_iff_carriers
#print axioms ShippedRefinementCarriers.boundary_contract
#print axioms ShippedRefinementCarriers.loads_dumps_value
#print axioms ShippedRefinementCarriers.loads_dumps_roundtrip
#print axioms ShippedRefinementCarriers.dumps_loads_canonical
#print axioms ShippedRefinementCarriers.source_document_agreement
#print axioms ShippedRefinementCarriers.source_memory_safety
#print axioms ShippedRefinementCarriers.materialize_boundary_fault_free
#print axioms ShippedRefinementCarriers.tiny_materialize_contract
#print axioms shippedRefinementCarriers_conditional
#print axioms shippedMaterializeInstantiation_imageWitness
#print axioms shippedRefinementCarriers_witness

end Zjson.Integration
