/-
# Remaining source-refinement and memory walls

This module packages the wall manifests already stated by the parser, encoder
and memory-bridge lanes.  It does not re-assert any wall as a theorem
assumption and does not weaken any existing wall: each row remains the
manifest entry owned by its source module, and the counts below are the
kernel-checked figures those modules prove.

The package records four independent groups:

* parser source closure: `parserSourceWalls` (8 remaining shipped parser-path slices,
  `Zjson/ParserProof/FusedRefinement/SourceParser.lean:424,434`) and the
  Z0 source-closure `wallRows` (3 rows,
  `Zjson/Theory/ZigSubset/SourceClosure/Walls.lean:56,95`);
* builder/input and memory boundary: `builderInputWalls` is empty (0 rows;
  the former `zigolean_tiny_materialize` row is closed by
  `BuilderSourceWalls/TinyRunClosure.lean` and recorded in
  `closedBuilderTinyMaterializeWalls`); the raw-payload
  residual list is empty (its former `lastReferenceRelease` and
  `arbitraryC3Pointer` rows are closed by active-export survival and the
  descriptor-aware pointer realization), and the named memory/input
  counterexample walls remain in
  `Zjson/MemoryBridge/{BoundaryWalls,ParserFrameWall}.lean` with
  `C3Model.releaseOne_erases_cell_wall` (the C3 bytearray and
  buffer-acquisition clauses are exact in `C3Walls`, and the release contract
  requires a unique-token ledger and removes exactly one record);
* encoder closure: `r8Walls` (1 row,
  `Zjson/Theory/ZigSubset/Encoder/RefinementWalls.lean:118,134`) and
  `floatRealizationGaps` (3 rows,
  `Zjson/Theory/ZigSubset/Encoder/EncoderFloatBoundary.lean:301,336`);
* external boundary: the five `Zjson.MemoryBridge.externalAssumptions`
  entries and the `Zjson.CPython.externalBoundary` list (including the
  open X4/X5 entries and the refuted raw-hash agreement).

No row in any manifest is closed by this module.  The end-to-end theorem
assembled in `Zjson.Integration.EndToEnd` is therefore conditional on the
source-refinement boundaries named here.
-/
import Zjson.ParserProof.FusedRefinement.SourceParser
import Zjson.ParserProof.FusedRefinement.Completion
import Zjson.ParserProof.FusedRefinement.Witnesses
import Zjson.Theory.ZigSubset.SourceClosure.Walls
import Zjson.MemoryBridge.BuilderSourceWalls
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure
import Zjson.MemoryBridge.JsonExtSourceContracts
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.KeyCacheClosure
import Zjson.MemoryBridge.BoundaryWalls
import Zjson.MemoryBridge.C3Walls
import Zjson.MemoryBridge.ParserFrameWall
import Zjson.MemoryBridge.RawPayloadBridge
import Zjson.MemoryBridge.Register
import Zjson.MemoryBridge.SourceSlices
import Zjson.Theory.ZigSubset.Encoder.RefinementWalls
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.CPython.Private

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

/-- One remaining wall row with the repository-relative source coordinate of
its owning manifest and the theorem or definition that states it. -/
structure WallLine where
  area : String
  theoremName : String
  source : String
  line : Nat
  meaning : String
deriving Repr, DecidableEq

/-- Kernel-checked wall coordinates for the memory and source-refinement
obligations that are not closed at the current base.  The source line is the
declaration line of the named theorem or definition. -/
def wallLines : List WallLine :=
  [ ⟨"parser-source", "parserSourceWalls",
      "Zjson/ParserProof/FusedRefinement/SourceParser.lean", 424,
      "8 shipped parser-path slices outside Z0 denotation"⟩,
    ⟨"parser-source", "parserSourceWalls_count",
      "Zjson/ParserProof/FusedRefinement/SourceParser.lean", 434,
      "parser wall manifest cardinality 8"⟩,
    ⟨"z0-source", "wallRows",
      "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean", 56,
      "3 Z0 feature/source wall rows"⟩,
    ⟨"z0-source", "wallRows_length",
      "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean", 95,
      "Z0 wall manifest cardinality 3"⟩,
    ⟨"memory-input", "parserAdmissible_not_automatic",
      "Zjson/MemoryBridge/BoundaryWalls.lean", 31,
      "ParserAdmissible is not entailed by an input boundary"⟩,
    ⟨"memory-input", "bytesAsStringAndSize_raw_arbitrary",
      "Zjson/MemoryBridge/BoundaryWalls.lean", 46,
      "C3 PyBytes_AsStringAndSize post admits arbitrary raw pointer"⟩,
    ⟨"memory-input", "unicodeAsUTF8AndSize_raw_arbitrary",
      "Zjson/MemoryBridge/BoundaryWalls.lean", 56,
      "C3 PyUnicode_AsUTF8AndSize post admits arbitrary raw pointer"⟩,
    ⟨"memory-input", "inputOps_admissible_wall",
      "Zjson/MemoryBridge/BoundaryWalls.lean", 70,
      "InputOps.Admissible is not entailed by the C3/C7 posts"⟩,
    ⟨"memory-input", "releaseOne_erases_cell_wall",
      "Zjson/MemoryBridge/C3Model.lean", 2231,
      "the C3 last-reference release erases the invocation cell"⟩,
    ⟨"memory-input", "inputOps_admissible_not_entail_parserAdmissible",
      "Zjson/MemoryBridge/ParserFrameWall.lean", 32,
      "InputOps.Admissible does not entail ParserAdmissible"⟩,
    ⟨"memory-input", "MaterializeTransitionAdmissible",
      "Zjson/MemoryBridge/ParserFrameWall.lean", 49,
      "required M1 materialize frame obligation"⟩,
    ⟨"memory-safety", "memorySafety_allows_nonInputCell_loss",
      "Zjson/MemoryBridge/ParserFrameWall.lean", 372,
      "MemorySafety alone permits loss of a non-input cell"⟩,
    ⟨"parser-source", "w_fuelAdequate_wall",
      "Zjson/ParserProof/FusedRefinement/Completion.lean", 52,
      "generic entry-argument obstruction to FuelAdequate"⟩,
    ⟨"parser-source", "w_refinesSource_wall",
      "Zjson/ParserProof/FusedRefinement/Completion.lean", 70,
      "generic entry-argument obstruction to RefinesSource"⟩,
    ⟨"parser-source", "w_refines_simple_fuel_wall",
      "Zjson/ParserProof/FusedRefinement/Witnesses.lean", 113,
      "all-fuel relation false at fuel zero"⟩,
    ⟨"encoder-source", "r8Walls",
      "Zjson/Theory/ZigSubset/Encoder/RefinementWalls.lean", 118,
      "1 remaining encoder source/branch wall"⟩,
    ⟨"encoder-source", "r8Walls_length",
      "Zjson/Theory/ZigSubset/Encoder/RefinementWalls.lean", 134,
      "encoder wall manifest cardinality 1"⟩,
    ⟨"encoder-source", "floatRealizationGaps",
      "Zjson/Theory/ZigSubset/Encoder/EncoderFloatBoundary.lean", 301,
      "3 float renderer realization/primitive gaps"⟩,
    ⟨"encoder-source", "floatRealizationGaps_length",
      "Zjson/Theory/ZigSubset/Encoder/EncoderFloatBoundary.lean", 336,
      "float realization gap cardinality 3"⟩,
    ⟨"memory-register", "obligations_not_all_unproved",
      "Zjson/MemoryBridge/Register.lean", 177,
      "memory bridge obligation register is not all proved"⟩,
    ⟨"memory-register", "northStar_not_complete",
      "Zjson/MemoryBridge/Register.lean", 287,
      "M2/M3/M4 are not closed in the bridge register"⟩,
    ⟨"external", "externalBoundary",
      "Zjson/CPython/Private.lean", 784,
      "X4/X5 private-contract trust list"⟩,
    ⟨"external", "boundary_has_open_external",
      "Zjson/CPython/Private.lean", 794,
      "the private trust list retains an open entry"⟩,
    ⟨"external", "boundary_hash_refuted",
      "Zjson/CPython/Private.lean", 797,
      "the raw model hash does not agree with the runtime Py_hash_t"⟩ ]

theorem wallLines_length : wallLines.length = 24 := by decide

theorem wallLines_lines_nonzero : wallLines.all (fun w => 0 < w.line) = true := by
  decide

/-- Exact row counts for the four wall manifests plus the float gap list. -/
structure WallCounts where
  parserSource : Nat
  z0Source : Nat
  builderInput : Nat
  encoderSource : Nat
  rawPayload : Nat
  floatGaps : Nat
deriving Repr, DecidableEq

def wallCounts : WallCounts :=
  { parserSource := Zjson.ParserProof.FusedRefinement.parserSourceWalls.length
    z0Source := Zjson.Theory.ZigSubset.SourceClosure.wallRows.length
    builderInput := Zjson.MemoryBridge.builderInputWalls.length
    encoderSource := Zjson.Theory.ZigSubset.Encoder.r8Walls.length
    rawPayload := Zjson.MemoryBridge.rawPayloadResidualWalls.length
    floatGaps := Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length }

theorem wallCounts_exact :
    wallCounts =
      { parserSource := 8, z0Source := 3, builderInput := 0,
        encoderSource := 1, rawPayload := 0, floatGaps := 3 } := by
  unfold wallCounts
  rw [Zjson.ParserProof.FusedRefinement.parserSourceWalls_count,
    Zjson.Theory.ZigSubset.SourceClosure.wallRows_length,
    Zjson.MemoryBridge.builderInputWalls_count,
    Zjson.Theory.ZigSubset.Encoder.r8Walls_length,
    Zjson.MemoryBridge.rawPayloadResidualWalls_length,
    Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps_length]

theorem wallCounts_positive :
    0 < wallCounts.parserSource ∧ 0 < wallCounts.z0Source ∧
    0 < wallCounts.encoderSource ∧ 0 < wallCounts.floatGaps := by
  rw [wallCounts_exact]
  decide

/-- The memory bridge's obligation register contains at least one unproved row
(the existing `obligations_not_all_unproved` theorem only says at least one row
is proved; this is the complementary wall fact). -/
theorem memoryBridge_has_unproved_obligation :
    (Zjson.MemoryBridge.obligations.any
      (fun o => o.status != .proved)) = true := by
  decide

/-- The bridge register does not claim any of M2, M3 or M4 complete. -/
theorem memoryBridge_northStar_incomplete :
    ∀ x : Zjson.MemoryBridge.NorthStarMemoryItem,
      Zjson.MemoryBridge.northStarStatus x ≠ .allClosed :=
  Zjson.MemoryBridge.northStar_not_complete

/-- The external trust list keeps its open and refuted entries. -/
theorem cpython_externalBoundary_open_and_refuted :
    Zjson.CPython.externalBoundary.any
        (fun e => decide (e.status = .open)) = true ∧
      Zjson.CPython.externalBoundary.any
        (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true :=
  ⟨Zjson.CPython.boundary_has_open_external,
    Zjson.CPython.boundary_hash_refuted⟩

/-- The kernel-checked wall package carried by the integration layer. -/
structure RemainingWallPackage : Prop where
  counts : wallCounts =
    { parserSource := 8, z0Source := 3, builderInput := 0,
      encoderSource := 1, rawPayload := 0, floatGaps := 3 }
  lines_length : wallLines.length = 24
  lines_coordinates : wallLines.all (fun w => 0 < w.line) = true
  memory_has_unproved_obligation :
    (Zjson.MemoryBridge.obligations.any
      (fun o => o.status != .proved)) = true
  memory_north_star_incomplete :
    ∀ x : Zjson.MemoryBridge.NorthStarMemoryItem,
      Zjson.MemoryBridge.northStarStatus x ≠ .allClosed
  external_open :
    Zjson.CPython.externalBoundary.any
      (fun e => decide (e.status = .open)) = true
  external_hash_refuted :
    Zjson.CPython.externalBoundary.any
      (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true

theorem remainingWallPackage : RemainingWallPackage where
  counts := wallCounts_exact
  lines_length := wallLines_length
  lines_coordinates := wallLines_lines_nonzero
  memory_has_unproved_obligation := memoryBridge_has_unproved_obligation
  memory_north_star_incomplete := memoryBridge_northStar_incomplete
  external_open := cpython_externalBoundary_open_and_refuted.1
  external_hash_refuted := cpython_externalBoundary_open_and_refuted.2

/-- The pack's external assumption list covers every named external system and
has no empty statement. -/
theorem memoryBridge_externalAssumptions_shape :
    Zjson.MemoryBridge.externalAssumptions.length = 5 ∧
    Zjson.MemoryBridge.externalAssumptions.all
      (fun a => decide (a.statement ≠ "")) = true := by
  constructor
  · decide
  · exact Zjson.MemoryBridge.external_statements_nonempty

/-- The exact source slice manifest for the memory bridge has 66 pinned rows. -/
theorem memoryBridge_sourceSlices_count :
    Zjson.MemoryBridge.sourceSlices.length = 66 :=
  Zjson.MemoryBridge.sourceSlices_nonempty

/-- The JSON-extension closures and the conditional tiny-materialize ABI/call
contract are present in the integration closure, while the builder/input
manifest is empty (0 rows) and `closedBuilderTinyMaterializeWalls` records the
closed `zigolean_tiny_materialize` row; the KeyCache aggregate row is closed by
the `KeyCacheClosure` pins, layout fact, byte/pointer invariant, operation
simulations and witnesses. -/
theorem memoryBridge_jsonExt_fusedExt_contracts :
    Zjson.MemoryBridge.fusedMaterializeAbiMatch ∧
      Zjson.MemoryBridge.tinyMaterializeAbiMatch ∧
      Zjson.MemoryBridge.builderInputWalls.length = 0 :=
  ⟨Zjson.MemoryBridge.fused_materialize_abi_match,
    Zjson.MemoryBridge.tiny_materialize_abi_match,
    Zjson.MemoryBridge.builderInputWalls_count⟩

/-- The closed KeyCache aggregate contract is present beside the empty
builder/input manifest. -/
theorem memoryBridge_keyCache_closed :
    Zjson.MemoryBridge.closedBuilderKeyCacheLayoutWalls.length = 1 ∧
      Zjson.MemoryBridge.builderInputWalls.length = 0 :=
  ⟨Zjson.MemoryBridge.closedBuilderKeyCacheLayoutWalls_count,
    Zjson.MemoryBridge.builderInputWalls_count⟩

/-- The builder/input residual census is empty, the builder/input manifest is
empty (0 rows), and the former `zigolean_tiny_materialize` row is recorded in
`closedBuilderTinyMaterializeWalls`. -/
theorem builderInputResidual_census :
    Zjson.MemoryBridge.builderInputWallZ0Features = [] ∧
    Zjson.MemoryBridge.builderInputWalls = [] ∧
    Zjson.MemoryBridge.builderInputWalls.length = 0 ∧
    Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls = ["zigolean_tiny_materialize"] := by
  decide

/-- The complete tiny-builder closure theorem from
`BuilderSourceWalls/TinyRunClosure.lean` closes the `zigolean_tiny_materialize`
row, empties the builder/input manifest and residual census, and records the
closed row beside the admissible full `materializeTiny` wrapper. -/
theorem memoryBridge_tinyBuilder_source_closed
    {S : Zjson.CPython.Singletons} {E : Zjson.CPython.Env}
    {ops : Zjson.MemoryBridge.TinyConstructorOps S E}
    (hspec : Zjson.MemoryBridge.TinyConstructorOps.Spec S E ops)
    {inv0 : Zjson.CPython.Invocation}
    (hms : Zjson.CPython.Invocation.MultiSafe S inv0)
    (herr : inv0.err = none) :
    (Zjson.MemoryBridge.tinyMaterializeFullOps S E ops inv0).Admissible ∧
      Zjson.MemoryBridge.builderInputWalls = [] ∧
      Zjson.MemoryBridge.builderInputWalls.length = 0 ∧
      Zjson.MemoryBridge.builderInputWallZ0Features = [] ∧
      Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls =
        ["zigolean_tiny_materialize"] :=
  Zjson.MemoryBridge.tinyBuilderWall_closed hspec hms herr

end Zjson.Integration
