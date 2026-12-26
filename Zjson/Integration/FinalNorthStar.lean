/-
# Final shipped correctness and memory-safety assembly

This module is the single explicit terminal assembly point for the north-star
claim.  The Z4 shipped source-semantics refinement and the Z5 unconditional
shipped memory-safety theorem are both closed over the direct shipped source
carriers and M6/M7 memory carriers; the only remaining premise of the terminal
theorem is the explicit X3-X5 external boundary:

* `ExternalX3X5Assumptions` names the five external systems (stock Zig/LLVM,
  CPython interpreter, platform allocator/libc, x86-64 machine ABI and stock
  source transcription), the CPython private/layout/probe hypotheses, the
  boundary FFI/allocator contracts and the pinned CPython ABI.  The named
  CPython trust list keeps its open and refuted entries; no claim is made
  about any external system.
* `ShippedRefinementInterface` is closed unconditionally from the direct
  shipped source carriers (P5/P7/P25 parser source run agreement and
  unconditional tiny acceptance, P6 materialize frame, M7 memory/CPython
  bridge components, builder/input carriers and the E5 encoder carrier).  No
  Z0 `Program`/`RefinesSource` premise and no open wall/carrier premise remain.
* `ShippedMemorySafetyClaims` is proved unconditionally from the explicit
  X3-X5 assumptions by `unconditional_shipped_memory_safety`: allocator and
  CPython/refcount safety, the four shipped hazard families (no
  use-after-free, no double-free, no out-of-bounds access, no invalid/foreign
  free), shipped parser/materialize source safety, the shipped loads boundary
  and the E5 shipped encoder carrier.

`FinalNorthStarClaims` is the consequence-only terminal claim: universal
shipped correctness plus universal shipped memory safety, with no premise or
wall structure embedded in the conclusion.  `FinalNorthStarBlockers` and
`finalBlockerRows` record the remaining external boundary, the closed wall
counts and the non-Lean release/performance observations honestly.  The C6
performance gate is Z6-owned and closed on the recorded benchmark dispositions;
this module deliberately does not import `Zjson.Integration.Performance` and
the terminal theorem remains decoupled from the performance gate.
-/
import Zjson.Integration.ShippedRefinement
import Zjson.Integration.ShippedMemorySafety
import Zjson.Integration.Walls
import Zjson.MemoryBridge.Register

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 200000

namespace Zjson.Integration

open LeanLLVM.JSON
open ByteString
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.ParserProof.FusedRefinement
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Consequence-only shipped correctness claims -/

/-- Universal shipped correctness and source-agreement consequences: no
remaining-wall, carrier, source-refinement or Z0-program premise is embedded
here. -/
structure ShippedCorrectnessClaims : Prop where
  loads_dumps_value :
    ∀ {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson} {v : Value},
      PyJsonConstruction ft x v →
      Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads (Zjson.Python.Dumps.encodeShipped v) = .ok v
  loads_dumps_roundtrip :
    ∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
      (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes),
      shippedModelDumps ft pv = .ok bs →
      Value.depth (pyValueValue ft pv) ≤
        Zjson.ParserProof.ModelFused.maxDepth →
        shippedModelLoads bs = .ok (pyValueValue ft pv) ∧
          bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)
  dumps_loads_canonical :
    ∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
      (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes),
      shippedModelDumps ft pv = .ok bs →
      Zjson.JsonCodec.decode b = some (pyValueValue ft pv) →
        bs = Zjson.Python.Dumps.canonicalShipped b
  source_parser_entry_agreement_total :
    ∀ bs : Bytes, ¬ HasBOMB bs →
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
          Zjson.ParserProof.ModelFused.entry bs =
            .invalid ⟨.badUtf8, bs.length⟩)) ∧
      (∀ t, shippedParserSourceRun bs ≠ .outOfFuel t)
  source_tiny_accept_agreement :
    ∀ (bs : List UInt8) (v : Value),
      Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v →
      let b : Bytes := ByteString.literal bs
      let a := tinyDocArena bs
      let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
      let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
      ∃ o : ObjId, out.1 = .ok o ∧
        TinyValueDenotes tinySingletons out.2.st.inv o v

theorem shippedCorrectnessClaims : ShippedCorrectnessClaims where
  loads_dumps_value := by
    intro ft x v hc hdepth
    exact endToEnd_loads_dumps_value hc hdepth
  loads_dumps_roundtrip := by
    intro ft pv hr bs hok hdepth
    exact endToEnd_loads_dumps_roundtrip hr bs hok hdepth
  dumps_loads_canonical := by
    intro ft pv hr bs b hok hload
    exact endToEnd_dumps_loads_canonical hr bs b hok hload
  source_parser_entry_agreement_total :=
    shippedRefinementInterface_witness.source_parser_entry_agreement_total
  source_tiny_accept_agreement :=
    shippedRefinementInterface_witness.source_tiny_accept_agreement

/-! ## Terminal claims and theorem -/

/-- The complete terminal claim: universal shipped correctness and universal
shipped memory safety, with no premise or wall structure embedded in the
conclusion. -/
structure FinalNorthStarClaims
    (S : Singletons) (E : Zjson.CPython.Env)
    (A : AllocOp) (G : OwnerGrow)
    (B : Zjson.ParserProof.FusedRefinement.BoundaryAssumptions) : Prop where
  correctness : ShippedCorrectnessClaims
  memory_safety : ShippedMemorySafetyClaims S E A G B

/-- The unconditional shipped correctness and memory-safety theorem
conditional only on the explicit X3-X5 external assumptions.  The Z4 shipped
refinement interface, M6/M7 memory carriers and the shipped source/frame
carriers are closed witnesses, not premises. -/
theorem unconditional_shipped_correctness_and_memory_safety
    {S : Singletons} {E : Zjson.CPython.Env}
    {A : AllocOp} {G : OwnerGrow}
    {B : Zjson.ParserProof.FusedRefinement.BoundaryAssumptions}
    (hext : ExternalX3X5Assumptions A G E B) :
    FinalNorthStarClaims S E A G B where
  correctness := shippedCorrectnessClaims
  memory_safety := unconditional_shipped_memory_safety_claims hext

/-- Certified terminal witness: the complete claims bundle also carries the
closed Z5 certificate, which records the Z4 refinement interface and M6/M7
component certificates alongside the same claim bundle. -/
theorem unconditional_shipped_terminal_certificate
    {S : Singletons} {E : Zjson.CPython.Env}
    {A : AllocOp} {G : OwnerGrow}
    {B : Zjson.ParserProof.FusedRefinement.BoundaryAssumptions}
    (hext : ExternalX3X5Assumptions A G E B) :
    FinalNorthStarClaims S E A G B ∧
      ShippedMemorySafetyCertificate S E A G B :=
  ⟨unconditional_shipped_correctness_and_memory_safety hext,
   unconditional_shipped_memory_safety hext⟩

/-- Concrete non-vacuity witness of the terminal result: the explicit X3-X5
witness at the local M1 allocator, fallback owner grow, pinned CPython
environment and empty boundary assumptions instantiates the full terminal
claim bundle. -/
theorem witness_finalNorthStar :
    FinalNorthStarClaims
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions :=
  unconditional_shipped_correctness_and_memory_safety
    witness_externalX3X5Assumptions

/-- Concrete witness for the paired terminal certificate and claims. -/
theorem witness_finalNorthStar_certificate :
    FinalNorthStarClaims
        shippedSingletons shippedEnv
        Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
        Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions ∧
      ShippedMemorySafetyCertificate
        shippedSingletons shippedEnv
        Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
        Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions :=
  unconditional_shipped_terminal_certificate witness_externalX3X5Assumptions

/-! ## Exact residual boundary record -/

/-- Kernel-checked residual record at this base: every source wall manifest is
empty, M2/M3 are closed, M4 keeps the named external X3-X5 FFI compiler
boundary (N4-CB1 external only), and the five named external assumptions plus
the five-entry CPython boundary with four open and one refuted entry remain
explicit.  The C6 performance gate is not referenced here. -/
structure FinalNorthStarBlockers : Prop where
  wall_predicate : RemainingWallPredicate
  wall_interface : WallPredicateInterface
  wall_counts_exact :
    wallCounts =
      ({ parserSource := 0, z0Source := 0, builderInput := 0,
         encoderSource := 0, rawPayload := 0, floatGaps := 0 } :
        WallCounts)
  wall_lines_length : wallLines.length = 13
  wall_lines_coordinates :
    wallLines.all (fun w => 0 < w.line) = true
  parser_source_rows :
    Zjson.ParserProof.FusedRefinement.parserSourceWalls.length = 0
  z0_source_rows :
    Zjson.Theory.ZigSubset.SourceClosure.wallRows.length = 0
  builder_input_rows :
    Zjson.MemoryBridge.builderInputWalls.length = 0
  encoder_source_rows :
    Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 0
  raw_c3_empty :
    Zjson.MemoryBridge.rawPayloadResidualWalls = []
  float_gap_rows :
    Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 0
  builder_wall_closed :
    Zjson.MemoryBridge.builderInputWalls = [] ∧
    Zjson.MemoryBridge.builderInputWallZ0Features = [] ∧
    Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls =
      ["zigolean_tiny_materialize"]
  memory_bridge_external_only :
    (Zjson.MemoryBridge.obligations.filter
      (fun o => o.status == .external)).map (fun o => o.id) = ["N4-CB1"]
  memory_bridge_M2_closed :
    Zjson.MemoryBridge.northStarStatus .M2 = .allClosed
  memory_bridge_M3_closed :
    Zjson.MemoryBridge.northStarStatus .M3 = .allClosed
  memory_bridge_M4_external :
    Zjson.MemoryBridge.northStarStatus .M4 = .external
  memory_bridge_external_not_all_closed :
    Zjson.MemoryBridge.northStarStatus .M4 ≠ .allClosed
  external_assumptions_count :
    Zjson.MemoryBridge.externalAssumptions.length = 5
  external_boundary_length :
    Zjson.CPython.externalBoundary.length = 5
  external_boundary_open_count :
    (Zjson.CPython.externalBoundary.filter
      (fun e => e.status = .open)).length = 4
  external_boundary_refuted_count :
    (Zjson.CPython.externalBoundary.filter
      (fun e => e.status = .refuted)).length = 1
  external_boundary_open :
    Zjson.CPython.externalBoundary.any
      (fun e => decide (e.status = .open)) = true
  external_boundary_hash_refuted :
    Zjson.CPython.externalBoundary.any
      (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true

theorem finalNorthStarBlockers : FinalNorthStarBlockers where
  wall_predicate := remainingWallPredicate_holds
  wall_interface := wallPredicateInterface_holds
  wall_counts_exact := wallCounts_exact
  wall_lines_length := wallLines_length
  wall_lines_coordinates := wallLines_lines_nonzero
  parser_source_rows :=
    Zjson.ParserProof.FusedRefinement.parserSourceWalls_count
  z0_source_rows := Zjson.Theory.ZigSubset.SourceClosure.wallRows_length
  builder_input_rows := Zjson.MemoryBridge.builderInputWalls_count
  encoder_source_rows := Zjson.Theory.ZigSubset.Encoder.r8Walls_length
  raw_c3_empty := rfl
  float_gap_rows :=
    Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps_length
  builder_wall_closed := ⟨Zjson.MemoryBridge.builderInputWalls_eq_nil,
    by decide, by decide⟩
  memory_bridge_external_only :=
    Zjson.MemoryBridge.obligations_external_only_cb1
  memory_bridge_M2_closed := rfl
  memory_bridge_M3_closed := rfl
  memory_bridge_M4_external := rfl
  memory_bridge_external_not_all_closed :=
    Zjson.MemoryBridge.northStar_not_complete
  external_assumptions_count := by decide
  external_boundary_length := by decide
  external_boundary_open_count := by decide
  external_boundary_refuted_count := by decide
  external_boundary_open := Zjson.CPython.boundary_has_open_external
  external_boundary_hash_refuted := Zjson.CPython.boundary_hash_refuted

/-- One documented remaining boundary observation, honest about the external
X3-X5 trust and the Z6/Z7 closure records. -/
structure FinalBlockerRow where
  id : String
  status : String
  evidence : String
deriving Repr, DecidableEq

/-- Documented residual observations at this base.  The kernel-checked parts
live in `FinalNorthStarBlockers`; the Z6 performance and Z7 release closures are
recorded only as prose and are not imported or referenced by the terminal theorem. -/
def finalBlockerRows : List FinalBlockerRow :=
  [ ⟨"memory-bridge-register", "closed except named external M4 X3-X5 boundary",
      "obligations.filter (status == external) = [N4-CB1]; northStarStatus M2=allClosed, M3=allClosed, M4=external; no open/conditional/wall memory-bridge rows remain; parser frame closed at the P6 generic id ≠ outDesc.alloc / fresh internal outcome cell scope"⟩,
    ⟨"external-x3-x5", "external trust required",
      "five MemoryBridge.externalAssumptions entries; CPython externalBoundary has five entries: four open and one refuted (X4-hash); X3-X5 remain the only external boundary of the unconditional shipped memory-safety theorem"⟩,
    ⟨"shipped-refinement-realization", "direct shipped source carriers instantiated; no Z0 Program/RefinesSource claimed",
      "ShippedRefinementInterface is closed unconditionally from direct shipped source carriers (P5/P7 parser source run contract and entry agreement, P25 unconditional shippedTiny_tinyAccept_agreement/source entry agreement, P6 materialize frame, M7 memory/CPython bridge components, builder/input carriers and E5 encoder carrier/float source contract); sourceBoundaryCounts records 0 Z0 Program/RefinesSource claims and 0 open source-carrier obligations"⟩,
    ⟨"shipped-memory-safety", "proved unconditionally conditional only on X3-X5",
      "unconditional_shipped_memory_safety proves ShippedMemorySafetyCertificate from ExternalX3X5Assumptions alone; includes allocator/CPython safety, no-UAF/no-double-free/no-OOB/no-invalid-free hazard families, shipped parser/materialize source safety, shipped loads boundary fault-freedom and E5 encoder carrier; legacy Z0 ShippedLoadsRefinement is not a premise"⟩,
    ⟨"runtime-pin-provenance", "caveat",
      "nine runtimeSourcePins have length-64 sha256 fields only; eight pins match repository python/src copies, while python/src/zigolean_walk_matched.zig is absent from the zjson worktree and matches only in pinned ZIGOLEAN_ROOT (sha256 3d2f542f...); anchors.sh verified 66 slices"⟩,
    ⟨"performance-c6-gate", "closed (Z6)",
      "C6 performance preservation was closed by Z6 on the recorded benchmark dispositions; the terminal correctness/memory-safety theorem in this module remains decoupled from the performance gate and does not import the Performance module"⟩,
    ⟨"release-z7-closure", "closed (Z7); historical ReleaseFast artifact checks explicitly blocked",
      "Z7 release verification is closed with fresh wheel/Lean/smoke/audit evidence and documented historical missing-artifact blockers; no external publication is performed and no release claim is made here"⟩ ]

theorem finalBlockerRows_length : finalBlockerRows.length = 7 := by decide

theorem finalBlockerRows_ids_distinct :
    (finalBlockerRows.map (fun r => r.id)).Nodup := by decide

theorem finalBlockerRows_fields :
    finalBlockerRows.all (fun r =>
      !r.id.isEmpty && !r.status.isEmpty && !r.evidence.isEmpty) = true := by
  decide

/-! ## Axiom census -/

#print axioms shippedCorrectnessClaims
#print axioms FinalNorthStarClaims
#print axioms unconditional_shipped_correctness_and_memory_safety
#print axioms unconditional_shipped_terminal_certificate
#print axioms witness_finalNorthStar
#print axioms witness_finalNorthStar_certificate
#print axioms FinalNorthStarBlockers
#print axioms finalNorthStarBlockers
#print axioms FinalBlockerRow
#print axioms finalBlockerRows
#print axioms finalBlockerRows_length
#print axioms finalBlockerRows_ids_distinct
#print axioms finalBlockerRows_fields

end Zjson.Integration
