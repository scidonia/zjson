/-
# Unconditional shipped memory-safety theorem

This module assembles the direct shipped source-semantics carrier from
`Zjson.Integration.ShippedRefinement` (P5/P7/P25 parser source run agreement
and unconditional tiny acceptance, P6 materialize frame, M7 memory/CPython
bridge components, builder/input carriers and the E5 encoder carrier) with the
M6/M7 memory carriers and the explicit X3-X5 external boundary into the
unconditional shipped memory-safety theorem for shipped `loads`/`dumps`.

The terminal theorem `unconditional_shipped_memory_safety` takes only
`ExternalX3X5Assumptions`; no Z0 `Program`/`RefinesSource`, no legacy
`ShippedLoadsRefinement` and no wall or carrier premise remains.  Its
consequence bundle records:

* allocator/buffer-growth safety over an admissible local allocator and owner
  grow oracle (X5);
* CPython allocation, refcount, private-resize, buffer-protocol, unique-token
  release and leak-free return laws (X4);
* the four shipped memory hazard families: no use-after-free, no double-free,
  no out-of-bounds read/write, and no invalid/foreign free (including the
  concrete M1 fault results);
* the direct shipped parser source run contract, memory/ownership invariants,
  entry agreement and P25 tiny acceptance;
* the P6 all-cell materialize frame (exact `id ≠ outDesc.alloc` exclusion),
  the witness-qualified parser transition/ParserAdmissible surface and the
  shipped tiny-builder contract;
* the shipped `fusedLoads` boundary over the descriptor-aware payload image
  and witness-qualified materialize step: well-formed post-memory, preserved
  input and static cells, non-freeability, readable parser spans, single
  release of an acquired borrow, and docView fail-path preservation;
* M6/M7 component carriers (bytes-sink create/resize/release, Unicode write
  carriers, dict source carrier and error-slot discharge, reconciled CPython
  boundary) and the E5 shipped encoder carrier/refinement;
* the exact closed wall/external records for honesty.

A concrete non-vacuity witness instantiates the external X3-X5 bundle and the
whole certificate at the local M1 allocator, fallback owner grow, pinned
CPython environment and empty boundary assumptions.
-/
import Zjson.Integration.Memory
import Zjson.Integration.Walls
import Zjson.Integration.ShippedRefinement
import Zjson.MemoryBridge.Register
import Zjson.MemoryBridge.ShippedFaultFreedom
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.BufferGrowth
import Zjson.MemoryBridge.BytesSink
import Zjson.MemoryBridge.C3Interface
import Zjson.MemoryBridge.RawPayloadBridge
import Zjson.MemoryBridge.BufferTokenProvenance
import Zjson.MemoryBridge.JsonExtSourceContracts
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.KeyCacheLayout
import Zjson.MemoryBridge.KeyCacheSourceContracts
import Zjson.CPython.Allocator
import Zjson.CPython.Private

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096

namespace Zjson.Integration

open LeanLLVM.JSON
open ByteString
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.CPython
open Zjson.ParserProof.FusedRefinement
open Zjson.ParserProof.ModelFused
open Zjson.Core (AllocId)

/-! ## Exact remaining wall predicate -/

/-- The parser source wall manifest is empty (0 remaining rows); the eight
retired symbols and their closure modules are recorded in
`SourceParser.retiredParserSourceSymbols`. -/
def ParserWallPredicate : Prop :=
  Zjson.ParserProof.FusedRefinement.parserSourceWalls.length = 0

/-- The Z0 source-form wall manifest is empty (0 remaining rows); the three
retired rows are discharged at the named X3 boundary in
`FloatExternalDischarges`. -/
def Z0WallPredicate : Prop :=
  Zjson.Theory.ZigSubset.SourceClosure.wallRows.length = 0

/-- The builder/input manifest is empty (0 remaining rows). -/
def BuilderInputWallPredicate : Prop :=
  Zjson.MemoryBridge.builderInputWalls.length = 0

/-- The encoder source manifest is empty (0 remaining rows). -/
def EncoderWallPredicate : Prop :=
  Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 0

/-- The raw-payload/C3 residual manifest is empty. -/
def RawC3WallPredicate : Prop :=
  Zjson.MemoryBridge.rawPayloadResidualWalls = []

/-- The float realization gap manifest is empty (0 remaining rows). -/
def FloatGapPredicate : Prop :=
  Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 0

/-- The exact conjunction of the current remaining wall family predicates. -/
def RemainingWallPredicate : Prop :=
  ParserWallPredicate ∧ Z0WallPredicate ∧ BuilderInputWallPredicate ∧
    EncoderWallPredicate ∧ RawC3WallPredicate ∧ FloatGapPredicate

theorem parserWallPredicate_holds : ParserWallPredicate :=
  Zjson.ParserProof.FusedRefinement.parserSourceWalls_count

theorem z0WallPredicate_holds : Z0WallPredicate :=
  Zjson.Theory.ZigSubset.SourceClosure.wallRows_length

theorem builderInputWallPredicate_holds : BuilderInputWallPredicate :=
  Zjson.MemoryBridge.builderInputWalls_count

theorem encoderWallPredicate_holds : EncoderWallPredicate :=
  Zjson.Theory.ZigSubset.Encoder.r8Walls_length

theorem rawC3WallPredicate_holds : RawC3WallPredicate := by
  unfold RawC3WallPredicate
  rfl

theorem rawC3WallPredicate_iff_length :
    RawC3WallPredicate ↔
      Zjson.MemoryBridge.rawPayloadResidualWalls.length = 0 := by
  constructor
  · intro h
    rw [show Zjson.MemoryBridge.rawPayloadResidualWalls = [] from h]
    rfl
  · intro h
    exact List.eq_nil_of_length_eq_zero h

theorem floatGapPredicate_holds : FloatGapPredicate :=
  Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps_length

theorem remainingWallPredicate_holds : RemainingWallPredicate :=
  ⟨parserWallPredicate_holds, z0WallPredicate_holds,
   builderInputWallPredicate_holds, encoderWallPredicate_holds,
   rawC3WallPredicate_holds, floatGapPredicate_holds⟩

/-- The wall predicate is adequate for the integration wall counts: it is
equivalent to `wallCounts` being exactly the current six cardinalities. -/
theorem remainingWallPredicate_iff_wallCounts :
    RemainingWallPredicate ↔
      wallCounts =
        ({ parserSource := 0, z0Source := 0, builderInput := 0,
           encoderSource := 0, rawPayload := 0, floatGaps := 0 } :
          WallCounts) := by
  constructor
  · intro _
    exact wallCounts_exact
  · intro hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun c : WallCounts => c.parserSource) hc
      simpa [ParserWallPredicate, wallCounts] using h
    · have h := congrArg (fun c : WallCounts => c.z0Source) hc
      simpa [Z0WallPredicate, wallCounts] using h
    · have h := congrArg (fun c : WallCounts => c.builderInput) hc
      simpa [BuilderInputWallPredicate, wallCounts] using h
    · have h := congrArg (fun c : WallCounts => c.encoderSource) hc
      simpa [EncoderWallPredicate, wallCounts] using h
    · have h := congrArg (fun c : WallCounts => c.rawPayload) hc
      exact List.eq_nil_of_length_eq_zero (by simpa [wallCounts] using h)
    · have h := congrArg (fun c : WallCounts => c.floatGaps) hc
      simpa [FloatGapPredicate, wallCounts] using h

/-- Witness for the closed named builder/input row. -/
theorem closedBuilderTinyMaterializeWalls_named :
    ∃ s ∈ Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls,
      s = "zigolean_tiny_materialize" := by
  have h : Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls.any
      (fun s => decide (s = "zigolean_tiny_materialize")) = true := by
    decide
  obtain ⟨s, hs, hsym⟩ := List.any_eq_true.mp h
  exact ⟨s, hs, of_decide_eq_true hsym⟩

/-- The explicit wall-predicate interface: exact family predicates, the closed
builder/input named row, the empty raw/C3 residual list, and the existing
integration wall package. -/
structure WallPredicateInterface : Prop where
  counts : RemainingWallPredicate
  wall_package : RemainingWallPackage
  builder_rows : (∃ s ∈ Zjson.MemoryBridge.closedBuilderTinyMaterializeWalls,
      s = "zigolean_tiny_materialize")
  raw_c3_empty : RawC3WallPredicate
  raw_c3_length : Zjson.MemoryBridge.rawPayloadResidualWalls.length = 0
  keycache_layout_prerequisite :
    Zjson.MemoryBridge.KeyCacheLayout.Admissible
      Zjson.MemoryBridge.keyCacheSourceLayout
  tiny_abi_match : Zjson.MemoryBridge.tinyMaterializeAbiMatch

theorem wallPredicateInterface_holds : WallPredicateInterface where
  counts := remainingWallPredicate_holds
  wall_package := remainingWallPackage
  builder_rows := closedBuilderTinyMaterializeWalls_named
  raw_c3_empty := rawC3WallPredicate_holds
  raw_c3_length := Zjson.MemoryBridge.rawPayloadResidualWalls_length
  keycache_layout_prerequisite :=
    Zjson.MemoryBridge.keyCacheSourceLayout_admissible
  tiny_abi_match := Zjson.MemoryBridge.tiny_materialize_abi_match

/-- Adequacy of the interface for the integration count record. -/
theorem wallPredicateInterface_wallCounts (h : WallPredicateInterface) :
    wallCounts =
      ({ parserSource := 0, z0Source := 0, builderInput := 0,
         encoderSource := 0, rawPayload := 0, floatGaps := 0 } :
        WallCounts) :=
  remainingWallPredicate_iff_wallCounts.mp h.counts

/-- The raw/C3 residual list is empty and the four-byte raw-payload image
witness is well formed. -/
theorem raw_payload_residual_closed :
    RawC3WallPredicate ∧
      (Mem.ofRawPayload 9 Zjson.MemoryBridge.witnessRawPayloadSource 1 1).WF :=
  ⟨rawC3WallPredicate_holds,
   Zjson.MemoryBridge.ofRawPayload_WF 9
     Zjson.MemoryBridge.witnessRawPayloadSource 1 1⟩

/-! ## External X3-X5 assumptions -/

/-- The exact named external boundary: the five memory-bridge external
assumptions, coverage of every named external system, and the five-entry
CPython private trust list with open X4/X5 entries and the refuted raw hash. -/
def NamedExternalX3X5Predicate : Prop :=
  Zjson.MemoryBridge.externalAssumptions.length = 5 ∧
  Zjson.MemoryBridge.externalAssumptions.all
      (fun a => decide (a.statement ≠ "")) = true ∧
  (∀ x : Zjson.MemoryBridge.ExternalSystem,
      Zjson.MemoryBridge.externalAssumptions.any
        (fun a => decide (a.system = x)) = true) ∧
  Zjson.CPython.externalBoundary.length = 5 ∧
  Zjson.CPython.externalBoundary.any
      (fun e => decide (e.status = .open)) = true ∧
  Zjson.CPython.externalBoundary.any
      (fun e => decide (e.id = "X4-hash" ∧ e.status = .refuted)) = true ∧
  (Zjson.CPython.externalBoundary.map (fun e => e.id)).Nodup ∧
  Zjson.MemoryBridge.externalAssumptions.any
      (fun a => decide (a.system = .zigCompilerLLVM ∧
        a.statement =
          "the stock Zig compiler and LLVM lower the pinned source to the executed machine code")) =
    true ∧
  Zjson.MemoryBridge.externalAssumptions.any
      (fun a => decide (a.system = .cpythonInterpreter ∧
        a.statement =
          "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline")) =
    true ∧
  Zjson.MemoryBridge.externalAssumptions.any
      (fun a => decide (a.system = .platformAllocatorLibc ∧
        a.statement =
          "malloc/free and the platform allocator satisfy the M1 local allocation and free contract")) =
    true ∧
  Zjson.MemoryBridge.externalAssumptions.any
      (fun a => decide (a.system = .machine ∧
        a.statement =
          "the x86-64 SysV calling convention, pointer encoding and little-endian integer representation hold")) =
    true ∧
  Zjson.MemoryBridge.externalAssumptions.any
      (fun a => decide (a.system = .stockZigTranscription ∧
        a.statement =
          "the audited source text is the pinned stock Zig text with the recorded sha256")) =
    true

theorem namedExternalX3X5Predicate_holds : NamedExternalX3X5Predicate := by
  refine ⟨rfl, Zjson.MemoryBridge.external_statements_nonempty,
    Zjson.MemoryBridge.externalSystems_cover, rfl,
    Zjson.CPython.boundary_has_open_external,
    Zjson.CPython.boundary_hash_refuted,
    Zjson.CPython.boundary_ids_distinct, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The semantic X3-X5 assumptions at the modeled boundary.  Allocator and
owner-grow admissibility are the X5 libc/allocator interface; the CPython
private hypotheses are the X4 interpreter/layout boundary; the boundary
records carry the modeled FFI/allocator contracts and pinned CPython ABI. -/
structure ExternalX3X5Assumptions
    (A : AllocOp) (G : OwnerGrow) (E : Env)
    (B : Zjson.ParserProof.FusedRefinement.BoundaryAssumptions) : Prop where
  named : NamedExternalX3X5Predicate
  x5_allocator : A.Admissible
  x5_owner_grow : G.Admissible
  x4_cpython : PrivateHypotheses E
  x4_boundary_ffi : FFIBoundary.Admissible B.ffi
  x5_boundary_allocator : AllocatorBoundary.Admissible B.allocator
  x4_boundary_abi :
    B.abi = Zjson.ParserProof.FusedRefinement.pinnedCPythonABI

theorem ExternalX3X5Assumptions.layout
    {A : AllocOp} {G : OwnerGrow} {E : Env}
    {B : Zjson.ParserProof.FusedRefinement.BoundaryAssumptions}
    (h : ExternalX3X5Assumptions A G E B) : E.layout.Assumptions :=
  h.x4_cpython.layout

/-- An admissible always-failing owner-grow oracle: every attempt returns the
current memory unchanged as an error. -/
def fallbackOwnerGrow : OwnerGrow :=
  { grow := fun m _ _ _ => .error m }

theorem fallbackOwnerGrow_admissible : fallbackOwnerGrow.Admissible := by
  refine ⟨?_, ?_⟩
  · intro m old len newCap p m' hwf h
    simp [fallbackOwnerGrow] at h
  · intro m old len newCap m' hwf h
    have hm' : m' = m := by simpa [fallbackOwnerGrow] using h.symm
    subst hm'
    refine ⟨hwf, ?_⟩
    cases old with
    | none => rfl
    | some q => intro id _; rfl

/-- A concrete pinned CPython probe environment satisfying the private
hypotheses. -/
def shippedEnv : Env :=
  { layout := CpythonLayout.pinned
    unicodeProbe :=
      { asciiDetected := true, asciiOffset := 40,
        unitsDetected := true, unitsOffset := 56 }
    unicodeOk := by decide
    longProbe :=
      { zeroTag := 1, positiveTag := 8, negativeTag := 10,
        zeroDigit := 0, positiveDigit := 12345, negativeDigit := 12345 }
    longOk := by decide
    bytesResizeReady := true
    privateLinked := true }

theorem witness_shippedPrivateHypotheses : PrivateHypotheses shippedEnv where
  layout := by dsimp [shippedEnv]; decide
  unicode := by dsimp [shippedEnv]; decide
  long := by dsimp [shippedEnv]; decide
  bytesReady := rfl
  privateLinked := rfl

/-- Concrete witness for the full X3-X5 assumption bundle, using the local
M1 allocator, the fallback owner-grow oracle, the pinned CPython environment,
and the empty boundary assumptions. -/
theorem witness_externalX3X5Assumptions :
    ExternalX3X5Assumptions Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      shippedEnv Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions where
  named := namedExternalX3X5Predicate_holds
  x5_allocator := Zjson.MemoryBridge.m1Alloc_admissible
  x5_owner_grow := fallbackOwnerGrow_admissible
  x4_cpython := witness_shippedPrivateHypotheses
  x4_boundary_ffi :=
    Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions.ffi_admissible
  x5_boundary_allocator :=
    Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions.allocator_admissible
  x4_boundary_abi := rfl

/-! ## Modeled allocator and buffer-growth boundary -/

/-- The modeled allocator and buffer-growth safety laws, conditional on an
admissible local allocator and owner-grow oracle. -/
structure ShippedAllocatorBoundarySafety (A : AllocOp) (G : OwnerGrow) : Prop where
  allocator_admissible : A.Admissible
  owner_grow_admissible : G.Admissible
  slice_ok :
    ∀ {m m' : Mem} {elemSize len : Nat} {ptr : Option Ptr},
      m.WF → sliceAlloc A m elemSize len = .ok ptr len m' →
        m'.WF ∧
          (ptr = none → len = 0 ∧ m' = m) ∧
          (∀ p : Ptr, ptr = some p →
            p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
              (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
                c.owner = .zig ∧ c.extent = len * elemSize ∧ c.refs = 0 ∧
                c.borrows = 0) ∧
              (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id))
  slice_fail_unchanged :
    ∀ {m m' : Mem} {elemSize len : Nat},
      sliceAlloc A m elemSize len = .fail m' → m' = m
  scratch_fail_unchanged :
    ∀ {m m' : Mem} {s : ScratchState} {len : Nat},
      scratchEnsure A m s len = .fail m' → m' = m
  scratch_ok :
    ∀ {m m' : Mem} {s s' : ScratchState} {len : Nat} {slot : Option Ptr},
      m.WF → s.WF m → scratchEnsure A m s len = .ok slot s' m' →
        m'.WF ∧ s'.WF m'
  scratch_deinit :
    ∀ {m m' : Mem} {s s' : ScratchState},
      m.WF → s.WF m → scratchDeinit m s = (s', m') →
        m'.WF ∧ s' = ScratchState.empty ∧ s'.WF m'
  sink_grow_fail :
    ∀ {nodeElemSize : Nat} {m m' : Mem} {s : SinkState},
      m.WF → SinkState.WF nodeElemSize s m →
        SinkGrow A nodeElemSize m s (.fail m') →
          m'.WF ∧ m'.cells = m.cells ∧ SinkState.WF nodeElemSize s m'
  sink_grow_ok :
    ∀ {nodeElemSize : Nat} {m m' : Mem} {s s' : SinkState},
      m.WF → SinkState.WF nodeElemSize s m →
        SinkGrow A nodeElemSize m s (.ok s' m') →
          m'.WF ∧ SinkState.WF nodeElemSize s' m' ∧
            s'.nodeCount = s.nodeCount ∧
            s'.cap = (if s.cap = 0 then 64 else s.cap * 2)
  no_owner_ensure_fail :
    ∀ {m m' : Mem} {b : BufferState} {extra : Nat},
      m.WF → BufferState.ZigWF m b →
        NoOwnerEnsure A m b extra (.fail m') →
          m'.WF ∧ m'.cells = m.cells ∧ BufferState.ZigWF m' b
  no_owner_ensure_ok :
    ∀ {m m' : Mem} {b b' : BufferState} {extra : Nat},
      m.WF → BufferState.ZigWF m b →
        NoOwnerEnsure A m b extra (.ok b' m') →
          m'.WF ∧ BufferState.ZigWF m' b' ∧ b'.len = b.len
  owner_ensure_fail :
    ∀ {m m' : Mem} {b : BufferState} {extra : Nat},
      m.WF → OwnerEnsure G m b extra (.fail m') →
        m'.WF ∧
          (match b.heap with
           | none => m'.cells = m.cells
           | some old => ∀ id : AllocId, id ≠ old.prov.id →
               m'.cells id = m.cells id)
  owner_ensure_ok :
    ∀ {m m' : Mem} {b b' : BufferState} {extra : Nat},
      m.WF → BufferState.OwnerWF m b →
        OwnerEnsure G m b extra (.ok b' m') →
          m'.WF ∧ BufferState.OwnerWF m' b' ∧ b'.len = b.len

theorem shipped_allocator_boundary_safety
    {A : AllocOp} {G : OwnerGrow} (hA : A.Admissible) (hG : G.Admissible) :
    ShippedAllocatorBoundarySafety A G where
  allocator_admissible := hA
  owner_grow_admissible := hG
  slice_ok := by
    intro m m' elemSize len ptr hwf h
    exact Zjson.MemoryBridge.sliceAlloc_ok_spec hA hwf h
  slice_fail_unchanged := by
    intro m m' elemSize len h
    exact Zjson.MemoryBridge.sliceAlloc_fail_unchanged h
  scratch_fail_unchanged := by
    intro m m' s len h
    exact Zjson.MemoryBridge.scratchEnsure_fail_unchanged h
  scratch_ok := by
    intro m m' s s' len slot hwf hswf h
    obtain ⟨hwf', hswf', _⟩ :=
      Zjson.MemoryBridge.scratchEnsure_ok_spec hA hwf hswf h
    exact ⟨hwf', hswf'⟩
  scratch_deinit := by
    intro m m' s s' hwf hswf h
    obtain ⟨hwf', hs', hswf', _⟩ :=
      Zjson.MemoryBridge.scratchDeinit_spec hwf hswf h
    exact ⟨hwf', hs', hswf'⟩
  sink_grow_fail := by
    intro nodeElemSize m m' s hwf hs h
    exact Zjson.MemoryBridge.sinkGrow_fail_spec hA hwf hs h
  sink_grow_ok := by
    intro nodeElemSize m m' s s' hwf hs h
    exact Zjson.MemoryBridge.sinkGrow_ok_spec hA hwf hs h
  no_owner_ensure_fail := by
    intro m m' b extra hwf hb h
    exact Zjson.MemoryBridge.noOwnerEnsure_fail_spec hA hwf hb h
  no_owner_ensure_ok := by
    intro m m' b b' extra hwf hb h
    exact Zjson.MemoryBridge.noOwnerEnsure_ok_spec hA hwf hb h
  owner_ensure_fail := by
    intro m m' b extra hwf h
    exact Zjson.MemoryBridge.ownerEnsure_fail_spec hG hwf h
  owner_ensure_ok := by
    intro m m' b b' extra hwf hb h
    exact Zjson.MemoryBridge.ownerEnsure_ok_spec hG hwf hb h

theorem witness_allocator_boundary_safety :
    ShippedAllocatorBoundarySafety Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow :=
  shipped_allocator_boundary_safety Zjson.MemoryBridge.m1Alloc_admissible
    fallbackOwnerGrow_admissible

/-! ## Modeled CPython boundary -/

/-- The modeled CPython allocation, refcount, private-resize, buffer-protocol,
and unique-token release safety laws, conditional on the private CPython
hypotheses. -/
structure ShippedCPythonBoundarySafety (S : Singletons) (E : Env) : Prop where
  private_hyps : PrivateHypotheses E
  layout : E.layout.Assumptions
  alloc_error_unchanged :
    ∀ {s t : Invocation} {r : ApiResult} {e : PyErr},
      AllocErrPost s r e t →
        r = .null ∧ t.heap = s.heap ∧ t.heap.objects = s.heap.objects ∧
          t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = some e
  alloc_fresh :
    ∀ {s t : Invocation} {k : PyObject} {r : ApiResult},
      AllocPost s k r t →
        ∃ o, r = .newRef o ∧ t.heap.lookup o = some ⟨k, 1, false⟩ ∧
          ∀ x, x ≠ o → t.heap.lookup x = s.heap.lookup x
  resize_discard_safe :
    ∀ {s : Invocation} {o : ObjId} {bt : Bytes},
      Invocation.Safe S s → CellIs s o (.bytes bt) →
        o ∈ s.owned → o ∉ s.borrowed → Invocation.Unshared s o →
          Invocation.Safe S (s.resizeDiscard o)
  resize_ok_safe :
    ∀ {s t : Invocation} {o : ObjId} {n : Int},
      Invocation.Safe S s → PrivateBytesPre E s o n →
        Zjson.MemoryBridge.ResizeOk E s t o n →
          Invocation.Safe S t ∧ t.owned = s.owned ∧
            t.borrowed = s.borrowed ∧ t.err = s.err
  resize_error_forgets :
    ∀ {s t : Invocation} {o : ObjId} {n : Int} {e : PyErr},
      Invocation.Safe S s → PrivateBytesPre E s o n →
        (∀ x, x ∈ e.value.toList ++ e.traceback.toList →
          (s.heap.eraseId o).live x = true) →
        o ∉ e.value.toList ++ e.traceback.toList →
        Zjson.MemoryBridge.ResizeErr E s t o n e →
          Invocation.Safe S t ∧ o ∉ t.owned ∧ o ∉ t.borrowed ∧
            t.heap.live o = false ∧ o ∉ t.errRefs
  buffer_roundtrip :
    ∀ {s : Invocation} {o : ObjId} {c : HeapObject},
      Heap.WellFormed S s.heap → s.heap.lookup o = some c →
        c.immortal = false → o ∉ s.owned →
          ((s.acquire o).release o).heap.lookup o = some c ∧
            ((s.acquire o).release o).owned = s.owned ∧
            ((s.acquire o).release o).borrowed =
              List.removeId s.borrowed o
  release_no_dangling :
    ∀ {s : Invocation} {o : ObjId},
      Invocation.Safe S s → o ∈ s.owned → o ∉ s.errRefs →
        o ∉ (s.release o).owned ∧ o ∉ (s.release o).borrowed ∧
          o ∉ (s.release o).errRefs ∧
          ∀ x, x ∈ (s.release o).owned → x ≠ o
  buffer_pair_safe :
    ∀ {s t u : Invocation} {o : ObjId} {tok flags : Int}
      {r : ApiResult} {out : List Arg} {vp : Int}
      {r' : ApiResult} {out' : List Arg},
      Invocation.Safe S s → BufferInvariant s →
      (objectGetBuffer E).pre s [.obj (some o), .num tok, .num flags] →
      (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags]
        r out t →
      (bufferRelease E).pre t [.num vp] →
      (bufferRelease E).postOk t [.num vp] r' out' u →
      BufferReleaseCompatible t vp.toNat →
        Invocation.Safe S u ∧ BufferInvariant u
  token_release_exact :
    ∀ {s : Invocation} {tok : Nat} {b : BufferExport},
      s.tokensNodup → lookupBufferToken s tok = some b →
        b.viewObj ∈ s.owned →
          (s.releaseBufferToken tok).tokensNodup ∧
            b ∉ (s.releaseBufferToken tok).buffers ∧
            (s.releaseBufferToken tok).owned =
              s.owned.removeFirstOwned b.viewObj

theorem shipped_cpython_boundary_safety
    {S : Singletons} {E : Env} (hpriv : PrivateHypotheses E) :
    ShippedCPythonBoundarySafety S E where
  private_hyps := hpriv
  layout := hpriv.layout
  alloc_error_unchanged := by
    intro s t r e h
    exact Zjson.CPython.AllocErrPost.unchanged h
  alloc_fresh := by
    intro s t k r h
    exact Zjson.CPython.AllocPost.fresh_lookup h
  resize_discard_safe := by
    intro s o bt hsafe hcell hown hbor hun
    exact Zjson.CPython.resizeDiscard_safe hsafe hcell hown hbor hun
  resize_ok_safe := by
    intro s t o n hsafe hpre hpost
    exact Zjson.MemoryBridge.bytesSink_resize_ok_safe hsafe hpre hpost
  resize_error_forgets := by
    intro s t o n e hsafe hpre hlive hne hpost
    exact Zjson.MemoryBridge.bytesSink_resize_fail_forgets
      hsafe hpre hlive hne hpost
  buffer_roundtrip := by
    intro s o c hwf hl himm hown
    exact Zjson.CPython.buffer_roundtrip hwf hl himm hown
  release_no_dangling := by
    intro s o hsafe hown herr
    exact Zjson.CPython.release_no_dangling hsafe hown herr
  buffer_pair_safe := by
    intro s t u o tok flags r out vp r' out' hsafe hinv hpreG hpostG
      hpreR hpostR hcomp
    exact Zjson.CPython.getBuffer_release_safe
      hsafe hinv hpreG hpostG hpreR hpostR hcomp
  token_release_exact := by
    intro s tok b hnd htok hown
    have hex := Zjson.MemoryBridge.bufferRelease_exact_single_record
      hnd htok hown
    exact ⟨Zjson.MemoryBridge.releaseBufferToken_preserves_tokensNodup hnd,
      hex.2.2.1, hex.2.2.2.2.2.1⟩

theorem witness_cpython_boundary_safety (S : Singletons) :
    ShippedCPythonBoundarySafety S shippedEnv :=
  shipped_cpython_boundary_safety witness_shippedPrivateHypotheses

/-! ## Input-buffer boundary and concrete C3 image -/

/-- The concrete payload-image boundary satisfies both `InputOps.Admissible`
and the clause-named C3 interface, and the two interfaces are equivalent. -/
theorem shipped_input_boundary_bridge :
    (∀ kindOf : ObjId → InputKind,
      (imageOps kindOf).Admissible ∧
        C3StrengthenedPostClauses (imageOps kindOf)) ∧
    (∀ {ops : InputOps},
      C3StrengthenedPostClauses ops ↔ ops.Admissible) := by
  constructor
  · intro kindOf
    exact imageOps_c3_bridge kindOf
  · intro ops
    exact ⟨inputOps_admissible_of_c3_clauses,
      c3_clauses_of_inputOps_admissible⟩

/-- The input-buffer refusal path preserves the caller input and static empty
cells. -/
theorem shipped_docView_fail_preserves
    {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m m' : Mem} {why : DocFail}
    (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .fail why m') :
    m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty :=
  docView_fail_preserves_input hops hempty hinput hdist hres

/-- The deferred buffer release discharges exactly one acquired borrow and a
second release is refused when the restored borrow count is zero. -/
theorem shipped_docview_release_once
    {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m m1 : Mem} {view : DocView}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .ok view m1)
    (htok : ∃ tok, view.buffer = some tok) :
    ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
      view.buffer = some tok ∧ tok = o ∧
        docViewDeinit ops view m1 = some m2 ∧ m2.WF ∧
        m1.cells o.prov.id = some (addBorrow c0) ∧
        m2.cells o.prov.id = some c0 ∧
        (c0.borrows = 0 → docViewDeinit ops view m2 = none) :=
  docView_release_once hops hwf hempty hinput hdist hres htok

/-- The shipped loads boundary fault-freedom bundle at the existing
`InputOps.Admissible` and `ParserAdmissible` contract boundary. -/
theorem shipped_fusedBoundary_fault_free
    {ops : InputOps} (hops : ops.Admissible)
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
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
  fusedBoundary_fault_free hops hrun hwf hempty hinput hdist

/-- Non-vacuity witness for the input boundary: the concrete sample memoryview
trace runs the full fused boundary and leaves a well-formed memory. -/
theorem witness_shipped_fusedBoundary :
    ∃ res m' view,
      fusedBoundary (sampleOps .memoryView) witnessParser
        witnessEmptyPtr witnessMem witnessInputPtr = some (res, m', view) ∧
        m'.WF := by
  obtain ⟨res, m', view, hrun, hwf, _⟩ :=
    fusedBoundary_fault_free (sampleOps_admissible .memoryView)
      witnessParser_admissible witnessMem_WF witnessEmpty witnessInputLive
      witnessDistinct
  exact ⟨res, m', view, hrun, hwf⟩

/-- Discharging a list of owned occurrences under multiplicity safety removes
exactly those occurrences and leaves no over-released id owned. -/
theorem shipped_releaseOneAll_no_double_release
    {S : Singletons} {s : Invocation} {ids : List ObjId}
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ o, ids.occurs o ≤ s.owned.occurs o)
    (herr : ∀ o ∈ ids, o ∉ s.errRefs) :
    Invocation.MultiSafe S (releaseOneAll s ids) ∧
      (∀ o, (releaseOneAll s ids).owned.occurs o =
        s.owned.occurs o - ids.occurs o) ∧
      (∀ o, ids.occurs o = s.owned.occurs o →
        o ∉ (releaseOneAll s ids).owned) :=
  Zjson.MemoryBridge.releaseOneAll_no_double_release hs hcount herr

/-- The bytes-sink cleanup releases a live owned slot exactly once and is
idempotent on an already-cleared slot. -/
theorem shipped_bytesSink_cleanup_release_once
    {S : Singletons} {s : Invocation} {sink : BytesSink}
    (hs : Invocation.Safe S s) (hrel : sink.Releaseable s) :
    Invocation.Safe S (sinkRelease s sink).1 ∧
      (sinkRelease s sink).2.obj = none ∧
      sinkRelease (sinkRelease s sink).1 (sinkRelease s sink).2 =
        sinkRelease s sink :=
  Zjson.MemoryBridge.sinkRelease_safe hs hrel

/-! ## Shipped parser source-run safety -/

/-- Every accepted outcome of the concrete shipped parser source run preserves
the parser invariant: well-formed M1 memory, the fused DOM invariant, and
multiplicity-safe CPython ownership. -/
theorem shippedParserSourceRun_ok_invariant (bs : Bytes) {t : ParserState}
    (h : shippedParserSourceRun bs = .ok t) :
    t.mem.WF ∧ FusedDomInv sampleSingletons t.mem t.snk ∧
      Invocation.MultiSafe sampleSingletons t.snk.base.refs.inv := by
  have hc := (shippedParserSourceRun_contract bs).1
  rw [h] at hc
  have hinv : ParserInv sampleSingletons t := by
    simpa [ScanOutcome.state] using hc.inv
  exact ⟨hinv.dom.wf, hinv.dom, hinv.dom.valid.1.1⟩

/-- Every error outcome of the concrete shipped parser source run preserves the
same parser, memory and ownership invariant. -/
theorem shippedParserSourceRun_error_invariant (bs : Bytes) {t : ParserState}
    {e : Zjson.ParserProof.FusedRefinement.ScanError}
    (h : shippedParserSourceRun bs = .error t e) :
    t.mem.WF ∧ FusedDomInv sampleSingletons t.mem t.snk ∧
      Invocation.MultiSafe sampleSingletons t.snk.base.refs.inv := by
  have hc := (shippedParserSourceRun_contract bs).1
  rw [h] at hc
  have hinv : ParserInv sampleSingletons t := by
    simpa [ScanOutcome.state] using hc.inv
  exact ⟨hinv.dom.wf, hinv.dom, hinv.dom.valid.1.1⟩

/-- Shipped parser source-run consequences: the C15 run contract, fuel
adequacy, total document/verdict agreement on BOM-free documents, the memory
and ownership invariant on every outcome, and the P25 unconditional tinyAccept
agreement.  No Z0 `Program` or `RefinesSource` premise appears. -/
structure ShippedParserSourceSafety : Prop where
  run_contract : ∀ bs : Bytes,
    ParserRunComposedOutcome sampleSingletons
        (shippedParserSourceInitialState bs) (shippedParserSourceRun bs) ∧
      (∀ t, shippedParserSourceRun bs = .ok t →
        t.cacheOn = parserCacheUsable (shippedParserSourceInitialState bs) ∧
          t.i = (shippedParserSourceInitialState bs).n ∧
          t.refusal = (shippedParserSourceInitialState bs).refusal) ∧
      (∀ t e, shippedParserSourceRun bs = .error t e →
        t.cacheOn = parserCacheUsable (shippedParserSourceInitialState bs) ∧
          (e ≠ .refused →
            t.refusal = (shippedParserSourceInitialState bs).refusal)) ∧
      ParserOutcomeNotOutOfFuel (shippedParserSourceRun bs)
  fuel_adequate : ∀ bs : Bytes,
    ∃ r : ScanOutcome ParserState,
      shippedParserSourceRun bs = r ∧ ParserOutcomeNotOutOfFuel r
  entry_agreement_total : ∀ bs : Bytes, ¬ HasBOMB bs →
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
  ok_invariant : ∀ (bs : Bytes) {t : ParserState},
    shippedParserSourceRun bs = .ok t →
      t.mem.WF ∧ FusedDomInv sampleSingletons t.mem t.snk ∧
        Invocation.MultiSafe sampleSingletons t.snk.base.refs.inv
  error_invariant : ∀ (bs : Bytes) {t : ParserState}
    {e : Zjson.ParserProof.FusedRefinement.ScanError},
    shippedParserSourceRun bs = .error t e →
      t.mem.WF ∧ FusedDomInv sampleSingletons t.mem t.snk ∧
        Invocation.MultiSafe sampleSingletons t.snk.base.refs.inv
  tiny_accept_agreement : ∀ (bs : List UInt8) (v : Value),
    Zjson.ParserProof.ModelFused.tinyAccept (ByteString.literal bs) = some v →
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v

theorem shippedParserSourceSafety : ShippedParserSourceSafety where
  run_contract := shippedRefinementInterface_witness.source.parser.run_contract
  fuel_adequate := shippedRefinementInterface_witness.source.parser.fuel_adequate
  entry_agreement_total :=
    shippedRefinementInterface_witness.source.parser.entry_agreement_total
  ok_invariant := by
    intro bs t h
    exact shippedParserSourceRun_ok_invariant bs h
  error_invariant := by
    intro bs t e h
    exact shippedParserSourceRun_error_invariant bs h
  tiny_accept_agreement :=
    shippedRefinementInterface_witness.source.parser.tiny_accept_agreement

/-! ## Memory hazard families -/

/-- No-use-after-free consequences over the M1 model and the CPython reference
invocation. -/
structure NoUseAfterFree (S : Singletons) : Prop where
  m1_freed_load_fault :
    ∀ {m m' : Mem} {p : Ptr} {i : Nat},
      m.free? p = .ok m' → p.load? m' i = .error .deadAllocation
  m1_freed_store_fault :
    ∀ {m m' : Mem} {p : Ptr} {i v : Nat},
      p.isConst = false → m.free? p = .ok m' →
        p.store? m' i v = .error .deadAllocation
  cpython_step_safe :
    ∀ {s s' : Invocation},
      Invocation.Safe S s → Step s s' → Invocation.Safe S s'
  cpython_step_references_live :
    ∀ {s s' : Invocation},
      Invocation.Safe S s → Step s s' →
        (∀ o, o ∈ s'.owned → s'.heap.live o = true) ∧
        (∀ o, o ∈ s'.borrowed → s'.heap.live o = true) ∧
        (∀ o, o ∈ s'.errRefs → s'.heap.live o = true) ∧
        (∀ e, e ∈ s'.heap →
          e.2.obj.children.all (fun c => s'.heap.live c) = true) ∧
        (∀ e, e ∈ s'.heap →
          e.2.obj.dictEntries.all (fun p =>
            s'.heap.live p.1 && s'.heap.live p.2) = true) ∧
        (∀ e, e ∈ s'.heap →
          (e.2.obj.dictEntries.map Prod.fst).Nodup) ∧
        (∀ e, e ∈ s'.heap →
          s'.heap.keysDistinct e.2.obj.dictEntries = true)
  cpython_freed_sole_reference :
    ∀ {s s' : Invocation} {x : ObjId},
      Invocation.Safe S s → Step s s' →
        s.heap.live x = true → s'.heap.live x = false →
          s.heap.edgeCount x = 0 ∧ x ∈ s.owned ∧
            x ∉ s.borrowed ∧ x ∉ s.errRefs
  cpython_release_other_live :
    ∀ {s : Invocation} {o x : ObjId},
      x ≠ o → (s.release o).heap.live x = s.heap.live x
  cpython_releaseAll_preserves_live :
    ∀ {s : Invocation} {x : ObjId},
      s.heap.live x = true → x ∉ s.owned →
        s.releaseAll.heap.live x = true
  cpython_success_return_leak_free :
    ∀ {s : Invocation} {r : ObjId},
      Invocation.Safe S s → r ∈ s.owned →
        (∀ o, o ∈ s.owned → o ≠ r → o ∉ s.errRefs) →
          Invocation.Safe S (s.releaseAllBut r) ∧
            (s.releaseAllBut r).owned = [r] ∧
            (s.releaseAllBut r).heap.live r = true
  cpython_error_return_leak_free :
    ∀ {s : Invocation},
      Invocation.Safe S s →
        (∀ o, o ∈ s.owned → o ∉ s.errRefs) →
          Invocation.Safe S s.releaseAll ∧
            s.releaseAll.owned = [] ∧
            s.releaseAll.exceptionRefsLive

theorem noUseAfterFree (S : Singletons) : NoUseAfterFree S where
  m1_freed_load_fault := by
    intro m m' p i h
    exact Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_after_free h
  m1_freed_store_fault := by
    intro m m' p i v hc h
    exact Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_after_free hc h
  cpython_step_safe := by
    intro s s' hsafe hstep
    exact Step.wellFormed hsafe hstep
  cpython_step_references_live := by
    intro s s' hsafe hstep
    exact Step.references_live hsafe hstep
  cpython_freed_sole_reference := by
    intro s s' x hsafe hstep hlive hnow
    exact Step.freed_sole_reference hsafe hstep hlive hnow
  cpython_release_other_live := by
    intro s o x hne
    exact release_live_of_ne hne
  cpython_releaseAll_preserves_live := by
    intro s x hlive hown
    exact releaseAll_preserves_live hlive hown
  cpython_success_return_leak_free := by
    intro s r hsafe hr herr
    exact successReturn_leakFree hsafe hr herr
  cpython_error_return_leak_free := by
    intro s hsafe herr
    exact errorReturn_leakFree hsafe herr

/-- No-double-free consequences over the M1 model and the shipped CPython
release/sink cleanup paths. -/
structure NoDoubleFree (S : Singletons) : Prop where
  m1_free_free_doubleFree :
    ∀ {m m' : Mem} {p : Ptr},
      m.WF → m.free? p = .ok m' → m'.free? p = .error .doubleFree
  m1_free_after_realloc_invalid :
    ∀ {m m' m'' : Mem} {p q : Ptr} {extent : Nat} {owner : Owner},
      m.WF → m.free? p = .ok m' →
        m'.alloc extent owner = (q, m'') → q.prov.id = p.prov.id →
          m''.free? p = .error .invalidFree
  releaseOneAll_no_double_release :
    ∀ {s : Invocation} {ids : List ObjId},
      Invocation.MultiSafe S s →
      (∀ o, ids.occurs o ≤ s.owned.occurs o) →
      (∀ o ∈ ids, o ∉ s.errRefs) →
        Invocation.MultiSafe S (releaseOneAll s ids) ∧
          (∀ o, (releaseOneAll s ids).owned.occurs o =
            s.owned.occurs o - ids.occurs o) ∧
          (∀ o, ids.occurs o = s.owned.occurs o →
            o ∉ (releaseOneAll s ids).owned)
  bytesSink_cleanup_release_once :
    ∀ {s : Invocation} {sink : BytesSink},
      Invocation.Safe S s → sink.Releaseable s →
        Invocation.Safe S (sinkRelease s sink).1 ∧
          (sinkRelease s sink).2.obj = none ∧
          sinkRelease (sinkRelease s sink).1 (sinkRelease s sink).2 =
            sinkRelease s sink ∧
          (∀ o : ObjId, sink.obj = some o →
            o ∈ s.owned ∧ o ∉ s.errRefs ∧
              (sinkRelease s sink).1.owned.occurs o = s.owned.occurs o - 1 ∧
              o ∉ (sinkRelease s sink).1.owned)

theorem noDoubleFree (S : Singletons) : NoDoubleFree S where
  m1_free_free_doubleFree := by
    intro m m' p hwf h
    exact Mem.free_free_doubleFree hwf h
  m1_free_after_realloc_invalid := by
    intro m m' m'' p q extent owner hwf h1 ha hid
    exact Mem.free_after_realloc_invalid hwf h1 ha hid
  releaseOneAll_no_double_release := by
    intro s ids hs hcount herr
    exact Zjson.MemoryBridge.releaseOneAll_no_double_release hs hcount herr
  bytesSink_cleanup_release_once := by
    intro s sink hs hrel
    exact Zjson.MemoryBridge.bytesSink_cleanup_release_once hs hrel

/-- No-out-of-bounds consequences over the M1 pointer model: readable elements
load, writable elements store, and out-of-bounds access faults. -/
structure NoOutOfBounds : Prop where
  readable_load :
    ∀ {m : Mem} {p : Ptr} {i : Nat},
      p.Readable m i → ∃ n : Nat, p.load? m i = .ok n
  writable_store :
    ∀ {m : Mem} {p : Ptr} {i v : Nat},
      p.Writable m i → ∃ m' : Mem, p.store? m i v = .ok m'
  load_oob_fault :
    ∀ {m : Mem} {p : Ptr} {c : Cell} {i : Nat},
      m.cells p.prov.id = some c → c.gen = p.prov.gen →
        c.extent < p.offset + i * p.width + p.width →
          p.load? m i = .error .outOfBounds
  store_oob_fault :
    ∀ {m : Mem} {p : Ptr} {c : Cell} {i v : Nat},
      m.cells p.prov.id = some c → c.gen = p.prov.gen →
        p.isConst = false →
        c.extent < p.offset + i * p.width + p.width →
          p.store? m i v = .error .outOfBounds

theorem noOutOfBounds : NoOutOfBounds where
  readable_load := by
    intro m p i h
    exact Ptr.readable_load h
  writable_store := by
    intro m p i v h
    exact Ptr.writable_store h
  load_oob_fault := by
    intro m p c i hl hgen hb
    exact Ptr.load_oob hl hgen hb
  store_oob_fault := by
    intro m p c i v hl hgen hc hb
    exact Ptr.store_oob hl hgen hc hb

/-- No-invalid-free consequences over the M1 free operation, the caller input
and static cells, and the explicit boundary allocator contract. -/
structure NoInvalidFree (B : BoundaryAssumptions) : Prop where
  free_ok_shape :
    ∀ {m m' : Mem} {p : Ptr}, m.free? p = .ok m' →
      ∃ c : Cell, m.cells p.prov.id = some c ∧
        c.gen = p.prov.gen ∧ c.owner = .zig ∧ c.refs = 0 ∧
        c.borrows = 0 ∧ p.offset = 0 ∧ p.borrowed = false ∧
        m' = { (m.eraseCell p.prov.id) with
               freeList := p.prov.id :: m.freeList }
  free_offset_invalid :
    ∀ {m : Mem} {p : Ptr}, p.offset ≠ 0 →
      m.free? p = .error .invalidFree
  free_borrowed_foreign :
    ∀ {m : Mem} {p : Ptr}, p.offset = 0 → p.borrowed = true →
      m.free? p = .error .foreignFree
  free_stale_invalid :
    ∀ {m : Mem} {p : Ptr} {c : Cell},
      m.cells p.prov.id = some c → c.gen ≠ p.prov.gen →
        p.offset = 0 → p.borrowed = false →
          m.free? p = .error .invalidFree
  free_foreign :
    ∀ {m : Mem} {p : Ptr} {c : Cell},
      m.cells p.prov.id = some c → c.gen = p.prov.gen →
        c.owner ≠ .zig → p.offset = 0 → p.borrowed = false →
          m.free? p = .error .foreignFree
  free_still_owned :
    ∀ {m : Mem} {p : Ptr} {c : Cell},
      m.cells p.prov.id = some c → c.gen = p.prov.gen →
        c.owner = .zig → c.refs ≠ 0 → p.offset = 0 →
        p.borrowed = false → m.free? p = .error .stillOwned
  free_still_borrowed :
    ∀ {m : Mem} {p : Ptr} {c : Cell},
      m.cells p.prov.id = some c → c.gen = p.prov.gen →
        c.owner = .zig → c.refs = 0 → c.borrows ≠ 0 →
        p.offset = 0 → p.borrowed = false →
          m.free? p = .error .stillBorrowed
  free_doubleFree :
    ∀ {m : Mem} {p : Ptr},
      m.cells p.prov.id = none →
        m.freeList.contains p.prov.id = true →
          m.gens p.prov.id = p.prov.gen →
            p.offset = 0 → p.borrowed = false →
              m.free? p = .error .doubleFree
  input_cell_not_freeable :
    ∀ {m : Mem} {o : Ptr}, InputLive m o →
      ∀ {c : Cell}, m.cells o.prov.id = some c → c.owner ≠ .zig →
        ∃ f : Fault, m.free? o = .error f
  static_empty_not_freeable :
    ∀ {m : Mem} {empty : Ptr},
      StaticEmpty m empty → ∃ f : Fault, m.free? empty = .error f
  allocator_free_sound :
    ∀ {m : Mem} {p : Ptr} {m' : Mem},
      m.WF → B.allocator.free m p = some m' → m.free? p = .ok m'

theorem noInvalidFree (B : BoundaryAssumptions) : NoInvalidFree B where
  free_ok_shape := by
    intro m m' p h
    exact Mem.free?_ok_shape h
  free_offset_invalid := by
    intro m p h
    exact Mem.free?_offset h
  free_borrowed_foreign := by
    intro m p hoff hbor
    exact Mem.free?_borrowedPtr hoff hbor
  free_stale_invalid := by
    intro m p c hl hgen hoff hbor
    exact Mem.free?_stale hl hgen hoff hbor
  free_foreign := by
    intro m p c hl hgen hown hoff hbor
    exact Mem.free?_foreign hl hgen hown hoff hbor
  free_still_owned := by
    intro m p c hl hgen hown hrefs hoff hbor
    exact Mem.free?_stillOwned hl hgen hown hrefs hoff hbor
  free_still_borrowed := by
    intro m p c hl hgen hown hrefs hbor hoff hborp
    exact Mem.free?_stillBorrowed hl hgen hown hrefs hbor hoff hborp
  free_doubleFree := by
    intro m p hl hmem hgens hoff hbor
    exact Mem.free?_doubleFree hl hmem hgens hoff hbor
  input_cell_not_freeable := by
    intro m o hinput c hc hown
    exact Zjson.MemoryBridge.inputCell_not_freeable hinput hc hown
  static_empty_not_freeable := by
    intro m empty hempty
    exact Zjson.MemoryBridge.staticEmpty_not_freeable hempty
  allocator_free_sound := by
    intro m p m' hwf hfree
    exact B.allocator_admissible.2 m p m' hwf hfree

/-! ## Shipped loads boundary consequences -/

/-- Memory-side consequences of the shipped loads boundary: the descriptor-
aware payload image and the witness-qualified materialize parser preserve
well-formedness and pre-existing cells; the input and static cells remain
non-freeable; `docView` failure preserves cells and its deferred release
discharges exactly one borrow; and the Unicode/dict/C3 carriers hold. -/
structure ShippedLoadsBoundarySafety : Prop where
  memory_carrier_shipped :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
      (u : Utf8CheckOp),
      MemoryCarrierComponents (imageOpsWith kindOf descOf)
        (witnessMaterializeRun u)
  loads_boundary_fault_free :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
      (u : Utf8CheckOp) {empty o : Ptr} {m : Mem},
      m.WF → StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
          ∃ res m' view,
            fusedBoundary (imageOpsWith kindOf descOf)
                (witnessMaterializeRun u) empty m o =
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
              ∀ i, i < v.span.len → v.span.ptr.Readable m' i)
  docview_fail_preserves :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
      {empty o : Ptr} {m m' : Mem} {why : DocFail},
      StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
        docView (imageOpsWith kindOf descOf) empty m o = .fail why m' →
          m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty
  docview_release_once :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
      {empty o : Ptr} {m m1 : Mem} {view : DocView},
      m.WF → StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
        docView (imageOpsWith kindOf descOf) empty m o = .ok view m1 →
        (∃ tok, view.buffer = some tok) →
          ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
            view.buffer = some tok ∧ tok = o ∧
              docViewDeinit (imageOpsWith kindOf descOf) view m1 =
                some m2 ∧
              m2.WF ∧
              m1.cells o.prov.id = some (addBorrow c0) ∧
              m2.cells o.prov.id = some c0 ∧
              (c0.borrows = 0 →
                docViewDeinit (imageOpsWith kindOf descOf) view m2 = none)
  image_ops_bridge :
    ∀ kindOf : Zjson.CPython.ObjId → InputKind,
      (imageOps kindOf).Admissible ∧
        C3StrengthenedPostClauses (imageOps kindOf)
  image_ops_with_bridge :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor),
      (imageOpsWith kindOf descOf).Admissible ∧
        C3StrengthenedPostClauses (imageOpsWith kindOf descOf)
  unicode_write_bounds :
    ∀ {L : Zjson.CPython.PyUnicodeLayout} {m : Mem} {p : Ptr} {len : Nat},
      L.Assumptions →
      UnicodeStorageAt L m p L.asciiHeaderSize 1 len →
        ∀ k, k < len → BytesWritable m p (L.asciiHeaderSize + k) 1
  unicode_compact_bounds :
    ∀ {L : Zjson.CPython.PyUnicodeLayout} {m : Mem} {p : Ptr}
      {nchars unitSize : Nat},
      UnicodeStorageAt L m p L.compactHeaderSize unitSize nchars →
        ∀ o, o < nchars → ∀ j, j < unitSize →
          BytesWritable m p (L.compactHeaderSize + o * unitSize + j) 1
  unicode_new_failure_no_write :
    ∀ {E : Zjson.CPython.Env} {s t : Zjson.CPython.Invocation}
      {size maxchar : Int} {r : Zjson.CPython.ApiResult}
      {out : List Zjson.CPython.Arg} {e : Zjson.CPython.PyErr},
      (Zjson.CPython.unicodeNew E).postErr s
          [.num size, .num maxchar] r out e t →
        e = ⟨.memory, "PyUnicode_New", none, none⟩ ∧ t = s.raise e
  dict_insert_multiSafe :
    ∀ {S : Singletons} {s : Invocation} {d k v : ObjId}
      {es : List (ObjId × ObjId)} {c : HeapObject},
      Invocation.MultiSafe S s → s.heap.lookup d = some c →
        c.obj = .dict es → s.heap.live k = true → s.heap.live v = true →
        ((es ++ [(k, v)]).map Prod.fst).Nodup →
        s.heap.keysDistinct (es ++ [(k, v)]) = true →
          Invocation.MultiSafe S (s.dictInsert d k v)
  c3_interface_equiv :
    ∀ {q : InputOps}, C3StrengthenedPostClauses q ↔ q.Admissible
  memory_bridge_component_certificates : MemoryBridgeComponentCertificates
  parser_frame_certificate : ShippedParserFrameCertificate

theorem shippedLoadsBoundarySafety : ShippedLoadsBoundarySafety where
  memory_carrier_shipped := by
    intro kindOf descOf u
    exact shippedRefinementInterface_witness.source.memory.shipped_memory_carrier
      kindOf descOf u
  loads_boundary_fault_free := by
    intro kindOf descOf u empty o m hwf hempty hinput hdist
    exact ShippedRefinementInterface.materialize_boundary_fault_free
      shippedRefinementInterface_witness kindOf descOf u hwf hempty hinput hdist
  docview_fail_preserves := by
    intro kindOf descOf empty o m m' why hempty hinput hdist hres
    exact imageOpsWith_docView_fail_preserves kindOf descOf
      hempty hinput hdist hres
  docview_release_once := by
    intro kindOf descOf empty o m m1 view hwf hempty hinput hdist hres htok
    exact imageOpsWith_docView_release_once kindOf descOf
      hwf hempty hinput hdist hres htok
  image_ops_bridge := by
    intro kindOf
    exact imageOps_c3_bridge kindOf
  image_ops_with_bridge := by
    intro kindOf descOf
    exact imageOpsWith_c3_bridge kindOf descOf
  unicode_write_bounds := by
    intro L m p len hL hs k hk
    exact Zjson.MemoryBridge.newAsciiString_write_bounds hL hs k hk
  unicode_compact_bounds := by
    intro L m p nchars unitSize hs o ho j hj
    exact Zjson.MemoryBridge.newUnicodeKnown_write_bounds hs o ho j hj
  unicode_new_failure_no_write := by
    intro E s t size maxchar r out e hpost
    exact Zjson.MemoryBridge.unicodeNew_failure_no_write hpost
  dict_insert_multiSafe := by
    intro S s d k v es c hs hd hc hk hv hkeys hdistinct
    exact Zjson.MemoryBridge.dictInsert_multiSafe
      hs hd hc hk hv hkeys hdistinct
  c3_interface_equiv := by
    intro q
    exact ⟨Zjson.MemoryBridge.inputOps_admissible_of_c3_clauses,
      Zjson.MemoryBridge.c3_clauses_of_inputOps_admissible⟩
  memory_bridge_component_certificates := memoryBridgeComponentCertificates
  parser_frame_certificate := shippedParserFrame_certificate

/-! ## Unconditional shipped memory-safety claims and certificate -/

/-- The consequence bundle of the unconditional shipped memory-safety theorem:
allocator/buffer-growth and CPython/refcount safety under the explicit X3-X5
assumptions, the four hazard families, shipped parser/materialize source
carriers, shipped loads boundary safety, M6/M7 components and the E5 shipped
encoder carrier. -/
structure ShippedMemorySafetyClaims
    (S : Singletons) (E : Env) (A : AllocOp) (G : OwnerGrow)
    (B : BoundaryAssumptions) : Prop where
  allocator_safety : ShippedAllocatorBoundarySafety A G
  cpython_safety : ShippedCPythonBoundarySafety S E
  cpython_bytes_resize_payload :
    ∀ {E : Env} {s t : Invocation} {o : ObjId} {n : Int},
      ResizeOk E s t o n →
        ∃ bt bt' : Bytes,
          CellIs s o (.bytes bt) ∧ CellIs t o (.bytes bt') ∧
            bt'.size = n.toNat ∧
            (∀ i, i < Nat.min n.toNat bt.size → bt'[i]? = bt[i]?) ∧
            t.owned = s.owned ∧ t.borrowed = s.borrowed ∧ t.err = s.err
  no_use_after_free : NoUseAfterFree S
  no_double_free : NoDoubleFree S
  no_out_of_bounds : NoOutOfBounds
  no_invalid_free : NoInvalidFree B
  input_buffer_safety :
    ∀ {d : DocPtr} {m : Mem}, d.InputBuffer m → InputBufferSafety d m
  source_parser : ShippedParserSourceSafety
  source_materialize_frame :
    ∀ (u : Utf8CheckOp),
      TinyCallCellFrame shippedTinyOps ∧
        MaterializeTransitionAdmissible
          (fun m span res m' => witnessMaterializeRun u m span = (res, m')) ∧
        ParserAdmissible (witnessMaterializeRun u)
  generic_materialize_all_cell_frame :
    ∀ (u : Utf8CheckOp) (m : Mem) (doc : Ptr) (n : Nat)
      (outDesc : Zjson.Core.PtrDesc) (r : MaterializeInnerResult) (m' : Mem),
      materializeInnerSourcePost
        Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
        Zjson.MemoryBridge.dictEnv
        (sourceFullInvOps
          Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
          Zjson.MemoryBridge.dictEnv Zjson.MemoryBridge.m1Alloc_admissible
          (by decide : Zjson.MemoryBridge.dictEnv.layout.sequence.Assumptions)
          (by decide : Zjson.MemoryBridge.dictEnv.layout.unicode.Assumptions))
        shippedTinyOps u m doc n outDesc = (r, m') →
      m.WF →
      (∀ i, i < n → doc.Readable
        (materializeInnerWriteOutcome m outDesc 0 0 0) i) →
      m'.WF ∧
        ∀ (id : AllocId) (c : Cell), m.cells id = some c →
          id ≠ outDesc.alloc → m'.cells id = some c
  tiny_admissible : TinyMaterializeOps.Admissible shippedTinyOps
  tiny_materialize_contract :
    ∀ (m : Mem) (doc : Ptr) (n : Nat),
      m.WF → (∀ i, i < n → doc.Readable m i) → 0 < n → n ≤ 64 →
        tinyMaterializeAbiMatch ∧
        tinyDocumentBytes = 64 ∧
        materializeInnerTinyCall shippedTinyOps m doc n =
          shippedTinyOps.call m doc n ∧
        (shippedTinyOps.call m doc n).2.WF ∧
        (∀ c : Cell, m.cells doc.prov.id = some c →
          (shippedTinyOps.call m doc n).2.cells doc.prov.id = some c) ∧
        (∀ v : Ptr, (shippedTinyOps.call m doc n).1 = some v →
          v.prov.id ≠ doc.prov.id ∧
            ∃ c : Cell, (shippedTinyOps.call m doc n).2.cells v.prov.id =
              some c ∧ c.gen = v.prov.gen)
  loads : ShippedLoadsBoundarySafety
  encoder_refinement :
    ShippedEncoderRefinement shippedCompactDumps
      shippedFloatSourceFunctions shippedFloatRenderers
  encoder_carrier : ShippedEncoderCarrier

/-- The unconditional shipped memory-safety theorem conditional only on the
explicit X3-X5 external assumptions.  No Z0 program/refinement, wall row or
unproved carrier premise remains; the Z4 shipped refinement and M6/M7 memory
carriers are closed witnesses. -/
theorem shippedMemorySafetyClaims_of_external
    {S : Singletons} {E : Env} {A : AllocOp} {G : OwnerGrow}
    {B : BoundaryAssumptions}
    (hext : ExternalX3X5Assumptions A G E B) :
    ShippedMemorySafetyClaims S E A G B where
  allocator_safety :=
    shipped_allocator_boundary_safety hext.x5_allocator hext.x5_owner_grow
  cpython_safety := shipped_cpython_boundary_safety hext.x4_cpython
  cpython_bytes_resize_payload := by
    intro E s t o n h
    exact Zjson.MemoryBridge.bytesSink_resize_ok_bytes h
  no_use_after_free := noUseAfterFree S
  no_double_free := noDoubleFree S
  no_out_of_bounds := noOutOfBounds
  no_invalid_free := noInvalidFree B
  input_buffer_safety := by
    intro d m h
    exact inputBufferSafety_holds h
  source_parser := shippedParserSourceSafety
  source_materialize_frame := by
    intro u
    exact shippedRefinementInterface_witness.source_materialize_frame u
  generic_materialize_all_cell_frame := by
    intro u m doc n outDesc r m' h hwf hdoc
    exact shippedRefinementInterface_witness.source.materialize
      |>.generic_all_cell_frame u m doc n outDesc r m' h hwf hdoc
  tiny_admissible :=
    shippedRefinementInterface_witness.source.materialize.tiny_admissible
  tiny_materialize_contract := by
    intro m doc n hwf hread hnpos hnle
    exact ShippedRefinementInterface.tiny_materialize_contract
      shippedRefinementInterface_witness m doc n hwf hread hnpos hnle
  loads := shippedLoadsBoundarySafety
  encoder_refinement := shippedRefinementInterface_witness.encoder
  encoder_carrier := shippedRefinementInterface_witness.encoder_carrier

/-- Closed certificate of the unconditional shipped memory-safety theorem:
the closed Z4 shipped refinement interface, the M6/M7 component certificates,
the exact wall/external records and the universal hazard/claim bundle. -/
structure ShippedMemorySafetyCertificate
    (S : Singletons) (E : Env) (A : AllocOp) (G : OwnerGrow)
    (B : BoundaryAssumptions) : Prop where
  wall_interface : WallPredicateInterface
  encoder_wall_count : EncoderWallPredicate
  float_gap_count : FloatGapPredicate
  float_primitive_wall :
    Zjson.Theory.ZigSubset.Encoder.FloatPrimitiveWall
      Zjson.Theory.ZigSubset.Encoder.leanFloatOps
  external_assumptions : ExternalX3X5Assumptions A G E B
  named_external_boundary : NamedExternalX3X5Predicate
  private_hypotheses : PrivateHypotheses E
  raw_c3_closed : RawC3WallPredicate
  x3_compiler_not_formalized :
    Zjson.MemoryBridge.northStarStatus .M4 ≠ .allClosed
  refinement : ShippedRefinementInterface
  source_carriers : ShippedSourceCarriers
  memory_bridge_certificates : MemoryBridgeComponentCertificates
  shipped_parser_frame : ShippedParserFrameCertificate
  claims : ShippedMemorySafetyClaims S E A G B

/-- The unconditional shipped memory-safety theorem for shipped
`loads`/`dumps`: conditional only on the explicit X3-X5 external assumptions,
with the Z4 shipped refinement interface and M6/M7 memory carriers proved. -/
theorem unconditional_shipped_memory_safety
    {S : Singletons} {E : Env} {A : AllocOp} {G : OwnerGrow}
    {B : BoundaryAssumptions}
    (hext : ExternalX3X5Assumptions A G E B) :
    ShippedMemorySafetyCertificate S E A G B where
  wall_interface := wallPredicateInterface_holds
  encoder_wall_count := wallPredicateInterface_holds.counts.2.2.2.1
  float_gap_count := wallPredicateInterface_holds.counts.2.2.2.2.2
  float_primitive_wall :=
    Zjson.Theory.ZigSubset.Encoder.leanFloatOps_wall
  external_assumptions := hext
  named_external_boundary := hext.named
  private_hypotheses := hext.x4_cpython
  raw_c3_closed := rawC3WallPredicate_holds
  x3_compiler_not_formalized := Zjson.MemoryBridge.northStar_not_complete
  refinement := shippedRefinementInterface_witness
  source_carriers := shippedRefinementInterface_witness.source
  memory_bridge_certificates := memoryBridgeComponentCertificates
  shipped_parser_frame := shippedParserFrame_certificate
  claims := shippedMemorySafetyClaims_of_external hext

/-- Direct consequence form: the unconditional shipped memory-safety claims
from only `ExternalX3X5Assumptions`. -/
theorem unconditional_shipped_memory_safety_claims
    {S : Singletons} {E : Env} {A : AllocOp} {G : OwnerGrow}
    {B : BoundaryAssumptions}
    (hext : ExternalX3X5Assumptions A G E B) :
    ShippedMemorySafetyClaims S E A G B :=
  (unconditional_shipped_memory_safety hext).claims

/-- A concrete three-singleton identity assignment for the certificate
witness. -/
def shippedSingletons : Singletons :=
  { none := 0, true := 1, false := 2 }

/-- Non-vacuity witness for the unconditional shipped memory-safety theorem:
the concrete local M1 allocator, fallback owner-grow oracle, pinned CPython
environment and empty boundary assumptions satisfy the explicit X3-X5 bundle,
and instantiate the whole certificate and claims. -/
theorem witness_shipped_memory_safety_certificate :
    ShippedMemorySafetyCertificate
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions :=
  unconditional_shipped_memory_safety witness_externalX3X5Assumptions

theorem witness_shipped_memory_safety_claims :
    ShippedMemorySafetyClaims
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      Zjson.ParserProof.FusedRefinement.emptyBoundaryAssumptions :=
  witness_shipped_memory_safety_certificate.claims

/-! ## Axiom census -/

#print axioms parserWallPredicate_holds
#print axioms z0WallPredicate_holds
#print axioms builderInputWallPredicate_holds
#print axioms encoderWallPredicate_holds
#print axioms rawC3WallPredicate_holds
#print axioms floatGapPredicate_holds
#print axioms remainingWallPredicate_holds
#print axioms remainingWallPredicate_iff_wallCounts
#print axioms closedBuilderTinyMaterializeWalls_named
#print axioms wallPredicateInterface_holds
#print axioms wallPredicateInterface_wallCounts
#print axioms raw_payload_residual_closed
#print axioms namedExternalX3X5Predicate_holds
#print axioms fallbackOwnerGrow_admissible
#print axioms witness_shippedPrivateHypotheses
#print axioms witness_externalX3X5Assumptions
#print axioms shipped_allocator_boundary_safety
#print axioms witness_allocator_boundary_safety
#print axioms shipped_cpython_boundary_safety
#print axioms witness_cpython_boundary_safety
#print axioms shipped_input_boundary_bridge
#print axioms shipped_docView_fail_preserves
#print axioms shipped_docview_release_once
#print axioms shipped_fusedBoundary_fault_free
#print axioms witness_shipped_fusedBoundary
#print axioms shipped_releaseOneAll_no_double_release
#print axioms shipped_bytesSink_cleanup_release_once
#print axioms shippedParserSourceRun_ok_invariant
#print axioms shippedParserSourceRun_error_invariant
#print axioms shippedParserSourceSafety
#print axioms noUseAfterFree
#print axioms noDoubleFree
#print axioms noOutOfBounds
#print axioms noInvalidFree
#print axioms shippedLoadsBoundarySafety
#print axioms shippedMemorySafetyClaims_of_external
#print axioms unconditional_shipped_memory_safety
#print axioms unconditional_shipped_memory_safety_claims
#print axioms witness_shipped_memory_safety_certificate
#print axioms witness_shipped_memory_safety_claims

end Zjson.Integration
