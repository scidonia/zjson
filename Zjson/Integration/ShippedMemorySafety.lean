/-
# Conditional shipped memory-safety theorem at the current wall package

This module assembles the already proved input-buffer, local-allocator,
buffer-growth, CPython reference/buffer-protocol, and parser-source memory
laws into one conditional shipped memory-safety statement.  It does not close
any wall row and does not change the wall manifests or their counts.

## Exact remaining wall predicate

`RemainingWallPredicate` names the exact current package: parser source 17,
Z0 source 8, builder/input 2, encoder 1, raw-payload/C3 0, float gaps 4.  Its
proof `remainingWallPredicate_holds` records the existing manifest cardinality
theorems, `remainingWallPredicate_iff_wallCounts` identifies it with
`Zjson.Integration.wallCounts`, and `WallPredicateInterface` adds the two
named builder/input residual rows (`KeyCache`,
`zigolean_tiny_materialize`), the empty raw/C3 residual list, the wall-line
package, and the open/refuted external entries.  No manifest is edited here.

## External X3-X5 boundary

`NamedExternalX3X5Predicate` records the five `MemoryBridge.externalAssumptions`
entries and the CPython private trust list (including the open X4/X5 entries
and the refuted raw-hash claim).  `ExternalX3X5Assumptions` carries the
semantic assumptions at the modeled boundary: the allocator and owner-grow
contracts (X5), the CPython private/layout/probe hypotheses and boundary
FFI/allocator admissibility (X4/X5), and the pinned CPython ABI.

## Modeled memory boundary

The capstone `shipped_memory_safety_conditional` takes the wall-predicate
interface, the existing `ShippedLoadsRefinement` interface (parser source
refinement, `InputOps.Admissible`, `ParserAdmissible`), the tiny-materialize
contract, and the external X3-X5 assumptions.  It returns a
`ShippedMemorySafetyCertificate` containing:

* the exact wall and external boundary interfaces;
* the allocator and buffer-growth safety laws over `AllocOp`/`OwnerGrow`;
* the CPython allocation/refcount/private-resize/buffer-protocol safety laws;
* the full `fusedBoundary` fault-free theorem, including input/static cell
  preservation, non-freeability, readable parser spans, and single-release
  buffer-borrow discharge;
* the concrete `imageOps` C3 clause bridge;
* the run-level `MemorySafety` record and document agreement from the parser
  refinement interface.

The certificate is non-vacuous: `witness_shipped_memory_safety_certificate`
instantiates it with the concrete completion model, `sampleOps`, the identity
parser, `m1Alloc`, the fallback owner-grow oracle, the fallback tiny builder,
and the pinned CPython layout/probe environment.  The witness exercises the
conditional interface, not the shipped source refinement, which remains the
named wall package.
-/
import Zjson.Integration.Memory
import Zjson.Integration.Walls
import Zjson.Integration.EndToEnd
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
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.CPython
open Zjson.ParserProof.FusedRefinement
open Zjson.Core (AllocId)

/-! ## Exact remaining wall predicate -/

/-- The parser source manifest keeps its 17 remaining rows. -/
def ParserWallPredicate : Prop :=
  Zjson.ParserProof.FusedRefinement.parserSourceWalls.length = 17

/-- The Z0 source-form manifest keeps its 8 remaining rows. -/
def Z0WallPredicate : Prop :=
  Zjson.Theory.ZigSubset.SourceClosure.wallRows.length = 8

/-- The builder/input manifest keeps its 2 remaining rows. -/
def BuilderInputWallPredicate : Prop :=
  Zjson.MemoryBridge.builderInputWalls.length = 2

/-- The encoder source manifest keeps its 1 remaining row. -/
def EncoderWallPredicate : Prop :=
  Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 1

/-- The raw-payload/C3 residual manifest is empty. -/
def RawC3WallPredicate : Prop :=
  Zjson.MemoryBridge.rawPayloadResidualWalls = []

/-- The float realization gap manifest keeps its 4 remaining rows. -/
def FloatGapPredicate : Prop :=
  Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 4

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
        ({ parserSource := 17, z0Source := 8, builderInput := 2,
           encoderSource := 1, rawPayload := 0, floatGaps := 4 } :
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

/-- Witnesses for the two named builder/input residual rows. -/
theorem builderInputWalls_named_rows :
    (∃ w ∈ Zjson.MemoryBridge.builderInputWalls, w.symbol = "KeyCache") ∧
      (∃ w ∈ Zjson.MemoryBridge.builderInputWalls,
        w.symbol = "zigolean_tiny_materialize") := by
  constructor
  · have h : Zjson.MemoryBridge.builderInputWalls.any
        (fun w => decide (w.symbol = "KeyCache")) = true := by decide
    obtain ⟨w, hw, hsym⟩ := List.any_eq_true.mp h
    exact ⟨w, hw, of_decide_eq_true hsym⟩
  · have h : Zjson.MemoryBridge.builderInputWalls.any
        (fun w => decide (w.symbol = "zigolean_tiny_materialize")) = true := by
      decide
    obtain ⟨w, hw, hsym⟩ := List.any_eq_true.mp h
    exact ⟨w, hw, of_decide_eq_true hsym⟩

/-- The explicit wall-predicate interface: exact family predicates, the named
remaining builder rows, the empty raw/C3 residual list, and the existing
integration wall package. -/
structure WallPredicateInterface : Prop where
  counts : RemainingWallPredicate
  wall_package : RemainingWallPackage
  builder_rows : (∃ w ∈ Zjson.MemoryBridge.builderInputWalls,
      w.symbol = "KeyCache") ∧
    (∃ w ∈ Zjson.MemoryBridge.builderInputWalls,
      w.symbol = "zigolean_tiny_materialize")
  raw_c3_empty : RawC3WallPredicate
  raw_c3_length : Zjson.MemoryBridge.rawPayloadResidualWalls.length = 0
  keycache_layout_prerequisite :
    Zjson.MemoryBridge.KeyCacheLayout.Admissible
      Zjson.MemoryBridge.keyCacheSourceLayout
  tiny_abi_match : Zjson.MemoryBridge.tinyMaterializeAbiMatch

theorem wallPredicateInterface_holds : WallPredicateInterface where
  counts := remainingWallPredicate_holds
  wall_package := remainingWallPackage
  builder_rows := builderInputWalls_named_rows
  raw_c3_empty := rawC3WallPredicate_holds
  raw_c3_length := Zjson.MemoryBridge.rawPayloadResidualWalls_length
  keycache_layout_prerequisite :=
    Zjson.MemoryBridge.keyCacheSourceLayout_admissible
  tiny_abi_match := Zjson.MemoryBridge.tiny_materialize_abi_match

/-- Adequacy of the interface for the integration count record. -/
theorem wallPredicateInterface_wallCounts (h : WallPredicateInterface) :
    wallCounts =
      ({ parserSource := 17, z0Source := 8, builderInput := 2,
         encoderSource := 1, rawPayload := 0, floatGaps := 4 } :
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

/-! ## Parser refinement memory safety -/

/-- The existing source-refinement interface transports a completed parser
run to the run-level `MemorySafety` record. -/
theorem shipped_parser_memory_safety
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : FusedSourceModel} {ops : InputOps}
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
    {args : List Zjson.Theory.ZigSubset.Val}
    {r : Zjson.Theory.ZigSubset.RunRes} {obs : SourceObservation}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs) :
    MemorySafety model.boundary d m obs.finalMem bs obs.events
      obs.verdict.kind obs.initialError obs.finalError :=
  ShippedLoadsRefinement.source_memory_safety h hadm hdone

/-- The same completed run's document verdict agrees with the pure parser
entry. -/
theorem shipped_parser_document_agreement
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : FusedSourceModel} {ops : InputOps}
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    (h : ShippedLoadsRefinement p oracle model ops run)
    {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
    {args : List Zjson.Theory.ZigSubset.Val}
    {r : Zjson.Theory.ZigSubset.RunRes} {obs : SourceObservation}
    {out : Zjson.ParserProof.ModelFused.Outcome}
    (hadm : model.admits d m bs args)
    (hdone : Z0RunFrom p oracle m fuel args model d bs (obs := obs) =
      .done r obs)
    (hout : obs.verdict.toDocument? = some out) :
    out = Zjson.ParserProof.ModelFused.entry bs :=
  ShippedLoadsRefinement.source_document_agreement h hadm hdone hout

/-- Non-vacuity witness for `ShippedLoadsRefinement`: the concrete completion
program/model satisfies source refinement, the sample input boundary is
admissible, and the identity parser is admissible. -/
theorem witness_shippedLoadsRefinement :
    ShippedLoadsRefinement
      Zjson.ParserProof.FusedRefinement.completionProgram
      Zjson.Theory.ZigSubset.ExternOracle.never
      Zjson.ParserProof.FusedRefinement.completionRefiningModel
      (sampleOps .bytes) witnessParser where
  parser_refines := Zjson.ParserProof.FusedRefinement.w_refinesSource_completion
  input_boundary := sampleOps_admissible .bytes
  parser_frame := witnessParser_admissible

/-! ## Conditional shipped memory-safety certificate -/

/-- The conditional shipped memory-safety certificate at the current wall
package.  Every field is derived from the named wall interface, the existing
source-refinement/input-buffer interfaces, and the modeled allocator/CPython
boundary contracts; no wall row is closed and no new axiom is introduced. -/
structure ShippedMemorySafetyCertificate
    (S : Singletons) (E : Env)
    (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : FusedSourceModel)
    (ops : InputOps)
    (run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem)
    (tiny : TinyMaterializeOps) : Prop where
  wall_interface : WallPredicateInterface
  encoder_wall_count : EncoderWallPredicate
  float_gap_count : FloatGapPredicate
  float_primitive_wall :
    Zjson.Theory.ZigSubset.Encoder.FloatPrimitiveWall
      Zjson.Theory.ZigSubset.Encoder.leanFloatOps
  external_assumptions :
    ExternalX3X5Assumptions A G E model.boundary
  named_external_boundary : NamedExternalX3X5Predicate
  private_hypotheses : PrivateHypotheses E
  allocator_safety : ShippedAllocatorBoundarySafety A G
  cpython_safety : ShippedCPythonBoundarySafety S E
  tiny_contract : tiny.Admissible
  raw_c3_closed : RawC3WallPredicate
  x3_compiler_not_formalized :
    Zjson.MemoryBridge.northStarStatus .M4 ≠ .allClosed
  unicode_write_bounds :
    ∀ {L : PyUnicodeLayout} {m : Mem} {p : Ptr} {len : Nat},
      L.Assumptions →
      UnicodeStorageAt L m p L.asciiHeaderSize 1 len →
        ∀ k, k < len → BytesWritable m p (L.asciiHeaderSize + k) 1
  unicode_compact_bounds :
    ∀ {L : PyUnicodeLayout} {m : Mem} {p : Ptr} {nchars unitSize : Nat},
      UnicodeStorageAt L m p L.compactHeaderSize unitSize nchars →
        ∀ o, o < nchars → ∀ j, j < unitSize →
          BytesWritable m p (L.compactHeaderSize + o * unitSize + j) 1
  unicode_new_failure_no_write :
    ∀ {E : Env} {s t : Invocation} {size maxchar : Int}
      {r : ApiResult} {out : List Arg} {e : PyErr},
      (unicodeNew E).postErr s [.num size, .num maxchar] r out e t →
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
  loads_refinement : ShippedLoadsRefinement p oracle model ops run
  loads_boundary_fault_free :
    ∀ {empty o : Ptr} {m : Mem},
      m.WF → StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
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
                ∀ i, i < v.span.len → v.span.ptr.Readable m' i)
  docview_fail_preserves :
    ∀ {empty o : Ptr} {m m' : Mem} {why : DocFail},
      StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
        docView ops empty m o = .fail why m' →
          m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty
  docview_release_once :
    ∀ {empty o : Ptr} {m m1 : Mem} {view : DocView},
      m.WF → StaticEmpty m empty → InputLive m o →
        o.prov.id ≠ empty.prov.id →
        docView ops empty m o = .ok view m1 →
        (∃ tok, view.buffer = some tok) →
          ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
            view.buffer = some tok ∧ tok = o ∧
              docViewDeinit ops view m1 = some m2 ∧ m2.WF ∧
              m1.cells o.prov.id = some (addBorrow c0) ∧
              m2.cells o.prov.id = some c0 ∧
              (c0.borrows = 0 → docViewDeinit ops view m2 = none)
  image_ops_bridge :
    ∀ kindOf : ObjId → InputKind,
      (imageOps kindOf).Admissible ∧
        C3StrengthenedPostClauses (imageOps kindOf)
  parser_memory_safety :
    ∀ {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
      {args : List Zjson.Theory.ZigSubset.Val}
      {r : Zjson.Theory.ZigSubset.RunRes} {obs : SourceObservation},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
        MemorySafety model.boundary d m obs.finalMem bs obs.events
          obs.verdict.kind obs.initialError obs.finalError
  parser_document_agreement :
    ∀ {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
      {args : List Zjson.Theory.ZigSubset.Val}
      {r : Zjson.Theory.ZigSubset.RunRes} {obs : SourceObservation}
      {out : Zjson.ParserProof.ModelFused.Outcome},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
      obs.verdict.toDocument? = some out →
        out = Zjson.ParserProof.ModelFused.entry bs

/-- Conditional shipped memory-safety theorem over the exact current wall
package and the X3-X5 external boundary. -/
theorem shipped_memory_safety_conditional
    {S : Singletons} {E : Env}
    {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : FusedSourceModel}
    {ops : InputOps}
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    {tiny : TinyMaterializeOps}
    (hwall : WallPredicateInterface)
    (hloads : ShippedLoadsRefinement p oracle model ops run)
    (htiny : tiny.Admissible)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    ShippedMemorySafetyCertificate S E A G p oracle model ops run tiny where
  wall_interface := hwall
  encoder_wall_count := hwall.counts.2.2.2.1
  float_gap_count := hwall.counts.2.2.2.2.2
  float_primitive_wall := Zjson.Theory.ZigSubset.Encoder.leanFloatOps_wall
  external_assumptions := hext
  named_external_boundary := hext.named
  private_hypotheses := hext.x4_cpython
  allocator_safety :=
    shipped_allocator_boundary_safety hext.x5_allocator hext.x5_owner_grow
  cpython_safety := shipped_cpython_boundary_safety hext.x4_cpython
  tiny_contract := htiny
  raw_c3_closed := hwall.raw_c3_empty
  x3_compiler_not_formalized :=
    Zjson.MemoryBridge.northStar_not_complete .M4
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
    exact ⟨inputOps_admissible_of_c3_clauses,
      c3_clauses_of_inputOps_admissible⟩
  loads_refinement := hloads
  loads_boundary_fault_free := by
    intro empty o m hwf hempty hinput hdist
    exact fusedBoundary_fault_free hloads.input_boundary hloads.parser_frame
      hwf hempty hinput hdist
  docview_fail_preserves := by
    intro empty o m m' why hempty hinput hdist hres
    exact docView_fail_preserves_input hloads.input_boundary
      hempty hinput hdist hres
  docview_release_once := by
    intro empty o m m1 view hwf hempty hinput hdist hres htok
    exact docView_release_once hloads.input_boundary
      hwf hempty hinput hdist hres htok
  image_ops_bridge := by
    intro kindOf
    exact imageOps_c3_bridge kindOf
  parser_memory_safety := by
    intro d m bs fuel args r obs hadm hdone
    exact ShippedLoadsRefinement.source_memory_safety hloads hadm hdone
  parser_document_agreement := by
    intro d m bs fuel args r obs out hadm hdone hout
    exact ShippedLoadsRefinement.source_document_agreement
      hloads hadm hdone hout

/-- A concrete three-singleton identity assignment for the certificate
witness. -/
def shippedSingletons : Singletons :=
  { none := 0, true := 1, false := 2 }

/-- Full non-vacuity witness for the conditional certificate: instantiate the
wall interface, the concrete completion refinement, the fallback tiny builder,
and the concrete X3-X5 assumption bundle (M1 allocator, fallback owner-grow,
pinned CPython environment, empty boundary assumptions). -/
theorem witness_shipped_memory_safety_certificate :
    ShippedMemorySafetyCertificate
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      Zjson.ParserProof.FusedRefinement.completionProgram
      Zjson.Theory.ZigSubset.ExternOracle.never
      Zjson.ParserProof.FusedRefinement.completionRefiningModel
      (sampleOps .bytes) witnessParser
      Zjson.MemoryBridge.witnessesFallbackTinyOps :=
  shipped_memory_safety_conditional
    wallPredicateInterface_holds
    witness_shippedLoadsRefinement
    Zjson.MemoryBridge.witness_fallbackTinyOps_admissible
    (by
      simpa [Zjson.ParserProof.FusedRefinement.completionRefiningModel]
        using witness_externalX3X5Assumptions)

/-! ## Axiom census -/

#print axioms parserWallPredicate_holds
#print axioms z0WallPredicate_holds
#print axioms builderInputWallPredicate_holds
#print axioms encoderWallPredicate_holds
#print axioms rawC3WallPredicate_holds
#print axioms floatGapPredicate_holds
#print axioms remainingWallPredicate_holds
#print axioms remainingWallPredicate_iff_wallCounts
#print axioms builderInputWalls_named_rows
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
#print axioms shipped_parser_memory_safety
#print axioms shipped_parser_document_agreement
#print axioms witness_shippedLoadsRefinement
#print axioms shipped_memory_safety_conditional
#print axioms witness_shipped_memory_safety_certificate

end Zjson.Integration
