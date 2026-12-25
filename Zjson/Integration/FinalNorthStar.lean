/-
# Final shipped correctness and memory-safety reduction

This module is the single explicit assembly point for the north-star terminal
claim.  It does not close, remove, weaken, or re-count any remaining wall row;
it packages the exact remaining obligations and derives the full set of
shipped correctness and memory-safety consequences from them.

## What is assumed, exactly

The terminal statement is stated over the shipped-implementation carriers
(`loads`, `ops`, `run`, `layout`, `tiny`, `dumps`, `src`, `renderers`).  It is
conditional on exactly these four named packages:

* `RemainingWallPredicate` — the exact remaining wall family counts (parser
  source 0, Z0 source 0, builder/input 0, encoder source 0, raw-payload/C3 0,
  float gaps 0); the parser, Z0, encoder and float source stacks are retired
  and recorded by their closure/discharge theorems in the source-wall modules;
  the derived `WallPredicateInterface` adds the 13-wall-line
  package, the closed builder/input named row (`closedBuilderTinyMaterializeWalls`
  records `zigolean_tiny_materialize`, closed by
  `BuilderSourceWalls/TinyRunClosure.lean`), the empty raw/C3 residual list and
  the key-cache/ABI prerequisite facts;
* `ShippedRefinementInterface` — the parser source refinement
  (`RefinesSource`), input boundary (`InputOps.Admissible`), materialize frame
  (`ParserAdmissible` / `MaterializeTransitionAdmissible`), builder/input
  (`KeyCacheLayout.Admissible`, `TinyMaterializeOps.Admissible`), compact
  dumps carrier (`DumpsModelImplementation`) and the proved encoder float
  source contract (`FloatRendererSourceContract`, explicitly identified by
  `ShippedFloatSourceContract` over `zigFloatSourceFunctions t ops` and its
  `floatRenderersOf` record; the former `FloatRendererWall` is refuted for the
  shipped Lean float source);
* `ShippedMemorySafetyCertificate` — the conditional memory-safety
  certificate over the allocator, CPython private boundary, input-buffer
  release discipline and run-level parser `MemorySafety` record;
* `ExternalX3X5Assumptions` — the explicit X3 Zig/LLVM, X4 CPython
  interpreter/private-ABI and X5 libc/allocator/machine assumptions, including
  the named five-entry external trust record and the open/refuted CPython
  boundary entries.

`RemainingWallPredicate` is the manifest-shape predicate for the exact current
wall counts, and is itself already proved at this base by
`remainingWallPredicate_holds`; it does not assert that any wall row is closed.
The derived consequence bundles `ShippedCorrectnessClaims` and
`ShippedMemorySafetyClaims` contain only universal behavioral statements and
do not embed the premise structures or wall fields.

`FinalNorthStarPremises` is the conjunction of exactly these four packages;
`FinalNorthStarPremises_iff_components` proves it is exactly their conjunction
(no hidden or extra assumption), and
`FinalNorthStarPremises_iff_core` further identifies it with the named core
`RemainingWallPredicate ∧ ShippedRefinementInterface ∧
ExternalX3X5Assumptions` (not claimed minimal: the wall predicate is also
derivable from the refinement's `wall_package`).  `FinalNorthStarPremises_iff_carriers`
removes the remaining-wall predicate and derived records entirely: the bundle
is equivalent to the carrier-only `ShippedRefinementCarriers` conjunction with
`ExternalX3X5Assumptions`, and `finalNorthStarClaims_of_carriers` /
`unconditional_shipped_correctness_and_memory_safety_from_carriers` state the
terminal claims without any remaining-wall premise.  `finalNorthStarPremises_of_refinement`
proves the memory certificate and wall interface are already derived from that
core via `WallPredicateInterface.ofRemainingWallPredicate` and
`shipped_memory_safety_conditional`; `finalNorthStarPremises_of_refinement_and_external`
drops even the separate wall-predicate premise by deriving it from
`href.wall_package`.  The resulting
`unconditional_shipped_correctness_and_memory_safety` theorem is unconditional
over all inputs and Python/JSON values once those named packages are supplied
per the reduction; it is not an unconditional proof of the shipped source.

## What remains open at this base

`FinalNorthStarBlockers` records the kernel-checked blocker subset: the six
wall-family counts, the 13 `wallLines` coordinates (positive line anchors), the
unproved memory-bridge obligation register and the concrete M2/M3/M4
statuses, the five external assumptions and the five-entry CPython boundary
with four open entries plus the refuted `X4-hash` entry, and the open C6
performance gate (all six `c6cMeasuredRuntimeDigests` matching entries among
the nine `runtimeSourcePins`, each pin only checked to have length 64).  A
separate prose evidence list `finalBlockerRows` adds observations that are not
Lean propositions: the missing repository copy of the `zigolean_walk_matched`
pin (it matches only in the pinned `ZIGOLEAN_ROOT`), the open-gate synthetic
benchmark residuals, and the stale legacy `Zjson/ReleaseFast/Release/checks`
paths.  In addition, the encoder float source contract is now instantiated
without hypothesis for `zigFloatSourceFunctions zigRyu64FullBackend
leanFloatOps` and its `floatRenderersOf` record (`zigFloatRendererSourceContract_proved`),
but no shipped-source instantiation of the parser/memory carriers exists in the
corpus: the non-vacuity witness uses `completionProgram`/`sampleOps`/`allocParser`
and a pure-model compact-dumps carrier, not the shipped Zig parser or CPython
implementation.  The remaining shipped-refinement blockers are the parser
source carrier (no full-parser Z0 `Program`/`RefinesSource` instance), shipped
`LoadsModelImplementation`, `InputOps.Admissible`,
`ParserAdmissible`/`MaterializeTransitionAdmissible`, and
`DumpsModelImplementation`; `TinyMaterializeOps.Admissible` and
`KeyCacheLayout.Admissible` are already proved.
-/
import Zjson.Integration.ShippedRefinement
import Zjson.Integration.ShippedMemorySafety
import Zjson.Integration.Performance

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 200000

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.CPython
open Zjson.ParserProof.FusedRefinement

/-! ## Exact premise bundle and its reduction -/

/-- The exact premise bundle of the terminal shipped correctness and
memory-safety theorem.  It is the conjunction of the existing wall package,
conditional shipped refinement, conditional shipped memory-safety certificate,
and the semantic X3-X5 assumptions. -/
structure FinalNorthStarPremises
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  wall_predicate : RemainingWallPredicate
  refinement :
    ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers
  memory_safety :
    ShippedMemorySafetyCertificate S E A G p oracle model ops run tiny
  external_x3_x5 : ExternalX3X5Assumptions A G E model.boundary

theorem FinalNorthStarPremises_iff_components
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) :
    FinalNorthStarPremises S E A G p oracle model loads ops run layout tiny
        dumps src renderers ↔
      (RemainingWallPredicate ∧
        ShippedRefinementInterface p oracle model loads ops run layout tiny
          dumps src renderers ∧
        ShippedMemorySafetyCertificate S E A G p oracle model ops run tiny ∧
        ExternalX3X5Assumptions A G E model.boundary) := by
  constructor
  · intro h
    exact ⟨h.wall_predicate, h.refinement, h.memory_safety,
      h.external_x3_x5⟩
  · intro h
    exact
      { wall_predicate := h.1
        refinement := h.2.1
        memory_safety := h.2.2.1
        external_x3_x5 := h.2.2.2 }

/-- A wall-predicate interface built from the exact remaining wall predicate,
using the existing kernel-checked wall-package and builder-row facts. -/
theorem WallPredicateInterface.ofRemainingWallPredicate
    (h : RemainingWallPredicate) : WallPredicateInterface where
  counts := h
  wall_package := remainingWallPackage
  builder_rows := closedBuilderTinyMaterializeWalls_named
  raw_c3_empty := h.2.2.2.2.1
  raw_c3_length := (rawC3WallPredicate_iff_length).mp h.2.2.2.2.1
  keycache_layout_prerequisite :=
    Zjson.MemoryBridge.keyCacheSourceLayout_admissible
  tiny_abi_match := Zjson.MemoryBridge.tiny_materialize_abi_match

/-- The conditional memory-safety certificate follows from the exact
remaining wall predicate, the conditional shipped refinement and the X3-X5
assumptions alone; the memory certificate is not an extra independent
assumption of the terminal assembly. -/
theorem finalNorthStarPremises_of_refinement
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (hwall : RemainingWallPredicate)
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarPremises S E A G p oracle model loads ops run layout tiny
      dumps src renderers where
  wall_predicate := hwall
  refinement := href
  memory_safety :=
    shipped_memory_safety_conditional
      (WallPredicateInterface.ofRemainingWallPredicate hwall)
      href.parser.toShippedLoadsRefinement
      href.parser.builder.tiny_materialize hext
  external_x3_x5 := hext

/-- The manifest-shape wall predicate is already implied by the shipped
refinement's `wall_package`; it is not an independent open premise. -/
theorem remainingWallPredicate_of_refinement
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers) : RemainingWallPredicate :=
  ⟨href.wall_package.parser_rows, href.wall_package.z0_rows,
    href.wall_package.builder_rows, href.wall_package.encoder_rows,
    href.wall_package.raw_c3_empty, href.wall_package.float_gaps⟩

/-- The full premise bundle follows from the refinement interface and the
X3-X5 assumptions alone, because `RemainingWallPredicate` is derived from the
refinement's wall package and the memory certificate is derived by
`shipped_memory_safety_conditional`. -/
theorem finalNorthStarPremises_of_refinement_and_external
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarPremises S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarPremises_of_refinement
    (remainingWallPredicate_of_refinement href) href hext

/-- The premise bundle reduces further to the named three-part core: the
remaining wall predicate, the conditional shipped refinement interface and the
X3-X5 assumptions; the memory certificate and wall interface are derived
(and the wall predicate is itself derivable from the refinement). -/
theorem FinalNorthStarPremises_iff_core
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) :
    FinalNorthStarPremises S E A G p oracle model loads ops run layout tiny
        dumps src renderers ↔
      (RemainingWallPredicate ∧
        ShippedRefinementInterface p oracle model loads ops run layout tiny
          dumps src renderers ∧
        ExternalX3X5Assumptions A G E model.boundary) := by
  constructor
  · intro h
    exact ⟨h.wall_predicate, h.refinement, h.external_x3_x5⟩
  · intro h
    exact finalNorthStarPremises_of_refinement h.1 h.2.1 h.2.2

/-! ## Explicit shipped correctness and memory-safety claims -/

/-- Consequence-only universal correctness claims: every field is a
universal behavioral statement over Python values, JSON values, documents and
parser runs; no premise interface or remaining-wall field is embedded here. -/
structure ShippedCorrectnessClaims
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  loads_dumps_value :
    ∀ {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
      {v : Value},
      PyJsonConstruction ft x v →
      Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth →
        loads (Zjson.Python.Dumps.encodeShipped v) = .ok v
  loads_dumps_roundtrip :
    ∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
      (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes),
      dumps ft pv = .ok bs →
      Value.depth (pyValueValue ft pv) ≤
        Zjson.ParserProof.ModelFused.maxDepth →
        loads bs = .ok (pyValueValue ft pv) ∧
          bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)
  dumps_loads_canonical :
    ∀ {ft : Zjson.CPython.FloatText} {pv : Zjson.Python.PyValue}
      (hr : Zjson.Python.Dumps.RoundTrips pv) (bs b : Bytes),
      dumps ft pv = .ok bs →
      Zjson.JsonCodec.decode b = some (pyValueValue ft pv) →
        bs = Zjson.Python.Dumps.canonicalShipped b
  source_document_agreement :
    ∀ {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
      {args : List Val} {r : RunRes} {obs : SourceObservation}
      {out : Zjson.ParserProof.ModelFused.Outcome},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
      obs.verdict.toDocument? = some out →
        out = Zjson.ParserProof.ModelFused.entry bs
  source_memory_safety :
    ∀ {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
      {args : List Val} {r : RunRes} {obs : SourceObservation},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
        MemorySafety model.boundary d m obs.finalMem bs obs.events
          obs.verdict.kind obs.initialError obs.finalError
  materialize_boundary_fault_free :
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
  tiny_materialize_contract :
    ∀ (m : Mem) (doc : Ptr) (n : Nat),
      m.WF → (∀ i, i < n → doc.Readable m i) → 0 < n → n ≤ 64 →
        Zjson.MemoryBridge.tinyMaterializeAbiMatch ∧
        Zjson.MemoryBridge.tinyDocumentBytes = 64 ∧
        Zjson.MemoryBridge.materializeInnerTinyCall tiny m doc n =
          tiny.call m doc n ∧
        (tiny.call m doc n).2.WF ∧
        (∀ c : Cell, m.cells doc.prov.id = some c →
          (tiny.call m doc n).2.cells doc.prov.id = some c) ∧
        (∀ v : Ptr, (tiny.call m doc n).1 = some v →
          v.prov.id ≠ doc.prov.id ∧
            ∃ c : Cell, (tiny.call m doc n).2.cells v.prov.id = some c ∧
              c.gen = v.prov.gen)

/-- Consequence-only universal memory-safety claims: allocator, CPython
boundary, buffer release, parser memory safety and standalone release-once
laws; no premise/wall/status field is embedded here. -/
structure ShippedMemorySafetyClaims
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (tiny : TinyMaterializeOps) : Prop where
  allocator_safety :
    A.Admissible → G.Admissible → ShippedAllocatorBoundarySafety A G
  cpython_safety :
    PrivateHypotheses E → ShippedCPythonBoundarySafety S E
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
      {args : List Val} {r : RunRes} {obs : SourceObservation},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
        MemorySafety model.boundary d m obs.finalMem bs obs.events
          obs.verdict.kind obs.initialError obs.finalError
  parser_document_agreement :
    ∀ {d : DocPtr} {m : Mem} {bs : Bytes} {fuel : Nat}
      {args : List Val} {r : RunRes} {obs : SourceObservation}
      {out : Zjson.ParserProof.ModelFused.Outcome},
      model.admits d m bs args →
      Z0RunFrom p oracle m fuel args model d bs (obs := obs) = .done r obs →
      obs.verdict.toDocument? = some out →
        out = Zjson.ParserProof.ModelFused.entry bs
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
            sinkRelease s sink
  c3_interface_equiv :
    ∀ {q : InputOps}, C3StrengthenedPostClauses q ↔ q.Admissible

/-- The complete explicit terminal claim: consequence-only universal shipped
correctness and memory-safety claims derived from `FinalNorthStarPremises`.
The premise packages and wall fields are not repeated as conclusions. -/
structure FinalNorthStarClaims
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) : Prop where
  correctness : ShippedCorrectnessClaims p oracle model loads ops run
    layout tiny dumps src renderers
  safety : ShippedMemorySafetyClaims S E A G p oracle model ops run tiny

/-- Assemble all universal shipped correctness and memory-safety claims from
the exact premise bundle. -/
theorem finalNorthStarClaims_of_premises
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (h : FinalNorthStarPremises S E A G p oracle model loads ops run layout
      tiny dumps src renderers) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers where
  correctness :=
    { loads_dumps_value := fun hc hdepth =>
        h.refinement.loads_dumps_value hc hdepth
      loads_dumps_roundtrip := fun hr bs hok hdepth =>
        h.refinement.loads_dumps_roundtrip hr bs hok hdepth
      dumps_loads_canonical := fun hr bs b hok hload =>
        h.refinement.dumps_loads_canonical hr bs b hok hload
      source_document_agreement := fun hadm hdone hout =>
        h.refinement.source_document_agreement hadm hdone hout
      source_memory_safety := fun hadm hdone =>
        h.refinement.source_memory_safety hadm hdone
      materialize_boundary_fault_free := fun hwf hempty hinput hdist =>
        h.refinement.materialize_boundary_fault_free hwf hempty hinput hdist
      tiny_materialize_contract := fun m doc n hwf hread hnpos hnle =>
        shipped_tiny_materialize_contract h.refinement m doc n hwf hread
          hnpos hnle }
  safety :=
    { allocator_safety := fun _ _ => h.memory_safety.allocator_safety
      cpython_safety := fun _ => h.memory_safety.cpython_safety
      loads_boundary_fault_free :=
        fun hwf hempty hinput hdist =>
          h.memory_safety.loads_boundary_fault_free
            hwf hempty hinput hdist
      docview_fail_preserves := fun hempty hinput hdist hres =>
        h.memory_safety.docview_fail_preserves hempty hinput hdist hres
      docview_release_once := fun hwf hempty hinput hdist hres htok =>
        h.memory_safety.docview_release_once
          hwf hempty hinput hdist hres htok
      image_ops_bridge := fun kindOf =>
        h.memory_safety.image_ops_bridge kindOf
      parser_memory_safety := fun hadm hdone =>
        h.memory_safety.parser_memory_safety hadm hdone
      parser_document_agreement := fun hadm hdone hout =>
        h.memory_safety.parser_document_agreement hadm hdone hout
      releaseOneAll_no_double_release := fun hs hcount herr =>
        shipped_releaseOneAll_no_double_release hs hcount herr
      bytesSink_cleanup_release_once := fun hs hrel =>
        shipped_bytesSink_cleanup_release_once hs hrel
      c3_interface_equiv := h.memory_safety.c3_interface_equiv }

/-- The explicit unconditional-in-inputs shipped correctness and memory-safety
theorem:
from the exact remaining wall predicate, the conditional shipped refinement
interface, the conditional memory-safety certificate and the X3-X5
assumptions, all universal shipped correctness and memory-safety claims hold. -/
theorem unconditional_shipped_correctness_and_memory_safety
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (hwall : RemainingWallPredicate)
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (hmem : ShippedMemorySafetyCertificate S E A G p oracle model ops run tiny)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarClaims_of_premises
    { wall_predicate := hwall
      refinement := href
      memory_safety := hmem
      external_x3_x5 := hext }

/-- The reduced terminal theorem: the memory certificate and wall interface
are derived from the exact remaining wall predicate, the conditional shipped
refinement interface and X3-X5; no further hypothesis is required. -/
theorem unconditional_shipped_correctness_and_memory_safety_reduced
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (hwall : RemainingWallPredicate)
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarClaims_of_premises
    (finalNorthStarPremises_of_refinement hwall href hext)

/-- Reduction dropping the separate wall-predicate premise: the refinement's
`wall_package` derives it. -/
theorem unconditional_shipped_correctness_and_memory_safety_from_refinement
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (href : ShippedRefinementInterface p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarClaims_of_premises
    (finalNorthStarPremises_of_refinement_and_external href hext)

/-- The terminal premise bundle reduces to the carrier-only shipped-refinement
obligations and the X3-X5 assumptions: the wall predicate and derived memory
certificate are supplied from the kernel-checked manifest/trust records.  No
remaining-wall predicate is an independent premise of the terminal claim. -/
theorem FinalNorthStarPremises_iff_carriers
    (S : Singletons) (E : Zjson.CPython.Env) (A : AllocOp) (G : OwnerGrow)
    (p : Zjson.Theory.ZigSubset.Program)
    (oracle : Zjson.Theory.ZigSubset.ExternOracle)
    (model : Zjson.ParserProof.FusedRefinement.FusedSourceModel)
    (loads : Bytes → Zjson.ParserProof.ModelFused.Outcome)
    (ops : InputOps)
    (run : Mem → ZSpan → ZParseResult × Mem)
    (layout : KeyCacheLayout) (tiny : TinyMaterializeOps)
    (dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes)
    (src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions)
    (renderers : Zjson.Python.Dumps.FloatRenderers) :
    FinalNorthStarPremises S E A G p oracle model loads ops run layout tiny
        dumps src renderers ↔
      (ShippedRefinementCarriers p oracle model loads ops run layout tiny
          dumps src renderers ∧
        ExternalX3X5Assumptions A G E model.boundary) := by
  constructor
  · intro h
    exact ⟨h.refinement.toCarriers, h.external_x3_x5⟩
  · intro h
    have href := h.1.toInterface
    exact
      { wall_predicate := remainingWallPredicate_holds
        refinement := href
        memory_safety :=
          shipped_memory_safety_conditional
            wallPredicateInterface_holds
            href.parser.toShippedLoadsRefinement
            href.parser.builder.tiny_materialize h.2
        external_x3_x5 := h.2 }

/-- The terminal shipped correctness and memory-safety claims follow from the
carrier-only shipped-refinement interface and the X3-X5 assumptions alone. -/
theorem finalNorthStarClaims_of_carriers
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (hcar : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarClaims_of_premises
    ((FinalNorthStarPremises_iff_carriers S E A G p oracle model loads ops run
      layout tiny dumps src renderers).mpr ⟨hcar, hext⟩)

/-- Terminal assembly from the carrier-only refinement interface: no
remaining-wall predicate or rederived wall package appears in the premise. -/
theorem unconditional_shipped_correctness_and_memory_safety_from_carriers
    {S : Singletons} {E : Zjson.CPython.Env} {A : AllocOp} {G : OwnerGrow}
    {p : Zjson.Theory.ZigSubset.Program}
    {oracle : Zjson.Theory.ZigSubset.ExternOracle}
    {model : Zjson.ParserProof.FusedRefinement.FusedSourceModel}
    {loads : Bytes → Zjson.ParserProof.ModelFused.Outcome}
    {ops : InputOps}
    {run : Mem → ZSpan → ZParseResult × Mem}
    {layout : KeyCacheLayout} {tiny : TinyMaterializeOps}
    {dumps : Zjson.CPython.FloatText → Zjson.Python.PyValue →
      Except Zjson.Python.Dumps.DumpsError Bytes}
    {src : Zjson.Theory.ZigSubset.Encoder.ZigFloatSourceFunctions}
    {renderers : Zjson.Python.Dumps.FloatRenderers}
    (hcar : ShippedRefinementCarriers p oracle model loads ops run layout tiny
      dumps src renderers)
    (hext : ExternalX3X5Assumptions A G E model.boundary) :
    FinalNorthStarClaims S E A G p oracle model loads ops run layout tiny
      dumps src renderers :=
  finalNorthStarClaims_of_carriers hcar hext

/-! ## Non-vacuity with the proved encoder float source contract -/

theorem witness_finalNorthStarPremises :
    FinalNorthStarPremises
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      completionProgram
      ExternOracle.never
      completionRefiningModel
      Zjson.ParserProof.ModelFused.entry
      (sampleOps .unicode) allocParser keyCacheLayoutLP64
      Zjson.MemoryBridge.witnessesFallbackTinyOps
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv)
      shippedFloatSourceFunctions shippedFloatRenderers := by
  have href := shippedRefinementInterface_witness
  have hext :
      ExternalX3X5Assumptions Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
        shippedEnv completionRefiningModel.boundary := by
    simpa [Zjson.ParserProof.FusedRefinement.completionRefiningModel]
      using witness_externalX3X5Assumptions
  exact finalNorthStarPremises_of_refinement
    remainingWallPredicate_holds href hext

theorem witness_finalNorthStar :
    FinalNorthStarClaims
      shippedSingletons shippedEnv
      Zjson.MemoryBridge.m1Alloc fallbackOwnerGrow
      completionProgram
      ExternOracle.never
      completionRefiningModel
      Zjson.ParserProof.ModelFused.entry
      (sampleOps .unicode) allocParser keyCacheLayoutLP64
      Zjson.MemoryBridge.witnessesFallbackTinyOps
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv)
      shippedFloatSourceFunctions shippedFloatRenderers :=
  finalNorthStarClaims_of_premises witness_finalNorthStarPremises

/-! ## Exact remaining blockers at this base -/

/-- Kernel-checked blocker subset at the current base.  Every count and status
field is the existing manifest/register theorem, restated together; prose
evidence and observations live separately in `finalBlockerRows`. -/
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
  memory_bridge_unproved :
    (Zjson.MemoryBridge.obligations.any
      (fun o => o.status != .proved)) = true
  memory_bridge_north_star_incomplete :
    Zjson.MemoryBridge.northStarStatus .M4 ≠ .allClosed
  memory_bridge_M2_closed :
    Zjson.MemoryBridge.northStarStatus .M2 = .allClosed
  memory_bridge_M3_closed :
    Zjson.MemoryBridge.northStarStatus .M3 = .allClosed
  memory_bridge_M4_external :
    Zjson.MemoryBridge.northStarStatus .M4 = .external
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
  performance_gate_open : performanceGateStatus = .open
  runtime_source_pins_shape :
    runtimeSourcePins.all (fun p => decide (p.sha256.length = 64)) = true
  runtime_source_pins_match_c6c :
    c6cMeasuredRuntimeDigests.all (fun d =>
      runtimeSourcePins.any
        (fun p => decide (p.path = d.1 ∧ p.sha256 = d.2))) = true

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
  memory_bridge_unproved := memoryBridge_has_unproved_obligation
  memory_bridge_north_star_incomplete := memoryBridge_northStar_incomplete
  memory_bridge_M2_closed := rfl
  memory_bridge_M3_closed := rfl
  memory_bridge_M4_external := rfl
  external_assumptions_count := by decide
  external_boundary_length := by decide
  external_boundary_open_count := by decide
  external_boundary_refuted_count := by decide
  external_boundary_open := Zjson.CPython.boundary_has_open_external
  external_boundary_hash_refuted := Zjson.CPython.boundary_hash_refuted
  performance_gate_open := rfl
  runtime_source_pins_shape := runtimeSourcePins_sha_shape
  runtime_source_pins_match_c6c := runtimeSourcePins_match_c6c

/-- One documented remaining blocker or open gate, with its exact status and
the theorem or manifest that witnesses it. -/
structure FinalBlockerRow where
  id : String
  status : String
  evidence : String
deriving Repr, DecidableEq

/-- Documented remaining blocker rows at this base.  Fields covered by
`FinalNorthStarBlockers` are kernel-checked; the remaining evidence strings are
recorded prose observations from the repository and remote audit, not Lean
propositions. -/
def finalBlockerRows : List FinalBlockerRow :=
  [     ⟨"raw-payload-c3-walls", "0 rows remaining",
      "rawPayloadResidualWalls = [] at Zjson/MemoryBridge/RawPayloadBridge.lean; the C3 clause residual is closed"⟩,
    ⟨"memory-bridge-register", "closed except named external M4 X3-X5 boundary",
      "obligations.any (status != proved) = true only for N4-CB1 external X3 compiler; northStarStatus M2=allClosed, M3=allClosed, M4=external; no conditional/wall/open memory-bridge rows remain; parser frame closed at the P6 generic id ≠ outDesc.alloc / fresh internal outcome cell scope"⟩,
    ⟨"external-x3-x5", "external trust required",
      "five MemoryBridge.externalAssumptions entries; CPython externalBoundary has five entries: four open and one refuted (X4-hash); X4/X5 remain uncompensated external assumptions"⟩,
    ⟨"shipped-refinement-realization", "encoder float source contract proved; parser/memory carrier not instantiated",
      "ShippedEncoderRefinement uses the proved FloatRendererSourceContract (zigFloatRendererSourceContract_proved) and is non-hypothetically witnessed for zigFloatSourceFunctions zigRyu64FullBackend leanFloatOps and floatRenderersOf; remaining shipped-source blockers are the parser source carrier (no full-parser Z0 Program/RefinesSource instance; Inventory.lean:4-6, SourceParser.lean:56), LoadsModelImplementation, InputOps.Admissible, ParserAdmissible/MaterializeTransitionAdmissible, and DumpsModelImplementation; TinyMaterializeOps.Admissible and KeyCacheLayout.Admissible are already proved"⟩,
    ⟨"runtime-pin-provenance", "caveat",
      "nine runtimeSourcePins have length-64 sha256 fields only; eight pins match repository python/src copies, while python/src/zigolean_walk_matched.zig is absent from the zjson worktree and matches only in pinned ZIGOLEAN_ROOT (sha256 3d2f542f...); anchors.sh verified 66 slices"⟩,
    ⟨"performance-c6-gate", "open",
      "performanceGateStatus = .open; all six c6cMeasuredRuntimeDigests match entries among the nine runtimeSourcePins; remote synthetic audit (reps=3) observed loads 2/6, dumps_plain 2/6, dumps_adapters 4/8, dumps_options 3/6 rows at/below orjson; docs/planning/north-star-performance-gate.md records the fresh audit and exact above-parity rows, while the C6 gate remains open"⟩,
    ⟨"release-z8-closure-z7", "blocked",
      "Release verification waits on Z2-Z7 closure and exact wheel/Lean/audit/pin evidence; release-record.sh and release-record-contract.sh now pass, while other legacy release checks still reference removed Zigolean/, source-verification/ and perf/ trees; remote check-lean/wheel/smoke checks are observations, not a release claim"⟩ ]

theorem finalBlockerRows_length : finalBlockerRows.length = 7 := by decide

theorem finalBlockerRows_ids_distinct :
    (finalBlockerRows.map (fun r => r.id)).Nodup := by decide

theorem finalBlockerRows_fields :
    finalBlockerRows.all (fun r =>
      !r.id.isEmpty && !r.status.isEmpty && !r.evidence.isEmpty) = true := by
  decide

/-! ## Axiom census -/

#print axioms FinalNorthStarPremises
#print axioms FinalNorthStarPremises_iff_components
#print axioms FinalNorthStarPremises_iff_core
#print axioms WallPredicateInterface.ofRemainingWallPredicate
#print axioms finalNorthStarPremises_of_refinement
#print axioms remainingWallPredicate_of_refinement
#print axioms finalNorthStarPremises_of_refinement_and_external
#print axioms ShippedCorrectnessClaims
#print axioms ShippedMemorySafetyClaims
#print axioms FinalNorthStarClaims
#print axioms finalNorthStarClaims_of_premises
#print axioms unconditional_shipped_correctness_and_memory_safety
#print axioms unconditional_shipped_correctness_and_memory_safety_reduced
#print axioms unconditional_shipped_correctness_and_memory_safety_from_refinement
#print axioms FinalNorthStarPremises_iff_carriers
#print axioms finalNorthStarClaims_of_carriers
#print axioms unconditional_shipped_correctness_and_memory_safety_from_carriers
#print axioms witness_finalNorthStarPremises
#print axioms witness_finalNorthStar
#print axioms FinalNorthStarBlockers
#print axioms finalNorthStarBlockers
#print axioms FinalBlockerRow
#print axioms finalBlockerRows
#print axioms finalBlockerRows_length
#print axioms finalBlockerRows_ids_distinct
#print axioms finalBlockerRows_fields

end Zjson.Integration
