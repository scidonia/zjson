/-
# C3/C5 memory-safety integration

The M1 memory model, the source-level input boundary and the builder/encoder
memory contracts already prove their own scoped statements.  This module
assembles the parts that are closed and leaves the frame/span/refcount walls
explicit:

* `LoadsBoundaryContract` packages the two source obligations for the shipped
  `fusedLoads` boundary: `InputOps.Admissible` for `docView` and
  `ParserAdmissible` for the parser call.  Given that contract,
  `loadsBoundary_preserves` is `MemoryBridge.fusedBoundary_preserves`: the
  final memory is well formed, the caller input and static empty cells are
  preserved, and the deferred buffer release is accounted for on every path.
* `loadsBoundary_parser_admissible_of_transition` turns the named
  `MaterializeTransitionAdmissible` frame obligation into `ParserAdmissible`.
* `not_all_boundaries_parser_admissible` and `memorySafety_not_frame_property`
  restate the two counterexample walls that prevent reading the boundary or
  the run-level `MemorySafety` record as a whole-parser frame theorem.
The shipped-encoder closure and snapshot target live in the separate
`Zjson.Integration.EncoderClosure` module to keep the CPython
Options/ShippedEncoderClosure lane disjoint from the CPython Contract lane
imported by the memory-bridge register.

The free C3 span walls (`bytesAsStringAndSize_raw_arbitrary`,
`unicodeAsUTF8AndSize_raw_arbitrary`, `inputOps_admissible_wall`) are
catalogued in `Zjson.Integration.Walls`; no C3 contract instance is
invented here, while the bytearray-query and buffer-acquisition contracts are
exact at the C3 post level, the memoryview pointer correspondence is closed by
the descriptor-aware `Ptr.bufferPtr` realization, active-export release
survival is closed by `Invocation.ExportSurvival` and the raw-payload cell-image
release contract, and unique-token active-record release is closed by the
`BufferTokenProvenance` contract theorems.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.C3Interface
import Zjson.MemoryBridge.ParserFrameWall
import Zjson.ParserProof.FusedRefinement.Consequences

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.ParserProof.FusedRefinement

/-- The two source obligations of the shipped `docView`-plus-parser boundary. -/
def LoadsBoundaryContract (ops : InputOps)
    (run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem) : Prop :=
  Zjson.MemoryBridge.InputOps.Admissible ops ∧ ParserAdmissible run

/-- The proved source-boundary preservation theorem, stated at the contract
boundary used by the integration layer. -/
theorem loadsBoundary_preserves
    {ops : InputOps} {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    {empty o : Ptr} {m : Mem}
    (hc : LoadsBoundaryContract ops run)
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        m'.cells empty.prov.id = some c) ∧
      (view = none → m' = m) :=
  Zjson.MemoryBridge.fusedBoundary_preserves hc.1 hc.2 hwf hempty hinput hdist

/-- A parser supplied through the named materialize transition frame is
`ParserAdmissible`. -/
theorem loadsBoundary_parser_admissible_of_transition
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    (h : MaterializeTransitionAdmissible
      (fun m span res m' => run m span = (res, m'))) :
    ParserAdmissible run :=
  Zjson.MemoryBridge.parserAdmissible_of_materializeTransition h

/-- The input-buffer contract alone does not force the parser frame. -/
theorem not_all_boundaries_parser_admissible :
    ¬ ∀ (ops : InputOps) (run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem),
      Zjson.MemoryBridge.InputOps.Admissible ops → ParserAdmissible run := by
  intro hall
  obtain ⟨ops, run, hops, hnot⟩ :=
    Zjson.MemoryBridge.inputOps_admissible_not_entail_parserAdmissible
  exact hnot (hall ops run hops)

/-- The run-level `MemorySafety` record is not a frame theorem for cells
outside the input buffer. -/
theorem memorySafety_not_frame_property :
    ∃ (B : BoundaryAssumptions) (d : DocPtr) (m0 m1 : Mem) (bs : Bytes)
      (events : List BoundaryEvent) (kind : RunOutcomeKind)
      (initialError finalError : Bool) (id : Zjson.Core.AllocId) (c : Cell),
      MemorySafety B d m0 m1 bs events kind initialError finalError ∧
      m0.cells id = some c ∧ m1.cells id = none ∧ id ≠ d.ptr.prov.id :=
  Zjson.MemoryBridge.memorySafety_allows_nonInputCell_loss

/-- The clause-named C3 interface entails the shipped `InputOps.Admissible`
contract; this is the interface direction only, not a C3 postOk realization. -/
theorem c3_clauses_imply_inputOps {ops : InputOps}
    (h : Zjson.MemoryBridge.C3StrengthenedPostClauses ops) :
    Zjson.MemoryBridge.InputOps.Admissible ops :=
  Zjson.MemoryBridge.inputOps_admissible_of_c3_clauses h

end Zjson.Integration
