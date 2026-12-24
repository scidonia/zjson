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

The former raw C3 span slack is closed at the contract level:
`bytesAsString`, `bytesAsStringAndSize` and `unicodeAsUTF8AndSize` now fix the
canonical `bufferPtrRepr` pointer, and `ShippedFaultFreedom.imageOpsWith_c3_bridge` realizes
the `InputOps.Admissible` / `C3StrengthenedPostClauses` bundle over the
payload image.  `MemoryCarrierComponents` packages the memory-side fields of
Z5's `ShippedMemorySafetyCertificate` (fault-free loads boundary, docView
failure preservation, single buffer release, C3 clause equivalence and image
bridge) and is discharged from any `LoadsBoundaryContract`; the concrete
`imageOpsWith` + admissible parser instance provides non-vacuity.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.C3Interface
import Zjson.MemoryBridge.ParserFrameWall
import Zjson.MemoryBridge.ParserFrame
import Zjson.MemoryBridge.ShippedFaultFreedom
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
contract; the exact C3 contract instances and image realization are in
`C3Walls` and `C3Model`. -/
theorem c3_clauses_imply_inputOps {ops : InputOps}
    (h : Zjson.MemoryBridge.C3StrengthenedPostClauses ops) :
    Zjson.MemoryBridge.InputOps.Admissible ops :=
  Zjson.MemoryBridge.inputOps_admissible_of_c3_clauses h

/-- The memory-side component bundle of Z5's `ShippedMemorySafetyCertificate`.
Every field is stated at the exact certificate type so Z5 can fill its memory
fields directly from this structure; the parser source/refinement fields stay
in the parser lane. -/
structure MemoryCarrierComponents (ops : InputOps)
    (run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem) : Prop where
  input_boundary : ops.Admissible
  parser_frame : ParserAdmissible run
  c3_span_exact :
    (∀ {E : Zjson.CPython.Env} {s : Zjson.CPython.Invocation}
        {o : Zjson.CPython.ObjId} {p : Nat} {n : Int},
      (Zjson.CPython.bytesAsStringAndSize E).postOk s
          [.obj (some o), .num 0, .num 0] (.int 0)
          [.num (p : Int), .num n] s ↔
        ∃ bt, Zjson.CPython.CellIs s o (.bytes bt) ∧
          p = Zjson.CPython.bufferPtrRepr o 0 ∧ n = bt.size) ∧
    (∀ {E : Zjson.CPython.Env} {s : Zjson.CPython.Invocation}
        {o : Zjson.CPython.ObjId} {p : Nat} {n : Int},
      (Zjson.CPython.unicodeAsUTF8AndSize E).postOk s
          [.obj (some o), .num 0] (.raw p) [.num n] s ↔
        ∃ st, Zjson.CPython.CellIs s o (.str st) ∧
          p = Zjson.CPython.bufferPtrRepr o 0 ∧ n = st.utf8Length)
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
  c3_interface_equiv :
    ∀ {q : InputOps}, C3StrengthenedPostClauses q ↔ q.Admissible
  image_ops_bridge :
    ∀ kindOf : Zjson.CPython.ObjId → InputKind,
      (imageOps kindOf).Admissible ∧
        C3StrengthenedPostClauses (imageOps kindOf)

/-- Every memory-side component follows from the two source obligations of the
shipped boundary. -/
theorem memoryCarrierComponents_of_contract {ops : InputOps}
    {run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem}
    (hc : LoadsBoundaryContract ops run) :
    MemoryCarrierComponents ops run where
  input_boundary := hc.1
  parser_frame := hc.2
  c3_span_exact :=
    ⟨fun {_} {_} {_} {_} {_} =>
        Zjson.MemoryBridge.bytesAsStringAndSize_raw_exact,
     fun {_} {_} {_} {_} {_} =>
        Zjson.MemoryBridge.unicodeAsUTF8AndSize_raw_exact⟩
  loads_boundary_fault_free := by
    intro empty o m hwf hempty hinput hdist
    exact Zjson.MemoryBridge.fusedBoundary_fault_free hc.1 hc.2
      hwf hempty hinput hdist
  docview_fail_preserves := by
    intro empty o m m' why hempty hinput hdist hres
    exact Zjson.MemoryBridge.docView_fail_preserves_input hc.1
      hempty hinput hdist hres
  docview_release_once := by
    intro empty o m m1 view hwf hempty hinput hdist hres htok
    exact Zjson.MemoryBridge.docView_release_once hc.1
      hwf hempty hinput hdist hres htok
  c3_interface_equiv := fun {_} =>
    ⟨Zjson.MemoryBridge.inputOps_admissible_of_c3_clauses,
     Zjson.MemoryBridge.c3_clauses_of_inputOps_admissible⟩
  image_ops_bridge := Zjson.MemoryBridge.imageOps_c3_bridge

/-- The descriptor-aware payload image with any admissible parser frame is a
memory carrier; in particular `allocParser` gives a non-vacuous instance. -/
theorem memoryCarrierComponents_imageOpsWith
    (kindOf : Zjson.CPython.ObjId → InputKind)
    (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
    (run : Mem → Zjson.MemoryBridge.Span →
      Zjson.MemoryBridge.ParseResult × Mem)
    (hrun : ParserAdmissible run) :
    MemoryCarrierComponents (imageOpsWith kindOf descOf) run := by
  have hbridge := Zjson.MemoryBridge.imageOpsWith_c3_bridge kindOf descOf
  exact memoryCarrierComponents_of_contract ⟨hbridge.1, hrun⟩

/-- A concrete non-vacuous memory carrier: the payload-image input boundary and
the allocating parser.  This is the memory-side non-vacuity witness; parser
source agreement is a separate carrier obligation. -/
theorem memoryCarrierComponents_witness :
    MemoryCarrierComponents
      (imageOpsWith (fun _ => .bytes) (fun _ => none))
      Zjson.MemoryBridge.allocParser :=
  memoryCarrierComponents_imageOpsWith (fun _ => .bytes) (fun _ => none)
    Zjson.MemoryBridge.allocParser Zjson.MemoryBridge.allocParser_admissible

end Zjson.Integration
