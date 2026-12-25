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
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.DictMultiplicity
import Zjson.MemoryBridge.UnicodeStorage
import Zjson.ParserProof.FusedRefinement.ShippedParserCarrier
import Zjson.ParserProof.FusedRefinement.Consequences

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge
open Zjson.ParserProof.FusedRefinement

/-! ## Shipped materialize parser frame -/

/-- The P6 witness-qualified parser frame re-exported at the M1 boundary:
for every UTF-8 checker `u`, the shipped tiny builder frames every pre-existing
cell, and the witness materialize transition over a fresh internal call-local
outcome cell satisfies `MaterializeTransitionAdmissible` and
`ParserAdmissible`.  This is not the caller-supplied ABI outcome-cell
transition: writing a pre-existing outcome cell changes that cell. -/
theorem shippedParserFrame_witness
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp) :
    Zjson.ParserProof.FusedRefinement.TinyCallCellFrame
        Zjson.ParserProof.FusedRefinement.shippedTinyOps ∧
      MaterializeTransitionAdmissible
        (fun m span res m' =>
          Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u m span =
            (res, m')) ∧
      ParserAdmissible
        (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) :=
  Zjson.ParserProof.FusedRefinement.shippedParserCarrier_witnessMaterializeFrame u

/-- The generic P6 all-cell source materialize frame instantiated at the
concrete shipped operations, tiny builder, and layout, for every UTF-8 checker
and explicit outcome cell.  Every branch, including the deferred-deinit fail
exits, keeps well-formed memory and retains every pre-existing cell except the
explicit outcome cell `outDesc.alloc`; this is the exact `id ≠ outDesc.alloc`
form, not a caller-supplied ABI all-cell frame. -/
theorem shippedParserFrame_generic
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : Zjson.Core.PtrDesc)
    (r : Zjson.ParserProof.FusedRefinement.MaterializeInnerResult) (m' : Mem)
    (h : Zjson.ParserProof.FusedRefinement.materializeInnerSourcePost
      Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
      Zjson.MemoryBridge.dictEnv
      (Zjson.ParserProof.FusedRefinement.sourceFullInvOps
        Zjson.CPython.sampleSingletons Zjson.MemoryBridge.m1Alloc
        Zjson.MemoryBridge.dictEnv Zjson.MemoryBridge.m1Alloc_admissible
        (by decide : Zjson.MemoryBridge.dictEnv.layout.sequence.Assumptions)
        (by decide : Zjson.MemoryBridge.dictEnv.layout.unicode.Assumptions))
      Zjson.ParserProof.FusedRefinement.shippedTinyOps u m doc n outDesc =
        (r, m'))
    (hwf : m.WF)
    (hdoc0 : ∀ i, i < n → doc.Readable
      (Zjson.ParserProof.FusedRefinement.materializeInnerWriteOutcome
        m outDesc 0 0 0) i) :
    m'.WF ∧
      ∀ (id : Zjson.Core.AllocId) (c : Cell), m.cells id = some c →
        id ≠ outDesc.alloc → m'.cells id = some c := by
  have hL : Zjson.MemoryBridge.dictEnv.layout.sequence.Assumptions := by decide
  have hU : Zjson.MemoryBridge.dictEnv.layout.unicode.Assumptions := by decide
  have hInit : Zjson.CPython.Invocation.MultiSafe Zjson.CPython.sampleSingletons
      (Zjson.ParserProof.FusedRefinement.materializeInnerInitialInvocation
        Zjson.CPython.sampleSingletons) :=
    Zjson.CPython.Invocation.Safe.toMultiSafe
      (by decide : Zjson.CPython.Invocation.Safe Zjson.CPython.sampleSingletons
        (Zjson.ParserProof.FusedRefinement.materializeInnerInitialInvocation
          Zjson.CPython.sampleSingletons))
  exact Zjson.ParserProof.FusedRefinement.materializeInnerSourcePost_frame
    (S := Zjson.CPython.sampleSingletons) (A := Zjson.MemoryBridge.m1Alloc)
    (E := Zjson.MemoryBridge.dictEnv)
    Zjson.MemoryBridge.m1Alloc_admissible hL hU hInit
    Zjson.ParserProof.FusedRefinement.shippedTinyOps
    Zjson.ParserProof.FusedRefinement.shippedTinyOps_cellFrame
    u m doc n outDesc r m' h hwf hdoc0

/-- A concrete non-vacuous witness for the witness-qualified shipped parser
frame (the passing UTF-8 checker over a fresh internal outcome cell). -/
theorem shippedParserFrame_nonvacuous :
    ∃ u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp,
      MaterializeTransitionAdmissible
        (fun m span res m' =>
          Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u m span =
            (res, m')) ∧
      ParserAdmissible
        (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) :=
  let u := Zjson.ParserProof.FusedRefinement.materializeInnerWitnessUtf8Accept
  ⟨u, (shippedParserFrame_witness u).2.1, (shippedParserFrame_witness u).2.2⟩

/-- The M7 parser-frame component certificate: the shipped tiny all-cell frame,
the witness-qualified materialize transition/ParserAdmissible surface for any
checker, a concrete non-vacuity witness, and the allocating parser witnesses. -/
structure ShippedParserFrameCertificate : Prop where
  tiny_frame : Zjson.ParserProof.FusedRefinement.TinyCallCellFrame
    Zjson.ParserProof.FusedRefinement.shippedTinyOps
  witness_frame : ∀ u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp,
    MaterializeTransitionAdmissible
      (fun m span res m' =>
        Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u m span =
          (res, m')) ∧
    ParserAdmissible
      (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u)
  witness_exists : ∃ u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp,
    ParserAdmissible
      (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u)
  alloc_parser : ParserAdmissible allocParser
  alloc_nonidentity :
    ∃ (run : Mem → Zjson.MemoryBridge.Span → Zjson.MemoryBridge.ParseResult × Mem)
      (m : Mem) (span : Zjson.MemoryBridge.Span)
      (res : Zjson.MemoryBridge.ParseResult) (m' : Mem)
      (id : Zjson.Core.AllocId) (c : Cell),
      ParserAdmissible run ∧ run m span = (res, m') ∧
        m'.cells id = some c ∧ m.cells id = none

theorem shippedParserFrame_certificate : ShippedParserFrameCertificate where
  tiny_frame := Zjson.ParserProof.FusedRefinement.shippedTinyOps_cellFrame
  witness_frame := fun u =>
    ⟨(shippedParserFrame_witness u).2.1, (shippedParserFrame_witness u).2.2⟩
  witness_exists :=
    let u := Zjson.ParserProof.FusedRefinement.materializeInnerWitnessUtf8Accept
    ⟨u, (shippedParserFrame_witness u).2.2⟩
  alloc_parser := allocParser_admissible
  alloc_nonidentity := allocParser_nonidentity

/-! ## The two source obligations of the shipped `docView`-plus-parser boundary. -/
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
    ∀ {S : Zjson.CPython.Singletons} {s : Zjson.CPython.Invocation}
      {d k v : Zjson.CPython.ObjId} {es : List (Zjson.CPython.ObjId × Zjson.CPython.ObjId)}
      {c : Zjson.CPython.HeapObject},
      Zjson.CPython.Invocation.MultiSafe S s → s.heap.lookup d = some c →
        c.obj = .dict es → s.heap.live k = true → s.heap.live v = true →
        ((es ++ [(k, v)]).map Prod.fst).Nodup →
        s.heap.keysDistinct (es ++ [(k, v)]) = true →
          Zjson.CPython.Invocation.MultiSafe S (s.dictInsert d k v)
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

/-- The shipped parser-frame witness parser (`witnessMaterializeRun u`, fresh
internal outcome cell, arbitrary UTF-8 checker `u`) with the descriptor-aware
payload input carrier is a concrete `MemoryCarrierComponents` instance. -/
theorem memoryCarrierComponents_shippedWitness
    (kindOf : Zjson.CPython.ObjId → InputKind)
    (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
    (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp) :
    MemoryCarrierComponents (imageOpsWith kindOf descOf)
      (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u) :=
  memoryCarrierComponents_imageOpsWith kindOf descOf
    (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u)
    (shippedParserFrame_witness u).2.2

/-- The concrete memory-bridge component certificates exposed for Z5: parser
frame, input/C3 and docView components via `MemoryCarrierComponents`, the M6
BytesSink/Unicode/dict carriers, the error-slot discharge, and the reconciled
CPython boundary.  X3-X5 remain the named external assumptions. -/
structure MemoryBridgeComponentCertificates : Prop where
  parser_frame : ShippedParserFrameCertificate
  memory_carrier_shipped :
    ∀ (kindOf : Zjson.CPython.ObjId → InputKind)
      (descOf : Zjson.CPython.ObjId → Option Zjson.CPython.BufferDescriptor)
      (u : Zjson.ParserProof.FusedRefinement.Utf8CheckOp),
      MemoryCarrierComponents (imageOpsWith kindOf descOf)
        (Zjson.ParserProof.FusedRefinement.witnessMaterializeRun u)
  dict_source_carrier :
    Zjson.MemoryBridge.DictSourceCarrier Zjson.CPython.sampleSingletons
      Zjson.MemoryBridge.dictEnv Zjson.CPython.sampleInvocation
      (Zjson.CPython.sampleInvocation.alloc 9 (.dict [])) [] [] (.newRef 9)
  unicode_write_carrier :
    ∀ (L : Zjson.CPython.PyUnicodeLayout) (hL : L.Assumptions)
      (kind : Zjson.CPython.StrKind) (nchars : Nat),
      ∃ m p, UnicodeWriteCarrier L m p (unicodeDataOffset L kind)
        (unicodeUnitSize kind) nchars
  unicode_ascii_carrier :
    ∀ (L : Zjson.CPython.PyUnicodeLayout) (len : Nat) (hL : L.Assumptions),
      ∃ m p, UnicodeWriteCarrier L m p L.asciiHeaderSize 1 len ∧
        ∀ k, k < len → ∃ m' : Mem,
          p.store? m (L.asciiHeaderSize + k) 0 = .ok m'
  bytes_sink_create_carrier :
    ∀ {S : Zjson.CPython.Singletons} {E : Zjson.CPython.Env}
      {s t : Zjson.CPython.Invocation} {o : Zjson.CPython.ObjId} {n : Int},
      Zjson.CPython.Invocation.Safe S s → 0 ≤ n →
      (Zjson.CPython.bytesFromStringAndSize E).postOk s [.num 0, .num n]
          (.newRef o) [] t →
        Zjson.CPython.Invocation.Safe S t ∧
          BytesSinkCarrier S t ⟨some o⟩
  bytes_sink_resize_ok_carrier :
    ∀ {S : Zjson.CPython.Singletons} {E : Zjson.CPython.Env}
      {s t : Zjson.CPython.Invocation} {o : Zjson.CPython.ObjId} {n : Int}
      {sink : BytesSink},
      Zjson.CPython.Invocation.Safe S s → BytesSinkCarrier S s sink →
        sink.obj = some o → 0 ≤ n → ResizeOk E s t o n →
          Zjson.CPython.Invocation.Safe S t ∧
            BytesSinkCarrier S t sink
  bytes_sink_release_carrier :
    ∀ {S : Zjson.CPython.Singletons} {s : Zjson.CPython.Invocation}
      {sink : BytesSink},
      Zjson.CPython.Invocation.Safe S s → BytesSinkCarrier S s sink →
        Zjson.CPython.Invocation.Safe S (sinkRelease s sink).1 ∧
          (sinkRelease s sink).2.obj = none ∧
          BytesSinkCarrier S (sinkRelease s sink).1 (sinkRelease s sink).2
  dict_failure_errRefs_nil :
    ∀ {E : Zjson.CPython.Env} {s t : Zjson.CPython.Invocation}
      {d k val : Zjson.CPython.ObjId} {h : Int}
      {r : Zjson.CPython.ApiResult} {out : List Zjson.CPython.Arg}
      {e : Zjson.CPython.PyErr},
      (Zjson.CPython.dictSetItemKnownHash E).postErr s
          [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t →
        t.errRefs = []
  cpython_boundary_reconciled :
    Zjson.CPython.externalBoundary.length = 5 ∧
      (Zjson.CPython.externalBoundary.filter
        (fun e => e.status == .open)).length = 4 ∧
      (Zjson.CPython.externalBoundary.filter
        (fun e => e.status == .refuted)).length = 1 ∧
      (∀ e ∈ Zjson.CPython.externalBoundary,
        Zjson.CPython.BoundaryEntry.StatusContract e) ∧
      Nonempty Zjson.CPython.ReducedHashContract ∧
      Zjson.CPython.HashBoundaryClaimReduced

/-- The M7 component certificates are non-vacuous: every field is supplied by
the P6 parser frame and the M6 concrete carriers. -/
theorem memoryBridgeComponentCertificates :
    MemoryBridgeComponentCertificates where
  parser_frame := shippedParserFrame_certificate
  memory_carrier_shipped := by
    intro kindOf descOf u
    exact memoryCarrierComponents_shippedWitness kindOf descOf u
  dict_source_carrier := Zjson.MemoryBridge.witness_dictSourceCarrier_empty
  unicode_write_carrier := by
    intro L hL kind nchars
    exact Zjson.MemoryBridge.unicodeWriteCarrier_exists hL kind nchars
  unicode_ascii_carrier := by
    intro L len hL
    exact Zjson.MemoryBridge.newAsciiString_carrier L len hL
  bytes_sink_create_carrier := by
    intro S E s t o n hsafe hn hpost
    exact Zjson.MemoryBridge.bytesSink_create_carrier hsafe hn hpost
  bytes_sink_resize_ok_carrier := by
    intro S E s t o n sink hsafe hc hobj hn hpost
    exact Zjson.MemoryBridge.bytesSink_resize_ok_carrier hsafe hc hobj hn hpost
  bytes_sink_release_carrier := by
    intro S s sink hsafe hc
    exact Zjson.MemoryBridge.bytesSink_release_carrier hsafe hc
  dict_failure_errRefs_nil := by
    intro E s t d k val h r out e hpost
    exact Zjson.MemoryBridge.dictSource_pair_failure_errRefs_nil hpost
  cpython_boundary_reconciled := Zjson.CPython.boundary_status_reconciled

/-! ## Axiom census -/

#print axioms Zjson.Integration.shippedParserFrame_witness
#print axioms Zjson.Integration.shippedParserFrame_generic
#print axioms Zjson.Integration.shippedParserFrame_nonvacuous
#print axioms Zjson.Integration.shippedParserFrame_certificate
#print axioms Zjson.Integration.loadsBoundary_preserves
#print axioms Zjson.Integration.loadsBoundary_parser_admissible_of_transition
#print axioms Zjson.Integration.not_all_boundaries_parser_admissible
#print axioms Zjson.Integration.memorySafety_not_frame_property
#print axioms Zjson.Integration.c3_clauses_imply_inputOps
#print axioms Zjson.Integration.memoryCarrierComponents_of_contract
#print axioms Zjson.Integration.memoryCarrierComponents_imageOpsWith
#print axioms Zjson.Integration.memoryCarrierComponents_witness
#print axioms Zjson.Integration.memoryCarrierComponents_shippedWitness
#print axioms Zjson.Integration.memoryBridgeComponentCertificates

end Zjson.Integration
