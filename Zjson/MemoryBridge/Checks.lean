/-
Concrete witnesses and the axiom census for the memory bridge.

The witnesses instantiate the input-buffer boundary, the converter's empty
scratch state, the private bytes resize success/failure, the presized dict
creation, the sink release/take, and the compact-Unicode extent contract.  The
`#print axioms` block is the evidence census: every listed declaration must
report only `propext`, `Classical.choice` and `Quot.sound` (or no axioms).
-/
import Zjson.MemoryBridge.Register
import Zjson.MemoryBridge.RefcountLane
import Zjson.MemoryBridge.ShippedFaultFreedom
import Zjson.MemoryBridge.GrowthWitness
import Zjson.CPython.MultiplicityChecks
import Zjson.CPython.PrivateChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Input-buffer witness -/

theorem witness_inputBoundary_result :
    ∃ res m' view,
      fusedBoundary (sampleOps .memoryView) witnessParser
        witnessEmptyPtr witnessMem witnessInputPtr = some (res, m', view) ∧
      m'.WF := by
  obtain ⟨res, m', view, hrun, hwf, hin⟩ :=
    witness_fusedBoundary_memoryView
  exact ⟨res, m', view, hrun, hwf⟩

/-! ## Empty scratch witness -/

theorem witness_scratch_empty_wf :
    (ScratchState.empty).WF Mem.empty := by
  unfold ScratchState.WF ScratchState.empty
  rfl

/-! ## Bytes sink witnesses -/

theorem witness_bytesSink_resize_ok :
    Invocation.Safe sampleSingletons
      { resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } ∧
    ({ resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } :
        Invocation).owned = resizeInvocation.owned ∧
    ({ resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } :
        Invocation).borrowed = resizeInvocation.borrowed := by
  have h := bytesSink_resize_ok_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := { resizeInvocation with
             heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) })
    (o := 9) (n := 4) witness_resizeInvocation_safe (witness_privateBytesPre 4 (by decide))
    witness_bytesResize_ok_post
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem witness_bytesSink_resize_fail :
    Invocation.Safe sampleSingletons
      ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩) ∧
    (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
      ⟨.memory, "resize", none, none⟩).owned := by
  have h := bytesSink_resize_fail_forgets (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := (resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩)
    (o := 9) (n := 16) (e := ⟨.memory, "resize", none, none⟩)
    witness_resizeInvocation_safe (witness_privateBytesPre 16 (by decide))
    (by intro x hx; simp at hx) (by simp) witness_bytesResize_error_post.2
  exact ⟨h.1, h.2.1⟩

theorem witness_sinkRelease_none :
    Invocation.Safe sampleSingletons (sinkRelease apiInvocation ⟨none⟩).1 ∧
      (sinkRelease apiInvocation ⟨none⟩).2.obj = none := by
  have h := sinkRelease_safe (S := sampleSingletons) (s := apiInvocation)
    (sink := ⟨none⟩) witness_apiInvocation_safe (by simp [BytesSink.Releaseable])
  exact ⟨h.1, h.2.1⟩

theorem witness_sinkTake_none :
    Invocation.Safe sampleSingletons (sinkTake apiInvocation ⟨none⟩).1 ∧
      (sinkTake apiInvocation ⟨none⟩).2.obj = none := by
  have h := sinkTake_safe (S := sampleSingletons) (s := apiInvocation)
    (sink := ⟨none⟩) witness_apiInvocation_safe (by simp [BytesSink.Releaseable])
  exact ⟨h.1, h.2⟩

/-! ## Dict-creation witness -/

theorem witness_dictSource_create :
    ∃ d : ObjId, (.newRef 9 : ApiResult) = .newRef d ∧
      CellIs (apiInvocation.alloc 9 (.dict [])) d (.dict []) ∧
      (apiInvocation.alloc 9 (.dict [])).owned = d :: apiInvocation.owned ∧
      Invocation.Safe sampleSingletons (apiInvocation.alloc 9 (.dict [])) := by
  obtain ⟨d, hr, hcell, hown, hbor, hsafe⟩ :=
    dictSource_create_safe (S := sampleSingletons) (E := pinnedEnv)
      (s := apiInvocation) witness_apiInvocation_safe witness_dictNewPresized_post
  exact ⟨d, hr, hcell, hown, hsafe⟩

/-! ## Compact-Unicode extent witness -/

def unicodeWitnessLen : Nat := 3

def unicodeWitnessMem : Mem :=
  (Mem.empty.alloc (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen)
    .cpython).2

def unicodeWitnessPtr : Ptr :=
  (Mem.empty.alloc (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen)
    .cpython).1

theorem witness_unicodeStorageAt :
    UnicodeStorageAt CpythonLayout.pinned.unicode unicodeWitnessMem unicodeWitnessPtr
      CpythonLayout.pinned.unicode.asciiHeaderSize 1 unicodeWitnessLen := by
  unfold UnicodeStorageAt
  refine ⟨Cell.fresh 0
      (CpythonLayout.pinned.unicode.asciiHeaderSize + unicodeWitnessLen) .cpython,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [unicodeWitnessMem, unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · rfl
  · simp [Cell.fresh]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [unicodeWitnessPtr, Mem.alloc, Mem.empty]
  · simp [Cell.fresh]

theorem witness_unicodeAscii_stores :
    ∀ k, k < unicodeWitnessLen →
      ∃ m' : Mem,
        unicodeWitnessPtr.store?
          unicodeWitnessMem (CpythonLayout.pinned.unicode.asciiHeaderSize + k) 0 = .ok m' :=
  newAsciiString_stores_succeed
    (CpythonLayout.Assumptions.unicode witness_pinnedLayout) witness_unicodeStorageAt

/-! ## Growth, Unicode, dict and wall witnesses -/

theorem witness_newUnicodeFromCodes_stores :
    ∀ o, o < unicodeWitnessLen →
      ∀ j, j < (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize →
        ∃ m' : Mem, unicodeWitnessPtr.store? unicodeWitnessMem
          ((newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).dataOffset +
            o * (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize + j)
          0 = .ok m' := by
  have hplan : newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41 =
      { dataOffset := CpythonLayout.pinned.unicode.asciiHeaderSize,
        unitSize := 1, delegatedAscii := false } := by
    unfold newUnicodeFromCodesPlan unicodeWidthDataOffset unicodeWidthUnitSize unicodeWidthC
    decide
  have hs : UnicodeStorageAt CpythonLayout.pinned.unicode unicodeWitnessMem
      unicodeWitnessPtr
      (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).dataOffset
      (newUnicodeFromCodesPlan CpythonLayout.pinned.unicode 0x41).unitSize
      unicodeWitnessLen := by
    rw [hplan]
    exact witness_unicodeStorageAt
  exact newUnicodeFromCodes_stores_succeed hs

theorem witness_newUnicodeKnown_ascii :
    (newUnicodeKnownPlan CpythonLayout.pinned.unicode 0x41).delegatedAscii = true ∧
      ∀ k, k < unicodeWitnessLen →
        BytesWritable unicodeWitnessMem unicodeWitnessPtr
          (CpythonLayout.pinned.unicode.asciiHeaderSize + k) 1 := by
  obtain ⟨hdel, -, -, hb⟩ :=
    newUnicodeKnown_ascii_delegation (L := CpythonLayout.pinned.unicode)
      (m := unicodeWitnessMem) (p := unicodeWitnessPtr)
      (byte_len := unicodeWitnessLen) (maxchar := 0x41)
      (CpythonLayout.Assumptions.unicode witness_pinnedLayout) (by decide)
      witness_unicodeStorageAt
  exact ⟨hdel, hb⟩

theorem witness_sink_empty_wf :
    SinkState.WF 16 ⟨none, none, 0, 0⟩ Mem.empty := by
  unfold SinkState.WF
  exact ⟨by decide, rfl, rfl⟩

theorem witness_buffer_fits :
    NoOwnerEnsure m1Alloc Mem.empty
      { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 }
      0 (.ok { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 }
        Mem.empty) :=
  NoOwnerEnsure.fits Mem.empty
    { heap := none, len := 0, cap := 512, inlineBytes := fun _ => 0 } 0
    (by decide) (by decide)

theorem witness_dictLoop_nil :
    DictLoopOk sampleSingletons 0 apiInvocation [] apiInvocation :=
  DictLoopOk.nil apiInvocation

/-! ## R4 closure witnesses -/

theorem witness_inputOps_not_entail_parserAdmissible :
    ∃ (ops : InputOps) (run : Mem → Span → ParseResult × Mem),
      ops.Admissible ∧ ¬ ParserAdmissible run :=
  inputOps_admissible_not_entail_parserAdmissible

theorem witness_memorySafety_nonInputCell_loss :
    ∃ (B : BoundaryAssumptions) (d : DocPtr) (m0 m1 : Mem) (bs : Bytes)
      (events : List BoundaryEvent) (kind : RunOutcomeKind)
      (initialError finalError : Bool) (id : AllocId) (c : Cell),
      MemorySafety B d m0 m1 bs events kind initialError finalError ∧
      m0.cells id = some c ∧ m1.cells id = none ∧ id ≠ d.ptr.prov.id :=
  memorySafety_allows_nonInputCell_loss

theorem witness_c3_strengthened_memoryView :
    C3StrengthenedPostClauses (sampleOps .memoryView) :=
  sampleOps_c3_clauses .memoryView

theorem witness_c3_exact_span_posts :
    (∀ {E : Env} {s : Invocation} {o : ObjId} {p q : Nat} {n m : Int},
      (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
          (.int 0) [.num (p : Int), .num n] s →
      (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0]
          (.int 0) [.num (q : Int), .num m] s →
        p = q ∧ n = m) ∧
    (∀ {E : Env} {s : Invocation} {o : ObjId} {p q : Nat} {n m : Int},
      (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
          (.raw p) [.num n] s →
      (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0]
          (.raw q) [.num m] s →
        p = q ∧ n = m) :=
  ⟨fun hp hq => bytesAsStringAndSize_raw_deterministic hp hq,
    fun hp hq => unicodeAsUTF8AndSize_raw_deterministic hp hq⟩

theorem witness_imageOpsWith_c3_bridge (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor) :
    (imageOpsWith kindOf descOf).Admissible ∧
      C3StrengthenedPostClauses (imageOpsWith kindOf descOf) :=
  imageOpsWith_c3_bridge kindOf descOf

/-! ## Axiom census -/

#print axioms Zjson.MemoryBridge.fusedBoundary_preserves
#print axioms Zjson.MemoryBridge.docView_success_view
#print axioms Zjson.MemoryBridge.docView_fail_preserves_input
#print axioms Zjson.MemoryBridge.witness_fusedBoundary_memoryView
#print axioms Zjson.MemoryBridge.m1Alloc_admissible
#print axioms Zjson.MemoryBridge.sliceAlloc_ok_spec
#print axioms Zjson.MemoryBridge.copyLoop_spec
#print axioms Zjson.MemoryBridge.scratchEnsure_ok_spec
#print axioms Zjson.MemoryBridge.scratchDeinit_spec
#print axioms Zjson.MemoryBridge.bytesSink_resize_ok_bytes
#print axioms Zjson.MemoryBridge.bytesSink_resize_ok_safe
#print axioms Zjson.MemoryBridge.bytesSink_resize_fail_forgets
#print axioms Zjson.MemoryBridge.sinkRelease_safe
#print axioms Zjson.MemoryBridge.sinkTake_safe
#print axioms Zjson.MemoryBridge.bytesSink_copy_return_safe
#print axioms Zjson.MemoryBridge.newAsciiString_write_bounds
#print axioms Zjson.MemoryBridge.newUnicodeKnown_write_bounds
#print axioms Zjson.MemoryBridge.unicodeNew_failure_no_write
#print axioms Zjson.MemoryBridge.dictSource_create_safe
#print axioms Zjson.MemoryBridge.dictSource_pair_success
#print axioms Zjson.MemoryBridge.dictSource_pair_failure
#print axioms Zjson.MemoryBridge.acquire_duplicate_not_safe
#print axioms Zjson.MemoryBridge.bytesAsString_raw_canonical
#print axioms Zjson.MemoryBridge.bufferRelease_token_post_eq_register
#print axioms Zjson.MemoryBridge.privateBytesPre_has_contract
#print axioms Zjson.MemoryBridge.sourceAnchors_sha256_shaped
#print axioms Zjson.MemoryBridge.obligations_cover_areas
#print axioms Zjson.MemoryBridge.externalSystems_cover
#print axioms Zjson.MemoryBridge.northStar_not_complete
#print axioms Zjson.MemoryBridge.witness_unicodeStorageAt
#print axioms Zjson.MemoryBridge.unicodeWidthC_le_max
#print axioms Zjson.MemoryBridge.unicodeWidthC_ascii_iff
#print axioms Zjson.MemoryBridge.unicodeWrite_bounds
#print axioms Zjson.MemoryBridge.unicodeKind_width_geometry
#print axioms Zjson.MemoryBridge.newUnicodeKnown_ascii_delegation
#print axioms Zjson.MemoryBridge.newUnicodeKnown_compact_write_bounds
#print axioms Zjson.MemoryBridge.newUnicodeKnown_plan_matches_layout
#print axioms Zjson.MemoryBridge.newUnicodeFromCodes_write_bounds
#print axioms Zjson.MemoryBridge.newUnicodeFromCodes_stores_succeed
#print axioms Zjson.MemoryBridge.newUnicodeFromCodes_plan_matches_layout
#print axioms Zjson.MemoryBridge.dictSource_hash_success_known_pre
#print axioms Zjson.MemoryBridge.dictSource_hash_failure
#print axioms Zjson.MemoryBridge.dictSource_pair_replace
#print axioms Zjson.MemoryBridge.dictPairSuccess_of_frame
#print axioms Zjson.MemoryBridge.dictSourceLoop_ok
#print axioms Zjson.MemoryBridge.dictSourceLoop_fail
#print axioms Zjson.MemoryBridge.Ptr.store_preserves_readable_of_ne
#print axioms Zjson.MemoryBridge.writeRange_spec
#print axioms Zjson.MemoryBridge.copyRange_spec
#print axioms Zjson.MemoryBridge.sinkGrow_fail_spec
#print axioms Zjson.MemoryBridge.noOwnerEnsure_fail_spec
#print axioms Zjson.MemoryBridge.noOwnerEnsure_ok_spec
#print axioms Zjson.MemoryBridge.ownerEnsure_fail_spec
#print axioms Zjson.MemoryBridge.ownerEnsure_ok_spec
#print axioms Zjson.MemoryBridge.parserAdmissible_not_automatic
#print axioms Zjson.MemoryBridge.bytesAsStringAndSize_raw_exact
#print axioms Zjson.MemoryBridge.unicodeAsUTF8AndSize_raw_exact
#print axioms Zjson.MemoryBridge.bytesAsStringAndSize_raw_deterministic
#print axioms Zjson.MemoryBridge.unicodeAsUTF8AndSize_raw_deterministic
#print axioms Zjson.MemoryBridge.inputOps_admissible_closed
#print axioms Zjson.MemoryBridge.inputOps_admissible_not_entail_parserAdmissible
#print axioms Zjson.MemoryBridge.MaterializeTransitionAdmissible
#print axioms Zjson.MemoryBridge.parserAdmissible_of_materializeTransition
#print axioms Zjson.MemoryBridge.memorySafety_allows_nonInputCell_loss
#print axioms Zjson.MemoryBridge.bytesAsString_raw_exact
#print axioms Zjson.MemoryBridge.bytesAsStringAndSize_raw_len_exact
#print axioms Zjson.MemoryBridge.byteArrayAsString_raw_exact
#print axioms Zjson.MemoryBridge.byteArraySize_exact
#print axioms Zjson.MemoryBridge.unicodeAsUTF8AndSize_raw_len_exact
#print axioms Zjson.MemoryBridge.objectGetBuffer_raw_len_exact
#print axioms Zjson.MemoryBridge.imageOpsWith_admissible
#print axioms Zjson.MemoryBridge.imageOpsWith_c3_bridge
#print axioms Zjson.MemoryBridge.imageOps_admissible
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.rawRepr_objPtr
#print axioms Zjson.CPython.bytesAsString_post_exact
#print axioms Zjson.CPython.bytesAsStringAndSize_post_exact
#print axioms Zjson.CPython.unicodeAsUTF8AndSize_post_exact
#print axioms Zjson.MemoryBridge.bufferRelease_token_post_eq
#print axioms Zjson.MemoryBridge.objectGetBuffer_release_targets_token
#print axioms Zjson.CPython.releaseBufferToken_lastReference
#print axioms Zjson.CPython.releaseBufferToken_preserves_other_ref
#print axioms Zjson.CPython.releaseBufferToken_multiSafe
#print axioms Zjson.CPython.byteArrayResize_refused_of_activeExport
#print axioms Zjson.CPython.byteArrayResize_succeeds_of_no_export
#print axioms Zjson.CPython.byteArrayResize_succeeds_after_release
#print axioms Zjson.CPython.bufferRefusalClass_memoryView_noncontiguous
#print axioms Zjson.CPython.memoryView_descriptor_exporter
#print axioms Zjson.MemoryBridge.C3StrengthenedPostClauses
#print axioms Zjson.MemoryBridge.inputOps_admissible_of_c3_clauses
#print axioms Zjson.MemoryBridge.c3_clauses_of_inputOps_admissible
#print axioms Zjson.MemoryBridge.sampleOps_c3_clauses
#print axioms Zjson.MemoryBridge.sinkGrow_ok_spec
#print axioms Zjson.MemoryBridge.witness_sinkGrow_ok_empty
#print axioms Zjson.MemoryBridge.witness_inputOps_not_entail_parserAdmissible
#print axioms Zjson.MemoryBridge.witness_memorySafety_nonInputCell_loss
#print axioms Zjson.MemoryBridge.witness_c3_strengthened_memoryView
#print axioms Zjson.MemoryBridge.witness_c3_exact_span_posts
#print axioms Zjson.MemoryBridge.witness_imageOpsWith_c3_bridge
#print axioms Zjson.CPython.Invocation.acquire_multiSafe
#print axioms Zjson.CPython.Invocation.acquire_duplicate_multiSafe
#print axioms Zjson.CPython.Invocation.releaseOne_multiSafe
#print axioms Zjson.CPython.Invocation.Safe.toMultiSafe
#print axioms Zjson.CPython.witness_duplicate_singleton_multiSafe
#print axioms Zjson.MemoryBridge.sourceSlices_anchored
#print axioms Zjson.MemoryBridge.sourceSlices_nonempty
#print axioms Zjson.MemoryBridge.sourceSlices_anchor_check
#print axioms Zjson.MemoryBridge.witness_newUnicodeFromCodes_stores
#print axioms Zjson.MemoryBridge.witness_newUnicodeKnown_ascii
#print axioms Zjson.MemoryBridge.witness_sink_empty_wf
#print axioms Zjson.MemoryBridge.witness_buffer_fits
#print axioms Zjson.MemoryBridge.witness_dictLoop_nil
#print axioms Zjson.MemoryBridge.dictPairSuccess_of_insert
#print axioms Zjson.MemoryBridge.dictPairSuccess_of_replace
#print axioms Zjson.MemoryBridge.dictPairFailure_of_hash
#print axioms Zjson.MemoryBridge.dictPairFailure_of_set
#print axioms Zjson.MemoryBridge.mem_pairIds_fst
#print axioms Zjson.MemoryBridge.mem_pairIds_snd
#print axioms Zjson.MemoryBridge.pairIds_cons
#print axioms Zjson.MemoryBridge.Ptr.Readable.cells_congr
#print axioms Zjson.MemoryBridge.Ptr.Readable.same_cells
#print axioms Zjson.MemoryBridge.Ptr.inBounds_of_cell
#print axioms Zjson.MemoryBridge.Ptr.store?_meta
#print axioms Zjson.MemoryBridge.Ptr.storeByte?_exists
#print axioms Zjson.MemoryBridge.SinkState.WF_cells_congr
#print axioms Zjson.MemoryBridge.growCap4Aux_some
#print axioms Zjson.MemoryBridge.maxUsize_div4
#print axioms Zjson.MemoryBridge.bufGrowCap_some
#print axioms Zjson.MemoryBridge.writeRangeAux_spec
#print axioms Zjson.MemoryBridge.copyRangeAux_spec
#print axioms Zjson.MemoryBridge.copyRange_zero
#print axioms Zjson.MemoryBridge.copyRangeAux_preserves_readable_before
#print axioms Zjson.MemoryBridge.copyRange_preserves_readable_before
#print axioms Zjson.MemoryBridge.sliceAlloc_ok_fields
#print axioms Zjson.MemoryBridge.sliceAlloc_ok_fresh
#print axioms Zjson.MemoryBridge.rawFree_alloc_cells
#print axioms Zjson.MemoryBridge.newAsciiString_stores_succeed
#print axioms Zjson.MemoryBridge.unicodeKind_layout

#check Zjson.MemoryBridge.fusedBoundary_preserves
#check Zjson.MemoryBridge.scratchEnsure_ok_spec
#check Zjson.MemoryBridge.bytesSink_resize_fail_forgets
#check Zjson.MemoryBridge.dictSource_pair_success
#check Zjson.MemoryBridge.acquire_duplicate_not_safe
#check Zjson.MemoryBridge.MaterializeTransitionAdmissible

end Zjson.MemoryBridge
