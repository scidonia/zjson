/-
Closed instances for the C7 private contracts and the `#print axioms` census.

The witnesses discharge the folded private resize precondition on the sampled
bytes cell, exercise the successful resize under that precondition, the
Unicode failure and success paths, the private known-hash admission, the
reduced hash range, a measured combined-table probe with its entry bound, and
the in-place Unicode probe's offset bound.
-/
import Zjson.CPython.Private
import Zjson.CPython.AllocatorChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Private resize precondition -/

theorem witness_keyFree_resize : Invocation.KeyFree resizeInvocation 9 := by
  rw [Invocation.keyFree_iff_keyFreeB]
  decide

theorem witness_privateBytesPre (n : Int) (hn : 0 ≤ n) :
    PrivateBytesPre pinnedEnv resizeInvocation 9 n := by
  refine ⟨?_, witness_unshared, witness_keyFree_resize⟩
  unfold bytesResize
  exact ⟨bytesAbcd, ⟨.bytes bytesAbcd, 1, false⟩,
    ⟨⟨.bytes bytesAbcd, 1, false⟩, rfl, rfl⟩, rfl, hn, by decide, by decide⟩

theorem witness_privateBytesResize_error_safe :
    Invocation.Safe sampleSingletons
      ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩) :=
  privateBytesResize_error_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := (resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩)
    (o := 9) (n := 16) (r := .int (-1)) (out := [.obj none])
    (e := ⟨.memory, "resize", none, none⟩)
    witness_resizeInvocation_safe (witness_privateBytesPre 16 (by decide))
    (by intro x hx; simp at hx)
    witness_bytesResize_error_post.2

theorem witness_privateBytesResize_error_forgets :
    (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).owned ∧
      (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).borrowed ∧
      ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).heap.live 9 = false ∧
      (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
        ⟨.memory, "resize", none, none⟩).errRefs :=
  privateBytesResize_error_forgets (E := pinnedEnv) (s := resizeInvocation)
    (o := 9) (n := 16) (r := .int (-1)) (out := [.obj none])
    (e := ⟨.memory, "resize", none, none⟩)
    (witness_privateBytesPre 16 (by decide)) witness_bytesResize_error_post.2 (by simp)

theorem witness_bytesResize_ok_safe_keyFree :
    Invocation.Safe sampleSingletons
      { resizeInvocation with
        heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) } :=
  (bytesResize_ok_safe_keyFree (S := sampleSingletons) (E := pinnedEnv)
    (s := resizeInvocation)
    (t := { resizeInvocation with
             heap := resizeHeap.modify 9 (fun e => { e with obj := .bytes bytesAbcd }) })
    (o := 9) (n := 4) (r := .int 0) (out := [])
    witness_resizeInvocation_safe witness_keyFree_resize
    witness_bytesResize_ok_post).2.2.2.2

/-! ### Unicode allocation -/

theorem witness_unicodeNew_err_allocErr :
    AllocErrPost apiInvocation .null ⟨.memory, "PyUnicode_New", none, none⟩
      (apiInvocation.raise ⟨.memory, "PyUnicode_New", none, none⟩) :=
  unicodeNew_err_allocErr (E := pinnedEnv) (s := apiInvocation)
    (size := 3) (maxchar := 0x7F) (r := .null) (out := [])
    (e := ⟨.memory, "PyUnicode_New", none, none⟩)
    (t := apiInvocation.raise ⟨.memory, "PyUnicode_New", none, none⟩)
    ⟨rfl, rfl, rfl, rfl⟩

theorem witness_unicodeNew_err_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.raise ⟨.memory, "PyUnicode_New", none, none⟩) :=
  unicodeNew_err_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation)
    (t := apiInvocation.raise ⟨.memory, "PyUnicode_New", none, none⟩)
    (size := 3) (maxchar := 0x7F) (r := .null) (out := [])
    (e := ⟨.memory, "PyUnicode_New", none, none⟩)
    witness_apiInvocation_safe
    ⟨rfl, rfl, rfl, rfl⟩

theorem witness_unicodeNew_ok_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.alloc 9 (.str ⟨.ascii, [0x41, 0x42, 0x43]⟩)) :=
  unicodeNew_ok_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation)
    (t := apiInvocation.alloc 9 (.str ⟨.ascii, [0x41, 0x42, 0x43]⟩))
    (size := 3) (maxchar := 0x7F) (r := .newRef 9) (out := [])
    witness_apiInvocation_safe
    (by unfold unicodeNew; decide)
    witness_unicodeNew_post.2
    (by
      intro o hr
      cases hr
      exact ⟨by decide, by decide, by decide⟩)

/-! ### Private dict entry points -/

theorem witness_dictNewPresized_err_allocErr :
    AllocErrPost apiInvocation .null ⟨.memory, "_PyDict_NewPresized", none, none⟩
      (apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩) :=
  dictNewPresized_err_allocErr (E := pinnedEnv) (s := apiInvocation)
    (m := 8) (r := .null) (out := [])
    (e := ⟨.memory, "_PyDict_NewPresized", none, none⟩)
    (t := apiInvocation.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩)
    ⟨rfl, rfl, rfl, rfl⟩

theorem witness_knownHash_ok_post :
    (dictSetItemKnownHash pinnedEnv).postOk apiInvocation
      [.obj (some 7), .obj (some 4), .obj (some 6), .num 97]
      (.int 0) [] (apiInvocation.dictUpsert 7 4 6) := by
  unfold dictSetItemKnownHash
  exact ⟨rfl, rfl⟩

theorem witness_knownHash_ok_reference :
    (apiInvocation.dictUpsert 7 4 6).owned = apiInvocation.owned ∧
      (apiInvocation.dictUpsert 7 4 6).borrowed = apiInvocation.borrowed ∧
      (apiInvocation.dictUpsert 7 4 6).err = apiInvocation.err :=
  knownHash_ok_reference_unchanged witness_knownHash_ok_post

theorem witness_knownHash_admits :
    (dictSetItemKnownHash pinnedEnv).Admits apiInvocation
      [.obj (some 7), .obj (some 4), .obj (some 6),
        .num (hashScalar
          (((apiInvocation.heap.lookup 4).map (fun c => c.obj.hashModelB)).getD 0))] :=
  knownHash_admits_of_model (E := pinnedEnv) (s := apiInvocation)
    (d := 7) (k := 4) (v := 6) (es := [(4, 6), (5, 6)])
    rfl ⟨⟨.dict [(4, 6), (5, 6)], 1, false⟩, rfl, rfl⟩ (by decide) (by decide)

/-! ### Hash type -/

theorem witness_hashOverflowObj :
    ¬ PyHashT hashOverflowObj.hashModelB := hashOverflowObj_not_PyHashT

theorem witness_hashModelB_not_bounded :
    ¬ ∀ o : PyObject, PyHashT o.hashModelB := hashModelB_not_always_PyHashT

theorem witness_hashReduced :
    PyHashT (hashOverflowObj.hashModelB % hashMod) :=
  hashReduced_PyHashT _

theorem witness_no_hashRuntimeAgreement :
    ¬ ∃ H : PyObject → Int, HashRuntimeAgreement H := no_hashRuntimeAgreement

theorem witness_hashRuntimeAgreementReduced :
    ∃ H : PyObject → Int, HashRuntimeAgreementReduced H :=
  hashRuntimeAgreementReduced_exists

theorem witness_hashBoundaryClaimReduced : HashBoundaryClaimReduced :=
  hashBoundaryClaimReduced_holds

theorem witness_hashReduced_agrees (o : PyObject) :
    (fun x : PyObject => hashScalar (x.hashModelB % hashMod)) o =
      hashScalar (o.hashModelB % hashMod) := rfl

/-! ### Exception class and probe hypotheses -/

theorem witness_allocErrPost_class :
    (⟨.memory, "resize", none, none⟩ : PyErr).cls.isAllocationBucket = true :=
  allocErrPost_class (s := resizeInvocation)
    (t := resizeInvocation.raise ⟨.memory, "resize", none, none⟩)
    (r := .null) (e := ⟨.memory, "resize", none, none⟩) ⟨rfl, rfl, rfl⟩

theorem witness_privateHypotheses : PrivateHypotheses pinnedEnv :=
  { layout := witness_pinnedLayout
    unicode := witness_pinnedUnicodeProbe
    long := witness_pinnedLongProbe
    bytesReady := rfl
    privateLinked := rfl }

theorem witness_privateBytesHyp :
    (bytesResize pinnedEnv).hyp := witness_privateHypotheses.bytesHyp

theorem witness_knownHashHyp :
    (dictSetItemKnownHash pinnedEnv).hyp := witness_privateHypotheses.knownHashHyp

theorem witness_inPlace_offsets :
    CpythonLayout.pinned.unicode.asciiHeaderSize ≤ pinnedUnicodeProbe.asciiOffset ∧
      pinnedUnicodeProbe.unitsOffset = CpythonLayout.pinned.unicode.compactHeaderSize :=
  UnicodeProbe.inPlace_offsets_bounded witness_pinnedUnicodeProbe
    (CpythonLayout.Assumptions.unicode witness_pinnedLayout) (by decide)

/-! ### Combined table -/

def sampleDictProbe : DictTableProbe :=
  { combined := true, kind := 1, log2Size := 3, log2IndexBytes := 3,
    nentries := 2, valuesPresent := false }

theorem witness_sampleDictProbe :
    sampleDictProbe.Consistent CpythonLayout.pinned.dict := by
  unfold DictTableProbe.Consistent
  decide

theorem witness_sampleDictProbe_gate :
    sampleDictProbe.gate.Accepts CpythonLayout.pinned.dict :=
  DictTableProbe.accepts witness_sampleDictProbe

theorem witness_entriesBase_bound :
    32 + 2 ^ sampleDictProbe.log2Size * 8 ≤
      CpythonLayout.pinned.dict.entriesBase sampleDictProbe.log2Size
        sampleDictProbe.log2IndexBytes :=
  DictTableProbe.entriesBase_bound witness_sampleDictProbe
    (CpythonLayout.Assumptions.dict witness_pinnedLayout)

theorem witness_entry_bound :
    CpythonLayout.pinned.dict.entryOffset sampleDictProbe.log2Size
        sampleDictProbe.log2IndexBytes 1 24 + 24 ≤
      CpythonLayout.pinned.dict.entriesBase sampleDictProbe.log2Size
          sampleDictProbe.log2IndexBytes + 2 ^ sampleDictProbe.log2Size * 24 :=
  DictTableProbe.entry_bound witness_sampleDictProbe
    (CpythonLayout.Assumptions.dict witness_pinnedLayout)
    (i := 1) (by decide) 24 (by decide)

/-! ### Boundary record -/

theorem witness_boundary_ids : (externalBoundary.map (fun e => e.id)).Nodup :=
  boundary_ids_distinct

theorem witness_reducedHashContract : Nonempty ReducedHashContract :=
  reducedHashContract_nonempty

theorem witness_externalBoundary_status :
    ∀ e ∈ externalBoundary, BoundaryEntry.StatusContract e :=
  externalBoundary_status_contracts

theorem witness_boundary_status_reconciled :
    externalBoundary.length = 5 ∧
    (externalBoundary.filter (fun e => e.status == .open)).length = 4 ∧
    (externalBoundary.filter (fun e => e.status == .refuted)).length = 1 ∧
    (∀ e ∈ externalBoundary, BoundaryEntry.StatusContract e) ∧
    Nonempty ReducedHashContract ∧
    HashBoundaryClaimReduced :=
  boundary_status_reconciled


/-! ### Axiom census -/

#print axioms witness_keyFree_resize
#print axioms witness_privateBytesPre
#print axioms witness_privateBytesResize_error_safe
#print axioms witness_privateBytesResize_error_forgets
#print axioms witness_bytesResize_ok_safe_keyFree
#print axioms witness_unicodeNew_err_allocErr
#print axioms witness_unicodeNew_err_safe
#print axioms witness_unicodeNew_ok_safe
#print axioms witness_dictNewPresized_err_allocErr
#print axioms witness_knownHash_ok_post
#print axioms witness_knownHash_ok_reference
#print axioms witness_knownHash_admits
#print axioms witness_hashOverflowObj
#print axioms witness_hashModelB_not_bounded
#print axioms witness_hashReduced
#print axioms witness_no_hashRuntimeAgreement
#print axioms witness_allocErrPost_class
#print axioms witness_privateHypotheses
#print axioms witness_privateBytesHyp
#print axioms witness_knownHashHyp
#print axioms witness_inPlace_offsets
#print axioms witness_sampleDictProbe
#print axioms witness_sampleDictProbe_gate
#print axioms witness_entriesBase_bound
#print axioms witness_entry_bound
#print axioms witness_boundary_ids

#print axioms Invocation.keyFree_iff_keyFreeB
#print axioms Heap.keyEqualB_modify_of_ne_both
#print axioms Heap.keysDistinct_modify_of_not_mem_keys
#print axioms Heap.WellFormed.modify_bytes_keyFree
#print axioms bytesCell_modify_wellFormed_keyFree
#print axioms PrivateBytesPre.contract
#print axioms PrivateBytesPre.unshared
#print axioms PrivateBytesPre.keyFree
#print axioms privateBytesResize_error_forgets
#print axioms privateBytesResize_error_safe
#print axioms bytesResize_ok_safe_keyFree
#print axioms privateBytesResize_ok_safe
#print axioms unicodeNew_err_allocErr
#print axioms unicodeNew_err_safe
#print axioms unicodeNew_ok_safe
#print axioms dictNewPresized_err_allocErr
#print axioms dictNewPresized_err_safe
#print axioms knownHash_pre_of_model
#print axioms knownHash_admits_of_model
#print axioms Invocation.dictUpsert_reference_unchanged
#print axioms knownHash_ok_reference_unchanged
#print axioms hashScalar_never_neg_one
#print axioms hashScalar_preserves_PyHashT
#print axioms PyHashT.hashScalar_iff
#print axioms hashOverflowObj_not_PyHashT
#print axioms hashModelB_not_always_PyHashT
#print axioms hashMod_pos
#print axioms hashReduced_PyHashT
#print axioms no_hashRuntimeAgreement
#print axioms hashBoundaryClaim_refuted
#print axioms hashRuntimeAgreementReduced_exists
#print axioms hashBoundaryClaimReduced_holds
#print axioms HashRuntimeAgreementReduced.agrees
#print axioms witness_hashRuntimeAgreementReduced
#print axioms witness_hashBoundaryClaimReduced
#print axioms witness_hashReduced_agrees
#print axioms memory_isAllocationBucket
#print axioms type_not_allocationBucket
#print axioms excClassBoundaryClaim
#print axioms allocErrPost_class
#print axioms allocErrPost_memory_unchanged
#print axioms CpythonLayout.Assumptions.bytes
#print axioms CpythonLayout.Assumptions.unicode
#print axioms CpythonLayout.Assumptions.dict
#print axioms PrivateHypotheses.unicodeHyp
#print axioms PrivateHypotheses.bytesHyp
#print axioms PrivateHypotheses.dictNewHyp
#print axioms PrivateHypotheses.knownHashHyp
#print axioms UnicodeProbe.viaInterpreter_of_not_detected
#print axioms UnicodeProbe.inPlace_offsets_bounded
#print axioms DictTableProbe.accepts
#print axioms PyDictLayout.entry_within_block
#print axioms DictTableProbe.entry_bound
#print axioms DictTableProbe.entriesBase_bound
#print axioms boundary_ids_distinct
#print axioms boundary_has_open_external
#print axioms boundary_hash_refuted
#print axioms class_record_proved
#print axioms externalBoundary_open_entries_named
#print axioms boundary_hash_corrected
#print axioms reducedHashContract_witness
#print axioms ReducedHashContract.toHashRuntimeAgreementReduced
#print axioms externalBoundary_status_contracts
#print axioms boundary_status_reconciled
#print axioms witness_reducedHashContract
#print axioms witness_externalBoundary_status
#print axioms witness_boundary_status_reconciled
#print axioms Heap.keyFree_modify_bytes
#print axioms Invocation.KeyFree.modify_bytes
#print axioms Invocation.keyFree_alloc
#print axioms PrivateBytesPre.of_fresh_alloc
#print axioms PrivateBytesPre.preserve_ok
#print axioms reducedHashContract_nonempty

end Zjson.CPython
