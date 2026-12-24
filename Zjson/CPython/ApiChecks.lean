/-
Closed instances of the per-call contracts: the pinned layout/probe
environment, the witness heaps and invocations, the eight closed post
witnesses with their consequence theorems, the refutability witnesses for the
layout and private-linkage hypotheses, and the axiom census.
-/
import Zjson.CPython.Api
import Zjson.CPython.Checks

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Pinned environment and concrete states -/

@[reducible] def pinnedEnv : Env :=
  { layout := CpythonLayout.pinned
    unicodeProbe := pinnedUnicodeProbe
    unicodeOk := witness_pinnedUnicodeProbe
    longProbe := pinnedLongProbe
    longOk := witness_pinnedLongProbe
    bytesResizeReady := true
    privateLinked := true }

@[reducible] def apiHeap : Heap := sampleHeap
@[reducible] def apiInvocation : Invocation := sampleInvocation

theorem witness_apiHeap : Heap.WellFormed sampleSingletons apiHeap := by decide
theorem witness_apiInvocation :
    Invocation.WellFormed sampleSingletons apiInvocation := by decide
theorem witness_apiInvocation_safe :
    Invocation.Safe sampleSingletons apiInvocation := by decide

def bytesAbcd : Bytes := ByteString.literal [0x61, 0x62, 0x63, 0x64]

@[reducible] def resizeHeap : Heap :=
  sampleHeap ++ [(9, { obj := .bytes bytesAbcd, refcnt := 1, immortal := false })]

@[reducible] def resizeInvocation : Invocation :=
  { heap := resizeHeap, owned := [9], borrowed := [], err := none }

theorem witness_resizeHeap : Heap.WellFormed sampleSingletons resizeHeap := by decide
theorem witness_resizeInvocation :
    Invocation.WellFormed sampleSingletons resizeInvocation := by decide
theorem witness_resizeInvocation_safe :
    Invocation.Safe sampleSingletons resizeInvocation := by decide

@[reducible] def fetchHeap : Heap :=
  sampleHeap.map (fun p => if p.1 = 6 then (p.1, { p.2 with refcnt := 3 }) else p)

@[reducible] def fetchInvocation : Invocation :=
  { heap := fetchHeap, owned := [3], borrowed := [4],
    err := some { cls := .value, message := "e", value := some 6, traceback := none } }

theorem witness_fetchHeap : Heap.WellFormed sampleSingletons fetchHeap := by decide
theorem witness_fetchInvocation :
    Invocation.WellFormed sampleSingletons fetchInvocation := by decide
theorem witness_fetchInvocation_safe :
    Invocation.Safe sampleSingletons fetchInvocation := by decide

@[reducible] def restoreHeap : Heap :=
  sampleHeap.map (fun p => if p.1 = 4 then (p.1, { p.2 with refcnt := 2 }) else p)

@[reducible] def restoreInvocation : Invocation :=
  { heap := restoreHeap, owned := [3, 4], borrowed := [], err := none }

theorem witness_restoreHeap : Heap.WellFormed sampleSingletons restoreHeap := by decide
theorem witness_restoreInvocation :
    Invocation.WellFormed sampleSingletons restoreInvocation := by decide
theorem witness_restoreInvocation_safe :
    Invocation.Safe sampleSingletons restoreInvocation := by decide

@[reducible] def denotHeap : Heap :=
  sampleHeap ++ [(10, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false })]

@[reducible] def denotInvocation : Invocation :=
  { heap := denotHeap, owned := [3], borrowed := [], err := none }

theorem witness_denotHeap : Heap.WellFormed sampleSingletons denotHeap := by decide
theorem witness_denotInvocation :
    Invocation.WellFormed sampleSingletons denotInvocation := by decide
theorem witness_denotInvocation_safe :
    Invocation.Safe sampleSingletons denotInvocation := by decide

/-! ### Closed post witnesses -/

theorem witness_listNew_post :
    (listNew pinnedEnv).Admits apiInvocation [.num 0] ∧
    (listNew pinnedEnv).postOk apiInvocation [.num 0] (.newRef 9) []
      (apiInvocation.alloc 9 (.list [])) := by
  refine ⟨⟨by unfold listNew; decide, by unfold listNew; decide⟩, ?_⟩
  exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩

theorem witness_listNew_safe :
    Invocation.Safe sampleSingletons (apiInvocation.alloc 9 (.list [])) :=
  allocPost_safe (S := sampleSingletons) (s := apiInvocation)
    (t := apiInvocation.alloc 9 (.list [])) (k := .list []) (r := .newRef 9)
    witness_apiInvocation_safe witness_listNew_post.2.1
    (by decide) rfl rfl (by decide) (by decide) (by decide)

theorem witness_decRef_post :
    (decRef pinnedEnv).Admits apiInvocation [.obj (some 3)] ∧
    (decRef pinnedEnv).postOk apiInvocation [.obj (some 3)] .null []
      (apiInvocation.release 3) := by
  refine ⟨⟨by unfold decRef; trivial, by unfold decRef; decide⟩, rfl, rfl⟩

theorem witness_decRef_safe :
    Invocation.Safe sampleSingletons (apiInvocation.release 3) :=
  decRef_contract_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation) (t := apiInvocation.release 3) (o := 3)
    (a := [.obj (some 3)]) (r := .null) (out := []) witness_apiInvocation_safe
    (by unfold decRef; decide) ⟨rfl, rfl⟩

theorem witness_listAppend_post :
    (listAppend pinnedEnv).Admits apiInvocation [.obj (some 3), .obj (some 8)] ∧
    (listAppend pinnedEnv).postOk apiInvocation [.obj (some 3), .obj (some 8)] (.int 0) []
      (apiInvocation.appendItem 3 8) := by
  refine ⟨⟨by unfold listAppend; decide, ?_⟩, rfl, rfl⟩
  exact ⟨[1, 7], ⟨⟨.list [1, 7], 1, false⟩, rfl, rfl⟩, by decide⟩

theorem witness_listAppend_safe :
    Invocation.Safe sampleSingletons (apiInvocation.appendItem 3 8) :=
  listAppend_contract_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation) (t := apiInvocation.appendItem 3 8) (l := 3) (item := 8)
    (a := [.obj (some 3), .obj (some 8)]) (r := .int 0) (out := []) witness_apiInvocation_safe
    witness_listAppend_post.1.2 ⟨rfl, rfl⟩

theorem witness_dictSetItem_insert_post :
    (dictSetItem pinnedEnv).Admits apiInvocation
      [.obj (some 7), .obj (some 8), .obj (some 6)] ∧
    (dictSetItem pinnedEnv).postOk apiInvocation
      [.obj (some 7), .obj (some 8), .obj (some 6)] (.int 0) []
      (apiInvocation.dictInsert 7 8 6) := by
  refine ⟨⟨by unfold dictSetItem; decide, ?_⟩, rfl, rfl⟩
  exact ⟨[(4, 6), (5, 6)],
    ⟨⟨.dict [(4, 6), (5, 6)], 1, false⟩, rfl, rfl⟩, by decide, by decide⟩

theorem witness_dictSetItem_insert_safe :
    Invocation.Safe sampleSingletons (apiInvocation.dictInsert 7 8 6) :=
  dictSetItem_insert_contract_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation) (t := apiInvocation.dictInsert 7 8 6)
    (d := 7) (k := 8) (v := 6) (es := [(4, 6), (5, 6)])
    (es' := [(4, 6), (5, 6), (8, 6)])
    (c := ⟨.dict [(4, 6), (5, 6)], 1, false⟩)
    (a := [.obj (some 7), .obj (some 8), .obj (some 6)]) (r := .int 0) (out := [])
    witness_apiInvocation_safe rfl rfl (by decide)
    witness_dictSetItem_insert_post.1.2 (by decide) ⟨rfl, rfl⟩

theorem witness_setString_raiseLive :
    RaiseRefsLive apiInvocation
      (apiInvocation.raise ⟨.value, "PyErr_SetString", some 4, none⟩) := by
  intro e he o ho
  have hsome : (some (⟨.value, "PyErr_SetString", some 4, none⟩ : PyErr)) = some e := by
    have := congrArg Invocation.err he
    simpa [Invocation.raise] using this
  injection hsome with hee
  subst hee
  simp at ho
  subst o
  decide

theorem witness_setString_post :
    (errSetString pinnedEnv).Admits apiInvocation [.obj (some 4), .num 0] ∧
    (errSetString pinnedEnv).postOk apiInvocation [.obj (some 4), .num 0] .null []
      (apiInvocation.raise ⟨.value, "PyErr_SetString", some 4, none⟩) := by
  refine ⟨⟨by unfold errSetString; trivial, by unfold errSetString; decide⟩, ?_⟩
  exact ⟨.value, rfl, rfl, rfl⟩

theorem witness_setString_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.raise ⟨.value, "PyErr_SetString", some 4, none⟩) :=
  setString_contract_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := apiInvocation)
    (t := apiInvocation.raise ⟨.value, "PyErr_SetString", some 4, none⟩)
    (a := [.obj (some 4), .num 0]) (tv := 4) (m := 0) (r := .null) (out := [])
    witness_apiInvocation_safe witness_setString_raiseLive witness_setString_post.2

theorem witness_bytesResize_error_post :
    (bytesResize pinnedEnv).Admits resizeInvocation [.obj (some 9), .num 16] ∧
    (bytesResize pinnedEnv).postErr resizeInvocation [.obj (some 9), .num 16]
      (.int (-1)) [.obj none] ⟨.memory, "resize", none, none⟩
      ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩) := by
  refine ⟨⟨by unfold bytesResize; decide, ?_⟩, ?_⟩
  · exact ⟨bytesAbcd, ⟨.bytes bytesAbcd, 1, false⟩,
      ⟨⟨.bytes bytesAbcd, 1, false⟩, rfl, rfl⟩, rfl, by decide, by decide, by decide⟩
  · unfold bytesResize
    exact ⟨rfl, rfl, rfl⟩

theorem witness_bytesResize_error_owned :
    (9 : ObjId) ∉ ((resizeInvocation.resizeDiscard 9).raise
      ⟨.memory, "resize", none, none⟩).owned :=
  bytesResize_error_owned (E := pinnedEnv) (s := resizeInvocation)
    (a := [.obj (some 9), .num 16]) (r := .int (-1)) (out := [.obj none])
    (o := 9) (n := 16) (e := ⟨.memory, "resize", none, none⟩)
    witness_bytesResize_error_post.2

theorem witness_bytesResize_error_dead :
    ((resizeInvocation.resizeDiscard 9).raise ⟨.memory, "resize", none, none⟩).heap.live 9
      = false :=
  bytesResize_error_dead (E := pinnedEnv) (s := resizeInvocation)
    (a := [.obj (some 9), .num 16]) (r := .int (-1)) (out := [.obj none])
    (o := 9) (n := 16) (e := ⟨.memory, "resize", none, none⟩)
    witness_bytesResize_error_post.2

theorem witness_objectHash_post :
    (objectHash pinnedEnv).Admits apiInvocation [.obj (some 4)] ∧
    (objectHash pinnedEnv).postOk apiInvocation [.obj (some 4)] (.int 97) [] apiInvocation := by
  refine ⟨⟨by unfold objectHash; trivial, ?_⟩, rfl, rfl⟩
  change (apiInvocation.heap.live 4 = true ∧ HashModeled (apiInvocation.heap.lookup 4))
  refine ⟨by decide, ?_⟩
  change (ObjKind.str = ObjKind.str ∨ ObjKind.str = ObjKind.bytes ∨
    ObjKind.str = ObjKind.int)
  decide

theorem witness_objectHash_value :
    (.int 97 : ApiResult) =
      .int (hashScalar (((apiInvocation.heap.lookup 4).map
        (fun c => c.obj.hashModelB)).getD 0)) :=
  hash_contract_value (E := pinnedEnv) (s := apiInvocation) (t := apiInvocation)
    (a := [.obj (some 4)]) (r := .int 97) (out := []) (o := 4)
    rfl witness_objectHash_post.2

theorem witness_unicodeNew_post :
    (unicodeNew pinnedEnv).Admits apiInvocation [.num 3, .num 0x7F] ∧
    (unicodeNew pinnedEnv).postOk apiInvocation [.num 3, .num 0x7F] (.newRef 9) []
      (apiInvocation.alloc 9 (.str ⟨.ascii, [0x41, 0x42, 0x43]⟩)) := by
  refine ⟨⟨by unfold unicodeNew; decide, by unfold unicodeNew; decide⟩, ?_⟩
  refine ⟨9, [0x41, 0x42, 0x43], rfl, ?_, rfl, rfl, rfl⟩
  intro c hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem witness_unicodeNew_str_wellFormed :
    (PyStr.mk (StrKind.ofMaxChar (0x7F : Nat)) [0x41, 0x42, 0x43]).wellFormed := by
  refine unicodeNew_str_wellFormed (m := 0x7F) (cps := [0x41, 0x42, 0x43])
    (by decide) ?_
  intro c hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem witness_unicodeNew_safe :
    Invocation.Safe sampleSingletons
      (apiInvocation.alloc 9 (.str ⟨.ascii, [0x41, 0x42, 0x43]⟩)) :=
  allocPost_safe (S := sampleSingletons) (s := apiInvocation)
    (t := apiInvocation.alloc 9 (.str ⟨.ascii, [0x41, 0x42, 0x43]⟩))
    (k := .str ⟨.ascii, [0x41, 0x42, 0x43]⟩) (r := .newRef 9)
    witness_apiInvocation_safe
    ⟨9, rfl, by decide, by decide, by decide, rfl⟩
    witness_unicodeNew_str_wellFormed rfl rfl (by decide) (by decide) (by decide)

theorem witness_safe_of_owned_subset :
    Invocation.Safe sampleSingletons { apiInvocation with owned := [3] } :=
  Invocation.safe_of_owned_subset (s := apiInvocation) (l := [3])
    witness_apiInvocation_safe (by decide) (by intro o ho; simpa using ho)

theorem witness_restore_post :
    (errRestore pinnedEnv).postOk restoreInvocation
      [.obj (some 4), .obj (some 4), .obj none] .null []
      (restoreInvocation.restoreFetched (some 4) ⟨.value, "x", some 4, none⟩) := by
  exact ⟨.value, "x", rfl⟩

theorem witness_restore_safe :
    Invocation.Safe sampleSingletons
      (restoreInvocation.restoreFetched (some 4) ⟨.value, "x", some 4, none⟩) :=
  restore_contract_safe (S := sampleSingletons) (E := pinnedEnv) (s := restoreInvocation)
    (t := restoreInvocation.restoreFetched (some 4) ⟨.value, "x", some 4, none⟩)
    (r := .null) (out := [])
    witness_restoreInvocation_safe
    (hpre := by
      unfold errRestore
      refine ⟨?_, ?_, ?_⟩
      · intro o ho
        rw [Option.some.injEq] at ho
        subst ho
        decide
      · intro o ho
        rw [Option.some.injEq] at ho
        subst ho
        decide
      · intro o ho
        simp at ho) witness_restore_post
    (hlive := by
      intro ty e he o ho
      have hee : e = ⟨.value, "x", some 4, none⟩ := by
        have hsome : (some (⟨.value, "x", some 4, none⟩ : PyErr)) = some e := by
          have := congrArg Invocation.err he
          simpa [Invocation.restoreFetched] using this
        exact (Option.some.inj hsome).symm
      subst hee
      have ho' : o = 4 := by
        simpa only [Option.toList_some, Option.toList_none, List.nil_append,
          List.append_nil, List.mem_singleton] using ho
      rw [ho']
      decide)

theorem witness_dictSetItem_replace_denot_post :
    (dictSetItem pinnedEnv).Admits denotInvocation
      [.obj (some 7), .obj (some 10), .obj (some 6)] ∧
    (dictSetItem pinnedEnv).postOk denotInvocation
      [.obj (some 7), .obj (some 10), .obj (some 6)] (.int 0) []
      (denotInvocation.dictReplace 7 4 6) := by
  refine ⟨⟨by unfold dictSetItem; decide, ?_⟩, rfl, rfl⟩
  exact ⟨[(4, 6), (5, 6)],
    ⟨⟨.dict [(4, 6), (5, 6)], 1, false⟩, rfl, rfl⟩, by decide, by decide⟩

theorem witness_dictSetItem_replace_denot_safe :
    Invocation.Safe sampleSingletons (denotInvocation.dictReplace 7 4 6) :=
  dictSetItem_replace_denot_contract_safe (S := sampleSingletons) (E := pinnedEnv)
    (s := denotInvocation) (t := denotInvocation.dictReplace 7 4 6)
    (d := 7) (k := 10) (v := 6) (old := 4) (oldVal := 6)
    (es := [(4, 6), (5, 6)])
    (es' := [(4, 6), (5, 6)])
    (c := ⟨.dict [(4, 6), (5, 6)], 1, false⟩)
    (a := [.obj (some 7), .obj (some 10), .obj (some 6)])
    (r := .int 0) (out := [])
    witness_denotInvocation_safe rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)
    witness_dictSetItem_replace_denot_post.1.2 ⟨rfl, rfl⟩

/-! ### Refutability witnesses -/

@[reducible] def perturbedUnicodeLayout : CpythonLayout :=
  { CpythonLayout.pinned with
    unicode := { CpythonLayout.pinned.unicode with asciiDataOffset := 41 } }

theorem witness_perturbedUnicodeLayout :
    ¬ perturbedUnicodeLayout.unicode.Assumptions := by decide

@[reducible] def perturbedBytes : PyBytesAssumptions :=
  { CpythonLayout.pinned.bytes with resizeDestroysOnFailure := false }

theorem witness_perturbedBytes : ¬ perturbedBytes.Holds := by decide

@[reducible] def looseProbe : UnicodeProbe :=
  { asciiDetected := true, asciiOffset := 41, unitsDetected := true, unitsOffset := 56 }

theorem witness_looseProbe :
    ¬ looseProbe.Consistent CpythonLayout.pinned.unicode := by decide

theorem witness_private_hyp_false :
    ¬ (dictNewPresized { pinnedEnv with privateLinked := false }).hyp := by
  unfold dictNewPresized
  decide

/-! ### Observations -/

#eval usedSymbols.length
#eval (contracts pinnedEnv).length
#eval (contractNames pinnedEnv).length
#eval usedSurface.length

/-! ### Axiom census -/

#print axioms Arg
#print axioms Args
#print axioms ApiResult
#print axioms Env
#print axioms Contract
#print axioms Contract.Admits
#print axioms Invocation.alloc
#print axioms AllocPost
#print axioms Heap.lookup_append_of_some
#print axioms Heap.lookup_append_of_none
#print axioms Heap.lookup_eq_none_of_not_mem_objects
#print axioms Heap.objects_append
#print axioms Heap.edgeCount_append_of_children_nil
#print axioms Invocation.alloc_owned
#print axioms Invocation.alloc_live_self
#print axioms Invocation.alloc_live_of_ne
#print axioms Heap.keyEqualB_append_of_ne
#print axioms alloc_wellFormed
#print axioms alloc_safe
#print axioms allocPost_safe
#print axioms PyLong.digitsOf
#print axioms PyLong.digitValue
#print axioms PyLong.toInt
#print axioms PyLong.ofNat
#print axioms PyLong.ofInt
#print axioms PyStr.codePointWidth
#print axioms PyStr.utf8Length
#print axioms PyObject.hashModelB
#print axioms hashScalar
#print axioms HashModeled
#print axioms CellIs
#print axioms TupleOfBytes
#print axioms BufferLength
#print axioms Heap.incRefAll
#print axioms Invocation.allocWithChildren
#print axioms Invocation.fetch
#print axioms Invocation.restoreFetched
#print axioms Invocation.resizeDiscard
#print axioms Heap.findKeyEqualB
#print axioms Invocation.dictUpsert
#print axioms DictSetPost
#print axioms ExternalOwned
#print axioms RunsPythonOk
#print axioms RunsPythonErr
#print axioms RaiseRefsLive
#print axioms ErrorRefsCounted
#print axioms argParseTupleFormat
#print axioms unicodeNew
#print axioms dictNewPresized
#print axioms dictSetItemKnownHash
#print axioms objectHash
#print axioms unicodeFromStringAndSize
#print axioms listNew
#print axioms dictNew
#print axioms longFromLongLong
#print axioms longFromUnsigned
#print axioms longFromString
#print axioms floatFromDouble
#print axioms stringToDouble
#print axioms errOccurred
#print axioms errClear
#print axioms incRef
#print axioms decRef
#print axioms argParseTuple
#print axioms bytesAsString
#print axioms bytesAsString_post_exact
#print axioms bytesAsStringAndSize
#print axioms bytesAsStringAndSize_post_exact
#print axioms bytesSize
#print axioms byteArrayAsString
#print axioms byteArraySize
#print axioms unicodeAsUTF8AndSize
#print axioms unicodeAsUTF8AndSize_post_exact
#print axioms objectGetBuffer
#print axioms bufferRelease
#print axioms typeIsSubtype
#print axioms errExceptionMatches
#print axioms bytesFromStringAndSize
#print axioms bytesResize
#print axioms listAppend
#print axioms dictSetItem
#print axioms unicodeDecodeUTF8
#print axioms errNewException
#print axioms errSetString
#print axioms errNoMemory
#print axioms errFormat
#print axioms tupleSize
#print axioms tupleGetItem
#print axioms objectStr
#print axioms longAsLongLongAndOverflow
#print axioms dictNext
#print axioms dictCopy
#print axioms moduleCreate2
#print axioms moduleAddObjectRef
#print axioms callableCheck
#print axioms capsuleImport
#print axioms importImportModule
#print axioms typeGetDict
#print axioms dictGetItemString
#print axioms objectGetAttr
#print axioms objectGetAttrString
#print axioms objectCallMethod
#print axioms objectVectorcall
#print axioms argParseTupleAndKeywords
#print axioms errFetch
#print axioms errRestore
#print axioms contracts
#print axioms contractNameList
#print axioms contractShapeList
#print axioms contractNames
#print axioms contracts_map_names
#print axioms contracts_map_shapes
#print axioms restoreHeap
#print axioms restoreInvocation
#print axioms witness_restoreHeap
#print axioms witness_restoreInvocation
#print axioms witness_restoreInvocation_safe
#print axioms witness_denotHeap
#print axioms witness_denotInvocation
#print axioms witness_denotInvocation_safe
#print axioms witness_dictSetItem_replace_denot_post
#print axioms witness_dictSetItem_replace_denot_safe
#print axioms witness_safe_of_owned_subset
#print axioms witness_restore_post
#print axioms witness_restore_safe
#print axioms List.replaceKey_eq_none_not_mem
#print axioms Heap.findKeyEqualB_eq_none
#print axioms Heap.keyEqualB_comm
#print axioms Heap.keysDistinct_append_singleton
#print axioms dictInsert_facts
#print axioms dictSetItem_replace_denot_contract_safe
#print axioms denotHeap
#print axioms denotInvocation
#print axioms Invocation.safe_of_owned_subset
#print axioms restore_contract_safe
#print axioms contractNames_eq_usedSymbols
#print axioms contracts_length
#print axioms contracts_cover_surface
#print axioms contracts_surface_shapes
#print axioms contracts_shapes_wellFormed
#print axioms unicodeNew_hyp
#print axioms bytesResize_hyp
#print axioms dictPresized_hyp
#print axioms knownHash_hyp
#print axioms asUTF8_hyp
#print axioms incRef_contract_safe
#print axioms decRef_contract_safe
#print axioms listAppend_contract_safe
#print axioms dictSetItem_insert_contract_safe
#print axioms dictSetItem_replace_contract_safe
#print axioms knownHashSetItem_contract_safe
#print axioms setString_contract_safe
#print axioms clearErr_contract_safe
#print axioms noMemory_contract_safe
#print axioms bytesResize_error_owned
#print axioms bytesResize_error_dead
#print axioms bytesResize_ok_owned
#print axioms getBuffer_contract_safe
#print axioms bufferRelease_contract_safe
#print axioms buffer_roundtrip_owned
#print axioms Invocation.referenceCount_le_of_owned_subset
#print axioms fetch_errRefs
#print axioms fetch_contract_safe
#print axioms fetch_restore_roundtrip
#print axioms asUTF8_readMode
#print axioms PyObject.hashModelB_of_keyEqual
#print axioms hash_contract_value
#print axioms PyObject.keyEqualB_comm
#print axioms unicodeNew_str_wellFormed
#print axioms PyLong.digitsOf_lt
#print axioms PyLong.digitsOf_ne_nil
#print axioms PyLong.digitsOf_getLast
#print axioms PyLong.ofNat_wellFormed
#print axioms PyLong.ofInt_wellFormed
#print axioms longFromLongLong_wellFormed
#print axioms longFromUnsigned_wellFormed
#print axioms pinnedEnv
#print axioms apiHeap
#print axioms apiInvocation
#print axioms witness_apiHeap
#print axioms witness_apiInvocation
#print axioms witness_apiInvocation_safe
#print axioms bytesAbcd
#print axioms resizeHeap
#print axioms resizeInvocation
#print axioms witness_resizeHeap
#print axioms witness_resizeInvocation
#print axioms witness_resizeInvocation_safe
#print axioms fetchHeap
#print axioms fetchInvocation
#print axioms witness_fetchHeap
#print axioms witness_fetchInvocation
#print axioms witness_fetchInvocation_safe
#print axioms witness_listNew_post
#print axioms witness_listNew_safe
#print axioms witness_decRef_post
#print axioms witness_decRef_safe
#print axioms witness_listAppend_post
#print axioms witness_listAppend_safe
#print axioms witness_dictSetItem_insert_post
#print axioms witness_dictSetItem_insert_safe
#print axioms witness_setString_raiseLive
#print axioms witness_setString_post
#print axioms witness_setString_safe
#print axioms witness_bytesResize_error_post
#print axioms witness_bytesResize_error_owned
#print axioms witness_bytesResize_error_dead
#print axioms witness_objectHash_post
#print axioms witness_objectHash_value
#print axioms witness_unicodeNew_post
#print axioms witness_unicodeNew_str_wellFormed
#print axioms witness_unicodeNew_safe
#print axioms perturbedUnicodeLayout
#print axioms witness_perturbedUnicodeLayout
#print axioms perturbedBytes
#print axioms witness_perturbedBytes
#print axioms looseProbe
#print axioms witness_looseProbe
#print axioms witness_private_hyp_false


end Zjson.CPython
