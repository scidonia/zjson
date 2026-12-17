/-
R4b witnesses, the new obligation ledger, and the scaffold axiom census.

The witnesses instantiate the multiplicity-aware release contracts, the
fused-builder cache/stack duplicate ownership model, the payload image bridge,
the last-reference release wall, the allocation-only parser run, and the
source-wall manifest.
-/
import Zjson.MemoryBridge.Register
import Zjson.MemoryBridge.Checks
import Zjson.CPython.MultiplicityChecks
import Zjson.CPython.MultiRelease
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.C3Model
import Zjson.MemoryBridge.ParserFrame
import Zjson.MemoryBridge.BuilderSourceWalls

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

private theorem retainCachedModel_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases h : e.immortal = true
      · simp [h]
      · simp [h, Invocation.acquire]

private theorem heap_live_retainCachedModel {s : Invocation} {o : ObjId}
    (hlive : s.heap.live o = true) :
    (s.retainCachedModel o).heap.live o = true := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      have hfalse : s.heap.live o = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hfalse] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases h : e.immortal = true
      · simp [h]
        exact hlive
      · simp [h]
        change (s.heap.incRef o).live o = true
        rw [Heap.live_incRef]
        exact hlive

/-! ## R4b obligation ledger -/

structure R4bObligation where
  id : String
  area : String
  status : String
  evidence : String
deriving Repr, DecidableEq

def r4bObligations : List R4bObligation :=
  [ ⟨"R4b-C2-1", "refcounts", "proved",
      "MultiRelease.decRefOne_post_multiSafe / bufferReleaseOne_post_multiSafe"⟩
  , ⟨"R4b-C2-2", "dictOwnership", "proved",
      "BuilderMultiplicity.pushStack_multiSafe / pushRoot_multiSafe / remember_multiSafe / releaseOneAll_multiSafe / releaseRange_multiSafe / deinit_multiSafe / dictPair_cleanup_multiSafe"⟩
  , ⟨"R4b-C3-1", "inputBuffer", "proved",
      "C3Model.Mem.ofInvocationPayload / imageOps_admissible / unicodePostOk_realization / bytesPostOk_realization / byteArrayPostOk_realization / getBufferPostOk_realization / releaseBufferPostOk_realization_unique / releaseBufferOnePostOk_realization"⟩
  , ⟨"R4b-PARSER-1", "inputBuffer", "proved",
      "ParserFrame.allocSteps_wf_and_preserves / parserAdmissible_of_allocOnly / allocParser_admissible"⟩
  , ⟨"R4b-WALL-1", "refcounts", "proved",
      "MultiRelease.c3_decRef_not_oneOccurrence / c3_bufferRelease_not_oneOccurrence"⟩
  , ⟨"R4b-WALL-2", "ffiBoundary", "proved",
      "C3Model.releaseOne_erases_cell_wall and BuilderSourceWalls.builderInputWalls (5 anchored rows after the refcount-lane, source-contract, builder-ownership, Unicode/Fused control, key-cache, JsonExt, FusedDom, FusedDomEnd and FusedDomDeinit closures; zigolean_tiny_materialize remains a wall)"⟩
  , ⟨"R4b-WALL-3", "inputBuffer", "external",
      "Zjson.CPython.PyObject has no bytearray or memoryview payload constructor; C3Model uses live-object BufferLength representatives and records the wall"⟩ ]

theorem r4bObligation_ids_distinct :
    (r4bObligations.map (fun o => o.id)).Nodup := by
  decide

/-! ## Concrete witnesses -/

theorem witness_multiRelease_duplicate (E : Env) :
    let s := (sampleInvocation.acquire 1).acquire 1
    s.owned = 1 :: 1 :: sampleInvocation.owned ∧
      Invocation.MultiSafe sampleSingletons s ∧
      (decRefOne E).postOk s [.obj (some 1)] .null [] (s.releaseOne 1) := by
  dsimp only
  refine ⟨rfl, witness_duplicate_singleton_multiSafe.1, ?_⟩
  simp [decRefOne]

theorem witness_builder_cacheStack_duplicate :
    let k : ObjId := 3
    let f0 : FusedRefs := { inv := sampleInvocation, cache := [k], stack := [], root := none }
    let f := (f0.pushStack k).pushStack k
    f0.Valid sampleSingletons ∧ f.Valid sampleSingletons ∧
      3 ≤ f.inv.owned.occurs k ∧
      (releaseOneAll f.inv f.deinitIds).owned.occurs k = 0 ∧
      Invocation.MultiSafe sampleSingletons (releaseOneAll f.inv f.deinitIds) := by
  let k : ObjId := 3
  let f0 : FusedRefs := { inv := sampleInvocation, cache := [k], stack := [], root := none }
  let f := (f0.pushStack k).pushStack k
  change f0.Valid sampleSingletons ∧ f.Valid sampleSingletons ∧
    3 ≤ f.inv.owned.occurs k ∧
    (releaseOneAll f.inv f.deinitIds).owned.occurs k = 0 ∧
    Invocation.MultiSafe sampleSingletons (releaseOneAll f.inv f.deinitIds)
  have hsafe : Invocation.Safe sampleSingletons sampleInvocation := by decide
  have hmulti0 : Invocation.MultiSafe sampleSingletons sampleInvocation := hsafe.toMultiSafe
  have hbound0 : f0.OwnedBound := by
    unfold FusedRefs.OwnedBound
    intro o
    simp [FusedRefs.stackIds, rootOccurs, f0, k, List.occurs] <;> omega
  have hlive0 : f0.inv.heap.live k = true := by decide
  have hv0 : f0.Valid sampleSingletons := ⟨hmulti0, hbound0⟩
  have hpush1 := pushStack_multiSafe (S := sampleSingletons) (f := f0) (k := k) hv0 hlive0
  have hlive1 : (f0.pushStack k).inv.heap.live k = true := by
    change (f0.inv.retainCachedModel k).heap.live k = true
    exact heap_live_retainCachedModel hlive0
  have hpush2 := pushStack_multiSafe (S := sampleSingletons)
    (f := f0.pushStack k) (k := k) hpush1.1 hlive1
  have hocc0 : f0.inv.owned.occurs k = 1 := by decide
  have hoccF : f.inv.owned.occurs k = 3 := by
    change ((f0.pushStack k).pushStack k).inv.owned.occurs k = 3
    rw [hpush2.2, hpush1.2, hocc0]
  have hdeinitIds : f.deinitIds = [k, k, k] := by
    simp [f, f0, FusedRefs.deinitIds, FusedRefs.stackIds, FusedRefs.pushStack]
  have hoccDeinit : f.deinitIds.occurs k = 3 := by
    rw [hdeinitIds]
    simp [List.occurs]
  have herr : ∀ o ∈ f.deinitIds, o ∉ f.inv.errRefs := by
    intro o ho
    have hoK : o = k := by
      rw [hdeinitIds] at ho
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with h | h | h <;> exact h
    subst hoK
    have herrEq : f.inv.errRefs = [6] := by
      simp [Invocation.errRefs, f, f0, FusedRefs.pushStack, retainCachedModel_err,
        sampleInvocation, sampleHeap]
    rw [herrEq]
    decide
  have hde := deinit_multiSafe (S := sampleSingletons) (f := f) hpush2.1 herr
  refine ⟨hv0, hpush2.1, ?_, ?_, hde.1⟩
  · rw [hoccF]
    omega
  · have h := hde.2 k
    rw [h, hoccF, hoccDeinit]

theorem witness_c3_payload_bridge :
    let bytes2 : Bytes := ByteString.literal [0x61, 0x62]
    let s : Invocation :=
      { heap := sampleHeap ++ [(9, { obj := .bytes bytes2, refcnt := 1, immortal := false })]
        owned := [3], borrowed := [], err := none }
    let views : List ObjId := []
    let mNew := Mem.ofInvocationPayload s views
    let mOld := Mem.ofInvocation s
    let p := Ptr.objPtr 9
    ImageInvariant sampleSingletons s views ∧
      (∃ c : Cell, mNew.cells 9 = some c ∧ c.extent = 2) ∧
      (∃ c : Cell, mOld.cells 9 = some c ∧ c.extent = 1) ∧
      (imageOps (fun _ => .bytes)).Admissible ∧
      ((imageOps (fun _ => .bytes)).bytesAsStringAndSize mNew p = some (p, 2) ∧
        (bytesAsStringAndSize pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
          (.int 0) [.num (Ptr.rawRepr p), .num 2] s) ∧
      ((imageOps (fun _ => .memoryView)).getBuffer mNew p =
          .ok ⟨p, 2, Mem.ofInvocationPayload (s.acquire 9) [9]⟩ ∧
        (objectGetBuffer pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
          (.int 0) [.num (Ptr.rawRepr p), .num 2] (s.acquire 9)) := by
  let bytes2 : Bytes := ByteString.literal [0x61, 0x62]
  let e9 : HeapObject := { obj := .bytes bytes2, refcnt := 1, immortal := false }
  let s : Invocation :=
    { heap := sampleHeap ++ [(9, e9)], owned := [3], borrowed := [], err := none }
  let views : List ObjId := []
  let mNew := Mem.ofInvocationPayload s views
  let mOld := Mem.ofInvocation s
  let p := Ptr.objPtr 9
  change ImageInvariant sampleSingletons s views ∧
    (∃ c : Cell, mNew.cells 9 = some c ∧ c.extent = 2) ∧
    (∃ c : Cell, mOld.cells 9 = some c ∧ c.extent = 1) ∧
    (imageOps (fun _ => .bytes)).Admissible ∧
    ((imageOps (fun _ => .bytes)).bytesAsStringAndSize mNew p = some (p, 2) ∧
      (bytesAsStringAndSize pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
        (.int 0) [.num (Ptr.rawRepr p), .num 2] s) ∧
    ((imageOps (fun _ => .memoryView)).getBuffer mNew p =
        .ok ⟨p, 2, Mem.ofInvocationPayload (s.acquire 9) [9]⟩ ∧
      (objectGetBuffer pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
        (.int 0) [.num (Ptr.rawRepr p), .num 2] (s.acquire 9))
  have hlook9 : s.heap.lookup 9 = some e9 := rfl
  have hsafe : Invocation.Safe sampleSingletons s := by decide
  have hmulti : Invocation.MultiSafe sampleSingletons s := hsafe.toMultiSafe
  have hvcorr : ViewCorrespondence s views := by
    intro id
    change ([] : List ObjId).occurs id ≤ _ 
    simp [List.occurs]
  have himg : ImageInvariant sampleSingletons s views := ⟨hmulti, hvcorr⟩
  have hext9 : e9.obj.payloadExtent = 2 := by
    simp [e9, bytes2, PyObject.payloadExtent, ByteString.size_literal]
  have hnewCell : ∃ c : Cell, mNew.cells 9 = some c ∧ c.extent = 2 := by
    let cell : Cell :=
      { gen := 0, extent := e9.obj.payloadExtent, bytes := e9.obj.payloadByte,
        init := e9.obj.payloadInit,
        refs := s.referenceCountMulti 9 - views.occurs 9,
        borrows := views.occurs 9, owner := .cpython }
    have hcellm : mNew.cells 9 = some cell :=
      ofInvocationPayload_cells_some (s := s) (views := views) (id := 9) (e := e9) hlook9
    refine ⟨cell, hcellm, ?_⟩
    simp [cell, hext9]
  have holdCell : ∃ c : Cell, mOld.cells 9 = some c ∧ c.extent = 1 := by
    refine ⟨{ gen := 0, extent := 1, bytes := fun _ => 0, init := fun _ => true,
              refs := s.referenceCount 9,
              borrows := if (9 : ObjId) ∈ s.borrowed then 1 else 0,
              owner := .cpython }, ?_, rfl⟩
    dsimp only [mOld]
    unfold Mem.ofInvocation
    dsimp only
    rw [hlook9]
    rfl
  have hadm : (imageOps (fun _ => .bytes)).Admissible :=
    imageOps_admissible (fun _ => .bytes)
  have hbytesReal := bytesPostOk_realization (S := sampleSingletons) (E := pinnedEnv)
    (s := s) (views := views) (id := 9) (e := e9) (bt := bytes2)
    (fun _ => .bytes) himg hlook9 rfl rfl
  dsimp only at hbytesReal
  have hsize : bytes2.size = 2 := by
    change (ByteString.literal [0x61, 0x62]).size = 2
    simp [ByteString.size_literal]
  have hbytesInst : (imageOps (fun _ => .bytes)).bytesAsStringAndSize mNew p = some (p, 2) ∧
      (bytesAsStringAndSize pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
        (.int 0) [.num (Ptr.rawRepr p), .num 2] s := by
    refine ⟨?_, ?_⟩
    · simpa [mNew, p, hsize] using hbytesReal.1
    · simpa [p, hsize] using hbytesReal.2.2
  have hnotown9 : (9 : ObjId) ∉ s.owned := by simp [s]
  have hbufReal := getBufferPostOk_realization (S := sampleSingletons) (E := pinnedEnv)
    (s := s) (views := views) (id := 9) (e := e9)
    (fun _ => .memoryView) himg hlook9 rfl hnotown9
  dsimp only at hbufReal
  obtain ⟨acq, hget, hptr, hlen, hafter, himg2, hpostBuf⟩ := hbufReal
  have hacq : acq = ⟨p, 2, Mem.ofInvocationPayload (s.acquire 9) [9]⟩ := by
    cases acq with
    | mk ptr len after =>
      dsimp only at hptr hlen hafter
      rw [BufferAcquire.mk.injEq]
      refine ⟨hptr, ?_, ?_⟩
      · rw [hlen, hext9]
        simp
      · simpa [views] using hafter
  have hbufInst : (imageOps (fun _ => .memoryView)).getBuffer mNew p =
        .ok ⟨p, 2, Mem.ofInvocationPayload (s.acquire 9) [9]⟩ ∧
      (objectGetBuffer pinnedEnv).postOk s [.obj (some 9), .num 0, .num 0]
        (.int 0) [.num (Ptr.rawRepr p), .num 2] (s.acquire 9) := by
    refine ⟨?_, ?_⟩
    · rw [← hacq]
      exact hget
    · simpa [p, hext9] using hpostBuf
  exact ⟨himg, hnewCell, holdCell, hadm, hbytesInst, hbufInst⟩

theorem witness_c3_release_wall (E : Env) :
    (∃ (s : Invocation) (id : ObjId) (e : HeapObject) (views : List ObjId),
      s.heap.lookup id = some e ∧ e.refcnt = 1 ∧ e.immortal = false ∧
        s.owned = [id] ∧ views = [id] ∧
        (Mem.ofInvocationPayload (s.releaseOne id) views).cells id = none ∧
        ∃ m' : Mem,
          sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) = some m' ∧
            ∃ c : Cell, m'.cells id = some c) ∧
      (∃ s : Invocation, ∃ k : ObjId, k ∉ s.errRefs ∧
        ¬ (bufferRelease E).postOk s [.num 0] .null [] (s.releaseOne k)) := by
  exact ⟨releaseOne_erases_cell_wall, c3_bufferRelease_not_oneOccurrence E⟩

theorem witness_parser_alloc :
    ParserAdmissible allocParser ∧
      (let span : Span := { ptr := witnessInputPtr, len := 4 }
       let m' := (allocParser witnessMem span).2
       (∀ c : Cell, witnessMem.cells 0 = some c → m'.cells 0 = some c) ∧
         m'.cells witnessMem.nextId ≠ none ∧ m' ≠ witnessMem ∧
         AllocOnlyRun allocParser) := by
  let span : Span := { ptr := witnessInputPtr, len := 4 }
  let m' : Mem := (allocParser witnessMem span).2
  change ParserAdmissible allocParser ∧
    ((∀ c : Cell, witnessMem.cells 0 = some c → m'.cells 0 = some c) ∧
      m'.cells witnessMem.nextId ≠ none ∧ m' ≠ witnessMem ∧
      AllocOnlyRun allocParser)
  refine ⟨allocParser_admissible, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hc' : c = witnessInputCell := by
      simpa [witnessMem] using hc.symm
    subst hc'
    simp [m', allocParser, witnessMem, Mem.alloc, witnessInputCell]
  · simp [m', allocParser, witnessMem, Mem.alloc]
  · intro hEq
    have hlive : m'.cells witnessMem.nextId ≠ none := by
      simp [m', allocParser, witnessMem, Mem.alloc]
    rw [hEq] at hlive
    have hnone : witnessMem.cells witnessMem.nextId = none := by
      simp [witnessMem]
    exact hlive hnone
  · intro m sp res m' hwf hrun
    simp only [allocParser, Prod.mk.injEq] at hrun
    obtain ⟨_, hm⟩ := hrun
    subst hm
    exact ⟨[(1, .cpython)], rfl⟩

theorem witness_source_walls :
    0 < builderInputWalls.length ∧ builderInputWalls.length = 5 := by
  refine ⟨?_, builderInputWalls_count⟩
  rw [builderInputWalls_count]
  decide

/-! ### Axiom census -/

#print axioms List.removeFirstOwned_eq_removeId_of_occurs_le_one
#print axioms decRefOne
#print axioms bufferReleaseOne
#print axioms decRefOne_post_multiSafe
#print axioms bufferReleaseOne_post_multiSafe
#print axioms decRefOne_eq_decRef_of_nodup
#print axioms c3_decRef_not_oneOccurrence
#print axioms c3_bufferRelease_not_oneOccurrence

#print axioms Invocation.retainCachedModel
#print axioms retainCachedModel_multiSafe
#print axioms FusedRefs
#print axioms FusedRefs.stackIds
#print axioms FusedRefs.deinitIds
#print axioms rootOccurs
#print axioms FusedRefs.OwnedBound
#print axioms FusedRefs.Valid
#print axioms FusedRefs.pushStack
#print axioms FusedRefs.pushRoot
#print axioms FusedRefs.remember
#print axioms pushStack_multiSafe
#print axioms pushRoot_multiSafe
#print axioms remember_multiSafe
#print axioms pushStack_of_cached_duplicate
#print axioms releaseOneAll
#print axioms releaseOneAll_multiSafe
#print axioms releaseRange_multiSafe
#print axioms deinit_multiSafe
#print axioms dictPair_cleanup_multiSafe

#print axioms utf8CodePointBytes
#print axioms PyStr.utf8ByteList
#print axioms PyStr.utf8ByteList_length
#print axioms PyObject.payloadExtent
#print axioms PyObject.payloadByte
#print axioms PyObject.payloadInit
#print axioms Mem.ofInvocationPayload
#print axioms ofInvocationPayload_WF
#print axioms ofInvocationPayload_cells_some
#print axioms ofInvocationPayload_refs_matches_ofInvocation_of_nodup
#print axioms Ptr.objPtr
#print axioms Ptr.rawRepr
#print axioms ViewCorrespondence
#print axioms ImageInvariant
#print axioms payload_bytes_extent
#print axioms payload_bytes_init
#print axioms payload_bytes_byte
#print axioms payload_str_extent
#print axioms payload_str_init
#print axioms payload_str_byte
#print axioms payload_BufferLength
#print axioms imageOps
#print axioms imageOps_admissible
#print axioms unicodePostOk_realization
#print axioms bytesPostOk_realization
#print axioms byteArrayPostOk_realization
#print axioms getBufferPostOk_realization
#print axioms releaseBufferPostOk_realization_unique
#print axioms releaseBufferOnePostOk_realization
#print axioms releaseOne_erases_cell_wall

#print axioms allocSteps
#print axioms allocSteps_wf_and_preserves
#print axioms AllocOnlyRun
#print axioms parserAdmissible_of_allocOnly
#print axioms allocParser
#print axioms allocParser_admissible

#print axioms BuilderSourceWall
#print axioms builderInputWalls
#print axioms builderInputWalls_nonempty
#print axioms builderInputWalls_count

#print axioms R4bObligation
#print axioms r4bObligations
#print axioms r4bObligation_ids_distinct
#print axioms witness_multiRelease_duplicate
#print axioms witness_builder_cacheStack_duplicate
#print axioms witness_c3_payload_bridge
#print axioms witness_c3_release_wall
#print axioms witness_parser_alloc
#print axioms witness_source_walls

end Zjson.MemoryBridge
