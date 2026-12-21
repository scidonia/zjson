/-
R4b witnesses, the new obligation ledger, and the scaffold axiom census.

The witnesses instantiate the multiplicity-aware release contracts, the
fused-builder cache/stack duplicate ownership model, the payload image bridge,
the residual raw/C3 walls, the allocation-only parser run, and the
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
      "C3Model.Mem.ofInvocationPayload / Mem.ofInvocationBuffers / ofInvocationBuffers_WF / imageOps / imageOpsWith / imageOps_admissible / imageOpsWith_admissible / unicodePostOk_realization / bytesPostOk_realization / byteArrayPostOk_realization / getBufferPostOk_realization (descriptor-aware Ptr.bufferPtr with Ptr.rawRepr acq.ptr = d.ptr and acquireBuffer state) / getBufferPostErr_realization / releaseBufferPostOk_realization_oneView / releaseBufferOnePostOk_realization (ImageInvariant includes ExportSurvival; release preserves the view cell)"⟩
  , ⟨"R4b-PARSER-1", "inputBuffer", "proved",
      "ParserFrame.allocSteps_wf_and_preserves / parserAdmissible_of_allocOnly / allocParser_admissible"⟩
  , ⟨"R4b-WALL-1", "refcounts", "external",
      "MultiRelease.c3_decRef_not_oneOccurrence / bufferRelease_token_oneOccurrence (one-occurrence discharge under token release; unique-token active-record removal is closed by BufferTokenProvenance under the unique-token contract precondition)"⟩
  , ⟨"R4b-WALL-2", "ffiBoundary", "proved",
      "C3Model.releaseOne_erases_cell_wall and BuilderSourceWalls.builderInputWalls (0 anchored rows after the refcount-lane, source-contract, builder-ownership, Unicode/Fused control, key-cache, JsonExt, FusedDom, FusedDomEnd, FusedDomDeinit, BuilderByteSourceContracts and KeyCacheClosure closures and the BuilderSourceWalls/TinyRunClosure closure, which records zigolean_tiny_materialize in closedBuilderTinyMaterializeWalls)"⟩
  , ⟨"R4b-WALL-3", "inputBuffer", "proved",
      "lastReferenceRelease and arbitraryC3Pointer are closed: Invocation.ExportSurvival makes active-export cells survive release, rawPayload_release_contract proves the cell-image correspondence (RawPayloadCellImage / rawPayloadCellImage_cells / ofInvocationBuffers_releaseBufferToken_eq), and releaseBufferOnePostOk_realization / releaseBufferPostOk_realization_oneView preserve the cell image; C3Model.getBufferPostOk_realization returns Ptr.bufferPtr d.dataOwner d.offset with derived Ptr.rawRepr acq.ptr = d.ptr, and RawPayloadBridge.rawPayload_getBuffer_realization instantiates it without an assumed hptr. arbitraryC3Token remains closed by the unique-token precondition and BufferTokenProvenance. C3Model.releaseOne_erases_cell_wall remains a counterexample outside ImageInvariant"⟩ ]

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

@[reducible] def c3PayloadHeap : Heap :=
  sampleHeap ++
    [ (9, { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
            immortal := false }),
      (10, { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                                   readonly := true, contiguous := true },
             refcnt := 1, immortal := false }),
      (11, { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                                   readonly := true, contiguous := false },
             refcnt := 1, immortal := false }) ]

@[reducible] def c3PayloadInvocation : Invocation :=
  { heap := c3PayloadHeap, owned := [3], borrowed := [4],
    err := some { cls := .jsonDecode, message := "unexpectedByte",
                  value := some 6, traceback := none } }

@[reducible] def c3MemoryViewDescriptor : BufferDescriptor :=
  { dataOwner := 9, offset := 1, ptr := bufferPtrRepr 9 1, len := 2,
    readonly := true, contiguous := true }

theorem witness_bufferPtr_repr :
    Ptr.rawRepr (Ptr.bufferPtr 9 1) = bufferPtrRepr 9 1 ∧
      Ptr.rawRepr (Ptr.bufferPtr 9 1) = c3MemoryViewDescriptor.ptr := by
  refine ⟨Ptr.rawRepr_bufferPtr 9 1, ?_⟩
  rw [Ptr.rawRepr_bufferPtr]

theorem witness_c3_spanReadable_offset :
    let s := c3PayloadInvocation
    let views : List ObjId := []
    let e9 : HeapObject :=
      { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
        immortal := false }
    SpanReadable (Mem.ofInvocationBuffers s views) (Ptr.bufferPtr 9 1) 2 ∧
      ¬ SpanGood (Mem.ofInvocationBuffers s views) (Ptr.bufferPtr 9 1)
        (Ptr.bufferPtr 9 1) 2 := by
  dsimp only
  let s := c3PayloadInvocation
  let views : List ObjId := []
  let e9 : HeapObject :=
    { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
      immortal := false }
  let cell : Cell :=
    { gen := 0, extent := s.payloadExtentOf 9 e9,
      bytes := s.payloadByteOf 9 e9, init := s.payloadInitOf 9 e9,
      refs := s.referenceCountMulti 9 - views.occurs 9,
      borrows := views.occurs 9, owner := .cpython }
  have hlook9 : s.heap.lookup 9 = some e9 := rfl
  have hcell : (Mem.ofInvocationBuffers s views).cells 9 = some cell :=
    ofInvocationBuffers_cells_some (s := s) (views := views)
      (id := 9) (e := e9) hlook9
  constructor
  · refine ⟨rfl, rfl, ?_⟩
    intro i hi
    refine ⟨cell, hcell, rfl, ?_, ?_⟩
    · change 1 + i * 1 + 1 ≤ s.payloadExtentOf 9 e9
      simp [s, c3PayloadInvocation, e9, Invocation.payloadExtentOf]
      omega
    · intro k hk
      have hk0 : k = 0 := by
        simp [Ptr.bufferPtr] at hk
        omega
      subst hk0
      change s.payloadInitOf 9 e9 (1 + i * 1 + 0) = true
      unfold Invocation.payloadInitOf
      have hlt : 1 + i < s.payloadExtentOf 9 e9 := by
        simp [s, c3PayloadInvocation, e9, Invocation.payloadExtentOf]
        omega
      have hsimp : 1 + i * 1 + 0 = 1 + i := by omega
      rw [hsimp]
      simp [hlt]
  · intro hg
    have hoff := hg.2.1
    simp [Ptr.bufferPtr] at hoff

theorem witness_c3_descriptor_image_cell :
    let s := c3PayloadInvocation
    let views : List ObjId := []
    ∃ e : HeapObject, s.heap.lookup 9 = some e ∧
      e.obj = .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩ ∧
      0 ≤ c3MemoryViewDescriptor.len ∧
      1 + 2 ≤ s.payloadExtentOf 9 e ∧
      (Mem.ofInvocationBuffers s views).cells 9 =
        some { gen := 0, extent := s.payloadExtentOf 9 e,
               bytes := s.payloadByteOf 9 e,
               init := s.payloadInitOf 9 e,
               refs := s.referenceCountMulti 9 - views.occurs 9,
               borrows := views.occurs 9, owner := .cpython } ∧
      allInitB { gen := 0, extent := s.payloadExtentOf 9 e,
                 bytes := s.payloadByteOf 9 e,
                 init := s.payloadInitOf 9 e,
                 refs := s.referenceCountMulti 9 - views.occurs 9,
                 borrows := views.occurs 9, owner := .cpython }
        1 2 = true ∧
      c3MemoryViewDescriptor.ptr = bufferPtrRepr 9 1 := by
  dsimp only
  have hd10 : c3PayloadInvocation.bufferDescriptor? 10 =
      some c3MemoryViewDescriptor := by decide
  obtain ⟨e, hlook, _hkind, hcell, hlen0, hbound, hall, hptr⟩ :=
    Invocation.bufferDescriptor_image_cell (s := c3PayloadInvocation)
      (views := []) (o := 10) (d := c3MemoryViewDescriptor) hd10
  change c3PayloadInvocation.heap.lookup 9 = some e at hlook
  have hlook9 : c3PayloadInvocation.heap.lookup 9 =
      some { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
             immortal := false } := rfl
  rw [hlook9] at hlook
  have heq : e = { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩,
                   refcnt := 3, immortal := false } :=
    (Option.some.inj hlook).symm
  refine ⟨e, ?_, ?_, hlen0, ?_, ?_, ?_, ?_⟩
  · simpa [heq] using hlook9
  · rw [heq]
  · simpa [c3PayloadInvocation, c3MemoryViewDescriptor, heq,
      Invocation.payloadExtentOf] using hbound
  · simpa [c3MemoryViewDescriptor] using hcell
  · simpa [c3MemoryViewDescriptor] using hall
  · simpa [c3MemoryViewDescriptor] using hptr

theorem witness_imageOpsWith_memoryView_slice :
    let s := c3PayloadInvocation
    let views : List ObjId := []
    ∃ acq : BufferAcquire,
      (imageOpsWith (fun _ => .memoryView) (fun o => s.bufferDescriptor? o)).getBuffer
        (Mem.ofInvocationBuffers s views) (Ptr.objPtr 10) = .ok acq ∧
      acq.ptr = Ptr.bufferPtr 9 1 ∧
      Ptr.rawRepr acq.ptr = c3MemoryViewDescriptor.ptr ∧
      acq.len = 2 ∧
      SpanReadable acq.after acq.ptr acq.len.toNat := by
  dsimp only
  let s := c3PayloadInvocation
  let views : List ObjId := []
  let e10 : HeapObject :=
    { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                           readonly := true, contiguous := true },
      refcnt := 1, immortal := false }
  have hlook10 : s.heap.lookup 10 = some e10 := rfl
  have himg : ImageInvariant sampleSingletons s views := by
    refine ⟨(by decide : Invocation.Safe sampleSingletons s).toMultiSafe, ?_, ?_, ?_⟩
    · intro id
      simp [views, List.occurs]
    · simp [Invocation.tokensNodup, s, c3PayloadInvocation]
    · intro b hb
      simp [s, c3PayloadInvocation] at hb
  have hd10 : s.bufferDescriptor? 10 = some c3MemoryViewDescriptor := by decide
  have hnotown10 : (10 : ObjId) ∉ s.owned := by decide
  have htok10 : lookupBufferToken s 7 = none := by
    simp [s, c3PayloadInvocation, lookupBufferToken, lookupBufferTokenList]
  obtain ⟨acq, hget, ⟨hptr, hraw⟩, hlen, hafter, _himg2, _hpost, _hdlen,
    _hdptr, _hpre, _hnd⟩ :=
    getBufferPostOk_realization (S := sampleSingletons)
      (E := pinnedEnv) (s := s) (views := views) (id := 10) (e := e10)
      (mv := { exporter := 9, offset := 1, length := 2, readonly := true,
               contiguous := true }) (d := c3MemoryViewDescriptor) (tok := 7)
      (fun _ => .memoryView) himg hlook10 rfl hd10 rfl rfl hnotown10 htok10
  dsimp only at hget hptr hraw hlen
  have hspan : SpanReadable acq.after acq.ptr acq.len.toNat := by
    have hadm := imageOpsWith_admissible (fun _ => .memoryView)
      (fun o => s.bufferDescriptor? o)
    exact hadm.2.2.2.1 (Mem.ofInvocationBuffers s views) (Ptr.objPtr 10) acq
      rfl hget (by rw [hlen]; decide)
  exact ⟨acq, hget, by simpa [c3MemoryViewDescriptor] using hptr, hraw,
    by simpa using hlen, hspan⟩

theorem witness_lastRef_excluded_by_imageInvariant :
    ¬ ImageInvariant sampleSingletons bufferCheckLastRefErasable
      ([16] : List ObjId) := by
  intro h
  exact witness_lastRef_requires_exportSurvival.2.2 h.2.2.2

theorem witness_release_realization_preserves_cell :
    let s := bufferCheckLastRefSurvivable
    let views : List ObjId := [16]
    let e16 : HeapObject :=
      { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2, immortal := false }
    ∃ m' : Mem,
      (imageOps (fun _ => .byteArray)).releaseBuffer
        (Mem.ofInvocationPayload s views) (Ptr.objPtr 16) = some m' ∧
      (∃ c : Cell, m'.cells 16 = some c ∧ c.borrows = 0) ∧
      ImageInvariant sampleSingletons (s.releaseBufferToken 9)
        (views.removeFirstOwned 16) ∧
      (s.releaseBufferToken 9).heap.live 16 = true := by
  dsimp only
  let s := bufferCheckLastRefSurvivable
  let views : List ObjId := [16]
  let e16 : HeapObject :=
    { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2, immortal := false }
  have hms : Invocation.MultiSafe sampleSingletons s := by decide
  have hvc : ViewCorrespondence s views := by
    intro id
    by_cases h : id = 16
    · subst h
      decide
    · have h16 : ¬ (16 : ObjId) = id := fun hh => h hh.symm
      simp [views, List.occurs, h16]
  have hnd : s.tokensNodup := by decide
  have hsurv : Invocation.ExportSurvival s := by
    intro b hb
    simp [s, bufferCheckLastRefSurvivable] at hb
    rcases hb with rfl
    refine ⟨e16, ?_, ?_⟩
    · show s.heap.lookup 16 = some e16
      rfl
    · right
      decide
  have himg : ImageInvariant sampleSingletons s views :=
    ⟨hms, hvc, hnd, hsurv⟩
  have hcell : s.heap.lookup 16 = some e16 := rfl
  have hviews : 1 ≤ views.occurs 16 := by decide
  have herr : (16 : ObjId) ∉ s.errRefs := by
    simp [s, bufferCheckLastRefSurvivable, Invocation.errRefs]
  have htok : lookupBufferToken s 9 = some bufferCheckLastRefExport := by
    simp [s, bufferCheckLastRefSurvivable, lookupBufferToken,
      lookupBufferTokenList]
  have hview : bufferCheckLastRefExport.viewObj = 16 := rfl
  have hnonneg : (0 : Int) ≤ 9 := by decide
  obtain ⟨m', hrel, hm', hcells, himgTok, hpost, hpre, hnd', hhex1, hhex2,
    hhex3⟩ :=
    releaseBufferOnePostOk_realization (S := sampleSingletons)
      (E := pinnedEnv) (s := s) (views := views) (id := 16) (e := e16)
      (tok := 9) (b := bufferCheckLastRefExport)
      (fun _ => .byteArray) himg hcell hviews herr hnonneg htok hview
  refine ⟨m', hrel, ⟨_, hcells, ?_⟩, himgTok, ?_⟩
  · simp [subBorrow, views, List.occurs]
  · decide

theorem witness_c3_payload_bridge :
    let s := c3PayloadInvocation
    let views : List ObjId := []
    let e9 : HeapObject :=
      { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
        immortal := false }
    let e10 : HeapObject :=
      { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                             readonly := true, contiguous := true },
        refcnt := 1, immortal := false }
    let e11 : HeapObject :=
      { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                             readonly := true, contiguous := false },
        refcnt := 1, immortal := false }
    ImageInvariant sampleSingletons s views ∧
      (∃ c : Cell, (Mem.ofInvocationBuffers s views).cells 9 = some c ∧
        c.extent = 4) ∧
      (∃ c : Cell, (Mem.ofInvocationBuffers s views).cells 10 = some c ∧
        c.extent = 2) ∧
      (imageOps (fun _ => .byteArray)).Admissible ∧
      ((imageOps (fun _ => .byteArray)).byteArrayAsStringAndSize
          (Mem.ofInvocationBuffers s views) (Ptr.objPtr 9) =
          some (Ptr.objPtr 9, 4) ∧
        (byteArrayAsString pinnedEnv).postOk s [.obj (some 9)]
          (.raw (bufferPtrRepr 9 0)) [] s ∧
        (byteArraySize pinnedEnv).postOk s [.obj (some 9)]
          (.int 4) [] s) ∧
      ((imageOpsWith (fun _ => .memoryView) (fun o => s.bufferDescriptor? o)).getBuffer
          (Mem.ofInvocationBuffers s views) (Ptr.objPtr 10) =
          .ok ⟨Ptr.bufferPtr 9 1, 2,
            Mem.ofInvocationBuffers (s.acquire 10) (10 :: views)⟩ ∧
        Ptr.rawRepr (Ptr.bufferPtr 9 1) = c3MemoryViewDescriptor.ptr ∧
        Ptr.rawRepr (Ptr.bufferPtr 9 1) = bufferPtrRepr 9 1 ∧
        (objectGetBuffer pinnedEnv).postOk s
          [.obj (some 10), .num 7, .num (PyBUF_CONTIG_RO : Int)]
          (.int 0)
          [.num (c3MemoryViewDescriptor.ptr : Int),
            .num c3MemoryViewDescriptor.len]
          (s.acquireBuffer 10 7 PyBUF_CONTIG_RO c3MemoryViewDescriptor)) ∧
      (∃ e : PyErr, e.cls = .buffer ∧
        (objectGetBuffer pinnedEnv).postErr s
          [.obj (some 11), .num 0, .num (PyBUF_CONTIG_RO : Int)]
          (.int (-1)) [] e (s.raise e)) := by
  dsimp only
  let s := c3PayloadInvocation
  let views : List ObjId := []
  let e9 : HeapObject :=
    { obj := .byteArray ⟨[0x61, 0x62, 0x63, 0x64]⟩, refcnt := 3,
      immortal := false }
  let e10 : HeapObject :=
    { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                           readonly := true, contiguous := true },
      refcnt := 1, immortal := false }
  let e11 : HeapObject :=
    { obj := .memoryView { exporter := 9, offset := 1, length := 2,
                           readonly := true, contiguous := false },
      refcnt := 1, immortal := false }
  have hlook9 : s.heap.lookup 9 = some e9 := rfl
  have hlook10 : s.heap.lookup 10 = some e10 := rfl
  have hlook11 : s.heap.lookup 11 = some e11 := rfl
  have himg : ImageInvariant sampleSingletons s views := by
    refine ⟨(by decide : Invocation.Safe sampleSingletons s).toMultiSafe, ?_, ?_, ?_⟩
    · intro id
      simp [views, List.occurs]
    · simp [Invocation.tokensNodup, s, c3PayloadInvocation]
    · intro b hb
      simp [s, c3PayloadInvocation] at hb
  have hcell9 : ∃ c : Cell, (Mem.ofInvocationBuffers s views).cells 9 =
      some c ∧ c.extent = 4 := by
    refine ⟨{ gen := 0, extent := s.payloadExtentOf 9 e9,
              bytes := s.payloadByteOf 9 e9, init := s.payloadInitOf 9 e9,
              refs := s.referenceCountMulti 9 - views.occurs 9,
              borrows := views.occurs 9, owner := .cpython },
      ofInvocationBuffers_cells_some (s := s) (views := views)
        (id := 9) (e := e9) hlook9, ?_⟩
    simp [s, c3PayloadInvocation, e9, Invocation.payloadExtentOf]
  have hcell10 : ∃ c : Cell, (Mem.ofInvocationBuffers s views).cells 10 =
      some c ∧ c.extent = 2 := by
    refine ⟨{ gen := 0, extent := s.payloadExtentOf 10 e10,
              bytes := s.payloadByteOf 10 e10, init := s.payloadInitOf 10 e10,
              refs := s.referenceCountMulti 10 - views.occurs 10,
              borrows := views.occurs 10, owner := .cpython },
      ofInvocationBuffers_cells_some (s := s) (views := views)
        (id := 10) (e := e10) hlook10, ?_⟩
    simp [s, c3PayloadInvocation, e10, Invocation.payloadExtentOf]
  have hadm : (imageOps (fun _ => .byteArray)).Admissible :=
    imageOps_admissible (fun _ => .byteArray)
  have hbaReal := byteArrayPostOk_realization (S := sampleSingletons)
    (E := pinnedEnv) (s := s) (views := views) (id := 9) (e := e9)
    (ba := ⟨[0x61, 0x62, 0x63, 0x64]⟩) (fun _ => .byteArray)
    himg hlook9 rfl rfl
  dsimp only at hbaReal
  have hbytesInst :
      (imageOps (fun _ => .byteArray)).byteArrayAsStringAndSize
          (Mem.ofInvocationBuffers s views) (Ptr.objPtr 9) =
          some (Ptr.objPtr 9, 4) ∧
        (byteArrayAsString pinnedEnv).postOk s [.obj (some 9)]
          (.raw (bufferPtrRepr 9 0)) [] s ∧
        (byteArraySize pinnedEnv).postOk s [.obj (some 9)]
          (.int 4) [] s := by
    refine ⟨hbaReal.1, ?_, ?_⟩
    · simpa using hbaReal.2.2.1
    · simpa using hbaReal.2.2.2.2
  have hd10 : s.bufferDescriptor? 10 = some c3MemoryViewDescriptor := by decide
  have hnotown10 : (10 : ObjId) ∉ s.owned := by decide
  have htok10 : lookupBufferToken s 7 = none := by
    simp [s, c3PayloadInvocation, lookupBufferToken, lookupBufferTokenList]
  have hbufReal := getBufferPostOk_realization (S := sampleSingletons)
    (E := pinnedEnv) (s := s) (views := views) (id := 10) (e := e10)
    (mv := { exporter := 9, offset := 1, length := 2, readonly := true,
             contiguous := true }) (d := c3MemoryViewDescriptor) (tok := 7)
    (fun _ => .memoryView) himg hlook10 rfl hd10 rfl rfl hnotown10 htok10
  dsimp only at hbufReal
  obtain ⟨acq, hget, ⟨hptr, hraw⟩, hlen, hafter, himg2, hpostBuf,
    hdlen, hdptr, hpreBuf, hndBuf⟩ := hbufReal
  have hacq : acq = ⟨Ptr.bufferPtr 9 1, 2,
      Mem.ofInvocationBuffers (s.acquire 10) (10 :: views)⟩ := by
    cases acq with
    | mk ptr len after =>
      dsimp only at hptr hlen hafter
      rw [BufferAcquire.mk.injEq]
      refine ⟨hptr, ?_, ?_⟩
      · rw [hlen]
        rfl
      · simpa [views] using hafter
  have hrawInst : Ptr.rawRepr (Ptr.bufferPtr 9 1) =
      c3MemoryViewDescriptor.ptr := by
    simpa [hacq] using hraw
  have hbufInst :
      (imageOpsWith (fun _ => .memoryView) (fun o => s.bufferDescriptor? o)).getBuffer
          (Mem.ofInvocationBuffers s views) (Ptr.objPtr 10) =
          .ok ⟨Ptr.bufferPtr 9 1, 2,
            Mem.ofInvocationBuffers (s.acquire 10) (10 :: views)⟩ ∧
        Ptr.rawRepr (Ptr.bufferPtr 9 1) = c3MemoryViewDescriptor.ptr ∧
        Ptr.rawRepr (Ptr.bufferPtr 9 1) = bufferPtrRepr 9 1 ∧
        (objectGetBuffer pinnedEnv).postOk s
          [.obj (some 10), .num 7, .num (PyBUF_CONTIG_RO : Int)]
          (.int 0)
          [.num (c3MemoryViewDescriptor.ptr : Int),
            .num c3MemoryViewDescriptor.len]
          (s.acquireBuffer 10 7 PyBUF_CONTIG_RO c3MemoryViewDescriptor) := by
    refine ⟨?_, hrawInst, ?_, ?_⟩
    · rw [← hacq]
      exact hget
    · exact Ptr.rawRepr_bufferPtr 9 1
    · simpa using hpostBuf
  have hd11 : s.bufferDescriptor? 11 =
      some { dataOwner := 9, offset := 1, ptr := bufferPtrRepr 9 1, len := 2,
             readonly := true, contiguous := false } := by decide
  have herrInst : ∃ e : PyErr, e.cls = .buffer ∧
      (objectGetBuffer pinnedEnv).postErr s
        [.obj (some 11), .num 0, .num (PyBUF_CONTIG_RO : Int)]
        (.int (-1)) [] e (s.raise e) :=
    getBufferPostErr_realization (E := pinnedEnv) (s := s) (id := 11)
      (e := e11)
      (mv := { exporter := 9, offset := 1, length := 2, readonly := true,
               contiguous := false })
      (d := { dataOwner := 9, offset := 1, ptr := bufferPtrRepr 9 1, len := 2,
              readonly := true, contiguous := false })
      hlook11 rfl hd11 rfl
  exact ⟨himg, hcell9, hcell10, hadm, hbytesInst, hbufInst, herrInst⟩

theorem witness_c3_release_wall (E : Env) :
    (∃ (s : Invocation) (id : ObjId) (e : HeapObject) (views : List ObjId),
      s.heap.lookup id = some e ∧ e.refcnt = 1 ∧ e.immortal = false ∧
        s.owned = [id] ∧ views = [id] ∧
        (Mem.ofInvocationPayload (s.releaseOne id) views).cells id = none ∧
        ∃ m' : Mem,
          sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) = some m' ∧
            ∃ c : Cell, m'.cells id = some c) ∧
      (∃ s : Invocation, ∃ b : BufferExport,
        lookupBufferToken s 7 = some b ∧
        (bufferReleaseOne E).pre s [.num (7 : Int)] ∧
        ∀ r out t, (bufferReleaseOne E).postOk s [.num (7 : Int)] r out t →
          r = .null ∧ out = [] ∧ t = s.releaseBufferToken 7 ∧
            t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1) := by
  refine ⟨releaseOne_erases_cell_wall, ?_⟩
  let b : BufferExport :=
    { token := 7, viewObj := 3,
      descriptor := { dataOwner := 3, offset := 0, ptr := bufferPtrRepr 3 0,
                      len := 0, readonly := true, contiguous := true },
      flags := PyBUF_CONTIG_RO }
  let s : Invocation := { sampleInvocation with buffers := [b] }
  have htok : lookupBufferToken s 7 = some b := by
    simp [s, b, lookupBufferToken, lookupBufferTokenList]
  have hown : b.viewObj ∈ s.owned := by decide
  have herr : b.viewObj ∉ s.errRefs := by decide
  obtain ⟨hpre, hpost⟩ :=
    bufferRelease_token_oneOccurrence (E := E) (s := s) (tok := 7)
      (b := b) (by decide : (0 : Int) ≤ 7) (by decide : s.tokensNodup)
      htok hown herr
  refine ⟨s, b, htok, hpre, ?_⟩
  intro r out t hp
  obtain ⟨hr, hout, ht, -, -, hocc, -⟩ := hpost r out t hp
  have hocc' : t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1 := by
    rw [ht]
    simpa using hocc
  exact ⟨hr, hout, ht, hocc'⟩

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
    builderInputWalls = [] ∧ builderInputWalls.length = 0 := by
  exact ⟨builderInputWalls_eq_nil, builderInputWalls_count⟩

/-! ### Axiom census -/

#print axioms List.removeFirstOwned_eq_removeId_of_occurs_le_one
#print axioms decRefOne
#print axioms bufferReleaseOne
#print axioms decRefOne_post_multiSafe
#print axioms bufferReleaseOne_post_multiSafe
#print axioms decRefOne_eq_decRef_of_nodup
#print axioms c3_decRef_not_oneOccurrence
#print axioms bufferRelease_token_oneOccurrence
#print axioms releaseBufferToken_lastReference
#print axioms releaseBufferToken_preserves_other_ref
#print axioms releaseBufferToken_multiSafe
#print axioms byteArraySet_updates_data
#print axioms bytes_readonly_and_contig_view_readonly
#print axioms contigRo_export_nonwritable
#print axioms byteArrayResize_refused_of_activeExport
#print axioms byteArrayResize_succeeds_of_no_export
#print axioms byteArrayResize_succeeds_after_release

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
#print axioms Ptr.bufferPtr
#print axioms Ptr.rawRepr
#print axioms Ptr.rawRepr_bufferPtr
#print axioms imageGetBuffer
#print axioms imageGetBuffer_none_eq_sampleGetBuffer
#print axioms imageOpsWith
#print axioms imageOpsWith_admissible
#print axioms Invocation.bufferDescriptorAux_base
#print axioms Invocation.bufferDescriptor_image_cell
#print axioms witness_bufferPtr_repr
#print axioms witness_c3_spanReadable_offset
#print axioms witness_c3_descriptor_image_cell
#print axioms witness_imageOpsWith_memoryView_slice
#print axioms witness_lastRef_excluded_by_imageInvariant
#print axioms witness_release_realization_preserves_cell
#print axioms ofInvocationBuffers_releaseBufferToken_eq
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
#print axioms releaseBufferPostOk_realization_oneView
#print axioms releaseBufferOnePostOk_realization
#print axioms releaseOne_erases_cell_wall
#print axioms Mem.ofInvocationBuffers
#print axioms ofInvocationBuffers_WF
#print axioms ofInvocationBuffers_cells_some
#print axioms getBufferPostErr_realization
#print axioms c3PayloadHeap
#print axioms c3PayloadInvocation
#print axioms c3MemoryViewDescriptor

#print axioms allocSteps
#print axioms allocSteps_wf_and_preserves
#print axioms AllocOnlyRun
#print axioms parserAdmissible_of_allocOnly
#print axioms allocParser
#print axioms allocParser_admissible

#print axioms BuilderSourceWall
#print axioms builderInputWalls
#print axioms builderInputWalls_eq_nil
#print axioms builderInputWalls_count

#print axioms R4bObligation
#print axioms r4bObligations
#print axioms r4bObligation_ids_distinct
#print axioms witness_multiRelease_duplicate
#print axioms witness_builder_cacheStack_duplicate
#print axioms witness_c3_payload_bridge
#print axioms witness_c3_release_wall
#print axioms Zjson.CPython.bufferReleaseOne_post_exact
#print axioms Zjson.CPython.bufferReleaseOne_post_multiSafe
#print axioms Zjson.CPython.bufferRelease_token_oneOccurrence
#print axioms Zjson.CPython.releaseBufferToken_lastReference
#print axioms Zjson.CPython.releaseBufferToken_preserves_other_ref
#print axioms witness_parser_alloc
#print axioms witness_source_walls

end Zjson.MemoryBridge
