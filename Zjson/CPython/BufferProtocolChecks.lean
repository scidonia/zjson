/-
Closed concrete witnesses for the CPython buffer-protocol model: bytearray and
memoryview construction, exact `BufferLength`, contiguity refusal, contiguous
descriptor acquisition with an explicit token, token release targeting only the
acquired view object, unrelated owned preservation, double-release refusal,
bytearray mutability and read-only bytes/view, active-export resize refusal
and post-release success, and last-reference erasure versus preservation.

Every witness is a closed instance checked by `decide`/`rfl` over a concrete
heap, and the axiom census below records the kernel dependencies of every
declaration in this module.
-/
import Zjson.CPython.BufferProtocol
import Zjson.CPython.Api
import Zjson.CPython.ApiChecks

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Concrete heap and objects -/

def bufferCheckByteArrayData : PyByteArray :=
  ⟨[0x61, 0x62, 0x63, 0x64]⟩

def bufferCheckBytes : Bytes := ByteString.literal [0x61, 0x62]

def bufferCheckMemoryView : PyMemoryView :=
  { exporter := 11, offset := 1, length := 2, readonly := true, contiguous := true }

def bufferCheckNonContiguousView : PyMemoryView :=
  { exporter := 11, offset := 1, length := 2, readonly := true, contiguous := false }

def bufferCheckHeap : Heap :=
  sampleHeap ++
    [ (11, { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
             immortal := false }),
      (12, { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
             immortal := false }),
      (13, { obj := .memoryView bufferCheckNonContiguousView, refcnt := 1,
             immortal := false }),
      (14, { obj := .bytes bufferCheckBytes, refcnt := 1, immortal := false }),
      (15, { obj := .dict [], refcnt := 1, immortal := false }) ]

@[reducible] def bufferCheckInvocation : Invocation :=
  { heap := bufferCheckHeap, owned := [14], borrowed := [], err := none }

@[reducible] def bufferCheckByteArrayDescriptor : BufferDescriptor :=
  { dataOwner := 11, offset := 0, ptr := bufferPtrRepr 11 0, len := 4,
    readonly := false, contiguous := true }

@[reducible] def bufferCheckMemoryViewDescriptor : BufferDescriptor :=
  { dataOwner := 11, offset := 1, ptr := bufferPtrRepr 11 1, len := 2,
    readonly := true, contiguous := true }

@[reducible] def bufferCheckNonContiguousDescriptor : BufferDescriptor :=
  { dataOwner := 11, offset := 1, ptr := bufferPtrRepr 11 1, len := 2,
    readonly := true, contiguous := false }

@[reducible] def bufferCheckByteArrayExport : BufferExport :=
  { token := 7, viewObj := 11, descriptor := bufferCheckByteArrayDescriptor,
    flags := PyBUF_CONTIG_RO }

@[reducible] def bufferCheckExportedInvocation : Invocation :=
  { heap := bufferCheckHeap, owned := [11, 14], borrowed := [], err := none,
    buffers := [bufferCheckByteArrayExport] }

@[reducible] def bufferCheckLastRefDescriptor : BufferDescriptor :=
  { dataOwner := 16, offset := 0, ptr := bufferPtrRepr 16 0, len := 2,
    readonly := false, contiguous := true }

@[reducible] def bufferCheckLastRefExport : BufferExport :=
  { token := 9, viewObj := 16, descriptor := bufferCheckLastRefDescriptor,
    flags := PyBUF_CONTIG_RO }

def bufferCheckLastRefHeap (refcnt : Nat) : Heap :=
  sampleHeap ++
    [(16, { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := refcnt,
            immortal := false })]

@[reducible] def bufferCheckLastRefErasable : Invocation :=
  { heap := bufferCheckLastRefHeap 1, owned := [16], borrowed := [], err := none,
    buffers := [bufferCheckLastRefExport] }

@[reducible] def bufferCheckLastRefSurvivable : Invocation :=
  { heap := bufferCheckLastRefHeap 2, owned := [16], borrowed := [], err := none,
    buffers := [bufferCheckLastRefExport] }

/-! ### Closed witnesses -/

theorem witness_byteArray_buffer :
    bufferCheckInvocation.heap.lookup 11 =
        some { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
               immortal := false } ∧
      bufferCheckInvocation.bufferDescriptor? 11 =
        some bufferCheckByteArrayDescriptor ∧
      bufferCheckByteArrayDescriptor.contiguous = true ∧
      bufferCheckByteArrayDescriptor.readonly = false ∧
      bufferCheckByteArrayDescriptor.len = (bufferCheckByteArrayData.data.length : Int) ∧
      BufferInvariant bufferCheckInvocation ∧
      Invocation.MultiSafe sampleSingletons bufferCheckInvocation := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · have hd := bufferDescriptor?_byteArray (s := bufferCheckInvocation) (o := 11)
      (c := { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
              immortal := false })
      (ba := bufferCheckByteArrayData) rfl rfl
    simpa [bufferCheckByteArrayDescriptor, bufferCheckByteArrayData] using hd
  · constructor
    · decide
    · intro b hb
      simp [bufferCheckInvocation] at hb
  · decide

theorem witness_memoryView_contiguous :
    bufferCheckInvocation.heap.lookup 12 =
        some { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
               immortal := false } ∧
      bufferCheckInvocation.bufferDescriptor? 12 =
        some bufferCheckMemoryViewDescriptor ∧
      bufferCheckMemoryViewDescriptor.contiguous = true ∧
      bufferCheckMemoryViewDescriptor.dataOwner = 11 ∧
      bufferCheckMemoryViewDescriptor.offset = 1 ∧
      bufferCheckMemoryViewDescriptor.ptr = bufferPtrRepr 11 1 ∧
      bufferCheckMemoryViewDescriptor.len = 2 ∧
      bufferCheckMemoryViewDescriptor.readonly = true ∧
      bufferCheckInvocation.bufferRefusalClass 12 = none ∧
      BufferInvariant bufferCheckInvocation := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · have hl : bufferCheckInvocation.heap.lookup 12 =
        some { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
               immortal := false } := rfl
    have hc : ({ obj := .memoryView bufferCheckMemoryView, refcnt := 1,
                 immortal := false } : HeapObject).obj =
        .memoryView bufferCheckMemoryView := rfl
    exact bufferRefusalClass_memoryView_contiguous hl hc rfl
  · constructor
    · decide
    · intro b hb
      simp [bufferCheckInvocation] at hb

theorem witness_memoryView_exporter_identity :
    ∃ base : BufferDescriptor,
      bufferCheckInvocation.bufferDescriptor? bufferCheckMemoryView.exporter =
          some base ∧
      bufferCheckMemoryViewDescriptor.dataOwner = base.dataOwner ∧
      bufferCheckMemoryViewDescriptor.offset =
        base.offset + bufferCheckMemoryView.offset ∧
      bufferCheckMemoryViewDescriptor.ptr =
        bufferPtrRepr base.dataOwner (base.offset + bufferCheckMemoryView.offset) ∧
      bufferCheckMemoryViewDescriptor.len = (bufferCheckMemoryView.length : Int) ∧
      bufferCheckMemoryViewDescriptor.readonly =
        (base.readonly || bufferCheckMemoryView.readonly) ∧
      bufferCheckMemoryViewDescriptor.contiguous =
        (base.contiguous && bufferCheckMemoryView.contiguous) := by
  have hl : bufferCheckInvocation.heap.lookup 12 =
      some { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
             immortal := false } := rfl
  have hc : ({ obj := .memoryView bufferCheckMemoryView, refcnt := 1,
               immortal := false } : HeapObject).obj =
      .memoryView bufferCheckMemoryView := rfl
  have hd : bufferCheckInvocation.bufferDescriptor? 12 =
      some bufferCheckMemoryViewDescriptor := by decide
  have hexp : bufferCheckInvocation.heap.live bufferCheckMemoryView.exporter = true := by
    decide
  exact memoryView_descriptor_exporter (s := bufferCheckInvocation) (o := 12)
    (c := { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
            immortal := false }) (mv := bufferCheckMemoryView)
    (d := bufferCheckMemoryViewDescriptor) hl hc hd rfl hexp

theorem witness_memoryView_noncontiguous :
    ∃ d, bufferCheckInvocation.bufferDescriptor? 13 = some d ∧
        d.contiguous = false ∧
      bufferCheckInvocation.bufferRefusalClass 13 = some .buffer ∧
      ∃ e : PyErr, e.cls = .buffer ∧
        (objectGetBuffer pinnedEnv).postErr bufferCheckInvocation
          [.obj (some 13), .num 7, .num (PyBUF_CONTIG_RO : Int)]
          (.int (-1)) [] e (bufferCheckInvocation.raise e) := by
  have hl : bufferCheckInvocation.heap.lookup 13 =
      some { obj := .memoryView bufferCheckNonContiguousView, refcnt := 1,
             immortal := false } := rfl
  have hc : ({ obj := .memoryView bufferCheckNonContiguousView, refcnt := 1,
               immortal := false } : HeapObject).obj =
      .memoryView bufferCheckNonContiguousView := rfl
  have hd : ∃ d, bufferCheckInvocation.bufferDescriptor? 13 = some d :=
    ⟨bufferCheckNonContiguousDescriptor, by decide⟩
  obtain ⟨d, hdSome, hnc⟩ :=
    bufferDescriptor_memoryView_noncontiguous (s := bufferCheckInvocation)
      (o := 13) (c := { obj := .memoryView bufferCheckNonContiguousView,
                        refcnt := 1, immortal := false })
      (mv := bufferCheckNonContiguousView) hl hc hd rfl
  refine ⟨d, hdSome, hnc, ?_, ?_⟩
  · exact bufferRefusalClass_memoryView_noncontiguous hl hc rfl
  · refine ⟨⟨.buffer, "buffer is not contiguous", none, none⟩, rfl, ?_⟩
    unfold objectGetBuffer
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [bufferRefusalClass_memoryView_noncontiguous hl hc rfl]

theorem witness_bufferLength_exact :
    BufferLength bufferCheckInvocation 11 4 ∧
      (∀ n : Int, BufferLength bufferCheckInvocation 11 n → n = 4) ∧
      BufferLength bufferCheckInvocation 12 2 ∧
      BufferLength bufferCheckInvocation 14 2 ∧
      ¬ BufferLength bufferCheckInvocation 15 0 := by
  have hl11 : bufferCheckInvocation.heap.lookup 11 =
      some { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
             immortal := false } := rfl
  have hl12 : bufferCheckInvocation.heap.lookup 12 =
      some { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
             immortal := false } := rfl
  have hl14 : bufferCheckInvocation.heap.lookup 14 =
      some { obj := .bytes bufferCheckBytes, refcnt := 1,
             immortal := false } := rfl
  have hl15 : bufferCheckInvocation.heap.lookup 15 =
      some { obj := .dict [], refcnt := 1, immortal := false } := rfl
  have hb11 : BufferLength bufferCheckInvocation 11 4 := by
    unfold BufferLength
    rw [hl11]
    rfl
  have hb12 : BufferLength bufferCheckInvocation 12 2 := by
    unfold BufferLength
    rw [hl12]
    rfl
  have hb14 : BufferLength bufferCheckInvocation 14 2 := by
    unfold BufferLength
    rw [hl14]
    simp [PyObject.bufferLength?, bufferCheckBytes, ByteString.size_literal]
  have hb15 : ¬ BufferLength bufferCheckInvocation 15 0 := by
    unfold BufferLength
    rw [hl15]
    simp [PyObject.bufferLength?]
  refine ⟨hb11, ?_, hb12, hb14, hb15⟩
  intro n hn
  exact (BufferLength_exact (s := bufferCheckInvocation) (o := 11)
    (n := 4) (m := n) hb11 hn).symm

theorem witness_buffer_acquire_release :
    let s0 := bufferCheckInvocation
    let d := bufferCheckMemoryViewDescriptor
    let s1 := s0.acquireBuffer 12 7 PyBUF_CONTIG_RO d
    s0.bufferDescriptor? 12 = some d ∧ d.contiguous = true ∧ d.readonly = true ∧
      lookupBufferToken s0 7 = none ∧
      (objectGetBuffer pinnedEnv).pre s0
        [.obj (some 12), .num 7, .num (PyBUF_CONTIG_RO : Int)] ∧
      (objectGetBuffer pinnedEnv).postOk s0
        [.obj (some 12), .num 7, .num (PyBUF_CONTIG_RO : Int)]
        (.int 0) [.num (d.ptr : Int), .num d.len] s1 ∧
      lookupBufferToken s1 7 =
        some { token := 7, viewObj := 12, descriptor := d,
               flags := PyBUF_CONTIG_RO } ∧
      12 ∈ s1.owned ∧ 14 ∈ s1.owned ∧
      s1.activeExportCount 11 = 1 ∧
      s1.byteArrayResize 11 8 = .error .buffer ∧
      BufferInvariant s1 ∧
      Invocation.MultiSafe sampleSingletons s1 ∧
      (let s2 := s1.releaseBufferToken 7
       (bufferRelease pinnedEnv).pre s1 [.num 7] ∧
       (bufferRelease pinnedEnv).postOk s1 [.num 7] .null [] s2 ∧
       s2.owned = [14] ∧ 12 ∉ s2.owned ∧ 14 ∈ s2.owned ∧
       lookupBufferToken s2 7 = none ∧ s2.buffers = [] ∧
       Invocation.MultiSafe sampleSingletons s2) := by
  dsimp only
  have hs0safe : Invocation.MultiSafe sampleSingletons bufferCheckInvocation := by
    decide
  have hs0inv : BufferInvariant bufferCheckInvocation := by
    constructor
    · decide
    · intro b hb
      simp [bufferCheckInvocation] at hb
  have hd : bufferCheckInvocation.bufferDescriptor? 12 =
      some bufferCheckMemoryViewDescriptor := by decide
  have htok0 : lookupBufferToken bufferCheckInvocation 7 = none := by
    simp [bufferCheckInvocation, lookupBufferToken, lookupBufferTokenList]
  have hlive12 : bufferCheckInvocation.heap.live 12 = true := by decide
  have hnotown12 : (12 : ObjId) ∉ bufferCheckInvocation.owned := by decide
  have hpreG : (objectGetBuffer pinnedEnv).pre bufferCheckInvocation
      [.obj (some 12), .num 7, .num (PyBUF_CONTIG_RO : Int)] := by
    unfold objectGetBuffer
    refine ⟨by decide, ?_, hlive12, hnotown12, rfl, ?_⟩
    · simp [Invocation.tokensNodup, bufferCheckInvocation]
    · have hnat : ((7 : Int)).toNat = 7 := by decide
      rw [hnat]
      exact htok0
  have hpostG : (objectGetBuffer pinnedEnv).postOk bufferCheckInvocation
      [.obj (some 12), .num 7, .num (PyBUF_CONTIG_RO : Int)]
      (.int 0)
      [.num (bufferCheckMemoryViewDescriptor.ptr : Int),
        .num bufferCheckMemoryViewDescriptor.len]
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) := by
    rw [objectGetBuffer_post_exact]
    refine ⟨by decide, rfl, bufferCheckMemoryViewDescriptor, hd, rfl, rfl, rfl, ?_⟩
    have htokNat : ((7 : Int)).toNat = 7 := by decide
    have hflagsNat : ((PyBUF_CONTIG_RO : Int)).toNat = PyBUF_CONTIG_RO := by decide
    rw [htokNat, hflagsNat]
  have htok1 : lookupBufferToken
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) 7 =
      some { token := 7, viewObj := 12,
             descriptor := bufferCheckMemoryViewDescriptor,
             flags := PyBUF_CONTIG_RO } := by
    simp [lookupBufferToken, Invocation.acquireBuffer, bufferCheckInvocation,
      lookupBufferTokenList]
  have h_ms_inv := acquireBuffer_multiSafe (S := sampleSingletons)
    (s := bufferCheckInvocation) (o := 12) (tok := 7)
    (flags := PyBUF_CONTIG_RO) (d := bufferCheckMemoryViewDescriptor)
    hs0safe hs0inv hlive12 hnotown12 htok0 hd rfl rfl
  have howned12 : (12 : ObjId) ∈
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor).owned := by
    simp [Invocation.acquireBuffer, Invocation.acquire, bufferCheckInvocation]
  have howned14 : (14 : ObjId) ∈
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor).owned := by
    simp [Invocation.acquireBuffer, Invocation.acquire, bufferCheckInvocation]
  have herr12 : (12 : ObjId) ∉
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor).errRefs := by
    simp [Invocation.errRefs, Invocation.acquireBuffer, Invocation.acquire,
      bufferCheckInvocation]
  have hcount : (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
      bufferCheckMemoryViewDescriptor).activeExportCount 11 = 1 := by
    decide
  have hresRefused : (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
      bufferCheckMemoryViewDescriptor).byteArrayResize 11 8 = .error .buffer := by
    have hl0 : bufferCheckInvocation.heap.lookup 11 =
        some { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
               immortal := false } := rfl
    obtain ⟨c', hl', hobj'⟩ := Heap.lookup_incRef_of_mem
      (h := bufferCheckInvocation.heap) (o := 12) hl0
    exact byteArrayResize_refused_of_activeExport
      (s := bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor)
      (o := 11) (c := c')
      (ba := bufferCheckByteArrayData) (n := 8) hl' (hobj'.trans rfl)
      (by rw [hcount]; decide)
  have hpreR : (bufferRelease pinnedEnv).pre
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) [.num 7] := by
    unfold bufferRelease
    let w : BufferExport :=
      { token := 7, viewObj := 12,
        descriptor := bufferCheckMemoryViewDescriptor,
        flags := PyBUF_CONTIG_RO }
    refine ⟨(by decide : (0 : Int) ≤ 7), ?_, ?_⟩
    · simp [Invocation.tokensNodup, Invocation.acquireBuffer, Invocation.acquire,
        bufferCheckInvocation]
    · exact ⟨w, htok1, howned12, herr12⟩
  have hpostR : (bufferRelease pinnedEnv).postOk
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) [.num 7] .null []
      ((bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor).releaseBufferToken 7) := by
    unfold bufferRelease
    refine ⟨(by decide : (0 : Int) ≤ 7), ?_⟩
    refine ⟨{ token := 7, viewObj := 12,
              descriptor := bufferCheckMemoryViewDescriptor,
              flags := PyBUF_CONTIG_RO }, htok1, howned12, herr12,
      rfl, rfl, ?_⟩
    have hnat : ((7 : Int)).toNat = 7 := by decide
    rw [hnat]
  refine ⟨hd, rfl, rfl, htok0, hpreG, hpostG, htok1, howned12, howned14,
    hcount, hresRefused, h_ms_inv.2, h_ms_inv.1, hpreR, hpostR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have howned := releaseBufferToken_owned
      (s := bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) (tok := 7)
      (b := { token := 7, viewObj := 12,
              descriptor := bufferCheckMemoryViewDescriptor,
              flags := PyBUF_CONTIG_RO }) htok1
    rw [howned]
    simp [Invocation.acquireBuffer, Invocation.acquire, bufferCheckInvocation,
      List.removeFirstOwned]
  · have howned := releaseBufferToken_owned
      (s := bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) (tok := 7)
      (b := { token := 7, viewObj := 12,
              descriptor := bufferCheckMemoryViewDescriptor,
              flags := PyBUF_CONTIG_RO }) htok1
    rw [howned]
    decide
  · decide
  · exact releaseBufferToken_lookup_self
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) 7
  · have hbufs := releaseBufferToken_buffers
      (s := bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) (tok := 7)
      (b := { token := 7, viewObj := 12,
              descriptor := bufferCheckMemoryViewDescriptor,
              flags := PyBUF_CONTIG_RO }) htok1
    rw [hbufs]
    decide
  · exact releaseBufferToken_multiSafe (S := sampleSingletons)
      (s := bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) (tok := 7)
      (b := { token := 7, viewObj := 12,
              descriptor := bufferCheckMemoryViewDescriptor,
              flags := PyBUF_CONTIG_RO }) h_ms_inv.1 htok1 howned12 herr12

theorem witness_buffer_double_release :
    let s0 := bufferCheckInvocation
    let s1 := s0.acquireBuffer 12 7 PyBUF_CONTIG_RO bufferCheckMemoryViewDescriptor
    let s2 := s1.releaseBufferToken 7
    lookupBufferToken s2 7 = none ∧
      ¬ (bufferRelease pinnedEnv).pre s2 [.num 7] ∧
      ¬ (bufferRelease pinnedEnv).postOk s2 [.num 7] .null [] s2 := by
  dsimp only
  have hnone : lookupBufferToken
      ((bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor).releaseBufferToken 7) 7 = none :=
    releaseBufferToken_lookup_self
      (bufferCheckInvocation.acquireBuffer 12 7 PyBUF_CONTIG_RO
        bufferCheckMemoryViewDescriptor) 7
  refine ⟨hnone, ?_, ?_⟩
  · unfold bufferRelease
    simp [hnone]
  · unfold bufferRelease
    simp [hnone]

theorem witness_buffer_mutability :
    let s0 := bufferCheckInvocation
    let sSet := s0.byteArraySet 11 0 0x7A
    (sSet.heap.lookup 11).map (fun c => c.obj) =
        some (.byteArray { data := [0x7A, 0x62, 0x63, 0x64] }) ∧
      sSet.buffers = s0.buffers ∧ sSet.owned = s0.owned ∧
      bufferCheckByteArrayDescriptor.readonly = false ∧
      (s0.bufferDescriptor? 14).map (fun d => d.readonly) = some true ∧
      (s0.bufferDescriptor? 12).map (fun d => d.readonly) = some true ∧
      (lookupBufferToken
        (s0.acquireBuffer 12 7 PyBUF_CONTIG_RO bufferCheckMemoryViewDescriptor)
        7).map BufferExport.writable = some false := by
  dsimp only
  obtain ⟨s', hs', hmap, hbufs, hown⟩ :=
    byteArraySet_updates_data (s := bufferCheckInvocation) (o := 11)
      (c := { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
              immortal := false })
      (ba := bufferCheckByteArrayData) (i := 0) (v := 0x7A) rfl rfl (by decide)
  subst hs'
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hmap]
    rfl
  · simpa [bufferCheckInvocation] using hbufs
  · simpa [bufferCheckInvocation] using hown
  · have hl : bufferCheckInvocation.heap.lookup 14 =
        some { obj := .bytes bufferCheckBytes, refcnt := 1, immortal := false } := rfl
    have hc : ({ obj := .bytes bufferCheckBytes, refcnt := 1,
                 immortal := false } : HeapObject).obj =
        .bytes bufferCheckBytes := rfl
    exact bytes_readonly_and_contig_view_readonly hl hc
  · have hl : bufferCheckInvocation.heap.lookup 12 =
        some { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
               immortal := false } := rfl
    have hc : ({ obj := .memoryView bufferCheckMemoryView, refcnt := 1,
                 immortal := false } : HeapObject).obj =
        .memoryView bufferCheckMemoryView := rfl
    have hd : bufferCheckInvocation.bufferDescriptor? 12 =
        some bufferCheckMemoryViewDescriptor := by decide
    have hro := memoryView_descriptor_readonly (s := bufferCheckInvocation)
      (o := 12) (c := { obj := .memoryView bufferCheckMemoryView, refcnt := 1,
                        immortal := false }) (mv := bufferCheckMemoryView)
      (d := bufferCheckMemoryViewDescriptor) hl hc hd rfl
    rw [hd]
    simp [hro]
  · exact contigRo_export_nonwritable

theorem witness_buffer_resize_active_release :
    let s1 := bufferCheckExportedInvocation
    let s2 := s1.releaseBufferToken 7
    s1.activeExportCount 11 = 1 ∧
      s1.byteArrayResize 11 8 = .error .buffer ∧
      s2.activeExportCount 11 = 0 ∧
      (∃ u, s2.byteArrayResize 11 8 = .ok u ∧
        ∃ c' ba', u.heap.lookup 11 = some c' ∧ c'.obj = .byteArray ba' ∧
          ba'.data.length = 8) ∧
      bufferCheckInvocation.byteArrayResize 14 4 = .error .type := by
  dsimp only
  have hpos : 0 < bufferCheckExportedInvocation.activeExportCount 11 := by
    decide
  have hcount : bufferCheckExportedInvocation.activeExportCount 11 = 1 := by
    decide
  have htok : lookupBufferToken bufferCheckExportedInvocation 7 =
      some bufferCheckByteArrayExport := by
    simp [bufferCheckExportedInvocation, lookupBufferToken, lookupBufferTokenList,
      bufferCheckByteArrayExport]
  have honly : (bufferCheckExportedInvocation.buffers.filter
      (fun x => decide (x.descriptor.dataOwner = 11))).length = 1 := by
    decide
  have hl11 : bufferCheckExportedInvocation.heap.lookup 11 =
      some { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
             immortal := false } := rfl
  have hres := byteArrayResize_succeeds_after_release
    (s := bufferCheckExportedInvocation) (tok := 7) (o := 11)
    (b := bufferCheckByteArrayExport) (n := 8)
    (c := { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
            immortal := false }) (ba := bufferCheckByteArrayData)
    htok rfl rfl (by decide) (by decide) honly hl11 rfl (by right; decide)
  refine ⟨hcount, ?_, hres.1, hres.2, ?_⟩
  · exact byteArrayResize_refused_of_activeExport
      (s := bufferCheckExportedInvocation) (o := 11)
      (c := { obj := .byteArray bufferCheckByteArrayData, refcnt := 3,
              immortal := false })
      (ba := bufferCheckByteArrayData) (n := 8) hl11 rfl hpos
  · have hzero : bufferCheckInvocation.activeExportCount 14 = 0 := by decide
    have hl14 : bufferCheckInvocation.heap.lookup 14 =
        some { obj := .bytes bufferCheckBytes, refcnt := 1, immortal := false } := rfl
    unfold Invocation.byteArrayResize
    rw [if_neg (by omega : ¬ 0 < bufferCheckInvocation.activeExportCount 14)]
    simp [hl14]

theorem witness_buffer_lastReference :
    Invocation.MultiSafe sampleSingletons bufferCheckLastRefErasable ∧
      BufferInvariant bufferCheckLastRefErasable ∧
      (bufferCheckLastRefErasable.releaseBufferToken 9).heap.live 16 = false ∧
      (bufferCheckLastRefErasable.releaseBufferToken 9).heap.lookup 16 = none ∧
      (bufferCheckLastRefErasable.releaseBufferToken 9).owned = [] ∧
      Invocation.MultiSafe sampleSingletons bufferCheckLastRefSurvivable ∧
      BufferInvariant bufferCheckLastRefSurvivable ∧
      (bufferCheckLastRefSurvivable.releaseBufferToken 9).heap.lookup 16 =
        some { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
               immortal := false } ∧
      (bufferCheckLastRefSurvivable.releaseBufferToken 9).heap.live 16 = true ∧
      (bufferCheckLastRefSurvivable.releaseBufferToken 9).owned = [] := by
  have htokE : lookupBufferToken bufferCheckLastRefErasable 9 =
      some bufferCheckLastRefExport := by
    simp [bufferCheckLastRefErasable, lookupBufferToken, lookupBufferTokenList,
      bufferCheckLastRefExport]
  have hownE : bufferCheckLastRefExport.viewObj ∈ bufferCheckLastRefErasable.owned := by
    decide
  have herrE : bufferCheckLastRefExport.viewObj ∉ bufferCheckLastRefErasable.errRefs := by
    decide
  have hliveE : bufferCheckLastRefErasable.heap.live 16 = true := by decide
  have hfalse : (bufferCheckLastRefErasable.releaseBufferToken 9).heap.live 16 =
      false := by
    rw [releaseBufferToken_lastReference htokE hownE herrE hliveE]
    exact ⟨{ obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
             immortal := false }, rfl, rfl, by decide⟩
  have hnone : (bufferCheckLastRefErasable.releaseBufferToken 9).heap.lookup 16 =
      none := by
    unfold Heap.live at hfalse
    cases hlook : (bufferCheckLastRefErasable.releaseBufferToken 9).heap.lookup 16 with
    | none => rfl
    | some _ => simp [hlook] at hfalse
  have hownE' : (bufferCheckLastRefErasable.releaseBufferToken 9).owned = [] := by
    have h := releaseBufferToken_owned (s := bufferCheckLastRefErasable)
      (tok := 9) (b := bufferCheckLastRefExport) htokE
    rw [h]
    decide
  have htokS : lookupBufferToken bufferCheckLastRefSurvivable 9 =
      some bufferCheckLastRefExport := by
    simp [bufferCheckLastRefSurvivable, lookupBufferToken, lookupBufferTokenList,
      bufferCheckLastRefExport]
  have hownS : bufferCheckLastRefExport.viewObj ∈ bufferCheckLastRefSurvivable.owned := by
    decide
  have herrS : bufferCheckLastRefExport.viewObj ∉ bufferCheckLastRefSurvivable.errRefs := by
    decide
  have hlookS : (bufferCheckLastRefSurvivable.releaseBufferToken 9).heap.lookup 16 =
      some { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
             immortal := false } := by
    have h := releaseBufferToken_preserves_other_ref (s := bufferCheckLastRefSurvivable)
      (tok := 9) (b := bufferCheckLastRefExport) htokS hownS herrS
      ⟨{ obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2, immortal := false },
        rfl, by right; decide⟩
    obtain ⟨c, c', hc, hc', hobj, hcEq⟩ := h
    have hlook16 : bufferCheckLastRefSurvivable.heap.lookup 16 =
        some { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2,
               immortal := false } := rfl
    rw [hlook16] at hc
    have hcConcrete : c = { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2,
                            immortal := false } :=
      (Option.some.inj hc).symm
    have hcFinal : c' = { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
                          immortal := false } := by
      rw [hcEq, hcConcrete]
      rfl
    rw [hc', hcFinal]
  have hownS' : (bufferCheckLastRefSurvivable.releaseBufferToken 9).owned = [] := by
    have h := releaseBufferToken_owned (s := bufferCheckLastRefSurvivable)
      (tok := 9) (b := bufferCheckLastRefExport) htokS
    rw [h]
    decide
  refine ⟨?_, ?_, hfalse, hnone, hownE', ?_, ?_, hlookS, ?_, hownS'⟩
  · decide
  · constructor
    · decide
    · intro b hb
      simp [bufferCheckLastRefErasable] at hb
      rcases hb with rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · exact ⟨{ obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
                 immortal := false }, 2, rfl, rfl, by decide, by decide, rfl⟩
  · decide
  · constructor
    · decide
    · intro b hb
      simp [bufferCheckLastRefSurvivable] at hb
      rcases hb with rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · exact ⟨{ obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 2,
                 immortal := false }, 2, rfl, rfl, by decide, by decide, rfl⟩
  · decide

@[reducible] def bufferCheckAcquireSurvivalHeap : Heap :=
  sampleHeap ++
    [(16, { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
            immortal := false })]

@[reducible] def bufferCheckAcquireSurvivalInvocation : Invocation :=
  { heap := bufferCheckAcquireSurvivalHeap, owned := [], borrowed := [],
    err := none }

theorem witness_exportSurvival_acquired_release :
    let s0 := bufferCheckAcquireSurvivalInvocation
    let s1 := s0.acquireBuffer 16 9 PyBUF_CONTIG_RO bufferCheckLastRefDescriptor
    let s2 := s1.releaseBufferToken 9
    Invocation.MultiSafe sampleSingletons s0 ∧
      Invocation.ExportSurvival s1 ∧
      s2.heap.live 16 = true ∧
      ∃ c c' : HeapObject, s1.heap.lookup 16 = some c ∧
        s2.heap.lookup 16 = some c' ∧ c'.obj = c.obj := by
  dsimp only
  let s0 := bufferCheckAcquireSurvivalInvocation
  let s1 := s0.acquireBuffer 16 9 PyBUF_CONTIG_RO bufferCheckLastRefDescriptor
  let s2 := s1.releaseBufferToken 9
  have hmulti0 : Invocation.MultiSafe sampleSingletons s0 := by decide
  have hsurv0 : Invocation.ExportSurvival s0 := by
    intro b hb
    simp [s0, bufferCheckAcquireSurvivalInvocation] at hb
  have hlive0 : s0.heap.live 16 = true := by decide
  have hnotown0 : (16 : ObjId) ∉ s0.owned := by decide
  have hsurv1 : Invocation.ExportSurvival s1 :=
    Invocation.acquireBuffer_exportSurvival (S := sampleSingletons)
      hmulti0 hsurv0 hlive0 hnotown0
  have htok1 : lookupBufferToken s1 9 =
      some { token := 9, viewObj := 16,
             descriptor := bufferCheckLastRefDescriptor,
             flags := PyBUF_CONTIG_RO } := by
    simp [s1, s0, bufferCheckAcquireSurvivalInvocation, Invocation.acquireBuffer,
      Invocation.acquire, lookupBufferToken, lookupBufferTokenList]
  have hown1 : (16 : ObjId) ∈ s1.owned := by
    simp [s1, s0, bufferCheckAcquireSurvivalInvocation, Invocation.acquireBuffer,
      Invocation.acquire]
  obtain ⟨c, c', hc, hc', hobj⟩ :=
    Invocation.releaseBufferToken_cell_survives hsurv1 htok1 hown1
  have hlive2 : s2.heap.live 16 = true := by
    unfold Heap.live
    rw [hc']
    rfl
  exact ⟨hmulti0, hsurv1, hlive2, c, c', hc, hc', hobj⟩

theorem witness_lastRef_requires_exportSurvival :
    Invocation.MultiSafe sampleSingletons bufferCheckLastRefErasable ∧
      BufferInvariant bufferCheckLastRefErasable ∧
      ¬ Invocation.ExportSurvival bufferCheckLastRefErasable := by
  refine ⟨by decide, ?_, ?_⟩
  · constructor
    · decide
    · intro b hb
      simp [bufferCheckLastRefErasable] at hb
      rcases hb with rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · decide
      · exact ⟨{ obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
                 immortal := false }, 2, rfl, rfl, by decide, by decide, rfl⟩
  · intro hsurv
    obtain ⟨c, hlook, hcond⟩ :=
      hsurv bufferCheckLastRefExport
        (by simp [bufferCheckLastRefErasable])
    change bufferCheckLastRefErasable.heap.lookup 16 = some c at hlook
    have hlookConcrete : bufferCheckLastRefErasable.heap.lookup 16 =
        some { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
               immortal := false } := rfl
    rw [hlookConcrete] at hlook
    have hceq : c = { obj := .byteArray ⟨[0x61, 0x62]⟩, refcnt := 1,
                      immortal := false } :=
      (Option.some.inj hlook).symm
    rw [hceq] at hcond
    simp [bufferCheckLastRefExport, List.occurs] at hcond

/-! ### Axiom census -/

#print axioms bufferCheckByteArrayData
#print axioms bufferCheckBytes
#print axioms bufferCheckMemoryView
#print axioms bufferCheckNonContiguousView
#print axioms bufferCheckHeap
#print axioms bufferCheckInvocation
#print axioms bufferCheckByteArrayDescriptor
#print axioms bufferCheckMemoryViewDescriptor
#print axioms bufferCheckNonContiguousDescriptor
#print axioms bufferCheckByteArrayExport
#print axioms bufferCheckExportedInvocation
#print axioms bufferCheckLastRefDescriptor
#print axioms bufferCheckLastRefExport
#print axioms bufferCheckLastRefHeap
#print axioms bufferCheckLastRefErasable
#print axioms bufferCheckLastRefSurvivable
#print axioms witness_byteArray_buffer
#print axioms witness_memoryView_contiguous
#print axioms witness_memoryView_exporter_identity
#print axioms witness_memoryView_noncontiguous
#print axioms witness_bufferLength_exact
#print axioms witness_buffer_acquire_release
#print axioms witness_buffer_double_release
#print axioms witness_buffer_mutability
#print axioms witness_buffer_resize_active_release
#print axioms witness_buffer_lastReference
#print axioms bufferCheckAcquireSurvivalHeap
#print axioms bufferCheckAcquireSurvivalInvocation
#print axioms witness_exportSurvival_acquired_release
#print axioms witness_lastRef_requires_exportSurvival
#print axioms Invocation.ExportSurvival
#print axioms Invocation.ExportSurvival.survives
#print axioms Invocation.acquireBuffer_exportSurvival
#print axioms Invocation.releaseBufferToken_exportSurvival
#print axioms Invocation.releaseBufferToken_cell_survives
#print axioms Invocation.releaseOne_exportSurvival

end Zjson.CPython
