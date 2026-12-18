/-
A raw-payload source image for bytearray and memoryview inputs, and its
one-occurrence release contract.

`C3Model.Mem.ofInvocationBuffers` carries concrete `bytearray` and
heap-resolved `memoryview` payloads, `BufferLength` is exact
(`BufferLength_exact`), and the bytearray and buffer-acquisition C3 contracts
return exact descriptors and pointers.  The former raw-payload residual rows
are all closed: `pyObjectPayloadConstructor`, `bufferLengthExactness`,
`lastReferenceRelease` and `arbitraryC3Pointer`.

For `lastReferenceRelease`, `C3Model.ImageInvariant` carries active-export
survival (`Invocation.ExportSurvival`); acquisition establishes it, token
release preserves it, and an active export's view cell has immortality or a
two-reference margin, so `rawPayload_release_contract` proves that the source
borrow decrement and the token-model release agree on the cell image while the
cell survives (`rawPayloadCellImage_cells`).  The separate counterexample
`C3Model.releaseOne_erases_cell_wall` remains true outside `ImageInvariant`.

For `arbitraryC3Pointer`, the image acquisition returns
`Ptr.bufferPtr d.dataOwner d.offset`, whose raw encoding is derived equal to
`d.ptr = bufferPtrRepr d.dataOwner d.offset`
(`Ptr.rawRepr_bufferPtr`, `C3Model.getBufferPostOk_realization`,
`rawPayload_getBuffer_realization`); the old differing-encoding witness is
retained only as evidence for the two pointer constructors, not a wall.
`arbitraryC3Token` remains closed by the unique-token caller precondition on
`objectGetBuffer` and `bufferRelease`: `BufferTokenProvenance` proves
acquisition preserves a unique ledger and release removes exactly one record
while preserving it; the duplicate-token invocation remains a witness that the
precondition is necessary.

`PayloadSource` still names an explicit byte extent and byte lookup; the
single-allocation `Mem.ofRawPayload` image installs that payload with the
pinned generation and initialized-by-extent bytes.  The module connects the
image to the strengthened bytearray and buffer contracts.
-/
import Zjson.MemoryBridge.C3Model
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.BufferTokenProvenance
import Zjson.CPython.MultiRelease

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-- An explicit raw payload source: byte extent and byte lookup. -/
structure PayloadSource where
  extent : Nat
  byte : Nat → UInt8

/-- The cell holding a raw payload with the supplied reference and borrow
counts; every byte below the extent is initialized. -/
def rawPayloadCell (pl : PayloadSource) (refs borrows : Nat) : Cell :=
  { gen := 0, extent := pl.extent, bytes := pl.byte,
    init := fun i => decide (i < pl.extent), refs := refs, borrows := borrows,
    owner := .cpython }

/-- The pinned pointer naming a raw payload allocation at offset zero. -/
def rawPayloadPtr (id : AllocId) : Ptr :=
  { prov := { id := id, gen := 0 }, offset := 0, width := 1,
    isConst := true, borrowed := false }

/-- A single-allocation M1 image of a raw payload. -/
def Mem.ofRawPayload (id : AllocId) (pl : PayloadSource) (refs borrows : Nat) : Mem :=
  { cells := fun j => if j = id then some (rawPayloadCell pl refs borrows) else none
    gens := fun _ => 0
    nextId := id + 1
    freeList := [] }

theorem ofRawPayload_WF (id : AllocId) (pl : PayloadSource) (refs borrows : Nat) :
    (Mem.ofRawPayload id pl refs borrows).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mem.ofRawPayload]
  · intro j hj; simp [Mem.ofRawPayload] at hj
  · intro j c hc
    unfold Mem.ofRawPayload at hc
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc
      have hce : c = rawPayloadCell pl refs borrows := (Option.some.inj hc).symm
      rw [hce]
      simp [rawPayloadCell, Mem.ofRawPayload]
    · simp [hji] at hc
  · intro j hj; simp [Mem.ofRawPayload] at hj
  · intro j hc
    change j < id + 1
    by_cases hji : j = id
    · rw [hji]; exact Nat.lt_succ_self id
    · unfold Mem.ofRawPayload at hc; simp [hji] at hc
  · intro j hj
    have hne : j ≠ id := by
      intro hji
      rw [hji] at hj
      change id + 1 ≤ id at hj
      exact Nat.not_succ_le_self id hj
    change (if j = id then some (rawPayloadCell pl refs borrows) else none) = none
    simp [hne]

theorem ofRawPayload_cells_some (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) :
    (Mem.ofRawPayload id pl refs borrows).cells id =
      some (rawPayloadCell pl refs borrows) := by
  simp [Mem.ofRawPayload]

private theorem allInitB_rawPayloadCell_aux (pl : PayloadSource) (refs borrows : Nat) :
    ∀ n base, base + n ≤ pl.extent →
      allInitB (rawPayloadCell pl refs borrows) base n = true := by
  intro n
  induction n with
  | zero => intro base _; rfl
  | succ n ih =>
      intro base hle
      simp only [allInitB]
      have hbase : base < pl.extent := by omega
      have hinit : (rawPayloadCell pl refs borrows).init base = true := by
        simp [rawPayloadCell, hbase]
      rw [hinit]
      simp only [Bool.true_and]
      exact ih (base + 1) (by omega)

theorem allInitB_rawPayloadCell (pl : PayloadSource) (refs borrows : Nat) :
    allInitB (rawPayloadCell pl refs borrows) 0 pl.extent = true :=
  allInitB_rawPayloadCell_aux pl refs borrows pl.extent 0 (by omega)

theorem sampleSpanRead_rawPayload (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) :
    sampleSpanRead (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
      some (rawPayloadPtr id, (pl.extent : Int)) := by
  unfold sampleSpanRead
  simp only [rawPayloadPtr]
  simp only [and_true, if_true]
  rw [ofRawPayload_cells_some id pl refs borrows]
  have hall := allInitB_rawPayloadCell pl refs borrows
  have hcond : (rawPayloadCell pl refs borrows).gen = 0 ∧
      allInitB (rawPayloadCell pl refs borrows) 0
        (rawPayloadCell pl refs borrows).extent = true :=
    ⟨rfl, by rw [show (rawPayloadCell pl refs borrows).extent = pl.extent from rfl]; exact hall⟩
  simp [hcond]
  rfl

theorem sampleGetBuffer_rawPayload (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) :
    sampleGetBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
      .ok ⟨rawPayloadPtr id, (pl.extent : Int),
        (Mem.ofRawPayload id pl refs borrows).setCell id
          (addBorrow (rawPayloadCell pl refs borrows))⟩ := by
  unfold sampleGetBuffer
  simp only [rawPayloadPtr]
  simp only [and_true, if_true]
  rw [ofRawPayload_cells_some id pl refs borrows]
  have hall := allInitB_rawPayloadCell pl refs borrows
  have hcond : (rawPayloadCell pl refs borrows).gen = 0 ∧
      allInitB (rawPayloadCell pl refs borrows) 0
        (rawPayloadCell pl refs borrows).extent = true :=
    ⟨rfl, by rw [show (rawPayloadCell pl refs borrows).extent = pl.extent from rfl]; exact hall⟩
  simp [hcond]
  rfl

/-- Bytearray and bytearray-size query contracts over a raw payload image,
matched to a concrete `.byteArray` cell and its exact extent. -/
theorem rawPayload_byteArray_realization {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    {c : HeapObject} {ba : PyByteArray}
    (kind : ObjId → InputKind)
    (hl : s.heap.lookup id = some c) (hc : c.obj = .byteArray ba)
    (hext : pl.extent = ba.data.length)
    (hkind : kind id = .byteArray) :
    let m := Mem.ofRawPayload id pl refs borrows
    let p := rawPayloadPtr id
    (imageOps kind).byteArrayAsStringAndSize m p =
        some (p, (ba.data.length : Int)) ∧
      (byteArrayAsString E).pre s [.obj (some id)] ∧
      (byteArrayAsString E).postOk s [.obj (some id)]
        (.raw (bufferPtrRepr id 0)) [] s ∧
      (byteArraySize E).pre s [.obj (some id)] ∧
      (byteArraySize E).postOk s [.obj (some id)]
        (.int (ba.data.length : Int)) [] s := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := sampleSpanRead_rawPayload id pl refs borrows
    have hop : (imageOps kind).byteArrayAsStringAndSize
        (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
        sampleSpanRead (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) := by
      simp [imageOps, imageOpsWith, hkind, rawPayloadPtr, Ptr.objPtr]
    rw [hop, h, hext]
  · unfold byteArrayAsString
    exact ⟨ba, ⟨c, hl, hc⟩⟩
  · unfold byteArrayAsString
    exact ⟨ba, ⟨c, hl, hc⟩, rfl, rfl, rfl⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨c, hl, hc⟩⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨c, hl, hc⟩, rfl, rfl, rfl⟩

/-- The memoryview `PyObject_GetBuffer` acquisition over the concrete
invocation payload image with descriptor-aware operations.  The backing owner's
offset-carrying pointer is returned and its raw encoding is derived to equal
the descriptor's canonical pointer. -/
theorem rawPayload_getBuffer_realization {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    {mv : PyMemoryView} {d : BufferDescriptor} {tok : Nat}
    (kind : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e) (hmv : e.obj = .memoryView mv)
    (hd : s.bufferDescriptor? id = some d) (hcontig : d.contiguous = true)
    (hnotown : id ∉ s.owned)
    (htok : lookupBufferToken s tok = none)
    (hkind : kind id = .memoryView) :
    let m := Mem.ofInvocationBuffers s views
    let p := Ptr.objPtr id
    ∃ acq : BufferAcquire,
      (imageOpsWith kind (fun o => s.bufferDescriptor? o)).getBuffer m p = .ok acq ∧
      acq.ptr = Ptr.bufferPtr d.dataOwner d.offset ∧
      Ptr.rawRepr acq.ptr = d.ptr ∧
      acq.len = (mv.length : Int) ∧
      acq.after = Mem.ofInvocationBuffers (s.acquire id) (id :: views) ∧
      (objectGetBuffer E).pre s
        [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)] ∧
      (objectGetBuffer E).postOk s
        [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)]
        (.int 0) [.num (d.ptr : Int), .num d.len]
        (s.acquireBuffer id tok PyBUF_CONTIG_RO d) ∧
      (s.acquireBuffer id tok PyBUF_CONTIG_RO d).tokensNodup := by
  dsimp only
  obtain ⟨acq, hget, ⟨hptr, hraw⟩, hlen, hafter, _himg, hpost, _hdlen,
    _hdptr, hpre, hnd⟩ :=
    getBufferPostOk_realization kind hinv hcell hmv hd hcontig hkind hnotown htok
  exact ⟨acq, hget, hptr, hraw, hlen, hafter, hpre, hpost, hnd⟩

/-- One borrow is discharged from the raw payload cell. -/
theorem rawPayload_release_step (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) (hbor : borrows ≠ 0) :
    sampleReleaseBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
      some (Mem.ofRawPayload id pl refs (borrows - 1)) := by
  unfold sampleReleaseBuffer
  simp only [rawPayloadPtr]
  rw [ofRawPayload_cells_some id pl refs borrows]
  simp only [rawPayloadCell, hbor, true_and]
  rw [if_pos hbor]
  congr 1
  rw [Mem.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl⟩
  funext j
  by_cases hji : j = id
  · subst hji
    simp [Mem.setCell, Mem.ofRawPayload, rawPayloadCell, subBorrow]
  · simp [Mem.setCell, Mem.ofRawPayload, hji]

theorem rawPayload_release_step_wf (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) :
    (Mem.ofRawPayload id pl refs (borrows - 1)).WF :=
  ofRawPayload_WF id pl refs (borrows - 1)

/-- A cell-image correspondence between an invocation payload image cell at
`id` and a raw `PayloadSource` image with the supplied reference and borrow
counts. -/
def RawPayloadCellImage (s : Invocation) (views : List ObjId)
    (id : ObjId) (pl : PayloadSource) (refs borrows : Nat) : Prop :=
  ∃ e : HeapObject, s.heap.lookup id = some e ∧
    s.payloadExtentOf id e = pl.extent ∧
    (∀ i, s.payloadByteOf id e i = pl.byte i) ∧
    refs = s.referenceCountMulti id - views.occurs id ∧
    borrows = views.occurs id

theorem rawPayloadCellImage_cells {s : Invocation} {views : List ObjId}
    {id : ObjId} {pl : PayloadSource} {refs borrows : Nat}
    (h : RawPayloadCellImage s views id pl refs borrows) :
    (Mem.ofInvocationBuffers s views).cells id =
      some (rawPayloadCell pl refs borrows) := by
  obtain ⟨e, hlook, hext, hbyte, hrefs, hborrows⟩ := h
  rw [ofInvocationBuffers_cells_some hlook]
  simp only [Option.some.injEq]
  rw [Cell.mk.injEq]
  refine ⟨rfl, hext, ?_, ?_, hrefs.symm, hborrows.symm, rfl⟩
  · funext i
    exact hbyte i
  · funext i
    unfold Invocation.payloadInitOf rawPayloadCell
    rw [hext]

/-- The release contract relates the raw payload image cell and the invocation
payload image cell: under active-export survival the released view cell
survives, the image cell agrees with `rawPayloadCell pl refs (borrows - 1)`,
and uniqueness of the active token removes exactly the matching record. -/
theorem rawPayload_release_contract {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId}
    {pl : PayloadSource} {refs borrows : Nat}
    {tok : Int} {b : BufferExport} {kindOf : ObjId → InputKind}
    (hinv : ImageInvariant S s views)
    (hraw : RawPayloadCellImage s views id pl refs borrows)
    (hview : b.viewObj = id)
    (hnonneg : 0 ≤ tok)
    (htok : lookupBufferToken s tok.toNat = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs)
    (hbor : borrows ≠ 0) :
    let mRaw := Mem.ofRawPayload id pl refs borrows
    let mInv := Mem.ofInvocationBuffers s views
    let s' := s.releaseBufferToken tok.toNat
    let views' := views.removeFirstOwned id
    ∃ mInv' : Mem,
      sampleReleaseBuffer mRaw (rawPayloadPtr id) =
        some (Mem.ofRawPayload id pl refs (borrows - 1)) ∧
      (imageOps kindOf).releaseBuffer mInv (Ptr.objPtr id) = some mInv' ∧
      mInv' = Mem.ofInvocationBuffers s' views' ∧
      mInv'.cells id = some (rawPayloadCell pl refs (borrows - 1)) ∧
      s'.heap.lookup id ≠ none ∧
      ImageInvariant S s' views' ∧
      (bufferReleaseOne E).pre s [.num tok] ∧
      (bufferReleaseOne E).postOk s [.num tok] .null [] s' ∧
      s'.tokensNodup ∧
      (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
      b ∉ s'.buffers ∧
      s'.buffers = s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) ∧
      (∀ b' ∈ s.buffers, b' ≠ b → b' ∈ s'.buffers) ∧
      s'.owned = s.owned.removeFirstOwned b.viewObj ∧
      s'.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1 := by
  dsimp only
  obtain ⟨e, hlook, hext, hbyte, hrefs, hborrows⟩ := hraw
  have hviewsPos : 0 < views.occurs id := by
    rw [← hborrows]
    exact Nat.pos_of_ne_zero hbor
  have hviewsMem : id ∈ views := by
    by_cases hm : id ∈ views
    · exact hm
    · have hz := List.occurs_eq_zero_of_not_mem hm
      omega
  have hmemOwn : id ∈ s.owned := by
    rw [← hview]
    exact hown
  have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2.1 id
  have hbMem : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  obtain ⟨c, hlookc, hsurvB⟩ :=
    Invocation.ExportSurvival.survives hinv.2.2.2 hbMem hown
  have hsurv : e.immortal = true ∨ 2 ≤ e.refcnt := by
    rw [hview] at hlookc
    rw [hlook] at hlookc
    have hce : c = e := (Option.some.inj hlookc).symm
    rw [hce] at hsurvB
    exact hsurvB
  have hrawCells : (Mem.ofInvocationBuffers s views).cells id =
      some (rawPayloadCell pl refs borrows) :=
    rawPayloadCellImage_cells ⟨e, hlook, hext, hbyte, hrefs, hborrows⟩
  let cellOld : Cell :=
    { gen := 0, extent := s.payloadExtentOf id e,
      bytes := s.payloadByteOf id e, init := s.payloadInitOf id e,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellEqRaw : cellOld = rawPayloadCell pl refs borrows := by
    rw [Cell.mk.injEq]
    refine ⟨rfl, hext, ?_, ?_, hrefs.symm, hborrows.symm, rfl⟩
    · funext i
      exact hbyte i
    · funext i
      unfold Invocation.payloadInitOf rawPayloadCell
      rw [hext]
  have hsubEq : subBorrow (rawPayloadCell pl refs borrows) = subBorrow cellOld :=
    congrArg subBorrow hcellEqRaw.symm
  have hreleaseSet :
      (Mem.ofInvocationBuffers s views).setCell id
        (subBorrow (rawPayloadCell pl refs borrows)) =
      Mem.ofInvocationBuffers (s.releaseBufferToken tok.toNat)
        (views.removeFirstOwned id) := by
    rw [hsubEq]
    simpa [cellOld] using
      ofInvocationBuffers_releaseBufferToken_eq hlook htok hview hviewsMem
        hmemOwn hcorr hsurv
  have hsampleInv : sampleReleaseBuffer (Mem.ofInvocationBuffers s views)
      (Ptr.objPtr id) =
      some ((Mem.ofInvocationBuffers s views).setCell id
        (subBorrow (rawPayloadCell pl refs borrows))) := by
    unfold sampleReleaseBuffer Ptr.objPtr
    dsimp only
    rw [hrawCells]
    simp only [rawPayloadCell]
    rw [if_pos (by simp [hbor])]
  have hrelInv : (imageOps kindOf).releaseBuffer (Mem.ofInvocationBuffers s views)
      (Ptr.objPtr id) =
      some (Mem.ofInvocationBuffers (s.releaseBufferToken tok.toNat)
        (views.removeFirstOwned id)) := by
    change sampleReleaseBuffer (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) = _
    rw [hsampleInv, hreleaseSet]
  obtain ⟨e', hlookDrop, hobj'⟩ :=
    Heap.lookup_dropEdge_survive_buffer hlook hsurv
  have hlookS' : (s.releaseBufferToken tok.toNat).heap.lookup id = some e' := by
    rw [releaseBufferToken_heap htok, hview]
    exact hlookDrop
  have hcellsInv' :
      (Mem.ofInvocationBuffers (s.releaseBufferToken tok.toNat)
        (views.removeFirstOwned id)).cells id =
        some (rawPayloadCell pl refs (borrows - 1)) := by
    rw [← hreleaseSet]
    simp [Mem.setCell, subBorrow, rawPayloadCell]
  have himgTok : ImageInvariant S (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id) := by
    refine ⟨releaseBufferToken_multiSafe hinv.1 htok hown herr, ?_, ?_, ?_⟩
    · intro j
      change (views.removeFirstOwned id).occurs j ≤
        (s.releaseBufferToken tok.toNat).owned.occurs j
      rw [releaseBufferToken_owned htok, hview]
      by_cases hji : j = id
      · subst hji
        rw [List.occurs_removeFirstOwned hviewsMem,
          List.occurs_removeFirstOwned hmemOwn]
        have hle := hinv.2.1 j
        omega
      · rw [List.occurs_removeFirstOwned_of_ne (l := views) (o := id) (x := j) hji,
          List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id) (x := j) hji]
        exact hinv.2.1 j
    · exact releaseBufferToken_preserves_tokensNodup hinv.2.2.1
    · exact Invocation.releaseBufferToken_exportSurvival hinv.2.2.2 htok hown
  have hpreR : (bufferReleaseOne E).pre s [.num tok] := by
    unfold bufferReleaseOne
    exact ⟨hnonneg, hinv.2.2.1, b, htok, hown, herr⟩
  have hpostR : (bufferReleaseOne E).postOk s [.num tok] .null []
      (s.releaseBufferToken tok.toNat) := by
    unfold bufferReleaseOne
    exact ⟨hnonneg, b, htok, hown, herr, rfl, rfl, rfl⟩
  have hex := bufferRelease_exact_single_record hinv.2.2.1 htok hown
  refine ⟨Mem.ofInvocationBuffers (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id),
    rawPayload_release_step id pl refs borrows hbor,
    hrelInv, rfl, hcellsInv', ?_, himgTok, hpreR, hpostR, ?_,
    hex.1, hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.1⟩
  · show (s.releaseBufferToken tok.toNat).heap.lookup id ≠ none
    rw [hlookS']
    simp
  · exact releaseBufferToken_preserves_tokensNodup hinv.2.2.1

/-- The former raw-payload residual gap identifiers `lastReferenceRelease` and
`arbitraryC3Pointer`, retained as documented names for the closed gaps.  The
manifest `rawPayloadResidualWalls` is intentionally empty: active-export
survival and the descriptor-aware pointer realization discharge both gaps in
`C3Model`/`RawPayloadBridge`. -/
inductive RawPayloadResidualWall where
  | lastReferenceRelease
  | arbitraryC3Pointer
deriving Repr, DecidableEq

def rawPayloadResidualWalls : List RawPayloadResidualWall := []

theorem rawPayloadResidualWalls_length :
    rawPayloadResidualWalls.length = 0 := by decide

/-- The two pointer encodings still differ: the view object itself
(`Ptr.rawRepr (Ptr.objPtr 10)`) versus the backing owner at accumulated offset 1
(`bufferPtrRepr 9 1`).  This is why the realization uses the descriptor-aware
`Ptr.bufferPtr`; the concrete memoryview descriptor is instantiated in
`R4bChecks.witness_c3_payload_bridge`. -/
theorem arbitraryC3Pointer_witness :
    Ptr.rawRepr (Ptr.objPtr 10) ≠ bufferPtrRepr 9 1 := by decide

/-- A buffer export record carrying token 7 and viewing object 9. -/
def arbitraryTokenExport₁ : BufferExport :=
  { token := 7, viewObj := 9,
    descriptor := { dataOwner := 9, offset := 0, ptr := bufferPtrRepr 9 0,
                    len := 0, readonly := true, contiguous := true },
    flags := PyBUF_CONTIG_RO }

/-- A second buffer export record also carrying token 7 and viewing object 10. -/
def arbitraryTokenExport₂ : BufferExport :=
  { token := 7, viewObj := 10,
    descriptor := { dataOwner := 10, offset := 0, ptr := bufferPtrRepr 10 0,
                    len := 0, readonly := true, contiguous := true },
    flags := PyBUF_CONTIG_RO }

/-- An invocation whose ledger holds two export records with the same token. -/
def arbitraryTokenInvocation : Invocation :=
  { heap := [], owned := [9, 10], borrowed := [], err := none,
    buffers := [arbitraryTokenExport₁, arbitraryTokenExport₂] }

/-- The duplicate-token witness excluded by the strengthened unique-token
contract precondition: a token shared by two ledger records would drop both
records on release while discharging only the first record's view object. -/
theorem arbitraryC3Token_witness :
    lookupBufferToken arbitraryTokenInvocation 7 = some arbitraryTokenExport₁ ∧
      arbitraryTokenExport₂ ∈ arbitraryTokenInvocation.buffers ∧
      arbitraryTokenExport₂.token = 7 ∧
      (arbitraryTokenInvocation.releaseBufferToken 7).buffers = [] ∧
      (arbitraryTokenInvocation.releaseBufferToken 7).owned = [10] ∧
      (arbitraryTokenInvocation.releaseBufferToken 7).owned.occurs 10 = 1 := by
  decide

/-- The raw-payload image itself always retains the payload cell when one
borrow is released, contrasting with the counterexample
`C3Model.releaseOne_erases_cell_wall` outside `ImageInvariant`. -/
theorem rawPayload_release_preserves_cell (id : AllocId) (pl : PayloadSource)
    (refs borrows : Nat) :
    ∃ c : Cell, (Mem.ofRawPayload id pl refs (borrows - 1)).cells id = some c :=
  ⟨rawPayloadCell pl refs (borrows - 1),
    ofRawPayload_cells_some id pl refs (borrows - 1)⟩

/-- Four-byte witness payload. -/
def witnessRawPayloadSource : PayloadSource :=
  { extent := 4, byte := fun i =>
      if i = 0 then 0x61 else if i = 1 then 0x62 else
        if i = 2 then 0x63 else 0x64 }

/-- Concrete four-byte raw payload: image, span, acquisition and release. -/
theorem witness_rawPayload_four :
    (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1).WF ∧
      (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1).cells 9 =
        some (rawPayloadCell witnessRawPayloadSource 1 1) ∧
      sampleSpanRead (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
          (rawPayloadPtr 9) = some (rawPayloadPtr 9, 4) ∧
      sampleGetBuffer (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
          (rawPayloadPtr 9) =
        .ok ⟨rawPayloadPtr 9, 4,
          (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1).setCell 9
            (addBorrow (rawPayloadCell witnessRawPayloadSource 1 1))⟩ ∧
      sampleReleaseBuffer (Mem.ofRawPayload 9 witnessRawPayloadSource 1 1)
          (rawPayloadPtr 9) = some (Mem.ofRawPayload 9 witnessRawPayloadSource 1 0) := by
  refine ⟨ofRawPayload_WF 9 witnessRawPayloadSource 1 1,
    ofRawPayload_cells_some 9 witnessRawPayloadSource 1 1, ?_, ?_, ?_⟩
  · simpa [witnessRawPayloadSource] using
      sampleSpanRead_rawPayload 9 witnessRawPayloadSource 1 1
  · simpa [witnessRawPayloadSource] using
      sampleGetBuffer_rawPayload 9 witnessRawPayloadSource 1 1
  · simpa [witnessRawPayloadSource] using
      rawPayload_release_step 9 witnessRawPayloadSource 1 1 (by decide)

end Zjson.MemoryBridge
