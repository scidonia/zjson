/-
A raw-payload source image for bytearray and memoryview inputs, and its
one-occurrence release contract.

`C3Model.Mem.ofInvocationBuffers` carries concrete `bytearray` and
heap-resolved `memoryview` payloads, `BufferLength` is exact
(`BufferLength_exact`), and the bytearray and buffer-acquisition C3 contracts
return exact descriptors and pointers.  Two former raw-payload residual rows
are therefore closed: `pyObjectPayloadConstructor` and
`bufferLengthExactness`.

Two residual walls remain.  `lastReferenceRelease` is the M1 release gap: the
source `sampleReleaseBuffer` decrements only the cell's borrow count, while the
CPython token model's `releaseBufferToken`/`releaseOne` erases a last-reference
cell through `Heap.dropEdge`; `C3Model.releaseOne_erases_cell_wall` and
`rawPayload_release_preserves_cell` witness the two incompatible transitions on
the same concrete state, and closing this row requires rewriting the M1
`Mem`/`Cell` release semantics and the image proofs that depend on them.
`arbitraryC3Pointer` is the pointer-correspondence gap for memoryview slices:
`C3Model.getBufferPostOk_realization` returns the image pointer `Ptr.objPtr id`
while the CPython post returns `d.ptr = bufferPtrRepr d.dataOwner d.offset`, and
`rawPayload_getBuffer_realization` assumes the equality `hptr` rather than
deriving it; for a view backed by an exporter at a nonzero offset the two
encodings differ (`arbitraryC3Pointer_witness`), so no faithful pointer
correspondence is claimed.  The former `arbitraryC3Token` gap is closed by the
unique-token caller precondition on `objectGetBuffer` and `bufferRelease`:
`BufferTokenProvenance` proves acquisition preserves a unique ledger and
release removes exactly one record while preserving it; the duplicate-token
invocation remains a witness that the precondition is necessary.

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
      simp [imageOps, hkind, rawPayloadPtr, Ptr.objPtr]
    rw [hop, h, hext]
  · unfold byteArrayAsString
    exact ⟨ba, ⟨c, hl, hc⟩⟩
  · unfold byteArrayAsString
    exact ⟨ba, ⟨c, hl, hc⟩, rfl, rfl, rfl⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨c, hl, hc⟩⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨c, hl, hc⟩, rfl, rfl, rfl⟩

/-- The memoryview `PyObject_GetBuffer` acquisition over a raw payload image,
matched to a concrete `.memoryView` cell, its resolved descriptor and a fresh
token, with `PyBUF_CONTIG_RO`.  The pointer equality `hptr` is assumed, not
derived: the image pointer is `rawPayloadPtr id` while the resolved descriptor
points into its backing owner at an accumulated offset, which is the residual
`arbitraryC3Pointer` wall. -/
theorem rawPayload_getBuffer_realization {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    {c : HeapObject} {mv : PyMemoryView} {d : BufferDescriptor} {tok : Nat}
    (kind : ObjId → InputKind)
    (hl : s.heap.lookup id = some c) (hc : c.obj = .memoryView mv)
    (hd : s.bufferDescriptor? id = some d) (hcontig : d.contiguous = true)
    (hptr : d.ptr = Ptr.rawRepr (rawPayloadPtr id))
    (hlen : d.len = (pl.extent : Int))
    (hlive : s.heap.live id = true)
    (hnotown : id ∉ s.owned)
    (htok : lookupBufferToken s tok = none)
    (hnd : s.tokensNodup)
    (hkind : kind id = .memoryView) :
    let m := Mem.ofRawPayload id pl refs borrows
    let p := rawPayloadPtr id
    ∃ acq : BufferAcquire,
      (imageOps kind).getBuffer m p = .ok acq ∧
        acq.ptr = p ∧ acq.len = (pl.extent : Int) ∧
        acq.after = m.setCell id (addBorrow (rawPayloadCell pl refs borrows)) ∧
        (objectGetBuffer E).pre s
          [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)] ∧
        d.ptr = Ptr.rawRepr p ∧ d.len = (pl.extent : Int) ∧
        (objectGetBuffer E).postOk s
          [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)]
          (.int 0) [.num (d.ptr : Int), .num d.len]
          (s.acquireBuffer id tok PyBUF_CONTIG_RO d) ∧
        (s.acquireBuffer id tok PyBUF_CONTIG_RO d).tokensNodup := by
  dsimp only
  refine ⟨⟨rawPayloadPtr id, (pl.extent : Int),
      (Mem.ofRawPayload id pl refs borrows).setCell id
        (addBorrow (rawPayloadCell pl refs borrows))⟩, ?_, rfl, rfl, rfl, ?_, hptr, hlen,
        ?_, ?_⟩
  · have h := sampleGetBuffer_rawPayload id pl refs borrows
    have hop : (imageOps kind).getBuffer (Mem.ofRawPayload id pl refs borrows)
        (rawPayloadPtr id) =
        sampleGetBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) := by
      simp [imageOps, hkind, rawPayloadPtr, Ptr.objPtr]
    rw [hop, h]
  · unfold objectGetBuffer
    refine ⟨Int.natCast_nonneg tok, hnd, hlive, hnotown, rfl, ?_⟩
    have htokNat : ((tok : Int)).toNat = tok := by simp
    rw [htokNat]
    exact htok
  · unfold objectGetBuffer
    refine ⟨Int.natCast_nonneg tok, rfl, d, hd, hcontig, rfl, rfl, ?_⟩
    have htokNat : ((tok : Int)).toNat = tok := by simp
    have hflagsNat : ((PyBUF_CONTIG_RO : Int)).toNat = PyBUF_CONTIG_RO := by decide
    rw [htokNat, hflagsNat]
  · exact acquireBuffer_preserves_tokensNodup (s := s) (o := id) (tok := tok)
      (flags := PyBUF_CONTIG_RO) (d := d) hnd htok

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

/-- The token-addressed CPython release contract alongside the raw-cell borrow
decrement.  The `Mem.ofRawPayload` image and the `Invocation` transition are
parallel conjunctions; no heap-image correspondence between `s` and the raw
payload image is claimed.  Under the unique-token ledger precondition, the
token release removes exactly the matching export record and preserves the
remaining records. -/
theorem rawPayload_release_contract {S : Singletons} {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    {tok : Int} {b : BufferExport}
    (hs : Invocation.MultiSafe S s) (hnonneg : 0 ≤ tok) (hnd : s.tokensNodup)
    (htok : lookupBufferToken s tok.toNat = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs)
    (hbor : borrows ≠ 0) :
    sampleReleaseBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
        some (Mem.ofRawPayload id pl refs (borrows - 1)) ∧
      Invocation.MultiSafe S (s.releaseBufferToken tok.toNat) ∧
      (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
      b ∈ s.buffers ∧
      b ∉ (s.releaseBufferToken tok.toNat).buffers ∧
      (s.releaseBufferToken tok.toNat).buffers =
        s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) ∧
      (∀ b' ∈ s.buffers, b' ≠ b →
        b' ∈ (s.releaseBufferToken tok.toNat).buffers) ∧
      (s.releaseBufferToken tok.toNat).owned = s.owned.removeFirstOwned b.viewObj ∧
      (s.releaseBufferToken tok.toNat).owned.occurs b.viewObj =
        s.owned.occurs b.viewObj - 1 ∧
      (bufferReleaseOne E).pre s [.num tok] ∧
      (bufferReleaseOne E).postOk s [.num tok] .null []
        (s.releaseBufferToken tok.toNat) ∧
      (s.releaseBufferToken tok.toNat).tokensNodup := by
  have hex := bufferRelease_exact_single_record hnd htok hown
  refine ⟨rawPayload_release_step id pl refs borrows hbor, ?_, hex.1, hex.2.1,
    hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.1, ?_, ?_, releaseBufferToken_preserves_tokensNodup hnd⟩
  · exact releaseBufferToken_multiSafe (S := S) hs htok hown herr
  · unfold bufferReleaseOne
    exact ⟨hnonneg, hnd, b, htok, hown, herr⟩
  · unfold bufferReleaseOne
    exact ⟨hnonneg, b, htok, hown, herr, rfl, rfl, rfl⟩

/-- Residual walls: the M1 last-reference release gap and the memoryview
pointer-correspondence gap. -/
inductive RawPayloadResidualWall where
  | lastReferenceRelease
  | arbitraryC3Pointer
deriving Repr, DecidableEq

def rawPayloadResidualWalls : List RawPayloadResidualWall :=
  [ .lastReferenceRelease, .arbitraryC3Pointer ]

theorem rawPayloadResidualWalls_nonempty :
    rawPayloadResidualWalls.length = 2 := by decide

/-- The `arbitraryC3Pointer` wall witness: the two encodings
`Ptr.rawRepr (Ptr.objPtr 10)` (the view object itself) and
`bufferPtrRepr 9 1` (backing owner 9 at accumulated offset 1) differ; the
concrete memoryview 10 descriptor is instantiated in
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
borrow is released, contrasting with the last-reference C3 wall
`C3Model.releaseOne_erases_cell_wall` that erases the invocation cell. -/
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
