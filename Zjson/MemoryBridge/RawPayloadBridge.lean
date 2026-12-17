/-
A raw-payload source image for bytearray and memoryview inputs, and its
one-occurrence release contract.

`C3Model` builds the payload image from `PyObject.payloadExtent`, so bytearray
and memoryview inputs are represented by their `BufferLength` relation and the
raw byte payload itself has no image source.  `PayloadSource` names an explicit
byte extent and byte lookup; `Mem.ofRawPayload` installs that payload at one
allocation id with the pinned generation and initialized-by-extent bytes.  The
module proves the image's well-formedness, readable span and buffer
acquisition, the bytearray query contracts, and the borrow-decrement release
step, and records the residual PyObject/last-reference walls.
-/
import Zjson.MemoryBridge.C3Model
import Zjson.MemoryBridge.InputBuffer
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

/-- Bytearray and bytearray-size query contracts over a raw payload image. -/
theorem rawPayload_byteArray_realization {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    (kind : ObjId → InputKind)
    (hlive : s.heap.live id = true)
    (hblen : BufferLength s id (pl.extent : Int))
    (hkind : kind id = .byteArray) :
    let m := Mem.ofRawPayload id pl refs borrows
    let p := rawPayloadPtr id
    (imageOps kind).byteArrayAsStringAndSize m p = some (p, (pl.extent : Int)) ∧
      (byteArrayAsString E).pre s [.obj (some id)] ∧
      (byteArrayAsString E).postOk s [.obj (some id)] (.raw (Ptr.rawRepr p)) [] s ∧
      (byteArraySize E).pre s [.obj (some id)] ∧
      (byteArraySize E).postOk s [.obj (some id)] (.int (pl.extent : Int)) [] s := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := sampleSpanRead_rawPayload id pl refs borrows
    have hop : (imageOps kind).byteArrayAsStringAndSize
        (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
        sampleSpanRead (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) := by
      simp [imageOps, hkind, rawPayloadPtr, Ptr.objPtr]
    rw [hop, h]
  · unfold byteArrayAsString
    exact ⟨hlive, pl.extent, hblen⟩
  · unfold byteArrayAsString
    exact ⟨Ptr.rawRepr (rawPayloadPtr id), rfl, rfl⟩
  · unfold byteArraySize
    exact ⟨hlive, pl.extent, hblen⟩
  · unfold byteArraySize
    exact ⟨pl.extent, hblen, rfl, rfl⟩

/-- The memoryview `PyObject_GetBuffer` acquisition over a raw payload image. -/
theorem rawPayload_getBuffer_realization {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    (kind : ObjId → InputKind)
    (hlive : s.heap.live id = true)
    (hnotown : id ∉ s.owned)
    (hblen : BufferLength s id (pl.extent : Int))
    (hkind : kind id = .memoryView) :
    let m := Mem.ofRawPayload id pl refs borrows
    let p := rawPayloadPtr id
    ∃ acq : BufferAcquire,
      (imageOps kind).getBuffer m p = .ok acq ∧
        acq.ptr = p ∧ acq.len = (pl.extent : Int) ∧
        acq.after = m.setCell id (addBorrow (rawPayloadCell pl refs borrows)) ∧
        (objectGetBuffer E).pre s [.obj (some id), .num 0, .num 0] ∧
        (objectGetBuffer E).postOk s [.obj (some id), .num 0, .num 0]
          (.int 0) [.num (Ptr.rawRepr p), .num (pl.extent : Int)] (s.acquire id) := by
  dsimp only
  refine ⟨⟨rawPayloadPtr id, (pl.extent : Int),
      (Mem.ofRawPayload id pl refs borrows).setCell id
        (addBorrow (rawPayloadCell pl refs borrows))⟩, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · have h := sampleGetBuffer_rawPayload id pl refs borrows
    have hop : (imageOps kind).getBuffer (Mem.ofRawPayload id pl refs borrows)
        (rawPayloadPtr id) =
        sampleGetBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) := by
      simp [imageOps, hkind, rawPayloadPtr, Ptr.objPtr]
    rw [hop, h]
  · unfold objectGetBuffer
    exact ⟨hlive, hnotown⟩
  · unfold objectGetBuffer
    exact ⟨(pl.extent : Int), Ptr.rawRepr (rawPayloadPtr id), hblen, rfl, rfl, rfl⟩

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

/-- The one-occurrence CPython release contract alongside the raw-cell borrow
decrement. The `Mem.ofRawPayload` image and the `Invocation` transition are
parallel conjunctions; no heap-image correspondence between `s` and the raw
payload image is claimed. -/
theorem rawPayload_release_contract {S : Singletons} {E : Env} {s : Invocation}
    {id : AllocId} {pl : PayloadSource} {refs borrows : Nat}
    (hs : Invocation.MultiSafe S s)
    (howned : id ∈ s.owned) (herr : id ∉ s.errRefs)
    (hbor : borrows ≠ 0) :
    sampleReleaseBuffer (Mem.ofRawPayload id pl refs borrows) (rawPayloadPtr id) =
        some (Mem.ofRawPayload id pl refs (borrows - 1)) ∧
      Invocation.MultiSafe S (s.releaseOne id) ∧
      (bufferReleaseOne E).postOk s [.num 0] .null [] (s.releaseOne id) := by
  refine ⟨rawPayload_release_step id pl refs borrows hbor, ?_, ?_⟩
  · exact Invocation.releaseOne_multiSafe (S := S) hs howned herr
  · unfold bufferReleaseOne
    exact ⟨id, howned, herr, rfl, rfl⟩

/-- Residual walls: the explicit payload image does not turn the CPython model's
bytearray/memoryview payload or last-reference release into a closed contract. -/
inductive RawPayloadResidualWall where
  | pyObjectPayloadConstructor
  | bufferLengthExactness
  | lastReferenceRelease
  | arbitraryC3Pointer
  | arbitraryC3Token
deriving Repr, DecidableEq

def rawPayloadResidualWalls : List RawPayloadResidualWall :=
  [ .pyObjectPayloadConstructor, .bufferLengthExactness,
    .lastReferenceRelease, .arbitraryC3Pointer, .arbitraryC3Token ]

theorem rawPayloadResidualWalls_nonempty :
    rawPayloadResidualWalls.length = 5 := by decide

/-- The model has no bytearray or memoryview payload constructor: an object
with a positive payload extent is a `bytes` or `str` value.  This is the exact
structural content of the `pyObjectPayloadConstructor` residual wall. -/
theorem pyObject_payloadExtent_source_shape (obj : PyObject) :
    (∃ b, obj = .bytes b) ∨ (∃ st, obj = .str st) ∨ obj.payloadExtent = 0 := by
  cases obj <;> simp [PyObject.payloadExtent]

/-- `BufferLength` is not exact for a non-`bytes` cell: the same live dict cell
admits two different reported lengths.  This is the exact content of the
`bufferLengthExactness` residual wall. -/
theorem bufferLength_nonExact_wall :
    ∃ (s : Invocation) (o : ObjId) (c : HeapObject),
      s.heap.lookup o = some c ∧ c.obj = .dict [] ∧
        BufferLength s o 0 ∧ BufferLength s o 7 := by
  let c : HeapObject := { obj := .dict [], refcnt := 1, immortal := false }
  refine ⟨{ heap := [(0, c)], owned := [], borrowed := [], err := none },
    0, c, rfl, rfl, ?_, ?_⟩ <;>
    simp [BufferLength, Heap.lookup, c]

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
