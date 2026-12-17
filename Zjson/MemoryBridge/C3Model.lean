/-
The Invocation-to-Mem payload image, the `imageOps` input boundary, and the
C3 post-state realization theorems over the shipped input path.

`Mem.ofInvocationPayload` replaces the extent-1 / zero-byte image of
`Mem.ofInvocation` with payload extents, initialized payload bytes, a
multiplicity-aware refcount lower bound and an explicit active-view borrow
ledger.  The module records the exact model gap for a last-reference release:
`releaseOne` erases the heap cell while the source `releaseBuffer` decrements
only the cell's borrow count.

`Zjson.CPython.PyObject` has no bytearray or memoryview payload constructor
or kind, so bytearray and memoryview realizations use a live object with
`BufferLength`; that remaining model payload wall is also recorded in
`R4bChecks`.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.C3Interface
import Zjson.CPython.Multiplicity
import Zjson.CPython.MultiRelease
import Zjson.CPython.Api
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.CPython

open LeanLLVM.JSON

/-- RFC 3629 UTF-8 encoding of one code point. -/
def utf8CodePointBytes (c : Nat) : List UInt8 :=
  if c ≤ 0x7F then
    [UInt8.ofNat c]
  else if c ≤ 0x7FF then
    [UInt8.ofNat (0xC0 ||| (c >>> 6)),
     UInt8.ofNat (0x80 ||| (c &&& 0x3F))]
  else if c ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 ||| (c >>> 12)),
     UInt8.ofNat (0x80 ||| ((c >>> 6) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| (c &&& 0x3F))]
  else
    [UInt8.ofNat (0xF0 ||| (c >>> 18)),
     UInt8.ofNat (0x80 ||| ((c >>> 12) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| ((c >>> 6) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| (c &&& 0x3F))]

/-- The UTF-8 byte list of a model string. -/
def PyStr.utf8ByteList (s : PyStr) : List UInt8 :=
  s.codePoints.flatMap utf8CodePointBytes

private theorem utf8CodePointBytes_length (c : Nat) :
    (utf8CodePointBytes c).length = PyStr.codePointWidth c := by
  by_cases h1 : c ≤ 0x7F
  · simp [utf8CodePointBytes, PyStr.codePointWidth, h1]
  · by_cases h2 : c ≤ 0x7FF
    · simp [utf8CodePointBytes, PyStr.codePointWidth, h1, h2]
    · by_cases h3 : c ≤ 0xFFFF
      · simp [utf8CodePointBytes, PyStr.codePointWidth, h1, h2, h3]
      · simp [utf8CodePointBytes, PyStr.codePointWidth, h1, h2, h3]

theorem PyStr.utf8ByteList_length (s : PyStr) :
    s.utf8ByteList.length = s.utf8Length := by
  unfold PyStr.utf8ByteList PyStr.utf8Length
  induction s.codePoints with
  | nil => simp
  | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [utf8CodePointBytes_length c, ih]

/-- Payload byte extent of a Python object. -/
def PyObject.payloadExtent : PyObject → Nat
  | .bytes b => b.size
  | .str s => s.utf8Length
  | _ => 0

/-- Payload byte lookup of a Python object. -/
def PyObject.payloadByte : PyObject → Nat → UInt8
  | .bytes b, i => (b[i]?).getD 0
  | .str s, i => (s.utf8ByteList[i]?).getD 0
  | _, _ => 0

/-- Payload initialization map of a Python object. -/
def PyObject.payloadInit (o : PyObject) (i : Nat) : Bool :=
  decide (i < o.payloadExtent)

end Zjson.CPython

namespace Zjson.Theory.ZigSubset.MemoryModel

open Zjson.Core (AllocId)
open Zjson.CPython

/-- The M1 image of an invocation with paylaod extents and bytes, a
multiplicity-aware reference count, and active-view borrows. -/
def Mem.ofInvocationPayload (s : Invocation) (views : List ObjId) : Mem :=
  { cells := fun id =>
      (s.heap.lookup id).map (fun e =>
        { gen := 0
          extent := e.obj.payloadExtent
          bytes := e.obj.payloadByte
          init := e.obj.payloadInit
          refs := s.referenceCountMulti id - views.occurs id
          borrows := views.occurs id
          owner := .cpython })
    gens := fun _ => 0
    nextId := heapNextId s.heap
    freeList := [] }

theorem ofInvocationPayload_WF (s : Invocation) (views : List ObjId) :
    (Mem.ofInvocationPayload s views).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mem.ofInvocationPayload]
  · intro id hid
    simp [Mem.ofInvocationPayload] at hid
  · intro id c hc
    unfold Mem.ofInvocationPayload at hc
    cases hl : s.heap.lookup id with
    | none => simp [hl] at hc
    | some e =>
        simp only [hl, Option.map_some] at hc
        injection hc with hc'
        rw [← hc']
        rfl
  · intro id hid
    simp [Mem.ofInvocationPayload] at hid
  · intro id hne
    have hl : ∃ e, s.heap.lookup id = some e := by
      cases h : s.heap.lookup id with
      | none =>
          exfalso
          apply hne
          simp [Mem.ofInvocationPayload, h]
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hl
    have hlt := heap_lookup_lt_heapNextId 0 he
    show id < heapNextId s.heap
    exact Nat.lt_of_succ_le hlt
  · intro id hid
    cases h : s.heap.lookup id with
    | none => simp [Mem.ofInvocationPayload, h]
    | some e =>
        exfalso
        have hle : id + 1 ≤ heapNextId s.heap := heap_lookup_lt_heapNextId 0 h
        have hid' : heapNextId s.heap ≤ id := hid
        omega

theorem ofInvocationPayload_cells_some {s : Invocation} {views : List ObjId}
    {id : AllocId} {e : HeapObject} (hl : s.heap.lookup id = some e) :
    (Mem.ofInvocationPayload s views).cells id =
      some { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
             init := e.obj.payloadInit,
             refs := s.referenceCountMulti id - views.occurs id,
             borrows := views.occurs id, owner := .cpython } := by
  unfold Mem.ofInvocationPayload
  dsimp only
  rw [hl]
  rfl

theorem ofInvocationPayload_refs_matches_ofInvocation_of_nodup
    {s : Invocation} {views : List ObjId} {id : AllocId}
    (hnd : s.owned.Nodup) (hviews : views = []) :
    ((Mem.ofInvocationPayload s views).cells id).map (fun c => c.refs) =
      ((Mem.ofInvocation s).cells id).map (fun c => c.refs) := by
  subst hviews
  have hrc := Invocation.multiReferenceCount_eq_referenceCount_of_nodup (s := s) hnd id
  unfold Mem.ofInvocationPayload Mem.ofInvocation
  cases hl : s.heap.lookup id with
  | none => simp [hl]
  | some e =>
      simp only [hl, Option.map_some]
      simp [List.occurs, hrc]

/-- A concrete C3 pointer to a heap id at offset zero, width one, const. -/
def Ptr.objPtr (id : ObjId) : Ptr :=
  ⟨⟨id, 0⟩, 0, 1, true, false⟩

/-- A fixed encoding of a pointer's provenance, offset and generation, used
only to state the `.raw` results of the C3 contracts. -/
def Ptr.rawRepr (p : Ptr) : Nat :=
  p.prov.id * 16777216 + p.offset * 256 + p.prov.gen * 2 +
    (if p.isConst then 1 else 0)

end Zjson.Theory.ZigSubset.MemoryModel

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-- Active-view borrow ledger correspondence: the number of active views of an
id never exceeds its owned occurrences. -/
def ViewCorrespondence (s : Invocation) (views : List ObjId) : Prop :=
  ∀ id, views.occurs id ≤ s.owned.occurs id

/-- The payload image invariant over a multiplicity-safe invocation and its
active-view borrow ledger. -/
def ImageInvariant (S : Singletons) (s : Invocation) (views : List ObjId) : Prop :=
  Invocation.MultiSafe S s ∧ ViewCorrespondence s views

/-- Payload extent lemmas for `bytes` objects. -/
theorem payload_bytes_extent (bt : Bytes) :
    (PyObject.bytes bt).payloadExtent = bt.size := rfl

theorem payload_bytes_init {bt : Bytes} {i : Nat} (hi : i < bt.size) :
    (PyObject.bytes bt).payloadInit i = true := by
  simp [PyObject.payloadInit, PyObject.payloadExtent, hi]

theorem payload_bytes_byte {bt : Bytes} {i : Nat} (hi : i < bt.size) :
    (PyObject.bytes bt).payloadByte i = (bt[i]?).getD 0 := rfl

/-- Payload extent and byte image lemmas for `str` objects. -/
theorem payload_str_extent (st : PyStr) :
    (PyObject.str st).payloadExtent = st.utf8Length := rfl

theorem payload_str_init {st : PyStr} {i : Nat} (hi : i < st.utf8Length) :
    (PyObject.str st).payloadInit i = true := by
  simp [PyObject.payloadInit, PyObject.payloadExtent, hi]

theorem payload_str_byte {st : PyStr} {i : Nat} (hi : i < st.utf8Length) :
    (PyObject.str st).payloadByte i = (st.utf8ByteList[i]?).getD 0 := rfl

/-- The payload extent of a live heap object satisfies the C3 `BufferLength`
relation. -/
theorem payload_BufferLength {s : Invocation} {id : ObjId} {e : HeapObject}
    (hl : s.heap.lookup id = some e) :
    BufferLength s id (e.obj.payloadExtent : Int) := by
  unfold BufferLength
  rw [hl]
  cases hobj : e.obj with
  | bytes b =>
      simp [PyObject.payloadExtent, hobj]
  | none => simp [PyObject.payloadExtent, hobj]
  | bool b => simp [PyObject.payloadExtent, hobj]
  | int n => simp [PyObject.payloadExtent, hobj]
  | float f => simp [PyObject.payloadExtent, hobj]
  | str st => simp [PyObject.payloadExtent, hobj]
  | list xs => simp [PyObject.payloadExtent, hobj]
  | tuple xs => simp [PyObject.payloadExtent, hobj]
  | dict es => simp [PyObject.payloadExtent, hobj]
  | other name => simp [PyObject.payloadExtent, hobj]

/-- The input boundary built from the payload image: subtype dispatch by id,
concrete span readers gated by kind, concrete buffer acquisition and release. -/
def imageOps (kindOf : ObjId → InputKind) : InputOps :=
  { kind := fun p => kindOf p.prov.id
    unicodeUtf8 := fun m o =>
      if kindOf o.prov.id = .unicode then sampleSpanRead m o else none
    bytesAsStringAndSize := fun m o =>
      if kindOf o.prov.id = .bytes then sampleSpanRead m o else none
    byteArrayAsStringAndSize := fun m o =>
      if kindOf o.prov.id = .byteArray then sampleSpanRead m o else none
    getBuffer := fun m o =>
      if kindOf o.prov.id = .memoryView then sampleGetBuffer m o else .error .other
    releaseBuffer := sampleReleaseBuffer }

private theorem allInitB_of_forall {c : Cell} {base n : Nat}
    (h : ∀ k, k < n → c.init (base + k) = true) :
    allInitB c base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
      have h0 : c.init base = true := h 0 (Nat.succ_pos n)
      have h2 : ∀ k, k < n → c.init (base + 1 + k) = true := by
        intro k hk
        have hh := h (k + 1) (by omega)
        have heq : base + (k + 1) = base + 1 + k := by omega
        rwa [heq] at hh
      change (c.init base && allInitB c (base + 1) n) = true
      rw [h0]
      simp [ih h2]

private theorem sampleSpanRead_objPtr {m : Mem} {id : ObjId} {e : Cell}
    (hcell : m.cells id = some e) (hgen : e.gen = 0)
    (hall : allInitB e 0 e.extent = true) :
    sampleSpanRead m (Ptr.objPtr id) = some (Ptr.objPtr id, (e.extent : Int)) := by
  unfold sampleSpanRead Ptr.objPtr
  simp [hcell, hgen, hall]

private theorem sampleGetBuffer_objPtr {m : Mem} {id : ObjId} {e : Cell}
    (hcell : m.cells id = some e) (hgen : e.gen = 0)
    (hall : allInitB e 0 e.extent = true) :
    sampleGetBuffer m (Ptr.objPtr id) =
      .ok ⟨Ptr.objPtr id, (e.extent : Int), m.setCell id (addBorrow e)⟩ := by
  unfold sampleGetBuffer Ptr.objPtr
  simp [hcell, hgen, hall]

private theorem sampleReleaseBuffer_objPtr {m : Mem} {id : ObjId} {e : Cell}
    (hcell : m.cells id = some e) (hgen : e.gen = 0) (hbor : e.borrows ≠ 0) :
    sampleReleaseBuffer m (Ptr.objPtr id) = some (m.setCell id (subBorrow e)) := by
  unfold sampleReleaseBuffer Ptr.objPtr
  simp [hcell, hgen, hbor]

private theorem heap_modify_foldl_ids (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) (acc : Nat) :
    (h.modify o f).foldl (fun acc e => Nat.max acc (e.1 + 1)) acc =
      h.foldl (fun acc e => Nat.max acc (e.1 + 1)) acc := by
  induction h generalizing acc with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · simp [Heap.modify, hio]
      · simp [Heap.modify, hio, ih]

private theorem heapNextId_incRef (h : Heap) (o : ObjId) :
    heapNextId (h.incRef o) = heapNextId h := by
  unfold heapNextId Heap.incRef
  exact heap_modify_foldl_ids h o (fun e => { e with refcnt := e.refcnt + 1 }) 0

private theorem Heap.lookup_dropEdge_survive {h : Heap} {id : ObjId} {e : HeapObject}
    (hl : h.lookup id = some e)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    ∃ e', (h.dropEdge id).lookup id = some e' ∧ e'.obj = e.obj := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
    exact ⟨e, hl, rfl⟩
  · have h2 : 2 ≤ e.refcnt := by
      rcases hsurv with h | h
      · exact absurd h himm
      · exact h
    have hle : ¬ e.refcnt ≤ 1 := by omega
    rw [if_neg himm, if_neg hle]
    unfold Heap.decRef
    refine ⟨{ e with refcnt := e.refcnt - 1 }, ?_, rfl⟩
    rw [Heap.lookup_modify_self, hl]
    rfl

private theorem Heap.edgeCount_dropEdge_survive {h : Heap} {id : ObjId} {e : HeapObject}
    (hl : h.lookup id = some e)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) (x : ObjId) :
    (h.dropEdge id).edgeCount x = h.edgeCount x := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
  · have h2 : 2 ≤ e.refcnt := by
      rcases hsurv with h | h
      · exact absurd h himm
      · exact h
    have hle : ¬ e.refcnt ≤ 1 := by omega
    rw [if_neg himm, if_neg hle]
    unfold Heap.decRef
    exact Heap.edgeCount_modify_of_obj
      (f := fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl) x

private theorem heapNextId_dropEdge_survive {h : Heap} {id : ObjId} {e : HeapObject}
    (hl : h.lookup id = some e)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    heapNextId (h.dropEdge id) = heapNextId h := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
  · have h2 : 2 ≤ e.refcnt := by
      rcases hsurv with h | h
      · exact absurd h himm
      · exact h
    have hle : ¬ e.refcnt ≤ 1 := by omega
    rw [if_neg himm, if_neg hle]
    unfold Heap.decRef heapNextId
    exact heap_modify_foldl_ids h id (fun e => { e with refcnt := e.refcnt - 1 }) 0

private theorem list_mem_of_occurs_pos_c3 {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hmem : o ∈ l
  · exact hmem
  · have hz := List.occurs_eq_zero_of_not_mem hmem
    omega

private theorem ofInvocationPayload_acquire_eq (s : Invocation) (views : List ObjId)
    (id : ObjId) (e : HeapObject) (hcell : s.heap.lookup id = some e) :
    (Mem.ofInvocationPayload s views).setCell id
        (addBorrow ({ gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
                      init := e.obj.payloadInit,
                      refs := s.referenceCountMulti id - views.occurs id,
                      borrows := views.occurs id, owner := .cpython } : Cell)) =
      Mem.ofInvocationPayload (s.acquire id) (id :: views) := by
  let cellOld : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  let e' : HeapObject := { e with refcnt := e.refcnt + 1 }
  let s' : Invocation := s.acquire id
  have hlook' : s'.heap.lookup id = some e' := by
    change (s.heap.incRef id).lookup id = some e'
    unfold Heap.incRef
    rw [Heap.lookup_modify_self, hcell]
    rfl
  have hoccCons : (id :: views).occurs id = 1 + views.occurs id := by
    rw [List.occurs_cons]
    rw [if_pos rfl]
  have hmult' : s'.multiplicity id = s.multiplicity id + 1 := by
    have hm := Invocation.multiplicity_acquire s id id
    rw [if_pos rfl] at hm
    simpa [s'] using hm
  have hedge' : s'.heap.edgeCount id = s.heap.edgeCount id := by
    change (s.heap.incRef id).edgeCount id = s.heap.edgeCount id
    exact Heap.edgeCount_incRef s.heap id id
  have hrc' : s'.referenceCountMulti id = s.referenceCountMulti id + 1 := by
    unfold Invocation.referenceCountMulti
    rw [hedge', hmult']
    omega
  have hnewcell_eq : addBorrow cellOld =
      { gen := 0, extent := e'.obj.payloadExtent, bytes := e'.obj.payloadByte,
        init := e'.obj.payloadInit,
        refs := s'.referenceCountMulti id - (id :: views).occurs id,
        borrows := (id :: views).occurs id, owner := .cpython } := by
    unfold addBorrow
    dsimp only [cellOld, e']
    rw [Cell.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · rw [hrc', hoccCons]
      omega
    · rw [hoccCons]
      omega
  rw [Mem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = id
    · subst hji
      have hleft : ((Mem.ofInvocationPayload s views).setCell j (addBorrow cellOld)).cells j =
          some (addBorrow cellOld) := by simp [Mem.setCell]
      rw [hleft]
      have hright : (Mem.ofInvocationPayload s' (j :: views)).cells j =
          some { gen := 0, extent := e'.obj.payloadExtent, bytes := e'.obj.payloadByte,
                 init := e'.obj.payloadInit,
                 refs := s'.referenceCountMulti j - (j :: views).occurs j,
                 borrows := (j :: views).occurs j, owner := .cpython } :=
        ofInvocationPayload_cells_some (s := s') (views := j :: views)
          (id := j) (e := e') hlook'
      rw [hright]
      simp only [Option.some.injEq]
      exact hnewcell_eq
    · have hset : ((Mem.ofInvocationPayload s views).setCell id (addBorrow cellOld)).cells j =
          (Mem.ofInvocationPayload s views).cells j := by simp [Mem.setCell, hji]
      rw [hset]
      have hlookEq : s'.heap.lookup j = s.heap.lookup j := by
        change (s.heap.incRef id).lookup j = s.heap.lookup j
        unfold Heap.incRef
        exact Heap.lookup_modify_of_ne s.heap id
          (fun e => { e with refcnt := e.refcnt + 1 }) (o' := j) hji
      have hrcj : s'.referenceCountMulti j = s.referenceCountMulti j := by
        have hmultj : s'.multiplicity j = s.multiplicity j := by
          have hm := Invocation.multiplicity_acquire s id j
          have hif : (if j = id then (1 : Nat) else 0) = 0 := by rw [if_neg hji]
          simpa [s', hif] using hm
        have hedgej : s'.heap.edgeCount j = s.heap.edgeCount j := by
          change (s.heap.incRef id).edgeCount j = s.heap.edgeCount j
          exact Heap.edgeCount_incRef s.heap id j
        unfold Invocation.referenceCountMulti
        rw [hedgej, hmultj]
      have hoccj : (id :: views).occurs j = views.occurs j := by
        rw [List.occurs_cons]
        have hidj : ¬ id = j := fun h => hji h.symm
        rw [if_neg hidj, Nat.zero_add]
      cases hlj : s.heap.lookup j with
      | none =>
          have hright : (Mem.ofInvocationPayload s' (id :: views)).cells j = none := by
            unfold Mem.ofInvocationPayload
            dsimp only
            rw [hlookEq, hlj]
            rfl
          rw [hright]
          unfold Mem.ofInvocationPayload
          dsimp only
          rw [hlj]
          rfl
      | some ej =>
          have hright_look : s'.heap.lookup j = some ej := by rw [hlookEq, hlj]
          have hleft_cells : (Mem.ofInvocationPayload s views).cells j =
              some { gen := 0, extent := ej.obj.payloadExtent, bytes := ej.obj.payloadByte,
                     init := ej.obj.payloadInit,
                     refs := s.referenceCountMulti j - views.occurs j,
                     borrows := views.occurs j, owner := .cpython } :=
            ofInvocationPayload_cells_some (s := s) (views := views)
              (id := j) (e := ej) hlj
          have hright_cells : (Mem.ofInvocationPayload s' (id :: views)).cells j =
              some { gen := 0, extent := ej.obj.payloadExtent, bytes := ej.obj.payloadByte,
                     init := ej.obj.payloadInit,
                     refs := s'.referenceCountMulti j - (id :: views).occurs j,
                     borrows := (id :: views).occurs j, owner := .cpython } :=
            ofInvocationPayload_cells_some (s := s') (views := id :: views)
              (id := j) (e := ej) hright_look
          rw [hleft_cells, hright_cells]
          simp only [Option.some.injEq]
          rw [Cell.mk.injEq]
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
          · rw [hrcj, hoccj]
          · rw [hoccj]
  · funext j
    rfl
  · simp only [Mem.setCell, Mem.ofInvocationPayload, Invocation.acquire]
    exact (heapNextId_incRef s.heap id).symm
  · rfl

theorem imageOps_admissible (kindOf : ObjId → InputKind) :
    (imageOps kindOf).Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m o p len hk hsome hnonneg
    change kindOf o.prov.id = .unicode at hk
    change (if kindOf o.prov.id = .unicode then
      sampleSpanRead m o else none) = some (p, len) at hsome
    rw [if_pos hk] at hsome
    obtain ⟨_, hp, hgood⟩ := sampleSpanRead_contract hsome
    simpa [hp] using hgood
  · intro m o p len hk hsome
    change kindOf o.prov.id = .bytes at hk
    change (if kindOf o.prov.id = .bytes then
      sampleSpanRead m o else none) = some (p, len) at hsome
    rw [if_pos hk] at hsome
    obtain ⟨hnonneg, hp, hgood⟩ := sampleSpanRead_contract hsome
    exact ⟨hnonneg, by simpa [hp] using hgood⟩
  · intro m o p len hk hsome hnonneg
    change kindOf o.prov.id = .byteArray at hk
    change (if kindOf o.prov.id = .byteArray then
      sampleSpanRead m o else none) = some (p, len) at hsome
    rw [if_pos hk] at hsome
    obtain ⟨_, hp, hgood⟩ := sampleSpanRead_contract hsome
    simpa [hp] using hgood
  · intro m o acq hk hok hnonneg
    change kindOf o.prov.id = .memoryView at hk
    change (if kindOf o.prov.id = .memoryView then
      sampleGetBuffer m o else .error .other) = .ok acq at hok
    rw [if_pos hk] at hok
    exact sampleGetBuffer_span hok hnonneg
  · intro m o acq hk hok
    change kindOf o.prov.id = .memoryView at hk
    change (if kindOf o.prov.id = .memoryView then
      sampleGetBuffer m o else .error .other) = .ok acq at hok
    rw [if_pos hk] at hok
    exact sampleGetBuffer_contract hok
  · intro m tok m' h
    exact sampleReleaseBuffer_contract h
  · intro m tok c hc hgen hbor
    exact sampleReleaseBuffer_exists hc hgen hbor

theorem unicodePostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject} {st : PyStr}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcons : E.unicodeProbe.Consistent E.layout.unicode)
    (hcell : s.heap.lookup id = some e)
    (hstr : e.obj = .str st)
    (hscalar : st.scalarOnly)
    (hkind : kindOf id = .unicode) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    (imageOps kindOf).unicodeUtf8 m p = some (p, (st.utf8Length : Int)) ∧
      (unicodeAsUTF8AndSize E).pre s [.obj (some id), .num 0] ∧
      (unicodeAsUTF8AndSize E).postOk s [.obj (some id), .num 0]
        (.raw (Ptr.rawRepr p)) [.num (st.utf8Length : Int)] s := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells id = some cell :=
    ofInvocationPayload_cells_some hcell
  have hext : cell.extent = st.utf8Length := by
    simp [cell, hstr, PyObject.payloadExtent]
  have hinit : ∀ k, k < cell.extent → cell.init k = true := by
    intro k hk
    have hk' : k < st.utf8Length := by rwa [hext] at hk
    simp only [cell, hstr]
    exact payload_str_init (st := st) hk'
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simpa using hinit k hk
  have hspan : sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (cell.extent : Int)) :=
    sampleSpanRead_objPtr hcellm rfl hall
  have hspan' : sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (st.utf8Length : Int)) := by
    simpa [hext] using hspan
  refine ⟨?_, ?_, ?_⟩
  · have hop : (imageOps kindOf).unicodeUtf8 (Mem.ofInvocationPayload s views)
        (Ptr.objPtr id) =
        sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := by
      simp [imageOps, Ptr.objPtr, hkind]
    rw [hop, hspan']
  · unfold unicodeAsUTF8AndSize
    exact ⟨st, ⟨e, hcell, hstr⟩, hscalar⟩
  · unfold unicodeAsUTF8AndSize
    exact ⟨st, Ptr.rawRepr (Ptr.objPtr id), ⟨e, hcell, hstr⟩, rfl, rfl, rfl⟩

theorem bytesPostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject} {bt : Bytes}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hbytes : e.obj = .bytes bt)
    (hkind : kindOf id = .bytes) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    (imageOps kindOf).bytesAsStringAndSize m p = some (p, (bt.size : Int)) ∧
      (bytesAsStringAndSize E).pre s [.obj (some id), .num 0, .num 0] ∧
      (bytesAsStringAndSize E).postOk s [.obj (some id), .num 0, .num 0]
        (.int 0) [.num (Ptr.rawRepr p), .num (bt.size : Int)] s := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells id = some cell :=
    ofInvocationPayload_cells_some hcell
  have hext : cell.extent = bt.size := by
    simp [cell, hbytes, PyObject.payloadExtent]
  have hinit : ∀ k, k < cell.extent → cell.init k = true := by
    intro k hk
    have hk' : k < bt.size := by rwa [hext] at hk
    simp only [cell, hbytes]
    exact payload_bytes_init (bt := bt) hk'
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simpa using hinit k hk
  have hspan : sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (cell.extent : Int)) :=
    sampleSpanRead_objPtr hcellm rfl hall
  have hspan' : sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (bt.size : Int)) := by
    simpa [hext] using hspan
  refine ⟨?_, ?_, ?_⟩
  · have hop : (imageOps kindOf).bytesAsStringAndSize (Mem.ofInvocationPayload s views)
        (Ptr.objPtr id) =
        sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := by
      simp [imageOps, Ptr.objPtr, hkind]
    rw [hop, hspan']
  · unfold bytesAsStringAndSize
    exact ⟨bt, ⟨e, hcell, hbytes⟩⟩
  · unfold bytesAsStringAndSize
    exact ⟨bt, Ptr.rawRepr (Ptr.objPtr id), ⟨e, hcell, hbytes⟩, rfl, rfl, rfl⟩

theorem byteArrayPostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hkind : kindOf id = .byteArray) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    let n := e.obj.payloadExtent
    (imageOps kindOf).byteArrayAsStringAndSize m p = some (p, (n : Int)) ∧
      (byteArrayAsString E).pre s [.obj (some id)] ∧
      (byteArrayAsString E).postOk s [.obj (some id)] (.raw (Ptr.rawRepr p)) [] s ∧
      (byteArraySize E).pre s [.obj (some id)] ∧
      (byteArraySize E).postOk s [.obj (some id)] (.int (n : Int)) [] s := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells id = some cell :=
    ofInvocationPayload_cells_some hcell
  have hinit : ∀ k, k < cell.extent → cell.init k = true := by
    intro k hk
    simp [cell, PyObject.payloadInit, hk]
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simpa using hinit k hk
  have hspan : sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (cell.extent : Int)) :=
    sampleSpanRead_objPtr hcellm rfl hall
  have hlive : s.heap.live id = true := by
    unfold Heap.live
    rw [hcell]
    rfl
  have hblen : BufferLength s id (e.obj.payloadExtent : Int) := payload_BufferLength hcell
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hop : (imageOps kindOf).byteArrayAsStringAndSize
        (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
        sampleSpanRead (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := by
      simp [imageOps, Ptr.objPtr, hkind]
    rw [hop]
    simpa [cell] using hspan
  · unfold byteArrayAsString
    exact ⟨hlive, e.obj.payloadExtent, hblen⟩
  · unfold byteArrayAsString
    exact ⟨Ptr.rawRepr (Ptr.objPtr id), rfl, rfl⟩
  · unfold byteArraySize
    exact ⟨hlive, e.obj.payloadExtent, hblen⟩
  · unfold byteArraySize
    exact ⟨(e.obj.payloadExtent : Int), hblen, rfl, rfl⟩

theorem getBufferPostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hkind : kindOf id = .memoryView)
    (hnotown : id ∉ s.owned) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    let n := e.obj.payloadExtent
    ∃ acq : BufferAcquire,
      (imageOps kindOf).getBuffer m p = .ok acq ∧
        acq.ptr = p ∧ acq.len = (n : Int) ∧
        acq.after = Mem.ofInvocationPayload (s.acquire id) (id :: views) ∧
        ImageInvariant S (s.acquire id) (id :: views) ∧
        (objectGetBuffer E).postOk s [.obj (some id), .num 0, .num 0] (.int 0)
          [.num (Ptr.rawRepr p), .num (n : Int)] (s.acquire id) := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells id = some cell :=
    ofInvocationPayload_cells_some hcell
  have hinit : ∀ k, k < cell.extent → cell.init k = true := by
    intro k hk
    simp [cell, PyObject.payloadInit, hk]
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simpa using hinit k hk
  have hspan := sampleGetBuffer_objPtr hcellm rfl hall
  have hafter : (Mem.ofInvocationPayload s views).setCell id (addBorrow cell) =
      Mem.ofInvocationPayload (s.acquire id) (id :: views) :=
    ofInvocationPayload_acquire_eq s views id e hcell
  have hlive : s.heap.live id = true := by
    unfold Heap.live
    rw [hcell]
    rfl
  have himg' : ImageInvariant S (s.acquire id) (id :: views) := by
    refine ⟨Invocation.acquire_multiSafe hinv.1 hlive, ?_⟩
    intro j
    change (id :: views).occurs j ≤ (id :: s.owned).occurs j
    by_cases hji : j = id
    · subst hji
      have hown0 : s.owned.occurs j = 0 := List.occurs_eq_zero_of_not_mem hnotown
      have hview0 : views.occurs j = 0 := by
        have hle := hinv.2 j
        omega
      have hviewCons : (j :: views).occurs j = 1 + views.occurs j := by
        rw [List.occurs_cons]
        rw [if_pos rfl]
      have hownCons : (j :: s.owned).occurs j = 1 + s.owned.occurs j := by
        rw [List.occurs_cons]
        rw [if_pos rfl]
      rw [hviewCons, hownCons, hview0, hown0]
      omega
    · have hviewCons : (id :: views).occurs j = views.occurs j := by
        rw [List.occurs_cons]
        have hidj : ¬ id = j := fun h => hji h.symm
        rw [if_neg hidj, Nat.zero_add]
      have hownCons : (id :: s.owned).occurs j = s.owned.occurs j := by
        rw [List.occurs_cons]
        have hidj : ¬ id = j := fun h => hji h.symm
        rw [if_neg hidj, Nat.zero_add]
      rw [hviewCons, hownCons]
      exact hinv.2 j
  have hblen : BufferLength s id (e.obj.payloadExtent : Int) := payload_BufferLength hcell
  refine ⟨⟨Ptr.objPtr id, (e.obj.payloadExtent : Int),
      Mem.ofInvocationPayload (s.acquire id) (id :: views)⟩, ?_, rfl, rfl, rfl, himg', ?_⟩
  · have hop : (imageOps kindOf).getBuffer (Mem.ofInvocationPayload s views)
        (Ptr.objPtr id) = sampleGetBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := by
      simp [imageOps, Ptr.objPtr, hkind]
    rw [hop, hspan, hafter]
  · unfold objectGetBuffer
    exact ⟨(e.obj.payloadExtent : Int), Ptr.rawRepr (Ptr.objPtr id), hblen, rfl, rfl, rfl⟩

private theorem ofInvocationPayload_release_eq {s : Invocation} {views : List ObjId}
    {id : ObjId} {e : HeapObject}
    (hcell : s.heap.lookup id = some e)
    (hviewsMem : id ∈ views) (hownedMem : id ∈ s.owned)
    (hcorr : views.occurs id ≤ s.owned.occurs id)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    (Mem.ofInvocationPayload s views).setCell id
        (subBorrow ({ gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
                      init := e.obj.payloadInit,
                      refs := s.referenceCountMulti id - views.occurs id,
                      borrows := views.occurs id, owner := .cpython } : Cell)) =
      Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) := by
  let cellOld : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  let t : Invocation := s.releaseOne id
  let views' : List ObjId := views.removeFirstOwned id
  obtain ⟨e', hlook', hobj'⟩ := Heap.lookup_dropEdge_survive hcell hsurv
  have hlook_t : t.heap.lookup id = some e' := by
    simpa [t, Invocation.releaseOne] using hlook'
  have hoccViews' : views'.occurs id = views.occurs id - 1 := by
    simpa [views'] using List.occurs_removeFirstOwned (l := views) (o := id) hviewsMem
  have hviewsPos : 0 < views.occurs id := List.occurs_pos_of_mem hviewsMem
  have hmultPos : 0 < s.multiplicity id := by
    rw [Invocation.multiplicity_eq_occurs s id]
    exact List.occurs_pos_of_mem hownedMem
  have hmultRel : t.multiplicity id = s.multiplicity id - 1 := by
    rw [Invocation.multiplicity_eq_occurs t id, Invocation.multiplicity_eq_occurs s id]
    have htowned : t.owned = List.removeFirstOwned s.owned id := by
      simp [t, Invocation.releaseOne]
    rw [htowned]
    exact List.occurs_removeFirstOwned hownedMem
  have hedgeRel : t.heap.edgeCount id = s.heap.edgeCount id := by
    simpa [t, Invocation.releaseOne] using Heap.edgeCount_dropEdge_survive hcell hsurv id
  have hrcRel : t.referenceCountMulti id = s.referenceCountMulti id - 1 := by
    unfold Invocation.referenceCountMulti
    rw [hedgeRel, hmultRel]
    omega
  have hviewsLeRc : views.occurs id ≤ s.referenceCountMulti id := by
    unfold Invocation.referenceCountMulti
    rw [Invocation.multiplicity_eq_occurs s id]
    omega
  have hnewcell_eq : subBorrow cellOld =
      { gen := 0, extent := e'.obj.payloadExtent, bytes := e'.obj.payloadByte,
        init := e'.obj.payloadInit,
        refs := t.referenceCountMulti id - views'.occurs id,
        borrows := views'.occurs id, owner := .cpython } := by
    unfold subBorrow
    dsimp only [cellOld]
    rw [Cell.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hobj']
    · rw [hobj']
    · rw [hobj']
    · rw [hrcRel, hoccViews']
      omega
    · rw [hoccViews']
  rw [Mem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = id
    · subst hji
      have hleft : ((Mem.ofInvocationPayload s views).setCell j (subBorrow cellOld)).cells j =
          some (subBorrow cellOld) := by simp [Mem.setCell]
      rw [hleft]
      have hright : (Mem.ofInvocationPayload t views').cells j =
          some { gen := 0, extent := e'.obj.payloadExtent, bytes := e'.obj.payloadByte,
                 init := e'.obj.payloadInit,
                 refs := t.referenceCountMulti j - views'.occurs j,
                 borrows := views'.occurs j, owner := .cpython } :=
        ofInvocationPayload_cells_some (s := t) (views := views') (id := j) (e := e') hlook_t
      rw [hright]
      simp only [Option.some.injEq]
      exact hnewcell_eq
    · have hset : ((Mem.ofInvocationPayload s views).setCell id (subBorrow cellOld)).cells j =
          (Mem.ofInvocationPayload s views).cells j := by simp [Mem.setCell, hji]
      rw [hset]
      have hlookEq : t.heap.lookup j = s.heap.lookup j := by
        change (s.heap.dropEdge id).lookup j = s.heap.lookup j
        exact Heap.lookup_dropEdge_of_ne s.heap (o := id) (x := j) hji
      have hrcj : t.referenceCountMulti j = s.referenceCountMulti j := by
        have hmultj : t.multiplicity j = s.multiplicity j := by
          rw [Invocation.multiplicity_eq_occurs, Invocation.multiplicity_eq_occurs]
          have htowned : t.owned = List.removeFirstOwned s.owned id := by
            simp [t, Invocation.releaseOne]
          rw [htowned]
          exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id) (x := j) hji
        have hedgej : t.heap.edgeCount j = s.heap.edgeCount j := by
          simpa [t, Invocation.releaseOne] using
            Heap.edgeCount_dropEdge_survive hcell hsurv j
        unfold Invocation.referenceCountMulti
        rw [hedgej, hmultj]
      have hoccjViews : views'.occurs j = views.occurs j := by
        simpa [views'] using
          List.occurs_removeFirstOwned_of_ne (l := views) (o := id) (x := j) hji
      cases hlj : s.heap.lookup j with
      | none =>
          have hlookj_t : t.heap.lookup j = none := by rw [hlookEq, hlj]
          have hright : (Mem.ofInvocationPayload t views').cells j = none := by
            unfold Mem.ofInvocationPayload
            dsimp only
            rw [hlookj_t]
            rfl
          rw [hright]
          unfold Mem.ofInvocationPayload
          dsimp only
          rw [hlj]
          rfl
      | some ej =>
          have hlookj_t : t.heap.lookup j = some ej := by rw [hlookEq, hlj]
          have hleft_cells : (Mem.ofInvocationPayload s views).cells j =
              some { gen := 0, extent := ej.obj.payloadExtent, bytes := ej.obj.payloadByte,
                     init := ej.obj.payloadInit,
                     refs := s.referenceCountMulti j - views.occurs j,
                     borrows := views.occurs j, owner := .cpython } :=
            ofInvocationPayload_cells_some (s := s) (views := views)
              (id := j) (e := ej) hlj
          have hright_cells : (Mem.ofInvocationPayload t views').cells j =
              some { gen := 0, extent := ej.obj.payloadExtent, bytes := ej.obj.payloadByte,
                     init := ej.obj.payloadInit,
                     refs := t.referenceCountMulti j - views'.occurs j,
                     borrows := views'.occurs j, owner := .cpython } :=
            ofInvocationPayload_cells_some (s := t) (views := views')
              (id := j) (e := ej) hlookj_t
          rw [hleft_cells, hright_cells]
          simp only [Option.some.injEq]
          rw [Cell.mk.injEq]
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
          · rw [hrcj, hoccjViews]
          · rw [hoccjViews]
  · funext j
    rfl
  · have htheap : t.heap = s.heap.dropEdge id := by simp [t, Invocation.releaseOne]
    simp only [Mem.setCell, Mem.ofInvocationPayload]
    rw [htheap, heapNextId_dropEdge_survive hcell hsurv]
  · rfl

private theorem releaseBuffer_realization_core {S : Singletons}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hviews : 1 ≤ views.occurs id)
    (herr : id ∉ s.errRefs)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    ∃ m' : Mem,
      (imageOps kindOf).releaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) = some m' ∧
        m' = Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) ∧
        ImageInvariant S (s.releaseOne id) (views.removeFirstOwned id) := by
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells id = some cell :=
    ofInvocationPayload_cells_some hcell
  have hviewsPos : 0 < views.occurs id := by omega
  have hmemViews : id ∈ views := list_mem_of_occurs_pos_c3 hviewsPos
  have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2 id
  have hownedPos : 0 < s.owned.occurs id := by omega
  have hmemOwn : id ∈ s.owned := list_mem_of_occurs_pos_c3 hownedPos
  have hbor : cell.borrows ≠ 0 := by
    simp [cell]
    omega
  have hsample : sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) =
      some ((Mem.ofInvocationPayload s views).setCell id (subBorrow cell)) :=
    sampleReleaseBuffer_objPtr hcellm rfl hbor
  have himgEq : (Mem.ofInvocationPayload s views).setCell id (subBorrow cell) =
      Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) := by
    simpa [cell] using
      ofInvocationPayload_release_eq hcell hmemViews hmemOwn hcorr hsurv
  have hmultiRel := Invocation.releaseOne_multiSafe hinv.1 hmemOwn herr
  have hcorr' : ViewCorrespondence (s.releaseOne id) (views.removeFirstOwned id) := by
    intro j
    change (views.removeFirstOwned id).occurs j ≤
      (s.owned.removeFirstOwned id).occurs j
    by_cases hji : j = id
    · subst hji
      rw [List.occurs_removeFirstOwned hmemViews, List.occurs_removeFirstOwned hmemOwn]
      have hle := hinv.2 j
      omega
    · rw [List.occurs_removeFirstOwned_of_ne (l := views) (o := id) (x := j) hji,
        List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id) (x := j) hji]
      exact hinv.2 j
  refine ⟨Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id),
    ?_, rfl, ⟨hmultiRel, hcorr'⟩⟩
  have hop : (imageOps kindOf).releaseBuffer (Mem.ofInvocationPayload s views)
      (Ptr.objPtr id) =
      sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := rfl
  rw [hop, hsample, himgEq]

theorem releaseBufferPostOk_realization_unique {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hviews : views.occurs id = 1)
    (howned : s.owned.occurs id = 1)
    (herr : id ∉ s.errRefs)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    ∃ m' : Mem,
      (imageOps kindOf).releaseBuffer m p = some m' ∧
        m' = Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) ∧
        ImageInvariant S (s.releaseOne id) (views.removeFirstOwned id) ∧
        (bufferRelease E).postOk s [.num 0] .null [] (s.releaseOne id) := by
  dsimp only
  obtain ⟨m', hrel, hm', himg⟩ :=
    releaseBuffer_realization_core kindOf hinv hcell (by omega) herr hsurv
  refine ⟨m', hrel, hm', himg, ?_⟩
  have hmemOwn : id ∈ s.owned := by
    apply list_mem_of_occurs_pos_c3
    omega
  have hrelEq : s.releaseOne id = s.release id := by
    unfold Invocation.releaseOne Invocation.release
    rw [Zjson.CPython.List.removeFirstOwned_eq_removeId_of_occurs_le_one
      (l := s.owned) (o := id) (by omega)]
  unfold bufferRelease
  exact ⟨id, hmemOwn, herr, rfl, hrelEq⟩

theorem releaseBufferOnePostOk_realization {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hviews : 1 ≤ views.occurs id)
    (herr : id ∉ s.errRefs)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    ∃ m' : Mem,
      (imageOps kindOf).releaseBuffer m p = some m' ∧
        m' = Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) ∧
        ImageInvariant S (s.releaseOne id) (views.removeFirstOwned id) ∧
        (bufferReleaseOne E).postOk s [.num 0] .null [] (s.releaseOne id) := by
  dsimp only
  obtain ⟨m', hrel, hm', himg⟩ :=
    releaseBuffer_realization_core kindOf hinv hcell hviews herr hsurv
  refine ⟨m', hrel, hm', himg, ?_⟩
  have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2 id
  have hownedPos : 0 < s.owned.occurs id := by omega
  have hmemOwn : id ∈ s.owned := list_mem_of_occurs_pos_c3 hownedPos
  unfold bufferReleaseOne
  exact ⟨id, hmemOwn, herr, rfl, rfl⟩

/-- Exact wall: a last-reference `releaseOne` erases the heap cell, while the
source `releaseBuffer` preserves the cell and only decrements its borrow count. -/
theorem releaseOne_erases_cell_wall :
    ∃ (s : Invocation) (id : ObjId) (e : HeapObject) (views : List ObjId),
      s.heap.lookup id = some e ∧ e.refcnt = 1 ∧ e.immortal = false ∧
        s.owned = [id] ∧ views = [id] ∧
        (Mem.ofInvocationPayload (s.releaseOne id) views).cells id = none ∧
        ∃ m' : Mem,
          sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) = some m' ∧
            ∃ c : Cell, m'.cells id = some c := by
  let e : HeapObject :=
    { obj := .bytes (ByteString.literal [0x61]), refcnt := 1, immortal := false }
  let s : Invocation := { heap := [(0, e)], owned := [0], borrowed := [], err := none }
  let views : List ObjId := [0]
  have hlook : s.heap.lookup 0 = some e := rfl
  have hnone : (Mem.ofInvocationPayload (s.releaseOne 0) views).cells 0 = none := by
    unfold Mem.ofInvocationPayload
    dsimp only
    have hlooknone : (s.releaseOne 0).heap.lookup 0 = none := by
      simp [s, e, Invocation.releaseOne, Heap.dropEdge, Heap.eraseId, Heap.lookup]
    rw [hlooknone]
    rfl
  let cell : Cell :=
    { gen := 0, extent := e.obj.payloadExtent, bytes := e.obj.payloadByte,
      init := e.obj.payloadInit,
      refs := s.referenceCountMulti 0 - views.occurs 0,
      borrows := views.occurs 0, owner := .cpython }
  have hcellm : (Mem.ofInvocationPayload s views).cells 0 = some cell :=
    ofInvocationPayload_cells_some (s := s) (views := views) (id := 0) (e := e) hlook
  have hbor : cell.borrows ≠ 0 := by
    have h1 : cell.borrows = 1 := by simp [cell, views, List.occurs]
    omega
  have hsample := sampleReleaseBuffer_objPtr hcellm rfl hbor
  refine ⟨s, 0, e, views, hlook, rfl, rfl, rfl, rfl, hnone,
    (Mem.ofInvocationPayload s views).setCell 0 (subBorrow cell), hsample, ?_⟩
  exact ⟨subBorrow cell, by simp [Mem.setCell]⟩

end Zjson.MemoryBridge
