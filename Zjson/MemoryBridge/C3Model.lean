/-
The Invocation-to-Mem payload image, the `imageOps` input boundary, and the
C3 post-state realization theorems over the shipped input path.

`Mem.ofInvocationPayload` replaces the extent-1 / zero-byte image of
`Mem.ofInvocation` with payload extents, initialized payload bytes, a
multiplicity-aware refcount lower bound and an explicit active-view borrow
ledger.  `ImageInvariant` includes active-export survival
(`Invocation.ExportSurvival`): an active export's view cell is immortal or has
a reference margin above the owned occurrences, so token release preserves the
cell while the source borrow decrement agrees with the image cell; the
last-reference erasure remains a counterexample outside the invariant
(`releaseOne_erases_cell_wall`).

`Mem.ofInvocationBuffers` extends the image to concrete `.byteArray` payloads
and heap-resolved `.memoryView` slices with active-export borrows;
`byteArrayPostOk_realization`, `getBufferPostOk_realization` and
`releaseBufferOnePostOk_realization` state the concrete C3 post realizations.
The release realizations preserve the released view cell image under
`Invocation.ExportSurvival`, discharge the token through
`releaseBufferToken`, and expose the surviving cell image.
The memoryview realization returns the descriptor-aware
`Ptr.bufferPtr d.dataOwner d.offset` and derives
`Ptr.rawRepr acq.ptr = d.ptr = bufferPtrRepr d.dataOwner d.offset`
(`Ptr.rawRepr_bufferPtr`).
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.BufferTokenProvenance
import Zjson.MemoryBridge.C3Interface
import Zjson.CPython.Multiplicity
import Zjson.CPython.MultiRelease
import Zjson.CPython.Api
import Zjson.CPython.BufferProtocol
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
  | .byteArray ba => ba.data.length
  | .memoryView mv => mv.length
  | _ => 0

/-- Payload byte lookup of a Python object.  A memoryview's heap-resolved
slice is read by `Invocation.payloadByteOf`; this object-level lookup is its
zero stand-in. -/
def PyObject.payloadByte : PyObject → Nat → UInt8
  | .bytes b, i => (b[i]?).getD 0
  | .str s, i => (s.utf8ByteList[i]?).getD 0
  | .byteArray ba, i => (ba.data[i]?).getD 0
  | _, _ => 0

/-- Payload initialization map of a Python object. -/
def PyObject.payloadInit (o : PyObject) (i : Nat) : Bool :=
  decide (i < o.payloadExtent)

/-- Heap-aware payload extent of a heap cell: bytes, str, bytearray and
memoryview sizes. -/
def Invocation.payloadExtentOf (s : Invocation) (id : ObjId) (e : HeapObject) : Nat :=
  match e.obj with
  | .bytes b => b.size
  | .str st => st.utf8Length
  | .byteArray ba => ba.data.length
  | .memoryView mv => mv.length
  | _ => 0

/-- Heap-aware payload byte lookup: a memoryview reads the resolved
descriptor's backing-owner bytes at the accumulated offset. -/
def Invocation.payloadByteOf (s : Invocation) (id : ObjId) (e : HeapObject)
    (i : Nat) : UInt8 :=
  match e.obj with
  | .bytes b => (b[i]?).getD 0
  | .str st => (st.utf8ByteList[i]?).getD 0
  | .byteArray ba => (ba.data[i]?).getD 0
  | .memoryView _ =>
      match s.bufferDescriptor? id with
      | some d =>
          match s.heap.lookup d.dataOwner with
          | some owner => owner.obj.payloadByte (d.offset + i)
          | none => 0
      | none => 0
  | _ => 0

/-- Heap-aware payload initialization: the extent determines initialized bytes. -/
def Invocation.payloadInitOf (s : Invocation) (id : ObjId) (e : HeapObject)
    (i : Nat) : Bool :=
  decide (i < s.payloadExtentOf id e)

/-- A resolved descriptor names a base `bytes`/`byteArray` cell covering the
slice extent, with the accumulated offset and canonical pointer. -/
theorem Invocation.bufferDescriptorAux_base {s : Invocation} :
    ∀ (fuel : Nat) {o : ObjId} {d : BufferDescriptor},
      s.bufferDescriptorAux fuel o = some d →
      ∃ e : HeapObject,
        s.heap.lookup d.dataOwner = some e ∧
        ((∃ b : Bytes, e.obj = .bytes b) ∨
         (∃ ba : PyByteArray, e.obj = .byteArray ba)) ∧
        0 ≤ d.len ∧
        d.offset + d.len.toNat ≤ s.payloadExtentOf d.dataOwner e ∧
        d.ptr = bufferPtrRepr d.dataOwner d.offset := by
  intro fuel
  induction fuel with
  | zero =>
      intro o d h
      simp only [Invocation.bufferDescriptorAux] at h
      cases h
  | succ fuel ih =>
      intro o d h
      cases hl : s.heap.lookup o with
      | none =>
          simp only [Invocation.bufferDescriptorAux, hl] at h
          cases h
      | some c =>
          cases hc : c.obj with
          | bytes b =>
              have hsome : s.bufferDescriptorAux (fuel + 1) o =
                  some ({ dataOwner := o, offset := 0,
                          ptr := bufferPtrRepr o 0,
                          len := (b.size : Int), readonly := true,
                          contiguous := true } : BufferDescriptor) := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hsome] at h
              have hd := Option.some.inj h
              cases hd
              refine ⟨c, hl, Or.inl ⟨b, hc⟩, ?_, ?_, ?_⟩
              · exact Int.natCast_nonneg b.size
              · show 0 + ((b.size : Int)).toNat ≤ s.payloadExtentOf o c
                have hto : ((b.size : Int)).toNat = b.size := by simp
                rw [hto]
                have hext : s.payloadExtentOf o c = b.size := by
                  simp only [Invocation.payloadExtentOf, hc]
                rw [hext]
                omega
              · simp
          | byteArray ba =>
              have hsome : s.bufferDescriptorAux (fuel + 1) o =
                  some ({ dataOwner := o, offset := 0,
                          ptr := bufferPtrRepr o 0,
                          len := (ba.data.length : Int), readonly := false,
                          contiguous := true } : BufferDescriptor) := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hsome] at h
              have hd := Option.some.inj h
              cases hd
              refine ⟨c, hl, Or.inr ⟨ba, hc⟩, ?_, ?_, ?_⟩
              · exact Int.natCast_nonneg ba.data.length
              · show 0 + ((ba.data.length : Int)).toNat ≤ s.payloadExtentOf o c
                have hto : ((ba.data.length : Int)).toNat = ba.data.length := by simp
                rw [hto]
                have hext : s.payloadExtentOf o c = ba.data.length := by
                  simp only [Invocation.payloadExtentOf, hc]
                rw [hext]
                omega
              · simp
          | memoryView mv =>
              simp only [Invocation.bufferDescriptorAux, hl, hc] at h
              cases hr : s.bufferDescriptorAux fuel mv.exporter with
              | none =>
                  rw [hr] at h
                  cases h
              | some base =>
                  rw [hr] at h
                  dsimp only at h
                  by_cases hb : mv.offset + mv.length ≤ base.len.toNat
                  · rw [if_pos hb] at h
                    have hd := Option.some.inj h
                    obtain ⟨e, hlook, hkind, hlen0, hbound, hptr⟩ :=
                      ih (o := mv.exporter) (d := base) hr
                    cases hd
                    refine ⟨e, hlook, hkind, ?_, ?_, ?_⟩
                    · exact Int.natCast_nonneg mv.length
                    · have hto : ((mv.length : Int)).toNat = mv.length := by simp
                      rw [hto]
                      show base.offset + mv.offset + mv.length ≤
                        s.payloadExtentOf base.dataOwner e
                      omega
                    · simp
                  · rw [if_neg hb] at h
                    cases h
          | _ =>
              have hsome : s.bufferDescriptorAux (fuel + 1) o = none := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hsome] at h
              cases h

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

/-- The faithful M1 image of an invocation with payload extents and bytes for
`bytes`, `str`, `bytearray`, and heap-resolved `memoryview` slices, a
multiplicity-aware reference count, and active-export borrows. -/
def Mem.ofInvocationBuffers (s : Invocation) (views : List ObjId) : Mem :=
  { cells := fun id =>
      (s.heap.lookup id).map (fun e =>
        { gen := 0
          extent := s.payloadExtentOf id e
          bytes := s.payloadByteOf id e
          init := s.payloadInitOf id e
          refs := s.referenceCountMulti id - views.occurs id
          borrows := views.occurs id
          owner := .cpython })
    gens := fun _ => 0
    nextId := heapNextId s.heap
    freeList := [] }

theorem ofInvocationBuffers_WF (s : Invocation) (views : List ObjId) :
    (Mem.ofInvocationBuffers s views).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mem.ofInvocationBuffers]
  · intro id hid
    simp [Mem.ofInvocationBuffers] at hid
  · intro id c hc
    unfold Mem.ofInvocationBuffers at hc
    cases hl : s.heap.lookup id with
    | none => simp [hl] at hc
    | some e =>
        simp only [hl, Option.map_some] at hc
        injection hc with hc'
        rw [← hc']
        rfl
  · intro id hid
    simp [Mem.ofInvocationBuffers] at hid
  · intro id hne
    have hl : ∃ e, s.heap.lookup id = some e := by
      cases h : s.heap.lookup id with
      | none =>
          exfalso
          apply hne
          simp [Mem.ofInvocationBuffers, h]
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hl
    have hlt := heap_lookup_lt_heapNextId 0 he
    show id < heapNextId s.heap
    exact Nat.lt_of_succ_le hlt
  · intro id hid
    cases h : s.heap.lookup id with
    | none => simp [Mem.ofInvocationBuffers, h]
    | some e =>
        exfalso
        have hle : id + 1 ≤ heapNextId s.heap := heap_lookup_lt_heapNextId 0 h
        have hid' : heapNextId s.heap ≤ id := hid
        omega

theorem ofInvocationBuffers_cells_some {s : Invocation} {views : List ObjId}
    {id : AllocId} {e : HeapObject} (hl : s.heap.lookup id = some e) :
    (Mem.ofInvocationBuffers s views).cells id =
      some { gen := 0, extent := s.payloadExtentOf id e, bytes := s.payloadByteOf id e,
             init := s.payloadInitOf id e,
             refs := s.referenceCountMulti id - views.occurs id,
             borrows := views.occurs id, owner := .cpython } := by
  unfold Mem.ofInvocationBuffers
  dsimp only
  rw [hl]
  rfl

private theorem heap_length_modify (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) : (h.modify o f).length = h.length := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o <;> simp [Heap.modify, hio, ih]

private theorem heap_length_incRef (h : Heap) (o : ObjId) :
    (h.incRef o).length = h.length := by
  unfold Heap.incRef
  exact heap_length_modify h o _

private theorem acquire_lookup_map (s : Invocation) (o x : ObjId) :
    ((s.acquire o).heap.lookup x).map (fun e => e.obj) =
      (s.heap.lookup x).map (fun e => e.obj) := by
  change (((s.heap.incRef o).lookup x).map (fun e => e.obj)) =
    (s.heap.lookup x).map (fun e => e.obj)
  rw [Heap.lookup_incRef_map s.heap o x]
  cases h : s.heap.lookup x with
  | none => rfl
  | some e =>
      by_cases hx : x = o <;> simp [hx]

private theorem option_map_obj_none_iff {o1 o2 : Option HeapObject}
    (h : o1.map (fun e => e.obj) = o2.map (fun e => e.obj)) :
    o1 = none ↔ o2 = none := by
  cases o1 <;> cases o2 <;> simp_all

private theorem option_map_obj_some_obj {o1 o2 : Option HeapObject}
    {e1 e2 : HeapObject}
    (h : o1.map (fun e => e.obj) = o2.map (fun e => e.obj))
    (h1 : o1 = some e1) (h2 : o2 = some e2) : e2.obj = e1.obj := by
  rw [h1, h2] at h
  injection h with hh
  exact hh.symm

private theorem bufferDescriptorAux_sameObjs {s1 s2 : Invocation}
    (hso : ∀ x, (s1.heap.lookup x).map (fun e => e.obj) =
                (s2.heap.lookup x).map (fun e => e.obj)) :
    ∀ (fuel : Nat) (x : ObjId),
      s1.bufferDescriptorAux fuel x = s2.bufferDescriptorAux fuel x := by
  intro fuel
  induction fuel with
  | zero => intro x; rfl
  | succ f ih =>
      intro x
      unfold Invocation.bufferDescriptorAux
      have hnone_iff := option_map_obj_none_iff (hso x)
      cases h1 : s1.heap.lookup x with
      | none =>
          have h2 : s2.heap.lookup x = none := hnone_iff.mp h1
          simp only [h1, h2]
      | some e1 =>
          have h2ne : s2.heap.lookup x ≠ none := by
            intro h2n
            have h1n : s1.heap.lookup x = none := hnone_iff.mpr h2n
            rw [h1] at h1n
            cases h1n
          cases h2 : s2.heap.lookup x with
          | none => exact absurd h2 h2ne
          | some e2 =>
              have hobj : e2.obj = e1.obj :=
                option_map_obj_some_obj (hso x) h1 h2
              cases hc : e1.obj with
              | memoryView mv =>
                  have hc2 : e2.obj = .memoryView mv := by rw [hobj, hc]
                  simp only [h1, h2, hc, hc2, ih mv.exporter]
              | _ =>
                  simp only [h1, h2, hc, hobj]

private theorem acquire_bufferDescriptor (s : Invocation) (o id : ObjId) :
    (s.acquire o).bufferDescriptor? id = s.bufferDescriptor? id := by
  unfold Invocation.bufferDescriptor?
  have hlen : (s.acquire o).heap.length = s.heap.length := by
    change (s.heap.incRef o).length = s.heap.length
    exact heap_length_incRef s.heap o
  rw [hlen]
  exact bufferDescriptorAux_sameObjs (s1 := s.acquire o) (s2 := s)
    (fun x => acquire_lookup_map s o x) (s.heap.length + 1) id

private theorem acquire_payloadExtentOf (s : Invocation) (o id : ObjId) (e : HeapObject) :
    (s.acquire o).payloadExtentOf id e = s.payloadExtentOf id e := rfl

private theorem acquire_lookup_none {s : Invocation} {o x : ObjId}
    (h : s.heap.lookup x = none) :
    (s.acquire o).heap.lookup x = none := by
  have hm := acquire_lookup_map s o x
  rw [h] at hm
  cases h2 : (s.acquire o).heap.lookup x with
  | none => rfl
  | some e2 => simp [h2] at hm

private theorem acquire_lookup_some {s : Invocation} {o x : ObjId} {e : HeapObject}
    (h : s.heap.lookup x = some e) :
    ∃ e2, (s.acquire o).heap.lookup x = some e2 ∧ e2.obj = e.obj := by
  have hm := acquire_lookup_map s o x
  rw [h] at hm
  cases h2 : (s.acquire o).heap.lookup x with
  | none => simp [h2] at hm
  | some e2 =>
      simp only [h2, Option.map_some, Option.some.injEq] at hm
      exact ⟨e2, rfl, hm⟩

private theorem acquire_payloadByteOf (s : Invocation) (o id : ObjId) (e : HeapObject) :
    (s.acquire o).payloadByteOf id e = s.payloadByteOf id e := by
  funext i
  unfold Invocation.payloadByteOf
  cases e.obj with
  | memoryView mv =>
      rw [acquire_bufferDescriptor]
      cases hd : s.bufferDescriptor? id with
      | none => simp [hd]
      | some d =>
          simp only [hd]
          cases hl : s.heap.lookup d.dataOwner with
          | none =>
              have hnone := acquire_lookup_none (s := s) (o := o) hl
              simp [hl, hnone]
          | some owner =>
              obtain ⟨owner2, h2, hobj⟩ := acquire_lookup_some (s := s) (o := o) hl
              simp [hl, h2, hobj]
  | _ => simp

private theorem acquire_payloadInitOf (s : Invocation) (o id : ObjId) (e : HeapObject) :
    (s.acquire o).payloadInitOf id e = s.payloadInitOf id e := by
  funext i
  unfold Invocation.payloadInitOf
  rw [acquire_payloadExtentOf]

/-- A concrete C3 pointer to a heap id at offset zero, width one, const. -/
def Ptr.objPtr (id : ObjId) : Ptr :=
  ⟨⟨id, 0⟩, 0, 1, true, false⟩

/-- A descriptor-aware C3 pointer naming a backing owner at an accumulated
offset, width one, generation zero, const. -/
def Ptr.bufferPtr (id : ObjId) (offset : Nat) : Ptr :=
  { prov := { id := id, gen := 0 }, offset := offset, width := 1,
    isConst := true, borrowed := false }

/-- A fixed encoding of a pointer's provenance, offset and generation, used
only to state the `.raw` results of the C3 contracts. -/
def Ptr.rawRepr (p : Ptr) : Nat :=
  p.prov.id * 16777216 + p.offset * 256 + p.prov.gen * 2 +
    (if p.isConst then 1 else 0)

theorem Ptr.rawRepr_bufferPtr (id : ObjId) (offset : Nat) :
    Ptr.rawRepr (Ptr.bufferPtr id offset) = bufferPtrRepr id offset := by
  simp [Ptr.rawRepr, Ptr.bufferPtr, bufferPtrRepr]

end Zjson.Theory.ZigSubset.MemoryModel

namespace Zjson.CPython

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge

theorem allInitB_payloadInit (s : Invocation) (id : ObjId) (e : HeapObject)
    (refs borrows : Nat) :
    ∀ (base n : Nat), base + n ≤ s.payloadExtentOf id e →
      allInitB { gen := 0, extent := s.payloadExtentOf id e,
                 bytes := s.payloadByteOf id e, init := s.payloadInitOf id e,
                 refs := refs, borrows := borrows, owner := .cpython } base n = true := by
  intro base n
  induction n generalizing base with
  | zero => intro _; rfl
  | succ n ih =>
      intro hle
      simp only [allInitB]
      have hbase : base < s.payloadExtentOf id e := by omega
      have hinit : s.payloadInitOf id e base = true := by
        unfold Invocation.payloadInitOf
        simp [hbase]
      change ((s.payloadInitOf id e) base &&
        allInitB { gen := 0, extent := s.payloadExtentOf id e,
                   bytes := s.payloadByteOf id e, init := s.payloadInitOf id e,
                   refs := refs, borrows := borrows, owner := .cpython } (base + 1) n) = true
      rw [hinit]
      simp only [Bool.true_and]
      exact ih (base + 1) (by omega)

/-- A resolved descriptor's backing owner has a concrete payload image cell
covering the slice extent, with the initialized bytes of the slice. -/
theorem Invocation.bufferDescriptor_image_cell {s : Invocation}
    {views : List ObjId} {o : ObjId} {d : BufferDescriptor}
    (hd : s.bufferDescriptor? o = some d) :
    ∃ e : HeapObject, s.heap.lookup d.dataOwner = some e ∧
      ((∃ b : Bytes, e.obj = .bytes b) ∨
       (∃ ba : PyByteArray, e.obj = .byteArray ba)) ∧
      (Mem.ofInvocationBuffers s views).cells d.dataOwner =
        some { gen := 0, extent := s.payloadExtentOf d.dataOwner e,
               bytes := s.payloadByteOf d.dataOwner e,
               init := s.payloadInitOf d.dataOwner e,
               refs := s.referenceCountMulti d.dataOwner - views.occurs d.dataOwner,
               borrows := views.occurs d.dataOwner, owner := .cpython } ∧
      0 ≤ d.len ∧
      d.offset + d.len.toNat ≤ s.payloadExtentOf d.dataOwner e ∧
      allInitB { gen := 0, extent := s.payloadExtentOf d.dataOwner e,
                 bytes := s.payloadByteOf d.dataOwner e,
                 init := s.payloadInitOf d.dataOwner e,
                 refs := s.referenceCountMulti d.dataOwner - views.occurs d.dataOwner,
                 borrows := views.occurs d.dataOwner, owner := .cpython }
        d.offset d.len.toNat = true ∧
      d.ptr = bufferPtrRepr d.dataOwner d.offset := by
  have hd' : s.bufferDescriptorAux (s.heap.length + 1) o = some d := hd
  obtain ⟨e, hlook, hkind, hlen0, hbound, hptr⟩ :=
    Invocation.bufferDescriptorAux_base (s.heap.length + 1) hd'
  refine ⟨e, hlook, hkind, ?_, hlen0, hbound, ?_, hptr⟩
  · exact ofInvocationBuffers_cells_some (s := s) (views := views)
      (id := d.dataOwner) (e := e) hlook
  · exact allInitB_payloadInit s d.dataOwner e
      (s.referenceCountMulti d.dataOwner - views.occurs d.dataOwner)
      (views.occurs d.dataOwner) d.offset d.len.toNat hbound

end Zjson.CPython

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-- Active-view borrow ledger correspondence: the number of active views of an
id never exceeds its owned occurrences. -/
def ViewCorrespondence (s : Invocation) (views : List ObjId) : Prop :=
  ∀ id, views.occurs id ≤ s.owned.occurs id

/-- The payload image invariant over a multiplicity-safe invocation, its
active-view borrow ledger, a unique-token export ledger, and active-export
survival. -/
def ImageInvariant (S : Singletons) (s : Invocation) (views : List ObjId) : Prop :=
  Invocation.MultiSafe S s ∧ ViewCorrespondence s views ∧
    s.tokensNodup ∧ Invocation.ExportSurvival s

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

/-- The payload extent of a live heap object is its exact `BufferLength` for
every buffer-capable kind (`bytes`, `bytearray`, `memoryview`), and the
relation is vacuous for non-buffer objects. -/
theorem payload_BufferLength {s : Invocation} {id : ObjId} {e : HeapObject}
    (hl : s.heap.lookup id = some e) :
    (match e.obj with
     | .bytes b => BufferLength s id (b.size : Int)
     | .byteArray ba => BufferLength s id (ba.data.length : Int)
     | .memoryView mv => BufferLength s id (mv.length : Int)
     | _ => True) := by
  cases hobj : e.obj with
  | bytes b =>
      unfold BufferLength
      simp only [hl]
      rw [hobj]
      rfl
  | byteArray ba =>
      unfold BufferLength
      simp only [hl]
      rw [hobj]
      rfl
  | memoryView mv =>
      unfold BufferLength
      simp only [hl]
      rw [hobj]
      rfl
  | _ => trivial

/-- Descriptor-aware buffer acquisition: borrow the input cell and return its
span, resolving the active descriptor to the backing owner's offset slice. -/
def imageGetBuffer (descOf : ObjId → Option BufferDescriptor)
    (m : Mem) (o : Ptr) : Except BufferFault BufferAcquire :=
  if o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true then
    match m.cells o.prov.id with
    | some c =>
        if c.gen = o.prov.gen ∧ allInitB c 0 c.extent = true then
          match descOf o.prov.id with
          | none =>
              .ok ⟨o, (c.extent : Int),
                m.setCell o.prov.id (addBorrow c)⟩
          | some d =>
              if d.contiguous = true then
                match m.cells d.dataOwner with
                | some owner =>
                    if owner.gen = 0 ∧ 0 ≤ d.len ∧
                       d.offset + d.len.toNat ≤ owner.extent ∧
                       allInitB owner d.offset d.len.toNat = true then
                      .ok ⟨Ptr.bufferPtr d.dataOwner d.offset, d.len,
                        m.setCell o.prov.id (addBorrow c)⟩
                    else .error .other
                | none => .error .other
              else .error .nonContiguous
        else .error .other
    | none => .error .other
  else .error .other

/-- Without a descriptor, the descriptor-aware acquisition agrees with the
concrete input-view acquisition. -/
theorem imageGetBuffer_none_eq_sampleGetBuffer (m : Mem) (o : Ptr) :
    imageGetBuffer (fun _ => none) m o = sampleGetBuffer m o := by
  unfold imageGetBuffer sampleGetBuffer
  by_cases hprop : o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true
  · rw [if_pos hprop, if_pos hprop]
    cases hc : m.cells o.prov.id with
    | none => rfl
    | some c =>
        dsimp only
  · rw [if_neg hprop, if_neg hprop]

/-- The input boundary built from the payload image, with an optional
descriptor lookup for memoryview buffer acquisition. -/
def imageOpsWith (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor) : InputOps :=
  { kind := fun p => kindOf p.prov.id
    unicodeUtf8 := fun m o =>
      if kindOf o.prov.id = .unicode then sampleSpanRead m o else none
    bytesAsStringAndSize := fun m o =>
      if kindOf o.prov.id = .bytes then sampleSpanRead m o else none
    byteArrayAsStringAndSize := fun m o =>
      if kindOf o.prov.id = .byteArray then sampleSpanRead m o else none
    getBuffer := fun m o =>
      if kindOf o.prov.id = .memoryView then
        imageGetBuffer descOf m o
      else .error .other
    releaseBuffer := sampleReleaseBuffer }

/-- The input boundary without descriptor resolution (null descriptor lookup). -/
def imageOps (kindOf : ObjId → InputKind) : InputOps :=
  imageOpsWith kindOf (fun _ => none)

private theorem imageGetBuffer_ok_shape {descOf : ObjId → Option BufferDescriptor}
    {m : Mem} {o : Ptr} {acq : BufferAcquire}
    (h : imageGetBuffer descOf m o = .ok acq) :
    o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true ∧
      ∃ c : Cell, m.cells o.prov.id = some c ∧
        c.gen = o.prov.gen ∧ allInitB c 0 c.extent = true ∧
        acq.after = m.setCell o.prov.id (addBorrow c) ∧
        ((descOf o.prov.id = none ∧ acq.ptr = o ∧ acq.len = (c.extent : Int)) ∨
         ∃ d : BufferDescriptor,
           descOf o.prov.id = some d ∧ d.contiguous = true ∧
           ∃ owner : Cell, m.cells d.dataOwner = some owner ∧
             owner.gen = 0 ∧ 0 ≤ d.len ∧
             d.offset + d.len.toNat ≤ owner.extent ∧
             allInitB owner d.offset d.len.toNat = true ∧
             acq.ptr = Ptr.bufferPtr d.dataOwner d.offset ∧
             acq.len = d.len) := by
  unfold imageGetBuffer at h
  by_cases hprop : o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true
  · rw [if_pos hprop] at h
    cases hc : m.cells o.prov.id with
    | none => simp [hc] at h
    | some c =>
        simp only [hc] at h
        by_cases hcond : c.gen = o.prov.gen ∧ allInitB c 0 c.extent = true
        · rw [if_pos hcond] at h
          cases hd : descOf o.prov.id with
          | none =>
              simp only [hd] at h
              have hacq : acq = ⟨o, (c.extent : Int),
                  m.setCell o.prov.id (addBorrow c)⟩ := by
                simpa using h.symm
              exact ⟨hprop.1, hprop.2.1, hprop.2.2, c, rfl, hcond.1, hcond.2,
                by rw [hacq], Or.inl ⟨rfl, by rw [hacq], by rw [hacq]⟩⟩
          | some d =>
              simp only [hd] at h
              by_cases hcontig : d.contiguous = true
              · rw [if_pos hcontig] at h
                cases ho : m.cells d.dataOwner with
                | none => simp [ho] at h
                | some owner =>
                    simp only [ho] at h
                    by_cases hval : owner.gen = 0 ∧ 0 ≤ d.len ∧
                        d.offset + d.len.toNat ≤ owner.extent ∧
                        allInitB owner d.offset d.len.toNat = true
                    · rw [if_pos hval] at h
                      have hacq : acq = ⟨Ptr.bufferPtr d.dataOwner d.offset, d.len,
                          m.setCell o.prov.id (addBorrow c)⟩ := by
                        simpa using h.symm
                      exact ⟨hprop.1, hprop.2.1, hprop.2.2, c, rfl, hcond.1,
                        hcond.2, by rw [hacq],
                        Or.inr ⟨d, rfl, hcontig, owner, ho, hval.1, hval.2.1,
                          hval.2.2.1, hval.2.2.2, by rw [hacq],
                          by rw [hacq]⟩⟩
                    · rw [if_neg hval] at h
                      simp at h
              · rw [if_neg hcontig] at h
                simp at h
        · rw [if_neg hcond] at h
          simp at h
  · rw [if_neg hprop] at h
    simp at h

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

private theorem ofInvocationBuffers_acquire_eq (s : Invocation) (views : List ObjId)
    (id : ObjId) (e : HeapObject) (hcell : s.heap.lookup id = some e) :
    (Mem.ofInvocationBuffers s views).setCell id
        (addBorrow ({ gen := 0, extent := s.payloadExtentOf id e,
                      bytes := s.payloadByteOf id e,
                      init := s.payloadInitOf id e,
                      refs := s.referenceCountMulti id - views.occurs id,
                      borrows := views.occurs id, owner := .cpython } : Cell)) =
      Mem.ofInvocationBuffers (s.acquire id) (id :: views) := by
  let cellOld : Cell :=
    { gen := 0, extent := s.payloadExtentOf id e, bytes := s.payloadByteOf id e,
      init := s.payloadInitOf id e,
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
  have hext' : s'.payloadExtentOf id e' = s.payloadExtentOf id e := by
    have h1 : s'.payloadExtentOf id e' = s'.payloadExtentOf id e := by
      simp [s', e', Invocation.payloadExtentOf]
    rw [h1]
    simpa [s'] using acquire_payloadExtentOf s id id e
  have hbyte' : s'.payloadByteOf id e' = s.payloadByteOf id e := by
    have h1 : s'.payloadByteOf id e' = s'.payloadByteOf id e := by
      funext i
      simp [s', e', Invocation.payloadByteOf]
    rw [h1]
    simpa [s'] using acquire_payloadByteOf s id id e
  have hinit' : s'.payloadInitOf id e' = s.payloadInitOf id e := by
    have h1 : s'.payloadInitOf id e' = s'.payloadInitOf id e := by
      funext i
      rfl
    rw [h1]
    simpa [s'] using acquire_payloadInitOf s id id e
  have hnewcell_eq : addBorrow cellOld =
      { gen := 0, extent := s'.payloadExtentOf id e', bytes := s'.payloadByteOf id e',
        init := s'.payloadInitOf id e',
        refs := s'.referenceCountMulti id - (id :: views).occurs id,
        borrows := (id :: views).occurs id, owner := .cpython } := by
    unfold addBorrow
    dsimp only [cellOld, e']
    rw [Cell.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact hext'.symm
    · exact hbyte'.symm
    · exact hinit'.symm
    · rw [hrc', hoccCons]
      omega
    · rw [hoccCons]
      omega
  rw [Mem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = id
    · subst hji
      have hleft : ((Mem.ofInvocationBuffers s views).setCell j (addBorrow cellOld)).cells j =
          some (addBorrow cellOld) := by simp [Mem.setCell]
      rw [hleft]
      have hright : (Mem.ofInvocationBuffers s' (j :: views)).cells j =
          some { gen := 0, extent := s'.payloadExtentOf j e', bytes := s'.payloadByteOf j e',
                 init := s'.payloadInitOf j e',
                 refs := s'.referenceCountMulti j - (j :: views).occurs j,
                 borrows := (j :: views).occurs j, owner := .cpython } :=
        ofInvocationBuffers_cells_some (s := s') (views := j :: views)
          (id := j) (e := e') hlook'
      rw [hright]
      simp only [Option.some.injEq]
      exact hnewcell_eq
    · have hset : ((Mem.ofInvocationBuffers s views).setCell id (addBorrow cellOld)).cells j =
          (Mem.ofInvocationBuffers s views).cells j := by simp [Mem.setCell, hji]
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
          have hright : (Mem.ofInvocationBuffers s' (id :: views)).cells j = none := by
            unfold Mem.ofInvocationBuffers
            dsimp only
            rw [hlookEq, hlj]
            rfl
          rw [hright]
          unfold Mem.ofInvocationBuffers
          dsimp only
          rw [hlj]
          rfl
      | some ej =>
          have hright_look : s'.heap.lookup j = some ej := by rw [hlookEq, hlj]
          have hleft_cells : (Mem.ofInvocationBuffers s views).cells j =
              some { gen := 0, extent := s.payloadExtentOf j ej,
                     bytes := s.payloadByteOf j ej, init := s.payloadInitOf j ej,
                     refs := s.referenceCountMulti j - views.occurs j,
                     borrows := views.occurs j, owner := .cpython } :=
            ofInvocationBuffers_cells_some (s := s) (views := views)
              (id := j) (e := ej) hlj
          have hright_cells : (Mem.ofInvocationBuffers s' (id :: views)).cells j =
              some { gen := 0, extent := s'.payloadExtentOf j ej,
                     bytes := s'.payloadByteOf j ej, init := s'.payloadInitOf j ej,
                     refs := s'.referenceCountMulti j - (id :: views).occurs j,
                     borrows := (id :: views).occurs j, owner := .cpython } :=
            ofInvocationBuffers_cells_some (s := s') (views := id :: views)
              (id := j) (e := ej) hright_look
          rw [hleft_cells, hright_cells]
          simp only [Option.some.injEq]
          rw [Cell.mk.injEq]
          refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
          · have h := acquire_payloadExtentOf s id j ej
            simpa [s'] using h.symm
          · have h := acquire_payloadByteOf s id j ej
            simpa [s'] using h.symm
          · have h := acquire_payloadInitOf s id j ej
            simpa [s'] using h.symm
          · rw [hrcj, hoccj]
          · rw [hoccj]
  · funext j
    rfl
  · simp only [Mem.setCell, Mem.ofInvocationBuffers, Invocation.acquire]
    exact (heapNextId_incRef s.heap id).symm
  · rfl

theorem imageOpsWith_admissible (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor) :
    (imageOpsWith kindOf descOf).Admissible := by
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
      imageGetBuffer descOf m o else .error .other) = .ok acq at hok
    rw [if_pos hk] at hok
    obtain ⟨hoff, hwid, hconst, c, hcm, hgen, hall, hafter, hcases⟩ :=
      imageGetBuffer_ok_shape hok
    rcases hcases with
      ⟨_, hptr, hlen⟩ |
      ⟨d, _hd, _hcontig, owner, howner, hogen, _hlen0, hbound, hallD,
        hptr, hlen⟩
    · have hlenNat : acq.len.toNat = c.extent := by
        rw [hlen]
        simp
      rw [hptr, hafter]
      refine ⟨hwid, hconst, ?_⟩
      intro i hi
      have him : i < c.extent := by
        rw [← hlenNat]
        exact hi
      refine ⟨addBorrow c, ?_, ?_, ?_, ?_⟩
      · simp [Mem.setCell]
      · simp [addBorrow, hgen]
      · simp [addBorrow, hoff, hwid]
        omega
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have heq : o.offset + i * o.width + 0 = i := by
          rw [hoff, hwid]
          omega
        show (addBorrow c).init (o.offset + i * o.width + 0) = true
        rw [heq]
        simpa [addBorrow] using allInitB_sound hall i him
    · have hlenNat : acq.len.toNat = d.len.toNat := by
        rw [hlen]
      rw [hptr, hafter]
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      have hi' : i < d.len.toNat := by
        rw [← hlenNat]
        exact hi
      by_cases heq : d.dataOwner = o.prov.id
      · have hownerEq : owner = c := by
          rw [heq] at howner
          rw [hcm] at howner
          exact (Option.some.inj howner).symm
        refine ⟨addBorrow owner, ?_, ?_, ?_, ?_⟩
        · rw [heq]
          simp [Ptr.bufferPtr, Mem.setCell, hownerEq]
        · simp [Ptr.bufferPtr, addBorrow, hogen]
        · simp only [Ptr.bufferPtr, addBorrow, Nat.mul_one]
          omega
        · intro k hk
          simp only [Ptr.bufferPtr] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Ptr.bufferPtr, addBorrow, Nat.mul_one, Nat.add_zero]
          exact allInitB_sound hallD i hi'
      · refine ⟨owner, ?_, ?_, ?_, ?_⟩
        · simp [Ptr.bufferPtr, Mem.setCell, heq]
          exact howner
        · simpa [Ptr.bufferPtr] using hogen
        · simp only [Ptr.bufferPtr, Nat.mul_one]
          omega
        · intro k hk
          simp only [Ptr.bufferPtr] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Ptr.bufferPtr, Nat.mul_one, Nat.add_zero]
          exact allInitB_sound hallD i hi'
  · intro m o acq hk hok
    change kindOf o.prov.id = .memoryView at hk
    change (if kindOf o.prov.id = .memoryView then
      imageGetBuffer descOf m o else .error .other) = .ok acq at hok
    rw [if_pos hk] at hok
    obtain ⟨_, _, _, c, hcm, hgen, _, hafter, _⟩ := imageGetBuffer_ok_shape hok
    exact ⟨c, hcm, hgen, hafter⟩
  · intro m tok m' h
    change sampleReleaseBuffer m tok = some m' at h
    exact sampleReleaseBuffer_contract h
  · intro m tok c hc hgen hbor
    change ∃ m' : Mem, sampleReleaseBuffer m tok = some m'
    exact sampleReleaseBuffer_exists hc hgen hbor

theorem imageOps_admissible (kindOf : ObjId → InputKind) :
    (imageOps kindOf).Admissible :=
  imageOpsWith_admissible kindOf (fun _ => none)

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
        (.raw (bufferPtrRepr id 0)) [.num (st.utf8Length : Int)] s := by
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
      simp [imageOps, imageOpsWith, Ptr.objPtr, hkind]
    rw [hop, hspan']
  · unfold unicodeAsUTF8AndSize
    exact ⟨st, ⟨e, hcell, hstr⟩, hscalar⟩
  · unfold unicodeAsUTF8AndSize
    exact ⟨st, ⟨e, hcell, hstr⟩, by simp [Ptr.rawRepr, Ptr.objPtr, bufferPtrRepr], rfl, rfl⟩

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
        (.int 0) [.num (bufferPtrRepr id 0 : Int), .num (bt.size : Int)] s := by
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
      simp [imageOps, imageOpsWith, Ptr.objPtr, hkind]
    rw [hop, hspan']
  · unfold bytesAsStringAndSize
    exact ⟨bt, ⟨e, hcell, hbytes⟩⟩
  · unfold bytesAsStringAndSize
    exact ⟨bt, ⟨e, hcell, hbytes⟩, rfl, by simp [Ptr.rawRepr, Ptr.objPtr, bufferPtrRepr], rfl⟩

theorem byteArrayPostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject} {ba : PyByteArray}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hba : e.obj = .byteArray ba)
    (hkind : kindOf id = .byteArray) :
    let m := Mem.ofInvocationBuffers s views
    let p := Ptr.objPtr id
    (imageOps kindOf).byteArrayAsStringAndSize m p = some (p, (ba.data.length : Int)) ∧
      (byteArrayAsString E).pre s [.obj (some id)] ∧
      (byteArrayAsString E).postOk s [.obj (some id)]
        (.raw (bufferPtrRepr id 0)) [] s ∧
      (byteArraySize E).pre s [.obj (some id)] ∧
      (byteArraySize E).postOk s [.obj (some id)] (.int (ba.data.length : Int)) [] s := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := s.payloadExtentOf id e, bytes := s.payloadByteOf id e,
      init := s.payloadInitOf id e,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationBuffers s views).cells id = some cell :=
    ofInvocationBuffers_cells_some hcell
  have hext : cell.extent = ba.data.length := by
    simp [cell, hba, Invocation.payloadExtentOf]
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simp [cell, Invocation.payloadInitOf, hk]
  have hspan : sampleSpanRead (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) =
      some (Ptr.objPtr id, (ba.data.length : Int)) := by
    have h := sampleSpanRead_objPtr hcellm rfl hall
    simpa [hext] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hop : (imageOps kindOf).byteArrayAsStringAndSize
        (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) =
        sampleSpanRead (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) := by
      simp [imageOps, imageOpsWith, Ptr.objPtr, hkind]
    rw [hop, hspan]
  · unfold byteArrayAsString
    exact ⟨ba, ⟨e, hcell, hba⟩⟩
  · unfold byteArrayAsString
    exact ⟨ba, ⟨e, hcell, hba⟩, rfl, rfl, rfl⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨e, hcell, hba⟩⟩
  · unfold byteArraySize
    exact ⟨ba, ⟨e, hcell, hba⟩, rfl, rfl, rfl⟩

/-- The memoryview `PyObject_GetBuffer` post realization over the payload
image.  The descriptor-aware acquisition returns the backing owner's
offset-carrying slice pointer, whose raw encoding equals the descriptor's
canonical pointer `d.ptr = bufferPtrRepr d.dataOwner d.offset`, and acquires the
export through `acquireBuffer` so active-export survival holds. -/
theorem getBufferPostOk_realization {S : Singletons} {E : Env} {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject} {mv : PyMemoryView}
    {d : BufferDescriptor} {tok : Nat}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hmv : e.obj = .memoryView mv)
    (hd : s.bufferDescriptor? id = some d)
    (hcontig : d.contiguous = true)
    (hkind : kindOf id = .memoryView)
    (hnotown : id ∉ s.owned)
    (htok : lookupBufferToken s tok = none) :
    let m := Mem.ofInvocationBuffers s views
    let p := Ptr.objPtr id
    let s' := s.acquireBuffer id tok PyBUF_CONTIG_RO d
    ∃ acq : BufferAcquire,
      (imageOpsWith kindOf (fun o => s.bufferDescriptor? o)).getBuffer m p = .ok acq ∧
      (acq.ptr = Ptr.bufferPtr d.dataOwner d.offset ∧
       Ptr.rawRepr acq.ptr = d.ptr) ∧
      acq.len = (mv.length : Int) ∧
      acq.after = Mem.ofInvocationBuffers (s.acquire id) (id :: views) ∧
      ImageInvariant S s' (id :: views) ∧
      (objectGetBuffer E).postOk s
        [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)]
        (.int 0) [.num (d.ptr : Int), .num d.len] s' ∧
      d.len = (mv.length : Int) ∧
      d.ptr = bufferPtrRepr d.dataOwner d.offset ∧
      (objectGetBuffer E).pre s
        [.obj (some id), .num (tok : Int), .num (PyBUF_CONTIG_RO : Int)] ∧
      s'.tokensNodup := by
  dsimp only
  let cell : Cell :=
    { gen := 0, extent := s.payloadExtentOf id e, bytes := s.payloadByteOf id e,
      init := s.payloadInitOf id e,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  have hcellm : (Mem.ofInvocationBuffers s views).cells id = some cell :=
    ofInvocationBuffers_cells_some hcell
  have hall : allInitB cell 0 cell.extent = true := by
    apply allInitB_of_forall
    intro k hk
    simp [cell, Invocation.payloadInitOf, hk]
  have hafter : (Mem.ofInvocationBuffers s views).setCell id (addBorrow cell) =
      Mem.ofInvocationBuffers (s.acquire id) (id :: views) :=
    ofInvocationBuffers_acquire_eq s views id e hcell
  have hlive : s.heap.live id = true := by
    unfold Heap.live
    rw [hcell]
    rfl
  have hd' : s.bufferDescriptorAux (s.heap.length + 1) id = some d := hd
  obtain ⟨_, _, _, hdEq⟩ :=
    Invocation.bufferDescriptorAux_memoryView_some (fuel := s.heap.length) hcell hmv hd'
  have hlen : d.len = (mv.length : Int) := by rw [hdEq]
  have hptr : d.ptr = bufferPtrRepr d.dataOwner d.offset := by rw [hdEq]
  obtain ⟨_, _, _, hdcells, hdlen0, hdbound, hdall, _⟩ :=
    Invocation.bufferDescriptor_image_cell (s := s) (views := views) hd
  have hgetImage : imageGetBuffer (fun o => s.bufferDescriptor? o)
      (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) =
      .ok ⟨Ptr.bufferPtr d.dataOwner d.offset, d.len,
        (Mem.ofInvocationBuffers s views).setCell id (addBorrow cell)⟩ := by
    unfold imageGetBuffer Ptr.objPtr
    dsimp only
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    rw [hcellm]
    dsimp only
    rw [if_pos ⟨rfl, hall⟩]
    rw [hd]
    dsimp only
    rw [if_pos hcontig]
    rw [hdcells]
    dsimp only
    rw [if_pos ⟨rfl, hdlen0, hdbound, hdall⟩]
  have hget : (imageOpsWith kindOf (fun o => s.bufferDescriptor? o)).getBuffer
      (Mem.ofInvocationBuffers s views) (Ptr.objPtr id) =
      .ok ⟨Ptr.bufferPtr d.dataOwner d.offset, d.len,
        Mem.ofInvocationBuffers (s.acquire id) (id :: views)⟩ := by
    unfold imageOpsWith
    dsimp only
    change (if kindOf id = .memoryView then
      imageGetBuffer (fun o => s.bufferDescriptor? o)
        (Mem.ofInvocationBuffers s views) (Ptr.objPtr id)
      else .error .other) = _
    rw [if_pos hkind, hgetImage, hafter]
  have hms' : Invocation.MultiSafe S
      (s.acquireBuffer id tok PyBUF_CONTIG_RO d) := by
    change Invocation.MultiSafe S (s.acquire id)
    exact Invocation.acquire_multiSafe hinv.1 hlive
  have himg' : ImageInvariant S
      (s.acquireBuffer id tok PyBUF_CONTIG_RO d) (id :: views) := by
    refine ⟨hms', ?_, ?_, ?_⟩
    · intro j
      change (id :: views).occurs j ≤
        (s.acquireBuffer id tok PyBUF_CONTIG_RO d).owned.occurs j
      change (id :: views).occurs j ≤ (id :: s.owned).occurs j
      by_cases hji : j = id
      · subst hji
        have hown0 : s.owned.occurs j = 0 := List.occurs_eq_zero_of_not_mem hnotown
        have hview0 : views.occurs j = 0 := by
          have hle := hinv.2.1 j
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
        exact hinv.2.1 j
    · exact acquireBuffer_preserves_tokensNodup (s := s) (o := id) (tok := tok)
        (flags := PyBUF_CONTIG_RO) (d := d) hinv.2.2.1 htok
    · exact Invocation.acquireBuffer_exportSurvival (S := S)
        hinv.1 hinv.2.2.2 hlive hnotown
  have htokNat : ((tok : Int)).toNat = tok := by simp
  have hflagsNat : ((PyBUF_CONTIG_RO : Int)).toNat = PyBUF_CONTIG_RO := by decide
  refine ⟨⟨Ptr.bufferPtr d.dataOwner d.offset, d.len,
      Mem.ofInvocationBuffers (s.acquire id) (id :: views)⟩,
    ?_, ⟨rfl, ?_⟩, hlen, rfl, himg', ?_, hlen, hptr, ?_, ?_⟩
  · exact hget
  · show Ptr.rawRepr (Ptr.bufferPtr d.dataOwner d.offset) = d.ptr
    rw [hptr, Ptr.rawRepr_bufferPtr]
  · unfold objectGetBuffer
    refine ⟨Int.natCast_nonneg tok, rfl, d, hd, hcontig, rfl, rfl, ?_⟩
    show s.acquireBuffer id ((tok : Int)).toNat ((PyBUF_CONTIG_RO : Int)).toNat d =
      s.acquireBuffer id tok PyBUF_CONTIG_RO d
    rw [htokNat, hflagsNat]
  · unfold objectGetBuffer
    refine ⟨Int.natCast_nonneg tok, hinv.2.2.1, hlive, hnotown, rfl, ?_⟩
    rw [htokNat]
    exact htok
  · exact acquireBuffer_preserves_tokensNodup (s := s) (o := id) (tok := tok)
      (flags := PyBUF_CONTIG_RO) (d := d) hinv.2.2.1 htok

/-- A non-contiguous memoryview is refused with the exact `BufferError` class
and a state change confined to the error slot. -/
theorem getBufferPostErr_realization {E : Env} {s : Invocation}
    {id : ObjId} {e : HeapObject} {mv : PyMemoryView} {d : BufferDescriptor}
    (hcell : s.heap.lookup id = some e)
    (hmv : e.obj = .memoryView mv)
    (hd : s.bufferDescriptor? id = some d)
    (hnc : mv.contiguous = false) :
    ∃ e : PyErr, e.cls = .buffer ∧
      (objectGetBuffer E).postErr s
        [.obj (some id), .num (0 : Int), .num (PyBUF_CONTIG_RO : Int)]
        (.int (-1)) [] e (s.raise e) := by
  refine ⟨⟨.buffer, "buffer is not contiguous", none, none⟩, rfl, ?_⟩
  unfold objectGetBuffer
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [bufferRefusalClass_memoryView_noncontiguous hcell hmv hnc]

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

private theorem bufferDescriptor_eq_of_heap_maps {s t : Invocation}
    (hlen : t.heap.length = s.heap.length)
    (hmap : ∀ x, (t.heap.lookup x).map (fun e => e.obj) =
                   (s.heap.lookup x).map (fun e => e.obj))
    (x : ObjId) :
    t.bufferDescriptor? x = s.bufferDescriptor? x := by
  unfold Invocation.bufferDescriptor?
  rw [hlen]
  exact bufferDescriptorAux_sameObjs (s1 := t) (s2 := s) hmap
    (s.heap.length + 1) x

private theorem payloadByteOf_eq_of_heap_maps {s t : Invocation}
    (hlen : t.heap.length = s.heap.length)
    (hmap : ∀ x, (t.heap.lookup x).map (fun e => e.obj) =
                   (s.heap.lookup x).map (fun e => e.obj))
    (id : ObjId) (e : HeapObject) :
    t.payloadByteOf id e = s.payloadByteOf id e := by
  funext i
  unfold Invocation.payloadByteOf
  cases ho : e.obj with
  | memoryView mv =>
      rw [bufferDescriptor_eq_of_heap_maps hlen hmap id]
      cases hd : s.bufferDescriptor? id with
      | none => simp [hd]
      | some d =>
          simp only [hd]
          cases hl : s.heap.lookup d.dataOwner with
          | none =>
              have hm := hmap d.dataOwner
              rw [hl] at hm
              cases ht : t.heap.lookup d.dataOwner with
              | none => simp [ht]
              | some e' => simp [ht] at hm
          | some owner =>
              have hm := hmap d.dataOwner
              rw [hl] at hm
              cases ht : t.heap.lookup d.dataOwner with
              | none => simp [ht] at hm
              | some owner' =>
                  rw [ht] at hm
                  simp only [hl, Option.map_some, Option.some.injEq] at hm
                  show owner'.obj.payloadByte (d.offset + i) =
                    owner.obj.payloadByte (d.offset + i)
                  rw [hm]
  | _ => rfl

/-- Releasing an active export through its token leaves the buffer image equal
to decrementing one borrow on the released view cell, because active-export
survival keeps the cell live and preserves its object. -/
theorem ofInvocationBuffers_releaseBufferToken_eq {s : Invocation}
    {views : List ObjId} {id : ObjId} {e : HeapObject}
    {tok : Nat} {b : BufferExport}
    (hcell : s.heap.lookup id = some e)
    (htok : lookupBufferToken s tok = some b)
    (hview : b.viewObj = id)
    (hviewsMem : id ∈ views) (hownedMem : id ∈ s.owned)
    (hcorr : views.occurs id ≤ s.owned.occurs id)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    (Mem.ofInvocationBuffers s views).setCell id
        (subBorrow ⟨0, s.payloadExtentOf id e, s.payloadByteOf id e,
          s.payloadInitOf id e, s.referenceCountMulti id - views.occurs id,
          views.occurs id, .cpython⟩) =
      Mem.ofInvocationBuffers (s.releaseBufferToken tok)
        (views.removeFirstOwned id) := by
  let cellOld : Cell :=
    { gen := 0, extent := s.payloadExtentOf id e,
      bytes := s.payloadByteOf id e, init := s.payloadInitOf id e,
      refs := s.referenceCountMulti id - views.occurs id,
      borrows := views.occurs id, owner := .cpython }
  let t : Invocation := s.releaseBufferToken tok
  let views' : List ObjId := views.removeFirstOwned id
  obtain ⟨e', hlookDrop, hobj'⟩ := Heap.lookup_dropEdge_survive hcell hsurv
  have htHeap : t.heap = s.heap.dropEdge id := by
    dsimp only [t]
    rw [releaseBufferToken_heap htok, hview]
  have htOwned : t.owned = s.owned.removeFirstOwned id := by
    dsimp only [t]
    rw [releaseBufferToken_owned htok, hview]
  have hlook_t : t.heap.lookup id = some e' := by
    rw [htHeap]
    exact hlookDrop
  have hoccViews' : views'.occurs id = views.occurs id - 1 := by
    simpa [views'] using
      List.occurs_removeFirstOwned (l := views) (o := id) hviewsMem
  have hviewsPos : 0 < views.occurs id := List.occurs_pos_of_mem hviewsMem
  have hmultRel : t.multiplicity id = s.multiplicity id - 1 := by
    rw [Invocation.multiplicity_eq_occurs t id,
      Invocation.multiplicity_eq_occurs s id, htOwned]
    exact List.occurs_removeFirstOwned (l := s.owned) (o := id) hownedMem
  have hedgeRel : t.heap.edgeCount id = s.heap.edgeCount id := by
    rw [htHeap]
    exact Heap.edgeCount_dropEdge_survive hcell hsurv id
  have hrcRel : t.referenceCountMulti id = s.referenceCountMulti id - 1 := by
    unfold Invocation.referenceCountMulti
    rw [hedgeRel, hmultRel]
    have hpos : 0 < s.multiplicity id := by
      rw [Invocation.multiplicity_eq_occurs]
      exact List.occurs_pos_of_mem hownedMem
    omega
  have hviewsLeRc : views.occurs id ≤ s.referenceCountMulti id := by
    unfold Invocation.referenceCountMulti
    rw [Invocation.multiplicity_eq_occurs s id]
    omega
  have hlenDrop : (s.heap.dropEdge id).length = s.heap.length := by
    unfold Heap.dropEdge
    rw [hcell]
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
      exact heap_length_modify s.heap id (fun e => { e with refcnt := e.refcnt - 1 })
  have hlenT : t.heap.length = s.heap.length := by
    rw [htHeap]
    exact hlenDrop
  have hmapObj : ∀ x, (t.heap.lookup x).map (fun e => e.obj) =
      (s.heap.lookup x).map (fun e => e.obj) := by
    intro x
    rw [htHeap]
    by_cases hxi : x = id
    · subst hxi
      rw [hlookDrop, hcell]
      simp [hobj']
    · rw [Heap.lookup_dropEdge_of_ne s.heap (o := id) (x := x) hxi]
  have hext' : s.payloadExtentOf id e' = s.payloadExtentOf id e := by
    simp only [Invocation.payloadExtentOf, hobj']
  have hextT : t.payloadExtentOf id e' = s.payloadExtentOf id e := by
    change s.payloadExtentOf id e' = s.payloadExtentOf id e
    exact hext'
  have hbyteObj : t.payloadByteOf id e' = t.payloadByteOf id e := by
    unfold Invocation.payloadByteOf
    rw [hobj']
  have hbyteTS : t.payloadByteOf id e = s.payloadByteOf id e :=
    payloadByteOf_eq_of_heap_maps hlenT hmapObj id e
  have hinit' : t.payloadInitOf id e' = s.payloadInitOf id e := by
    funext k
    unfold Invocation.payloadInitOf
    rw [hextT]
  have hnewcell_eq : subBorrow cellOld =
      { gen := 0, extent := t.payloadExtentOf id e', bytes := t.payloadByteOf id e',
        init := t.payloadInitOf id e',
        refs := t.referenceCountMulti id - views'.occurs id,
        borrows := views'.occurs id, owner := .cpython } := by
    unfold subBorrow
    dsimp only [cellOld]
    rw [Cell.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact hextT.symm
    · exact (hbyteObj.trans hbyteTS).symm
    · exact hinit'.symm
    · rw [hrcRel, hoccViews']
      omega
    · rw [hoccViews']
  rw [Mem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = id
    · subst hji
      have hleft : ((Mem.ofInvocationBuffers s views).setCell j
          (subBorrow cellOld)).cells j = some (subBorrow cellOld) := by
        simp [Mem.setCell]
      rw [hleft]
      have hright : (Mem.ofInvocationBuffers t views').cells j =
          some { gen := 0, extent := t.payloadExtentOf j e',
                 bytes := t.payloadByteOf j e', init := t.payloadInitOf j e',
                 refs := t.referenceCountMulti j - views'.occurs j,
                 borrows := views'.occurs j, owner := .cpython } :=
        ofInvocationBuffers_cells_some (s := t) (views := views')
          (id := j) (e := e') hlook_t
      rw [hright]
      simp only [Option.some.injEq]
      exact hnewcell_eq
    · have hset : ((Mem.ofInvocationBuffers s views).setCell id
          (subBorrow cellOld)).cells j =
          (Mem.ofInvocationBuffers s views).cells j := by
        simp [Mem.setCell, hji]
      rw [hset]
      have hlookEq : t.heap.lookup j = s.heap.lookup j := by
        rw [htHeap]
        exact Heap.lookup_dropEdge_of_ne s.heap (o := id) (x := j) hji
      have hrcj : t.referenceCountMulti j = s.referenceCountMulti j := by
        have hmultj : t.multiplicity j = s.multiplicity j := by
          rw [Invocation.multiplicity_eq_occurs t j,
            Invocation.multiplicity_eq_occurs s j, htOwned]
          exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id)
            (x := j) hji
        have hedgej : t.heap.edgeCount j = s.heap.edgeCount j := by
          rw [htHeap]
          exact Heap.edgeCount_dropEdge_survive hcell hsurv j
        unfold Invocation.referenceCountMulti
        rw [hedgej, hmultj]
      have hoccjViews : views'.occurs j = views.occurs j := by
        simpa [views'] using
          List.occurs_removeFirstOwned_of_ne (l := views) (o := id) (x := j) hji
      cases hlj : s.heap.lookup j with
      | none =>
          have hlookj_t : t.heap.lookup j = none := by rw [hlookEq, hlj]
          have hright : (Mem.ofInvocationBuffers t views').cells j = none := by
            unfold Mem.ofInvocationBuffers
            dsimp only
            rw [hlookj_t]
            rfl
          rw [hright]
          unfold Mem.ofInvocationBuffers
          dsimp only
          rw [hlj]
          rfl
      | some ej =>
          have hlookj_t : t.heap.lookup j = some ej := by rw [hlookEq, hlj]
          have hleft_cells : (Mem.ofInvocationBuffers s views).cells j =
              some { gen := 0, extent := s.payloadExtentOf j ej,
                     bytes := s.payloadByteOf j ej, init := s.payloadInitOf j ej,
                     refs := s.referenceCountMulti j - views.occurs j,
                     borrows := views.occurs j, owner := .cpython } :=
            ofInvocationBuffers_cells_some (s := s) (views := views)
              (id := j) (e := ej) hlj
          have hright_cells : (Mem.ofInvocationBuffers t views').cells j =
              some { gen := 0, extent := t.payloadExtentOf j ej,
                     bytes := t.payloadByteOf j ej, init := t.payloadInitOf j ej,
                     refs := t.referenceCountMulti j - views'.occurs j,
                     borrows := views'.occurs j, owner := .cpython } :=
            ofInvocationBuffers_cells_some (s := t) (views := views')
              (id := j) (e := ej) hlookj_t
          rw [hleft_cells, hright_cells]
          simp only [Option.some.injEq]
          rw [Cell.mk.injEq]
          refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, rfl⟩
          · have hb := payloadByteOf_eq_of_heap_maps hlenT hmapObj j ej
            exact hb.symm
          · rw [hrcj, hoccjViews]
          · rw [hoccjViews]
  · funext j
    rfl
  · have htheap : t.heap = s.heap.dropEdge id := htHeap
    simp only [Mem.setCell, Mem.ofInvocationBuffers]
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
  have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2.1 id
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
      have hle := hinv.2.1 j
      omega
    · rw [List.occurs_removeFirstOwned_of_ne (l := views) (o := id) (x := j) hji,
        List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id) (x := j) hji]
      exact hinv.2.1 j
  refine ⟨Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id),
    ?_, rfl, ⟨hmultiRel, hcorr', ?_, ?_⟩⟩
  · have hop : (imageOps kindOf).releaseBuffer (Mem.ofInvocationPayload s views)
        (Ptr.objPtr id) =
        sampleReleaseBuffer (Mem.ofInvocationPayload s views) (Ptr.objPtr id) := rfl
    rw [hop, hsample, himgEq]
  · simpa [Invocation.releaseOne] using hinv.2.2.1
  · exact Invocation.releaseOne_exportSurvival hinv.2.2.2 hmemOwn

theorem releaseBufferPostOk_realization_oneView {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    {tok : Int} {b : BufferExport}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hviews : views.occurs id = 1)
    (howned : s.owned.occurs id = 1)
    (herr : id ∉ s.errRefs) (hnonneg : 0 ≤ tok)
    (htok : lookupBufferToken s tok.toNat = some b)
    (hview : b.viewObj = id) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    ∃ m' : Mem,
      (imageOps kindOf).releaseBuffer m p = some m' ∧
        m' = Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
          (views.removeFirstOwned id) ∧
        m'.cells id = some (subBorrow
          ⟨0, e.obj.payloadExtent, e.obj.payloadByte, e.obj.payloadInit,
            s.referenceCountMulti id - views.occurs id, views.occurs id,
            .cpython⟩) ∧
        ImageInvariant S (s.releaseBufferToken tok.toNat)
          (views.removeFirstOwned id) ∧
        (bufferRelease E).postOk s [.num tok] .null []
          (s.releaseBufferToken tok.toNat) ∧
        (bufferRelease E).pre s [.num tok] ∧
        (s.releaseBufferToken tok.toNat).tokensNodup ∧
        (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
        b ∉ (s.releaseBufferToken tok.toNat).buffers ∧
        (s.releaseBufferToken tok.toNat).buffers =
          s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) := by
  dsimp only
  have hviewsPos : 0 < views.occurs id := by omega
  have hmemViews : id ∈ views := list_mem_of_occurs_pos_c3 hviewsPos
  have hmemOwn : id ∈ s.owned := by
    apply list_mem_of_occurs_pos_c3
    omega
  have hownB : b.viewObj ∈ s.owned := by rw [hview]; exact hmemOwn
  have herrB : b.viewObj ∉ s.errRefs := by rw [hview]; exact herr
  have hbMem : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  obtain ⟨c, hlook, hsurvB⟩ :=
    Invocation.ExportSurvival.survives hinv.2.2.2 hbMem hownB
  have hsurv : e.immortal = true ∨ 2 ≤ e.refcnt := by
    rw [hview] at hlook
    rw [hcell] at hlook
    have hce : c = e := (Option.some.inj hlook).symm
    rw [hce] at hsurvB
    exact hsurvB
  obtain ⟨m', hrel, hm', himg⟩ :=
    releaseBuffer_realization_core kindOf hinv hcell (by omega) herr hsurv
  have hmemRel : Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
        (views.removeFirstOwned id) =
      Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) := by
    unfold Mem.ofInvocationPayload Invocation.referenceCountMulti Invocation.multiplicity
      Invocation.releaseOne
    simp only [releaseBufferToken_heap htok, releaseBufferToken_owned htok, hview]
  have hmTok : m' = Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id) := by
    rw [hm']
    exact hmemRel.symm
  have hcellEq : m'.cells id = some (subBorrow
      ⟨0, e.obj.payloadExtent, e.obj.payloadByte, e.obj.payloadInit,
        s.referenceCountMulti id - views.occurs id, views.occurs id,
        .cpython⟩) := by
    have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2.1 id
    rw [hm', ← ofInvocationPayload_release_eq hcell hmemViews hmemOwn hcorr hsurv]
    simp [Mem.setCell]
  have himgTok : ImageInvariant S (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id) := by
    refine ⟨releaseBufferToken_multiSafe hinv.1 htok hownB herrB, ?_, ?_, ?_⟩
    · intro j
      have hvc := himg.2.1 j
      rw [releaseBufferToken_owned htok, hview]
      exact hvc
    · exact releaseBufferToken_preserves_tokensNodup hinv.2.2.1
    · exact Invocation.releaseBufferToken_exportSurvival hinv.2.2.2 htok hownB
  have hpreR : (bufferRelease E).pre s [.num tok] := by
    unfold bufferRelease
    exact ⟨hnonneg, hinv.2.2.1, b, htok, hownB, herrB⟩
  have hex := bufferRelease_exact_single_record hinv.2.2.1 htok hownB
  refine ⟨m', hrel, hmTok, hcellEq, himgTok, ?_, hpreR, himgTok.2.2.1,
    hex.1, hex.2.2.1, hex.2.2.2.1⟩
  · unfold bufferRelease
    exact ⟨hnonneg, b, htok, hownB, herrB, rfl, rfl, rfl⟩

theorem releaseBufferOnePostOk_realization {S : Singletons} {E : Env}
    {s : Invocation} {views : List ObjId} {id : ObjId} {e : HeapObject}
    {tok : Int} {b : BufferExport}
    (kindOf : ObjId → InputKind)
    (hinv : ImageInvariant S s views)
    (hcell : s.heap.lookup id = some e)
    (hviews : 1 ≤ views.occurs id)
    (herr : id ∉ s.errRefs) (hnonneg : 0 ≤ tok)
    (htok : lookupBufferToken s tok.toNat = some b)
    (hview : b.viewObj = id) :
    let m := Mem.ofInvocationPayload s views
    let p := Ptr.objPtr id
    ∃ m' : Mem,
      (imageOps kindOf).releaseBuffer m p = some m' ∧
        m' = Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
          (views.removeFirstOwned id) ∧
        m'.cells id = some (subBorrow
          ⟨0, e.obj.payloadExtent, e.obj.payloadByte, e.obj.payloadInit,
            s.referenceCountMulti id - views.occurs id, views.occurs id,
            .cpython⟩) ∧
        ImageInvariant S (s.releaseBufferToken tok.toNat)
          (views.removeFirstOwned id) ∧
        (bufferReleaseOne E).postOk s [.num tok] .null []
          (s.releaseBufferToken tok.toNat) ∧
        (bufferReleaseOne E).pre s [.num tok] ∧
        (s.releaseBufferToken tok.toNat).tokensNodup ∧
        (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
        b ∉ (s.releaseBufferToken tok.toNat).buffers ∧
        (s.releaseBufferToken tok.toNat).buffers =
          s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) := by
  dsimp only
  have hviewsPos : 0 < views.occurs id := by omega
  have hmemViews : id ∈ views := list_mem_of_occurs_pos_c3 hviewsPos
  have hcorr : views.occurs id ≤ s.owned.occurs id := hinv.2.1 id
  have hownedPos : 0 < s.owned.occurs id := by omega
  have hmemOwn : id ∈ s.owned := list_mem_of_occurs_pos_c3 hownedPos
  have hownB : b.viewObj ∈ s.owned := by rw [hview]; exact hmemOwn
  have herrB : b.viewObj ∉ s.errRefs := by rw [hview]; exact herr
  have hbMem : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  obtain ⟨c, hlook, hsurvB⟩ :=
    Invocation.ExportSurvival.survives hinv.2.2.2 hbMem hownB
  have hsurv : e.immortal = true ∨ 2 ≤ e.refcnt := by
    rw [hview] at hlook
    rw [hcell] at hlook
    have hce : c = e := (Option.some.inj hlook).symm
    rw [hce] at hsurvB
    exact hsurvB
  obtain ⟨m', hrel, hm', himg⟩ :=
    releaseBuffer_realization_core kindOf hinv hcell hviews herr hsurv
  have hmemRel : Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
        (views.removeFirstOwned id) =
      Mem.ofInvocationPayload (s.releaseOne id) (views.removeFirstOwned id) := by
    unfold Mem.ofInvocationPayload Invocation.referenceCountMulti Invocation.multiplicity
      Invocation.releaseOne
    simp only [releaseBufferToken_heap htok, releaseBufferToken_owned htok, hview]
  have hmTok : m' = Mem.ofInvocationPayload (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id) := by
    rw [hm']
    exact hmemRel.symm
  have hcellEq : m'.cells id = some (subBorrow
      ⟨0, e.obj.payloadExtent, e.obj.payloadByte, e.obj.payloadInit,
        s.referenceCountMulti id - views.occurs id, views.occurs id,
        .cpython⟩) := by
    rw [hm', ← ofInvocationPayload_release_eq hcell hmemViews hmemOwn hcorr hsurv]
    simp [Mem.setCell]
  have himgTok : ImageInvariant S (s.releaseBufferToken tok.toNat)
      (views.removeFirstOwned id) := by
    refine ⟨releaseBufferToken_multiSafe hinv.1 htok hownB herrB, ?_, ?_, ?_⟩
    · intro j
      have hvc := himg.2.1 j
      rw [releaseBufferToken_owned htok, hview]
      exact hvc
    · exact releaseBufferToken_preserves_tokensNodup hinv.2.2.1
    · exact Invocation.releaseBufferToken_exportSurvival hinv.2.2.2 htok hownB
  have hpreR : (bufferReleaseOne E).pre s [.num tok] := by
    unfold bufferReleaseOne
    exact ⟨hnonneg, hinv.2.2.1, b, htok, hownB, herrB⟩
  have hex := bufferRelease_exact_single_record hinv.2.2.1 htok hownB
  refine ⟨m', hrel, hmTok, hcellEq, himgTok, ?_, hpreR, himgTok.2.2.1,
    hex.1, hex.2.2.1, hex.2.2.2.1⟩
  · unfold bufferReleaseOne
    exact ⟨hnonneg, b, htok, hownB, herrB, rfl, rfl, rfl⟩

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

namespace Zjson.Theory.ZigSubset.MemoryModel

open Zjson.CPython

theorem Ptr.rawRepr_objPtr (id : ObjId) :
    Ptr.rawRepr (Ptr.objPtr id) = bufferPtrRepr id 0 := by
  simp [Ptr.rawRepr, Ptr.objPtr, bufferPtrRepr]

end Zjson.Theory.ZigSubset.MemoryModel
