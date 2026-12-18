/-
The CPython buffer-protocol model: descriptor resolution from the heap,
contiguity/read-only request vocabulary, active-export token ledger, and the
active-export invariant.  The resolution walks a memoryview exporter chain
within a fuel bound derived from the heap length, accumulates offsets, and
combines the view's readonly and contiguity flags with the backing object's.
An active export records the scalar token, the input object whose owned
reference the release discharges, the resolved descriptor and the flags.
-/
import Zjson.CPython.Object
import Zjson.CPython.Heap
import Zjson.CPython.Refcount
import Zjson.CPython.Multiplicity
import Zjson.CPython.Ownership

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON

/-- Resolve the buffer descriptor of `o` with a fuel bound, following the
memoryview exporter edge and accumulating slice offsets. -/
def Invocation.bufferDescriptorAux (s : Invocation) : Nat → ObjId → Option BufferDescriptor
  | 0, _ => Option.none
  | fuel + 1, o =>
      match s.heap.lookup o with
      | none => Option.none
      | some c =>
          match c.obj with
          | .bytes b =>
              some { dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
                     len := (b.size : Int), readonly := true, contiguous := true }
          | .byteArray ba =>
              some { dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
                     len := (ba.data.length : Int), readonly := false, contiguous := true }
          | .memoryView mv =>
              match s.bufferDescriptorAux fuel mv.exporter with
              | none => Option.none
              | some base =>
                  if mv.offset + mv.length ≤ base.len.toNat then
                    some { dataOwner := base.dataOwner,
                           offset := base.offset + mv.offset,
                           ptr := bufferPtrRepr base.dataOwner (base.offset + mv.offset),
                           len := (mv.length : Int),
                           readonly := base.readonly || mv.readonly,
                           contiguous := base.contiguous && mv.contiguous }
                  else Option.none
          | _ => Option.none

/-- The resolved buffer descriptor of `o`, with fuel one past the heap size. -/
def Invocation.bufferDescriptor? (s : Invocation) (o : ObjId) : Option BufferDescriptor :=
  s.bufferDescriptorAux (s.heap.length + 1) o

/-- The refusal class for `PyObject_GetBuffer`: non-contiguous memoryview is a
`BufferError`, a missing or non-buffer cell is a `TypeError`, and supported
buffer sources have no refusal. -/
def Invocation.bufferRefusalClass (s : Invocation) (o : ObjId) : Option PyExcClass :=
  match s.heap.lookup o with
  | none => some .type
  | some c =>
      match c.obj with
      | .bytes _ => Option.none
      | .byteArray _ => Option.none
      | .memoryView mv => if mv.contiguous then Option.none else some .buffer
      | _ => some .type

/-- First matching export token in an export list. -/
def lookupBufferTokenList : List BufferExport → Nat → Option BufferExport
  | [], _ => Option.none
  | b :: rest, tok =>
      if b.token = tok then some b else lookupBufferTokenList rest tok

/-- The active export carrying scalar token `tok`, if any. -/
def lookupBufferToken (s : Invocation) (tok : Nat) : Option BufferExport :=
  lookupBufferTokenList s.buffers tok

/-- Acquire a buffer export: take an owned reference to `o` and install the
export record. -/
def Invocation.acquireBuffer (s : Invocation) (o : ObjId) (tok : Nat)
    (flags : Nat) (d : BufferDescriptor) : Invocation :=
  let s1 := s.acquire o
  { s1 with buffers := { token := tok, viewObj := o, descriptor := d, flags := flags } :: s1.buffers }

/-- Release exports with token `tok`: discharge one owned occurrence of the
first matching export's view object and remove every ledger record carrying
`tok`.  An absent token leaves the state unchanged. -/
def Invocation.releaseBufferToken (s : Invocation) (tok : Nat) : Invocation :=
  match lookupBufferToken s tok with
  | none => s
  | some b =>
      { (s.releaseOne b.viewObj) with
        buffers := s.buffers.filter (fun x => decide (x.token ≠ tok)) }

/-- Number of active exports whose backing data owner is `o`. -/
def Invocation.activeExportCount (s : Invocation) (o : ObjId) : Nat :=
  (s.buffers.filter (fun b => decide (b.descriptor.dataOwner = o))).length

/-- A descriptor names a live backing allocation whose exact buffer length
covers the slice, with canonical pointer representation and non-negative
length. -/
def HeapDescriptorWellFormed (h : Heap) (d : BufferDescriptor) : Prop :=
  ∃ (c : HeapObject) (cap : Int),
    h.lookup d.dataOwner = some c ∧
    c.obj.bufferLength? = some cap ∧
    0 ≤ d.len ∧
    d.offset + d.len.toNat ≤ cap.toNat ∧
    d.ptr = bufferPtrRepr d.dataOwner d.offset

@[reducible] def DescriptorWellFormed (s : Invocation) (d : BufferDescriptor) : Prop :=
  HeapDescriptorWellFormed s.heap d

/-- The active export ledger carries a unique token per record. -/
@[reducible] def Invocation.tokensNodup (s : Invocation) : Prop :=
  (s.buffers.map (fun b => b.token)).Nodup

/-- The active-export invariant: unique tokens, every view object owned and
live, every descriptor contiguous and well-formed over a live backing cell. -/
@[reducible] def BufferInvariant (s : Invocation) : Prop :=
  (s.buffers.map (fun b => b.token)).Nodup ∧
  ∀ b ∈ s.buffers,
    b.viewObj ∈ s.owned ∧
    s.heap.live b.viewObj = true ∧
    b.descriptor.contiguous = true ∧
    DescriptorWellFormed s b.descriptor

theorem BufferInvariant.tokensNodup {s : Invocation} (h : BufferInvariant s) :
    s.tokensNodup := h.1

/-- Active-export survival: every active export's view object has a live cell
whose reference count exceeds the invocation's own owned occurrences, or is
immortal.  This excludes the last-reference erasure on an active export. -/
def Invocation.ExportSurvival (s : Invocation) : Prop :=
  ∀ b ∈ s.buffers,
    ∃ c : HeapObject, s.heap.lookup b.viewObj = some c ∧
      (c.immortal = true ∨ s.owned.occurs b.viewObj + 1 ≤ c.refcnt)

/-- Under an owned occurrence, active-export survival gives a two-reference
margin or immortality, so dropping one edge preserves the cell. -/
theorem Invocation.ExportSurvival.survives {s : Invocation}
    {b : BufferExport} (hsurv : Invocation.ExportSurvival s)
    (hb : b ∈ s.buffers) (hown : b.viewObj ∈ s.owned) :
    ∃ c : HeapObject, s.heap.lookup b.viewObj = some c ∧
      (c.immortal = true ∨ 2 ≤ c.refcnt) := by
  obtain ⟨c, hlook, hcond⟩ := hsurv b hb
  refine ⟨c, hlook, ?_⟩
  rcases hcond with himm | hle
  · exact Or.inl himm
  · right
    have hpos : 0 < s.owned.occurs b.viewObj := List.occurs_pos_of_mem hown
    omega

/-- Resolving a descriptor produces a well-formed descriptor over the heap. -/
theorem Invocation.bufferDescriptorAux_wf {s : Invocation} :
    ∀ (fuel : Nat) {o : ObjId} {d : BufferDescriptor},
      s.bufferDescriptorAux fuel o = some d → DescriptorWellFormed s d := by
  intro fuel
  induction fuel with
  | zero =>
      intro o d h
      simp only [Invocation.bufferDescriptorAux] at h
      cases h
  | succ fuel ih =>
      intro o d h
      change HeapDescriptorWellFormed s.heap d
      cases hl : s.heap.lookup o with
      | none =>
          have hnone : s.bufferDescriptorAux (fuel + 1) o = Option.none := by
            simp only [Invocation.bufferDescriptorAux, hl]
          rw [hnone] at h
          cases h
      | some c =>
          cases hc : c.obj with
          | bytes b =>
              have hsome : s.bufferDescriptorAux (fuel + 1) o =
                  some ({ dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
                          len := (b.size : Int), readonly := true,
                          contiguous := true } : BufferDescriptor) := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hsome] at h
              have hd := Option.some.inj h
              rw [← hd]
              refine ⟨c, (b.size : Int), ?_, ?_, ?_, ?_, ?_⟩
              · exact hl
              · rw [hc]; rfl
              · simp
              · simp
              · simp
          | byteArray ba =>
              have hsome : s.bufferDescriptorAux (fuel + 1) o =
                  some ({ dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
                          len := (ba.data.length : Int), readonly := false,
                          contiguous := true } : BufferDescriptor) := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hsome] at h
              have hd := Option.some.inj h
              rw [← hd]
              refine ⟨c, (ba.data.length : Int), ?_, ?_, ?_, ?_, ?_⟩
              · exact hl
              · rw [hc]; rfl
              · simp
              · simp
              · simp
          | memoryView mv =>
              cases hr : s.bufferDescriptorAux fuel mv.exporter with
              | none =>
                  have hnone : s.bufferDescriptorAux (fuel + 1) o = Option.none := by
                    simp only [Invocation.bufferDescriptorAux, hl, hc, hr]
                  rw [hnone] at h
                  cases h
              | some base =>
                  have hbase := ih (o := mv.exporter) (d := base) hr
                  change HeapDescriptorWellFormed s.heap base at hbase
                  by_cases hb : mv.offset + mv.length ≤ base.len.toNat
                  · have hsome : s.bufferDescriptorAux (fuel + 1) o =
                        some ({ dataOwner := base.dataOwner,
                                offset := base.offset + mv.offset,
                                ptr := bufferPtrRepr base.dataOwner
                                  (base.offset + mv.offset),
                                len := (mv.length : Int),
                                readonly := base.readonly || mv.readonly,
                                contiguous := base.contiguous && mv.contiguous } :
                              BufferDescriptor) := by
                      simp only [Invocation.bufferDescriptorAux, hl, hc, hr]
                      rw [if_pos hb]
                    rw [hsome] at h
                    have hd := Option.some.inj h
                    rw [← hd]
                    obtain ⟨c0, cap, hl0, hcap, hlen0, hbound0, hptr0⟩ := hbase
                    refine ⟨c0, cap, hl0, hcap, ?_, ?_, rfl⟩
                    · simp
                    · dsimp only
                      have hto : (mv.length : Int).toNat = mv.length := by simp
                      rw [hto]
                      omega
                  · have hnone : s.bufferDescriptorAux (fuel + 1) o = Option.none := by
                      simp only [Invocation.bufferDescriptorAux, hl, hc, hr]
                      rw [if_neg hb]
                    rw [hnone] at h
                    cases h
          | _ =>
              have hnone : s.bufferDescriptorAux (fuel + 1) o = Option.none := by
                simp only [Invocation.bufferDescriptorAux, hl, hc]
              rw [hnone] at h
              cases h

/-- Exact lookup of an absent token: no export record carries it. -/
theorem lookupBufferTokenList_eq_none_iff {l : List BufferExport} {tok : Nat} :
    lookupBufferTokenList l tok = Option.none ↔ ∀ b ∈ l, b.token ≠ tok := by
  induction l with
  | nil => simp [lookupBufferTokenList]
  | cons b rest ih =>
      by_cases h : b.token = tok
      · simp [lookupBufferTokenList, h]
      · simp [lookupBufferTokenList, h, ih]

/-- An absent token is not among the active export tokens. -/
theorem lookupBufferToken_none_not_mem_tokens {s : Invocation} {tok : Nat}
    (h : lookupBufferToken s tok = Option.none) :
    tok ∉ s.buffers.map (fun b => b.token) := by
  intro hm
  rcases List.mem_map.mp hm with ⟨b, hb, hbt⟩
  exact (lookupBufferTokenList_eq_none_iff.mp h) b hb hbt

/-- Raising a cell's reference count keeps its object and its presence. -/
theorem Heap.lookup_incRef_of_mem {h : Heap} {o x : ObjId} {c : HeapObject}
    (hl : h.lookup x = some c) :
    ∃ c', (h.incRef o).lookup x = some c' ∧ c'.obj = c.obj := by
  unfold Heap.incRef
  rw [Heap.lookup_modify_as h o x]
  rw [hl]
  simp only [Option.map_some]
  by_cases hxo : x = o
  · refine ⟨{ c with refcnt := c.refcnt + 1 }, ?_, rfl⟩
    simp [hxo]
  · refine ⟨c, ?_, rfl⟩
    simp [hxo]

/-- Incrementing a cell's reference count preserves descriptor well-formedness. -/
theorem HeapDescriptorWellFormed.incRef {h : Heap} {o : ObjId} {d : BufferDescriptor}
    (hd : HeapDescriptorWellFormed h d) :
    HeapDescriptorWellFormed (h.incRef o) d := by
  obtain ⟨c, cap, hl, hcap, hlen, hbound, hptr⟩ := hd
  obtain ⟨c', hl', hobj⟩ := Heap.lookup_incRef_of_mem (h := h) (o := o) hl
  refine ⟨c', cap, hl', ?_, hlen, hbound, hptr⟩
  rw [hobj]
  exact hcap

/-- Acquiring a buffer export preserves the multiplicity-safe discipline and
the active-export invariant. -/
theorem acquireBuffer_multiSafe {S : Singletons} {s : Invocation}
    {o : ObjId} {tok flags : Nat} {d : BufferDescriptor}
    (hsafe : Invocation.MultiSafe S s) (hinv : BufferInvariant s)
    (hlive : s.heap.live o = true) (hnotown : o ∉ s.owned)
    (htok : lookupBufferToken s tok = Option.none)
    (hd : s.bufferDescriptor? o = some d) (hcontig : d.contiguous = true)
    (hflags : flags = PyBUF_CONTIG_RO) :
    Invocation.MultiSafe S (s.acquireBuffer o tok flags d) ∧
      BufferInvariant (s.acquireBuffer o tok flags d) := by
  have hms : Invocation.MultiSafe S (s.acquire o) :=
    Invocation.acquire_multiSafe hsafe hlive
  have hdwf : DescriptorWellFormed s d :=
    Invocation.bufferDescriptorAux_wf (s.heap.length + 1) hd
  have hbuf : (s.acquireBuffer o tok flags d).buffers =
      { token := tok, viewObj := o, descriptor := d, flags := flags } :: s.buffers := rfl
  constructor
  · unfold Invocation.MultiSafe at hms ⊢
    obtain ⟨hheap, herr, hown, hbor, hbound⟩ := hms
    refine ⟨hheap, ?_, hown, hbor, hbound⟩
    · exact herr
  · unfold BufferInvariant
    constructor
    · have hnotmem : tok ∉ s.buffers.map (fun b => b.token) :=
        lookupBufferToken_none_not_mem_tokens htok
      rw [hbuf, List.map_cons]
      exact List.nodup_cons.mpr ⟨hnotmem, hinv.1⟩
    · intro b hb
      rw [hbuf] at hb
      rcases List.mem_cons.mp hb with rfl | hbold
      · refine ⟨?_, ?_, hcontig, ?_⟩
        · simp [Invocation.acquireBuffer, Invocation.acquire]
        · simp only [Invocation.acquireBuffer, Invocation.acquire]
          rw [Heap.live_incRef]
          exact hlive
        · exact HeapDescriptorWellFormed.incRef (h := s.heap) (o := o) (hdwf)
      · obtain ⟨howned, hliveb, hcontigb, hdwfb⟩ := hinv.2 b hbold
        refine ⟨?_, ?_, hcontigb, ?_⟩
        · simp [Invocation.acquireBuffer, Invocation.acquire, howned]
        · simp only [Invocation.acquireBuffer, Invocation.acquire]
          rw [Heap.live_incRef]
          exact hliveb
        · exact HeapDescriptorWellFormed.incRef (h := s.heap) (o := o) (hdwfb)

/-! ### Buffer descriptor inversion and contiguity (BP9) -/

/-- Fuel monotonicity: once a descriptor resolves, more fuel resolves the same
descriptor. -/
theorem Invocation.bufferDescriptorAux_mono {s : Invocation} :
    ∀ {fuel1 fuel2 : Nat}, fuel1 ≤ fuel2 →
      ∀ {o : ObjId} {d : BufferDescriptor},
        s.bufferDescriptorAux fuel1 o = some d →
        s.bufferDescriptorAux fuel2 o = some d := by
  intro fuel1
  induction fuel1 with
  | zero =>
      intro fuel2 hle o d h
      simp only [Invocation.bufferDescriptorAux] at h
      cases h
  | succ f ih =>
      intro fuel2 hle o d h
      cases fuel2 with
      | zero => omega
      | succ f2 =>
          cases hl : s.heap.lookup o with
          | none =>
              simp only [Invocation.bufferDescriptorAux, hl] at h
              cases h
          | some c =>
              cases hc : c.obj with
              | memoryView mv =>
                  simp only [Invocation.bufferDescriptorAux, hl, hc] at h ⊢
                  cases hr : s.bufferDescriptorAux f mv.exporter with
                  | none =>
                      rw [hr] at h
                      cases h
                  | some base =>
                      have hrec : s.bufferDescriptorAux f2 mv.exporter = some base :=
                        ih (by omega) hr
                      rw [hr] at h
                      rw [hrec]
                      exact h
              | _ =>
                  simp only [Invocation.bufferDescriptorAux, hl, hc] at h ⊢
                  exact h

/-- A resolved `.memoryView` descriptor comes from a resolved exporter
descriptor with the combined offset, pointer, length, readonly and contiguity
fields. -/
theorem Invocation.bufferDescriptorAux_memoryView_some {s : Invocation}
    {fuel : Nat} {o : ObjId} {c : HeapObject} {mv : PyMemoryView}
    {d : BufferDescriptor}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hres : s.bufferDescriptorAux (fuel + 1) o = some d) :
    ∃ base : BufferDescriptor,
      s.bufferDescriptorAux fuel mv.exporter = some base ∧
      mv.offset + mv.length ≤ base.len.toNat ∧
      d = { dataOwner := base.dataOwner, offset := base.offset + mv.offset,
            ptr := bufferPtrRepr base.dataOwner (base.offset + mv.offset),
            len := (mv.length : Int), readonly := base.readonly || mv.readonly,
            contiguous := base.contiguous && mv.contiguous } := by
  simp only [Invocation.bufferDescriptorAux, hl, hc] at hres
  cases hr : s.bufferDescriptorAux fuel mv.exporter with
  | none =>
      rw [hr] at hres
      cases hres
  | some base =>
      simp only [hr] at hres
      by_cases hb : mv.offset + mv.length ≤ base.len.toNat
      · rw [if_pos hb] at hres
        injection hres with hd
        exact ⟨base, rfl, hb, hd.symm⟩
      · rw [if_neg hb] at hres
        cases hres

/-- A direct `.byteArray` cell resolves to its canonical mutable descriptor. -/
theorem bufferDescriptor?_byteArray {s : Invocation} {o : ObjId} {c : HeapObject}
    {ba : PyByteArray}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba) :
    s.bufferDescriptor? o =
      some { dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
             len := (ba.data.length : Int), readonly := false, contiguous := true } := by
  unfold Invocation.bufferDescriptor?
  simp only [Invocation.bufferDescriptorAux, hl, hc]

/-- The resolved descriptor of a non-contiguous view, when resolution
succeeds, carries `contiguous = false`. -/
theorem bufferDescriptor_memoryView_noncontiguous
    {s : Invocation} {o : ObjId} {c : HeapObject} {mv : PyMemoryView}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hd : ∃ d, s.bufferDescriptor? o = some d)
    (hnc : mv.contiguous = false) :
    ∃ d, s.bufferDescriptor? o = some d ∧ d.contiguous = false := by
  rcases hd with ⟨d, hd⟩
  have hd' : s.bufferDescriptorAux (s.heap.length + 1) o = some d := hd
  obtain ⟨base, hbase, hb, hdEq⟩ :=
    Invocation.bufferDescriptorAux_memoryView_some (fuel := s.heap.length) hl hc hd'
  refine ⟨d, hd, ?_⟩
  rw [hdEq]
  simp [hnc]

/-- The refusal class of a non-contiguous memoryview is `BufferError`
(`.buffer`), independent of descriptor resolution. -/
theorem bufferRefusalClass_memoryView_noncontiguous
    {s : Invocation} {o : ObjId} {c : HeapObject} {mv : PyMemoryView}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hnc : mv.contiguous = false) :
    s.bufferRefusalClass o = some .buffer := by
  unfold Invocation.bufferRefusalClass
  rw [hl]
  dsimp only
  rw [hc]
  simp [hnc]

/-- A contiguous memoryview has no refusal class at the contiguity gate. -/
theorem bufferRefusalClass_memoryView_contiguous
    {s : Invocation} {o : ObjId} {c : HeapObject} {mv : PyMemoryView}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hct : mv.contiguous = true) :
    s.bufferRefusalClass o = none := by
  unfold Invocation.bufferRefusalClass
  rw [hl]
  dsimp only
  rw [hc]
  simp [hct]

/-- A `bytes` cell has no refusal class. -/
theorem bufferRefusalClass_bytes
    {s : Invocation} {o : ObjId} {c : HeapObject} {b : Bytes}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .bytes b) :
    s.bufferRefusalClass o = none := by
  unfold Invocation.bufferRefusalClass
  rw [hl]
  dsimp only
  rw [hc]

/-- A `bytearray` cell has no refusal class. -/
theorem bufferRefusalClass_byteArray
    {s : Invocation} {o : ObjId} {c : HeapObject} {ba : PyByteArray}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba) :
    s.bufferRefusalClass o = none := by
  unfold Invocation.bufferRefusalClass
  rw [hl]
  dsimp only
  rw [hc]

/-- An absent cell has a `TypeError` refusal class. -/
theorem bufferRefusalClass_none_of_lookup_none
    {s : Invocation} {o : ObjId}
    (hl : s.heap.lookup o = none) :
    s.bufferRefusalClass o = some .type := by
  unfold Invocation.bufferRefusalClass
  rw [hl]

/-- A non-buffer cell has a `TypeError` refusal class. -/
theorem bufferRefusalClass_type_of_other
    {s : Invocation} {o : ObjId} {c : HeapObject} {obj : PyObject}
    (hl : s.heap.lookup o = some c) (hc : c.obj = obj)
    (hnot : obj.bufferLength? = none) :
    s.bufferRefusalClass o = some .type := by
  unfold Invocation.bufferRefusalClass
  rw [hl]
  dsimp only
  rw [hc]
  cases obj <;> simp [PyObject.bufferLength?] at hnot ⊢

/-! ### Exporter identity and token release targeting (BP14) -/

/-- A memoryview descriptor resolves through its exporter descriptor with the
accumulated offset and canonical pointer, length and combined flags. -/
theorem memoryView_descriptor_exporter {s : Invocation} {o : ObjId}
    {c : HeapObject} {mv : PyMemoryView} {d : BufferDescriptor}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hd : s.bufferDescriptor? o = some d) (hcontig : mv.contiguous = true)
    (hexp : s.heap.live mv.exporter = true) :
    ∃ base : BufferDescriptor, s.bufferDescriptor? mv.exporter = some base ∧
      d.dataOwner = base.dataOwner ∧
      d.offset = base.offset + mv.offset ∧
      d.ptr = bufferPtrRepr base.dataOwner (base.offset + mv.offset) ∧
      d.len = (mv.length : Int) ∧
      d.readonly = (base.readonly || mv.readonly) ∧
      d.contiguous = (base.contiguous && mv.contiguous) := by
  have hd' : s.bufferDescriptorAux (s.heap.length + 1) o = some d := hd
  obtain ⟨base, hbase, hb, hdEq⟩ :=
    Invocation.bufferDescriptorAux_memoryView_some (fuel := s.heap.length) hl hc hd'
  have hbase' : s.bufferDescriptor? mv.exporter = some base :=
    Invocation.bufferDescriptorAux_mono (fuel1 := s.heap.length)
      (fuel2 := s.heap.length + 1) (Nat.le_succ _) hbase
  exact ⟨base, hbase', by rw [hdEq], by rw [hdEq], by rw [hdEq], by rw [hdEq],
    by rw [hdEq], by rw [hdEq]⟩

/-- The token ledger lookup returns a member of the buffer list with matching
token. -/
theorem lookupBufferTokenList_mem_some {l : List BufferExport} {tok : Nat}
    {b : BufferExport} (h : lookupBufferTokenList l tok = some b) :
    b ∈ l ∧ b.token = tok := by
  induction l with
  | nil => simp [lookupBufferTokenList] at h
  | cons x rest ih =>
      simp only [lookupBufferTokenList] at h
      by_cases hx : x.token = tok
      · rw [if_pos hx] at h
        injection h with hb
        subst hb
        exact ⟨List.mem_cons_self .., hx⟩
      · rw [if_neg hx] at h
        obtain ⟨hm, ht⟩ := ih h
        exact ⟨List.mem_cons_of_mem x hm, ht⟩

theorem lookupBufferToken_mem {s : Invocation} {tok : Nat} {b : BufferExport}
    (h : lookupBufferToken s tok = some b) : b ∈ s.buffers ∧ b.token = tok :=
  lookupBufferTokenList_mem_some (l := s.buffers) h

/-- A map-column that is `Nodup` separates distinct elements with equal mapped
values. -/
theorem List.eq_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hfab : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          exact hnd.1 (List.mem_map.mpr ⟨b, hb', hfab.symm⟩)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exfalso
          exact hnd.1 (List.mem_map.mpr ⟨a, ha', hfab⟩)
        · exact ih hnd.2 ha' hb'

/-- Under unique tokens an active export record is unique. -/
theorem lookupBufferToken_unique {s : Invocation} {tok : Nat} {b1 b2 : BufferExport}
    (hnd : (s.buffers.map (fun b => b.token)).Nodup)
    (h1 : lookupBufferToken s tok = some b1) (h2 : lookupBufferToken s tok = some b2) :
    b1 = b2 := by
  obtain ⟨hm1, ht1⟩ := lookupBufferToken_mem h1
  obtain ⟨hm2, ht2⟩ := lookupBufferToken_mem h2
  exact List.eq_of_map_nodup hnd hm1 hm2 (by rw [ht1, ht2])

/-- The heap of a token release is the view object's edge drop. -/
theorem releaseBufferToken_heap {s : Invocation} {tok : Nat} {b : BufferExport}
    (htok : lookupBufferToken s tok = some b) :
    (s.releaseBufferToken tok).heap = s.heap.dropEdge b.viewObj := by
  unfold Invocation.releaseBufferToken
  rw [htok]
  rfl

/-- The buffers of a token release drop exactly the records with token `tok`. -/
theorem releaseBufferToken_buffers {s : Invocation} {tok : Nat} {b : BufferExport}
    (htok : lookupBufferToken s tok = some b) :
    (s.releaseBufferToken tok).buffers =
      s.buffers.filter (fun x => decide (x.token ≠ tok)) := by
  unfold Invocation.releaseBufferToken
  rw [htok]

/-- The owned set of a token release removes one occurrence of the export's
view object. -/
theorem releaseBufferToken_owned {s : Invocation} {tok : Nat} {b : BufferExport}
    (htok : lookupBufferToken s tok = some b) :
    (s.releaseBufferToken tok).owned = s.owned.removeFirstOwned b.viewObj := by
  unfold Invocation.releaseBufferToken
  rw [htok]
  rfl

/-- Filtering out `tok` leaves no lookup match for `tok`. -/
theorem lookupBufferTokenList_filter_ne {l : List BufferExport} {tok : Nat} :
    lookupBufferTokenList (l.filter (fun x => decide (x.token ≠ tok))) tok = none := by
  rw [lookupBufferTokenList_eq_none_iff]
  intro b hb
  have hmem := (List.mem_filter.mp hb).2
  rw [decide_eq_true_eq] at hmem
  exact hmem

/-- Releasing a token makes its own token absent. -/
theorem releaseBufferToken_lookup_self (s : Invocation) (tok : Nat) :
    lookupBufferToken (s.releaseBufferToken tok) tok = none := by
  unfold Invocation.releaseBufferToken
  cases h : lookupBufferToken s tok with
  | none => exact h
  | some b =>
      show lookupBufferTokenList
        (s.buffers.filter (fun x => decide (x.token ≠ tok))) tok = none
      exact lookupBufferTokenList_filter_ne

/-- Releasing an absent token is the identity. -/
theorem releaseBufferToken_absent {s : Invocation} {tok : Nat}
    (h : lookupBufferToken s tok = none) :
    s.releaseBufferToken tok = s := by
  unfold Invocation.releaseBufferToken
  rw [h]

/-- Token release removes every ledger record with token `tok`, removes one
owned occurrence of the first matching record's view object, and leaves every
other owned id's occurrence count unchanged.  Under the unique-token contract
precondition this removes exactly the one matching record; without it,
duplicate tokens can remove more than one record without discharging the other
records' view objects. -/
theorem releaseBufferToken_removes_matching {s : Invocation} {tok : Nat}
    {b : BufferExport}
    (htok : lookupBufferToken s tok = some b) (hown : b.viewObj ∈ s.owned) :
    (s.releaseBufferToken tok).buffers =
        s.buffers.filter (fun x => decide (x.token ≠ tok)) ∧
      lookupBufferToken (s.releaseBufferToken tok) tok = none ∧
      (s.releaseBufferToken tok).owned = s.owned.removeFirstOwned b.viewObj ∧
      (s.releaseBufferToken tok).owned.occurs b.viewObj =
        s.owned.occurs b.viewObj - 1 ∧
      ∀ o, o ≠ b.viewObj →
        (s.releaseBufferToken tok).owned.occurs o = s.owned.occurs o := by
  refine ⟨releaseBufferToken_buffers htok, releaseBufferToken_lookup_self s tok,
    releaseBufferToken_owned htok, ?_, ?_⟩
  · rw [releaseBufferToken_owned htok]
    exact List.occurs_removeFirstOwned hown
  · intro o ho
    rw [releaseBufferToken_owned htok]
    exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := b.viewObj) (x := o) ho

/-- An element different from the removed id survives `removeFirstOwned`. -/
theorem List.mem_removeFirstOwned_of_mem_of_ne {l : List ObjId} {o x : ObjId}
    (hx : x ∈ l) (hne : x ≠ o) : x ∈ l.removeFirstOwned o := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        rcases List.mem_cons.mp hx with h | h
        · exact absurd (h.trans hao) hne
        · exact h
      · rw [if_neg hao]
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (ih hmem)

/-- A single-element list has all members equal. -/
theorem List.eq_of_mem_of_length_eq_one {α : Type} {l : List α} {a b : α}
    (hlen : l.length = 1) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at hlen
  | cons x rest =>
      cases rest with
      | nil =>
          rcases List.mem_cons.mp ha with rfl | h
          · rcases List.mem_cons.mp hb with rfl | h2
            · rfl
            · cases h2
          · cases h
      | cons y ys => simp at hlen

/-- Dropping an edge to a surviving cell preserves its object. -/
theorem Heap.lookup_dropEdge_survive_buffer {h : Heap} {id : ObjId} {e : HeapObject}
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

private theorem Heap.lookup_incRef_self_export (h : Heap) (o : ObjId)
    {e : HeapObject} (hl : h.lookup o = some e) :
    (h.incRef o).lookup o = some { e with refcnt := e.refcnt + 1 } := by
  rw [Heap.lookup_incRef_map_some h o o hl]
  simp

private theorem Heap.dropEdge_lookup_self_survive {h : Heap} {o : ObjId}
    {e : HeapObject} (hl : h.lookup o = some e)
    (hsurv : e.immortal = true ∨ 2 ≤ e.refcnt) :
    (h.dropEdge o).lookup o =
      some (if e.immortal = true then e else { e with refcnt := e.refcnt - 1 }) := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
    simp [himm, hl]
  · have h2 : 2 ≤ e.refcnt := by
      rcases hsurv with h | h
      · exact absurd h himm
      · exact h
    have hle : ¬ e.refcnt ≤ 1 := by omega
    rw [if_neg himm, if_neg hle]
    unfold Heap.decRef
    rw [Heap.lookup_modify_self, hl]
    simp [himm]

/-- Acquiring a buffer export preserves active-export survival: the new export
gains a fresh owned occurrence matched by the incremented reference count, and
an existing export on the same object keeps its margin. -/
theorem Invocation.acquireBuffer_exportSurvival {S : Singletons}
    {s : Invocation} {o : ObjId} {tok flags : Nat} {d : BufferDescriptor}
    (hmulti : Invocation.MultiSafe S s)
    (hsurv : Invocation.ExportSurvival s)
    (hlive : s.heap.live o = true) (hnotown : o ∉ s.owned) :
    Invocation.ExportSurvival (s.acquireBuffer o tok flags d) := by
  intro b hb
  change b ∈ { token := tok, viewObj := o, descriptor := d, flags := flags } ::
    s.buffers at hb
  rcases List.mem_cons.mp hb with rfl | hbold
  · cases hl : s.heap.lookup o with
    | none =>
        have hfalse : s.heap.live o = false := by
          unfold Heap.live
          rw [hl]
          rfl
        rw [hfalse] at hlive
        exact Bool.noConfusion hlive
    | some e =>
        have hlookA : (s.acquireBuffer o tok flags d).heap.lookup o =
            some { e with refcnt := e.refcnt + 1 } := by
          change (s.heap.incRef o).lookup o = _
          exact Heap.lookup_incRef_self_export s.heap o hl
        have hoccA : (s.acquireBuffer o tok flags d).owned.occurs o = 1 := by
          have hown0 : s.owned.occurs o = 0 :=
            List.occurs_eq_zero_of_not_mem hnotown
          change (o :: s.owned).occurs o = 1
          rw [List.occurs_cons, if_pos rfl, hown0]
        refine ⟨{ e with refcnt := e.refcnt + 1 }, hlookA, ?_⟩
        by_cases himm : e.immortal = true
        · exact Or.inl (by simpa using himm)
        · right
          rw [hoccA]
          have hposAll : s.heap.all
              (fun e => decide (0 < e.2.refcnt ∨ e.2.immortal = true)) = true :=
            hmulti.1.2.2.2.1
          have hpos := List.all_eq_true.mp hposAll (o, e) (Heap.mem_of_lookup hl)
          rw [decide_eq_true_eq] at hpos
          have hposR : 0 < e.refcnt := by
            rcases hpos with h | h
            · exact h
            · exact absurd h himm
          dsimp only
          omega
  · obtain ⟨c, hlook, hcond⟩ := hsurv b hbold
    by_cases hbo : b.viewObj = o
    · have hlookO : s.heap.lookup o = some c := by
        rw [hbo] at hlook
        exact hlook
      have hlookA : (s.acquireBuffer o tok flags d).heap.lookup b.viewObj =
          some { c with refcnt := c.refcnt + 1 } := by
        rw [hbo]
        change (s.heap.incRef o).lookup o = _
        exact Heap.lookup_incRef_self_export s.heap o hlookO
      have hoccA : (s.acquireBuffer o tok flags d).owned.occurs b.viewObj = 1 := by
        rw [hbo]
        have hown0 : s.owned.occurs o = 0 :=
          List.occurs_eq_zero_of_not_mem hnotown
        change (o :: s.owned).occurs o = 1
        rw [List.occurs_cons, if_pos rfl, hown0]
      refine ⟨{ c with refcnt := c.refcnt + 1 }, hlookA, ?_⟩
      rcases hcond with himm | hle
      · exact Or.inl (by simpa using himm)
      · right
        rw [hoccA]
        dsimp only
        omega
    · have hlookA : (s.acquireBuffer o tok flags d).heap.lookup b.viewObj = some c := by
        change (s.heap.incRef o).lookup b.viewObj = some c
        unfold Heap.incRef
        rw [Heap.lookup_modify_of_ne s.heap o
          (fun e => { e with refcnt := e.refcnt + 1 }) (o' := b.viewObj) hbo, hlook]
      have hoccA : (s.acquireBuffer o tok flags d).owned.occurs b.viewObj =
          s.owned.occurs b.viewObj := by
        change (o :: s.owned).occurs b.viewObj = s.owned.occurs b.viewObj
        rw [List.occurs_cons]
        have hne : ¬ o = b.viewObj := fun h => hbo h.symm
        rw [if_neg hne]
        omega
      refine ⟨c, hlookA, ?_⟩
      rw [hoccA]
      exact hcond

/-- Releasing an active export preserves survival for every remaining export:
the released view object's cell drops one reference together with one owned
occurrence, while an export on another object is untouched. -/
theorem Invocation.releaseBufferToken_exportSurvival {s : Invocation}
    {tok : Nat} {b : BufferExport}
    (hsurv : Invocation.ExportSurvival s)
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) :
    Invocation.ExportSurvival (s.releaseBufferToken tok) := by
  intro b' hb'
  rw [releaseBufferToken_buffers htok] at hb'
  obtain ⟨hb'mem, _⟩ := List.mem_filter.mp hb'
  obtain ⟨c, hlook, hcond⟩ := hsurv b' hb'mem
  by_cases hview : b'.viewObj = b.viewObj
  · have hcondV : c.immortal = true ∨ s.owned.occurs b.viewObj + 1 ≤ c.refcnt := by
      rw [hview] at hcond
      exact hcond
    have hlookV : s.heap.lookup b.viewObj = some c := by
      rw [hview] at hlook
      exact hlook
    have hsurv2 : c.immortal = true ∨ 2 ≤ c.refcnt := by
      rcases hcondV with himm | hle
      · exact Or.inl himm
      · right
        have hpos := List.occurs_pos_of_mem hown
        omega
    have hlookDrop : (s.heap.dropEdge b.viewObj).lookup b.viewObj =
        some (if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }) :=
      Heap.dropEdge_lookup_self_survive hlookV hsurv2
    have hlook' : (s.releaseBufferToken tok).heap.lookup b'.viewObj =
        some (if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }) := by
      rw [releaseBufferToken_heap htok, hview]
      exact hlookDrop
    refine ⟨if c.immortal = true then c else { c with refcnt := c.refcnt - 1 },
      hlook', ?_⟩
    by_cases himm : c.immortal = true
    · left
      simp [himm]
    · right
      have hoccNew : (s.releaseBufferToken tok).owned.occurs b'.viewObj =
          s.owned.occurs b.viewObj - 1 := by
        rw [releaseBufferToken_owned htok, hview]
        exact List.occurs_removeFirstOwned hown
      rw [hoccNew]
      have hle : s.owned.occurs b.viewObj + 1 ≤ c.refcnt := by
        rcases hcondV with h | h
        · exact absurd h himm
        · exact h
      have hpos := List.occurs_pos_of_mem hown
      simp [himm]
      omega
  · have hlook' : (s.releaseBufferToken tok).heap.lookup b'.viewObj = some c := by
      rw [releaseBufferToken_heap htok]
      rw [Heap.lookup_dropEdge_of_ne s.heap (o := b.viewObj) (x := b'.viewObj) hview,
        hlook]
    have hocc' : (s.releaseBufferToken tok).owned.occurs b'.viewObj =
        s.owned.occurs b'.viewObj := by
      rw [releaseBufferToken_owned htok]
      exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := b.viewObj)
        (x := b'.viewObj) hview
    refine ⟨c, hlook', ?_⟩
    rw [hocc']
    exact hcond

/-- Discharging one owned occurrence preserves active-export survival: the
released object's cell drops one reference alongside one owned occurrence,
while an export on another object is untouched. -/
theorem Invocation.releaseOne_exportSurvival {s : Invocation} {id : ObjId}
    (hsurv : Invocation.ExportSurvival s) (hown : id ∈ s.owned) :
    Invocation.ExportSurvival (s.releaseOne id) := by
  intro b hb
  change b ∈ s.buffers at hb
  obtain ⟨c, hlook, hcond⟩ := hsurv b hb
  by_cases hveq : b.viewObj = id
  · have hlookI : s.heap.lookup id = some c := by
      rw [hveq] at hlook
      exact hlook
    have hcond' : c.immortal = true ∨ s.owned.occurs id + 1 ≤ c.refcnt := by
      rw [hveq] at hcond
      exact hcond
    have hsurv2 : c.immortal = true ∨ 2 ≤ c.refcnt := by
      rcases hcond' with himm | hle
      · exact Or.inl himm
      · right
        have hpos := List.occurs_pos_of_mem hown
        omega
    have hlookDrop : (s.heap.dropEdge id).lookup id =
        some (if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }) :=
      Heap.dropEdge_lookup_self_survive hlookI hsurv2
    have hlook' : (s.releaseOne id).heap.lookup b.viewObj =
        some (if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }) := by
      rw [hveq]
      simpa [Invocation.releaseOne] using hlookDrop
    refine ⟨if c.immortal = true then c else { c with refcnt := c.refcnt - 1 },
      hlook', ?_⟩
    by_cases himm : c.immortal = true
    · left
      simp [himm]
    · right
      have hoccNew : (s.releaseOne id).owned.occurs b.viewObj =
          s.owned.occurs id - 1 := by
        rw [hveq]
        simpa [Invocation.releaseOne] using
          List.occurs_removeFirstOwned (l := s.owned) (o := id) hown
      rw [hoccNew]
      have hle : s.owned.occurs id + 1 ≤ c.refcnt := by
        rcases hcond' with h | h
        · exact absurd h himm
        · exact h
      have hpos := List.occurs_pos_of_mem hown
      simp [himm]
      omega
  · have hlook' : (s.releaseOne id).heap.lookup b.viewObj = some c := by
      simp only [Invocation.releaseOne]
      rw [Heap.lookup_dropEdge_of_ne s.heap (o := id) (x := b.viewObj) hveq, hlook]
    have hocc' : (s.releaseOne id).owned.occurs b.viewObj =
        s.owned.occurs b.viewObj := by
      simp only [Invocation.releaseOne]
      exact List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := id)
        (x := b.viewObj) hveq
    refine ⟨c, hlook', ?_⟩
    rw [hocc']
    exact hcond

/-- Releasing an active export preserves its view object's cell and object. -/
theorem Invocation.releaseBufferToken_cell_survives {s : Invocation}
    {tok : Nat} {b : BufferExport}
    (hsurv : Invocation.ExportSurvival s)
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) :
    ∃ c c' : HeapObject,
      s.heap.lookup b.viewObj = some c ∧
      (s.releaseBufferToken tok).heap.lookup b.viewObj = some c' ∧
      c'.obj = c.obj := by
  have hb : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  obtain ⟨c, hlook, hsurv2⟩ := Invocation.ExportSurvival.survives hsurv hb hown
  obtain ⟨c', hlook', hobj⟩ := Heap.lookup_dropEdge_survive_buffer hlook hsurv2
  refine ⟨c, c', hlook, ?_, hobj⟩
  rw [releaseBufferToken_heap htok]
  exact hlook'

/-- A lone active export on `o` leaves no active export on `o` after its token
is released. -/
theorem activeExportCount_releaseBufferToken_of_single {s : Invocation}
    {tok : Nat} {b : BufferExport} {o : ObjId}
    (htok : lookupBufferToken s tok = some b)
    (hbowner : b.descriptor.dataOwner = o)
    (honly : (s.buffers.filter (fun x => decide (x.descriptor.dataOwner = o))).length = 1) :
    (s.releaseBufferToken tok).activeExportCount o = 0 := by
  have hbmem : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  have hmemOwner : b ∈ s.buffers.filter (fun x => decide (x.descriptor.dataOwner = o)) :=
    List.mem_filter.mpr ⟨hbmem, decide_eq_true_eq.mpr hbowner⟩
  have hbtok : b.token = tok := (lookupBufferToken_mem htok).2
  unfold Invocation.activeExportCount
  rw [releaseBufferToken_buffers htok, List.filter_filter_bool]
  have hnil : s.buffers.filter
      (fun x => decide (x.token ≠ tok) && decide (x.descriptor.dataOwner = o)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    intro hpx
    rw [Bool.and_eq_true] at hpx
    rcases hpx with ⟨htne, hown⟩
    rw [decide_eq_true_eq] at htne hown
    have hxOwner : x ∈ s.buffers.filter
        (fun x => decide (x.descriptor.dataOwner = o)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hown⟩
    have hxb : x = b :=
      List.eq_of_mem_of_length_eq_one (a := x) (b := b) honly hxOwner hmemOwner
    subst hxb
    exact htne hbtok
  rw [hnil]
  rfl

/-- Token release preserves `MultiSafe`. -/
theorem releaseBufferToken_multiSafe {S : Singletons} {s : Invocation}
    {tok : Nat} {b : BufferExport}
    (hsafe : Invocation.MultiSafe S s)
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs) :
    Invocation.MultiSafe S (s.releaseBufferToken tok) := by
  have h := Invocation.releaseOne_multiSafe (S := S) hsafe hown herr
  unfold Invocation.releaseBufferToken
  rw [htok]
  exact h

/-- One-occurrence release preserves `Safe` when the owned list is duplication
free. -/
theorem Invocation.releaseOne_safe {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s) (hown : o ∈ s.owned) (herr : o ∉ s.errRefs) :
    Invocation.Safe S (s.releaseOne o) := by
  have hnd : s.owned.Nodup := hsafe.1.owned_nodup
  have heq : s.releaseOne o = s.release o := by
    unfold Invocation.releaseOne Invocation.release
    rw [List.removeFirstOwned_eq_removeId_of_nodup hnd]
  rw [heq]
  exact release_wellFormed hsafe hown herr

/-- Token release preserves `Safe`. -/
theorem releaseBufferToken_safe {S : Singletons} {s : Invocation}
    {tok : Nat} {b : BufferExport}
    (hsafe : Invocation.Safe S s)
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs) :
    Invocation.Safe S (s.releaseBufferToken tok) := by
  have h := Invocation.releaseOne_safe (S := S) hsafe hown herr
  unfold Invocation.releaseBufferToken
  rw [htok]
  exact h

/-- A `map` over a filtered list equals filtering the mapped list when the
filter predicate depends only on the mapped value. -/
theorem List.map_filter_of_function {α β : Type} (f : α → β) (p : α → Bool)
    (q : β → Bool) (l : List α) (h : ∀ a, p a = q (f a)) :
    (l.filter p).map f = (l.map f).filter q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases hp : p a = true
      · have hq : q (f a) = true := by rw [← h a]; exact hp
        rw [List.filter_cons_of_pos hp]
        simp only [List.map_cons]
        rw [List.filter_cons_of_pos hq]
        rw [ih]
      · have hp' : p a = false := Bool.eq_false_iff.mpr hp
        have hq' : q (f a) = false := by rw [← h a]; exact hp'
        have hq : ¬ q (f a) = true := by rw [hq']; exact Bool.false_ne_true
        rw [List.filter_cons_of_neg hp]
        simp only [List.map_cons]
        rw [List.filter_cons_of_neg hq]
        rw [ih]

/-- Token release preserves the active-export invariant under the side
condition that no other export shares the released view object as its view or
as its backing data owner. -/
theorem releaseBufferToken_preserves_invariant {s : Invocation}
    {tok : Nat} {b : BufferExport}
    (hinv : BufferInvariant s) (htok : lookupBufferToken s tok = some b)
    (hdistinct_view : ∀ b' ∈ s.buffers, b'.token ≠ tok → b'.viewObj ≠ b.viewObj)
    (hdistinct_owner : ∀ b' ∈ s.buffers, b'.token ≠ tok →
      b'.descriptor.dataOwner ≠ b.viewObj) :
    BufferInvariant (s.releaseBufferToken tok) := by
  constructor
  · -- unique tokens
    have hmap : (s.buffers.filter (fun x => decide (x.token ≠ tok))).map
        (fun b => b.token) =
        (s.buffers.map (fun b => b.token)).filter (fun t => decide (t ≠ tok)) :=
      List.map_filter_of_function (fun b => b.token)
        (fun x => decide (x.token ≠ tok)) (fun t => decide (t ≠ tok)) s.buffers
        (by intro a; rfl)
    rw [releaseBufferToken_buffers htok, hmap]
    exact List.nodup_filter (fun t => decide (t ≠ tok)) hinv.1
  · intro b' hb'
    rw [releaseBufferToken_buffers htok] at hb'
    have hmemFilter := List.mem_filter.mp hb'
    have hb'Mem : b' ∈ s.buffers := hmemFilter.1
    have htne : b'.token ≠ tok := by
      have := hmemFilter.2
      rw [decide_eq_true_eq] at this
      exact this
    obtain ⟨howned, hlive, hcontig, hdwf⟩ := hinv.2 b' hb'Mem
    have hviewNe : b'.viewObj ≠ b.viewObj := hdistinct_view b' hb'Mem htne
    have hownerNe : b'.descriptor.dataOwner ≠ b.viewObj :=
      hdistinct_owner b' hb'Mem htne
    refine ⟨?_, ?_, hcontig, ?_⟩
    · rw [releaseBufferToken_owned htok]
      exact List.mem_removeFirstOwned_of_mem_of_ne howned hviewNe
    · rw [releaseBufferToken_heap htok]
      rw [Heap.live_dropEdge_of_ne s.heap hviewNe]
      exact hlive
    · obtain ⟨c0, cap, hl0, hcap, hlen0, hbound0, hptr0⟩ := hdwf
      refine ⟨c0, cap, ?_, hcap, hlen0, hbound0, hptr0⟩
      rw [releaseBufferToken_heap htok]
      rw [Heap.lookup_dropEdge_of_ne s.heap hownerNe]
      exact hl0

/-! ### Mutability and read-only views (BP15) -/

/-- Replace the element at index `i`, leaving out-of-range indices unchanged. -/
def _root_.List.setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | a :: rest, i + 1, v => a :: List.setAt rest i v

theorem List.length_setAt {α : Type} (xs : List α) (i : Nat) (v : α) :
    (xs.setAt i v).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih =>
      cases i with
      | zero => rfl
      | succ i => simp [List.setAt, ih]

/-- Replace a bytearray's data payload. -/
def PyByteArray.withData (ba : PyByteArray) (data : List UInt8) : PyByteArray :=
  { data := data }

/-- Replace a heap cell's object with a bytearray carrying the given payload. -/
def HeapObject.withByteArrayData (c : HeapObject) (ba : PyByteArray) : HeapObject :=
  { obj := .byteArray ba, refcnt := c.refcnt, immortal := c.immortal }

/-- Mutate one byte of a bytearray cell in place; out-of-range or non-bytearray
targets leave the state unchanged. -/
def Invocation.byteArraySet (s : Invocation) (o : ObjId) (i : Nat) (v : UInt8) :
    Invocation :=
  match s.heap.lookup o with
  | none => s
  | some c =>
      match c.obj with
      | .byteArray ba =>
          if i < ba.data.length then
            { s with heap := s.heap.modify o (fun c =>
                HeapObject.withByteArrayData c
                  (PyByteArray.withData ba (ba.data.setAt i v))) }
          else s
      | _ => s

theorem byteArraySet_updates_data {s : Invocation} {o : ObjId} {c : HeapObject}
    {ba : PyByteArray} {i : Nat} {v : UInt8}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba)
    (hi : i < ba.data.length) :
    ∃ s', s' = s.byteArraySet o i v ∧
      (s'.heap.lookup o).map (fun c => c.obj) =
        some (.byteArray { ba with data := ba.data.setAt i v }) ∧
      s'.buffers = s.buffers ∧ s'.owned = s.owned := by
  refine ⟨s.byteArraySet o i v, rfl, ?_, ?_, ?_⟩
  · unfold Invocation.byteArraySet
    rw [hl]
    dsimp only
    rw [hc]
    simp only [if_pos hi]
    rw [Heap.lookup_modify_self, hl]
    simp [HeapObject.withByteArrayData, PyByteArray.withData]
  · unfold Invocation.byteArraySet
    rw [hl]
    dsimp only
    rw [hc]
    simp only [if_pos hi]
  · unfold Invocation.byteArraySet
    rw [hl]
    dsimp only
    rw [hc]
    simp only [if_pos hi]

/-- A bytes cell resolves to a read-only descriptor. -/
theorem bytes_readonly_descriptor {s : Invocation} {o : ObjId} {c : HeapObject}
    {b : Bytes} (hl : s.heap.lookup o = some c) (hc : c.obj = .bytes b) :
    ∃ d, s.bufferDescriptor? o = some d ∧ d.readonly = true := by
  refine ⟨{ dataOwner := o, offset := 0, ptr := bufferPtrRepr o 0,
            len := (b.size : Int), readonly := true, contiguous := true }, ?_, rfl⟩
  unfold Invocation.bufferDescriptor?
  simp only [Invocation.bufferDescriptorAux, hl, hc]

/-- A bytes cell's descriptor readonly projection is `true`. -/
theorem bytes_readonly_and_contig_view_readonly
    {s : Invocation} {o : ObjId} {c : HeapObject} {b : Bytes}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .bytes b) :
    (s.bufferDescriptor? o).map (fun d => d.readonly) = some true := by
  obtain ⟨d, hd, hr⟩ := bytes_readonly_descriptor hl hc
  rw [hd]
  simp [hr]

/-- A read-only memoryview resolves to a read-only descriptor. -/
theorem memoryView_descriptor_readonly {s : Invocation} {o : ObjId}
    {c : HeapObject} {mv : PyMemoryView} {d : BufferDescriptor}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .memoryView mv)
    (hd : s.bufferDescriptor? o = some d) (hro : mv.readonly = true) :
    d.readonly = true := by
  have hd' : s.bufferDescriptorAux (s.heap.length + 1) o = some d := hd
  obtain ⟨base, hbase, hb, hdEq⟩ :=
    Invocation.bufferDescriptorAux_memoryView_some (fuel := s.heap.length) hl hc hd'
  rw [hdEq]
  simp [hro]

/-- A `PyBUF_CONTIG_RO` request never grants write access. -/
theorem contigRo_export_writable_false {b : BufferExport}
    (hflags : b.flags = PyBUF_CONTIG_RO) : b.writable = false := by
  unfold BufferExport.writable
  rw [hflags]
  simp [PyBUF_CONTIG_RO, PyBUF_WRITABLE]

/-- An export just acquired with `PyBUF_CONTIG_RO` is non-writable. -/
theorem contigRo_export_nonwritable {s : Invocation} {o : ObjId} {tok : Nat}
    {d : BufferDescriptor} :
    (lookupBufferToken (s.acquireBuffer o tok PyBUF_CONTIG_RO d) tok).map
        BufferExport.writable = some false := by
  have hlook : lookupBufferToken (s.acquireBuffer o tok PyBUF_CONTIG_RO d) tok =
      some { token := tok, viewObj := o, descriptor := d, flags := PyBUF_CONTIG_RO } := by
    unfold lookupBufferToken Invocation.acquireBuffer lookupBufferTokenList
    simp
  rw [hlook]
  simp [BufferExport.writable, PyBUF_CONTIG_RO, PyBUF_WRITABLE]

/-! ### Resize refusal and success (BP16) -/

/-- Resize a byte list to length `n`, truncating or zero-filling. -/
def resizeBytesList (xs : List UInt8) (n : Nat) : List UInt8 :=
  xs.take n ++ List.replicate (n - xs.length) 0

theorem resizeBytesList_length (xs : List UInt8) (n : Nat) :
    (resizeBytesList xs n).length = n := by
  unfold resizeBytesList
  rw [List.length_append, List.length_replicate]
  have htake : (xs.take n).length = min n xs.length := List.length_take
  rw [htake]
  omega

/-- Resize a bytearray cell: blocked by an active export (`BufferError`),
refused for non-bytearray cells (`TypeError`), and otherwise replaces the cell
data with the resized bytes. -/
def Invocation.byteArrayResize (s : Invocation) (o : ObjId) (n : Nat) :
    Except PyExcClass Invocation :=
  if 0 < s.activeExportCount o then .error .buffer
  else
    match s.heap.lookup o with
    | none => .error .type
    | some c =>
        match c.obj with
        | .byteArray ba =>
            .ok { s with heap := s.heap.modify o (fun c =>
                   HeapObject.withByteArrayData c
                     (PyByteArray.withData ba (resizeBytesList ba.data n))) }
        | _ => .error .type

theorem byteArrayResize_refused_of_activeExport
    {s : Invocation} {o : ObjId} {c : HeapObject} {ba : PyByteArray} {n : Nat}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba)
    (hpos : 0 < s.activeExportCount o) :
    s.byteArrayResize o n = .error .buffer := by
  unfold Invocation.byteArrayResize
  rw [if_pos hpos]

theorem byteArrayResize_succeeds_of_no_export
    {s : Invocation} {o : ObjId} {c : HeapObject} {ba : PyByteArray} {n : Nat}
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba)
    (hzero : s.activeExportCount o = 0) :
    ∃ s', s.byteArrayResize o n = .ok s' ∧
      ∃ c', s'.heap.lookup o = some c' ∧
        c'.obj = .byteArray { ba with data := resizeBytesList ba.data n } ∧
      (resizeBytesList ba.data n).length = n ∧
      s'.buffers = s.buffers ∧ s'.owned = s.owned ∧
      s'.borrowed = s.borrowed ∧ s'.err = s.err := by
  have hnotpos : ¬ 0 < s.activeExportCount o := by omega
  refine ⟨{ s with heap := s.heap.modify o (fun c =>
        HeapObject.withByteArrayData c
          (PyByteArray.withData ba (resizeBytesList ba.data n))) }, ?_, ?_⟩
  · unfold Invocation.byteArrayResize
    rw [if_neg hnotpos]
    simp only [hl, hc]
  · refine ⟨HeapObject.withByteArrayData c
        (PyByteArray.withData ba (resizeBytesList ba.data n)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Heap.lookup_modify_self, hl]
      rfl
    · simp [HeapObject.withByteArrayData, PyByteArray.withData]
    · exact resizeBytesList_length _ _
    · rfl
    · rfl
    · rfl
    · rfl

theorem byteArrayResize_succeeds_after_release
    {s : Invocation} {tok : Nat} {o : ObjId} {b : BufferExport} {n : Nat}
    {c : HeapObject} {ba : PyByteArray}
    (htok : lookupBufferToken s tok = some b)
    (hb : b.descriptor.dataOwner = o)
    (hview : b.viewObj = o) (hown : o ∈ s.owned) (herr : o ∉ s.errRefs)
    (honly : (s.buffers.filter (fun x => decide (x.descriptor.dataOwner = o))).length = 1)
    (hl : s.heap.lookup o = some c) (hc : c.obj = .byteArray ba)
    (hsurv : c.immortal = true ∨ 2 ≤ c.refcnt) :
    let t := s.releaseBufferToken tok
    t.activeExportCount o = 0 ∧
      ∃ u, t.byteArrayResize o n = .ok u ∧
        ∃ c' ba', u.heap.lookup o = some c' ∧ c'.obj = .byteArray ba' ∧
          ba'.data.length = n := by
  intro t
  have hcount : t.activeExportCount o = 0 :=
    activeExportCount_releaseBufferToken_of_single htok hb honly
  refine ⟨hcount, ?_⟩
  obtain ⟨e', he'look, he'obj⟩ :=
    Heap.lookup_dropEdge_survive_buffer (h := s.heap) (id := o) (e := c) hl hsurv
  have htlook : t.heap.lookup o = some e' := by
    unfold t Invocation.releaseBufferToken
    rw [htok]
    show (s.releaseOne b.viewObj).heap.lookup o = some e'
    unfold Invocation.releaseOne
    rw [hview]
    exact he'look
  have htba : e'.obj = .byteArray ba := by rw [he'obj, hc]
  have hnotpos : ¬ 0 < t.activeExportCount o := by omega
  have hres : t.byteArrayResize o n =
      .ok { t with heap := t.heap.modify o (fun c =>
        HeapObject.withByteArrayData c
          (PyByteArray.withData ba (resizeBytesList ba.data n))) } := by
    unfold Invocation.byteArrayResize
    rw [if_neg hnotpos]
    simp only [htlook, htba]
  refine ⟨_, hres, ?_⟩
  refine ⟨HeapObject.withByteArrayData e'
      (PyByteArray.withData ba (resizeBytesList ba.data n)),
    PyByteArray.withData ba (resizeBytesList ba.data n), ?_, ?_, ?_⟩
  · show (t.heap.modify o (fun c => HeapObject.withByteArrayData c
        (PyByteArray.withData ba (resizeBytesList ba.data n)))).lookup o = _
    rw [Heap.lookup_modify_self, htlook]
    rfl
  · simp [HeapObject.withByteArrayData, PyByteArray.withData]
  · simp [PyByteArray.withData, resizeBytesList_length]

/-! ### Last-reference release in the token model (BP17) -/

/-- Token release erases the view object's cell exactly when it was the last
non-immortal reference. -/
private theorem Heap.live_dropEdge_false_iff {h : Heap} {o : ObjId} {e : HeapObject}
    (hl : h.lookup o = some e) :
    (h.dropEdge o).live o = false ↔ e.immortal = false ∧ e.refcnt ≤ 1 := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
    simp [Heap.live, hl, himm]
  · have himmF : e.immortal = false := Bool.eq_false_iff.mpr himm
    rw [if_neg himm]
    by_cases hle : e.refcnt ≤ 1
    · rw [if_pos hle]
      rw [show (h.eraseId o).live o = false from by
        simp [Heap.live, Heap.lookup_eraseId_self]]
      simp [himmF, hle]
    · rw [if_neg hle]
      unfold Heap.decRef
      rw [Heap.live_modify]
      simp [Heap.live, hl, himmF, hle]

/-- Token release erases the view object's cell exactly when it was the last
non-immortal reference. -/
theorem releaseBufferToken_lastReference
    {s : Invocation} {tok : Nat} {b : BufferExport}
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs)
    (hlive : s.heap.live b.viewObj = true) :
    (s.releaseBufferToken tok).heap.live b.viewObj = false ↔
      ∃ c, s.heap.lookup b.viewObj = some c ∧ c.immortal = false ∧ c.refcnt ≤ 1 := by
  cases hl : s.heap.lookup b.viewObj with
  | none =>
      simp [Heap.live, hl] at hlive
  | some c =>
      rw [releaseBufferToken_heap htok]
      have hiff := Heap.live_dropEdge_false_iff (h := s.heap) (o := b.viewObj) (e := c) hl
      constructor
      · intro hfalse
        exact ⟨c, rfl, hiff.mp hfalse⟩
      · rintro ⟨c', hl', himm, hle⟩
        apply hiff.mpr
        have hcc : c' = c := (Option.some.inj hl').symm
        rw [hcc] at himm hle
        exact ⟨himm, hle⟩

/-- Token release preserves a surviving view object's cell and decrements its
count (or leaves an immortal cell untouched). -/
theorem releaseBufferToken_preserves_other_ref
    {s : Invocation} {tok : Nat} {b : BufferExport}
    (htok : lookupBufferToken s tok = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs)
    (hsurv : ∃ c, s.heap.lookup b.viewObj = some c ∧
      (c.immortal = true ∨ 2 ≤ c.refcnt)) :
    ∃ c c', s.heap.lookup b.viewObj = some c ∧
      (s.releaseBufferToken tok).heap.lookup b.viewObj = some c' ∧
      c'.obj = c.obj ∧
      c' = (if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }) := by
  obtain ⟨c, hl, hsurv'⟩ := hsurv
  let c' : HeapObject := if c.immortal = true then c else { c with refcnt := c.refcnt - 1 }
  refine ⟨c, c', hl, ?_, ?_, rfl⟩
  · rw [releaseBufferToken_heap htok]
    unfold Heap.dropEdge
    rw [hl]
    dsimp only
    by_cases himm : c.immortal = true
    · rw [if_pos himm]
      simp [c', himm, hl]
    · have h2 : 2 ≤ c.refcnt := by
        rcases hsurv' with h | h
        · exact absurd h himm
        · exact h
      have hle : ¬ c.refcnt ≤ 1 := by omega
      rw [if_neg himm, if_neg hle]
      unfold Heap.decRef
      rw [Heap.lookup_modify_self, hl]
      simp [c', himm]
  · by_cases himm : c.immortal = true <;> simp [c', himm]

/-- Acquiring a buffer export preserves the active-export invariant. -/
theorem acquireBuffer_preserves_invariant {s : Invocation}
    {o : ObjId} {tok flags : Nat} {d : BufferDescriptor}
    (hinv : BufferInvariant s)
    (hlive : s.heap.live o = true) (htok : lookupBufferToken s tok = Option.none)
    (hd : s.bufferDescriptor? o = some d) (hcontig : d.contiguous = true) :
    BufferInvariant (s.acquireBuffer o tok flags d) := by
  have hdwf : DescriptorWellFormed s d :=
    Invocation.bufferDescriptorAux_wf (s.heap.length + 1) hd
  have hbuf : (s.acquireBuffer o tok flags d).buffers =
      { token := tok, viewObj := o, descriptor := d, flags := flags } :: s.buffers := rfl
  unfold BufferInvariant
  constructor
  · have hnotmem : tok ∉ s.buffers.map (fun b => b.token) :=
      lookupBufferToken_none_not_mem_tokens htok
    rw [hbuf, List.map_cons]
    exact List.nodup_cons.mpr ⟨hnotmem, hinv.1⟩
  · intro b hb
    rw [hbuf] at hb
    rcases List.mem_cons.mp hb with rfl | hbold
    · refine ⟨?_, ?_, hcontig, ?_⟩
      · simp [Invocation.acquireBuffer, Invocation.acquire]
      · simp only [Invocation.acquireBuffer, Invocation.acquire]
        rw [Heap.live_incRef]
        exact hlive
      · exact HeapDescriptorWellFormed.incRef (h := s.heap) (o := o) (hdwf)
    · obtain ⟨howned, hliveb, hcontigb, hdwfb⟩ := hinv.2 b hbold
      refine ⟨?_, ?_, hcontigb, ?_⟩
      · simp [Invocation.acquireBuffer, Invocation.acquire, howned]
      · simp only [Invocation.acquireBuffer, Invocation.acquire]
        rw [Heap.live_incRef]
        exact hliveb
      · exact HeapDescriptorWellFormed.incRef (h := s.heap) (o := o) (hdwfb)

end Zjson.CPython
