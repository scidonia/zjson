/-
Source-level writer contracts for the pinned compact-Unicode constructors
`newAsciiString`, `newUnicodeKnown` and `newUnicodeFromCodes`.

The M1 memory model has no allocation layout for a CPython compact string, so
this module defines an explicit post-allocation image `unicodePostImage` whose
cell extent is computed from the allocated `PyUnicode_New` object's kind and
code-point count, and proves that every successful `unicodeNew` post with a
fresh object supplies `UnicodeStorageAt` for that image.  The writer contracts
then prove, from the exact source slice pins, that:

* a failed `PyUnicode_New` leaves memory untouched and raises `error.PyError`;
* the short ASCII write loop and the `@memcpy` branch stay inside the alloc
  extent and leave the expected byte content;
* `newUnicodeFromCodes`' branch loops and UCS-4 `@memcpy` branch stay inside
  the alloc extent and write the masked source code words;
* `newUnicodeKnown` delegates its ASCII-width case to `newAsciiString`, and
  its compact write loops stay inside the alloc extent when the caller's
  `nchars` equals the number of `utf8Step` iterations over the byte body.

The CPython interpreter, the Zig compiler and the libc allocator remain the
explicit external boundaries.
-/
import Zjson.MemoryBridge.UnicodeStorage
import Zjson.MemoryBridge.BufferGrowth
import Zjson.MemoryBridge.C3Model
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.CPython.ApiChecks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Byte-level memory vocabulary -/

/-- The byte stored at an absolute byte offset of the cell named by `p`; zero
when the cell is absent. -/
def memByte (m : Mem) (p : Ptr) (idx : Nat) : UInt8 :=
  match m.cells p.prov.id with
  | none => 0
  | some c => c.bytes idx

/-- The data pointer of a compact-Unicode write: the object pointer at offset
zero, shifted to the data offset and given the code-unit width. -/
def Ptr.unitPtr (p : Ptr) (dataOffset unitSize : Nat) : Ptr :=
  { p with offset := p.offset + dataOffset, width := unitSize }

private theorem memByte_unitPtr (m : Mem) (p : Ptr) (dataOffset unitSize idx : Nat) :
    memByte m (Ptr.unitPtr p dataOffset unitSize) idx = memByte m p idx := rfl

/-- A width-one pointer naming a fresh compact Unicode allocation. -/
def unicodeAllocPtr (o : ObjId) : Ptr :=
  { prov := { id := o, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

/-- The byte extent of a fresh compact Unicode object of `kind` and `nchars`
code points. -/
def unicodeAllocExtent (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) : Nat :=
  unicodeDataOffset L kind + nchars * unicodeUnitSize kind

/-! ## Exact write-loop and copy-loop content -/

private theorem memByte_cells_eq {m m' : Mem} {p : Ptr} {idx : Nat}
    (h : m'.cells p.prov.id = m.cells p.prov.id) :
    memByte m' p idx = memByte m p idx := by
  unfold memByte
  rw [h]

private theorem memByte_setCell_self {m : Mem} {id : AllocId} {c : Cell} {p : Ptr}
    {idx : Nat} (hp : p.prov.id = id) :
    memByte (m.setCell id c) p idx = c.bytes idx := by
  unfold memByte
  rw [hp]
  simp [Mem.setCell]

private theorem memByte_store_of_outside {m m' : Mem} {p : Ptr} {i v idx : Nat}
    (h : p.store? m i v = .ok m')
    (hout : ¬ (p.offset + i * p.width ≤ idx ∧
      idx < p.offset + i * p.width + p.width)) :
    memByte m' p idx = memByte m p idx := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by simp [Mem.setCell]]
  rw [hl]
  simp only
  have hnot : ¬ (idx < p.offset + i * p.width + p.width ∧
      p.offset + i * p.width ≤ idx) := by
    intro hh; exact hout ⟨hh.2, hh.1⟩
  simp [Cell.writeBytes, hnot]

private theorem memByte_store_inside {m m' : Mem} {p : Ptr} {i v b : Nat}
    (h : p.store? m i v = .ok m') (hb : b < p.width) :
    memByte m' p (p.offset + i * p.width + b) =
      UInt8.ofNat (Nat.shiftRight v (8 * b)) := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by simp [Mem.setCell]]
  have hlt : p.offset + i * p.width + b < p.offset + i * p.width + p.width := by omega
  have hbase : p.offset + i * p.width ≤ p.offset + i * p.width + b := by omega
  have hsub : p.offset + i * p.width + b - (p.offset + i * p.width) = b :=
    Nat.add_sub_cancel_left _ _
  simp only [Cell.writeBytes]
  rw [if_pos ⟨hlt, hbase⟩, hsub]

private theorem memByte_metadata {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧
      c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
      c'.borrows = c.borrows :=
  Ptr.store?_meta h hc

/-- A list-driven source write loop over a pointer of any code-unit width:
write `values[i]` at unit `base + i`. -/
def writeUnitListAux (dst : Ptr) (base : Nat) (values : List Nat) (m : Mem) :
    Except Fault Mem :=
  match values with
  | [] => .ok m
  | v :: rest =>
      match dst.store? m base v with
      | .error f => .error f
      | .ok m' => writeUnitListAux dst (base + 1) rest m'

/-- The list write loop succeeds, preserves M1 well-formedness and every other
cell, preserves bytes before the written base, and leaves each written unit's
little-endian bytes equal to its value. -/
theorem writeUnitListAux_spec {dst : Ptr} {base : Nat} {values : List Nat}
    {m : Mem} (hwf : m.WF)
    (hwritable : ∀ i, i < values.length → dst.Writable m (base + i)) :
    ∃ m', writeUnitListAux dst base values m = .ok m' ∧ m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ idx, idx < dst.offset + base * dst.width →
        memByte m' dst idx = memByte m dst idx) ∧
      (∀ i, i < values.length → ∀ b, b < dst.width →
        memByte m' dst (dst.offset + (base + i) * dst.width + b) =
          UInt8.ofNat (Nat.shiftRight (values.getD i 0) (8 * b))) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) := by
  induction values generalizing base m with
  | nil =>
      refine ⟨m, rfl, hwf, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro i hi; simp at hi
      · intro c hc; exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
  | cons v rest ih =>
      have hW0 : dst.Writable m base := hwritable 0 (by simp)
      obtain ⟨m1, hstore⟩ := Ptr.writable_store (v := v) hW0
      have hw1 : ∀ i, i < rest.length → dst.Writable m1 (base + 1 + i) := by
        intro i hi
        have hW := hwritable (i + 1) (by simp [hi])
        have hb : dst.InBounds m1 (base + 1 + i) := by
          have hb0 := Ptr.store_preserves_bounds hstore hW.2
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb0
        exact ⟨hW.1, hb⟩
      obtain ⟨m2, hloop2, hwf2, hother2, hprefix2, hcontent2, hmeta2⟩ :=
        ih (base := base + 1) (m := m1) (Ptr.store_wf hwf hstore) hw1
      have hloop : writeUnitListAux dst base (v :: rest) m = .ok m2 := by
        simp [writeUnitListAux, hstore, hloop2]
      refine ⟨m2, hloop, hwf2, ?_, ?_, ?_, ?_⟩
      · intro id hid
        rw [hother2 id hid]
        exact Ptr.store_cells_other hstore hid
      · intro idx hidx
        have hlt2 : idx < dst.offset + (base + 1) * dst.width := by
          have hle : dst.offset + base * dst.width ≤
              dst.offset + (base + 1) * dst.width := by
            have hmul : base * dst.width ≤ (base + 1) * dst.width :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        rw [hprefix2 idx hlt2]
        refine memByte_store_of_outside hstore ?_
        intro hcon
        omega
      · intro i hi b hb
        cases i with
        | zero =>
            have hidx : dst.offset + base * dst.width + b <
                dst.offset + (base + 1) * dst.width := by
              have h1 : base * dst.width + b < (base + 1) * dst.width := by
                have hltB : b < dst.width := hb
                have hmul : (base + 1) * dst.width = base * dst.width + dst.width := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              omega
            have hpre := hprefix2 (dst.offset + base * dst.width + b) hidx
            have hsame : dst.offset + (base + 0) * dst.width + b =
                dst.offset + base * dst.width + b := by simp
            rw [hsame, hpre]
            have hinside := memByte_store_inside hstore (i := base) (v := v) (b := b) hb
            have hbase' : dst.offset + base * dst.width + b =
                dst.offset + base * dst.width + b := rfl
            simpa [List.getD] using hinside
        | succ j =>
            have hj : j < rest.length := by simpa using hi
            have hcp := hcontent2 j hj b hb
            have hbase : base + (j + 1) = (base + 1) + j := by omega
            have hidx : dst.offset + (base + (j + 1)) * dst.width + b =
                dst.offset + ((base + 1) + j) * dst.width + b := by
              rw [hbase]
            have hval : (v :: rest).getD (j + 1) 0 = rest.getD j 0 := by
              simp [List.getD]
            rw [hidx, hcp, hval]
      · intro c hc
        obtain ⟨c1, hc1, hg1, he1, ho1, hr1, hb1⟩ := Ptr.store?_meta hstore hc
        obtain ⟨c2, hc2, hg2, he2, ho2, hr2, hb2⟩ := hmeta2 c1 hc1
        exact ⟨c2, hc2, hg2.trans hg1, he2.trans he1, ho2.trans ho1,
          hr2.trans hr1, hb2.trans hb1⟩

private theorem copyRangeAux_content {dst src : Ptr} {db sb i n k : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1) (hki : k + i = n) (hwf : m.WF)
    (hsrc : ∀ j, j < n → src.Readable m (sb + j))
    (hprefix : ∀ j, j < i →
      memByte m dst (dst.offset + (db + j) * dst.width) =
        memByte m src (src.offset + (sb + j) * src.width))
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m', copyRangeAux dst src db sb i n m k = .ok m' ∧ m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n →
        memByte m' dst (dst.offset + (db + j) * dst.width) =
          memByte m src (src.offset + (sb + j) * src.width)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) := by
  induction k generalizing i m with
  | zero =>
      have hi : i = n := by omega
      subst i
      refine ⟨m, rfl, hwf, ?_, ?_, ?_⟩
      · intro id hid
        rfl
      · intro j hj
        exact hprefix j hj
      · intro c hc
        exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      by_cases hlt : i < n
      · obtain ⟨v, hload⟩ := Ptr.readable_load (hsrc i hlt)
        have hW : dst.Writable m (db + i) := ⟨hconDst, hdst i hlt⟩
        obtain ⟨m1, hstore⟩ := Ptr.writable_store (v := v) hW
        have hloadByte : UInt8.ofNat v =
            memByte m src (src.offset + (sb + i) * src.width) := by
          obtain ⟨cs, hcs, hgen, hle, hall, hv⟩ := Ptr.load?_ok_shape hload
          unfold memByte
          rw [hcs, hv, hwSrc, Cell.bytesNat_one]
          exact UInt8.ofNat_toNat
        have hwritable1 : ∀ j, j < n → dst.Writable m1 (db + j) := by
          intro j hj
          exact ⟨hconDst, Ptr.store_preserves_bounds hstore (hdst j hj)⟩
        have hsrc1 : ∀ j, j < n → src.Readable m1 (sb + j) := by
          intro j hj
          have hcells := Ptr.store_cells_other hstore (id := src.prov.id) hid.symm
          exact Ptr.Readable.of_cells_eq hcells (hsrc j hj)
        have hprefix1 : ∀ j, j < i + 1 →
            memByte m1 dst (dst.offset + (db + j) * dst.width) =
              memByte m1 src (src.offset + (sb + j) * src.width) := by
          intro j hj
          by_cases hji : j = i
          · subst j
            have hstoreByte := memByte_store_inside hstore (i := db + i) (v := v)
              (b := 0) (by omega)
            have hstoreByte' : memByte m1 dst
                (dst.offset + (db + i) * dst.width) = UInt8.ofNat v := by
              simpa using hstoreByte
            rw [hstoreByte', hloadByte]
            have hsrccells := Ptr.store_cells_other hstore (id := src.prov.id) hid.symm
            exact (memByte_cells_eq hsrccells).symm
          · have hjlt : j < i := by omega
            have hstoreOut := memByte_store_of_outside hstore (i := db + i) (v := v)
              (idx := dst.offset + (db + j) * dst.width) ?_
            · have hdstCells := Ptr.store_cells_other hstore (id := src.prov.id) hid.symm
              calc memByte m1 dst (dst.offset + (db + j) * dst.width)
                  = memByte m dst (dst.offset + (db + j) * dst.width) := hstoreOut
                _ = memByte m src (src.offset + (sb + j) * src.width) := hprefix j hjlt
                _ = memByte m1 src (src.offset + (sb + j) * src.width) :=
                    (memByte_cells_eq hdstCells).symm
            · intro hcon
              rw [hwDst] at hcon
              omega
        have hk' : k + (i + 1) = n := by omega
        obtain ⟨m2, hloop, hwf2, hother2, hcontent2, hmeta2⟩ :=
          ih (i := i + 1) (m := m1) hk' (Ptr.store_wf hwf hstore)
            hsrc1 hprefix1 (fun j hj => Ptr.store_preserves_bounds hstore (hdst j hj))
        have hloopEq : copyRangeAux dst src db sb i n m (k + 1) = .ok m2 := by
          simp only [copyRangeAux, if_pos hlt, hload, hstore]
          exact hloop
        refine ⟨m2, hloopEq, hwf2, ?_, ?_, ?_⟩
        · intro id hid2
          rw [hother2 id hid2]
          exact Ptr.store_cells_other hstore hid2
        · intro j hj
          have hc := hcontent2 j hj
          have hcells0 : m1.cells src.prov.id = m.cells src.prov.id :=
            Ptr.store_cells_other hstore (id := src.prov.id) hid.symm
          calc memByte m2 dst (dst.offset + (db + j) * dst.width)
              = memByte m1 src (src.offset + (sb + j) * src.width) := hc
            _ = memByte m src (src.offset + (sb + j) * src.width) :=
                memByte_cells_eq (p := src) hcells0
        · intro c hc
          obtain ⟨c1, hc1, hg1, he1, ho1, hr1, hb1⟩ := Ptr.store?_meta hstore hc
          obtain ⟨c2, hc2, hg2, he2, ho2, hr2, hb2⟩ := hmeta2 c1 hc1
          exact ⟨c2, hc2, hg2.trans hg1, he2.trans he1, ho2.trans ho1,
            hr2.trans hr1, hb2.trans hb1⟩
      · simp only [copyRangeAux, if_neg hlt]
        have hi : i = n := by omega
        refine ⟨m, rfl, hwf, ?_, ?_, ?_⟩
        · intro id hid
          rfl
        · intro j hj
          exact hprefix j (by omega)
        · intro c hc
          exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- The source `@memcpy` byte copy stays inside both spans and writes exactly
the source bytes into the destination. -/
theorem copyRange_content {dst src : Ptr} {db sb n : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1) (hwf : m.WF)
    (hsrc : ∀ j, j < n → src.Readable m (sb + j))
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m', copyRange dst src db sb n m = .ok m' ∧ m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n →
        memByte m' dst (dst.offset + (db + j) * dst.width) =
          memByte m src (src.offset + (sb + j) * src.width)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) :=
  copyRangeAux_content (i := 0) (k := n) hid hwDst hconDst hwSrc
    (by omega) hwf hsrc (by intro j hj; omega) hdst

/-! ## Allocation image for compact Unicode objects -/

/-- Replace one object's cell by a fresh compact-Unicode storage cell whose
extent is computed from the allocated string's kind and code-point count. -/
def Mem.setUnicodeStorage (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (kind : StrKind) (nchars : Nat) : Mem :=
  match m.cells o with
  | none => m
  | some c =>
      m.setCell o { c with
        extent := unicodeAllocExtent L kind nchars
        bytes := fun _ => 0
        init := fun _ => false }

def unicodePostImage (L : PyUnicodeLayout) (t : Invocation) (o : ObjId)
    (kind : StrKind) (nchars : Nat) : Mem :=
  Mem.setUnicodeStorage L (Mem.ofInvocationPayload t []) o kind nchars

theorem unicodePostImage_WF (L : PyUnicodeLayout) (t : Invocation) (o : ObjId)
    (kind : StrKind) (nchars : Nat) :
    (unicodePostImage L t o kind nchars).WF := by
  unfold unicodePostImage Mem.setUnicodeStorage
  cases hc : (Mem.ofInvocationPayload t []).cells o with
  | none => simpa [hc] using ofInvocationPayload_WF t []
  | some c => exact Mem.setCell_wf (ofInvocationPayload_WF t []) hc rfl

theorem unicodePostImage_storage {L : PyUnicodeLayout} {t : Invocation}
    {o : ObjId} {st : PyStr}
    (hl : t.heap.lookup o =
      some { obj := .str st, refcnt := 1, immortal := false }) :
    UnicodeStorageAt L (unicodePostImage L t o st.kind st.codePoints.length)
      (unicodeAllocPtr o) (unicodeDataOffset L st.kind)
      (unicodeUnitSize st.kind) st.codePoints.length := by
  unfold UnicodeStorageAt
  unfold unicodePostImage Mem.setUnicodeStorage
  have hbase : (Mem.ofInvocationPayload t []).cells o =
      some { gen := 0, extent := (PyObject.str st).payloadExtent,
             bytes := (PyObject.str st).payloadByte,
             init := (PyObject.str st).payloadInit,
             refs := t.referenceCountMulti o - ([].occurs o),
             borrows := [].occurs o, owner := .cpython } :=
    ofInvocationPayload_cells_some hl
  rw [hbase]
  refine ⟨{ gen := 0,
            extent := unicodeDataOffset L st.kind +
              st.codePoints.length * unicodeUnitSize st.kind,
            bytes := fun _ => 0, init := fun _ => false,
            refs := t.referenceCountMulti o - ([].occurs o),
            borrows := [].occurs o, owner := .cpython }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Mem.setCell, unicodeAllocPtr, unicodeAllocExtent]

/-- Source-level successful `PyUnicode_New` with a fresh object and its exact
string kind/code points. -/
structure UnicodeNewSuccess (E : Env) (s t : Invocation) (size maxchar : Int)
    (r : ApiResult) (out : List Arg) (o : ObjId) (st : PyStr) : Prop where
  postOk : (unicodeNew E).postOk s [.num size, .num maxchar] r out t
  result : r = .newRef o
  freshHeap : o ∉ s.heap.objects
  state : t = s.alloc o (.str st)
  sizeEq : st.codePoints.length = size.toNat
  kindEq : st.kind = StrKind.ofMaxChar maxchar.toNat
  bound : ∀ c ∈ st.codePoints, c ≤ maxchar.toNat

/-- Extraction of the named shape from a successful `unicodeNew` post. -/
theorem unicodeNewSuccess_of_post {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg} {o : ObjId}
    (hpost : (unicodeNew E).postOk s [.num size, .num maxchar] r out t)
    (hr : r = .newRef o) (hfresh : o ∉ s.heap.objects) :
    ∃ st : PyStr, UnicodeNewSuccess E s t size maxchar r out o st := by
  have hpost' := hpost
  unfold unicodeNew at hpost
  dsimp only at hpost
  rcases hpost with ⟨o', cps, hlen, hbound, hr', hout, ht⟩
  have ho : o' = o := by
    have hEq : ApiResult.newRef o' = ApiResult.newRef o := hr'.symm.trans hr
    cases hEq
    rfl
  subst o'
  refine ⟨⟨StrKind.ofMaxChar maxchar.toNat, cps⟩, ?_⟩
  exact
    { postOk := hpost'
      result := hr
      freshHeap := hfresh
      state := ht
      sizeEq := hlen
      kindEq := rfl
      bound := hbound }

private theorem alloc_lookup_self_of_fresh {s : Invocation} {o : ObjId}
    {obj : PyObject} (hfresh : o ∉ s.heap.objects) :
    (s.alloc o obj).heap.lookup o =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

/-- The allocation-to-storage correspondence: a fresh successful
`PyUnicode_New` allocates a cell whose M1 image satisfies `UnicodeStorageAt`
at the layout-derived data offset and code-unit width. -/
theorem unicodeNewSuccess_storage {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg} {o : ObjId}
    {st : PyStr} (h : UnicodeNewSuccess E s t size maxchar r out o st) :
    UnicodeStorageAt E.layout.unicode
      (unicodePostImage E.layout.unicode t o st.kind st.codePoints.length)
      (unicodeAllocPtr o) (unicodeDataOffset E.layout.unicode st.kind)
      (unicodeUnitSize st.kind) st.codePoints.length := by
  have hlook : t.heap.lookup o =
      some { obj := .str st, refcnt := 1, immortal := false } := by
    rw [h.state]
    exact alloc_lookup_self_of_fresh h.freshHeap
  exact unicodePostImage_storage hlook

/-- A successful `unicodeNew` allocation preserves multiplicity safety under
freshness. -/
theorem unicodeNewSuccess_multiSafe {S : Singletons} {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg} {o : ObjId}
    {st : PyStr} (hs : Invocation.MultiSafe S s)
    (h : UnicodeNewSuccess E s t size maxchar r out o st)
    (hmax : maxchar.toNat ≤ 0x10FFFF) :
    Invocation.MultiSafe S t := by
  have hwf : st.wellFormed := by
    unfold PyStr.wellFormed PyStr.wellFormedB
    have hcps : st.codePoints.all (fun c => decide (c ≤ 0x10FFFF)) = true := by
      rw [List.all_eq_true]
      intro c hc
      rw [decide_eq_true_eq]
      exact Nat.le_trans (h.bound c hc) hmax
    have hkindBound : (match st.kind with
      | .ascii => st.codePoints.all (fun c => decide (c ≤ 0x7F))
      | .latin1 => st.codePoints.all (fun c => decide (c ≤ 0xFF))
      | .bmp => st.codePoints.all (fun c => decide (c ≤ 0xFFFF))
      | .ucs4 => true) = true := by
      rw [h.kindEq]
      unfold StrKind.ofMaxChar
      by_cases h1 : maxchar.toNat ≤ 0x7F
      · rw [if_pos h1]
        rw [List.all_eq_true]
        intro c hc
        rw [decide_eq_true_eq]
        exact Nat.le_trans (h.bound c hc) h1
      · rw [if_neg h1]
        by_cases h2 : maxchar.toNat ≤ 0xFF
        · rw [if_pos h2]
          rw [List.all_eq_true]
          intro c hc
          rw [decide_eq_true_eq]
          exact Nat.le_trans (h.bound c hc) h2
        · rw [if_neg h2]
          by_cases h3 : maxchar.toNat ≤ 0xFFFF
          · rw [if_pos h3]
            rw [List.all_eq_true]
            intro c hc
            rw [decide_eq_true_eq]
            exact Nat.le_trans (h.bound c hc) h3
          · rw [if_neg h3]
    rw [hcps]
    simp only [Bool.true_and]
    exact hkindBound
  have hfreshOwn : o ∉ s.owned := by
    intro hmem
    have hlive := List.all_eq_true.mp hs.2.2.1 o hmem
    unfold Heap.live at hlive
    cases hl : s.heap.lookup o with
    | none => rw [hl] at hlive; simp at hlive
    | some e =>
        have hmemobj : o ∈ s.heap.objects :=
          List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hl)
        exact h.freshHeap hmemobj
  have hfreshBor : o ∉ s.borrowed := by
    intro hmem
    have hlive := List.all_eq_true.mp hs.2.2.2.1.2.1 o hmem
    unfold Heap.live at hlive
    cases hl : s.heap.lookup o with
    | none => rw [hl] at hlive; simp at hlive
    | some e =>
        have hmemobj : o ∈ s.heap.objects :=
          List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hl)
        exact h.freshHeap hmemobj
  have hpost : AllocPost s (.str st) r t :=
    ⟨o, h.result, h.freshHeap, hfreshOwn, hfreshBor, h.state⟩
  have hm := allocPost_multiSafe (S := S) (s := s) (t := t)
    (k := .str st) (r := r) hs hpost hwf rfl rfl
    (by intro hh; cases hh) (by intro hh; cases hh) (by intro hh; cases hh)
  exact hm

private theorem unicodeNew_postErr_shape {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (herr : (unicodeNew E).postErr s [.num size, .num maxchar] r out e t) :
    r = .null ∧ out = [] ∧ e = ⟨.memory, "PyUnicode_New", none, none⟩ ∧
      t = s.raise e := by
  unfold unicodeNew at herr
  dsimp only at herr
  obtain ⟨hr, hout, he, ht⟩ := herr
  exact ⟨hr, hout, he, by rw [he]; exact ht⟩

/-- A failed `PyUnicode_New` raises the exact memory error and preserves
multiplicity safety without writing. -/
theorem unicodeNewFailure_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {size maxchar : Int} {r : ApiResult}
    {out : List Arg}
    (hs : Invocation.MultiSafe S s)
    (herr : (unicodeNew E).postErr s [.num size, .num maxchar] r out
      ⟨.memory, "PyUnicode_New", none, none⟩ t) :
    Invocation.MultiSafe S t ∧ r = .null := by
  unfold unicodeNew at herr
  obtain ⟨hr, hout, he, ht⟩ := herr
  have ht' : t = s.raise ⟨.memory, "PyUnicode_New", none, none⟩ := by
    rw [he]; exact ht
  refine ⟨?_, hr⟩
  rw [ht']
  exact Invocation.raise_multiSafe hs
    (by intro o ho; simp at ho)

/-! ## `newAsciiString` -/

def asciiSourceByte (m : Mem) (src : Ptr) (k : Nat) : UInt8 :=
  memByte m src (src.offset + k * src.width)

def asciiSourceValues (m : Mem) (src : Ptr) (len : Nat) : List Nat :=
  (List.range len).map (fun k => (asciiSourceByte m src k).toNat)

/-- Source `newAsciiString` write transition over an already allocated output
cell: the `len <= 16` short store loop and the `len > 16` `@memcpy` branch. -/
def newAsciiStringWrite (L : PyUnicodeLayout) (p src : Ptr) (len : Nat)
    (m : Mem) : Except Fault Mem :=
  if len = 0 then .ok m
  else if len ≤ 16 then
    writeUnitListAux (Ptr.unitPtr p L.asciiHeaderSize 1) 0
      (asciiSourceValues m src len) m
  else
    copyRange p src L.asciiHeaderSize 0 len m

private theorem range_map_getD (n : Nat) (f : Nat → Nat) :
    ∀ k < n, ((List.range n).map f).getD k 0 = f k := by
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem unitPtr_writable {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {dataOffset unitSize nchars o : Nat}
    (hs : UnicodeStorageAt L m p dataOffset unitSize nchars)
    (ho : o < nchars) :
    (Ptr.unitPtr p dataOffset unitSize).Writable m o := by
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨hmut, ?_⟩
  refine ⟨cell, ?_, ?_, ?_⟩
  · show m.cells p.prov.id = some cell
    simpa [Ptr.unitPtr] using hc
  · simpa [Ptr.unitPtr] using hgen
  · show (Ptr.unitPtr p dataOffset unitSize).offset +
        o * (Ptr.unitPtr p dataOffset unitSize).width +
        (Ptr.unitPtr p dataOffset unitSize).width ≤ cell.extent
    simp only [Ptr.unitPtr, hoff, hext]
    have hmul : (o + 1) * unitSize ≤ nchars * unitSize :=
      Nat.mul_le_mul_right unitSize (Nat.succ_le_of_lt ho)
    have hadd : dataOffset + o * unitSize + unitSize = dataOffset + (o + 1) * unitSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    omega

private theorem unicodeStorageAt_store_preserves {L : PyUnicodeLayout} {m m' : Mem}
    {p : Ptr} {dataOffset unitSize nchars i v : Nat}
    (hs : UnicodeStorageAt L m p dataOffset unitSize nchars)
    (h : (Ptr.unitPtr p dataOffset unitSize).store? m i v = .ok m') :
    UnicodeStorageAt L m' p dataOffset unitSize nchars := by
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  obtain ⟨c', hc', hgen', hext', howner', -, -⟩ := Ptr.store?_meta h hc
  refine ⟨c', hc', ?_, howner'.trans howner, hoff, hwid, hmut, ?_⟩
  · rw [hgen']; exact hgen
  · rw [hext']; exact hext

/-- The source `newAsciiString` write transition preserves well-formedness and
the allocated storage and writes exactly the source bytes. -/
theorem newAsciiStringWrite_safe {L : PyUnicodeLayout} {p src : Ptr}
    {m : Mem} {len : Nat}
    (hL : L.Assumptions) (hwf : m.WF)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 len)
    (hsrcW : src.width = 1) (hdist : src.prov.id ≠ p.prov.id)
    (hread : ∀ k, k < len → src.Readable m k) :
    ∃ m', newAsciiStringWrite L p src len m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      UnicodeStorageAt L m' p L.asciiHeaderSize 1 len ∧
      (∀ k, k < len →
        ∀ b, b < 1 →
          memByte m' (Ptr.unitPtr p L.asciiHeaderSize 1)
              (p.offset + L.asciiHeaderSize + k * 1 + b) =
            UInt8.ofNat (Nat.shiftRight
              ((asciiSourceByte m src k).toNat) (8 * b))) := by
  unfold newAsciiStringWrite
  by_cases hzero : len = 0
  · simp only [if_pos hzero]
    refine ⟨m, rfl, hwf, fun _ _ => rfl, hs, ?_⟩
    intro k hk; omega
  · simp only [if_neg hzero]
    by_cases hshort : len ≤ 16
    · simp only [if_pos hshort]
      let dst := Ptr.unitPtr p L.asciiHeaderSize 1
      have hw : ∀ i, i < (asciiSourceValues m src len).length →
          dst.Writable m (0 + i) := by
        intro i hi
        have hilen : i < len := by
          simpa [asciiSourceValues] using hi
        have hWi := unitPtr_writable (L := L) (m := m) (p := p)
          (dataOffset := L.asciiHeaderSize) (unitSize := 1) (nchars := len)
          (o := i) hs hilen
        simpa [dst] using hWi
      obtain ⟨m', hloop, hwf', hother, hprefix, hcontent, hmeta⟩ :=
        writeUnitListAux_spec (dst := dst) (base := 0)
          (values := asciiSourceValues m src len) (m := m) hwf hw
      have hvalsLen : (asciiSourceValues m src len).length = len := by
        simp [asciiSourceValues]
      obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
      refine ⟨m', ?_, hwf', ?_, ?_, ?_⟩
      · simpa [dst] using hloop
      · intro id hid
        exact hother id hid
      · obtain ⟨c', hc', hgen', hext', howner', -, -⟩ := hmeta cell hc
        refine ⟨c', hc', ?_, howner'.trans howner, hoff, hwid, hmut, ?_⟩
        · rw [hgen']; exact hgen
        · rw [hext']; exact hext
      · intro k hk b hb
        have hk' : k < (asciiSourceValues m src len).length := by
          simpa [hvalsLen] using hk
        have hcontent' := hcontent k hk' b hb
        have hidx : dst.offset + (0 + k) * dst.width + b =
            p.offset + L.asciiHeaderSize + k * 1 + b := by
          simp [dst, Ptr.unitPtr, hoff]
        rw [← hidx]
        change memByte m' dst _ = _
        rw [hcontent']
        have hget : (asciiSourceValues m src len).getD k 0 =
            (asciiSourceByte m src k).toNat := by
          exact range_map_getD len (fun j => (asciiSourceByte m src j).toNat) k hk
        rw [hget]
    · simp only [if_neg hshort]
      obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
      have hdstAll : ∀ j, j < len → p.InBounds m (L.asciiHeaderSize + j) := by
        intro j hj
        refine ⟨cell, hc, hgen, ?_⟩
        rw [hoff, hwid, hext]
        omega
      have hsrcRead : ∀ j, j < len → src.Readable m (0 + j) := by
        intro j hj; simpa using hread j hj
      obtain ⟨m', hcopy, hwf', hother, hcontent, hmeta⟩ :=
        copyRange_content (dst := p) (src := src) (db := L.asciiHeaderSize)
          (sb := 0) (n := len) (m := m) hdist.symm hwid hmut
          hsrcW hwf hsrcRead hdstAll
      refine ⟨m', ?_, hwf', ?_, ?_, ?_⟩
      · simpa using hcopy
      · intro id hid; exact hother id hid
      · obtain ⟨c', hc', hgen', hext', howner', -, -⟩ := hmeta cell hc
        refine ⟨c', hc', ?_, howner'.trans howner, hoff, hwid, hmut, ?_⟩
        · rw [hgen']; exact hgen
        · rw [hext']; exact hext
      · intro k hk b hb
        have hb0 : b = 0 := by omega
        subst hb0
        have hc' := hcontent k hk
        have hidx : p.offset + L.asciiHeaderSize + k * 1 + 0 =
            p.offset + (L.asciiHeaderSize + k) * p.width := by
          rw [hwid]
          omega
        rw [hidx]
        change memByte m' p _ = _
        rw [hc']
        have hsrcByte : memByte m src (src.offset + (0 + k) * src.width) =
            asciiSourceByte m src k := by
          simp [asciiSourceByte, hsrcW]
        rw [hsrcByte]
        have hshift : Nat.shiftRight (asciiSourceByte m src k).toNat 0 =
            (asciiSourceByte m src k).toNat := by simp
        rw [hshift, UInt8.ofNat_toNat]

/-! ## `newAsciiString` denotation and contract -/

/-- Successful source-level denotation of `newAsciiString`: either a failed
`PyUnicode_New` leaves memory unchanged, or a fresh `.ascii` string object of
code points equal to the source bytes is allocated and filled by the source
write transition. -/
def NewAsciiStringDenotes (E : Env) (s t : Invocation) (len : Nat)
    (src : Ptr) (m m' : Mem) (r : ApiResult) (res : Except Fail ObjId) : Prop :=
  (∃ out e, (unicodeNew E).postErr s [.num (len : Int), .num (0x7F : Int)]
      r out e t ∧ m' = m ∧ res = .error .pyError) ∨
  ∃ out o st,
    UnicodeNewSuccess E s t (len : Int) (0x7F : Int) r out o st ∧
    st.kind = .ascii ∧ st.codePoints.length = len ∧
    st.codePoints =
      (List.range len).map (fun k => (asciiSourceByte m src k).toNat) ∧
    (∀ k, k < len → (asciiSourceByte m src k).toNat ≤ 0x7F) ∧
    m = unicodePostImage E.layout.unicode t o st.kind st.codePoints.length ∧
    src.prov.id ≠ o ∧ src.width = 1 ∧
    (∀ k, k < len → src.Readable m k) ∧
    newAsciiStringWrite E.layout.unicode (unicodeAllocPtr o) src len m = .ok m' ∧
    res = .ok o

/-- Source-level contract for `newAsciiString`: a failed allocation raises the
exact `PyUnicode_New` error and writes nothing; a successful allocation keeps
multiplicity safety, preserves every other cell, preserves the compact ASCII
storage, and leaves the written code-point bytes tied to the source span. -/
theorem newAsciiString_contract {S : Singletons} {E : Env}
    {s t : Invocation} {len : Nat} {src : Ptr} {m m' : Mem}
    {r : ApiResult} {res : Except Fail ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hs : Invocation.MultiSafe S s)
    (hden : NewAsciiStringDenotes E s t len src m m' r res) :
    Invocation.MultiSafe S t ∧
      ((res = .error .pyError ∧ m' = m ∧ r = .null ∧
          ∃ out e, (unicodeNew E).postErr s [.num (len : Int), .num (0x7F : Int)]
            r out e t ∧ e = ⟨.memory, "PyUnicode_New", none, none⟩) ∨
       (∃ out o st,
          res = .ok o ∧ r = .newRef o ∧
          UnicodeNewSuccess E s t (len : Int) (0x7F : Int) r out o st ∧
          st.codePoints =
            (List.range len).map (fun k => (asciiSourceByte m src k).toNat) ∧
          m'.WF ∧
          (∀ id : AllocId, id ≠ o → m'.cells id = m.cells id) ∧
          UnicodeStorageAt E.layout.unicode m' (unicodeAllocPtr o)
            E.layout.unicode.asciiHeaderSize 1 len ∧
          (∀ k, k < len → ∀ b, b < 1 →
            memByte m' (Ptr.unitPtr (unicodeAllocPtr o)
                  E.layout.unicode.asciiHeaderSize 1)
                ((unicodeAllocPtr o).offset + E.layout.unicode.asciiHeaderSize +
                  k * 1 + b) =
              UInt8.ofNat (Nat.shiftRight
                ((asciiSourceByte m src k).toNat) (8 * b))))) := by
  rcases hden with ⟨out, e, herr, hm', hres⟩ | ⟨out, o, st, hnew, hkind, hlen, hcps,
    hbound, hm, hdist, hsrcW, hread, hwrite, hres⟩
  · obtain ⟨hr, -, he, ht⟩ := unicodeNew_postErr_shape herr
    have hmul : Invocation.MultiSafe S t := by
      have herr' : (unicodeNew E).postErr s
          [.num (len : Int), .num (0x7F : Int)] r out
          ⟨.memory, "PyUnicode_New", none, none⟩ t := by
        rw [← he]
        exact herr
      exact (unicodeNewFailure_multiSafe hs herr').1
    refine ⟨hmul, Or.inl ⟨hres, hm', hr, out, e, herr, he⟩⟩
  · have hmax : ((0x7F : Int)).toNat ≤ 0x10FFFF := by decide
    have hmul : Invocation.MultiSafe S t :=
      unicodeNewSuccess_multiSafe hs hnew hmax
    have hstorage := unicodeNewSuccess_storage hnew
    have hstorage' : UnicodeStorageAt E.layout.unicode m (unicodeAllocPtr o)
        E.layout.unicode.asciiHeaderSize 1 len := by
      rw [hm]
      simpa [hkind, hlen, unicodeDataOffset, unicodeUnitSize] using hstorage
    have hdist' : src.prov.id ≠ (unicodeAllocPtr o).prov.id := by
      simpa [unicodeAllocPtr] using hdist
    have hread' : ∀ k, k < len → src.Readable m k := hread
    have hwf : m.WF := by
      rw [hm]
      exact unicodePostImage_WF E.layout.unicode t o st.kind st.codePoints.length
    obtain ⟨m'', hsafe, hwf', hother, hstor, hcontent⟩ :=
      newAsciiStringWrite_safe hL hwf hstorage' hsrcW hdist' hread'
    have hEq : m'' = m' := by
      have h1 : (Except.ok m'' : Except Fault Mem) = .ok m' := by
        rw [← hsafe, hwrite]
      injection h1
    subst hEq
    refine ⟨hmul, Or.inr ⟨out, o, st, hres, hnew.result, hnew,
      hcps, hwf', ?_, ?_, ?_⟩⟩
    · intro id hid
      have hid' : id ≠ (unicodeAllocPtr o).prov.id := by
        simpa [unicodeAllocPtr] using hid
      exact hother id hid'
    · simpa [unicodeAllocPtr] using hstor
    · intro k hk b hb
      have h := hcontent k hk b hb
      simpa [unicodeAllocPtr, Ptr.unitPtr] using h

private theorem UnicodeStorageAt.of_meta {L : PyUnicodeLayout} {m m' : Mem}
    {p : Ptr} {dataOffset unitSize nchars : Nat}
    (hs : UnicodeStorageAt L m p dataOffset unitSize nchars)
    (hmeta : ∀ c : Cell, m.cells p.prov.id = some c →
      ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧
        c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
        c'.borrows = c.borrows) :
    UnicodeStorageAt L m' p dataOffset unitSize nchars := by
  obtain ⟨c, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  obtain ⟨c', hc', hgen', hext', howner', -, -⟩ := hmeta c hc
  exact ⟨c', hc', hgen'.trans hgen, howner'.trans howner, hoff, hwid, hmut,
    hext'.trans hext⟩

/-- A generic Unicode unit-write loop contract taking the value list directly. -/
private theorem unicodeWriteUnits_safe {L : PyUnicodeLayout} {p : Ptr} {m : Mem}
    {nchars dataOffset unitSize : Nat} {values : List Nat}
    (hwf : m.WF) (hs : UnicodeStorageAt L m p dataOffset unitSize nchars)
    (hvaluesLen : values.length = nchars) :
    ∃ m', writeUnitListAux (Ptr.unitPtr p dataOffset unitSize) 0 values m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      UnicodeStorageAt L m' p dataOffset unitSize nchars ∧
      (∀ o, o < nchars → ∀ b, b < unitSize →
        memByte m' p (p.offset + dataOffset + o * unitSize + b) =
          UInt8.ofNat (Nat.shiftRight (values.getD o 0) (8 * b))) := by
  let dst := Ptr.unitPtr p dataOffset unitSize
  have hw : ∀ i, i < values.length → dst.Writable m (0 + i) := by
    intro i hi
    have hin : i < nchars := by rw [hvaluesLen] at hi; exact hi
    have hWi := unitPtr_writable (L := L) (m := m) (p := p)
      (dataOffset := dataOffset) (unitSize := unitSize) (nchars := nchars)
      (o := i) hs hin
    simpa [dst] using hWi
  obtain ⟨m', hloop, hwf', hother, hprefix, hcontent, hmeta⟩ :=
    writeUnitListAux_spec (dst := dst) (base := 0) (values := values) (m := m) hwf hw
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  have hcellDst : m.cells dst.prov.id = some cell := by
    simpa [dst, Ptr.unitPtr] using hc
  refine ⟨m', ?_, hwf', ?_, ?_, ?_⟩
  · simpa [dst] using hloop
  · intro id hid
    have hid' : id ≠ dst.prov.id := by simpa [dst, Ptr.unitPtr] using hid
    exact hother id hid'
  · refine UnicodeStorageAt.of_meta (m := m) (m' := m') (L := L)
      (p := p) (dataOffset := dataOffset) (unitSize := unitSize)
      (nchars := nchars) ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ ?_
    intro c hc
    have hcDst : m.cells dst.prov.id = some c := by
      simpa [dst, Ptr.unitPtr] using hc
    obtain ⟨c', hc', hg, he, ho, hr, hb⟩ := hmeta c hcDst
    refine ⟨c', ?_, hg, he, ho, hr, hb⟩
    simpa [dst, Ptr.unitPtr] using hc'
  · intro o ho b hb
    have ho' : o < values.length := by rw [hvaluesLen]; exact ho
    have hcontent' := hcontent o ho' b hb
    have hidx : dst.offset + (0 + o) * dst.width + b =
        p.offset + dataOffset + o * unitSize + b := by
      simp [dst, Ptr.unitPtr, hoff]
    rw [← hidx]
    change memByte m' p (dst.offset + (0 + o) * dst.width + b) =
      UInt8.ofNat (Nat.shiftRight (values.getD o 0) (8 * b))
    exact hcontent'

/-! ## `newUnicodeFromCodes` -/

/-- The `maxchar` argument the source passes to `PyUnicode_New`: the clamped
width, or `0x7F` when the clamped width is zero. -/
def unicodeCallMaxchar (maxchar : Nat) : Nat :=
  if unicodeWidthC maxchar = 0 then 0x7F else unicodeWidthC maxchar

/-- The mask of the `newUnicodeFromCodes` width branch. -/
def unicodeFromCodesMask (width : Nat) : Nat :=
  if width ≤ 0x7F then 0x7F
  else if width < 0x100 then 0xFF
  else if width < 0x10000 then 0xFFFF
  else 0xFFFFFFFF

/-- One source `u32` read from the codes span at element `o`. -/
def unicodeCodeWord (m : Mem) (codes : Ptr) (o : Nat) : Nat :=
  match codes.load? m o with
  | .ok v => v
  | .error _ => 0

/-- The masked code words written by the source branch loops. -/
def unicodeFromCodesValues (m : Mem) (codes : Ptr) (nchars width : Nat) :
    List Nat :=
  (List.range nchars).map (fun o =>
    Nat.land (unicodeCodeWord m codes o) (unicodeFromCodesMask width))

/-- Source `newUnicodeFromCodes` write transition after a successful
allocation: the branch loops for ASCII/Latin-1/BMP and short UCS-4, and the
UCS-4 `@memcpy` branch for more than 16 code points. -/
def newUnicodeFromCodesWrite (L : PyUnicodeLayout) (p codes : Ptr)
    (nchars maxchar : Nat) (m : Mem) : Except Fault Mem :=
  if nchars = 0 then .ok m
  else
    let width := unicodeWidthC maxchar
    let plan := newUnicodeFromCodesPlan L maxchar
    if width < 0x10000 ∨ nchars ≤ 16 then
      writeUnitListAux (Ptr.unitPtr p plan.dataOffset plan.unitSize) 0
        (unicodeFromCodesValues m codes nchars width) m
    else
      copyRange p { codes with width := 1 } plan.dataOffset 0
        (nchars * 4) m

private theorem codesByte_readable {m : Mem} {codes : Ptr} {nchars i : Nat}
    (hw : codes.width = 4)
    (hread : ∀ o, o < nchars → codes.Readable m o)
    (hi : i < nchars * 4) :
    ({ codes with width := 1 } : Ptr).Readable m i := by
  have hdm : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have hdm' : (i / 4) * 4 + i % 4 = i := by
    rw [Nat.mul_comm]
    exact hdm
  have hdiv : i / 4 < nchars :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr hi
  have hmod : i % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨c, hc, hgen, hb, hinit⟩ := hread (i / 4) hdiv
  rw [hw] at hinit
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · show m.cells codes.prov.id = some c
    exact hc
  · show c.gen = codes.prov.gen
    exact hgen
  · show codes.offset + i * 1 + 1 ≤ c.extent
    rw [hw] at hb
    omega
  · intro k hk
    have hkw : ({ codes with width := 1 } : Ptr).width = 1 := rfl
    rw [hkw] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    show c.init (codes.offset + i * 1 + 0) = true
    have hval : codes.offset + i * 1 + 0 =
        codes.offset + (i / 4) * 4 + i % 4 := by omega
    rw [hval]
    exact hinit (i % 4) hmod

/-- The branch content of the source `newUnicodeFromCodes` write transition. -/
def unicodeFromCodesContent (L : PyUnicodeLayout) (m m' : Mem) (p codes : Ptr)
    (nchars maxchar : Nat) : Prop :=
  (nchars = 0 ∧ m' = m) ∨
    (nchars ≠ 0 ∧
      (((unicodeWidthC maxchar < 0x10000 ∨ nchars ≤ 16) ∧
          (∀ o, o < nchars → ∀ b,
            b < (newUnicodeFromCodesPlan L maxchar).unitSize →
            memByte m' p (p.offset +
                (newUnicodeFromCodesPlan L maxchar).dataOffset +
                o * (newUnicodeFromCodesPlan L maxchar).unitSize + b) =
              UInt8.ofNat (Nat.shiftRight
                (Nat.land (unicodeCodeWord m codes o)
                  (unicodeFromCodesMask (unicodeWidthC maxchar))) (8 * b)))) ∨
        (0x10000 ≤ unicodeWidthC maxchar ∧ 16 < nchars ∧
          (∀ i, i < nchars * 4 →
            memByte m' p (p.offset +
                (newUnicodeFromCodesPlan L maxchar).dataOffset + i) =
              memByte m codes (codes.offset + i)))))

/-- The source `newUnicodeFromCodes` write transition preserves well-formedness
and storage; the branch loops write the masked code-word bytes, and the UCS-4
`@memcpy` branch copies the raw code bytes. -/
theorem newUnicodeFromCodesWrite_safe {L : PyUnicodeLayout} {p codes : Ptr}
    {m : Mem} {nchars maxchar : Nat}
    (hwf : m.WF)
    (hs : UnicodeStorageAt L m p (newUnicodeFromCodesPlan L maxchar).dataOffset
      (newUnicodeFromCodesPlan L maxchar).unitSize nchars)
    (hcodesW : codes.width = 4) (hdist : codes.prov.id ≠ p.prov.id)
    (hread : ∀ o, o < nchars → codes.Readable m o) :
    ∃ m', newUnicodeFromCodesWrite L p codes nchars maxchar m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      UnicodeStorageAt L m' p (newUnicodeFromCodesPlan L maxchar).dataOffset
        (newUnicodeFromCodesPlan L maxchar).unitSize nchars ∧
      unicodeFromCodesContent L m m' p codes nchars maxchar := by
  by_cases hzero : nchars = 0
  · have hfun : newUnicodeFromCodesWrite L p codes nchars maxchar m = .ok m := by
      simp [newUnicodeFromCodesWrite, hzero]
    refine ⟨m, hfun, hwf, fun _ _ => rfl, hs, Or.inl ⟨hzero, rfl⟩⟩
  · by_cases hloop : unicodeWidthC maxchar < 0x10000 ∨ nchars ≤ 16
    · have hfun : newUnicodeFromCodesWrite L p codes nchars maxchar m =
          writeUnitListAux (Ptr.unitPtr p
            (newUnicodeFromCodesPlan L maxchar).dataOffset
            (newUnicodeFromCodesPlan L maxchar).unitSize) 0
            (unicodeFromCodesValues m codes nchars (unicodeWidthC maxchar)) m := by
        simp [newUnicodeFromCodesWrite, hzero, hloop]
      have hvalsLen : (unicodeFromCodesValues m codes nchars
          (unicodeWidthC maxchar)).length = nchars := by
        simp [unicodeFromCodesValues]
      obtain ⟨m', hwrite, hwf', hother, hstor, hcontent⟩ :=
        unicodeWriteUnits_safe (L := L) (p := p) (m := m) (nchars := nchars)
          (dataOffset := (newUnicodeFromCodesPlan L maxchar).dataOffset)
          (unitSize := (newUnicodeFromCodesPlan L maxchar).unitSize)
          (values := unicodeFromCodesValues m codes nchars (unicodeWidthC maxchar))
          hwf hs hvalsLen
      refine ⟨m', ?_, hwf', hother, hstor, Or.inr ⟨hzero, Or.inl ⟨hloop, ?_⟩⟩⟩
      · rw [hfun, hwrite]
      · intro o ho b hb
        have hc := hcontent o ho b hb
        have hget : (unicodeFromCodesValues m codes nchars
            (unicodeWidthC maxchar)).getD o 0 =
            Nat.land (unicodeCodeWord m codes o)
              (unicodeFromCodesMask (unicodeWidthC maxchar)) := by
          exact range_map_getD nchars
            (fun j => Nat.land (unicodeCodeWord m codes j)
              (unicodeFromCodesMask (unicodeWidthC maxchar))) o ho
        rw [hget] at hc
        exact hc
    · have hgt : 0x10000 ≤ unicodeWidthC maxchar := by
        by_cases h : 0x10000 ≤ unicodeWidthC maxchar
        · exact h
        · exact absurd (Or.inl (by omega)) hloop
      have hbig : 16 < nchars := by
        by_cases h : 16 < nchars
        · exact h
        · exact absurd (Or.inr (by omega)) hloop
      have hunit : (newUnicodeFromCodesPlan L maxchar).unitSize = 4 := by
        have h1 : ¬ unicodeWidthC maxchar ≤ 0x7F := by omega
        have h2 : ¬ unicodeWidthC maxchar < 0x100 := by omega
        have h3 : ¬ unicodeWidthC maxchar < 0x10000 := by omega
        simp [newUnicodeFromCodesPlan, unicodeWidthUnitSize, h1, h2, h3]
      have hfun : newUnicodeFromCodesWrite L p codes nchars maxchar m =
          copyRange p { codes with width := 1 }
            (newUnicodeFromCodesPlan L maxchar).dataOffset 0 (nchars * 4) m := by
        simp [newUnicodeFromCodesWrite, hzero, hloop]
      have hdstAll : ∀ i, i < nchars * 4 →
          p.InBounds m ((newUnicodeFromCodesPlan L maxchar).dataOffset + i) := by
        intro i hi
        obtain ⟨c, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
        refine ⟨c, hc, hgen, ?_⟩
        rw [hoff, hwid, hext, hunit]
        omega
      have hsrcRead : ∀ i, i < nchars * 4 →
          ({ codes with width := 1 } : Ptr).Readable m (0 + i) := by
        intro i hi
        simpa using codesByte_readable hcodesW hread hi
      have hwSrc1 : ({ codes with width := 1 } : Ptr).width = 1 := rfl
      obtain ⟨m', hcopy, hwf', hother, hcontent, hmeta⟩ :=
        copyRange_content (dst := p) (src := ({ codes with width := 1 } : Ptr))
          (db := (newUnicodeFromCodesPlan L maxchar).dataOffset)
          (sb := 0) (n := nchars * 4) (m := m)
          (by simpa using hdist.symm)
          (by obtain ⟨c, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs; exact hwid)
          (by obtain ⟨c, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs; exact hmut)
          hwSrc1 hwf hsrcRead hdstAll
      have hstor : UnicodeStorageAt L m' p
          (newUnicodeFromCodesPlan L maxchar).dataOffset
          (newUnicodeFromCodesPlan L maxchar).unitSize nchars :=
        UnicodeStorageAt.of_meta (L := L) (m := m) (m' := m') (p := p) hs hmeta
      refine ⟨m', ?_, hwf', hother, hstor, Or.inr ⟨hzero, Or.inr ⟨hgt, hbig, ?_⟩⟩⟩
      · rw [hfun, hcopy]
      · intro i hi
        have hc := hcontent i hi
        obtain ⟨c, hcCell, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
        have hpidx : p.offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset + i =
            p.offset + ((newUnicodeFromCodesPlan L maxchar).dataOffset + i) * p.width := by
          rw [hwid]; omega
        rw [hpidx, hc]
        have hidx' : ({ codes with width := 1 } : Ptr).offset +
            (0 + i) * ({ codes with width := 1 } : Ptr).width =
            codes.offset + i := by simp
        rw [hidx']
        have hsrcByte : memByte m ({ codes with width := 1 } : Ptr) (codes.offset + i) =
            memByte m codes (codes.offset + i) := by
          unfold memByte
          rfl
        exact hsrcByte

/-- The clamped `maxchar` selection is at most the Unicode maximum. -/
theorem unicodeCallMaxchar_le (maxchar : Nat) :
    unicodeCallMaxchar maxchar ≤ 0x10FFFF := by
  unfold unicodeCallMaxchar unicodeWidthC
  by_cases hbig : maxchar > 0x10FFFF
  · simp [hbig]
  · by_cases hz : maxchar = 0
    · simp [hz]
    · have hle : maxchar ≤ 0x10FFFF := by omega
      simp [hbig, hz, hle]

/-- The clamped-kind selection agrees with `StrKind.ofMaxChar maxchar`. -/
theorem unicodeCallKind_eq (maxchar : Nat) :
    StrKind.ofMaxChar (unicodeCallMaxchar maxchar) = StrKind.ofMaxChar maxchar := by
  unfold unicodeCallMaxchar unicodeWidthC
  by_cases hbig : maxchar > 0x10FFFF
  · have hinner : (if maxchar > 0x10FFFF then (0x10FFFF : Nat) else maxchar) =
        0x10FFFF := by simp [hbig]
    rw [hinner, if_neg (by decide : (0x10FFFF : Nat) ≠ 0)]
    unfold StrKind.ofMaxChar
    have h1 : ¬ (0x10FFFF : Nat) ≤ 0x7F := by decide
    have h2 : ¬ (0x10FFFF : Nat) ≤ 0xFF := by decide
    have h3 : ¬ (0x10FFFF : Nat) ≤ 0xFFFF := by decide
    have h4 : ¬ maxchar ≤ 0x7F := by omega
    have h5 : ¬ maxchar ≤ 0xFF := by omega
    have h6 : ¬ maxchar ≤ 0xFFFF := by omega
    simp [h1, h2, h3, h4, h5, h6]
  · by_cases hz : maxchar = 0
    · subst hz
      simp [StrKind.ofMaxChar]
    · have hinner : (if maxchar > 0x10FFFF then (0x10FFFF : Nat) else maxchar) =
          maxchar := by simp [hbig]
      rw [hinner, if_neg hz]

/-- The FromCodes write plan matches the layout kind selected by the clamped
`PyUnicode_New` argument. -/
theorem fromCodesPlan_layout (L : PyUnicodeLayout) (maxchar : Nat) :
    (newUnicodeFromCodesPlan L maxchar).dataOffset =
        unicodeDataOffset L (StrKind.ofMaxChar (unicodeCallMaxchar maxchar)) ∧
      (newUnicodeFromCodesPlan L maxchar).unitSize =
        unicodeUnitSize (StrKind.ofMaxChar (unicodeCallMaxchar maxchar)) := by
  have h := newUnicodeFromCodes_plan_matches_layout (L := L) (maxchar := maxchar)
  rw [unicodeCallKind_eq maxchar]
  exact h

/-- Successful source-level denotation of `newUnicodeFromCodes`: either a
failed allocation leaves memory unchanged, or a fresh string is allocated with
code points equal to the masked source code words and filled by the source
write transition. -/
def NewUnicodeFromCodesDenotes (E : Env) (s t : Invocation) (codes : Ptr)
    (nchars maxchar : Nat) (m m' : Mem) (r : ApiResult)
    (res : Except Fail ObjId) : Prop :=
  (∃ out e, (unicodeNew E).postErr s
      [.num (nchars : Int), .num (unicodeCallMaxchar maxchar : Int)] r out e t ∧
      m' = m ∧ res = .error .pyError) ∨
  ∃ out o st,
    UnicodeNewSuccess E s t (nchars : Int) (unicodeCallMaxchar maxchar : Int)
      r out o st ∧
    st.codePoints = unicodeFromCodesValues m codes nchars (unicodeWidthC maxchar) ∧
    st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar) ∧
    m = unicodePostImage E.layout.unicode t o st.kind st.codePoints.length ∧
    st.codePoints.length = nchars ∧ maxchar ≤ 0xFFFFFFFF ∧
    codes.prov.id ≠ o ∧ codes.width = 4 ∧
    (∀ q, q < nchars → codes.Readable m q) ∧
    newUnicodeFromCodesWrite E.layout.unicode (unicodeAllocPtr o) codes
      nchars maxchar m = .ok m' ∧
    res = .ok o

/-- Source-level contract for `newUnicodeFromCodes`: a failed allocation raises
the exact `PyUnicode_New` error and writes nothing; a successful allocation
keeps multiplicity safety, preserves every other cell and the alloc extent, and
writes the branch-specific masked code-word bytes or raw UCS-4 code bytes. -/
theorem newUnicodeFromCodes_contract {S : Singletons} {E : Env}
    {s t : Invocation} {codes : Ptr} {nchars maxchar : Nat}
    {m m' : Mem} {r : ApiResult} {res : Except Fail ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hs : Invocation.MultiSafe S s)
    (hden : NewUnicodeFromCodesDenotes E s t codes nchars maxchar m m' r res) :
    Invocation.MultiSafe S t ∧
      ((res = .error .pyError ∧ m' = m ∧ r = .null ∧
          ∃ out e, (unicodeNew E).postErr s
            [.num (nchars : Int), .num (unicodeCallMaxchar maxchar : Int)]
            r out e t ∧ e = ⟨.memory, "PyUnicode_New", none, none⟩) ∨
       (∃ out o st,
          res = .ok o ∧ r = .newRef o ∧
          UnicodeNewSuccess E s t (nchars : Int)
            (unicodeCallMaxchar maxchar : Int) r out o st ∧
          st.codePoints =
            unicodeFromCodesValues m codes nchars (unicodeWidthC maxchar) ∧
          m'.WF ∧
          (∀ id : AllocId, id ≠ o → m'.cells id = m.cells id) ∧
          UnicodeStorageAt E.layout.unicode m' (unicodeAllocPtr o)
            (newUnicodeFromCodesPlan E.layout.unicode maxchar).dataOffset
            (newUnicodeFromCodesPlan E.layout.unicode maxchar).unitSize nchars ∧
          unicodeFromCodesContent E.layout.unicode m m' (unicodeAllocPtr o)
            codes nchars maxchar)) := by
  rcases hden with ⟨out, e, herr, hm', hres⟩ | ⟨out, o, st, hnew, hcps, hkind, hm,
    hlen, hmaxu32, hdist, hcodesW, hread, hwrite, hres⟩
  · obtain ⟨hr, -, he, ht⟩ := unicodeNew_postErr_shape herr
    have hmul : Invocation.MultiSafe S t := by
      have herr' : (unicodeNew E).postErr s
          [.num (nchars : Int), .num (unicodeCallMaxchar maxchar : Int)]
          r out ⟨.memory, "PyUnicode_New", none, none⟩ t := by
        rw [← he]
        exact herr
      exact (unicodeNewFailure_multiSafe hs herr').1
    refine ⟨hmul, Or.inl ⟨hres, hm', hr, out, e, herr, he⟩⟩
  · have hmaxInt : ((unicodeCallMaxchar maxchar : Int)).toNat ≤ 0x10FFFF := by
      have h := unicodeCallMaxchar_le maxchar
      simpa using h
    have hmul : Invocation.MultiSafe S t :=
      unicodeNewSuccess_multiSafe hs hnew hmaxInt
    have hstorage := unicodeNewSuccess_storage hnew
    have hplan := fromCodesPlan_layout E.layout.unicode maxchar
    have hstorage' : UnicodeStorageAt E.layout.unicode m (unicodeAllocPtr o)
        (newUnicodeFromCodesPlan E.layout.unicode maxchar).dataOffset
        (newUnicodeFromCodesPlan E.layout.unicode maxchar).unitSize nchars := by
      rw [hm]
      simpa [hkind, hlen, hplan.1, hplan.2] using hstorage
    have hdist' : codes.prov.id ≠ (unicodeAllocPtr o).prov.id := by
      simpa [unicodeAllocPtr] using hdist
    have hwf : m.WF := by
      rw [hm]
      exact unicodePostImage_WF E.layout.unicode t o st.kind st.codePoints.length
    obtain ⟨m'', hsafe, hwf', hother, hstor, hcontent⟩ :=
      newUnicodeFromCodesWrite_safe (L := E.layout.unicode)
        (p := unicodeAllocPtr o) (codes := codes) (m := m)
        (nchars := nchars) (maxchar := maxchar) hwf hstorage' hcodesW hdist' hread
    have hEq : m'' = m' := by
      have h1 : (Except.ok m'' : Except Fault Mem) = .ok m' := by
        rw [← hsafe, hwrite]
      injection h1
    subst hEq
    refine ⟨hmul, Or.inr ⟨out, o, st, hres, hnew.result, hnew, hcps, hwf', ?_, ?_, ?_⟩⟩
    · intro id hid
      have hid' : id ≠ (unicodeAllocPtr o).prov.id := by
        simpa [unicodeAllocPtr] using hid
      exact hother id hid'
    · simpa [unicodeAllocPtr] using hstor
    · simpa [unicodeAllocPtr] using hcontent

/-! ## `newUnicodeKnown` -/

/-- One source `utf8Step` iteration: start byte, decoded code point and the
consumed byte length. -/
structure Utf8StepRecord where
  start : Nat
  cp : Nat
  len : Nat
deriving Repr, DecidableEq

private theorem utf8SeqLenStepNat_pos (c : UInt8) :
    1 ≤ utf8SeqLenStepNat c := by
  unfold utf8SeqLenStepNat
  by_cases h1 : c < 0x80
  · simp [h1]
  · rw [if_neg h1]
    by_cases h2 : c < 0xE0
    · simp [h2]
    · rw [if_neg h2]
      by_cases h3 : c < 0xF0
      · simp [h3]
      · simp [h3]

private theorem utf8StepDenote_bounds (get : Nat → UInt8) (i len : Nat)
    (hi : i < len) :
    1 ≤ (utf8StepDenote get i len).2 ∧
      i + (utf8StepDenote get i len).2 ≤ len := by
  unfold utf8StepDenote
  by_cases hcross : i + utf8SeqLenStepNat (get i) > len
  · simp [hcross]
    omega
  · have hle : i + utf8SeqLenStepNat (get i) ≤ len := by omega
    simp [hcross, hle]
    exact utf8SeqLenStepNat_pos _

/-- The source `utf8Step` loop over bytes `i < len`, with fuel. -/
def utf8TraceFuel (get : Nat → UInt8) (i len : Nat) :
    Nat → List Utf8StepRecord × Nat
  | 0 => ([], i)
  | f + 1 =>
      if i < len then
        let s := utf8StepDenote get i len
        let rest := utf8TraceFuel get (i + s.2) len f
        ({ start := i, cp := s.1, len := s.2 } :: rest.1, rest.2)
      else ([], i)

/-- The complete `utf8Step` trace from `i` to `len`. -/
def utf8Steps (get : Nat → UInt8) (i len : Nat) : List Utf8StepRecord :=
  (utf8TraceFuel get i len (len - i + 1)).1

theorem utf8TraceFuel_spec (get : Nat → UInt8) (i len fuel : Nat)
    (hi : i ≤ len) (hf : len - i + 1 ≤ fuel) :
    (∀ r ∈ (utf8TraceFuel get i len fuel).1,
      r.start < len ∧ 1 ≤ r.len ∧ r.start + r.len ≤ len) ∧
      (utf8TraceFuel get i len fuel).2 = len := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
      by_cases hlt : i < len
      · have hb := utf8StepDenote_bounds get i len hlt
        have hf' : len - (i + (utf8StepDenote get i len).2) + 1 ≤ f := by
          omega
        have hrec := ih (i := i + (utf8StepDenote get i len).2)
          (by omega) hf'
        have hfun : utf8TraceFuel get i len (f + 1) =
            ({ start := i, cp := (utf8StepDenote get i len).1,
               len := (utf8StepDenote get i len).2 } ::
              (utf8TraceFuel get (i + (utf8StepDenote get i len).2) len f).1,
              (utf8TraceFuel get (i + (utf8StepDenote get i len).2) len f).2) := by
          simp [utf8TraceFuel, hlt]
        rw [hfun]
        refine ⟨?_, hrec.2⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hlt, hb.1, hb.2⟩
        · exact hrec.1 r hr
      · have hiEq : i = len := by omega
        have hfun : utf8TraceFuel get i len (f + 1) = ([], i) := by
          simp [utf8TraceFuel, hlt]
        rw [hfun]
        refine ⟨?_, by simpa using hiEq⟩
        simp

private theorem unicodeSourceSteps_props (m : Mem) (src : Ptr) (byte_len : Nat) :
    (∀ r ∈ utf8Steps (fun k => asciiSourceByte m src k) 0 byte_len,
      r.start < byte_len ∧ 1 ≤ r.len ∧ r.start + r.len ≤ byte_len) ∧
      (utf8TraceFuel (fun k => asciiSourceByte m src k) 0 byte_len
          (byte_len + 1)).2 = byte_len := by
  have h := utf8TraceFuel_spec (fun k => asciiSourceByte m src k) 0 byte_len
    (byte_len + 1) (by omega) (by omega)
  exact ⟨by simpa [utf8Steps] using h.1, by simpa [utf8Steps] using h.2⟩

/-- The source `utf8Step` traces over a source byte span. -/
def unicodeSourceSteps (m : Mem) (src : Ptr) (byte_len : Nat) :
    List Utf8StepRecord :=
  utf8Steps (fun k => asciiSourceByte m src k) 0 byte_len

/-- The unit mask applied by the `newUnicodeKnown` compact branches. -/
def unicodeKnownMask (width : Nat) : Nat :=
  if width < 0x100 then 0xFF
  else if width < 0x10000 then 0xFFFF
  else 0xFFFFFFFF

/-- The masked code-point values written by the compact loops. -/
def unicodeKnownValues (m : Mem) (src : Ptr) (byte_len width : Nat) : List Nat :=
  (unicodeSourceSteps m src byte_len).map
    (fun r => Nat.land r.cp (unicodeKnownMask width))

/-- The source `utf8Step` trace over a byte span is the fuel-driven trace
computed with the span length as fuel. -/
theorem unicodeSourceSteps_eq_utf8TraceFuel (m : Mem) (src : Ptr)
    (byte_len : Nat) :
    unicodeSourceSteps m src byte_len =
      (utf8TraceFuel (fun k => asciiSourceByte m src k) 0 byte_len
        (byte_len + 1)).1 := by
  unfold unicodeSourceSteps utf8Steps
  rw [Nat.sub_zero]

/-- The compact-width code-point content written by `newUnicodeKnown` is the
masked code-point trace of the source byte span. -/
theorem unicodeKnownValues_eq_trace (m : Mem) (src : Ptr) (byte_len width : Nat) :
    unicodeKnownValues m src byte_len width =
      ((utf8TraceFuel (fun k => asciiSourceByte m src k) 0 byte_len
        (byte_len + 1)).1).map
        (fun r => Nat.land r.cp (unicodeKnownMask width)) := by
  unfold unicodeKnownValues
  rw [unicodeSourceSteps_eq_utf8TraceFuel m src byte_len]

/-- Source `newUnicodeKnown` write transition after a successful allocation:
the ASCII-width branch delegates to `newAsciiString`; the compact branches
write one masked code point per `utf8Step` iteration. -/
def newUnicodeKnownWrite (L : PyUnicodeLayout) (p src : Ptr)
    (byte_len nchars maxchar : Nat) (m : Mem) : Except Fault Mem :=
  if unicodeWidthC maxchar ≤ 0x7F then
    newAsciiStringWrite L p src byte_len m
  else
    let width := unicodeWidthC maxchar
    let plan := newUnicodeKnownPlan L maxchar
    if nchars = 0 then .ok m
    else
      writeUnitListAux (Ptr.unitPtr p plan.dataOffset plan.unitSize) 0
        (unicodeKnownValues m src byte_len width) m

/-- The source `newUnicodeKnown` write transition preserves well-formedness and
storage; ASCII width delegates to `newAsciiString`, while the compact loops
write the masked `utf8Step` code points inside the allocated extent. -/
theorem newUnicodeKnownWrite_safe {L : PyUnicodeLayout} {p src : Ptr}
    {m : Mem} {byte_len nchars maxchar : Nat}
    (hL : L.Assumptions) (hwf : m.WF)
    (hs : UnicodeStorageAt L m p (newUnicodeKnownPlan L maxchar).dataOffset
      (newUnicodeKnownPlan L maxchar).unitSize
      (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars))
    (hsrcW : src.width = 1) (hdist : src.prov.id ≠ p.prov.id)
    (hread : ∀ k, k < byte_len → src.Readable m k)
    (hsteps : (unicodeSourceSteps m src byte_len).length = nchars) :
    ∃ m', newUnicodeKnownWrite L p src byte_len nchars maxchar m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      UnicodeStorageAt L m' p (newUnicodeKnownPlan L maxchar).dataOffset
        (newUnicodeKnownPlan L maxchar).unitSize
        (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars) ∧
      ((unicodeWidthC maxchar ≤ 0x7F ∧
          ∀ k, k < byte_len → ∀ b, b < 1 →
            memByte m' p (p.offset + L.asciiHeaderSize + k * 1 + b) =
              UInt8.ofNat (Nat.shiftRight
                ((asciiSourceByte m src k).toNat) (8 * b))) ∨
       (¬ unicodeWidthC maxchar ≤ 0x7F ∧
          (∀ r ∈ unicodeSourceSteps m src byte_len,
            r.start < byte_len ∧ 1 ≤ r.len ∧ r.start + r.len ≤ byte_len) ∧
          (∀ o, o < nchars → ∀ b,
            b < (newUnicodeKnownPlan L maxchar).unitSize →
            memByte m' p (p.offset +
                (newUnicodeKnownPlan L maxchar).dataOffset +
                o * (newUnicodeKnownPlan L maxchar).unitSize + b) =
              UInt8.ofNat (Nat.shiftRight
                ((unicodeKnownValues m src byte_len (unicodeWidthC maxchar)).getD o 0)
                (8 * b))))) := by
  by_cases hw : unicodeWidthC maxchar ≤ 0x7F
  · have hfun : newUnicodeKnownWrite L p src byte_len nchars maxchar m =
        newAsciiStringWrite L p src byte_len m := by
      simp [newUnicodeKnownWrite, hw]
    have hdata : (newUnicodeKnownPlan L maxchar).dataOffset = L.asciiHeaderSize := by
      unfold newUnicodeKnownPlan unicodeWidthDataOffset
      simp [hw]
    have hunit : (newUnicodeKnownPlan L maxchar).unitSize = 1 := by
      unfold newUnicodeKnownPlan unicodeWidthUnitSize
      simp [hw]
    have hsAscii : UnicodeStorageAt L m p L.asciiHeaderSize 1 byte_len := by
      have h := hs
      simp only [if_pos hw] at h
      simpa [hdata, hunit] using h
    obtain ⟨m', hwrite, hwf', hother, hstor, hcontent⟩ :=
      newAsciiStringWrite_safe hL hwf hsAscii hsrcW hdist hread
    have hstor' : UnicodeStorageAt L m' p
        (newUnicodeKnownPlan L maxchar).dataOffset
        (newUnicodeKnownPlan L maxchar).unitSize
        (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars) := by
      simpa [hdata, hunit, if_pos hw] using hstor
    refine ⟨m', ?_, hwf', hother, hstor', Or.inl ⟨hw, ?_⟩⟩
    · rw [hfun, hwrite]
    · intro k hk b hb
      have hc := hcontent k hk b hb
      rw [memByte_unitPtr] at hc
      exact hc
  · by_cases hzero : nchars = 0
    · have hfun : newUnicodeKnownWrite L p src byte_len nchars maxchar m = .ok m := by
        simp [newUnicodeKnownWrite, hw, hzero]
      have hstor' : UnicodeStorageAt L m p
          (newUnicodeKnownPlan L maxchar).dataOffset
          (newUnicodeKnownPlan L maxchar).unitSize
          (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars) := hs
      have hbounds := (unicodeSourceSteps_props m src byte_len).1
      refine ⟨m, hfun, hwf, fun _ _ => rfl, hstor', Or.inr ⟨hw, hbounds, ?_⟩⟩
      intro o ho; omega
    · have hs' : UnicodeStorageAt L m p
          (newUnicodeKnownPlan L maxchar).dataOffset
          (newUnicodeKnownPlan L maxchar).unitSize nchars := by
        simpa [if_neg hw] using hs
      have hvalsLen : (unicodeKnownValues m src byte_len
          (unicodeWidthC maxchar)).length = nchars := by
        simp [unicodeKnownValues, hsteps]
      obtain ⟨m', hwrite, hwf', hother, hstor, hcontent⟩ :=
        unicodeWriteUnits_safe (L := L) (p := p) (m := m) (nchars := nchars)
          (dataOffset := (newUnicodeKnownPlan L maxchar).dataOffset)
          (unitSize := (newUnicodeKnownPlan L maxchar).unitSize)
          (values := unicodeKnownValues m src byte_len (unicodeWidthC maxchar))
          hwf hs' hvalsLen
      have hfun : newUnicodeKnownWrite L p src byte_len nchars maxchar m =
          writeUnitListAux (Ptr.unitPtr p
            (newUnicodeKnownPlan L maxchar).dataOffset
            (newUnicodeKnownPlan L maxchar).unitSize) 0
            (unicodeKnownValues m src byte_len (unicodeWidthC maxchar)) m := by
        simp [newUnicodeKnownWrite, hw, hzero]
      have hstor' : UnicodeStorageAt L m' p
          (newUnicodeKnownPlan L maxchar).dataOffset
          (newUnicodeKnownPlan L maxchar).unitSize
          (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars) := by
        simpa [if_neg hw] using hstor
      have hbounds := (unicodeSourceSteps_props m src byte_len).1
      refine ⟨m', ?_, hwf', hother, hstor', Or.inr ⟨hw, hbounds, ?_⟩⟩
      · rw [hfun, hwrite]
      · intro o ho b hb
        have hc := hcontent o ho b hb
        exact hc

/-- The result shape asserted by the `newAsciiString` right-hand side. -/
def AsciiStringResultSpec (E : Env) (s t : Invocation) (len : Nat)
    (src : Ptr) (m m' : Mem) (r : ApiResult) (res : Except Fail ObjId) : Prop :=
  (res = .error .pyError ∧ m' = m ∧ r = .null ∧
      ∃ out e, (unicodeNew E).postErr s [.num (len : Int), .num (0x7F : Int)]
        r out e t ∧ e = ⟨.memory, "PyUnicode_New", none, none⟩) ∨
    (∃ out o st,
      res = .ok o ∧ r = .newRef o ∧
      UnicodeNewSuccess E s t (len : Int) (0x7F : Int) r out o st ∧
      st.codePoints =
        (List.range len).map (fun k => (asciiSourceByte m src k).toNat) ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ o → m'.cells id = m.cells id) ∧
      UnicodeStorageAt E.layout.unicode m' (unicodeAllocPtr o)
        E.layout.unicode.asciiHeaderSize 1 len ∧
      (∀ k, k < len → ∀ b, b < 1 →
        memByte m' (Ptr.unitPtr (unicodeAllocPtr o)
              E.layout.unicode.asciiHeaderSize 1)
            ((unicodeAllocPtr o).offset + E.layout.unicode.asciiHeaderSize +
              k * 1 + b) =
          UInt8.ofNat (Nat.shiftRight
            ((asciiSourceByte m src k).toNat) (8 * b))))

theorem newAsciiString_contract_spec {S : Singletons} {E : Env}
    {s t : Invocation} {len : Nat} {src : Ptr} {m m' : Mem}
    {r : ApiResult} {res : Except Fail ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hs : Invocation.MultiSafe S s)
    (hden : NewAsciiStringDenotes E s t len src m m' r res) :
    Invocation.MultiSafe S t ∧
      AsciiStringResultSpec E s t len src m m' r res :=
  newAsciiString_contract hL hs hden

/-- The `StrKind` selected by the clamped `unicodeWidth` helper. -/
theorem unicodeWidthKind_eq (maxchar : Nat) :
    StrKind.ofMaxChar (unicodeWidthC maxchar) = StrKind.ofMaxChar maxchar := by
  unfold unicodeWidthC
  by_cases hbig : maxchar > 0x10FFFF
  · rw [if_pos hbig]
    unfold StrKind.ofMaxChar
    have h1 : ¬ (0x10FFFF : Nat) ≤ 0x7F := by decide
    have h2 : ¬ (0x10FFFF : Nat) ≤ 0xFF := by decide
    have h3 : ¬ (0x10FFFF : Nat) ≤ 0xFFFF := by decide
    have h4 : ¬ maxchar ≤ 0x7F := by omega
    have h5 : ¬ maxchar ≤ 0xFF := by omega
    have h6 : ¬ maxchar ≤ 0xFFFF := by omega
    simp [h1, h2, h3, h4, h5, h6]
  · rw [if_neg hbig]

/-- The Known write plan matches the layout kind selected by the clamped
`unicodeWidth` argument. -/
theorem knownPlan_layout (L : PyUnicodeLayout) (maxchar : Nat) :
    (newUnicodeKnownPlan L maxchar).dataOffset =
        unicodeDataOffset L (StrKind.ofMaxChar (unicodeWidthC maxchar)) ∧
      (newUnicodeKnownPlan L maxchar).unitSize =
        unicodeUnitSize (StrKind.ofMaxChar (unicodeWidthC maxchar)) := by
  have h := newUnicodeKnown_plan_matches_layout (L := L) (maxchar := maxchar)
  rw [unicodeWidthKind_eq maxchar]
  exact h

/-- Successful source-level denotation of `newUnicodeKnown`. -/
def NewUnicodeKnownDenotes (E : Env) (s t : Invocation)
    (byte_len nchars maxchar : Nat) (src : Ptr) (m m' : Mem)
    (r : ApiResult) (res : Except Fail ObjId) : Prop :=
  (unicodeWidthC maxchar ≤ 0x7F ∧
      NewAsciiStringDenotes E s t byte_len src m m' r res) ∨
  (¬ unicodeWidthC maxchar ≤ 0x7F ∧
    ((∃ out e, (unicodeNew E).postErr s
        [.num (nchars : Int), .num (unicodeWidthC maxchar : Int)] r out e t ∧
        m' = m ∧ res = .error .pyError) ∨
     ∃ out o st,
        UnicodeNewSuccess E s t (nchars : Int) (unicodeWidthC maxchar : Int)
          r out o st ∧
        st.codePoints =
          unicodeKnownValues m src byte_len (unicodeWidthC maxchar) ∧
        st.kind = StrKind.ofMaxChar (unicodeWidthC maxchar) ∧
        m = unicodePostImage E.layout.unicode t o st.kind st.codePoints.length ∧
        st.codePoints.length = nchars ∧
        src.prov.id ≠ o ∧ src.width = 1 ∧
        (∀ k, k < byte_len → src.Readable m k) ∧
        (∀ rec ∈ unicodeSourceSteps m src byte_len,
          rec.cp ≤ unicodeWidthC maxchar) ∧
        (unicodeSourceSteps m src byte_len).length = nchars ∧
        newUnicodeKnownWrite E.layout.unicode (unicodeAllocPtr o) src
          byte_len nchars maxchar m = .ok m' ∧
        res = .ok o))

/-- The compact-branch result shape of `newUnicodeKnown`. -/
def CompactUnicodeKnownResultSpec (E : Env) (s t : Invocation)
    (byte_len nchars maxchar : Nat) (src : Ptr) (m m' : Mem)
    (r : ApiResult) (res : Except Fail ObjId) : Prop :=
  (res = .error .pyError ∧ m' = m ∧ r = .null ∧
      ∃ out e, (unicodeNew E).postErr s
        [.num (nchars : Int), .num (unicodeWidthC maxchar : Int)] r out e t ∧
        e = ⟨.memory, "PyUnicode_New", none, none⟩) ∨
    (∃ out o st,
      res = .ok o ∧ r = .newRef o ∧
      UnicodeNewSuccess E s t (nchars : Int) (unicodeWidthC maxchar : Int)
        r out o st ∧
      st.codePoints =
        unicodeKnownValues m src byte_len (unicodeWidthC maxchar) ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ o → m'.cells id = m.cells id) ∧
      UnicodeStorageAt E.layout.unicode m' (unicodeAllocPtr o)
        (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset
        (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize nchars ∧
      (∀ rec ∈ unicodeSourceSteps m src byte_len,
        rec.start < byte_len ∧ 1 ≤ rec.len ∧ rec.start + rec.len ≤ byte_len) ∧
      (∀ o', o' < nchars → ∀ b,
        b < (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize →
        memByte m' (unicodeAllocPtr o) ((unicodeAllocPtr o).offset +
            (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset +
            o' * (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize + b) =
          UInt8.ofNat (Nat.shiftRight
            ((unicodeKnownValues m src byte_len
              (unicodeWidthC maxchar)).getD o' 0) (8 * b))))

/-- Source-level contract for `newUnicodeKnown`: the ASCII-width branch is
exactly the `newAsciiString` contract; the compact branches preserve
multiplicity safety, storage and every other cell, and write the masked
`utf8Step` code points inside the allocated compact string. -/
theorem newUnicodeKnown_contract {S : Singletons} {E : Env}
    {s t : Invocation} {byte_len nchars maxchar : Nat} {src : Ptr}
    {m m' : Mem} {r : ApiResult} {res : Except Fail ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hs : Invocation.MultiSafe S s)
    (hden : NewUnicodeKnownDenotes E s t byte_len nchars maxchar src m m' r res) :
    Invocation.MultiSafe S t ∧
      ((unicodeWidthC maxchar ≤ 0x7F ∧
          AsciiStringResultSpec E s t byte_len src m m' r res) ∨
       (¬ unicodeWidthC maxchar ≤ 0x7F ∧
          CompactUnicodeKnownResultSpec E s t byte_len nchars maxchar src m m' r res)) := by
  rcases hden with ⟨hw, hdenAscii⟩ | ⟨hnw, hdenCompact⟩
  · obtain ⟨hmul, hspec⟩ := newAsciiString_contract_spec hL hs hdenAscii
    exact ⟨hmul, Or.inl ⟨hw, hspec⟩⟩
  · rcases hdenCompact with ⟨out, e, herr, hm', hres⟩ |
      ⟨out, o, st, hnew, hcps, hkind, hm, hlen, hdist, hsrcW, hread,
        hcpBound, hsteps, hwrite, hres⟩
    · obtain ⟨hr, -, he, ht⟩ := unicodeNew_postErr_shape herr
      have hmul : Invocation.MultiSafe S t := by
        have herr' : (unicodeNew E).postErr s
            [.num (nchars : Int), .num (unicodeWidthC maxchar : Int)]
            r out ⟨.memory, "PyUnicode_New", none, none⟩ t := by
          rw [← he]
          exact herr
        exact (unicodeNewFailure_multiSafe hs herr').1
      refine ⟨hmul, Or.inr ⟨hnw, Or.inl ⟨hres, hm', hr, out, e, herr, he⟩⟩⟩
    · have hmaxInt : ((unicodeWidthC maxchar : Int)).toNat ≤ 0x10FFFF := by
        have h := unicodeWidthC_le_max maxchar
        simpa using h
      have hmul : Invocation.MultiSafe S t :=
        unicodeNewSuccess_multiSafe hs hnew hmaxInt
      have hstorage := unicodeNewSuccess_storage hnew
      have hplan := knownPlan_layout E.layout.unicode maxchar
      have hstorage' : UnicodeStorageAt E.layout.unicode m (unicodeAllocPtr o)
          (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset
          (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize nchars := by
        rw [hm]
        simpa [hkind, hlen, hplan.1, hplan.2] using hstorage
      have hstorageIf : UnicodeStorageAt E.layout.unicode m (unicodeAllocPtr o)
          (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset
          (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize
          (if unicodeWidthC maxchar ≤ 0x7F then byte_len else nchars) := by
        simpa [if_neg hnw] using hstorage'
      have hdist' : src.prov.id ≠ (unicodeAllocPtr o).prov.id := by
        simpa [unicodeAllocPtr] using hdist
      have hwf : m.WF := by
        rw [hm]
        exact unicodePostImage_WF E.layout.unicode t o st.kind st.codePoints.length
      obtain ⟨m'', hsafe, hwf', hother, hstor, hcontent⟩ :=
        newUnicodeKnownWrite_safe (L := E.layout.unicode)
          (p := unicodeAllocPtr o) (src := src) (m := m)
          (byte_len := byte_len) (nchars := nchars) (maxchar := maxchar)
          hL hwf hstorageIf hsrcW hdist' hread hsteps
      have hEq : m'' = m' := by
        have h1 : (Except.ok m'' : Except Fault Mem) = .ok m' := by
          rw [← hsafe, hwrite]
        injection h1
      subst m''
      have hcompactContent :
          (∀ rec ∈ unicodeSourceSteps m src byte_len,
            rec.start < byte_len ∧ 1 ≤ rec.len ∧ rec.start + rec.len ≤ byte_len) ∧
          (∀ o', o' < nchars → ∀ b,
            b < (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize →
            memByte m' (unicodeAllocPtr o) ((unicodeAllocPtr o).offset +
                (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset +
                o' * (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize + b) =
              UInt8.ofNat (Nat.shiftRight
                ((unicodeKnownValues m src byte_len
                  (unicodeWidthC maxchar)).getD o' 0) (8 * b))) := by
        rcases hcontent with ⟨hle, _⟩ | ⟨_, hbounds, hcont⟩
        · exact absurd hle hnw
        · exact ⟨hbounds, hcont⟩
      have hstorIf : UnicodeStorageAt E.layout.unicode m' (unicodeAllocPtr o)
          (newUnicodeKnownPlan E.layout.unicode maxchar).dataOffset
          (newUnicodeKnownPlan E.layout.unicode maxchar).unitSize nchars := by
        simpa [if_neg hnw] using hstor
      refine ⟨hmul, Or.inr ⟨hnw, Or.inr ⟨out, o, st, hres, hnew.result, hnew,
        hcps, hwf', ?_, hstorIf, hcompactContent.1, hcompactContent.2⟩⟩⟩
      intro id hid
      have hid' : id ≠ (unicodeAllocPtr o).prov.id := by
        simpa [unicodeAllocPtr] using hid
      exact hother id hid'

/-! ## Non-vacuity witnesses and axiom census -/

private theorem unicodePinnedMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem unicodePinnedLayout :
    pinnedEnv.layout.unicode.Assumptions := by decide

private def unicodeWitnessSrcPtr : Ptr :=
  { prov := { id := 4, gen := 0 }, offset := 0, width := 1,
    isConst := true, borrowed := false }

private theorem unicodeNew_ascii_empty_post :
    (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (0x7F : Int)]
      (.newRef 9) [] (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
  unfold unicodeNew
  dsimp only
  refine ⟨9, [], by decide, ?_, rfl, rfl, ?_⟩
  · intro c hc; cases hc
  · rfl

theorem witness_newAsciiString_empty :
    NewAsciiStringDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 0
        unicodeWitnessSrcPtr
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (.newRef 9) (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) ∧
      (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0).WF := by
  let st : PyStr := ⟨.ascii, []⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let m : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .ascii 0
  have hnew : UnicodeNewSuccess pinnedEnv sampleInvocation t 0 0x7F
      (.newRef 9) [] 9 st :=
    { postOk := unicodeNew_ascii_empty_post
      result := rfl
      freshHeap := by decide
      state := rfl
      sizeEq := by decide
      kindEq := by decide
      bound := by intro c hc; cases hc }
  have hwrite : newAsciiStringWrite pinnedEnv.layout.unicode (unicodeAllocPtr 9)
      unicodeWitnessSrcPtr 0 m = .ok m := by
    simp [newAsciiStringWrite]
  have hden : NewAsciiStringDenotes pinnedEnv sampleInvocation t 0
      unicodeWitnessSrcPtr m m (.newRef 9) (.ok 9) := by
    right
    refine ⟨[], 9, st, hnew, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, hwrite, rfl⟩
    · intro k hk; omega
    · decide
    · intro k hk; omega
  have hc := newAsciiString_contract (S := sampleSingletons) (E := pinnedEnv)
    unicodePinnedLayout unicodePinnedMultiSafe hden
  refine ⟨hden, hc.1, ?_⟩
  exact unicodePostImage_WF pinnedEnv.layout.unicode t 9 .ascii 0

private def unicodeCodesPtr : Ptr :=
  { prov := { id := 4, gen := 0 }, offset := 0, width := 4,
    isConst := true, borrowed := false }

private theorem unicodeNew_codes_empty_post :
    (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (unicodeCallMaxchar 0 : Int)]
      (.newRef 9) [] (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
  have h := unicodeNew_ascii_empty_post
  simpa [unicodeCallMaxchar, unicodeWidthC] using h

theorem witness_newUnicodeFromCodes_empty :
    NewUnicodeFromCodesDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩))
        unicodeCodesPtr 0 0
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (.newRef 9) (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) ∧
      (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0).WF := by
  let st : PyStr := ⟨.ascii, []⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let m : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .ascii 0
  have hnew : UnicodeNewSuccess pinnedEnv sampleInvocation t 0
      (unicodeCallMaxchar 0 : Int) (.newRef 9) [] 9 st :=
    { postOk := unicodeNew_codes_empty_post
      result := rfl
      freshHeap := by decide
      state := rfl
      sizeEq := by decide
      kindEq := by decide
      bound := by intro c hc; cases hc }
  have hwrite : newUnicodeFromCodesWrite pinnedEnv.layout.unicode
      (unicodeAllocPtr 9) unicodeCodesPtr 0 0 m = .ok m := by
    simp [newUnicodeFromCodesWrite]
  have hkind : st.kind = StrKind.ofMaxChar (unicodeCallMaxchar 0) := by decide
  have hden : NewUnicodeFromCodesDenotes pinnedEnv sampleInvocation t
      unicodeCodesPtr 0 0 m m (.newRef 9) (.ok 9) := by
    right
    refine ⟨[], 9, st, hnew, ?_, hkind, rfl, rfl, ?_, ?_, rfl, ?_, hwrite, rfl⟩
    · decide
    · decide
    · decide
    · intro q hq; omega
  have hc := newUnicodeFromCodes_contract (S := sampleSingletons) (E := pinnedEnv)
    unicodePinnedLayout unicodePinnedMultiSafe hden
  refine ⟨hden, hc.1, ?_⟩
  exact unicodePostImage_WF pinnedEnv.layout.unicode t 9 .ascii 0

private theorem unicodeNew_known_ascii_empty_post :
    (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (0x7F : Int)]
      (.newRef 9) [] (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) :=
  unicodeNew_ascii_empty_post

theorem witness_newUnicodeKnown_ascii_empty :
    NewUnicodeKnownDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 0 0 0
        unicodeWitnessSrcPtr
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) 9 .ascii 0)
        (.newRef 9) (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
  let st : PyStr := ⟨.ascii, []⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let m : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .ascii 0
  have hnew : UnicodeNewSuccess pinnedEnv sampleInvocation t 0 0x7F
      (.newRef 9) [] 9 st :=
    { postOk := unicodeNew_known_ascii_empty_post
      result := rfl
      freshHeap := by decide
      state := rfl
      sizeEq := by decide
      kindEq := by decide
      bound := by intro c hc; cases hc }
  have hwrite : newAsciiStringWrite pinnedEnv.layout.unicode (unicodeAllocPtr 9)
      unicodeWitnessSrcPtr 0 m = .ok m := by
    simp [newAsciiStringWrite]
  have hascii : NewAsciiStringDenotes pinnedEnv sampleInvocation t 0
      unicodeWitnessSrcPtr m m (.newRef 9) (.ok 9) := by
    right
    refine ⟨[], 9, st, hnew, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, hwrite, rfl⟩
    · intro k hk; omega
    · decide
    · intro k hk; omega
  have hden : NewUnicodeKnownDenotes pinnedEnv sampleInvocation t 0 0 0
      unicodeWitnessSrcPtr m m (.newRef 9) (.ok 9) := by
    refine Or.inl ⟨?_, hascii⟩
    decide
  have hc := newUnicodeKnown_contract (S := sampleSingletons) (E := pinnedEnv)
    unicodePinnedLayout unicodePinnedMultiSafe hden
  exact ⟨hden, hc.1⟩

theorem witness_newUnicodeKnown_compact_empty :
    NewUnicodeKnownDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str ⟨.latin1, []⟩)) 0 0 0x80
        unicodeWitnessSrcPtr
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.latin1, []⟩)) 9 .latin1 0)
        (unicodePostImage pinnedEnv.layout.unicode
          (sampleInvocation.alloc 9 (.str ⟨.latin1, []⟩)) 9 .latin1 0)
        (.newRef 9) (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str ⟨.latin1, []⟩)) := by
  let st : PyStr := ⟨.latin1, []⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let m : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .latin1 0
  have hw : unicodeWidthC 0x80 = 0x80 := by decide
  have hpost : (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (unicodeWidthC 0x80 : Int)]
      (.newRef 9) [] t := by
    unfold unicodeNew
    dsimp only
    refine ⟨9, [], by decide, ?_, rfl, rfl, ?_⟩
    · intro c hc; cases hc
    · simp [t, st, hw, StrKind.ofMaxChar]
  have hnew : UnicodeNewSuccess pinnedEnv sampleInvocation t 0
      (unicodeWidthC 0x80 : Int) (.newRef 9) [] 9 st :=
    { postOk := hpost
      result := rfl
      freshHeap := by decide
      state := rfl
      sizeEq := by decide
      kindEq := by simp [st, hw, StrKind.ofMaxChar]
      bound := by intro c hc; cases hc }
  have hsteps : (unicodeSourceSteps m unicodeWitnessSrcPtr 0).length = 0 := by
    simp [unicodeSourceSteps, utf8Steps, utf8TraceFuel]
  have hwrite : newUnicodeKnownWrite pinnedEnv.layout.unicode (unicodeAllocPtr 9)
      unicodeWitnessSrcPtr 0 0 0x80 m = .ok m := by
    have hnw : ¬ unicodeWidthC 0x80 ≤ 0x7F := by decide
    simp [newUnicodeKnownWrite, hnw]
  have hcp : st.codePoints =
      unicodeKnownValues m unicodeWitnessSrcPtr 0 (unicodeWidthC 0x80) := by
    simp [st, unicodeKnownValues, unicodeSourceSteps, utf8Steps, utf8TraceFuel]
  have hkind : st.kind = StrKind.ofMaxChar (unicodeWidthC 0x80) := by
    simp [st, hw, StrKind.ofMaxChar]
  have hden : NewUnicodeKnownDenotes pinnedEnv sampleInvocation t 0 0 0x80
      unicodeWitnessSrcPtr m m (.newRef 9) (.ok 9) := by
    refine Or.inr ⟨?_, Or.inr ⟨[], 9, st, hnew, hcp, hkind, rfl, rfl, ?_, rfl,
      ?_, ?_, hsteps, hwrite, rfl⟩⟩
    · decide
    · decide
    · intro k hk; omega
    · intro rec hrec
      have hnil : unicodeSourceSteps m unicodeWitnessSrcPtr 0 = [] := by
        simp [unicodeSourceSteps, utf8Steps, utf8TraceFuel]
      rw [hnil] at hrec
      cases hrec
  have hc := newUnicodeKnown_contract (S := sampleSingletons) (E := pinnedEnv)
    unicodePinnedLayout unicodePinnedMultiSafe hden
  exact ⟨hden, hc.1⟩

#print axioms memByte
#print axioms Ptr.unitPtr
#print axioms unicodeAllocPtr
#print axioms unicodeAllocExtent
#print axioms writeUnitListAux
#print axioms writeUnitListAux_spec
#print axioms copyRange_content
#print axioms Mem.setUnicodeStorage
#print axioms unicodePostImage
#print axioms unicodePostImage_WF
#print axioms unicodePostImage_storage
#print axioms UnicodeNewSuccess
#print axioms unicodeNewSuccess_of_post
#print axioms unicodeNewSuccess_storage
#print axioms unicodeNewSuccess_multiSafe
#print axioms unicodeNewFailure_multiSafe
#print axioms asciiSourceByte
#print axioms asciiSourceValues
#print axioms newAsciiStringWrite
#print axioms newAsciiStringWrite_safe
#print axioms NewAsciiStringDenotes
#print axioms newAsciiString_contract
#print axioms AsciiStringResultSpec
#print axioms newAsciiString_contract_spec
#print axioms unicodeCallMaxchar
#print axioms unicodeFromCodesMask
#print axioms unicodeCodeWord
#print axioms unicodeFromCodesValues
#print axioms newUnicodeFromCodesWrite
#print axioms unicodeFromCodesContent
#print axioms newUnicodeFromCodesWrite_safe
#print axioms unicodeCallMaxchar_le
#print axioms unicodeCallKind_eq
#print axioms fromCodesPlan_layout
#print axioms NewUnicodeFromCodesDenotes
#print axioms newUnicodeFromCodes_contract
#print axioms Utf8StepRecord
#print axioms unicodeSourceSteps
#print axioms unicodeKnownMask
#print axioms unicodeKnownValues
#print axioms newUnicodeKnownWrite
#print axioms newUnicodeKnownWrite_safe
#print axioms unicodeWidthKind_eq
#print axioms knownPlan_layout
#print axioms NewUnicodeKnownDenotes
#print axioms CompactUnicodeKnownResultSpec
#print axioms newUnicodeKnown_contract
#print axioms witness_newAsciiString_empty
#print axioms witness_newUnicodeFromCodes_empty
#print axioms witness_newUnicodeKnown_ascii_empty
#print axioms witness_newUnicodeKnown_compact_empty

end Zjson.MemoryBridge
