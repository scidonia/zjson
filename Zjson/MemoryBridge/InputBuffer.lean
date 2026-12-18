/-
The source-level input-buffer boundary for `loads` over the M1 memory model.

The shipped `zigolean_json_ext.zig` `docView` borrows one argument as a byte
span: `str` through `PyUnicode_AsUTF8AndSize`, `bytes` through
`PyBytes_AsStringAndSize`, `bytearray` through `PyByteArray_AsString` and
`PyByteArray_Size`, and a `memoryview` through `PyObject_GetBuffer`.  Only the
last branch acquires a buffer token, which `DocView.deinit` releases through
`PyBuffer_Release`; the `defer` in `fusedLoads` runs on every return.  A
zero-length input is given the static `empty_document` byte so the parser ABI
never receives a null pointer, while a negative length from an API call is
refused (and, on the buffer branch, releases the acquired view first).  The
branch order is the source order: Unicode, bytes, bytearray, memoryview, then
the input-type refusal.

The model below states the boundary contract (`InputOps.Admissible`) and proves
that an admitted boundary together with a parser that frames every existing
cell yields a well-formed final memory in which the caller's input cell and the
static empty cell have their original cells, every borrowed view is released,
and no cell is freed.  The model is a source-level contract, not a compiler
semantics; the CPython interpreter's actual behavior remains the explicit X4
assumption, and the Zig compiler remains X3.
-/
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source vocabulary -/

/-- The input kinds `docView` dispatches over, in source branch order. -/
inductive InputKind where
  | unicode
  | bytes
  | byteArray
  | memoryView
  | other
deriving DecidableEq, Repr

/-- A borrowed byte span: pointer and byte length. -/
structure Span where
  ptr : Ptr
  len : Nat
deriving DecidableEq, Repr

/-- The source `DocView`: the parser's span and, only on the buffer branch, the
token that must be released.  The token is the borrowed input object pointer;
its provenance names the input cell. -/
structure DocView where
  span : Span
  buffer : Option Ptr
deriving DecidableEq, Repr

/-- Why `docView` returned null.  These are the source refusal paths. -/
inductive DocFail where
  | unsupported
  | unicodeApi
  | bytesApi
  | byteArrayApi
  | bufferApi
  | bufferNotContiguous
  | unicodeNegativeLen
  | byteArrayNegativeLen
  | negativeBufferLen
  | releaseFailed
deriving DecidableEq, Repr

/-- The buffer-protocol failure classes the source separates. -/
inductive BufferFault where
  | nonContiguous
  | other
deriving DecidableEq, Repr

/-- A successful buffer acquisition: the raw data pointer, signed length, and
the post-acquisition memory (the input object's borrow count increased by one). -/
structure BufferAcquire where
  ptr : Ptr
  len : Int
  after : Mem

/-- The result of the source `docView` branch. -/
inductive DocResult where
  | ok (view : DocView) (mem : Mem)
  | fail (why : DocFail) (mem : Mem)

/-! ## Boundary operations and their source contracts -/

/-- The CPython entry points the input boundary calls, as total or partial
oracles over the M1 memory.  Each field corresponds to one source call:
`kind` is the ordered subtype dispatch, the three span readers are the
borrowed-pointer calls, and `getBuffer`/`releaseBuffer` are the buffer
protocol pair. -/
structure InputOps where
  kind : Ptr → InputKind
  unicodeUtf8 : Mem → Ptr → Option (Ptr × Int)
  bytesAsStringAndSize : Mem → Ptr → Option (Ptr × Int)
  byteArrayAsStringAndSize : Mem → Ptr → Option (Ptr × Int)
  getBuffer : Mem → Ptr → Except BufferFault BufferAcquire
  releaseBuffer : Mem → Ptr → Option Mem

/-- Increase or decrease a cell's borrow count by one. -/
def addBorrow (c : Cell) : Cell := { c with borrows := c.borrows + 1 }

def subBorrow (c : Cell) : Cell := { c with borrows := c.borrows - 1 }

theorem subBorrow_addBorrow (c : Cell) : subBorrow (addBorrow c) = c := by
  cases c
  simp [addBorrow, subBorrow]

/-- A returned pointer has the caller's provenance and reads every byte of the
span: offset zero, width one, const, and each byte initialized in bounds. -/
def SpanGood (m : Mem) (origin p : Ptr) (len : Nat) : Prop :=
  p.prov = origin.prov ∧ p.offset = 0 ∧ p.width = 1 ∧ p.isConst = true ∧
    ∀ i, i < len → p.Readable m i

/-- A readable byte span whose provenance is not necessarily the input
object's.  A buffer-protocol exporter can return bytes from a different
allocation than the `memoryview` object; the token that must be released is
still the input object. -/
def SpanReadable (m : Mem) (p : Ptr) (len : Nat) : Prop :=
  p.width = 1 ∧ p.isConst = true ∧
    ∀ i, i < len → p.Readable m i

theorem SpanGood.readable {m : Mem} {origin p : Ptr} {len : Nat}
    (h : SpanGood m origin p len) : SpanReadable m p len :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The source-level contract of the input boundary.  The span readers do not
change memory.  A successful `PyObject_GetBuffer` borrows the input cell and
returns a readable span; a failed one changes nothing (the `Except` error
carries no memory).  `PyBuffer_Release` discharges one borrow of the named
cell and is available whenever a borrow exists. -/
def InputOps.Admissible (ops : InputOps) : Prop :=
  (∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .unicode → ops.unicodeUtf8 m o = some (p, len) →
        0 ≤ len → SpanGood m o p len.toNat) ∧
  (∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .bytes → ops.bytesAsStringAndSize m o = some (p, len) →
        0 ≤ len ∧ SpanGood m o p len.toNat) ∧
  (∀ (m : Mem) (o p : Ptr) (len : Int),
      ops.kind o = .byteArray → ops.byteArrayAsStringAndSize m o = some (p, len) →
        0 ≤ len → SpanGood m o p len.toNat) ∧
  (∀ (m : Mem) (o : Ptr) (acq : BufferAcquire),
      ops.kind o = .memoryView → ops.getBuffer m o = .ok acq →
        0 ≤ acq.len → SpanReadable acq.after acq.ptr acq.len.toNat) ∧
  (∀ (m : Mem) (o : Ptr) (acq : BufferAcquire),
      ops.kind o = .memoryView → ops.getBuffer m o = .ok acq →
        ∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen ∧
          acq.after = m.setCell o.prov.id (addBorrow c)) ∧
  (∀ (m : Mem) (tok : Ptr) (m' : Mem),
      ops.releaseBuffer m tok = some m' →
        ∃ c : Cell, m.cells tok.prov.id = some c ∧ c.gen = tok.prov.gen ∧
          c.borrows ≠ 0 ∧
          m' = m.setCell tok.prov.id (subBorrow c)) ∧
  (∀ (m : Mem) (tok : Ptr) (c : Cell),
      m.cells tok.prov.id = some c → c.gen = tok.prov.gen → c.borrows ≠ 0 →
        ∃ m' : Mem, ops.releaseBuffer m tok = some m')

/-! ## Source `docView`, `deinit`, and the full boundary call -/

/-- The source `docView` branch order.  Negative lengths from the Unicode,
bytearray and buffer calls take the source refusal paths; the bytes call's
length is constrained non-negative by the contract.  A zero-length successful
input is represented by the static empty-document pointer. -/
def docView (ops : InputOps) (empty : Ptr) (m : Mem) (o : Ptr) : DocResult :=
  match ops.kind o with
  | .unicode =>
      match ops.unicodeUtf8 m o with
      | none => .fail .unicodeApi m
      | some (p, len) =>
          if len < 0 then
            .fail .unicodeNegativeLen m
          else
            .ok { span := { ptr := if len = 0 then empty else p,
                            len := len.toNat }, buffer := none } m
  | .bytes =>
      match ops.bytesAsStringAndSize m o with
      | none => .fail .bytesApi m
      | some (p, len) =>
          .ok { span := { ptr := if len = 0 then empty else p,
                          len := len.toNat }, buffer := none } m
  | .byteArray =>
      match ops.byteArrayAsStringAndSize m o with
      | none => .fail .byteArrayApi m
      | some (p, len) =>
          if len < 0 then
            .fail .byteArrayNegativeLen m
          else
            .ok { span := { ptr := if len = 0 then empty else p,
                            len := len.toNat }, buffer := none } m
  | .memoryView =>
      match ops.getBuffer m o with
      | .error .nonContiguous => .fail .bufferNotContiguous m
      | .error .other => .fail .bufferApi m
      | .ok acq =>
          if acq.len < 0 then
            match ops.releaseBuffer acq.after o with
            | some m' => .fail .negativeBufferLen m'
            | none => .fail .releaseFailed acq.after
          else
            .ok { span := { ptr := if acq.len = 0 then empty else acq.ptr,
                            len := acq.len.toNat }, buffer := some o } acq.after
  | .other => .fail .unsupported m

/-- The source `defer view.deinit()`: release the buffer token when the input
came through the buffer protocol; otherwise memory is unchanged. -/
def docViewDeinit (ops : InputOps) (view : DocView) (m : Mem) : Option Mem :=
  match view.buffer with
  | none => some m
  | some tok => ops.releaseBuffer m tok

/-- The result bit of one parser call. -/
inductive ParseResult where
  | accepted
  | refused
deriving DecidableEq, Repr

/-- The parser's frame contract: it may add cells for new Python objects, but
it leaves every cell that existed before the call exactly as it was (including
the input cell, the static empty cell, and all borrow counts). -/
def ParserAdmissible (run : Mem → Span → ParseResult × Mem) : Prop :=
  ∀ (m : Mem) (span : Span) (res : ParseResult) (m' : Mem),
    m.WF → (∀ i, i < span.len → span.ptr.Readable m i) →
      run m span = (res, m') →
        m'.WF ∧ ∀ (id : AllocId) (c : Cell), m.cells id = some c → m'.cells id = some c

/-- The full `fusedLoads` boundary: `docView`, the parser call under the
deferred `view.deinit()`, and the release on every path.  `none` means the
release call itself failed, which the contract proves unreachable on an
acquired view. -/
def fusedBoundary (ops : InputOps) (run : Mem → Span → ParseResult × Mem)
    (empty : Ptr) (m : Mem) (o : Ptr) : Option (ParseResult × Mem × Option DocView) :=
  match docView ops empty m o with
  | .fail _ m' => some (.refused, m', none)
  | .ok view m1 =>
      let (res, m2) := run m1 view.span
      match docViewDeinit ops view m2 with
      | some m3 => some (res, m3, some view)
      | none => none

/-! ## State vocabulary -/

/-- A caller input cell: a live unborrowed const pointer at offset zero, width
one. -/
def InputLive (m : Mem) (o : Ptr) : Prop :=
  o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true ∧ o.borrowed = false ∧
    ∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen

/-- The static `empty_document` cell: a one-byte zeroed initialized const
store owned by the runtime, never freed by a Zig `free`. -/
def StaticEmpty (m : Mem) (empty : Ptr) : Prop :=
  empty.offset = 0 ∧ empty.width = 1 ∧ empty.isConst = true ∧ empty.borrowed = false ∧
    ∃ c : Cell, m.cells empty.prov.id = some c ∧ c.gen = empty.prov.gen ∧
      1 ≤ c.extent ∧ c.owner ≠ .zig ∧ c.init 0 = true

/-- A successful view either names the static empty byte with length zero, or
is a readable span of positive length.  A plain borrowed input view must keep
the input object's provenance; a buffer-protocol view may name the exporter's
allocation, whose borrow is released through the separate input token. -/
def ViewGood (m : Mem) (o empty : Ptr) (view : DocView) : Prop :=
  (view.span.len = 0 ∧ view.span.ptr = empty) ∨
    (0 < view.span.len ∧
      (view.span.ptr.offset = 0 ∨ view.buffer ≠ none) ∧
      view.span.ptr.width = 1 ∧ view.span.ptr.isConst = true ∧
      (∀ i, i < view.span.len → view.span.ptr.Readable m i) ∧
      (view.buffer = none → view.span.ptr.prov = o.prov))

theorem ViewGood.of_spanGood {m : Mem} {o empty p : Ptr} {len : Nat}
    (hpos : 0 < len) (hspan : SpanGood m o p len) :
    ViewGood m o empty { span := { ptr := p, len := len }, buffer := none } := by
  right
  exact ⟨hpos, Or.inl hspan.2.1, hspan.2.2.1, hspan.2.2.2.1, hspan.2.2.2.2,
    fun _ => hspan.1⟩

theorem ViewGood.of_spanReadable {m : Mem} {o empty p : Ptr} {len : Nat} {tok : Ptr}
    (hpos : 0 < len) (hspan : SpanReadable m p len) :
    ViewGood m o empty { span := { ptr := p, len := len }, buffer := some tok } := by
  right
  exact ⟨hpos, Or.inr (by simp), hspan.1, hspan.2.1, hspan.2.2,
    by intro h; simp at h⟩

/-! ## M1 helper lemmas -/

namespace M1Aux

theorem setCell_self_of_cells {m : Mem} {id : AllocId} {c : Cell}
    (h : m.cells id = some c) : m.setCell id c = m := by
  cases m with
  | mk cells gens nextId freeList =>
    have hcells : (fun j => if j = id then some c else cells j) = cells := by
      funext j
      by_cases hj : j = id
      · rw [if_pos hj, hj]
        exact h.symm
      · rw [if_neg hj]
    simp only [Mem.setCell]
    rw [hcells]

theorem setCell_setCell_same (m : Mem) (id : AllocId) (c₁ c₂ : Cell) :
    (m.setCell id c₁).setCell id c₂ = m.setCell id c₂ := by
  cases m with
  | mk cells gens nextId freeList =>
    simp only [Mem.setCell]
    congr 1
    funext j
    by_cases hj : j = id <;> simp [hj]

theorem setCell_congr_cells {m : Mem} {id : AllocId} {c₁ c₂ : Cell}
    (h : c₁ = c₂) : m.setCell id c₁ = m.setCell id c₂ := by
  rw [h]

theorem setCell_same_cells {m : Mem} {id : AllocId} {c₁ c₂ : Cell} (h : c₁ = c₂) :
    (m.setCell id c₁).cells = (m.setCell id c₂).cells := by
  rw [h]

theorem borrow_then_unborrow {m m1 m2 : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hb : m.borrow? p = .ok m1) (hu : m1.unborrow? p = .ok m2) :
    m2 = m := by
  have hm1 : m1 = m.setCell p.prov.id (addBorrow c) :=
    ((Mem.borrow?_eq_ok_iff hl).mp hb).2
  have hcell1 : m1.cells p.prov.id = some (addBorrow c) := by
    rw [hm1]; simp [Mem.setCell]
  have hshape := Mem.unborrow?_ok_shape hu
  obtain ⟨c2, hc2, hgen2, hbr2, hm2⟩ := hshape
  rw [hcell1] at hc2
  have hc2eq : c2 = addBorrow c := (Option.some.inj hc2).symm
  subst hc2eq
  rw [hm2, hm1]
  rw [setCell_setCell_same]
  show m.setCell p.prov.id (subBorrow (addBorrow c)) = m
  rw [subBorrow_addBorrow]
  exact setCell_self_of_cells hl

/-- Reachability preserved by changing only a cell's borrow count. -/
theorem readable_setCell_borrows {m : Mem} {id : AllocId} {c c' : Cell}
    {p : Ptr} {i : Nat}
    (hc : m.cells id = some c) (hgen : c'.gen = c.gen) (hext : c'.extent = c.extent)
    (hinit : ∀ k, k < c.extent → c'.init k = c.init k)
    (hread : p.Readable m i) :
    p.Readable (m.setCell id c') i := by
  obtain ⟨cp, hcp, hgenp, hbnd, hi⟩ := hread
  by_cases hpq : p.prov.id = id
  · have hcp_eq : cp = c := by
      rw [hpq] at hcp
      rw [hc] at hcp
      exact (Option.some.inj hcp).symm
    subst hcp_eq
    refine ⟨c', ?_, ?_, ?_, ?_⟩
    · simp [Mem.setCell, hpq]
    · rw [hgen]; exact hgenp
    · rw [hext]; exact hbnd
    · intro k hk
      rw [hinit _ (by
        show p.offset + i * p.width + k < cp.extent
        omega)]
      exact hi k hk
  · refine ⟨cp, ?_, hgenp, hbnd, hi⟩
    simp [Mem.setCell, hpq, hcp]

end M1Aux

/-! ## Generic boundary lemmas -/

theorem docView_fail_preserves_input {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m m' : Mem} {why : DocFail}
    (hemptyPre : StaticEmpty m empty) (hinputPre : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .fail why m') :
    m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty := by
  unfold docView at hres
  rcases hops with ⟨hUni, hByt, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
  cases hk : ops.kind o with
  | unicode =>
      simp only [hk] at hres
      cases hg : ops.unicodeUtf8 m o with
      | none =>
          rw [hg] at hres
          simp at hres
          obtain ⟨_, hm⟩ := hres
          rw [hm.symm] at *
          exact ⟨rfl, hinputPre, hemptyPre⟩
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          dsimp only at hres
          by_cases hneg : len < 0
          · rw [if_pos hneg] at hres
            simp at hres
            obtain ⟨_, hm⟩ := hres
            rw [hm.symm] at *
            exact ⟨rfl, hinputPre, hemptyPre⟩
          · rw [if_neg hneg] at hres
            simp at hres
  | bytes =>
      simp only [hk] at hres
      cases hg : ops.bytesAsStringAndSize m o with
      | none =>
          rw [hg] at hres
          simp at hres
          obtain ⟨_, hm⟩ := hres
          rw [hm.symm] at *
          exact ⟨rfl, hinputPre, hemptyPre⟩
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          dsimp only at hres
          simp at hres
  | byteArray =>
      simp only [hk] at hres
      cases hg : ops.byteArrayAsStringAndSize m o with
      | none =>
          rw [hg] at hres
          simp at hres
          obtain ⟨_, hm⟩ := hres
          rw [hm.symm] at *
          exact ⟨rfl, hinputPre, hemptyPre⟩
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          simp only at hres
          by_cases hneg : len < 0
          · rw [if_pos hneg] at hres
            simp at hres
            obtain ⟨_, hm⟩ := hres
            rw [hm.symm] at *
            exact ⟨rfl, hinputPre, hemptyPre⟩
          · rw [if_neg hneg] at hres
            simp at hres
  | memoryView =>
      simp only [hk] at hres
      cases hg : ops.getBuffer m o with
      | error f =>
          rw [hg] at hres
          cases f
          · simp at hres
            obtain ⟨_, hm⟩ := hres
            rw [hm.symm] at *
            exact ⟨rfl, hinputPre, hemptyPre⟩
          · simp at hres
            obtain ⟨_, hm⟩ := hres
            rw [hm.symm] at *
            exact ⟨rfl, hinputPre, hemptyPre⟩
      | ok acq =>
          rw [hg] at hres
          simp only at hres
          by_cases hneg : acq.len < 0
          · rw [if_pos hneg] at hres
            cases hr : ops.releaseBuffer acq.after o with
            | none =>
                obtain ⟨c, hc, hgen, hmem⟩ := hBufAfter m o acq hk hg
                have hcell : acq.after.cells o.prov.id = some (addBorrow c) := by
                  rw [hmem]; simp [Mem.setCell]
                obtain ⟨mrel, hrel⟩ :=
                  hRelEx acq.after o (addBorrow c) hcell hgen (by simp [addBorrow])
                rw [hrel] at hr
                cases hr
            | some mrel =>
                rw [hr] at hres
                simp at hres
                obtain ⟨_, hm⟩ := hres
                obtain ⟨c0, hc0, hgen0⟩ := hinputPre.2.2.2.2
                obtain ⟨cacq, hcacq, hgenacq, hmemacq⟩ :=
                  hBufAfter m o acq hk hg
                have hcacq' : cacq = c0 := by
                  rw [hc0] at hcacq
                  exact (Option.some.inj hcacq).symm
                have hacq : acq.after = m.setCell o.prov.id (addBorrow c0) := by
                  rw [hcacq'] at hmemacq
                  exact hmemacq
                obtain ⟨crel, hcrel, hgenrel, hbrrel, hmrel⟩ :=
                  hRelShape acq.after o mrel hr
                rw [hacq] at hcrel
                have hcrel_eq : crel = addBorrow c0 := by
                  have htmp : (m.setCell o.prov.id (addBorrow c0)).cells o.prov.id =
                      some (addBorrow c0) := by
                    simp [Mem.setCell]
                  rw [htmp] at hcrel
                  exact (Option.some.inj hcrel).symm
                subst hcrel_eq
                have hmrel_m : mrel = m := by
                  rw [hmrel, hacq]
                  rw [M1Aux.setCell_setCell_same]
                  show m.setCell o.prov.id (subBorrow (addBorrow c0)) = m
                  rw [subBorrow_addBorrow]
                  exact M1Aux.setCell_self_of_cells hc0
                have hm' : m' = mrel := hm.symm
                rw [hm'] at *
                rw [hmrel_m] at *
                exact ⟨rfl, hinputPre, hemptyPre⟩
          · rw [if_neg hneg] at hres
            simp at hres
  | other =>
      simp only [hk] at hres
      simp at hres
      obtain ⟨_, hm⟩ := hres
      rw [hm.symm] at *
      exact ⟨rfl, hinputPre, hemptyPre⟩

theorem docView_success_view {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m : Mem} {view : DocView} {m' : Mem}
    (hwf : m.WF) (hemptyPre : StaticEmpty m empty) (hinputPre : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .ok view m') :
    m'.WF ∧ InputLive m' o ∧ StaticEmpty m' empty ∧ ViewGood m' o empty view ∧
      (view.buffer = none → m' = m) ∧
      (∀ tok, view.buffer = some tok →
        ∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen ∧
          m' = m.setCell o.prov.id (addBorrow c) ∧
          tok = o) := by
  unfold docView at hres
  rcases hops with ⟨hUni, hByt, hBA, hBufSpan, hBufAfter, hRelShape, hRelEx⟩
  have hinCopy := hinputPre
  have hempCopy := hemptyPre
  obtain ⟨hinOff, hinWid, hinConst, hinBor, c0, hc0, hgen0⟩ := hinCopy
  obtain ⟨hempOff, hempWid, hempConst, hempBor, ce, hce, hgenE, hempExt,
    hempOwn, hempInit⟩ := hempCopy
  cases hk : ops.kind o with
  | unicode =>
      simp only [hk] at hres
      cases hg : ops.unicodeUtf8 m o with
      | none =>
          rw [hg] at hres
          simp at hres
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          dsimp only at hres
          by_cases hneg : len < 0
          · rw [if_pos hneg] at hres
            simp at hres
          · rw [if_neg hneg] at hres
            injection hres with hv hm
            have hview : view =
                { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                  buffer := none } := hv.symm
            have hmem' : m' = m := hm.symm
            rw [hview, hmem']
            have hspan := hUni m o p len hk hg (by omega)
            have hvgood : ViewGood m o empty
                { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                  buffer := none } := by
              by_cases hz : len = 0
              · left
                refine ⟨by simp [hz], by simp [hz]⟩
              · have hvg : ViewGood m o empty
                    { span := { ptr := p, len := len.toNat }, buffer := none } :=
                  ViewGood.of_spanGood (by omega) hspan
                simpa [hz] using hvg
            refine ⟨hwf, hinputPre, hemptyPre, ?_, (fun _ => rfl), ?_⟩
            · simpa using hvgood
            · intro tok h; simp at h
  | bytes =>
      simp only [hk] at hres
      cases hg : ops.bytesAsStringAndSize m o with
      | none =>
          rw [hg] at hres
          simp at hres
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          dsimp only at hres
          injection hres with hv hm
          have hview : view =
              { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                buffer := none } := hv.symm
          have hmem' : m' = m := hm.symm
          rw [hview, hmem']
          obtain ⟨hnonneg, hspan⟩ := hByt m o p len hk hg
          have hvgood : ViewGood m o empty
              { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                buffer := none } := by
            by_cases hz : len = 0
            · left
              refine ⟨by simp [hz], by simp [hz]⟩
            · have hvg : ViewGood m o empty
                  { span := { ptr := p, len := len.toNat }, buffer := none } :=
                ViewGood.of_spanGood (by omega) hspan
              simpa [hz] using hvg
          refine ⟨hwf, hinputPre, hemptyPre, ?_, (fun _ => rfl), ?_⟩
          · simpa using hvgood
          · intro tok h; simp at h
  | byteArray =>
      simp only [hk] at hres
      cases hg : ops.byteArrayAsStringAndSize m o with
      | none =>
          rw [hg] at hres
          simp at hres
      | some pl =>
          obtain ⟨p, len⟩ := pl
          rw [hg] at hres
          dsimp only at hres
          by_cases hneg : len < 0
          · rw [if_pos hneg] at hres
            simp at hres
          · rw [if_neg hneg] at hres
            injection hres with hv hm
            have hview : view =
                { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                  buffer := none } := hv.symm
            have hmem' : m' = m := hm.symm
            rw [hview, hmem']
            have hspan := hBA m o p len hk hg (by omega)
            have hvgood : ViewGood m o empty
                { span := { ptr := if len = 0 then empty else p, len := len.toNat },
                  buffer := none } := by
              by_cases hz : len = 0
              · left
                refine ⟨by simp [hz], by simp [hz]⟩
              · have hvg : ViewGood m o empty
                    { span := { ptr := p, len := len.toNat }, buffer := none } :=
                  ViewGood.of_spanGood (by omega) hspan
                simpa [hz] using hvg
            refine ⟨hwf, hinputPre, hemptyPre, ?_, (fun _ => rfl), ?_⟩
            · simpa using hvgood
            · intro tok h; simp at h
  | memoryView =>
      simp only [hk] at hres
      cases hg : ops.getBuffer m o with
      | error f =>
          rw [hg] at hres
          cases f <;> simp at hres
      | ok acq =>
          rw [hg] at hres
          simp only at hres
          by_cases hneg : acq.len < 0
          · rw [if_pos hneg] at hres
            cases hr : ops.releaseBuffer acq.after o with
            | none => rw [hr] at hres; simp at hres
            | some mrel => rw [hr] at hres; simp at hres
          · rw [if_neg hneg] at hres
            injection hres with hv hm
            have hview : view =
                { span := { ptr := if acq.len = 0 then empty else acq.ptr,
                            len := acq.len.toNat },
                  buffer := some o } := hv.symm
            have hmem' : m' = acq.after := hm.symm
            rw [hview, hmem']
            obtain ⟨c, hc, hgen, hmem⟩ := hBufAfter m o acq hk hg
            have hspan := hBufSpan m o acq hk hg (by omega)
            have hc' : c = c0 := by
              rw [hc0] at hc
              exact (Option.some.inj hc).symm
            rw [hc'] at hmem
            have hmwf : acq.after.WF := by
              rw [hmem]
              exact Mem.setCell_wf hwf hc0 rfl
            have hspan' : SpanReadable acq.after acq.ptr acq.len.toNat := hspan
            have hvgood : ViewGood acq.after o empty
                { span := { ptr := if acq.len = 0 then empty else acq.ptr,
                            len := acq.len.toNat },
                  buffer := some o } := by
              by_cases hz : acq.len = 0
              · left
                refine ⟨by simp [hz], by simp [hz]⟩
              · have hvg : ViewGood acq.after o empty
                    { span := { ptr := acq.ptr, len := acq.len.toNat }, buffer := some o } :=
                  ViewGood.of_spanReadable (o := o) (empty := empty) (tok := o)
                    (by omega) hspan'
                simpa [hz] using hvg
            refine ⟨hmwf, ?_, ?_, ?_, ?_, ?_⟩
            · refine ⟨hinOff, hinWid, hinConst, hinBor, addBorrow c0, ?_, hgen0⟩
              rw [hmem]
              simp [Mem.setCell]
            · refine ⟨hempOff, hempWid, hempConst, hempBor, ce, ?_, hgenE,
                hempExt, hempOwn, hempInit⟩
              rw [hmem]
              show (if empty.prov.id = o.prov.id then
                  some (addBorrow c0) else m.cells empty.prov.id) = some ce
              rw [if_neg (Ne.symm hdist)]
              exact hce
            · simpa using hvgood
            · intro hnone; simp at hnone
            · intro tok htok
              simp at htok
              subst htok
              exact ⟨c0, hc0, hgen0, hmem, rfl⟩
  | other =>
      simp only [hk] at hres
      simp at hres

/-- The headline source-level boundary obligation: the full `fusedLoads`
boundary preserves well-formedness, leaves the input and static empty cells
exactly as they were (every borrowed view is released), and runs the deferred
release on every path. -/
theorem fusedBoundary_preserves {ops : InputOps} (hops : ops.Admissible)
    {run : Mem → Span → ParseResult × Mem} (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        m'.cells empty.prov.id = some c) ∧
      (view = none → m' = m) := by
  cases hdoc : docView ops empty m o with
  | fail why m1 =>
      have hfail := docView_fail_preserves_input hops hempty hinput hdist hdoc
      obtain ⟨hm1, hin1, hem1⟩ := hfail
      have hout : fusedBoundary ops run empty m o = some (.refused, m1, none) := by
        simp [fusedBoundary, hdoc]
      refine ⟨.refused, m1, none, hout, ?_, ?_, ?_, ?_⟩
      · rw [hm1]; exact hwf
      · intro c hc; rw [hm1]; exact hc
      · intro c hc; rw [hm1]; exact hc
      · intro _; exact hm1
  | ok view m1 =>
      have hok := docView_success_view hops hwf hempty hinput hdist hdoc
      obtain ⟨hwf1, hin1, hem1, hvgood, hbufnone, hbufsome⟩ := hok
      have hspanread : ∀ i, i < view.span.len → view.span.ptr.Readable m1 i := by
        intro i hi
        cases hvgood with
        | inl hzero => rw [hzero.1] at hi; exact absurd hi (Nat.not_lt_zero _)
        | inr hpos => exact hpos.2.2.2.2.1 i hi
      cases hrunres : run m1 view.span with
      | mk res m2 =>
        have hparse := hrun m1 view.span res m2 hwf1 hspanread hrunres
        obtain ⟨hwf2, hpres2⟩ := hparse
        cases hbuf : view.buffer with
        | none =>
            have hm1eq : m1 = m := hbufnone hbuf
            have hde : docViewDeinit ops view m2 = some m2 := by
              simp [docViewDeinit, hbuf]
            have hout : fusedBoundary ops run empty m o =
                some (res, m2, some view) := by
              simp [fusedBoundary, hdoc, hrunres, hde]
            refine ⟨res, m2, some view, hout, hwf2, ?_, ?_, ?_⟩
            · intro c hc
              have hc1 : m1.cells o.prov.id = some c := by
                rw [hm1eq]; exact hc
              exact hpres2 o.prov.id c hc1
            · intro c hc
              have hc1 : m1.cells empty.prov.id = some c := by
                rw [hm1eq]; exact hc
              exact hpres2 empty.prov.id c hc1
            · intro h; cases h
        | some tok =>
            have htok := hbufsome tok hbuf
            obtain ⟨c0, hc0, hgen0, hm1set, htok_eq⟩ := htok
            let c1 : Cell := addBorrow c0
            have hcell1 : m1.cells o.prov.id = some c1 := by
              rw [hm1set]
              show (m.setCell o.prov.id (addBorrow c0)).cells o.prov.id = some (addBorrow c0)
              simp [Mem.setCell]
            have hcell2 := hpres2 o.prov.id c1 hcell1
            have hrelEx := hops.2.2.2.2.2.2 m2 o c1 hcell2 hgen0
              (by show (addBorrow c0).borrows ≠ 0; simp [addBorrow])
            obtain ⟨m3, hrel3⟩ := hrelEx
            have hrelEq : ops.releaseBuffer m2 o = some m3 := hrel3
            have hde : docViewDeinit ops view m2 = some m3 := by
              simp [docViewDeinit, hbuf, htok_eq, hrelEq]
            have hout : fusedBoundary ops run empty m o =
                some (res, m3, some view) := by
              simp [fusedBoundary, hdoc, hrunres, hde]
            have hrelshape := hops.2.2.2.2.2.1 m2 o m3 hrelEq
            obtain ⟨cr, hcr, hgenr, hbrr, hm3⟩ := hrelshape
            rw [hcell2] at hcr
            have hcr_eq : cr = c1 := (Option.some.inj hcr).symm
            subst hcr_eq
            have hcell3 : m3.cells o.prov.id = some c0 := by
              rw [hm3]
              show (m2.setCell o.prov.id (subBorrow c1)).cells o.prov.id = some c0
              simp [Mem.setCell, c1, subBorrow_addBorrow]
            refine ⟨res, m3, some view, hout, ?_, ?_, ?_, ?_⟩
            · -- WF after unborrow
              rw [hm3]
              exact Mem.setCell_wf hwf2 hcell2 rfl
            · intro c hc
              rw [hc0] at hc
              have hceq : c0 = c := by exact Option.some.inj hc
              rw [← hceq]
              exact hcell3
            · intro c hc
              have hc1 : m1.cells empty.prov.id = some c := by
                have hEq : m1.cells empty.prov.id = m.cells empty.prov.id := by
                  rw [hm1set]
                  show (if empty.prov.id = o.prov.id then some _ else m.cells empty.prov.id) =
                    m.cells empty.prov.id
                  rw [if_neg (Ne.symm hdist)]
                rw [hEq]; exact hc
              have hcellEmpty2 := hpres2 empty.prov.id c hc1
              rw [hm3]
              show (if empty.prov.id = o.prov.id then some (subBorrow c1) else m2.cells empty.prov.id) = some c
              rw [if_neg (Ne.symm hdist)]
              exact hcellEmpty2
            · intro h; cases h

/-- The source `deinit` releases a buffered view exactly once and leaves a
buffered-free view untouched.  This is the direct source-level corollary of
`fusedBoundary_preserves` on the acquired-buffer branch. -/
theorem docView_buffer_release_restores {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m : Mem} {view : DocView} {m1 : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .ok view m1)
    (htok : ∃ tok, view.buffer = some tok) :
    ∃ m2, docViewDeinit ops view m1 = some m2 ∧
      m2.WF ∧ ∀ c : Cell, m.cells o.prov.id = some c → m2.cells o.prov.id = some c := by
  have hok := docView_success_view hops hwf hempty hinput hdist hres
  obtain ⟨hwf1, hin1, hem1, hvgood, hbufnone, hbufsome⟩ := hok
  obtain ⟨tok, hbuf⟩ := htok
  obtain ⟨c0, hc0, hgen0, hm1set, htok_eq⟩ := hbufsome tok hbuf
  let c1 : Cell := addBorrow c0
  have hcell1 : m1.cells o.prov.id = some c1 := by
    rw [hm1set]
    show (m.setCell o.prov.id (addBorrow c0)).cells o.prov.id = some (addBorrow c0)
    simp [Mem.setCell]
  obtain ⟨m2, hrel⟩ := hops.2.2.2.2.2.2 m1 o c1 hcell1 hgen0
    (by show (addBorrow c0).borrows ≠ 0; simp [addBorrow])
  have hde : docViewDeinit ops view m1 = some m2 := by
    simp [docViewDeinit, hbuf, htok_eq, hrel]
  have hrelshape := hops.2.2.2.2.2.1 m1 o m2 hrel
  obtain ⟨cr, hcr, hgenr, hbrr, hm2⟩ := hrelshape
  rw [hcell1] at hcr
  have hcr_eq : cr = c1 := (Option.some.inj hcr).symm
  subst hcr_eq
  have hcell2 : m2.cells o.prov.id = some c0 := by
    rw [hm2]
    show (m1.setCell o.prov.id (subBorrow c1)).cells o.prov.id = some c0
    simp [Mem.setCell, c1, subBorrow_addBorrow]
  refine ⟨m2, hde, ?_, ?_⟩
  · rw [hm2]
    rw [show subBorrow c1 = subBorrow (addBorrow c0) from rfl, subBorrow_addBorrow]
    exact Mem.setCell_wf hwf1 hcell1 rfl
  · intro c hc
    rw [hc0] at hc
    have hceq : c0 = c := Option.some.inj hc
    rw [← hceq]
    exact hcell2

/-! ## Concrete witness for the boundary contract -/

/-- Finite check that every byte of `[base, base + len)` is initialized. -/
def allInitB (c : Cell) (base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => c.init base && allInitB c (base + 1) n

theorem allInitB_sound {c : Cell} {base n : Nat} (h : allInitB c base n = true) :
    ∀ k, k < n → c.init (base + k) = true := by
  induction n generalizing base with
  | zero => intro k hk; omega
  | succ n ih =>
      simp only [allInitB] at h
      have h1 : c.init base = true := by
        cases hc : c.init base <;> simp [hc] at h ⊢
      have h2 : allInitB c (base + 1) n = true := by
        cases hc : c.init base <;> simp [hc] at h
        exact h
      intro k hk
      cases k with
      | zero => simpa using h1
      | succ k =>
          have hk' : k < n := by omega
          have := ih h2 k hk'
          have hbase : base + 1 + k = base + (k + 1) := by omega
          rw [hbase] at this
          simpa using this

/-- A concrete span reader: returns the caller's pointer and its extent when
the pointer is const width one at offset zero and every byte of the cell is
initialized. -/
def sampleSpanRead (m : Mem) (o : Ptr) : Option (Ptr × Int) :=
  if o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true then
    match m.cells o.prov.id with
    | some c =>
        if c.gen = o.prov.gen ∧ allInitB c 0 c.extent = true then
          some (o, (c.extent : Int))
        else none
    | none => none
  else none

theorem sampleSpanRead_contract {m : Mem} {o p : Ptr} {len : Int}
    (h : sampleSpanRead m o = some (p, len)) :
    0 ≤ len ∧ p = o ∧ SpanGood m o p len.toNat := by
  unfold sampleSpanRead at h
  split at h
  · rename_i hprop
    cases hc : m.cells o.prov.id with
    | none => simp [hc] at h
    | some c =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hp, hlen⟩ := h
          subst hp
          subst hlen
          have hlenEq : ((c.extent : Int).toNat) = c.extent := by omega
          have hoff : o.offset = 0 := hprop.1
          have hwid : o.width = 1 := hprop.2.1
          have hconst : o.isConst = true := hprop.2.2
          refine ⟨by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rfl
          · exact hoff
          · exact hwid
          · exact hconst
          · intro i hi
            refine ⟨c, hc, ?_, ?_, ?_⟩
            · rw [hcond.1]
            · rw [hlenEq] at hi
              show o.offset + i * o.width + o.width ≤ c.extent
              rw [hoff, hwid]
              omega
            · intro k hk
              have hk0 : k = 0 := by omega
              subst hk0
              show c.init (o.offset + i * o.width + 0) = true
              have hbase : o.offset + i * o.width + 0 = i := by
                rw [hoff, hwid]; omega
              rw [hbase]
              simpa using allInitB_sound hcond.2 i (by rw [← hlenEq]; exact hi)
        · simp at h
  · simp at h

/-- Concrete buffer acquisition: borrow the input cell by one and return its
span when the cell is initialized and the pointer shape matches. -/
def sampleGetBuffer (m : Mem) (o : Ptr) : Except BufferFault BufferAcquire :=
  if o.offset = 0 ∧ o.width = 1 ∧ o.isConst = true then
    match m.cells o.prov.id with
    | some c =>
        if c.gen = o.prov.gen ∧ allInitB c 0 c.extent = true then
          .ok ⟨o, (c.extent : Int), m.setCell o.prov.id (addBorrow c)⟩
        else .error .other
    | none => .error .other
  else .error .other

/-- Concrete buffer release: discharge one borrow on the token's cell. -/
def sampleReleaseBuffer (m : Mem) (tok : Ptr) : Option Mem :=
  match m.cells tok.prov.id with
  | some c =>
      if c.gen = tok.prov.gen ∧ c.borrows ≠ 0 then
        some (m.setCell tok.prov.id (subBorrow c))
      else none
  | none => none

/-- The concrete boundary for a chosen input kind. -/
def sampleOps (kind : InputKind) : InputOps :=
  { kind := fun _ => kind
    unicodeUtf8 := sampleSpanRead
    bytesAsStringAndSize := sampleSpanRead
    byteArrayAsStringAndSize := sampleSpanRead
    getBuffer := sampleGetBuffer
    releaseBuffer := sampleReleaseBuffer }

theorem sampleGetBuffer_contract {m : Mem} {o : Ptr} {acq : BufferAcquire}
    (h : sampleGetBuffer m o = .ok acq) :
    ∃ c : Cell, m.cells o.prov.id = some c ∧ c.gen = o.prov.gen ∧
      acq.after = m.setCell o.prov.id (addBorrow c) := by
  unfold sampleGetBuffer at h
  split at h
  · rename_i hprop
    cases hc : m.cells o.prov.id with
    | none => simp [hc] at h
    | some c =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          have hacq : acq = ⟨o, (c.extent : Int), m.setCell o.prov.id (addBorrow c)⟩ := by
            simpa using h.symm
          exact ⟨c, rfl, hcond.1, by rw [hacq]⟩
        · simp at h
  · simp at h

theorem sampleGetBuffer_span {m : Mem} {o : Ptr} {acq : BufferAcquire}
    (h : sampleGetBuffer m o = .ok acq) (hlen : 0 ≤ acq.len) :
    SpanReadable acq.after acq.ptr acq.len.toNat := by
  unfold sampleGetBuffer at h
  split at h
  · rename_i hprop
    cases hc : m.cells o.prov.id with
    | none => simp [hc] at h
    | some c =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          have hacq : acq = ⟨o, (c.extent : Int), m.setCell o.prov.id (addBorrow c)⟩ := by
            simpa using h.symm
          rw [hacq]
          have hlenEq : ((c.extent : Int).toNat) = c.extent := by omega
          have hoff : o.offset = 0 := hprop.1
          have hwid : o.width = 1 := hprop.2.1
          have hconst : o.isConst = true := hprop.2.2
          refine ⟨hwid, hconst, ?_⟩
          intro i hi
          rw [hlenEq] at hi
          refine ⟨addBorrow c, ?_, ?_, ?_, ?_⟩
          · show (m.setCell o.prov.id (addBorrow c)).cells o.prov.id = some (addBorrow c)
            simp [Mem.setCell]
          · show (addBorrow c).gen = o.prov.gen
            simp [addBorrow, hcond.1]
          · show o.offset + i * o.width + o.width ≤ (addBorrow c).extent
            simp [addBorrow, hoff, hwid]
            omega
          · intro k hk
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            show (addBorrow c).init (o.offset + i * o.width + 0) = true
            simp [addBorrow, hoff, hwid]
            simpa using allInitB_sound hcond.2 i (by rw [← hlenEq]; exact hi)
        · simp at h
  · simp at h

theorem sampleReleaseBuffer_contract {m m' : Mem} {tok : Ptr}
    (h : sampleReleaseBuffer m tok = some m') :
    ∃ c : Cell, m.cells tok.prov.id = some c ∧ c.gen = tok.prov.gen ∧
      c.borrows ≠ 0 ∧ m' = m.setCell tok.prov.id (subBorrow c) := by
  unfold sampleReleaseBuffer at h
  cases hc : m.cells tok.prov.id with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      split at h
      · rename_i hcond
        have hset : m.setCell tok.prov.id (subBorrow c) = m' := by
          simpa using h
        exact ⟨c, rfl, hcond.1, hcond.2, hset.symm⟩
      · simp at h

theorem sampleReleaseBuffer_exists {m : Mem} {tok : Ptr} {c : Cell}
    (hc : m.cells tok.prov.id = some c) (hgen : c.gen = tok.prov.gen)
    (hbor : c.borrows ≠ 0) :
    ∃ m' : Mem, sampleReleaseBuffer m tok = some m' :=
  ⟨m.setCell tok.prov.id (subBorrow c), by
    simp [sampleReleaseBuffer, hc, hgen, hbor]⟩

theorem sampleOps_admissible (kind : InputKind) : (sampleOps kind).Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m o p len hk hsome hnonneg
    change kind = .unicode at hk
    subst hk
    have h := sampleSpanRead_contract hsome
    -- h.2.2 has SpanGood m o p len.toNat; p = o
    obtain ⟨_, hp, hgood⟩ := h
    simpa [hp] using hgood
  · intro m o p len hk hsome
    change kind = .bytes at hk
    subst hk
    have h := sampleSpanRead_contract hsome
    obtain ⟨hnonneg, hp, hgood⟩ := h
    refine ⟨hnonneg, ?_⟩
    simpa [hp] using hgood
  · intro m o p len hk hsome hnonneg
    change kind = .byteArray at hk
    subst hk
    have h := sampleSpanRead_contract hsome
    obtain ⟨_, hp, hgood⟩ := h
    simpa [hp] using hgood
  · intro m o acq hk hok hnonneg
    change kind = .memoryView at hk
    subst hk
    exact sampleGetBuffer_span hok hnonneg
  · intro m o acq hk hok
    change kind = .memoryView at hk
    subst hk
    exact sampleGetBuffer_contract hok
  · intro m tok m' h
    exact sampleReleaseBuffer_contract h
  · intro m tok c hc hgen hbor
    exact sampleReleaseBuffer_exists hc hgen hbor

/-- A concrete M1 state with an input cell (four initialized bytes) and the
static empty-document cell. -/
def witnessInputCell : Cell :=
  { gen := 0, extent := 4,
    bytes := fun j => if j < 4 then UInt8.ofNat (j + 1) else 0,
    init := fun j => decide (j < 4),
    refs := 0, borrows := 0, owner := .cpython }

def witnessEmptyCell : Cell :=
  { gen := 0, extent := 1, bytes := fun _ => 0, init := fun _ => true,
    refs := 0, borrows := 0, owner := .borrowed }

def witnessMem : Mem :=
  { cells := fun id =>
      if id = 0 then some witnessInputCell
      else if id = 1 then some witnessEmptyCell
      else none
    gens := fun _ => 0
    nextId := 2
    freeList := [] }

def witnessInputPtr : Ptr := ⟨⟨0, 0⟩, 0, 1, true, false⟩
def witnessEmptyPtr : Ptr := ⟨⟨1, 0⟩, 0, 1, true, false⟩

theorem witnessMem_WF : witnessMem.WF := by
  refine ⟨by simp [witnessMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid; simp [witnessMem] at hid
  · intro id c hc
    by_cases h0 : id = 0
    · subst h0; simp [witnessMem] at hc; subst hc; rfl
    · by_cases h1 : id = 1
      · subst h1; simp [witnessMem, h0] at hc; subst hc; rfl
      · simp [witnessMem, h0, h1] at hc
  · intro id hid; simp [witnessMem] at hid
  · intro id hne
    by_cases hlt : id < 2
    · show id < witnessMem.nextId
      simpa [witnessMem] using hlt
    · exfalso
      have hge : 2 ≤ id := Nat.le_of_not_lt hlt
      have h0 : id ≠ 0 := by
        intro h; rw [h] at hge; simp at hge
      have h1 : id ≠ 1 := by
        intro h; rw [h] at hge; simp at hge
      have hnone : witnessMem.cells id = none := by simp [witnessMem, h0, h1]
      exact hne hnone
  · intro id hid
    have hid2 : 2 ≤ id := by simpa [witnessMem] using hid
    have h0 : id ≠ 0 := by
      intro h; rw [h] at hid2; simp at hid2
    have h1 : id ≠ 1 := by
      intro h; rw [h] at hid2; simp at hid2
    simp [witnessMem, h0, h1]

theorem witnessInputLive : InputLive witnessMem witnessInputPtr := by
  refine ⟨rfl, rfl, rfl, rfl, witnessInputCell, ?_, rfl⟩
  show witnessMem.cells 0 = some witnessInputCell
  rfl

theorem witnessEmpty : StaticEmpty witnessMem witnessEmptyPtr := by
  refine ⟨rfl, rfl, rfl, rfl, witnessEmptyCell, ?_, rfl, ?_, ?_, rfl⟩
  · show witnessMem.cells 1 = some witnessEmptyCell
    rfl
  · simp [witnessEmptyCell]
  · intro h; cases h

theorem witnessDistinct : witnessInputPtr.prov.id ≠ witnessEmptyPtr.prov.id := by
  decide

/-- The identity parser used for the boundary non-vacuity witness. -/
def witnessParser : Mem → Span → ParseResult × Mem :=
  fun m _ => (.accepted, m)

theorem witnessParser_admissible : ParserAdmissible witnessParser := by
  intro m span res m' hwf hread h
  simp only [witnessParser, Prod.mk.injEq] at h
  obtain ⟨hr, hm⟩ := h
  subst hr
  subst hm
  exact ⟨hwf, fun id c hc => hc⟩

/-- The concrete boundary executes the memoryview branch, runs the parser under
the deferred release, and returns a well-formed state with the input cell's
borrow count restored to zero. -/
theorem witness_fusedBoundary_memoryView :
    ∃ res m' view,
      fusedBoundary (sampleOps .memoryView) witnessParser
        witnessEmptyPtr witnessMem witnessInputPtr = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, witnessMem.cells witnessInputPtr.prov.id = some c →
        m'.cells witnessInputPtr.prov.id = some c) := by
  obtain ⟨res, m', view, hrun, hwf, hin, hemp, hviewnone⟩ :=
    fusedBoundary_preserves (sampleOps_admissible .memoryView)
      witnessParser_admissible witnessMem_WF witnessEmpty witnessInputLive
      witnessDistinct
  exact ⟨res, m', view, hrun, hwf, hin⟩

end Zjson.MemoryBridge
