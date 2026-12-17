/-
The two remaining local-growth boundaries of M3: `zigolean_dom.zig`'s
two-allocation `Sink.grow` (with its `errdefer` rollback of the first span when
the second allocation fails) and `zigolean_dumps.zig`'s `Buffer.ensure` (the
inline-to-heap copy with `malloc`/copy/`free`, and the `Owner.grow` branch).
The models are over the M1 memory model; `AllocOp.Admissible` is the local
libc allocation contract and `OwnerGrow.Admissible` is the dumps `Owner`
contract used by the `BytesSink` adapter.  The Zig compiler, CPython interpreter
and platform allocator remain X3-X5 external assumptions.
-/
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Byte-range write and copy over M1 -/

/-- A width-one store at an index other than `i` preserves a readable element
at `j`. -/
theorem Ptr.store_preserves_readable_of_ne {m m' : Mem} {p : Ptr} {i j v : Nat}
    (h : p.store? m i v = .ok m') (hw : p.width = 1)
    (hne : j ≠ i) (hr : p.Readable m j) : p.Readable m' j := by
  obtain ⟨c, hl, hconst, hgen, hle, hm'⟩ := Ptr.store?_ok_shape h
  subst hm'
  obtain ⟨c0, hc0, hgen0, hbound0, hinit0⟩ := hr
  have hc : c = c0 := by
    rw [hl] at hc0
    exact Option.some.inj hc0
  subst hc
  refine ⟨c.writeBytes (p.offset + i * p.width) v p.width, ?_, ?_, ?_, ?_⟩
  · simp [Mem.setCell]
  · rw [Cell.writeBytes_gen]; exact hgen0
  · rw [Cell.writeBytes_extent]; exact hbound0
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hnot : ¬ (p.offset + j * p.width < p.offset + i * p.width + p.width ∧
        p.offset + i * p.width ≤ p.offset + j * p.width) := by
      intro hcon
      rw [hw] at hcon
      omega
    show (c.writeBytes (p.offset + i * p.width) v p.width).init
      (p.offset + j * p.width + 0) = true
    rw [show p.offset + j * p.width + 0 = p.offset + j * p.width by omega]
    simp only [Cell.writeBytes]
    rw [if_neg hnot]
    exact hinit0 0 (by rw [hw]; omega)

/-- The metadata a store preserves on its cell. -/
theorem Ptr.store?_meta {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧
      c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
      c'.borrows = c.borrows := by
  obtain ⟨c0, h0, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  have hcc : c = c0 := by rw [hc] at h0; exact Option.some.inj h0
  subst hcc
  refine ⟨c.writeBytes (p.offset + i * p.width) v p.width, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [hm']
  simp [Mem.setCell]

/-- Write `get j` into `dst[db + j]` for `j < n`, with fuel `k`. -/
def writeRangeAux (dst : Ptr) (get : Nat → Nat) (db i n : Nat) (m : Mem) :
    Nat → Except Fault Mem
  | 0 => .ok m
  | k + 1 =>
      if i < n then
        match dst.store? m (db + i) (get i) with
        | .error f => .error f
        | .ok m' => writeRangeAux dst get db (i + 1) n m' k
      else .ok m

def writeRange (dst : Ptr) (get : Nat → Nat) (db n : Nat) (m : Mem) :
    Except Fault Mem :=
  writeRangeAux dst get db 0 n m n

theorem writeRangeAux_spec {dst : Ptr} {get : Nat → Nat} {db i n k : Nat} {m : Mem}
    (hw : dst.width = 1) (hcon : dst.isConst = false)
    (hki : k + i = n) (hwf : m.WF)
    (hinit : ∀ j, j < i → dst.Readable m (db + j))
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m' : Mem,
      writeRangeAux dst get db i n m k = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' (db + j)) ∧
      (∀ j, j < n → dst.Readable m' (db + j)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) := by
  induction k generalizing i m with
  | zero =>
      have hi : i = n := by omega
      subst hi
      refine ⟨m, rfl, hwf, fun _ _ => rfl, hdst, ?_, ?_⟩
      · intro j hj
        exact hinit j (by simpa using hj)
      · intro c hc
        exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      by_cases hlt : i < n
      · simp only [writeRangeAux, if_pos hlt]
        have hW : dst.Writable m (db + i) := ⟨hcon, hdst i hlt⟩
        obtain ⟨m1, hstore⟩ := Ptr.writable_store (v := get i) hW
        simp only [hstore]
        have hinit1 : ∀ j, j < i + 1 → dst.Readable m1 (db + j) := by
          intro j hj
          by_cases hji : j = i
          · rw [hji]
            exact Ptr.store_readable hstore hw
          · have hjlt : j < i := by omega
            exact Ptr.store_preserves_readable_of_ne hstore hw (by omega)
              (hinit j hjlt)
        have hdst1 : ∀ j, j < n → dst.InBounds m1 (db + j) := by
          intro j hj
          exact Ptr.store_preserves_bounds hstore (hdst j hj)
        obtain ⟨m2, hloop, hwf2, hother2, hbnds2, hread2, hmeta2⟩ :=
          ih (i := i + 1) (m := m1) (by omega) (Ptr.store_wf hwf hstore)
            hinit1 hdst1
        refine ⟨m2, hloop, hwf2, ?_, hbnds2, hread2, ?_⟩
        · intro id hid
          rw [hother2 id hid]
          exact Ptr.store_cells_other hstore hid
        · intro c hc
          obtain ⟨c1, hc1, hg1, he1, ho1, hr1, hb1⟩ := Ptr.store?_meta hstore hc
          obtain ⟨c2, hc2, hg2, he2, ho2, hr2, hb2⟩ := hmeta2 c1 hc1
          exact ⟨c2, hc2, hg2.trans hg1, he2.trans he1, ho2.trans ho1,
            hr2.trans hr1, hb2.trans hb1⟩
      · simp only [writeRangeAux, if_neg hlt]
        have hi : i = n := by omega
        refine ⟨m, rfl, hwf, fun _ _ => rfl, hdst, ?_, ?_⟩
        · intro j hj
          exact hinit j (by simpa [hi] using hj)
        · intro c hc
          exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem writeRange_spec {dst : Ptr} {get : Nat → Nat} {db n : Nat} {m : Mem}
    (hw : dst.width = 1) (hcon : dst.isConst = false) (hwf : m.WF)
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m' : Mem,
      writeRange dst get db n m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' (db + j)) ∧
      (∀ j, j < n → dst.Readable m' (db + j)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) :=
  writeRangeAux_spec (i := 0) (k := n) (hinit := by intro j hj; omega) hw hcon
    (by omega) hwf hdst

/-- Copy `n` bytes from `src[sb + j]` to `dst[db + j]`, with fuel `k`. -/
def copyRangeAux (dst src : Ptr) (db sb i n : Nat) (m : Mem) :
    Nat → Except Fault Mem
  | 0 => .ok m
  | k + 1 =>
      if i < n then
        match src.load? m (sb + i) with
        | .error f => .error f
        | .ok v =>
            match dst.store? m (db + i) v with
            | .error f => .error f
            | .ok m' => copyRangeAux dst src db sb (i + 1) n m' k
      else .ok m

def copyRange (dst src : Ptr) (db sb n : Nat) (m : Mem) : Except Fault Mem :=
  copyRangeAux dst src db sb 0 n m n

theorem copyRangeAux_spec {dst src : Ptr} {db sb i n k : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1)
    (hki : k + i = n) (hwf : m.WF)
    (hinit : ∀ j, j < i → dst.Readable m (db + j))
    (hsrc : ∀ j, j < n → src.Readable m (sb + j))
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m' : Mem,
      copyRangeAux dst src db sb i n m k = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' (db + j)) ∧
      (∀ j, j < n → dst.Readable m' (db + j)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) := by
  induction k generalizing i m with
  | zero =>
      have hi : i = n := by omega
      subst hi
      refine ⟨m, rfl, hwf, fun _ _ => rfl, hdst, ?_, ?_⟩
      · intro j hj
        exact hinit j (by simpa using hj)
      · intro c hc
        exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
      by_cases hlt : i < n
      · simp only [copyRangeAux, if_pos hlt]
        obtain ⟨v, hload⟩ := Ptr.readable_load (hsrc i hlt)
        have hW : dst.Writable m (db + i) := ⟨hconDst, hdst i hlt⟩
        obtain ⟨m1, hstore⟩ := Ptr.writable_store (v := v) hW
        simp only [hload, hstore]
        have hinit1 : ∀ j, j < i + 1 → dst.Readable m1 (db + j) := by
          intro j hj
          by_cases hji : j = i
          · rw [hji]
            exact Ptr.store_readable hstore hwDst
          · have hjlt : j < i := by omega
            exact Ptr.store_preserves_readable_of_ne hstore hwDst (by omega)
              (hinit j hjlt)
        have hsrc1 : ∀ j, j < n → src.Readable m1 (sb + j) := by
          intro j hj
          have hne : src.prov.id ≠ dst.prov.id := fun h => hid h.symm
          have hcells := Ptr.store_cells_other hstore hne
          exact Ptr.Readable.of_cells_eq hcells (hsrc j hj)
        have hdst1 : ∀ j, j < n → dst.InBounds m1 (db + j) := by
          intro j hj
          exact Ptr.store_preserves_bounds hstore (hdst j hj)
        obtain ⟨m2, hloop, hwf2, hother2, hbnds2, hread2, hmeta2⟩ :=
          ih (i := i + 1) (m := m1) (by omega) (Ptr.store_wf hwf hstore)
            hinit1 hsrc1 hdst1
        refine ⟨m2, hloop, hwf2, ?_, hbnds2, hread2, ?_⟩
        · intro id hid2
          rw [hother2 id hid2]
          exact Ptr.store_cells_other hstore hid2
        · intro c hc
          obtain ⟨c1, hc1, hg1, he1, ho1, hr1, hb1⟩ := Ptr.store?_meta hstore hc
          obtain ⟨c2, hc2, hg2, he2, ho2, hr2, hb2⟩ := hmeta2 c1 hc1
          exact ⟨c2, hc2, hg2.trans hg1, he2.trans he1, ho2.trans ho1,
            hr2.trans hr1, hb2.trans hb1⟩
      · simp only [copyRangeAux, if_neg hlt]
        have hi : i = n := by omega
        refine ⟨m, rfl, hwf, fun _ _ => rfl, hdst, ?_, ?_⟩
        · intro j hj
          exact hinit j (by simpa [hi] using hj)
        · intro c hc
          exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem copyRange_spec {dst src : Ptr} {db sb n : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1) (hwf : m.WF)
    (hsrc : ∀ j, j < n → src.Readable m (sb + j))
    (hdst : ∀ j, j < n → dst.InBounds m (db + j)) :
    ∃ m' : Mem,
      copyRange dst src db sb n m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' (db + j)) ∧
      (∀ j, j < n → dst.Readable m' (db + j)) ∧
      (∀ c : Cell, m.cells dst.prov.id = some c →
        ∃ c', m'.cells dst.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧ c'.refs = c.refs ∧
          c'.borrows = c.borrows) :=
  copyRangeAux_spec (i := 0) (k := n) (hinit := by intro j hj; omega)
    hid hwDst hconDst hwSrc (by omega) hwf hsrc hdst

/-! ## `Sink.grow`: two allocations with first-span rollback -/

structure SinkState where
  nodePtr : Option Ptr
  layoutPtr : Option Ptr
  cap : Nat
  nodeCount : Nat

/-- A live Sink allocation: both spans present together at the recorded
capacity, with the used node prefix, used parent prefix and used counts prefix
initialized. -/
def SinkState.WF (nodeElemSize : Nat) (s : SinkState) (m : Mem) : Prop :=
  s.nodeCount ≤ s.cap ∧
  match s.cap with
  | 0 => s.nodePtr = none ∧ s.layoutPtr = none
  | c + 1 =>
      ∃ pn pl : Ptr,
        s.nodePtr = some pn ∧ s.layoutPtr = some pl ∧
        pn.prov.id ≠ pl.prov.id ∧
        pn.offset = 0 ∧ pn.width = 1 ∧ pn.isConst = false ∧ pn.borrowed = false ∧
        pl.offset = 0 ∧ pl.width = 1 ∧ pl.isConst = false ∧ pl.borrowed = false ∧
        (∃ cn : Cell, m.cells pn.prov.id = some cn ∧ cn.gen = pn.prov.gen ∧
          cn.owner = .zig ∧ cn.extent = (c + 1) * nodeElemSize ∧
          cn.refs = 0 ∧ cn.borrows = 0) ∧
        (∃ cl : Cell, m.cells pl.prov.id = some cl ∧ cl.gen = pl.prov.gen ∧
          cl.owner = .zig ∧ cl.extent = (c + 1) * 8 ∧
          cl.refs = 0 ∧ cl.borrows = 0) ∧
        (∀ j, j < s.nodeCount * nodeElemSize → pn.Readable m j) ∧
        (∀ j, j < s.nodeCount * 4 → pl.Readable m j) ∧
        (∀ j, j < s.nodeCount * 4 →
          pl.Readable m ((c + 1) * 4 + j))

theorem Ptr.Readable.cells_congr {m m' : Mem} {p : Ptr} {i : Nat}
    (hcells : m.cells = m'.cells) (hr : p.Readable m i) : p.Readable m' i := by
  obtain ⟨c, hc, hg, hb, hi⟩ := hr
  exact ⟨c, by rw [← hcells]; exact hc, hg, hb, hi⟩

theorem Ptr.Readable.same_cells {m m' : Mem} {p : Ptr} {i : Nat}
    (hcells : m'.cells p.prov.id = m.cells p.prov.id) (hr : p.Readable m i) :
    p.Readable m' i := by
  obtain ⟨c, hc, hg, hb, hi⟩ := hr
  exact ⟨c, by rw [hcells]; exact hc, hg, hb, hi⟩

theorem SinkState.WF_cells_congr {nodeElemSize : Nat} {s : SinkState}
    {m m' : Mem} (hcells : m.cells = m'.cells) (h : SinkState.WF nodeElemSize s m) :
    SinkState.WF nodeElemSize s m' := by
  unfold SinkState.WF at h ⊢
  refine ⟨h.1, ?_⟩
  by_cases h0 : s.cap = 0
  · rw [h0] at h ⊢
    dsimp only at h ⊢
    exact h.2
  · obtain ⟨c, hc⟩ : ∃ c, s.cap = c + 1 := Nat.exists_eq_succ_of_ne_zero h0
    rw [hc] at h ⊢
    dsimp only at h ⊢
    obtain ⟨pn, pl, hnp, hlp, hnld, hpoff, hpw, hpc, hpb, hloff, hlw, hlc, hlb,
      hcn, hcl, hrn, hrp, hrc⟩ := h.2
    refine ⟨pn, pl, hnp, hlp, hnld, hpoff, hpw, hpc, hpb, hloff, hlw, hlc, hlb,
      ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cn, hc, hg, ho, he, hr, hb⟩ := hcn
      refine ⟨cn, ?_, hg, ho, he, hr, hb⟩
      rw [← hcells]
      exact hc
    · obtain ⟨cl, hc, hg, ho, he, hr, hb⟩ := hcl
      refine ⟨cl, ?_, hg, ho, he, hr, hb⟩
      rw [← hcells]
      exact hc
    · intro j hj; exact Ptr.Readable.cells_congr hcells (hrn j hj)
    · intro j hj; exact Ptr.Readable.cells_congr hcells (hrp j hj)
    · intro j hj; exact Ptr.Readable.cells_congr hcells (hrc j hj)

inductive SinkGrowResult where
  | ok (state : SinkState) (mem : Mem)
  | fail (mem : Mem)

/-- The source `Sink.grow` control flow as a relation.  A cap overflow or a
failed first allocation leaves memory unchanged; a failed second allocation
frees the first span and leaves the old spans live; the success branch copies
after both allocations and frees the old spans last. -/
inductive SinkGrow (A : AllocOp) (nodeElemSize : Nat) :
    Mem → SinkState → SinkGrowResult → Prop
  | capReject (m : Mem) (s : SinkState)
      (hcap : (if s.cap = 0 then 64 else s.cap * 2) ≤ s.cap ∨
              (if s.cap = 0 then 64 else s.cap * 2) > 4294967295) :
      SinkGrow A nodeElemSize m s (.fail m)
  | firstAllocFail (m m1 : Mem) (s : SinkState)
      (hcap : ¬ ((if s.cap = 0 then 64 else s.cap * 2) ≤ s.cap ∨
                 (if s.cap = 0 then 64 else s.cap * 2) > 4294967295))
      (h1 : sliceAlloc A m nodeElemSize
              (if s.cap = 0 then 64 else s.cap * 2) = .fail m1) :
      SinkGrow A nodeElemSize m s (.fail m1)
  | secondAllocFail (m m1 m2 : Mem) (s : SinkState) (pn : Ptr)
      (hcap : ¬ ((if s.cap = 0 then 64 else s.cap * 2) ≤ s.cap ∨
                 (if s.cap = 0 then 64 else s.cap * 2) > 4294967295))
      (h1 : sliceAlloc A m nodeElemSize
              (if s.cap = 0 then 64 else s.cap * 2) =
            .ok (some pn) (if s.cap = 0 then 64 else s.cap * 2) m1)
      (h2 : sliceAlloc A m1 4
              ((if s.cap = 0 then 64 else s.cap * 2) * 2) = .fail m2) :
      SinkGrow A nodeElemSize m s (.fail (rawFree m1 pn))
  | ok (m m1 m2 m3 m4 m5 m6 m7 m8 : Mem) (s : SinkState) (pn pl : Ptr)
      (hcap : ¬ ((if s.cap = 0 then 64 else s.cap * 2) ≤ s.cap ∨
                 (if s.cap = 0 then 64 else s.cap * 2) > 4294967295))
      (h1 : sliceAlloc A m nodeElemSize
              (if s.cap = 0 then 64 else s.cap * 2) =
            .ok (some pn) (if s.cap = 0 then 64 else s.cap * 2) m1)
      (h2 : sliceAlloc A m1 4
              ((if s.cap = 0 then 64 else s.cap * 2) * 2) =
            .ok (some pl) ((if s.cap = 0 then 64 else s.cap * 2) * 2) m2)
      (hzero : writeRange pl (fun _ => 0)
            ((if s.cap = 0 then 64 else s.cap * 2) * 4)
            ((if s.cap = 0 then 64 else s.cap * 2) * 4) m2 = .ok m3)
      (hcopyN : copyRange pn (s.nodePtr.getD pn) 0 0
            (s.nodeCount * nodeElemSize) m3 = .ok m4)
      (hcopyP : copyRange pl (s.layoutPtr.getD pl) 0 0
            (s.nodeCount * 4) m4 = .ok m5)
      (hcopyC : copyRange pl (s.layoutPtr.getD pl)
            ((if s.cap = 0 then 64 else s.cap * 2) * 4)
            (s.cap * 4) (s.nodeCount * 4) m5 = .ok m6)
      (hm7 : (match s.nodePtr with
              | none => m6
              | some old => rawFree m6 old) = m7)
      (hm8 : (match s.layoutPtr with
              | none => m7
              | some old => rawFree m7 old) = m8) :
      SinkGrow A nodeElemSize m s
        (.ok ⟨some pn, some pl, (if s.cap = 0 then 64 else s.cap * 2),
              s.nodeCount⟩ m8)

theorem copyRange_zero (dst src : Ptr) (db sb : Nat) (m : Mem) :
    copyRange dst src db sb 0 m = .ok m := rfl

theorem copyRangeAux_preserves_readable_before {dst src : Ptr}
    {db sb i n k z : Nat} {m m' : Mem}
    (hwDst : dst.width = 1)
    (hbefore : z < db + i)
    (h : copyRangeAux dst src db sb i n m k = .ok m')
    (hr : dst.Readable m z) : dst.Readable m' z := by
  induction k generalizing i m with
  | zero =>
      cases h
      exact hr
  | succ k ih =>
      by_cases hlt : i < n
      · simp only [copyRangeAux, if_pos hlt] at h
        cases hload : src.load? m (sb + i) with
        | error =>
            simp only [hload] at h
            cases h
        | ok v =>
            cases hstore : dst.store? m (db + i) v with
            | error =>
                simp only [hload, hstore] at h
                cases h
            | ok m1 =>
                simp only [hload, hstore] at h
                have hread1 : dst.Readable m1 z :=
                  Ptr.store_preserves_readable_of_ne hstore hwDst (by omega) hr
                exact ih (i := i + 1) (m := m1) (by omega) h hread1
      · simp only [copyRangeAux, if_neg hlt] at h
        cases h
        exact hr

theorem copyRange_preserves_readable_before {dst src : Ptr}
    {db sb n z : Nat} {m m' : Mem}
    (hwDst : dst.width = 1) (hbefore : z < db)
    (h : copyRange dst src db sb n m = .ok m') (hr : dst.Readable m z) :
    dst.Readable m' z :=
  copyRangeAux_preserves_readable_before (i := 0) hwDst hbefore h hr

theorem sliceAlloc_ok_fields {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {elemSize len : Nat} {ptr : Option Ptr}
    (hwf : m.WF) (h : sliceAlloc A m elemSize len = .ok ptr len m') :
    m'.WF ∧
      (∀ p : Ptr, ptr = some p →
        p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
        (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
          c.owner = .zig ∧ c.extent = len * elemSize ∧ c.refs = 0 ∧ c.borrows = 0) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id)) := by
  have hspec := sliceAlloc_ok_spec hA hwf h
  exact ⟨hspec.1, hspec.2.2⟩

theorem sliceAlloc_ok_fresh {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {elemSize len : Nat} {ptr : Option Ptr}
    (hwf : m.WF) (h : sliceAlloc A m elemSize len = .ok ptr len m') :
    ∀ p : Ptr, ptr = some p → m.cells p.prov.id = none := by
  intro p hp
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    injection h with hptr _ _
    rw [hp] at hptr
    simp at hptr
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      simp at h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none =>
          simp only [ha] at h
          simp at h
      | some pm =>
          cases pm with
          | mk q m1 =>
              simp only [ha] at h
              injection h with hptr _ _
              have hpq : p = q := by
                rw [hp] at hptr
                exact (Option.some.inj hptr).symm
              rw [hpq]
              exact (hA m (len * elemSize) q m1 hwf ha).2.2.2.2.2.1

theorem rawFree_alloc_cells {m m1 : Mem} {p : Ptr} {c : Cell}
    (hfresh : m.cells p.prov.id = none)
    (hcell : m1.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hbors : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false)
    (hother : ∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id) :
    (rawFree m1 p).cells = m.cells := by
  have hfree := rawFree_of_cell (m := m1) (p := p) (c := c)
    hcell hgen hown hrefs hbors hoff hborp
  funext id
  rw [hfree.2]
  by_cases hid : id = p.prov.id
  · subst hid
    simp [Mem.eraseCell, hfresh]
  · simp [Mem.eraseCell, hid, hother id hid]

theorem sinkGrow_fail_spec {A : AllocOp} (hA : A.Admissible)
    {nodeElemSize : Nat} {m : Mem} {s : SinkState} {m' : Mem}
    (hwf : m.WF) (hs : SinkState.WF nodeElemSize s m)
    (h : SinkGrow A nodeElemSize m s (.fail m')) :
    m'.WF ∧ m'.cells = m.cells ∧ SinkState.WF nodeElemSize s m' := by
  cases h with
  | capReject s hcap =>
      exact ⟨hwf, rfl, hs⟩
  | firstAllocFail _ _ hcap h1 =>
      have hm' : m' = m := sliceAlloc_fail_unchanged h1
      subst hm'
      exact ⟨hwf, rfl, hs⟩
  | secondAllocFail m1 m2 s pn hcap h1 h2 =>
      obtain ⟨hwf1, hp1⟩ := sliceAlloc_ok_fields hA hwf h1
      obtain ⟨hoff, hwid, hcon, hbor, hcellSpec, hother⟩ := hp1 pn rfl
      obtain ⟨c, hc, hgen, hown, hext, hrefs, hbors⟩ := hcellSpec
      have hfresh : m.cells pn.prov.id = none :=
        sliceAlloc_ok_fresh hA hwf h1 pn rfl
      have hcells := rawFree_alloc_cells (m := m) (m1 := m1) (p := pn) (c := c)
        hfresh hc hgen hown hrefs hbors hoff hbor hother
      have hfree := rawFree_of_cell (m := m1) (p := pn) (c := c)
        hc hgen hown hrefs hbors hoff hbor
      have hwfR : (rawFree m1 pn).WF := by
        rw [hfree.2]
        exact Mem.free_wf hwf1 hfree.1
      refine ⟨hwfR, hcells, ?_⟩
      exact SinkState.WF_cells_congr hcells.symm hs

private theorem rawFree_cells_other {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hbor : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false)
    {id : AllocId} (hid : id ≠ p.prov.id) :
    (rawFree m p).cells id = m.cells id := by
  have hraw := (rawFree_of_cell (p := p) hc hgen hown hrefs hbor hoff hborp).2
  rw [hraw]
  change (if id = p.prov.id then none else m.cells id) = m.cells id
  exact if_neg hid

private theorem sinkGrow_inBounds_of_cell {m : Mem} {p : Ptr} {c : Cell} {ext : Nat}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hoff : p.offset = 0) (hw : p.width = 1) (hext : c.extent = ext) :
    ∀ j, j < ext → p.InBounds m j := by
  intro j hj
  refine ⟨c, hc, hgen, ?_⟩
  rw [hoff, hw, hext]
  omega

theorem sinkGrow_ok_spec {A : AllocOp} (hA : A.Admissible)
    {nodeElemSize : Nat} {m : Mem} {s s' : SinkState} {m' : Mem}
    (hwf : m.WF) (hs : SinkState.WF nodeElemSize s m)
    (h : SinkGrow A nodeElemSize m s (.ok s' m')) :
    m'.WF ∧
    SinkState.WF nodeElemSize s' m' ∧
    s'.nodeCount = s.nodeCount ∧
    s'.cap = (if s.cap = 0 then 64 else s.cap * 2) := by
  cases h with
  | ok m1 m2 m3 m4 m5 m6 m7 m8 s pn pl hcap h1 h2 hzero hcopyN hcopyP hcopyC hm7 hm8 =>
    let capNew : Nat := if s.cap = 0 then 64 else s.cap * 2
    have hcapNew_def : capNew = (if s.cap = 0 then 64 else s.cap * 2) := rfl
    have h1' : sliceAlloc A m nodeElemSize capNew = .ok (some pn) capNew m1 := h1
    have h2' : sliceAlloc A m1 4 (capNew * 2) = .ok (some pl) (capNew * 2) m2 := h2
    have hzero' : writeRange pl (fun _ => 0) (capNew * 4) (capNew * 4) m2 = .ok m3 := hzero
    have hcopyC' : copyRange pl (s.layoutPtr.getD pl) (capNew * 4) (s.cap * 4)
        (s.nodeCount * 4) m5 = .ok m6 := hcopyC
    obtain ⟨hwf1, hp1⟩ := sliceAlloc_ok_fields hA hwf h1'
    obtain ⟨hoffn, hwidn, hconn, hborn, hcelln, hother1⟩ := hp1 pn rfl
    obtain ⟨cn1, hcn1, hgn1, hon1, hxn1, hrn1, hbn1⟩ := hcelln
    have hfresh_pn_m : m.cells pn.prov.id = none :=
      sliceAlloc_ok_fresh hA hwf h1' pn rfl
    obtain ⟨hwf2, hp2⟩ := sliceAlloc_ok_fields hA hwf1 h2'
    obtain ⟨hoffl, hwidl, hconl, hborl, hcelll, hother2⟩ := hp2 pl rfl
    obtain ⟨cl2, hcl2, hgl2, hol2, hxl2, hrl2, hbl2⟩ := hcelll
    have hfresh_pl_m1 : m1.cells pl.prov.id = none :=
      sliceAlloc_ok_fresh hA hwf1 h2' pl rfl
    have hpn_pl : pn.prov.id ≠ pl.prov.id := by
      intro heq
      have hsome : m1.cells pl.prov.id = some cn1 := by
        rw [← heq]
        exact hcn1
      rw [hfresh_pl_m1] at hsome
      cases hsome
    have hxl2' : cl2.extent = capNew * 8 := by
      rw [hxl2]
      omega
    have hcn2 : m2.cells pn.prov.id = some cn1 := by
      rw [hother2 pn.prov.id hpn_pl]
      exact hcn1
    have hdst_zero : ∀ j, j < capNew * 4 →
        pl.InBounds m2 (capNew * 4 + j) := by
      intro j hj
      exact sinkGrow_inBounds_of_cell hcl2 hgl2 hoffl hwidl hxl2' (capNew * 4 + j) (by omega)
    obtain ⟨m3s, hwrite3, hwf3s, hframe3s, hbnds3, hread3s, hmeta3⟩ :=
      writeRange_spec (db := capNew * 4) (n := capNew * 4)
        hwidl hconl hwf2 hdst_zero
    have hm3eq : m3s = m3 := by
      injection hwrite3.symm.trans hzero'
    subst m3s
    obtain ⟨cl3, hcl3, hgl3r, hxl3r, hol3r, hrl3r, hbl3r⟩ := hmeta3 cl2 hcl2
    have hgl3 : cl3.gen = pl.prov.gen := hgl3r.trans hgl2
    have hxl3 : cl3.extent = capNew * 8 := hxl3r.trans hxl2'
    have hol3 : cl3.owner = .zig := hol3r.trans hol2
    have hrl3 : cl3.refs = 0 := hrl3r.trans hrl2
    have hbl3 : cl3.borrows = 0 := hbl3r.trans hbl2
    have hcn3 : m3.cells pn.prov.id = some cn1 := by
      rw [hframe3s pn.prov.id hpn_pl]
      exact hcn2
    by_cases hcap0 : s.cap = 0
    · unfold SinkState.WF at hs
      rw [hcap0] at hs
      dsimp only at hs
      obtain ⟨hNle0, hnp_none, hlp_none⟩ := hs
      have hN0 : s.nodeCount = 0 := by omega
      have hcopyN0 : copyRange pn (s.nodePtr.getD pn) 0 0 0 m3 = .ok m4 := by
        simpa [hN0] using hcopyN
      have hm4z : m4 = m3 := by
        injection hcopyN0.symm.trans (copyRange_zero pn (s.nodePtr.getD pn) 0 0 m3)
      have hcopyP0 : copyRange pl (s.layoutPtr.getD pl) 0 0 0 m4 = .ok m5 := by
        simpa [hN0] using hcopyP
      have hm5z : m5 = m4 := by
        injection hcopyP0.symm.trans (copyRange_zero pl (s.layoutPtr.getD pl) 0 0 m4)
      have hcopyC0 : copyRange pl (s.layoutPtr.getD pl) (capNew * 4) (s.cap * 4) 0 m5 = .ok m6 := by
        simpa [hN0] using hcopyC'
      have hm6z : m6 = m5 := by
        injection hcopyC0.symm.trans
          (copyRange_zero pl (s.layoutPtr.getD pl) (capNew * 4) (s.cap * 4) m5)
      have hm7z : m7 = m6 := by
        have h' := hm7
        simp [hnp_none] at h'
        exact h'.symm
      have hm8z : m' = m7 := by
        have h' := hm8
        simp [hlp_none] at h'
        exact h'.symm
      have hm8m3 : m' = m3 :=
        hm8z.trans (hm7z.trans (hm6z.trans (hm5z.trans hm4z)))
      rw [hm8m3]
      refine ⟨hwf3s, ?_, rfl, rfl⟩
      have hcapNew64 : capNew = 64 := by
        rw [hcapNew_def]
        exact if_pos hcap0
      have hstate : SinkState.WF nodeElemSize ⟨some pn, some pl, capNew, s.nodeCount⟩ m3 := by
        rw [hcapNew64, hN0]
        obtain ⟨c, hc⟩ : ∃ c, (64 : Nat) = c + 1 := ⟨63, rfl⟩
        rw [hc]
        unfold SinkState.WF
        dsimp only
        refine ⟨by omega, ?_⟩
        refine ⟨pn, pl, rfl, rfl, hpn_pl, hoffn, hwidn, hconn, hborn,
          hoffl, hwidl, hconl, hborl, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨cn1, hcn3, hgn1, hon1, ?_, hrn1, hbn1⟩
          rw [← hc, ← hcapNew64]
          exact hxn1
        · refine ⟨cl3, hcl3, hgl3, hol3, ?_, hrl3, hbl3⟩
          rw [← hc, ← hcapNew64]
          exact hxl3
        · intro j hj
          simp only [Nat.zero_mul] at hj
          omega
        · intro j hj
          simp only [Nat.zero_mul] at hj
          omega
        · intro j hj
          simp only [Nat.zero_mul] at hj
          omega
      exact hcapNew_def ▸ hstate
    · have hcapNew_eq : capNew = s.cap * 2 := by
        rw [hcapNew_def]
        exact if_neg hcap0
      obtain ⟨cOld, hcOld⟩ : ∃ c, s.cap = c + 1 :=
        Nat.exists_eq_succ_of_ne_zero hcap0
      have hs_unf := hs
      unfold SinkState.WF at hs_unf
      obtain ⟨hNle, hs_match⟩ := hs_unf
      rw [hcOld] at hs_match
      dsimp only at hs_match
      obtain ⟨pn0, pl0, hnp, hlp, hndistOld, hoffn0, hwidn0, hconn0, hborn0,
        hoffl0, hwidl0, hconl0, hborl0, hcnOldSpec, hclOldSpec,
        hreadNold, hreadPold, hreadCold⟩ := hs_match
      rw [← hcOld] at hreadCold
      obtain ⟨cnOld, hcnOld_m, hgenCNold, hownCNold, hextCNold, hrefsCNold,
        hborNCellOld⟩ := hcnOldSpec
      obtain ⟨clOld, hclOld_m, hgenCLold, hownCLold, hextCLold, hrefsCLold,
        hborLCellOld⟩ := hclOldSpec
      have hpn_ne_pn0 : pn.prov.id ≠ pn0.prov.id := by
        intro heq
        have hsome : m.cells pn.prov.id = some cnOld := by
          rw [heq]
          exact hcnOld_m
        rw [hfresh_pn_m] at hsome
        cases hsome
      have hpn_ne_pl0 : pn.prov.id ≠ pl0.prov.id := by
        intro heq
        have hsome : m.cells pn.prov.id = some clOld := by
          rw [heq]
          exact hclOld_m
        rw [hfresh_pn_m] at hsome
        cases hsome
      have hcnOld_m1 : m1.cells pn0.prov.id = some cnOld := by
        rw [hother1 pn0.prov.id (Ne.symm hpn_ne_pn0)]
        exact hcnOld_m
      have hclOld_m1 : m1.cells pl0.prov.id = some clOld := by
        rw [hother1 pl0.prov.id (Ne.symm hpn_ne_pl0)]
        exact hclOld_m
      have hpl_ne_pn0 : pl.prov.id ≠ pn0.prov.id := by
        intro heq
        have hsome : m1.cells pl.prov.id = some cnOld := by
          rw [heq]
          exact hcnOld_m1
        rw [hfresh_pl_m1] at hsome
        cases hsome
      have hpl_ne_pl0 : pl.prov.id ≠ pl0.prov.id := by
        intro heq
        have hsome : m1.cells pl.prov.id = some clOld := by
          rw [heq]
          exact hclOld_m1
        rw [hfresh_pl_m1] at hsome
        cases hsome
      have hcnOld_m2 : m2.cells pn0.prov.id = some cnOld := by
        rw [hother2 pn0.prov.id (Ne.symm hpl_ne_pn0)]
        exact hcnOld_m1
      have hclOld_m2 : m2.cells pl0.prov.id = some clOld := by
        rw [hother2 pl0.prov.id (Ne.symm hpl_ne_pl0)]
        exact hclOld_m1
      have hcnOld_m3 : m3.cells pn0.prov.id = some cnOld := by
        rw [hframe3s pn0.prov.id (Ne.symm hpl_ne_pn0)]
        exact hcnOld_m2
      have hclOld_m3 : m3.cells pl0.prov.id = some clOld := by
        rw [hframe3s pl0.prov.id (Ne.symm hpl_ne_pl0)]
        exact hclOld_m2
      have hreadN3 : ∀ j, j < s.nodeCount * nodeElemSize → pn0.Readable m3 j := by
        intro j hj
        exact Ptr.Readable.same_cells (hcnOld_m3.trans hcnOld_m.symm) (hreadNold j hj)
      have hreadP3 : ∀ j, j < s.nodeCount * 4 → pl0.Readable m3 j := by
        intro j hj
        exact Ptr.Readable.same_cells (hclOld_m3.trans hclOld_m.symm) (hreadPold j hj)
      have hNleCapNew : s.nodeCount ≤ capNew := by
        rw [hcapNew_eq]
        omega
      have hN_lt_capNew : s.nodeCount < capNew := by
        rw [hcapNew_eq]
        omega
      have hN4leCapNew4 : s.nodeCount * 4 ≤ capNew * 4 := by
        omega
      have hN4leCapNew8 : s.nodeCount * 4 ≤ capNew * 8 := by
        omega
      have hgetN : s.nodePtr.getD pn = pn0 := by
        rw [hnp]
        rfl
      have hgetL : s.layoutPtr.getD pl = pl0 := by
        rw [hlp]
        rfl
      have hcopyNpos : copyRange pn pn0 0 0 (s.nodeCount * nodeElemSize) m3 = .ok m4 := by
        simpa [hgetN] using hcopyN
      have hreadN3' : ∀ j, j < s.nodeCount * nodeElemSize →
          pn0.Readable m3 (0 + j) := by
        intro j hj
        simpa using hreadN3 j hj
      have hdstN : ∀ j, j < s.nodeCount * nodeElemSize → pn.InBounds m3 (0 + j) := by
        intro j hj
        have hjlt : j < capNew * nodeElemSize :=
          Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_right nodeElemSize hNleCapNew)
        have hb := sinkGrow_inBounds_of_cell hcn3 hgn1 hoffn hwidn hxn1 j hjlt
        simpa using hb
      obtain ⟨m4s, hcopyN_s, hwf4s, hframe4, hbnds4, hread4s, hmeta4⟩ :=
        copyRange_spec (db := 0) (sb := 0) (n := s.nodeCount * nodeElemSize)
          hpn_ne_pn0 hwidn hconn hwidn0 hwf3s hreadN3' hdstN
      have hm4eq : m4s = m4 := by
        injection hcopyN_s.symm.trans hcopyNpos
      subst m4s
      obtain ⟨cn4, hcn4, hgn4r, hxn4r, hon4r, hrn4r, hbn4r⟩ := hmeta4 cn1 hcn3
      have hgn4 : cn4.gen = pn.prov.gen := hgn4r.trans hgn1
      have hxn4 : cn4.extent = capNew * nodeElemSize := hxn4r.trans hxn1
      have hon4 : cn4.owner = .zig := hon4r.trans hon1
      have hrn4 : cn4.refs = 0 := hrn4r.trans hrn1
      have hbn4 : cn4.borrows = 0 := hbn4r.trans hbn1
      have hcl4 : m4.cells pl.prov.id = some cl3 := by
        rw [hframe4 pl.prov.id (Ne.symm hpn_pl)]
        exact hcl3
      have hclOld_m4 : m4.cells pl0.prov.id = some clOld := by
        rw [hframe4 pl0.prov.id (Ne.symm hpn_ne_pl0)]
        exact hclOld_m3
      have hcnOld_m4 : m4.cells pn0.prov.id = some cnOld := by
        rw [hframe4 pn0.prov.id (Ne.symm hpn_ne_pn0)]
        exact hcnOld_m3
      have hreadP4 : ∀ j, j < s.nodeCount * 4 → pl0.Readable m4 j := by
        intro j hj
        exact Ptr.Readable.same_cells (hclOld_m4.trans hclOld_m.symm) (hreadPold j hj)
      have hcopyPpos : copyRange pl pl0 0 0 (s.nodeCount * 4) m4 = .ok m5 := by
        simpa [hgetL] using hcopyP
      have hreadP4' : ∀ j, j < s.nodeCount * 4 → pl0.Readable m4 (0 + j) := by
        intro j hj
        simpa using hreadP4 j hj
      have hdstP : ∀ j, j < s.nodeCount * 4 → pl.InBounds m4 (0 + j) := by
        intro j hj
        have hjlt : j < capNew * 8 := Nat.lt_of_lt_of_le hj hN4leCapNew8
        have hb := sinkGrow_inBounds_of_cell hcl4 hgl3 hoffl hwidl hxl3 j hjlt
        simpa using hb
      obtain ⟨m5s, hcopyP_s, hwf5s, hframe5, hbnds5, hread5s, hmeta5⟩ :=
        copyRange_spec (db := 0) (sb := 0) (n := s.nodeCount * 4)
          hpl_ne_pl0 hwidl hconl hwidl0 hwf4s hreadP4' hdstP
      have hm5eq : m5s = m5 := by
        injection hcopyP_s.symm.trans hcopyPpos
      subst m5s
      obtain ⟨cl5, hcl5, hgl5r, hxl5r, hol5r, hrl5r, hbl5r⟩ := hmeta5 cl3 hcl4
      have hgl5 : cl5.gen = pl.prov.gen := hgl5r.trans hgl3
      have hxl5 : cl5.extent = capNew * 8 := hxl5r.trans hxl3
      have hol5 : cl5.owner = .zig := hol5r.trans hol3
      have hrl5 : cl5.refs = 0 := hrl5r.trans hrl3
      have hbl5 : cl5.borrows = 0 := hbl5r.trans hbl3
      have hcn5 : m5.cells pn.prov.id = some cn4 := by
        rw [hframe5 pn.prov.id hpn_pl]
        exact hcn4
      have hclOld_m5 : m5.cells pl0.prov.id = some clOld := by
        rw [hframe5 pl0.prov.id (Ne.symm hpl_ne_pl0)]
        exact hclOld_m4
      have hcnOld_m5 : m5.cells pn0.prov.id = some cnOld := by
        rw [hframe5 pn0.prov.id (Ne.symm hpl_ne_pn0)]
        exact hcnOld_m4
      have hcopyCpos : copyRange pl pl0 (capNew * 4) (s.cap * 4)
          (s.nodeCount * 4) m5 = .ok m6 := by
        simpa [hgetL] using hcopyC'
      have hreadC5 : ∀ j, j < s.nodeCount * 4 →
          pl0.Readable m5 (s.cap * 4 + j) := by
        intro j hj
        exact Ptr.Readable.same_cells (hclOld_m5.trans hclOld_m.symm) (hreadCold j hj)
      have hdstC : ∀ j, j < s.nodeCount * 4 →
          pl.InBounds m5 (capNew * 4 + j) := by
        intro j hj
        have hjlt : capNew * 4 + j < capNew * 8 := by omega
        have hb := sinkGrow_inBounds_of_cell hcl5 hgl5 hoffl hwidl hxl5
          (capNew * 4 + j) hjlt
        exact hb
      obtain ⟨m6s, hcopyC_s, hwf6s, hframe6, hbnds6, hread6s, hmeta6⟩ :=
        copyRange_spec (db := capNew * 4) (sb := s.cap * 4)
          (n := s.nodeCount * 4) hpl_ne_pl0 hwidl hconl hwidl0 hwf5s hreadC5 hdstC
      have hm6eq : m6s = m6 := by
        injection hcopyC_s.symm.trans hcopyCpos
      subst m6s
      obtain ⟨cl6, hcl6, hgl6r, hxl6r, hol6r, hrl6r, hbl6r⟩ := hmeta6 cl5 hcl5
      have hgl6 : cl6.gen = pl.prov.gen := hgl6r.trans hgl5
      have hxl6 : cl6.extent = capNew * 8 := hxl6r.trans hxl5
      have hol6 : cl6.owner = .zig := hol6r.trans hol5
      have hrl6 : cl6.refs = 0 := hrl6r.trans hrl5
      have hbl6 : cl6.borrows = 0 := hbl6r.trans hbl5
      have hcn6 : m6.cells pn.prov.id = some cn4 := by
        rw [hframe6 pn.prov.id hpn_pl]
        exact hcn5
      have hclOld_m6 : m6.cells pl0.prov.id = some clOld := by
        rw [hframe6 pl0.prov.id (Ne.symm hpl_ne_pl0)]
        exact hclOld_m5
      have hcnOld_m6 : m6.cells pn0.prov.id = some cnOld := by
        rw [hframe6 pn0.prov.id (Ne.symm hpl_ne_pn0)]
        exact hcnOld_m5
      have hm7' : rawFree m6 pn0 = m7 := by
        have h' := hm7
        simp [hnp] at h'
        exact h'
      have hm8' : rawFree m7 pl0 = m' := by
        have h' := hm8
        simp [hlp] at h'
        exact h'
      have hfreeN := rawFree_of_cell (m := m6) (p := pn0) (c := cnOld)
        hcnOld_m6 hgenCNold hownCNold hrefsCNold hborNCellOld hoffn0 hborn0
      have hwf7 : m7.WF := by
        rw [← hm7']
        rw [hfreeN.2]
        exact Mem.free_wf hwf6s hfreeN.1
      have hpn_m7cells : m7.cells pn.prov.id = m6.cells pn.prov.id := by
        rw [← hm7']
        exact rawFree_cells_other hcnOld_m6 hgenCNold hownCNold hrefsCNold
          hborNCellOld hoffn0 hborn0 hpn_ne_pn0
      have hcn7 : m7.cells pn.prov.id = some cn4 := by
        rw [hpn_m7cells]
        exact hcn6
      have hpl_m7cells : m7.cells pl.prov.id = m6.cells pl.prov.id := by
        rw [← hm7']
        exact rawFree_cells_other hcnOld_m6 hgenCNold hownCNold hrefsCNold
          hborNCellOld hoffn0 hborn0 hpl_ne_pn0
      have hcl7 : m7.cells pl.prov.id = some cl6 := by
        rw [hpl_m7cells]
        exact hcl6
      have hclOld_m7 : m7.cells pl0.prov.id = some clOld := by
        rw [← hm7']
        rw [rawFree_cells_other hcnOld_m6 hgenCNold hownCNold hrefsCNold
          hborNCellOld hoffn0 hborn0 (Ne.symm hndistOld)]
        exact hclOld_m6
      have hfreeL := rawFree_of_cell (m := m7) (p := pl0) (c := clOld)
        hclOld_m7 hgenCLold hownCLold hrefsCLold hborLCellOld hoffl0 hborl0
      have hwf8 : m'.WF := by
        rw [← hm8']
        rw [hfreeL.2]
        exact Mem.free_wf hwf7 hfreeL.1
      have hpn_m8cells : m'.cells pn.prov.id = m7.cells pn.prov.id := by
        rw [← hm8']
        exact rawFree_cells_other hclOld_m7 hgenCLold hownCLold hrefsCLold
          hborLCellOld hoffl0 hborl0 hpn_ne_pl0
      have hcn8 : m'.cells pn.prov.id = some cn4 := by
        rw [hpn_m8cells]
        exact hcn7
      have hpl_m8cells : m'.cells pl.prov.id = m7.cells pl.prov.id := by
        rw [← hm8']
        exact rawFree_cells_other hclOld_m7 hgenCLold hownCLold hrefsCLold
          hborLCellOld hoffl0 hborl0 hpl_ne_pl0
      have hcl8 : m'.cells pl.prov.id = some cl6 := by
        rw [hpl_m8cells]
        exact hcl7
      have hpn_cells_m4_m8 : m'.cells pn.prov.id = m4.cells pn.prov.id := by
        rw [hpn_m8cells, hpn_m7cells,
          hframe6 pn.prov.id hpn_pl, hframe5 pn.prov.id hpn_pl]
      have hread_pn_m8 : ∀ j, j < s.nodeCount * nodeElemSize → pn.Readable m' j := by
        intro j hj
        have hr := hread4s j hj
        have hr' : pn.Readable m4 j := by simpa using hr
        exact Ptr.Readable.same_cells hpn_cells_m4_m8 hr'
      have hread_pl_pre_m5 : ∀ j, j < s.nodeCount * 4 → pl.Readable m5 j := by
        intro j hj
        have h := hread5s j hj
        simpa using h
      have hread_pl_pre_m6 : ∀ j, j < s.nodeCount * 4 → pl.Readable m6 j := by
        intro j hj
        have hjlt : j < capNew * 4 := Nat.lt_of_lt_of_le hj hN4leCapNew4
        exact copyRange_preserves_readable_before hwidl hjlt hcopyCpos
          (hread_pl_pre_m5 j hj)
      have hpl_cells_m6_m8 : m'.cells pl.prov.id = m6.cells pl.prov.id := by
        rw [hpl_m8cells, hpl_m7cells]
      have hread_pl_pre_m8 : ∀ j, j < s.nodeCount * 4 → pl.Readable m' j := by
        intro j hj
        exact Ptr.Readable.same_cells hpl_cells_m6_m8 (hread_pl_pre_m6 j hj)
      have hread_pl_suf_m8 : ∀ j, j < s.nodeCount * 4 →
          pl.Readable m' (capNew * 4 + j) := by
        intro j hj
        exact Ptr.Readable.same_cells hpl_cells_m6_m8 (hread6s j hj)
      have hcapNew_ne : capNew ≠ 0 := by
        intro h0
        rw [hcapNew_eq] at h0
        omega
      obtain ⟨cNew, hcNew⟩ : ∃ c, capNew = c + 1 :=
        Nat.exists_eq_succ_of_ne_zero hcapNew_ne
      have hNleNew : s.nodeCount ≤ cNew + 1 := by
        rw [← hcNew]
        exact hNleCapNew
      refine ⟨hwf8, ?_, rfl, rfl⟩
      have hstate : SinkState.WF nodeElemSize ⟨some pn, some pl, capNew, s.nodeCount⟩ m' := by
        rw [hcNew]
        unfold SinkState.WF
        dsimp only
        refine ⟨hNleNew, ?_⟩
        refine ⟨pn, pl, rfl, rfl, hpn_pl, hoffn, hwidn, hconn, hborn,
          hoffl, hwidl, hconl, hborl, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨cn4, hcn8, hgn4, hon4, ?_, hrn4, hbn4⟩
          rw [← hcNew]
          exact hxn4
        · refine ⟨cl6, hcl8, hgl6, hol6, ?_, hrl6, hbl6⟩
          rw [← hcNew]
          exact hxl6
        · intro j hj
          exact hread_pn_m8 j hj
        · intro j hj
          exact hread_pl_pre_m8 j hj
        · intro j hj
          have h := hread_pl_suf_m8 j hj
          simpa [hcNew] using h
      exact hcapNew_def ▸ hstate

theorem Ptr.inBounds_of_cell {m : Mem} {p : Ptr} {c : Cell} {ext : Nat}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hoff : p.offset = 0) (hw : p.width = 1) (hext : c.extent = ext) :
    ∀ j, j < ext → p.InBounds m j := by
  intro j hj
  refine ⟨c, hc, hgen, ?_⟩
  rw [hoff, hw, hext]
  omega

/-! ## `Buffer.ensure` -/

structure BufferState where
  heap : Option Ptr
  len : Nat
  cap : Nat
  inlineBytes : Nat → Nat

def BufferState.ZigWF (m : Mem) (b : BufferState) : Prop :=
  b.len ≤ b.cap ∧ b.cap ≤ maxUsize ∧
  match b.heap with
  | none => b.cap = 512
  | some p =>
      p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
      ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .zig ∧ c.extent = b.cap ∧ c.refs = 0 ∧ c.borrows = 0 ∧
        (∀ j, j < b.len → p.Readable m j)

def BufferState.OwnerWF (m : Mem) (b : BufferState) : Prop :=
  b.len ≤ b.cap ∧ b.cap ≤ maxUsize ∧
  match b.heap with
  | none => b.cap = 512
  | some p =>
      p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
      ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner ≠ .zig ∧ c.extent = b.cap ∧
        (∀ j, j < b.len → p.Readable m j)

structure OwnerGrow where
  grow : Mem → Option Ptr → Nat → Nat → Except Mem (Ptr × Mem)

def OwnerGrow.Admissible (G : OwnerGrow) : Prop :=
  (∀ (m : Mem) (old : Option Ptr) (len newCap : Nat) (p : Ptr) (m' : Mem),
    m.WF → G.grow m old len newCap = .ok (p, m') →
      m'.WF ∧ p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧
      p.borrowed = false ∧
      (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner ≠ .zig ∧ c.extent = newCap ∧
        (∀ j, j < newCap → p.InBounds m' j)) ∧
      (match old with
       | none => True
       | some _ => ∀ j, j < len → p.Readable m' j) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id)) ∧
  (∀ (m : Mem) (old : Option Ptr) (len newCap : Nat) (m' : Mem),
    m.WF → G.grow m old len newCap = .error m' →
      m'.WF ∧
      (match old with
       | none => m'.cells = m.cells
       | some q => ∀ id : AllocId, id ≠ q.prov.id → m'.cells id = m.cells id))

def growCap4Aux : Nat → Nat → Nat → Option Nat
  | 0, cap, need => if cap < need then none else some cap
  | f + 1, cap, need =>
      if cap < need then
        if cap > maxUsize / 4 then none
        else growCap4Aux f (cap * 4) need
      else some cap

def bufGrowCap (cap need : Nat) : Option Nat :=
  growCap4Aux need (max cap 8192) need

theorem maxUsize_div4 : maxUsize / 4 = 4611686018427387903 := by decide

theorem growCap4Aux_some {f cap need c : Nat}
    (hpos : 0 < cap) (hmax : cap ≤ maxUsize) (hinv : need ≤ f + cap)
    (h : growCap4Aux f cap need = some c) :
    need ≤ c ∧ c ≤ maxUsize ∧ cap ≤ c := by
  induction f generalizing cap with
  | zero =>
      unfold growCap4Aux at h
      by_cases hlt : cap < need
      · simp [hlt] at h
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hmax, Nat.le_refl cap⟩
  | succ f ih =>
      unfold growCap4Aux at h
      by_cases hlt : cap < need
      · simp only [hlt, if_true] at h
        by_cases hov : cap > maxUsize / 4
        · simp [hov] at h
        · simp only [hov, if_false] at h
          have hdiv := maxUsize_div4
          have hle : cap ≤ maxUsize / 4 := Nat.le_of_not_gt hov
          have hcap4max : cap * 4 ≤ maxUsize := by rw [hdiv] at hle; omega
          have hinv2 : need ≤ f + cap * 4 := by omega
          have hrec := ih (cap := cap * 4) (by omega) hcap4max hinv2 h
          exact ⟨hrec.1, hrec.2.1, Nat.le_trans (by omega) hrec.2.2⟩
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hmax, Nat.le_refl cap⟩

theorem bufGrowCap_some {cap need c : Nat}
    (hmax : cap ≤ maxUsize) (h : bufGrowCap cap need = some c) :
    need ≤ c ∧ c ≤ maxUsize ∧ cap ≤ c ∧ 8192 ≤ c := by
  have hpos : 0 < max cap 8192 := by omega
  have hmax' : max cap 8192 ≤ maxUsize := by
    have h8192 : 8192 ≤ maxUsize := by decide
    exact Nat.max_le.mpr ⟨hmax, h8192⟩
  have hinv : need ≤ need + max cap 8192 := by omega
  obtain ⟨h1, h2, h3⟩ := growCap4Aux_some (f := need) (cap := max cap 8192)
    (need := need) (c := c) hpos hmax' hinv h
  exact ⟨h1, h2, Nat.le_trans (Nat.le_max_left cap 8192) h3,
    Nat.le_trans (Nat.le_max_right cap 8192) h3⟩

inductive BufferResult where
  | ok (state : BufferState) (mem : Mem)
  | fail (mem : Mem)

inductive NoOwnerEnsure (A : AllocOp) :
    Mem → BufferState → Nat → BufferResult → Prop
  | overflow (m : Mem) (b : BufferState) (extra : Nat)
      (hov : maxUsize < b.len + extra) :
      NoOwnerEnsure A m b extra (.fail m)
  | fits (m : Mem) (b : BufferState) (extra : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hfit : b.len + extra ≤ b.cap) :
      NoOwnerEnsure A m b extra (.ok b m)
  | capReject (m : Mem) (b : BufferState) (extra : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hcap : bufGrowCap b.cap (b.len + extra) = none) :
      NoOwnerEnsure A m b extra (.fail m)
  | allocFail (m m1 : Mem) (b : BufferState) (extra newCap : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (halloc : sliceAlloc A m 1 newCap = .fail m1) :
      NoOwnerEnsure A m b extra (.fail m1)
  | okInline (m m1 m2 : Mem) (b : BufferState) (extra newCap : Nat) (p : Ptr)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hheap : b.heap = none)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (halloc : sliceAlloc A m 1 newCap = .ok (some p) newCap m1)
      (hwrite : writeRange p b.inlineBytes 0 b.len m1 = .ok m2) :
      NoOwnerEnsure A m b extra
        (.ok { b with heap := some p, cap := newCap } m2)
  | okHeap (m m1 m2 m3 : Mem) (b : BufferState) (extra newCap : Nat)
      (p old : Ptr)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hheap : b.heap = some old)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (halloc : sliceAlloc A m 1 newCap = .ok (some p) newCap m1)
      (hcopy : copyRange p old 0 0 b.len m1 = .ok m2)
      (hm3 : rawFree m2 old = m3) :
      NoOwnerEnsure A m b extra
        (.ok { b with heap := some p, cap := newCap } m3)

inductive OwnerEnsure (G : OwnerGrow) :
    Mem → BufferState → Nat → BufferResult → Prop
  | overflow (m : Mem) (b : BufferState) (extra : Nat)
      (hov : maxUsize < b.len + extra) :
      OwnerEnsure G m b extra (.fail m)
  | fits (m : Mem) (b : BufferState) (extra : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hfit : b.len + extra ≤ b.cap) :
      OwnerEnsure G m b extra (.ok b m)
  | capReject (m : Mem) (b : BufferState) (extra : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hcap : bufGrowCap b.cap (b.len + extra) = none) :
      OwnerEnsure G m b extra (.fail m)
  | growFail (m m' : Mem) (b : BufferState) (extra newCap : Nat)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (hgrow : G.grow m b.heap b.len newCap = .error m') :
      OwnerEnsure G m b extra (.fail m')
  | okHeap (m m1 : Mem) (b : BufferState) (extra newCap : Nat)
      (old p : Ptr)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hheap : b.heap = some old)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (hgrow : G.grow m (some old) b.len newCap = .ok (p, m1)) :
      OwnerEnsure G m b extra
        (.ok { b with heap := some p, cap := newCap } m1)
  | okInline (m m1 m2 : Mem) (b : BufferState) (extra newCap : Nat) (p : Ptr)
      (hnonov : b.len + extra ≤ maxUsize)
      (hnotfit : ¬ b.len + extra ≤ b.cap)
      (hheap : b.heap = none)
      (hnew : bufGrowCap b.cap (b.len + extra) = some newCap)
      (hgrow : G.grow m none b.len newCap = .ok (p, m1))
      (hwrite : writeRange p b.inlineBytes 0 b.len m1 = .ok m2) :
      OwnerEnsure G m b extra
        (.ok { b with heap := some p, cap := newCap } m2)

theorem noOwnerEnsure_fail_spec {A : AllocOp} (hA : A.Admissible)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem}
    (hwf : m.WF) (hb : BufferState.ZigWF m b)
    (h : NoOwnerEnsure A m b extra (.fail m')) :
    m'.WF ∧ m'.cells = m.cells ∧ BufferState.ZigWF m' b := by
  cases h with
  | overflow b extra hov => exact ⟨hwf, rfl, hb⟩
  | capReject b extra hnonov hnotfit hcap => exact ⟨hwf, rfl, hb⟩
  | @allocFail _ _ _ _ _ _ _ halloc =>
      have hm' : m' = m := sliceAlloc_fail_unchanged halloc
      subst hm'
      exact ⟨hwf, rfl, hb⟩

theorem noOwnerEnsure_ok_spec {A : AllocOp} (hA : A.Admissible)
    {m : Mem} {b : BufferState} {extra : Nat} {s' : BufferState} {m' : Mem}
    (hwf : m.WF) (hb : BufferState.ZigWF m b)
    (h : NoOwnerEnsure A m b extra (.ok s' m')) :
    m'.WF ∧ BufferState.ZigWF m' s' ∧ s'.len = b.len := by
  cases h with
  | fits b extra hnonov hfit =>
      exact ⟨hwf, hb, rfl⟩
  | okInline m1 _ b extra newCap p hnonov hnotfit hheap hnew halloc hwrite =>
      have hbw := hb
      unfold BufferState.ZigWF at hbw
      rw [hheap] at hbw
      dsimp only at hbw
      obtain ⟨hlenLe, hcapMax, hcap512⟩ := hbw
      obtain ⟨hneedLe, hnewMax, hcapLeNew, hnewGt⟩ :=
        bufGrowCap_some hcapMax hnew
      obtain ⟨hwf1, hp1F⟩ := sliceAlloc_ok_fields hA hwf halloc
      obtain ⟨hoff, hwid, hcon, hbor, hcellSpec, hother⟩ := hp1F p rfl
      obtain ⟨c1, hc1, hgen, hown, hext, hrefs, hbors⟩ := hcellSpec
      have hlenNew : b.len ≤ newCap := by omega
      have hdst : ∀ j, j < b.len → p.InBounds m1 j := by
        intro j hj
        have hExt : c1.extent = newCap := by
          have hfix : c1.extent = newCap * 1 := hext
          simpa using hfix
        exact Ptr.inBounds_of_cell hc1 hgen hoff hwid hExt j (by omega)
      have hdst0 : ∀ j, j < b.len → p.InBounds m1 (0 + j) :=
        fun j hj => by simpa using hdst j hj
      obtain ⟨m2', hwrite', hwf2, hframe2, _, hread2, hmeta2⟩ :=
        writeRange_spec (db := 0) (n := b.len) hwid hcon hwf1 hdst0
      have hm2 : m2' = m' := by
        injection hwrite'.symm.trans hwrite
      subst m2'
      have hread2' : ∀ j, j < b.len → p.Readable m' j :=
        fun j hj => by simpa using hread2 j hj
      obtain ⟨c2, hc2, hgen2, hext2, hown2, href2, hbor2⟩ := hmeta2 c1 hc1
      have hgenC : c2.gen = p.prov.gen := hgen2.trans hgen
      have hextC : c2.extent = newCap := by
        rw [hext2]
        have hfix : c1.extent = newCap * 1 := hext
        simpa using hfix
      have hownC : c2.owner = .zig := hown2.trans hown
      have hrefC : c2.refs = 0 := href2.trans hrefs
      have hborC : c2.borrows = 0 := hbor2.trans hbors
      refine ⟨hwf2, ?_, rfl⟩
      unfold BufferState.ZigWF
      refine ⟨hlenNew, hnewMax, ?_⟩
      dsimp only
      exact ⟨hoff, hwid, hcon, hbor,
        ⟨c2, hc2, hgenC, hownC, hextC, hrefC, hborC, hread2'⟩⟩
  | okHeap m1 m2 _ b extra newCap p old hnonov hnotfit hheap hnew halloc hcopy hm3 =>
      have hbw := hb
      unfold BufferState.ZigWF at hbw
      rw [hheap] at hbw
      dsimp only at hbw
      obtain ⟨hlenLe, hcapMax, hoffOld, hwOld, hconOld, hborOld,
        cold, hcold, hgenOld, hownOld, hextOld, hrefOld, hborOldCell, hreadOld⟩ := hbw
      obtain ⟨hneedLe, hnewMax, hcapLeNew, hnewGt⟩ :=
        bufGrowCap_some hcapMax hnew
      obtain ⟨hwf1, hp1F⟩ := sliceAlloc_ok_fields hA hwf halloc
      obtain ⟨hoff, hwid, hcon, hbor, hcellSpec, hother⟩ := hp1F p rfl
      obtain ⟨c1, hc1, hgen, hown, hext, hrefs, hbors⟩ := hcellSpec
      have hp_old : p.prov.id ≠ old.prov.id := by
        intro hEq
        have hnone : m.cells p.prov.id = none :=
          sliceAlloc_ok_fresh hA hwf halloc p rfl
        have hsome : m.cells p.prov.id = some cold := by
          rw [hEq]; exact hcold
        rw [hnone] at hsome
        cases hsome
      have hlenNew : b.len ≤ newCap := by omega
      have hdst : ∀ j, j < b.len → p.InBounds m1 j := by
        intro j hj
        have hExt : c1.extent = newCap := by
          have hfix : c1.extent = newCap * 1 := hext
          simpa using hfix
        exact Ptr.inBounds_of_cell hc1 hgen hoff hwid hExt j (by omega)
      have hdst0 : ∀ j, j < b.len → p.InBounds m1 (0 + j) :=
        fun j hj => by simpa using hdst j hj
      have hOld_m1 : m1.cells old.prov.id = some cold := by
        rw [hother old.prov.id (Ne.symm hp_old)]
        exact hcold
      have hsrc : ∀ j, j < b.len → old.Readable m1 j := by
        intro j hj
        exact Ptr.Readable.same_cells (by rw [hOld_m1, hcold]) (hreadOld j hj)
      have hsrc0 : ∀ j, j < b.len → old.Readable m1 (0 + j) :=
        fun j hj => by simpa using hsrc j hj
      obtain ⟨m2', hcopy', hwf2, hframe2, _, hread2, hmeta2⟩ :=
        copyRange_spec (db := 0) (sb := 0) (n := b.len)
          hp_old hwid hcon hwOld hwf1 hsrc0 hdst0
      have hm2 : m2' = m2 := by
        injection hcopy'.symm.trans hcopy
      subst m2'
      have hm3' : m' = rawFree m2 old := hm3.symm
      rw [hm3']
      have hread2' : ∀ j, j < b.len → p.Readable m2 j :=
        fun j hj => by simpa using hread2 j hj
      have hOld_m2 : m2.cells old.prov.id = some cold := by
        rw [hframe2 old.prov.id (Ne.symm hp_old)]
        exact hOld_m1
      have hfree := rawFree_of_cell (m := m2) (p := old) (c := cold)
        hOld_m2 hgenOld hownOld hrefOld hborOldCell hoffOld hborOld
      have hwf3 : (rawFree m2 old).WF := by
        rw [hfree.2]
        exact Mem.free_wf hwf2 hfree.1
      have hpcells : (rawFree m2 old).cells p.prov.id = m2.cells p.prov.id := by
        rw [hfree.2]
        simp [Mem.eraseCell, hp_old]
      obtain ⟨c2, hc2, hgen2, hext2, hown2, href2, hbor2⟩ := hmeta2 c1 hc1
      have hc2m3 : (rawFree m2 old).cells p.prov.id = some c2 := by
        rw [hpcells]; exact hc2
      have hgenC : c2.gen = p.prov.gen := hgen2.trans hgen
      have hextC : c2.extent = newCap := by
        rw [hext2]
        have hfix : c1.extent = newCap * 1 := hext
        simpa using hfix
      have hownC : c2.owner = .zig := hown2.trans hown
      have hrefC : c2.refs = 0 := href2.trans hrefs
      have hborC : c2.borrows = 0 := hbor2.trans hbors
      have hreadM3 : ∀ j, j < b.len → p.Readable (rawFree m2 old) j := by
        intro j hj
        exact Ptr.Readable.same_cells hpcells (hread2' j hj)
      refine ⟨hwf3, ?_, rfl⟩
      unfold BufferState.ZigWF
      refine ⟨hlenNew, hnewMax, ?_⟩
      dsimp only
      exact ⟨hoff, hwid, hcon, hbor,
        ⟨c2, hc2m3, hgenC, hownC, hextC, hrefC, hborC, hreadM3⟩⟩

theorem ownerEnsure_fail_spec {G : OwnerGrow} (hG : G.Admissible)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem}
    (hwf : m.WF)
    (h : OwnerEnsure G m b extra (.fail m')) :
    m'.WF ∧
      (match b.heap with
       | none => m'.cells = m.cells
       | some old => ∀ id : AllocId, id ≠ old.prov.id → m'.cells id = m.cells id) := by
  have hrefl :
      (match b.heap with
       | none => m.cells = m.cells
       | some old => ∀ id : AllocId, id ≠ old.prov.id → m.cells id = m.cells id) := by
    cases b.heap with
    | none => rfl
    | some old => intro id _; rfl
  cases h with
  | overflow b extra hov => exact ⟨hwf, hrefl⟩
  | capReject b extra hnonov hnotfit hcap => exact ⟨hwf, hrefl⟩
  | @growFail _ b extra newCap _ _ _ hgrow =>
      exact hG.2 m b.heap b.len newCap m' hwf hgrow

theorem ownerEnsure_ok_spec {G : OwnerGrow} (hG : G.Admissible)
    {m : Mem} {b : BufferState} {extra : Nat} {s' : BufferState} {m' : Mem}
    (hwf : m.WF) (hb : BufferState.OwnerWF m b)
    (h : OwnerEnsure G m b extra (.ok s' m')) :
    m'.WF ∧ BufferState.OwnerWF m' s' ∧ s'.len = b.len := by
  cases h with
  | fits b extra hnonov hfit => exact ⟨hwf, hb, rfl⟩
  | okHeap _ b extra newCap old p hnonov hnotfit hheap hnew hgrow =>
      have hbw := hb
      unfold BufferState.OwnerWF at hbw
      rw [hheap] at hbw
      dsimp only at hbw
      obtain ⟨hlenLe, hcapMax, hoffOld, hwOld, hconOld, hborOld,
        cold, hcold, hgenOld, hownOld, hextOld, hreadOld⟩ := hbw
      obtain ⟨hneedLe, hnewMax, hcapLeNew, hnewGt⟩ :=
        bufGrowCap_some hcapMax hnew
      obtain ⟨hwf1, hoff, hwid, hcon, hbor, hcellSpec, hreadSome, hframe⟩ :=
        hG.1 m (some old) b.len newCap p m' hwf hgrow
      obtain ⟨c1, hc1, hgen, hown, hext, _hbnds⟩ := hcellSpec
      have hlenNew : b.len ≤ newCap := by omega
      refine ⟨hwf1, ?_, rfl⟩
      unfold BufferState.OwnerWF
      refine ⟨hlenNew, hnewMax, ?_⟩
      dsimp only
      exact ⟨hoff, hwid, hcon, hbor, ⟨c1, hc1, hgen, hown, hext, hreadSome⟩⟩
  | okInline m1 _ b extra newCap p hnonov hnotfit hheap hnew hgrow hwrite =>
      have hbw := hb
      unfold BufferState.OwnerWF at hbw
      rw [hheap] at hbw
      dsimp only at hbw
      obtain ⟨hlenLe, hcapMax, hcap512⟩ := hbw
      obtain ⟨hneedLe, hnewMax, hcapLeNew, hnewGt⟩ :=
        bufGrowCap_some hcapMax hnew
      obtain ⟨hwf1, hoff, hwid, hcon, hbor, hcellSpec, _, hframe⟩ :=
        hG.1 m none b.len newCap p m1 hwf hgrow
      obtain ⟨c1, hc1, hgen, hown, hext, hbnds⟩ := hcellSpec
      have hlenNew : b.len ≤ newCap := by omega
      have hdst : ∀ j, j < b.len → p.InBounds m1 j := by
        intro j hj
        exact hbnds j (by omega)
      have hdst0 : ∀ j, j < b.len → p.InBounds m1 (0 + j) :=
        fun j hj => by simpa using hdst j hj
      obtain ⟨m2', hwrite', hwf2, hframe2, _, hread2, hmeta2⟩ :=
        writeRange_spec (db := 0) (n := b.len) hwid hcon hwf1 hdst0
      have hm2 : m2' = m' := by
        injection hwrite'.symm.trans hwrite
      subst m2'
      have hread2' : ∀ j, j < b.len → p.Readable m' j :=
        fun j hj => by simpa using hread2 j hj
      obtain ⟨c2, hc2, hgen2, hext2, hown2, _href2, _hbor2⟩ := hmeta2 c1 hc1
      have hgenC : c2.gen = p.prov.gen := hgen2.trans hgen
      have hextC : c2.extent = newCap := hext2.trans hext
      have hownC : c2.owner ≠ .zig := by
        rw [hown2]
        exact hown
      refine ⟨hwf2, ?_, rfl⟩
      unfold BufferState.OwnerWF
      refine ⟨hlenNew, hnewMax, ?_⟩
      dsimp only
      exact ⟨hoff, hwid, hcon, hbor,
        ⟨c2, hc2, hgenC, hownC, hextC, hread2'⟩⟩

end Zjson.MemoryBridge
