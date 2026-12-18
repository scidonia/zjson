/-
Allocation-frame rollback over the M1 memory model.

An allocation frame records the pointers allocated in a frame in reverse
allocation order.  Rolling back walks that list with the local `rawFree`
primitive, which frees each cell through M1's `Mem.free?` and leaves a
tombstone on the free list.  A cell is freeable when the pointer names a live
`.zig` cell with no references, borrows, offset, or borrow marker.

The rollback laws prove that freeing a list of distinct freeable pointers keeps
`Mem.WF`, removes exactly the framed cells, and preserves every cell outside the
frame.  The allocator corollaries instantiate the admissible local allocator
and the slice allocator, and a concrete two-allocation witness keeps a
non-frame cell alive.
-/
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

structure AllocFrame where
  ptrs : List Ptr

namespace AllocFrame

def empty : AllocFrame := { ptrs := [] }

def push (f : AllocFrame) (p : Ptr) : AllocFrame :=
  { ptrs := p :: f.ptrs }

def rollback (f : AllocFrame) (m : Mem) : Mem :=
  f.ptrs.foldl (fun m p => rawFree m p) m

/-- A pointer whose cell is live, matches its generation, is owned by the Zig
allocator, has no references or borrows, and names the start of the cell. -/
def Freeable (m : Mem) (p : Ptr) : Prop :=
  ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    c.owner = .zig ∧ c.refs = 0 ∧ c.borrows = 0 ∧
    p.offset = 0 ∧ p.borrowed = false

theorem rollback_cons (f : AllocFrame) (p : Ptr) (m : Mem) :
    (f.push p).rollback m = f.rollback (rawFree m p) := rfl

private theorem rawFree_freeable_eq {m : Mem} {p : Ptr}
    (h : Freeable m p) :
    m.free? p = .ok { (m.eraseCell p.prov.id) with
        freeList := p.prov.id :: m.freeList } ∧
      rawFree m p = { (m.eraseCell p.prov.id) with
        freeList := p.prov.id :: m.freeList } := by
  obtain ⟨c, hc, hgen, hown, hrefs, hbor, hoff, hborp⟩ := h
  exact rawFree_of_cell hc hgen hown hrefs hbor hoff hborp

private theorem freeable_of_alloc {m : Mem} {extent : Nat} :
    Freeable (m.alloc extent .zig).2 (m.alloc extent .zig).1 := by
  obtain ⟨c, hc, hgen, hown, -, hrefs, hbor⟩ :=
    Mem.alloc_cell_full m extent .zig
  exact ⟨c, hc, hgen, hown, hrefs, hbor,
    Mem.alloc_ptr_offset m extent .zig,
    Mem.alloc_ptr_not_borrowed m extent .zig⟩

private theorem freeable_alloc_other {m : Mem} {extent : Nat} {q : Ptr}
    (hq : Freeable m q)
    (hne : q.prov.id ≠ (m.alloc extent .zig).1.prov.id) :
    Freeable (m.alloc extent .zig).2 q := by
  obtain ⟨c, hc, hgen, hown, hrefs, hbor, hoff, hborp⟩ := hq
  refine ⟨c, ?_, hgen, hown, hrefs, hbor, hoff, hborp⟩
  rw [Mem.alloc_cells_other m extent .zig hne]
  exact hc

private theorem foldl_rawFree_spec :
    ∀ (ps : List Ptr) (m : Mem),
      m.WF →
      (ps.map (fun p => p.prov.id)).Nodup →
      (∀ p ∈ ps, Freeable m p) →
      (ps.foldl (fun acc p => rawFree acc p) m).WF ∧
      (∀ p ∈ ps,
        (ps.foldl (fun acc p => rawFree acc p) m).cells p.prov.id = none) ∧
      (∀ id, id ∉ ps.map (fun p => p.prov.id) →
        (ps.foldl (fun acc p => rawFree acc p) m).cells id = m.cells id) := by
  intro ps
  induction ps with
  | nil =>
      intro m hwf _ _
      refine ⟨hwf, ?_, ?_⟩
      · intro p hp
        cases hp
      · intro id _
        rfl
  | cons p rest ih =>
      intro m hwf hnd hfree
      simp only [List.map_cons] at hnd
      obtain ⟨hpNot, hndRest⟩ := List.nodup_cons.mp hnd
      obtain ⟨hfreeOk, hraw⟩ := rawFree_freeable_eq
        (hfree p (by simp))
      let m1 := rawFree m p
      have hwf1 : m1.WF := by
        rw [show m1 = rawFree m p from rfl, hraw]
        exact Mem.free_wf hwf hfreeOk
      have hcellNone : m1.cells p.prov.id = none := by
        rw [show m1 = rawFree m p from rfl, hraw]
        simp
      have hother : ∀ id, id ≠ p.prov.id → m1.cells id = m.cells id := by
        intro id hid
        rw [show m1 = rawFree m p from rfl, hraw]
        simp [hid]
      have hfreeRest : ∀ q ∈ rest, Freeable m1 q := by
        intro q hq
        obtain ⟨cq, hcq, hgenq, hownq, hrefsq, hborq, hoffq, hborpq⟩ :=
          hfree q (List.mem_cons_of_mem p hq)
        have hqid : q.prov.id ∈ rest.map (fun q => q.prov.id) :=
          List.mem_map_of_mem hq
        have hne : q.prov.id ≠ p.prov.id := by
          intro he
          exact hpNot (he ▸ hqid)
        refine ⟨cq, ?_, hgenq, hownq, hrefsq, hborq, hoffq, hborpq⟩
        rw [hother q.prov.id hne]
        exact hcq
      have hrec := ih m1 hwf1 hndRest hfreeRest
      refine ⟨?_, ?_, ?_⟩
      · change (rest.foldl (fun acc p => rawFree acc p) m1).WF
        exact hrec.1
      · intro q hq
        rcases List.mem_cons.mp hq with hqp | hq
        · subst q
          change (rest.foldl (fun acc p => rawFree acc p) m1).cells p.prov.id = none
          have hpres := hrec.2.2 p.prov.id hpNot
          rw [hpres, hcellNone]
        · exact hrec.2.1 q hq
      · intro id hid
        have hne : id ≠ p.prov.id := by
          intro he
          exact hid (by
            simp only [List.map_cons, List.mem_cons]
            exact Or.inl he)
        have hrestNot : id ∉ rest.map (fun q => q.prov.id) := by
          intro hm
          exact hid (by
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr hm)
        change (rest.foldl (fun acc p => rawFree acc p) m1).cells id = m.cells id
        rw [hrec.2.2 id hrestNot, hother id hne]

theorem rollback_wf {m : Mem} {f : AllocFrame}
    (hwf : m.WF)
    (hnd : (f.ptrs.map (fun p => p.prov.id)).Nodup)
    (hfree : ∀ p ∈ f.ptrs, Freeable m p) :
    (f.rollback m).WF ∧
      (∀ p ∈ f.ptrs, (f.rollback m).cells p.prov.id = none) ∧
      (∀ id, id ∉ f.ptrs.map (fun p => p.prov.id) →
        (f.rollback m).cells id = m.cells id) := by
  have h := foldl_rawFree_spec f.ptrs m hwf hnd hfree
  simpa [AllocFrame.rollback] using h

theorem alloc_push_rollback
    {A : AllocOp} (hA : A.Admissible) {m m' : Mem} {n : Nat} {p : Ptr}
    (hwf : m.WF) (h : A.alloc m n = some (p, m')) :
    let m'' := (AllocFrame.empty.push p).rollback m'
    m''.WF ∧
      m''.cells p.prov.id = none ∧
      (∀ id, id ≠ p.prov.id →
        m''.cells id = m'.cells id ∧ m''.cells id = m.cells id) ∧
      m''.freeList = p.prov.id :: m'.freeList := by
  obtain ⟨hwf', hoff, -, -, hbor, -, hcell, hother, -, -⟩ := hA m n p m' hwf h
  obtain ⟨c, hc, hgen, hown, -, hrefs, hborrows⟩ := hcell
  have hfreeable : Freeable m' p :=
    ⟨c, hc, hgen, hown, hrefs, hborrows, hoff, hbor⟩
  have hnd : (((AllocFrame.empty.push p).ptrs).map
      (fun q => q.prov.id)).Nodup := by
    simp [AllocFrame.empty, AllocFrame.push]
  have hfree : ∀ q ∈ (AllocFrame.empty.push p).ptrs, Freeable m' q := by
    intro q hq
    simp only [AllocFrame.empty, AllocFrame.push, List.mem_singleton] at hq
    subst q
    exact hfreeable
  have hroll := rollback_wf (m := m') (f := AllocFrame.empty.push p)
    hwf' hnd hfree
  have hpMem : p ∈ (AllocFrame.empty.push p).ptrs := by
    simp [AllocFrame.empty, AllocFrame.push]
  have hfreeList : ((AllocFrame.empty.push p).rollback m').freeList =
      p.prov.id :: m'.freeList := by
    change (rawFree m' p).freeList = p.prov.id :: m'.freeList
    rw [(rawFree_freeable_eq hfreeable).2]
  refine ⟨hroll.1, hroll.2.1 p hpMem, ?_, hfreeList⟩
  intro id hid
  have hmemNot : id ∉ (AllocFrame.empty.push p).ptrs.map
      (fun q => q.prov.id) := by
    simp [AllocFrame.empty, AllocFrame.push, hid]
  have hpres := hroll.2.2 id hmemNot
  exact ⟨hpres, hpres.trans (hother id hid)⟩

theorem m1Alloc_push_rollback {m : Mem} {n : Nat} (hwf : m.WF) :
    let p := (m.alloc n .zig).1
    let m' := (m.alloc n .zig).2
    let m'' := (AllocFrame.empty.push p).rollback m'
    m''.WF ∧ m''.cells p.prov.id = none ∧
      (∀ id, id ≠ p.prov.id → m''.cells id = m.cells id) := by
  have h := alloc_push_rollback (A := m1Alloc) m1Alloc_admissible
    (m := m) (m' := (m.alloc n .zig).2) (n := n)
    (p := (m.alloc n .zig).1) hwf rfl
  exact ⟨h.1, h.2.1, fun id hid => (h.2.2.1 id hid).2⟩

theorem sliceAlloc_rollback
    {m m' : Mem} {elemSize len : Nat} {p : Ptr}
    (hwf : m.WF)
    (h : sliceAlloc m1Alloc m elemSize len = .ok (some p) len m') :
    let m'' := (AllocFrame.empty.push p).rollback m'
    m''.WF ∧ m''.cells p.prov.id = none ∧
      (∀ id, id ≠ p.prov.id → m''.cells id = m.cells id) := by
  obtain ⟨hwf', -, hptr⟩ := sliceAlloc_ok_spec m1Alloc_admissible hwf h
  obtain ⟨hoff, -, -, hbor, hcell, hother⟩ := hptr p rfl
  obtain ⟨c, hc, hgen, hown, -, hrefs, hborrows⟩ := hcell
  have hfreeable : Freeable m' p :=
    ⟨c, hc, hgen, hown, hrefs, hborrows, hoff, hbor⟩
  have hnd : (((AllocFrame.empty.push p).ptrs).map
      (fun q => q.prov.id)).Nodup := by
    simp [AllocFrame.empty, AllocFrame.push]
  have hfree : ∀ q ∈ (AllocFrame.empty.push p).ptrs, Freeable m' q := by
    intro q hq
    simp only [AllocFrame.empty, AllocFrame.push, List.mem_singleton] at hq
    subst q
    exact hfreeable
  have hroll := rollback_wf (m := m') (f := AllocFrame.empty.push p)
    hwf' hnd hfree
  have hpMem : p ∈ (AllocFrame.empty.push p).ptrs := by
    simp [AllocFrame.empty, AllocFrame.push]
  refine ⟨hroll.1, hroll.2.1 p hpMem, ?_⟩
  intro id hid
  have hmemNot : id ∉ (AllocFrame.empty.push p).ptrs.map
      (fun q => q.prov.id) := by
    simp [AllocFrame.empty, AllocFrame.push, hid]
  exact (hroll.2.2 id hmemNot).trans (hother id hid)

/-! ## Concrete rollback witness -/

theorem witness_allocFrame_rollback_nonvacuous :
    let m0 : Mem := (Mem.empty.alloc 8 .cpython).2
    let p1 : Ptr := (m0.alloc 4 .zig).1
    let m1 : Mem := (m0.alloc 4 .zig).2
    let p2 : Ptr := (m1.alloc 2 .zig).1
    let m2 : Mem := (m1.alloc 2 .zig).2
    let f : AllocFrame := (AllocFrame.empty.push p1).push p2
    m2.WF ∧ (f.rollback m2).WF ∧
      (f.rollback m2).cells p1.prov.id = none ∧
      (f.rollback m2).cells p2.prov.id = none ∧
      (f.rollback m2).cells 0 = m2.cells 0 ∧
      m2.cells 0 ≠ none := by
  let m0 : Mem := (Mem.empty.alloc 8 .cpython).2
  let p1 : Ptr := (m0.alloc 4 .zig).1
  let m1 : Mem := (m0.alloc 4 .zig).2
  let p2 : Ptr := (m1.alloc 2 .zig).1
  let m2 : Mem := (m1.alloc 2 .zig).2
  let f : AllocFrame := (AllocFrame.empty.push p1).push p2
  have hm0wf : m0.WF := Mem.alloc_wf Mem.empty_WF 8 .cpython
  have hm1wf : m1.WF := Mem.alloc_wf hm0wf 4 .zig
  have hm2wf : m2.WF := Mem.alloc_wf hm1wf 2 .zig
  have hp1id : p1.prov.id = 1 := by
    simp [p1, m1, m0, Mem.alloc, Mem.empty]
  have hp2id : p2.prov.id = 2 := by
    simp [p2, m2, m1, m0, Mem.alloc, Mem.empty]
  have hf1 : Freeable m1 p1 := freeable_of_alloc
  have hf1' : Freeable m2 p1 := by
    apply freeable_alloc_other hf1
    change p1.prov.id ≠ p2.prov.id
    rw [hp1id, hp2id]
    decide
  have hf2 : Freeable m2 p2 := freeable_of_alloc
  have hnd : (f.ptrs.map (fun p => p.prov.id)).Nodup := by
    simp [f, AllocFrame.empty, AllocFrame.push, hp1id, hp2id]
  have hfree : ∀ p ∈ f.ptrs, Freeable m2 p := by
    intro p hp
    have hp' : p = p2 ∨ p = p1 := by
      simpa [f, AllocFrame.empty, AllocFrame.push] using hp
    rcases hp' with rfl | rfl
    · exact hf2
    · exact hf1'
  have hroll := rollback_wf (m := m2) (f := f) hm2wf hnd hfree
  have hp1mem : p1 ∈ f.ptrs := by
    simp [f, AllocFrame.empty, AllocFrame.push]
  have hp2mem : p2 ∈ f.ptrs := by
    simp [f, AllocFrame.empty, AllocFrame.push]
  have hnot0 : 0 ∉ f.ptrs.map (fun p => p.prov.id) := by
    simp [f, AllocFrame.empty, AllocFrame.push, hp1id, hp2id]
  have hc0pres := hroll.2.2 0 hnot0
  have hc0m0 : m0.cells 0 = some (Cell.fresh 0 8 .cpython) := by
    simp [m0, Mem.alloc, Mem.empty, Cell.fresh]
  have hc0 : m2.cells 0 = some (Cell.fresh 0 8 .cpython) := by
    simp [m2, m1, m0, Mem.alloc, Mem.empty, Cell.fresh]
  exact ⟨hm2wf, hroll.1, hroll.2.1 p1 hp1mem, hroll.2.1 p2 hp2mem,
    hc0pres, by rw [hc0]; simp⟩

#print axioms AllocFrame.rollback_cons
#print axioms AllocFrame.rollback_wf
#print axioms AllocFrame.alloc_push_rollback
#print axioms AllocFrame.m1Alloc_push_rollback
#print axioms AllocFrame.sliceAlloc_rollback
#print axioms witness_allocFrame_rollback_nonvacuous

end AllocFrame

end Zjson.MemoryBridge
