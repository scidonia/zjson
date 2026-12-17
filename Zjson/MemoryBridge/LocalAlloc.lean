/-
The source-level Zig `malloc`/`free` allocator boundary over M1.

This module states the local allocator contract (`AllocOp.Admissible`), the
zero-length and overflow checks of `allocSlice`, the fault-free byte-copy loop
used by growth paths, and the `Scratch` growth/deinit protocol used by
`zigolean_dom.zig`.  The two-allocation `Sink.grow` rollback and `dumps.Buffer.ensure` are
modelled in `Zjson.MemoryBridge.BufferGrowth`.

Everything is over the M1 memory model: `malloc` issues a fresh `.zig` cell
with `refs = 0` and `borrows = 0`; `free` is M1's `free?`, which only removes a
zero-reference, zero-borrow `.zig` cell at offset zero.  The platform libc's
actual allocation semantics remain the explicit external assumption X5; the
Zig compiler remains X3.  No statement here claims the archived Zig binary or
the platform allocator.
-/
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Local allocation contract -/

/-- The one primitive the Zig local allocator uses, as a partial oracle. -/
structure AllocOp where
  alloc : Mem → Nat → Option (Ptr × Mem)

/-- The libc allocation contract at the M1 boundary: a successful allocation
returns a fresh, uninitialized, writable, unborrowed `.zig` cell of the
requested extent with zero references and borrows, leaves every other cell's
bytes or generation untouched, and preserves M1 well-formedness. -/
def AllocOp.Admissible (A : AllocOp) : Prop :=
  ∀ (m : Mem) (n : Nat) (p : Ptr) (m' : Mem),
    m.WF → A.alloc m n = some (p, m') →
      m'.WF ∧ p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
      m.cells p.prov.id = none ∧
      (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .zig ∧ c.extent = n ∧ c.refs = 0 ∧ c.borrows = 0) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      m'.gens p.prov.id = p.prov.gen ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.gens id = m.gens id)

/-- `free` as the source uses it: a void call whose precondition is the cell's
zero-reference, zero-borrow `.zig` state.  The model keeps the failure branch
as identity; the source-level theorems prove no failure is reached under the
scratch invariant. -/
def rawFree (m : Mem) (p : Ptr) : Mem :=
  match m.free? p with
  | .ok m' => m'
  | .error _ => m

theorem rawFree_of_cell {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hbor : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false) :
    m.free? p = .ok { (m.eraseCell p.prov.id) with freeList := p.prov.id :: m.freeList } ∧
      rawFree m p = { (m.eraseCell p.prov.id) with freeList := p.prov.id :: m.freeList } := by
  have hfree : m.free? p =
      .ok { (m.eraseCell p.prov.id) with freeList := p.prov.id :: m.freeList } := by
    exact (Mem.free?_eq_ok_iff hc).mpr ⟨hoff, hborp, hgen, hown, hrefs, hbor, rfl⟩
  exact ⟨hfree, by simp [rawFree, hfree]⟩

/-! ## Concrete libc allocator over M1 -/

/-- The concrete allocator model: M1 `alloc` at owner `.zig`. -/
def m1Alloc : AllocOp := { alloc := fun m n => some (m.alloc n .zig) }

theorem Mem.alloc_cells_other (m : Mem) (n : Nat) (owner : Owner) {id : AllocId}
    (hne : id ≠ (m.alloc n owner).1.prov.id) :
    (m.alloc n owner).2.cells id = m.cells id := by
  cases hfl : m.freeList with
  | nil =>
      have hp : (m.alloc n owner).1.prov.id = m.nextId := by
        simp [Mem.alloc, hfl]
      simp only [Mem.alloc, hfl]
      have hn : id ≠ m.nextId := by rw [hp] at hne; exact hne
      simp [hn]
  | cons fid rest =>
      have hp : (m.alloc n owner).1.prov.id = fid := by
        simp [Mem.alloc, hfl]
      simp only [Mem.alloc, hfl]
      have hn : id ≠ fid := by rw [hp] at hne; exact hne
      simp [hn]

theorem Mem.alloc_gens_self (m : Mem) (n : Nat) (owner : Owner) :
    (m.alloc n owner).2.gens (m.alloc n owner).1.prov.id =
      (m.alloc n owner).1.prov.gen := by
  cases hfl : m.freeList <;> simp [Mem.alloc, hfl]

theorem Mem.alloc_gens_other (m : Mem) (n : Nat) (owner : Owner) {id : AllocId}
    (hne : id ≠ (m.alloc n owner).1.prov.id) :
    (m.alloc n owner).2.gens id = m.gens id := by
  cases hfl : m.freeList with
  | nil =>
      have hp : (m.alloc n owner).1.prov.id = m.nextId := by simp [Mem.alloc, hfl]
      have hn : id ≠ m.nextId := by rw [hp] at hne; exact hne
      simp [Mem.alloc, hfl, hn]
  | cons fid rest =>
      have hp : (m.alloc n owner).1.prov.id = fid := by simp [Mem.alloc, hfl]
      have hn : id ≠ fid := by rw [hp] at hne; exact hne
      simp [Mem.alloc, hfl, hn]

theorem Mem.alloc_fresh_old {m : Mem} (hwf : m.WF) (n : Nat) (owner : Owner) :
    m.cells (m.alloc n owner).1.prov.id = none := by
  cases hfl : m.freeList with
  | nil =>
      have hp : (m.alloc n owner).1.prov.id = m.nextId := by simp [Mem.alloc, hfl]
      rw [hp]
      exact hwf.nextId_free
  | cons fid rest =>
      have hp : (m.alloc n owner).1.prov.id = fid := by simp [Mem.alloc, hfl]
      rw [hp]
      have hmem : fid ∈ m.freeList := by rw [hfl]; simp
      exact hwf.freeList_dead fid hmem

theorem Mem.alloc_cell_full (m : Mem) (n : Nat) (owner : Owner) :
    ∃ c : Cell, (m.alloc n owner).2.cells (m.alloc n owner).1.prov.id = some c ∧
      c.gen = (m.alloc n owner).1.prov.gen ∧ c.owner = owner ∧ c.extent = n ∧
      c.refs = 0 ∧ c.borrows = 0 := by
  cases hfl : m.freeList with
  | nil =>
      refine ⟨Cell.fresh 0 n owner, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Mem.alloc, hfl, Cell.fresh]
  | cons fid rest =>
      refine ⟨Cell.fresh (m.gens fid + 1) n owner, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Mem.alloc, hfl, Cell.fresh]

theorem m1Alloc_admissible : m1Alloc.Admissible := by
  intro m n p m' hwf h
  have hpair : (m.alloc n .zig) = (p, m') := by simpa [m1Alloc] using h
  have hp : p = (m.alloc n .zig).1 := (congrArg Prod.fst hpair).symm
  have hm' : m' = (m.alloc n .zig).2 := (congrArg Prod.snd hpair).symm
  rw [hp, hm']
  obtain ⟨c, hc, hgen, hown, hext, hrefs, hbor⟩ := Mem.alloc_cell_full m n .zig
  refine ⟨Mem.alloc_wf hwf n .zig, Mem.alloc_ptr_offset m n .zig,
    Mem.alloc_ptr_width m n .zig, Mem.alloc_ptr_not_const m n .zig,
    Mem.alloc_ptr_not_borrowed m n .zig, Mem.alloc_fresh_old hwf n .zig,
    ⟨c, hc, hgen, hown, hext, hrefs, hbor⟩, ?_, ?_, ?_⟩
  · intro id hid
    exact Mem.alloc_cells_other m n .zig hid
  · exact Mem.alloc_gens_self m n .zig
  · intro id hid
    exact Mem.alloc_gens_other m n .zig hid

/-! ## Slice allocation: zero length and overflow -/

/-- The 64-bit `usize` maximum used by the source's overflow checks. -/
def maxUsize : Nat := 18446744073709551615

/-- The result of one `allocSlice` call: a possibly-empty slice and the memory
after the call, or failure with the memory unchanged. -/
inductive SliceResult where
  | ok (ptr : Option Ptr) (len : Nat) (mem : Mem)
  | fail (mem : Mem)

/-- The source `allocSlice`: a zero-length slice names no allocation; a zero
element size or a `len * elemSize` overflow fails before `malloc`; otherwise
the local allocator is called once. -/
def sliceAlloc (A : AllocOp) (m : Mem) (elemSize len : Nat) : SliceResult :=
  if len = 0 then .ok none 0 m
  else if elemSize = 0 ∨ maxUsize / elemSize < len then .fail m
  else match A.alloc m (len * elemSize) with
    | some (p, m') => .ok (some p) len m'
    | none => .fail m

theorem sliceAlloc_zero (A : AllocOp) (m : Mem) (elemSize : Nat) :
    sliceAlloc A m elemSize 0 = .ok none 0 m := by
  simp [sliceAlloc]

theorem sliceAlloc_fail_unchanged {A : AllocOp} {m m' : Mem} {elemSize len : Nat}
    (h : sliceAlloc A m elemSize len = .fail m') : m' = m := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h <;> try rfl
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none =>
          simp only [ha] at h
          cases h <;> try rfl
      | some pm =>
          cases pm with
          | mk p m1 =>
              simp only [ha] at h
              cases h

theorem sliceAlloc_ok_spec {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {elemSize len : Nat} {ptr : Option Ptr}
    (hwf : m.WF) (h : sliceAlloc A m elemSize len = .ok ptr len m') :
    m'.WF ∧
      (ptr = none → len = 0 ∧ m' = m) ∧
      (∀ p : Ptr, ptr = some p →
        p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
        (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
          c.owner = .zig ∧ c.extent = len * elemSize ∧ c.refs = 0 ∧ c.borrows = 0) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id)) := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
    exact ⟨hwf, fun _ => ⟨rfl, rfl⟩, fun p hp => by cases hp⟩
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none =>
          simp only [ha] at h
          cases h
      | some pm =>
          cases pm with
          | mk p m1 =>
              simp only [ha] at h
              have hptr : ptr = some p := by injection h with h1 _ _; exact h1.symm
              have hm' : m' = m1 := by injection h with _ _ h3; exact h3.symm
              rw [hptr, hm']
              obtain ⟨hwf1, hoff, hwid, hcon, hbor, hfresh, hcell, hother, hgens, hgenso⟩ :=
                hA m (len * elemSize) p m1 hwf ha
              refine ⟨hwf1, ?_, ?_⟩
              · intro hnone; cases hnone
              · intro q hq
                cases hq
                exact ⟨hoff, hwid, hcon, hbor, hcell, hother⟩

/-! ## The byte-copy loop shared by growth paths -/

/-- One byte load from `src` and store into `dst`. -/
def copyStep (dst src : Ptr) (m : Mem) (i : Nat) : Except Fault Mem :=
  match src.load? m i with
  | .error f => .error f
  | .ok v => match dst.store? m i v with
    | .error f => .error f
    | .ok m' => .ok m'

/-- The copy loop of `zigolean_dumps.zig`'s `copyBytes`, over a fuel equal to
the remaining number of bytes. -/
def copyLoopAux (dst src : Ptr) (i n : Nat) (m : Mem) : Nat → Except Fault Mem
  | 0 => .ok m
  | k + 1 =>
      if i < n then
        match copyStep dst src m i with
        | .error f => .error f
        | .ok m' => copyLoopAux dst src (i + 1) n m' k
      else .ok m

def copyLoop (dst src : Ptr) (n : Nat) (m : Mem) : Except Fault Mem :=
  copyLoopAux dst src 0 n m n

theorem Ptr.load?_cells_eq {m m' : Mem} {p : Ptr} {i : Nat}
    (h : m'.cells p.prov.id = m.cells p.prov.id) :
    p.load? m' i = p.load? m i := by
  unfold Ptr.load?
  rw [h]

theorem Ptr.Readable.of_cells_eq {m m' : Mem} {p : Ptr} {i : Nat}
    (h : m'.cells p.prov.id = m.cells p.prov.id) (hr : p.Readable m i) :
    p.Readable m' i := by
  obtain ⟨c, hc, hg, hb, hi⟩ := hr
  exact ⟨c, by rw [h, hc], hg, hb, hi⟩

/-- The growth copy completes within its fuel when every source byte is
readable and every destination slot is in bounds; it preserves the source cell
and every other non-destination cell, preserves M1 well-formedness, and leaves
every destination slot in bounds. -/
theorem copyLoopAux_spec {dst src : Ptr} {i n k : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1)
    (hki : k + i = n)
    (hwf : m.WF)
    (hsrc : ∀ j, j < n → src.Readable m j)
    (hdst : ∀ j, j < n → dst.InBounds m j) :
    ∃ m' : Mem,
      copyLoopAux dst src i n m k = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' j) := by
  induction k generalizing i m with
  | zero =>
      refine ⟨m, rfl, hwf, fun _ _ => rfl, hdst⟩
  | succ k ih =>
      by_cases hlt : i < n
      · simp only [copyLoopAux, if_pos hlt]
        obtain ⟨v, hload⟩ := Ptr.readable_load (hsrc i hlt)
        have hdstW : dst.Writable m i := ⟨hconDst, hdst i hlt⟩
        obtain ⟨m1, hstore⟩ := Ptr.writable_store (v := v) hdstW
        have hstep : copyStep dst src m i = .ok m1 := by
          simp [copyStep, hload, hstore]
        simp only [hstep]
        have hsrc1 : ∀ j, j < n → src.Readable m1 j := by
          intro j hjn
          have hcells : m1.cells src.prov.id = m.cells src.prov.id := by
            have hne2 : src.prov.id ≠ dst.prov.id := fun h => hid h.symm
            exact Ptr.store_cells_other hstore (id := src.prov.id) hne2
          exact Ptr.Readable.of_cells_eq hcells (hsrc j hjn)
        have hdst1 : ∀ j, j < n → dst.InBounds m1 j := by
          intro j hjn
          exact Ptr.store_preserves_bounds hstore (hdst j hjn)
        have hrec := ih (i := i + 1) (m := m1) (by omega) (Ptr.store_wf hwf hstore) hsrc1 hdst1
        obtain ⟨m2, hloop, hwf2, hother2, hbnds2⟩ := hrec
        refine ⟨m2, hloop, hwf2, ?_, hbnds2⟩
        intro id hid2
        rw [hother2 id hid2]
        exact Ptr.store_cells_other hstore hid2
      · simp only [copyLoopAux, if_neg hlt]
        exact ⟨m, rfl, hwf, fun _ _ => rfl, hdst⟩

theorem copyLoop_spec {dst src : Ptr} {n : Nat} {m : Mem}
    (hid : dst.prov.id ≠ src.prov.id)
    (hwDst : dst.width = 1) (hconDst : dst.isConst = false)
    (hwSrc : src.width = 1)
    (hwf : m.WF)
    (hsrc : ∀ j, j < n → src.Readable m j)
    (hdst : ∀ j, j < n → dst.InBounds m j) :
    ∃ m' : Mem,
      copyLoop dst src n m = .ok m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ dst.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < n → dst.InBounds m' j) := by
  exact copyLoopAux_spec (i := 0) (k := n) hid hwDst hconDst hwSrc (by omega) hwf hsrc hdst

/-! ## Scratch growth and deinit -/

structure ScratchState where
  ptr : Option Ptr
  cap : Nat

def ScratchState.empty : ScratchState := ⟨none, 0⟩

/-- The inline frame capacity of `zigolean_dom.Scratch`. -/
def scratchInlineCap : Nat := 256

def ScratchState.residentCap (s : ScratchState) : Nat :=
  match s.ptr with
  | none => scratchInlineCap
  | some _ => s.cap

theorem ScratchState.eq_empty_of_ptr {s : ScratchState}
    (hp : s.ptr = none) (hc : s.cap = 0) : s = ScratchState.empty := by
  cases s with
  | mk ptr cap =>
      simp only [ScratchState.empty]
      simp at hp hc
      subst ptr
      subst cap
      rfl

theorem ScratchState.eq_mk_of_ptr {s : ScratchState} {p : Ptr}
    (hp : s.ptr = some p) : s = ⟨some p, s.cap⟩ := by
  cases s with
  | mk ptr cap =>
      simp at hp
      subst ptr
      rfl

/-- The scratch invariant: no pointer means the zero capacity inline state; a
heap pointer names a live zero-reference `.zig` allocation of the recorded
capacity, at least the inline size and within the `usize` maximum, with a
writable width-one unborrowed provenance. -/
def ScratchState.WF (s : ScratchState) (m : Mem) : Prop :=
  match s.ptr with
  | none => s.cap = 0
  | some p =>
      scratchInlineCap ≤ s.cap ∧ s.cap ≤ maxUsize ∧ p.offset = 0 ∧ p.width = 1 ∧
        p.isConst = false ∧ p.borrowed = false ∧
        ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
          c.owner = .zig ∧ c.extent = s.cap ∧ c.refs = 0 ∧ c.borrows = 0

theorem ScratchState.WF_none {s : ScratchState} {m : Mem}
    (h : s.WF m) (hp : s.ptr = none) : s.cap = 0 := by
  unfold ScratchState.WF at h
  rw [hp] at h
  exact h

theorem ScratchState.WF_some {s : ScratchState} {m : Mem} {p : Ptr}
    (h : s.WF m) (hp : s.ptr = some p) :
    scratchInlineCap ≤ s.cap ∧ s.cap ≤ maxUsize ∧ p.offset = 0 ∧ p.width = 1 ∧
      p.isConst = false ∧ p.borrowed = false ∧
      ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .zig ∧ c.extent = s.cap ∧ c.refs = 0 ∧ c.borrows = 0 := by
  unfold ScratchState.WF at h
  rw [hp] at h
  exact h

/-- The capacity doubling loop of `Scratch.ensure`, with a fuel bound. -/
def growCapAux : Nat → Nat → Nat → Option Nat
  | 0, cap, len => if cap < len then none else some cap
  | f + 1, cap, len =>
      if cap < len then
        if cap > maxUsize / 2 then none
        else growCapAux f (cap + cap) len
      else some cap

theorem growCapAux_some {f cap len c : Nat}
    (hpos : 0 < cap) (hmax : cap ≤ maxUsize) (hinv : len ≤ f + cap)
    (h : growCapAux f cap len = some c) :
    len ≤ c ∧ c ≤ maxUsize ∧ cap ≤ c := by
  induction f generalizing cap with
  | zero =>
      unfold growCapAux at h
      by_cases hlt : cap < len
      · simp [hlt] at h
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hmax, Nat.le_refl cap⟩
  | succ f ih =>
      unfold growCapAux at h
      by_cases hlt : cap < len
      · simp only [hlt, if_true] at h
        by_cases hov : cap > maxUsize / 2
        · simp [hov] at h
        · simp only [hov, if_false] at h
          have hdiv : maxUsize / 2 = 9223372036854775807 := by decide
          have hle : cap ≤ maxUsize / 2 := Nat.le_of_not_gt hov
          have hcap2max : cap + cap ≤ maxUsize := by
            rw [hdiv] at hle; omega
          have hinv2 : len ≤ f + (cap + cap) := by omega
          have hrec := ih (cap := cap + cap) (by omega) hcap2max hinv2 h
          exact ⟨hrec.1, hrec.2.1, Nat.le_trans (by omega) hrec.2.2⟩
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hmax, Nat.le_refl cap⟩

/-- The result of `Scratch.ensure`: a slot (inline `none` or heap pointer) and
the updated scratch and memory, or failure with memory unchanged. -/
inductive ScratchResult where
  | ok (slot : Option Ptr) (state : ScratchState) (mem : Mem)
  | fail (mem : Mem)

/-- The source `Scratch.ensure` body: reuse the current resident slice when it
fits; otherwise double a starting capacity until the request fits, allocate the
new cell, free the old heap cell if any, and publish the new pointer. -/
def scratchEnsure (A : AllocOp) (m : Mem) (s : ScratchState) (len : Nat) :
    ScratchResult :=
  if len ≤ s.residentCap then
    .ok s.ptr s m
  else
    let startCap := if s.cap = 0 then scratchInlineCap else s.cap
    match growCapAux (len + 1) startCap len with
    | none => .fail m
    | some nc =>
        match A.alloc m nc with
        | none => .fail m
        | some (p, m1) =>
            match s.ptr with
            | none => .ok (some p) ⟨some p, nc⟩ m1
            | some old => .ok (some p) ⟨some p, nc⟩ (rawFree m1 old)

/-- The source `Scratch.deinit`: free the heap cell if present and reset to the
empty inline state. -/
def scratchDeinit (m : Mem) (s : ScratchState) : ScratchState × Mem :=
  match s.ptr with
  | none => (ScratchState.empty, m)
  | some p => (ScratchState.empty, rawFree m p)

theorem scratchEnsure_fail_unchanged {A : AllocOp} {m m' : Mem} {s : ScratchState}
    {len : Nat} (h : scratchEnsure A m s len = .fail m') : m' = m := by
  unfold scratchEnsure at h
  by_cases hfit : len ≤ s.residentCap
  · rw [if_pos hfit] at h
    cases h
  · rw [if_neg hfit] at h
    dsimp only at h
    cases hg : growCapAux (len + 1) (if s.cap = 0 then scratchInlineCap else s.cap) len with
    | none => simp [hg] at h; exact h.symm
    | some nc =>
        simp only [hg] at h
        cases ha : A.alloc m nc with
        | none => simp [ha] at h; exact h.symm
        | some pm =>
            cases pm with
            | mk p m1 =>
                simp only [ha] at h
                cases hp : s.ptr <;> simp [hp] at h

/-- A successful `Scratch.ensure` preserves M1 well-formedness and the scratch
invariant, returns a slot within capacity at least `len`, and either reuses the
resident slice unchanged or installs a fresh `.zig` cell while freeing the old
heap cell.  Every unrelated cell is framed. -/
theorem scratchEnsure_ok_spec {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {s s' : ScratchState} {len : Nat} {slot : Option Ptr}
    (hwf : m.WF) (hswf : s.WF m)
    (h : scratchEnsure A m s len = .ok slot s' m') :
    m'.WF ∧ s'.WF m' ∧
      ((slot = none ∧ s.ptr = none ∧ s' = s ∧ m' = m ∧ len ≤ scratchInlineCap) ∨
       (∃ p : Ptr, slot = some p ∧ s' = ⟨some p, s'.cap⟩ ∧ len ≤ s'.cap ∧
        s'.cap ≤ maxUsize ∧
        (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
          c.owner = .zig ∧ c.extent = s'.cap ∧ c.refs = 0 ∧ c.borrows = 0) ∧
        ((s.ptr = some p ∧ s' = s ∧ m' = m) ∨
         (s.ptr ≠ some p ∧
           match s.ptr with
           | none => ∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id
           | some old =>
               old.prov.id ≠ p.prov.id ∧ m'.cells old.prov.id = none ∧
               ∀ id : AllocId, id ≠ old.prov.id → id ≠ p.prov.id →
                 m'.cells id = m.cells id)))) := by
  unfold scratchEnsure at h
  by_cases hfit : len ≤ s.residentCap
  · rw [if_pos hfit] at h
    cases h
    cases hs : s.ptr with
    | none =>
        have hcap0 : s.cap = 0 := ScratchState.WF_none hswf hs
        have hrc : s.residentCap = scratchInlineCap := by simp [ScratchState.residentCap, hs]
        refine ⟨hwf, hswf, Or.inl ⟨rfl, rfl, rfl, rfl, by simpa [hrc] using hfit⟩⟩
    | some p =>
        have hswf' := ScratchState.WF_some hswf hs
        obtain ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext,
          hrefs, hbors⟩ := hswf'
        have hrc : s.residentCap = s.cap := by simp [ScratchState.residentCap, hs]
        refine ⟨hwf, hswf, Or.inr ?_⟩
        refine ⟨p, rfl, ScratchState.eq_mk_of_ptr hs, ?_, hmax,
          ⟨c, hc, hgen, hown, hext, hrefs, hbors⟩, ?_⟩
        · simpa [hrc] using hfit
        · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [if_neg hfit] at h
    dsimp only at h
    cases hg : growCapAux (len + 1) (if s.cap = 0 then scratchInlineCap else s.cap) len with
    | none => simp [hg] at h
    | some nc =>
        simp only [hg] at h
        cases ha : A.alloc m nc with
        | none => simp [ha] at h
        | some pm =>
            cases pm with
            | mk p m1 =>
                simp only [ha] at h
                obtain ⟨hwf1, hoff, hwid, hcon, hbor, hfresh,
                  ⟨newc, hnewc, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩,
                  hother, hgens, hgenso⟩ := hA m nc p m1 hwf ha
                cases hs : s.ptr with
                | none =>
                    simp only [hs] at h
                    have hslot : slot = some p := by injection h with h1 _ _; exact h1.symm
                    have hs'eq : s' = ⟨some p, nc⟩ := by injection h with _ h2 _; exact h2.symm
                    have hm'eq : m' = m1 := by injection h with _ _ h3; exact h3.symm
                    rw [hslot, hs'eq, hm'eq]
                    have hcap0 : s.cap = 0 := ScratchState.WF_none hswf hs
                    have hrc : s.residentCap = scratchInlineCap := by
                      simp [ScratchState.residentCap, hs]
                    have hlenGt : scratchInlineCap < len := by
                      have hnot : ¬ len ≤ scratchInlineCap := by simpa [hrc] using hfit
                      omega
                    have hstart : (if s.cap = 0 then scratchInlineCap else s.cap) =
                        scratchInlineCap := by simp [hcap0]
                    have hg' : growCapAux (len + 1) scratchInlineCap len = some nc := by
                      simpa [hstart] using hg
                    obtain ⟨hlen, hncMax, hgeCap⟩ := growCapAux_some (f := len + 1)
                      (cap := scratchInlineCap) (len := len) (c := nc)
                      (by decide) (by decide) (by omega) hg'
                    refine ⟨hwf1, ?_, Or.inr ?_⟩
                    · change scratchInlineCap ≤ nc ∧ nc ≤ maxUsize ∧ p.offset = 0 ∧
                          p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
                          ∃ c : Cell, m1.cells p.prov.id = some c ∧
                            c.gen = p.prov.gen ∧ c.owner = .zig ∧
                            c.extent = nc ∧ c.refs = 0 ∧ c.borrows = 0
                      exact ⟨hgeCap, hncMax, hoff, hwid, hcon, hbor,
                        ⟨newc, hnewc, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩⟩
                    · refine ⟨p, rfl, rfl, hlen, hncMax,
                        ⟨newc, hnewc, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩, Or.inr ?_⟩
                      refine ⟨?_, ?_⟩
                      · simp [hs]
                      · simp [hs]
                        exact hother
                | some old =>
                    simp only [hs] at h
                    have hslot : slot = some p := by injection h with h1 _ _; exact h1.symm
                    have hs'eq : s' = ⟨some p, nc⟩ := by injection h with _ h2 _; exact h2.symm
                    have hm'eq : m' = rawFree m1 old := by
                      injection h with _ _ h3; exact h3.symm
                    rw [hslot, hs'eq, hm'eq]
                    have hswf' := ScratchState.WF_some hswf hs
                    obtain ⟨hgeOld, hmaxOld, hoffOld, hwidOld, hconOld, hborOld,
                      oldc, hcold, hgenOld, hownOld, hextOld, hrefsOld, hborsOld⟩ := hswf'
                    have hgeOld256 : 256 ≤ s.cap := by simpa [scratchInlineCap] using hgeOld
                    have hcapNe : s.cap ≠ 0 := by omega
                    have hrc : s.residentCap = s.cap := by
                      simp [ScratchState.residentCap, hs]
                    have hlenGt : s.cap < len := by
                      have hnot : ¬ len ≤ s.cap := by simpa [hrc] using hfit
                      omega
                    have hstart : (if s.cap = 0 then scratchInlineCap else s.cap) = s.cap := by
                      simp [hcapNe]
                    have hg' : growCapAux (len + 1) s.cap len = some nc := by
                      simpa [hstart] using hg
                    obtain ⟨hlen, hncMax, hcapLeNc⟩ := growCapAux_some (f := len + 1)
                      (cap := s.cap) (len := len) (c := nc)
                      (by omega) hmaxOld (by omega) hg'
                    have hnewOld : old.prov.id ≠ p.prov.id := by
                      intro hEq
                      have hEq' : p.prov.id = old.prov.id := hEq.symm
                      have hnone := hfresh
                      rw [hEq', hcold] at hnone
                      cases hnone
                    have hcold1 : m1.cells old.prov.id = some oldc := by
                      rw [hother old.prov.id hnewOld]
                      exact hcold
                    have hfree := rawFree_of_cell hcold1 hgenOld hownOld hrefsOld hborsOld
                      hoffOld hborOld
                    have hwf2 : (rawFree m1 old).WF := by
                      rw [hfree.2]
                      exact Mem.free_wf hwf1 hfree.1
                    have hnewc2 : (rawFree m1 old).cells p.prov.id = some newc := by
                      rw [hfree.2]
                      rw [Mem.free_other hfree.1 (id := p.prov.id) (by intro hEq; exact hnewOld hEq.symm)]
                      exact hnewc
                    have hdead : (rawFree m1 old).cells old.prov.id = none := by
                      rw [hfree.2]
                      exact Mem.free_kills hfree.1
                    have hother2 : ∀ id : AllocId, id ≠ old.prov.id → id ≠ p.prov.id →
                        (rawFree m1 old).cells id = m.cells id := by
                      intro id hidOld hidNew
                      rw [hfree.2]
                      rw [Mem.free_other hfree.1 (id := id) hidOld]
                      exact hother id hidNew
                    have hsne : s.ptr ≠ some p := by
                      intro hsp
                      rw [hs] at hsp
                      have : old = p := Option.some.inj hsp
                      exact hnewOld (by rw [this])
                    have hgeNew : scratchInlineCap ≤ nc := by
                      have hcap256 : 256 ≤ s.cap := by simpa [scratchInlineCap] using hgeOld
                      have hge256 : 256 ≤ nc := by omega
                      simpa [scratchInlineCap] using hge256
                    refine ⟨hwf2, ?_, Or.inr ?_⟩
                    · change scratchInlineCap ≤ nc ∧ nc ≤ maxUsize ∧ p.offset = 0 ∧
                          p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
                          ∃ c : Cell, (rawFree m1 old).cells p.prov.id = some c ∧
                            c.gen = p.prov.gen ∧ c.owner = .zig ∧
                            c.extent = nc ∧ c.refs = 0 ∧ c.borrows = 0
                      exact ⟨hgeNew, hncMax, hoff, hwid, hcon, hbor,
                        ⟨newc, hnewc2, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩⟩
                    · refine ⟨p, rfl, rfl, hlen, hncMax,
                        ⟨newc, hnewc2, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩, Or.inr ?_⟩
                      refine ⟨?_, ?_⟩
                      · intro hEq
                        apply hsne
                        rw [hs]
                        exact hEq
                      · simp only [hs]
                        exact ⟨hnewOld, hdead, hother2⟩

theorem scratchDeinit_spec {m m' : Mem} {s s' : ScratchState}
    (hwf : m.WF) (hswf : s.WF m)
    (h : scratchDeinit m s = (s', m')) :
    m'.WF ∧ s' = ScratchState.empty ∧ s'.WF m' ∧
      (match s.ptr with
       | none => m' = m ∧ s = ScratchState.empty
       | some p =>
           s.cap ≤ maxUsize ∧
           (∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
             c.owner = .zig ∧ c.extent = s.cap ∧ c.refs = 0 ∧ c.borrows = 0) ∧
           m'.cells p.prov.id = none ∧
           ∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) := by
  unfold scratchDeinit at h
  cases hs : s.ptr with
  | none =>
      have hs' : s' = ScratchState.empty := by
        simpa [scratchDeinit, hs] using (congrArg Prod.fst h).symm
      have hm' : m' = m := by
        simpa [scratchDeinit, hs] using (congrArg Prod.snd h).symm
      rw [hs', hm']
      have hcap0 : s.cap = 0 := ScratchState.WF_none hswf hs
      exact ⟨hwf, rfl, by simp [ScratchState.WF, ScratchState.empty],
        by simp [hs, hcap0, ScratchState.eq_empty_of_ptr hs hcap0]⟩
  | some p =>
      have hs' : s' = ScratchState.empty := by
        simpa [scratchDeinit, hs] using (congrArg Prod.fst h).symm
      have hm' : m' = rawFree m p := by
        simpa [scratchDeinit, hs] using (congrArg Prod.snd h).symm
      have hswf' := ScratchState.WF_some hswf hs
      obtain ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext,
        hrefs, hbors⟩ := hswf'
      rw [hs', hm']
      have hfree := rawFree_of_cell hc hgen hown hrefs hbors hoff hbor
      have hwf' : (rawFree m p).WF := by
        rw [hfree.2]; exact Mem.free_wf hwf hfree.1
      have hdead : (rawFree m p).cells p.prov.id = none := by
        rw [hfree.2]; exact Mem.free_kills hfree.1
      have hother : ∀ id : AllocId, id ≠ p.prov.id → (rawFree m p).cells id = m.cells id := by
        intro id hid
        rw [hfree.2]
        exact Mem.free_other hfree.1 (id := id) hid
      refine ⟨hwf', rfl, by simp [ScratchState.WF, ScratchState.empty], ?_⟩
      simp only [hs]
      exact ⟨hmax, ⟨c, hc, hgen, hown, hext, hrefs, hbors⟩, hdead, hother⟩

end Zjson.MemoryBridge
