/-
The M1 memory model of the Zig fast path: allocation identity with a
generation, byte storage with an initialisation map, ownership tags,
reference counting and borrows, the load and store faults, a machine with a
bounds-based safety invariant, and the two compatibility bridges to the Z0
heap model and the CPython invocation image.

The model is a description of the memory discipline the fast path needs. It
says nothing about the shipped Zig source, about CPython's allocator, or about
the platform allocator: those obligations are separate.
-/

import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.MemSafe
import Zjson.CPython.Refcount

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.Theory.ZigSubset.MemoryModel

open Zjson.Core (AllocId SliceDesc PtrDesc)

/-! ## The vocabulary -/

/-- Who answers for an allocation's lifetime. -/
inductive Owner where
  | zig
  | cpython
  | borrowed
deriving DecidableEq, Repr

/-- A pointer's provenance: the allocation identity it came from and the
generation that identity carried when the pointer was made. -/
structure Prov where
  id : AllocId
  gen : Nat
deriving DecidableEq, Repr

/-- A live allocation. -/
structure Cell where
  gen : Nat
  extent : Nat
  bytes : Nat → UInt8
  init : Nat → Bool
  refs : Nat
  borrows : Nat
  owner : Owner

namespace Cell

def toAlloc (c : Cell) : Zjson.Semantics.Model.Alloc :=
  ⟨c.extent, c.bytes, c.init⟩

def fresh (gen extent : Nat) (owner : Owner) : Cell :=
  ⟨gen, extent, fun _ => 0, fun _ => false, 0, 0, owner⟩

/-- The little-endian natural of `n` bytes at `base`, the model's own byte
assembly, so an M1 load and a Z0 read return the same term. -/
def bytesNat (c : Cell) (base n : Nat) : Nat :=
  Zjson.Semantics.Model.Ptr.bytesNat c.toAlloc base n

/-- Write the low `n` bytes of `v` at `base`, little-endian, initializing
every byte of the range; other bytes and flags are untouched. -/
def writeBytes (c : Cell) (base v n : Nat) : Cell :=
  { c with
    bytes := fun j =>
      if j < base + n ∧ base ≤ j then
        UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
      else c.bytes j
    init := fun j => if j < base + n ∧ base ≤ j then true else c.init j }

theorem writeBytes_gen (c : Cell) (base v n : Nat) : (c.writeBytes base v n).gen = c.gen :=
  rfl

theorem writeBytes_extent (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).extent = c.extent := rfl

theorem writeBytes_init_self {n : Nat} (hn : 0 < n) (c : Cell) (base v : Nat) :
    (c.writeBytes base v n).init base = true := by
  have hlt : base < base + n := by omega
  simp [Cell.writeBytes, hlt]

theorem writeBytes_init_range (c : Cell) (base v : Nat) {n : Nat} {k : Nat}
    (hk : k < n) : (c.writeBytes base v n).init (base + k) = true := by
  have hlt : base + k < base + n := by omega
  simp [Cell.writeBytes, hlt]

theorem writeBytes_bytes_self {n : Nat} (hn : 0 < n) (c : Cell) (base v : Nat) :
    (c.writeBytes base v n).bytes base = UInt8.ofNat v := by
  have hlt : base < base + n := by omega
  simp [Cell.writeBytes, hlt]

theorem bytesNat_one (c : Cell) (base : Nat) :
    c.bytesNat base 1 = (c.bytes base).toNat := by
  simp [Cell.bytesNat, Cell.toAlloc, Zjson.Semantics.Model.Ptr.bytesNat]

end Cell

/-- The memory: cells, the generation map that survives freeing, the next
unissued identity, and the LIFO free list. -/
structure Mem where
  cells : AllocId → Option Cell
  gens : AllocId → Nat
  nextId : Nat
  freeList : List AllocId

namespace Mem

def empty : Mem := ⟨fun _ => none, fun _ => 0, 0, []⟩

end Mem

/-- An M1 pointer: provenance, byte offset, element width, constness, and
whether the value is a borrowed view. -/
structure Ptr where
  prov : Prov
  offset : Nat
  width : Nat
  isConst : Bool
  borrowed : Bool
deriving DecidableEq, Repr

namespace Ptr

/-- The identity is present with the pointer's generation. -/
def Live (p : Ptr) (m : Mem) : Prop :=
  ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen

/-- Element `i`'s byte range is storage. -/
def InBounds (p : Ptr) (m : Mem) (i : Nat) : Prop :=
  ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    p.offset + i * p.width + p.width ≤ c.extent

/-- Every byte of element `i` is initialized. -/
def Initialized (p : Ptr) (m : Mem) (i : Nat) : Prop :=
  ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    ∀ k, k < p.width → c.init (p.offset + i * p.width + k) = true

/-- Element `i` is in bounds and fully initialized. -/
def Readable (p : Ptr) (m : Mem) (i : Nat) : Prop :=
  ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    p.offset + i * p.width + p.width ≤ c.extent ∧
    ∀ k, k < p.width → c.init (p.offset + i * p.width + k) = true

/-- A non-const pointer whose element `i` is in bounds. -/
def Writable (p : Ptr) (m : Mem) (i : Nat) : Prop :=
  p.isConst = false ∧ p.InBounds m i

def asBorrowed (p : Ptr) : Ptr := { p with borrowed := true }

end Ptr

/-! ## Faults, the Z0 heap image, and well-formedness -/

/-- The memory faults of the M1 model: the model's four byte faults, then the
lifetime faults unique to this model. -/
inductive Fault where
  | deadAllocation
  | outOfBounds
  | uninitializedRead
  | readOnlyWrite
  | staleProv
  | stillOwned
  | stillBorrowed
  | foreignFree
  | invalidFree
  | doubleFree
  | overRelease
deriving DecidableEq, Repr

namespace Fault

def ofMemFault : Zjson.Semantics.Model.MemFault → Fault
  | .deadAllocation => .deadAllocation
  | .outOfBounds => .outOfBounds
  | .uninitializedRead => .uninitializedRead
  | .readOnlyWrite => .readOnlyWrite

def toMemFault? : Fault → Option Zjson.Semantics.Model.MemFault
  | .deadAllocation => some .deadAllocation
  | .outOfBounds => some .outOfBounds
  | .uninitializedRead => some .uninitializedRead
  | .readOnlyWrite => some .readOnlyWrite
  | _ => none

theorem toMemFault?_ofMemFault (f : Zjson.Semantics.Model.MemFault) :
    (Fault.ofMemFault f).toMemFault? = some f := by
  cases f <;> rfl

end Fault

namespace Mem

/-- The Z0 heap image: each live cell is the allocation at its identity. -/
def toHeap (m : Mem) : Zjson.Semantics.Model.Heap :=
  ⟨fun id => (m.cells id).map Cell.toAlloc⟩

theorem toHeap_lookup (m : Mem) (id : AllocId) :
    (m.toHeap).lookup id = (m.cells id).map Cell.toAlloc := rfl

/-- The memory's structural invariant. -/
structure WF (m : Mem) : Prop where
  freeList_nodup : m.freeList.Nodup
  freeList_dead : ∀ id, id ∈ m.freeList → m.cells id = none
  live_gen : ∀ id c, m.cells id = some c → c.gen = m.gens id
  freeList_lt : ∀ id, id ∈ m.freeList → id < m.nextId
  live_lt : ∀ id, m.cells id ≠ none → id < m.nextId
  beyond : ∀ id, m.nextId ≤ id → m.cells id = none

theorem WF.nextId_free {m : Mem} (h : m.WF) : m.cells m.nextId = none :=
  h.beyond m.nextId (Nat.le_refl m.nextId)

theorem empty_WF : Mem.empty.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Mem.empty]

end Mem

/-! ## Allocation -/

namespace Mem

def setCell (m : Mem) (id : AllocId) (c : Cell) : Mem :=
  { m with cells := fun j => if j = id then some c else m.cells j }

/-- Remove the cell at an identity, leaving the generation map, the id horizon
and the free list untouched. -/
def eraseCell (m : Mem) (id : AllocId) : Mem :=
  { m with cells := fun j => if j = id then none else m.cells j }

/-- Allocate `extent` bytes owned by `owner`. A free-list id is reused LIFO at
the next generation; an empty free list issues `nextId` at generation zero. -/
def alloc (m : Mem) (extent : Nat) (owner : Owner) : Ptr × Mem :=
  match m.freeList with
  | [] =>
      (⟨⟨m.nextId, 0⟩, 0, 1, false, false⟩,
       { cells := fun j => if j = m.nextId then some (Cell.fresh 0 extent owner)
                          else m.cells j
         gens := fun j => if j = m.nextId then 0 else m.gens j
         nextId := m.nextId + 1
         freeList := [] })
  | id :: rest =>
      (⟨⟨id, m.gens id + 1⟩, 0, 1, false, false⟩,
       { cells := fun j => if j = id then some (Cell.fresh (m.gens id + 1) extent owner)
                          else m.cells j
         gens := fun j => if j = id then m.gens id + 1 else m.gens j
         nextId := m.nextId
         freeList := rest })

theorem alloc_live (m : Mem) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.Live (m.alloc extent owner).2 := by
  cases hfl : m.freeList with
  | nil =>
      show ∃ c, (m.alloc extent owner).2.cells (m.alloc extent owner).1.prov.id = some c ∧
        c.gen = (m.alloc extent owner).1.prov.gen
      refine ⟨Cell.fresh 0 extent owner, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]
  | cons fid rest =>
      show ∃ c, (m.alloc extent owner).2.cells (m.alloc extent owner).1.prov.id = some c ∧
        c.gen = (m.alloc extent owner).1.prov.gen
      refine ⟨Cell.fresh (m.gens fid + 1) extent owner, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]

/-- The allocated cell, its generation, and its extent. -/
theorem alloc_cell (m : Mem) (extent : Nat) (owner : Owner) :
    ∃ c, (m.alloc extent owner).2.cells (m.alloc extent owner).1.prov.id = some c ∧
      c.gen = (m.alloc extent owner).1.prov.gen ∧ c.extent = extent := by
  cases hfl : m.freeList with
  | nil =>
      refine ⟨Cell.fresh 0 extent owner, ?_, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]
      · simp [Cell.fresh]
  | cons fid rest =>
      refine ⟨Cell.fresh (m.gens fid + 1) extent owner, ?_, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]
      · simp [Cell.fresh]

/-- The allocated cell also carries the requested owner. -/
theorem alloc_cell_owner (m : Mem) (extent : Nat) (owner : Owner) :
    ∃ c, (m.alloc extent owner).2.cells (m.alloc extent owner).1.prov.id = some c ∧
      c.gen = (m.alloc extent owner).1.prov.gen ∧ c.extent = extent ∧ c.owner = owner := by
  cases hfl : m.freeList with
  | nil =>
      refine ⟨Cell.fresh 0 extent owner, ?_, ?_, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]
      · simp [Cell.fresh]
      · simp [Cell.fresh]
  | cons fid rest =>
      refine ⟨Cell.fresh (m.gens fid + 1) extent owner, ?_, ?_, ?_, ?_⟩
      · simp [Mem.alloc, hfl]
      · simp [Mem.alloc, hfl, Cell.fresh]
      · simp [Cell.fresh]
      · simp [Cell.fresh]

theorem alloc_wf {m : Mem} (hwf : m.WF) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).2.WF := by
  cases hfl : m.freeList with
  | nil =>
      have hcells : (m.alloc extent owner).2.cells =
          (fun j => if j = m.nextId then some (Cell.fresh 0 extent owner)
                    else m.cells j) := by
        simp [Mem.alloc, hfl]
      have hgens : (m.alloc extent owner).2.gens =
          (fun j => if j = m.nextId then 0 else m.gens j) := by
        simp [Mem.alloc, hfl]
      have hnext : (m.alloc extent owner).2.nextId = m.nextId + 1 := by
        simp [Mem.alloc, hfl]
      have hfree : (m.alloc extent owner).2.freeList = [] := by
        simp [Mem.alloc, hfl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfree]; exact List.nodup_nil
      · intro id hid; rw [hfree] at hid; simp at hid
      · intro id c hc
        simp only [hcells] at hc
        simp only [hgens]
        by_cases hid : id = m.nextId
        · simp [hid] at hc ⊢
          have hc' : c = Cell.fresh 0 extent owner := hc.symm
          rw [hc']
          rfl
        · simp [hid] at hc ⊢
          exact hwf.live_gen id c hc
      · intro id hid; rw [hfree] at hid; simp at hid
      · intro id hne
        rw [hnext]
        simp only [hcells] at hne
        by_cases hid : id = m.nextId
        · rw [hid]
          exact Nat.lt_succ_self m.nextId
        · have hcell : m.cells id ≠ none := by
            intro hnone
            apply hne
            simp [hid, hnone]
          exact Nat.lt_trans (hwf.live_lt id hcell) (Nat.lt_succ_self m.nextId)
      · intro id hid
        rw [hnext] at hid
        simp only [hcells]
        by_cases hid' : id = m.nextId
        · exfalso
          rw [hid'] at hid
          exact Nat.not_succ_le_self m.nextId hid
        · simp [hid']
          exact hwf.beyond id (Nat.le_of_succ_le hid)
  | cons fid rest =>
      have hcells : (m.alloc extent owner).2.cells =
          (fun j => if j = fid then some (Cell.fresh (m.gens fid + 1) extent owner)
                    else m.cells j) := by
        simp [Mem.alloc, hfl]
      have hgens : (m.alloc extent owner).2.gens =
          (fun j => if j = fid then m.gens fid + 1 else m.gens j) := by
        simp [Mem.alloc, hfl]
      have hnext : (m.alloc extent owner).2.nextId = m.nextId := by
        simp [Mem.alloc, hfl]
      have hfree : (m.alloc extent owner).2.freeList = rest := by
        simp [Mem.alloc, hfl]
      have hnodup : (fid :: rest).Nodup := by
        have := hwf.freeList_nodup
        rwa [hfl] at this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfree]; exact (List.nodup_cons.mp hnodup).2
      · intro id hid
        rw [hfree] at hid
        simp only [hcells]
        have hmem : id ∈ m.freeList := by
          rw [hfl]; exact List.mem_cons_of_mem fid hid
        have hnone := hwf.freeList_dead id hmem
        have hne : id ≠ fid := by
          intro he
          exact (List.nodup_cons.mp hnodup).1 (he ▸ hid)
        simp [hne, hnone]
      · intro id c hc
        simp only [hcells] at hc
        simp only [hgens]
        by_cases hid : id = fid
        · simp [hid] at hc ⊢
          have hc' : c = Cell.fresh (m.gens fid + 1) extent owner := hc.symm
          rw [hc']
          rfl
        · simp [hid] at hc ⊢
          exact hwf.live_gen id c hc
      · intro id hid
        rw [hfree] at hid
        have hmem : id ∈ m.freeList := by
          rw [hfl]; exact List.mem_cons_of_mem fid hid
        have hlt := hwf.freeList_lt id hmem
        rw [hnext]
        exact hlt
      · intro id hne
        rw [hnext]
        simp only [hcells] at hne
        by_cases hid : id = fid
        · rw [hid]
          exact hwf.freeList_lt fid (by rw [hfl]; simp)
        · have hcell : m.cells id ≠ none := by
            intro hnone
            apply hne
            simp [hid, hnone]
          exact hwf.live_lt id hcell
      · intro id hid
        simp only [hcells]
        rw [hnext] at hid
        by_cases hid' : id = fid
        · exfalso
          have hlt := hwf.freeList_lt fid (by rw [hfl]; simp)
          rw [hid'] at hid
          exact absurd hid (Nat.not_le_of_lt hlt)
        · simp [hid']
          exact hwf.beyond id hid

/-- Allocation never invalidates an in-bounds pointer. -/
theorem alloc_preserves_bounds {m : Mem} (hwf : m.WF) {q : Ptr} {j : Nat}
    {extent : Nat} {owner : Owner} (hb : q.InBounds m j) :
    q.InBounds (m.alloc extent owner).2 j := by
  obtain ⟨c, hc, hgen, hbnd⟩ := hb
  cases hfl : m.freeList with
  | nil =>
      have hcells : (m.alloc extent owner).2.cells =
          (fun j => if j = m.nextId then some (Cell.fresh 0 extent owner)
                    else m.cells j) := by
        simp [Mem.alloc, hfl]
      have hne : q.prov.id ≠ m.nextId := by
        intro he
        have hnone := hwf.beyond m.nextId (Nat.le_refl m.nextId)
        rw [he, hnone] at hc
        cases hc
      refine ⟨c, ?_, hgen, hbnd⟩
      · simp [hcells, hne, hc]
  | cons fid rest =>
      have hcells : (m.alloc extent owner).2.cells =
          (fun j => if j = fid then some (Cell.fresh (m.gens fid + 1) extent owner)
                    else m.cells j) := by
        simp [Mem.alloc, hfl]
      have hne : q.prov.id ≠ fid := by
        intro he
        have hmem : fid ∈ m.freeList := by rw [hfl]; simp
        have hnone := hwf.freeList_dead fid hmem
        rw [he, hnone] at hc
        cases hc
      refine ⟨c, ?_, hgen, hbnd⟩
      · simp [hcells, hne, hc]

theorem alloc_ptr_offset (m : Mem) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.offset = 0 := by
  cases hfl : m.freeList <;> simp [Mem.alloc, hfl]

theorem alloc_ptr_width (m : Mem) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.width = 1 := by
  cases hfl : m.freeList <;> simp [Mem.alloc, hfl]

theorem alloc_ptr_not_borrowed (m : Mem) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.borrowed = false := by
  cases hfl : m.freeList <;> simp [Mem.alloc, hfl]

theorem alloc_ptr_not_const (m : Mem) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.isConst = false := by
  cases hfl : m.freeList <;> simp [Mem.alloc, hfl]

theorem alloc_reuse_ptr {m : Mem} {id : AllocId} {rest : List AllocId}
    (h : m.freeList = id :: rest) {extent : Nat} {owner : Owner} :
    (m.alloc extent owner).1.prov = ⟨id, m.gens id + 1⟩ := by
  simp [Mem.alloc, h]

theorem alloc_reuse_cell {m : Mem} {id : AllocId} {rest : List AllocId}
    (h : m.freeList = id :: rest) {extent : Nat} {owner : Owner} :
    (m.alloc extent owner).2.cells id =
      some (Cell.fresh (m.gens id + 1) extent owner) := by
  simp [Mem.alloc, h]

theorem alloc_fresh_ptr {m : Mem} (h : m.freeList = []) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).1.prov = ⟨m.nextId, 0⟩ := by
  simp [Mem.alloc, h]

theorem alloc_fresh_cell {m : Mem} (h : m.freeList = []) (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).2.cells m.nextId = some (Cell.fresh 0 extent owner) := by
  simp [Mem.alloc, h]

/-! ### Frame lemmas for `setCell` -/

theorem setCell_gens (m : Mem) (id : AllocId) (c : Cell) :
    (m.setCell id c).gens = m.gens := rfl

theorem setCell_nextId (m : Mem) (id : AllocId) (c : Cell) :
    (m.setCell id c).nextId = m.nextId := rfl

theorem setCell_freeList (m : Mem) (id : AllocId) (c : Cell) :
    (m.setCell id c).freeList = m.freeList := rfl

@[simp] theorem eraseCell_cells (m : Mem) (id : AllocId) :
    (m.eraseCell id).cells = fun j => if j = id then none else m.cells j := rfl

@[simp] theorem eraseCell_gens (m : Mem) (id : AllocId) :
    (m.eraseCell id).gens = m.gens := rfl

@[simp] theorem eraseCell_nextId (m : Mem) (id : AllocId) :
    (m.eraseCell id).nextId = m.nextId := rfl

@[simp] theorem eraseCell_freeList (m : Mem) (id : AllocId) :
    (m.eraseCell id).freeList = m.freeList := rfl

/-- Replacing a live cell by one of the same generation keeps well-formedness. -/
theorem setCell_wf {m : Mem} {id : AllocId} {c c' : Cell}
    (hwf : m.WF) (hl : m.cells id = some c) (hg : c'.gen = c.gen) :
    (m.setCell id c').WF := by
  have hgen : c'.gen = m.gens id := by
    rw [hg]
    exact hwf.live_gen id c hl
  have hid_free : id ∉ m.freeList := by
    intro hmem
    have hnone := hwf.freeList_dead id hmem
    rw [hl] at hnone
    cases hnone
  have hid_lt : id < m.nextId :=
    hwf.live_lt id (by rw [hl]; exact Option.some_ne_none c)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hwf.freeList_nodup
  · intro j hj
    by_cases hji : j = id
    · exact absurd (hji ▸ hj) hid_free
    · simp [Mem.setCell, hji, hwf.freeList_dead j hj]
  · intro j cj hc
    simp only [Mem.setCell] at hc
    by_cases hji : j = id
    · simp [hji] at hc ⊢
      have hcj : cj = c' := hc.symm
      rw [hcj]
      exact hgen
    · simp [hji] at hc ⊢
      exact hwf.live_gen j cj hc
  · exact hwf.freeList_lt
  · intro j hne
    by_cases hji : j = id
    · rw [hji]; exact hid_lt
    · have hcell : m.cells j ≠ none := by
        intro hnone
        apply hne
        simp [Mem.setCell, hji, hnone]
      exact hwf.live_lt j hcell
  · intro j hj
    by_cases hji : j = id
    · rw [hji] at hj
      exact absurd hid_lt (Nat.not_lt_of_le hj)
    · simp [Mem.setCell, hji]
      exact hwf.beyond j hj

/-- Removing a live cell keeps well-formedness; the identity becomes a gap. -/
theorem eraseCell_wf {m : Mem} {id : AllocId} {c : Cell}
    (hwf : m.WF) (hl : m.cells id = some c) : (m.eraseCell id).WF := by
  have hid_free : id ∉ m.freeList := by
    intro hmem
    have hnone := hwf.freeList_dead id hmem
    rw [hl] at hnone
    cases hnone
  have hid_lt : id < m.nextId :=
    hwf.live_lt id (by rw [hl]; exact Option.some_ne_none c)
  refine ⟨hwf.freeList_nodup, ?_, ?_, hwf.freeList_lt, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = id
    · exact absurd (hji ▸ hj) hid_free
    · simp [Mem.eraseCell, hji, hwf.freeList_dead j hj]
  · intro j cj hc
    by_cases hji : j = id
    · simp [Mem.eraseCell, hji] at hc
    · simp [Mem.eraseCell, hji] at hc ⊢
      exact hwf.live_gen j cj hc
  · intro j hne
    by_cases hji : j = id
    · rw [hji]
      exact hid_lt
    · simp [Mem.eraseCell, hji] at hne ⊢
      exact hwf.live_lt j hne
  · intro j hj
    by_cases hji : j = id
    · rw [hji] at hj
      exact absurd hid_lt (Nat.not_lt_of_le hj)
    · simp [Mem.eraseCell, hji]
      exact hwf.beyond j hj

/-- Replacing a live cell by one with the same generation and extent keeps every
in-bounds pointer in bounds. -/
theorem setCell_preserves_bounds {m : Mem} {id : AllocId} {c₀ c : Cell}
    (hl : m.cells id = some c₀) (hgen : c.gen = c₀.gen) (hext : c.extent = c₀.extent)
    {q : Ptr} {j : Nat} (hb : q.InBounds m j) : q.InBounds (m.setCell id c) j := by
  obtain ⟨c', hc', hgen', hbnd⟩ := hb
  by_cases hqi : q.prov.id = id
  · have hc'eq : c' = c₀ := by
      rw [hqi] at hc'
      rw [hl] at hc'
      exact (Option.some.inj hc').symm
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [Mem.setCell, hqi]
    · rw [hgen, ← hc'eq]
      exact hgen'
    · rw [hext, ← hc'eq]
      exact hbnd
  · refine ⟨c', ?_, ?_, hbnd⟩
    · simp [Mem.setCell, hqi, hc']
    · exact hgen'

end Mem

/-! ## Freeing -/

namespace Mem

def free? (m : Mem) (p : Ptr) : Except Fault Mem :=
  if p.offset ≠ 0 then .error .invalidFree
  else if p.borrowed then .error .foreignFree
  else
    match m.cells p.prov.id with
    | none =>
        if m.freeList.contains p.prov.id = true ∧ m.gens p.prov.id = p.prov.gen then
          .error .doubleFree
        else .error .invalidFree
    | some c =>
        if c.gen ≠ p.prov.gen then .error .invalidFree
        else if c.owner ≠ .zig then .error .foreignFree
        else if c.refs ≠ 0 then .error .stillOwned
        else if c.borrows ≠ 0 then .error .stillBorrowed
        else
          .ok { (m.eraseCell p.prov.id) with
                freeList := p.prov.id :: m.freeList }

/-- The exact result shape of a successful free, given the cell it removes. -/
theorem free?_eq_ok_iff {m m' : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    m.free? p = .ok m' ↔
      p.offset = 0 ∧ p.borrowed = false ∧ c.gen = p.prov.gen ∧ c.owner = .zig ∧
      c.refs = 0 ∧ c.borrows = 0 ∧
      m' = { (m.eraseCell p.prov.id) with freeList := p.prov.id :: m.freeList } := by
  constructor
  · intro h
    by_cases hoff : p.offset = 0
    · by_cases hbor : p.borrowed = false
      · by_cases hgen : c.gen = p.prov.gen
        · by_cases hown : c.owner = .zig
          · by_cases hrefs : c.refs = 0
            · by_cases hbrs : c.borrows = 0
              · refine ⟨hoff, hbor, hgen, hown, hrefs, hbrs, ?_⟩
                simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs, hbrs] at h
                exact h.symm
              · simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs, hbrs] at h
            · simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs] at h
          · simp [Mem.free?, hoff, hbor, hl, hgen, hown] at h
        · simp [Mem.free?, hoff, hbor, hl, hgen] at h
      · have hbt : p.borrowed = true := by cases hb : p.borrowed <;> simp_all
        simp [Mem.free?, hoff, hbt] at h
    · simp [Mem.free?, hoff] at h
  · rintro ⟨hoff, hbor, hgen, hown, hrefs, hbrs, hm'⟩
    subst hm'
    simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs, hbrs]

/-- A successful free removes a well-owned, unshared, unborrowed cell. -/
theorem free?_ok_shape {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.owner = .zig ∧
      c.refs = 0 ∧ c.borrows = 0 ∧ p.offset = 0 ∧ p.borrowed = false ∧
      m' = { (m.eraseCell p.prov.id) with freeList := p.prov.id :: m.freeList } := by
  by_cases hoff : p.offset = 0
  · by_cases hbor : p.borrowed = false
    · cases hl : m.cells p.prov.id with
      | none =>
          have hstep : m.free? p =
              (if m.freeList.contains p.prov.id = true ∧
                  m.gens p.prov.id = p.prov.gen then
                Except.error Fault.doubleFree
              else Except.error Fault.invalidFree) := by
            simp [Mem.free?, hoff, hbor, hl]
          rw [hstep] at h
          split at h <;> cases h
      | some c =>
          obtain ⟨_, _, hgen, hown, hrefs, hbrs, hm'⟩ := (free?_eq_ok_iff hl).mp h
          exact ⟨c, rfl, hgen, hown, hrefs, hbrs, hoff, hbor, hm'⟩
    · have hbt : p.borrowed = true := by cases hb : p.borrowed <;> simp_all
      simp [Mem.free?, hoff, hbt] at h
  · simp [Mem.free?, hoff] at h

theorem free_wf {m m' : Mem} {p : Ptr} (hwf : m.WF) (h : m.free? p = .ok m') : m'.WF := by
  obtain ⟨c, hl, hgen, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  have hid_free : p.prov.id ∉ m.freeList := by
    intro hmem
    have hnone := hwf.freeList_dead p.prov.id hmem
    rw [hl] at hnone
    cases hnone
  have hid_lt : p.prov.id < m.nextId :=
    hwf.live_lt p.prov.id (by rw [hl]; exact Option.some_ne_none c)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨hid_free, hwf.freeList_nodup⟩
  · intro id hid
    simp only [List.mem_cons] at hid
    rcases hid with heq | hmem
    · rw [heq]; simp
    · have hne : id ≠ p.prov.id := by
        intro he
        exact hid_free (he ▸ hmem)
      simp [hne, hwf.freeList_dead id hmem]
  · intro id cj hc
    by_cases hid : id = p.prov.id
    · rw [hid] at hc
      simp at hc
    · simp [hid] at hc ⊢
      exact hwf.live_gen id cj hc
  · intro id hid
    simp only [List.mem_cons] at hid
    rcases hid with heq | hmem
    · rw [heq]; exact hid_lt
    · exact hwf.freeList_lt id hmem
  · intro id hne
    by_cases hid : id = p.prov.id
    · rw [hid]; exact hid_lt
    · simp [hid] at hne ⊢
      exact hwf.live_lt id hne
  · intro id hid
    have hlt : p.prov.id < id := Nat.lt_of_lt_of_le hid_lt hid
    have hne : id ≠ p.prov.id := Nat.ne_of_gt hlt
    simp [hne, hwf.beyond id hid]

/-- A successful free removes the cell. -/
theorem free_kills {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    m'.cells p.prov.id = none := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  simp

/-- A successful free leaves the generation of the freed id as the tombstone. -/
theorem free_keeps_gens {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    m'.gens = m.gens := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  rfl

theorem free_keeps_nextId {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    m'.nextId = m.nextId := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  rfl

theorem free_freeList {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    m'.freeList = p.prov.id :: m.freeList := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  rfl

theorem free_other {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') {id : AllocId}
    (hid : id ≠ p.prov.id) : m'.cells id = m.cells id := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  simp [hid]

/-- Everything a successful free establishes about its input. -/
theorem free?_ok_inv {m m' : Mem} {p : Ptr} (h : m.free? p = .ok m') :
    p.offset = 0 ∧ p.borrowed = false ∧
      ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.owner = .zig ∧
        c.refs = 0 ∧ c.borrows = 0 := by
  obtain ⟨c, hl, hgen, hown, hrefs, hbrs, hoff, hbor, _⟩ := free?_ok_shape h
  exact ⟨hoff, hbor, c, hl, hgen, hown, hrefs, hbrs⟩

/-- Freeing one allocation never invalidates a pointer to another. -/
theorem free_preserves_bounds {m m' : Mem} {p : Ptr} (hwf : m.WF)
    (h : m.free? p = .ok m') {q : Ptr} {j : Nat} (hid : q.prov.id ≠ p.prov.id)
    (hb : q.InBounds m j) : q.InBounds m' j := by
  obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := free?_ok_shape h
  subst hm'
  obtain ⟨cq, hcq, hgenq, hbnd⟩ := hb
  refine ⟨cq, ?_, hgenq, hbnd⟩
  simp [hid, hcq]

theorem free?_offset {m : Mem} {p : Ptr} (h : p.offset ≠ 0) :
    m.free? p = .error .invalidFree := by
  simp [Mem.free?, h]

theorem free?_borrowedPtr {m : Mem} {p : Ptr} (hoff : p.offset = 0)
    (h : p.borrowed = true) : m.free? p = .error .foreignFree := by
  simp [Mem.free?, hoff, h]

theorem free?_stale {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen ≠ p.prov.gen)
    (hoff : p.offset = 0) (hbor : p.borrowed = false) :
    m.free? p = .error .invalidFree := by
  simp [Mem.free?, hoff, hbor, hl, hgen]

theorem free?_foreign {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner ≠ .zig) (hoff : p.offset = 0) (hbor : p.borrowed = false) :
    m.free? p = .error .foreignFree := by
  simp [Mem.free?, hoff, hbor, hl, hgen, hown]

theorem free?_stillOwned {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs ≠ 0) (hoff : p.offset = 0)
    (hbor : p.borrowed = false) : m.free? p = .error .stillOwned := by
  simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs]

theorem free?_stillBorrowed {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hbr : c.borrows ≠ 0)
    (hoff : p.offset = 0) (hbor : p.borrowed = false) :
    m.free? p = .error .stillBorrowed := by
  simp [Mem.free?, hoff, hbor, hl, hgen, hown, hrefs, hbr]

/-- The tombstone case: a freed id — still on the free list — with no cell and
the pointer's own generation. -/
theorem free?_doubleFree {m : Mem} {p : Ptr}
    (hl : m.cells p.prov.id = none)
    (hmem : m.freeList.contains p.prov.id = true)
    (hgens : m.gens p.prov.id = p.prov.gen) (hoff : p.offset = 0)
    (hbor : p.borrowed = false) : m.free? p = .error .doubleFree := by
  have hmem' : p.prov.id ∈ m.freeList := by simpa using hmem
  simp [Mem.free?, hoff, hbor, hl, hmem', hgens]

/-- Freeing the same pointer twice is a double free. -/
theorem free_free_doubleFree {m m' : Mem} {p : Ptr} (hwf : m.WF)
    (h : m.free? p = .ok m') : m'.free? p = .error .doubleFree := by
  obtain ⟨c, hl, hgen, _, _, _, hoff, hbor, _⟩ := free?_ok_shape h
  have hgens : m'.gens p.prov.id = p.prov.gen := by
    calc m'.gens p.prov.id = m.gens p.prov.id := by rw [free_keeps_gens h]
      _ = c.gen := (hwf.live_gen p.prov.id c hl).symm
      _ = p.prov.gen := hgen
  have hmem : m'.freeList.contains p.prov.id = true := by
    rw [free_freeList h]
    simp
  exact free?_doubleFree (free_kills h) hmem hgens hoff hbor

/-- Freeing a pointer whose allocation was reused at a newer generation is an
invalid free, not a double free. -/
theorem free_after_realloc_invalid {m m' m'' : Mem} {p q : Ptr} {extent : Nat}
    {owner : Owner} (hwf : m.WF) (h1 : m.free? p = .ok m')
    (ha : m'.alloc extent owner = (q, m'')) (hid : q.prov.id = p.prov.id) :
    m''.free? p = .error .invalidFree := by
  obtain ⟨c, hl, hgen, _, _, _, hoff, hbor, _⟩ := free?_ok_shape h1
  have hfl' : m'.freeList = p.prov.id :: m.freeList := free_freeList h1
  have ha2 : (m'.alloc extent owner).2 = m'' := by rw [ha]
  have hpg : p.prov.gen = m'.gens p.prov.id := by
    calc p.prov.gen = c.gen := hgen.symm
      _ = m.gens p.prov.id := hwf.live_gen p.prov.id c hl
      _ = m'.gens p.prov.id := by rw [free_keeps_gens h1]
  have hgen'' : (Cell.fresh (m'.gens p.prov.id + 1) extent owner).gen ≠ p.prov.gen := by
    simp only [Cell.fresh]
    rw [hpg]
    omega
  rw [← ha2]
  exact free?_stale (alloc_reuse_cell hfl') hgen'' hoff hbor

end Mem

/-! ## Loads -/

namespace Ptr

def load? (p : Ptr) (m : Mem) (i : Nat) : Except Fault Nat :=
  match m.cells p.prov.id with
  | none => .error .deadAllocation
  | some c =>
      if c.gen ≠ p.prov.gen then .error .staleProv
      else
        let base := p.offset + i * p.width
        if base + p.width ≤ c.extent then
          if (List.range p.width).all (fun k => c.init (base + k)) then
            .ok (c.bytesNat base p.width)
          else .error .uninitializedRead
        else .error .outOfBounds

/-- The exact result of a load from a known cell. -/
theorem load?_eq_ok_iff {m : Mem} {p : Ptr} {i n : Nat} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    p.load? m i = .ok n ↔
      c.gen = p.prov.gen ∧
      p.offset + i * p.width + p.width ≤ c.extent ∧
      (List.range p.width).all (fun k => c.init (p.offset + i * p.width + k)) = true ∧
      n = c.bytesNat (p.offset + i * p.width) p.width := by
  constructor
  · intro h
    by_cases hgen : c.gen = p.prov.gen
    · by_cases hle : p.offset + i * p.width + p.width ≤ c.extent
      · by_cases hall :
            (List.range p.width).all (fun k => c.init (p.offset + i * p.width + k)) = true
        · simp [Ptr.load?, hl, hgen, hle, hall] at h
          exact ⟨hgen, hle, hall, h.symm⟩
        · simp [Ptr.load?, hl, hgen, hle, hall] at h
      · simp [Ptr.load?, hl, hgen, hle] at h
    · simp [Ptr.load?, hl, hgen] at h
  · rintro ⟨hgen, hle, hall, hn⟩
    subst hn
    simp [Ptr.load?, hl, hgen, hle, hall]

/-- A successful load names its cell and value. -/
theorem load?_ok_shape {m : Mem} {p : Ptr} {i n : Nat} (h : p.load? m i = .ok n) :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      p.offset + i * p.width + p.width ≤ c.extent ∧
      (List.range p.width).all (fun k => c.init (p.offset + i * p.width + k)) = true ∧
      n = c.bytesNat (p.offset + i * p.width) p.width := by
  cases hl : m.cells p.prov.id with
  | none =>
      simp [Ptr.load?, hl] at h
  | some c =>
      obtain ⟨hgen, hle, hall, hn⟩ := (load?_eq_ok_iff hl).mp h
      exact ⟨c, rfl, hgen, hle, hall, hn⟩

/-- A load through a freed pointer is a dead-allocation fault. -/
theorem load_after_free {m m' : Mem} {p : Ptr} {i : Nat} (h : m.free? p = .ok m') :
    p.load? m' i = .error .deadAllocation := by
  simp [Ptr.load?, Mem.free_kills h]

theorem load_stale {m : Mem} {p : Ptr} {c : Cell} {i : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen ≠ p.prov.gen) :
    p.load? m i = .error .staleProv := by
  simp [Ptr.load?, hl, hgen]

theorem load_oob {m : Mem} {p : Ptr} {c : Cell} {i : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hb : c.extent < p.offset + i * p.width + p.width) :
    p.load? m i = .error .outOfBounds := by
  have hle : ¬ (p.offset + i * p.width + p.width ≤ c.extent) := Nat.not_le_of_gt hb
  simp [Ptr.load?, hl, hgen, hle]

theorem load_uninit {m : Mem} {p : Ptr} {c : Cell} {i : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hb : p.offset + i * p.width + p.width ≤ c.extent)
    (hu : (List.range p.width).all
      (fun k => c.init (p.offset + i * p.width + k)) = false) :
    p.load? m i = .error .uninitializedRead := by
  simp [Ptr.load?, hl, hgen, hb, hu]

theorem load_uninit_entry {m : Mem} {p : Ptr} {c : Cell} {i k : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hb : p.offset + i * p.width + p.width ≤ c.extent) (hk : k < p.width)
    (hfalse : c.init (p.offset + i * p.width + k) = false) :
    p.load? m i = .error .uninitializedRead := by
  refine load_uninit hl hgen hb ?_
  cases hall : (List.range p.width).all
      (fun k => c.init (p.offset + i * p.width + k)) with
  | false => rfl
  | true =>
      exact absurd (List.all_eq_true.mp hall k (List.mem_range.mpr hk)) (by simp [hfalse])

/-- A readable element loads. -/
theorem readable_load {m : Mem} {p : Ptr} {i : Nat} (h : p.Readable m i) :
    ∃ n, p.load? m i = .ok n := by
  obtain ⟨c, hc, hgen, hbnd, hinit⟩ := h
  exact ⟨c.bytesNat (p.offset + i * p.width) p.width,
    (load?_eq_ok_iff hc).mpr
      ⟨hgen, hbnd,
       List.all_eq_true.mpr (fun k hk => hinit k (List.mem_range.mp hk)), rfl⟩⟩

theorem readable_of_inBounds_initialized {m : Mem} {p : Ptr} {i : Nat}
    (hb : p.InBounds m i) (hi : p.Initialized m i) : p.Readable m i := by
  obtain ⟨c₁, hc₁, hg₁, hb₁⟩ := hb
  obtain ⟨c₂, hc₂, hg₂, hi₂⟩ := hi
  rw [hc₁] at hc₂
  have hcc : c₁ = c₂ := Option.some.inj hc₂
  refine ⟨c₁, hc₁, hg₁, hb₁, ?_⟩
  rw [← hcc] at hi₂
  exact hi₂

end Ptr

/-! ## Stores -/

namespace Ptr

def store? (p : Ptr) (m : Mem) (i : Nat) (v : Nat) : Except Fault Mem :=
  if p.isConst then .error .readOnlyWrite
  else
    match m.cells p.prov.id with
    | none => .error .deadAllocation
    | some c =>
        if c.gen ≠ p.prov.gen then .error .staleProv
        else
          let base := p.offset + i * p.width
          if base + p.width ≤ c.extent then
            .ok (m.setCell p.prov.id (c.writeBytes base v p.width))
          else .error .outOfBounds

/-- The exact result of a store through a known cell. -/
theorem store?_eq_ok_iff {m m' : Mem} {p : Ptr} {i v : Nat} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    p.store? m i v = .ok m' ↔
      p.isConst = false ∧ c.gen = p.prov.gen ∧
      p.offset + i * p.width + p.width ≤ c.extent ∧
      m' = m.setCell p.prov.id (c.writeBytes (p.offset + i * p.width) v p.width) := by
  constructor
  · intro h
    by_cases hconst : p.isConst = false
    · by_cases hgen : c.gen = p.prov.gen
      · by_cases hle : p.offset + i * p.width + p.width ≤ c.extent
        · simp [Ptr.store?, hconst, hl, hgen, hle] at h
          exact ⟨hconst, hgen, hle, h.symm⟩
        · simp [Ptr.store?, hconst, hl, hgen, hle] at h
      · simp [Ptr.store?, hconst, hl, hgen] at h
    · have hct : p.isConst = true := by cases hb : p.isConst <;> simp_all
      simp [Ptr.store?, hct] at h
  · rintro ⟨hconst, hgen, hle, hm'⟩
    subst hm'
    simp [Ptr.store?, hconst, hl, hgen, hle]

/-- A successful store names its cell and result memory. -/
theorem store?_ok_shape {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ p.isConst = false ∧ c.gen = p.prov.gen ∧
      p.offset + i * p.width + p.width ≤ c.extent ∧
      m' = m.setCell p.prov.id (c.writeBytes (p.offset + i * p.width) v p.width) := by
  by_cases hconst : p.isConst = false
  · cases hl : m.cells p.prov.id with
    | none =>
        have hstep : p.store? m i v = .error .deadAllocation := by
          simp [Ptr.store?, hconst, hl]
        rw [hstep] at h
        cases h
    | some c =>
        obtain ⟨_, hgen, hle, hm'⟩ := (store?_eq_ok_iff hl).mp h
        exact ⟨c, rfl, hconst, hgen, hle, hm'⟩
  · have hct : p.isConst = true := by cases hb : p.isConst <;> simp_all
    have hstep : p.store? m i v = .error .readOnlyWrite := by simp [Ptr.store?, hct]
    rw [hstep] at h
    cases h

theorem store_const {m : Mem} {p : Ptr} (h : p.isConst = true) (i v : Nat) :
    p.store? m i v = .error .readOnlyWrite := by
  simp [Ptr.store?, h]

theorem store_after_free {m m' : Mem} {p : Ptr} {i v : Nat}
    (hc : p.isConst = false) (h : m.free? p = .ok m') :
    p.store? m' i v = .error .deadAllocation := by
  simp [Ptr.store?, hc, Mem.free_kills h]

theorem store_stale {m : Mem} {p : Ptr} {c : Cell} {i v : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen ≠ p.prov.gen)
    (hc : p.isConst = false) : p.store? m i v = .error .staleProv := by
  simp [Ptr.store?, hc, hl, hgen]

theorem store_oob {m : Mem} {p : Ptr} {c : Cell} {i v : Nat}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hc : p.isConst = false) (hb : c.extent < p.offset + i * p.width + p.width) :
    p.store? m i v = .error .outOfBounds := by
  have hle : ¬ (p.offset + i * p.width + p.width ≤ c.extent) := Nat.not_le_of_gt hb
  simp [Ptr.store?, hc, hl, hgen, hle]

theorem store_wf {m m' : Mem} {p : Ptr} {i v : Nat} (hwf : m.WF)
    (h : p.store? m i v = .ok m') : m'.WF := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := store?_ok_shape h
  subst hm'
  exact Mem.setCell_wf hwf hl (Cell.writeBytes_gen c (p.offset + i * p.width) v p.width)

theorem store_cells_other {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') {id : AllocId} (hid : id ≠ p.prov.id) :
    m'.cells id = m.cells id := by
  obtain ⟨c, _, _, _, _, hm'⟩ := store?_ok_shape h
  subst hm'
  simp [Mem.setCell, hid]

/-- A store keeps every in-bounds pointer in bounds. -/
theorem store_preserves_bounds {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') {q : Ptr} {j : Nat} (hb : q.InBounds m j) :
    q.InBounds m' j := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := store?_ok_shape h
  subst hm'
  exact Mem.setCell_preserves_bounds (c₀ := c)
    (c := c.writeBytes (p.offset + i * p.width) v p.width) hl rfl rfl hb

/-- A width-one store makes its element readable. -/
theorem store_readable {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') (hw : p.width = 1) : p.Readable m' i := by
  obtain ⟨c, hl, _, hgen, hle, hm'⟩ := store?_ok_shape h
  subst hm'
  have hn : 0 < p.width := by omega
  refine ⟨c.writeBytes (p.offset + i * p.width) v p.width, ?_, ?_, ?_, ?_⟩
  · simp [Mem.setCell]
  · rw [Cell.writeBytes_gen]; exact hgen
  · rw [Cell.writeBytes_extent]; exact hle
  · intro k hk
    exact Cell.writeBytes_init_range c (p.offset + i * p.width) v hk

/-- A width-one store reads back as its low byte. -/
theorem load_store_byte {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') (hw : p.width = 1) :
    p.load? m' i = .ok (v % 256) := by
  obtain ⟨c, hl, _, hgen, hle, hm'⟩ := store?_ok_shape h
  subst hm'
  have hn : 0 < p.width := by omega
  have hc' : (m.setCell p.prov.id (c.writeBytes (p.offset + i * p.width) v p.width)).cells
      p.prov.id = some (c.writeBytes (p.offset + i * p.width) v p.width) := by
    simp [Mem.setCell]
  have hgen' : (c.writeBytes (p.offset + i * p.width) v p.width).gen = p.prov.gen := by
    rw [Cell.writeBytes_gen]; exact hgen
  have hle' : p.offset + i * p.width + p.width ≤
      (c.writeBytes (p.offset + i * p.width) v p.width).extent := by
    rw [Cell.writeBytes_extent]; exact hle
  have hall : (List.range p.width).all
      (fun k => (c.writeBytes (p.offset + i * p.width) v p.width).init
        (p.offset + i * p.width + k)) = true := by
    refine List.all_eq_true.mpr ?_
    intro k hk
    exact Cell.writeBytes_init_range c (p.offset + i * p.width) v (List.mem_range.mp hk)
  have hval : (c.writeBytes (p.offset + i * p.width) v p.width).bytesNat
      (p.offset + i * p.width) p.width = v % 256 := by
    rw [hw, Cell.bytesNat_one, Cell.writeBytes_bytes_self (n := 1) (by decide)]
    exact UInt8.toNat_ofNat
  have hload := (load?_eq_ok_iff hc').mpr ⟨hgen', hle', hall, rfl⟩
  rw [hload, hval]

theorem writable_store {m : Mem} {p : Ptr} {i v : Nat} (h : p.Writable m i) :
    ∃ m', p.store? m i v = .ok m' := by
  obtain ⟨hconst, c, hc, hgen, hbnd⟩ := h
  exact ⟨m.setCell p.prov.id (c.writeBytes (p.offset + i * p.width) v p.width),
    (store?_eq_ok_iff hc).mpr ⟨hconst, hgen, hbnd, rfl⟩⟩

end Ptr

namespace Mem

theorem setCell_comm {m : Mem} {id₁ id₂ : AllocId} (h : id₁ ≠ id₂) (c₁ c₂ : Cell) :
    (m.setCell id₁ c₁).setCell id₂ c₂ = (m.setCell id₂ c₂).setCell id₁ c₁ := by
  cases m with
  | mk cells gens nextId freeList =>
    simp only [Mem.setCell]
    have hcells :
        (fun j => if j = id₂ then some c₂ else (if j = id₁ then some c₁ else cells j))
          = (fun j => if j = id₁ then some c₁
              else (if j = id₂ then some c₂ else cells j)) := by
      funext j
      by_cases h2 : j = id₂
      · by_cases h1 : j = id₁
        · exact absurd (h1.symm.trans h2) h
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      · by_cases h1 : j = id₁
        · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
    rw [hcells]

end Mem

namespace Ptr

/-- Two stores at different allocation identities commute. -/
theorem store_store_comm {m m₁ m₂ m₁' : Mem} {p q : Ptr} {i j v w : Nat}
    (hid : p.prov.id ≠ q.prov.id)
    (hp : p.store? m i v = .ok m₁) (hq : q.store? m j w = .ok m₂)
    (hq' : q.store? m₁ j w = .ok m₁') :
    ∃ m₂', p.store? m₂ i v = .ok m₂' ∧ m₂' = m₁' := by
  obtain ⟨cp, hcp, hconstp, hgenp, hbndp, hm₁⟩ := store?_ok_shape hp
  obtain ⟨cq, hcq, _, _, _, hm₂⟩ := store?_ok_shape hq
  have hid' : q.prov.id ≠ p.prov.id := fun h => hid h.symm
  have hcq₁ : m₁.cells q.prov.id = some cq := by
    rw [hm₁]
    simpa [Mem.setCell, hid'] using hcq
  have hcp₂ : m₂.cells p.prov.id = some cp := by
    rw [hm₂]
    simpa [Mem.setCell, hid] using hcp
  obtain ⟨_, _, _, hm₁'⟩ := (store?_eq_ok_iff hcq₁).mp hq'
  refine ⟨m₂.setCell p.prov.id (cp.writeBytes (p.offset + i * p.width) v p.width), ?_, ?_⟩
  · exact (store?_eq_ok_iff hcp₂).mpr ⟨hconstp, hgenp, hbndp, rfl⟩
  · rw [hm₁', hm₂, hm₁]
    exact Mem.setCell_comm hid' _ _

end Ptr

/-! ## Reference counts and borrows -/

namespace Mem

def retain? (m : Mem) (p : Ptr) : Except Fault Mem :=
  if p.borrowed then .error .foreignFree
  else
    match m.cells p.prov.id with
    | none => .error .deadAllocation
    | some c =>
        if c.gen ≠ p.prov.gen then .error .staleProv
        else if c.owner = .borrowed then .error .foreignFree
        else .ok (m.setCell p.prov.id { c with refs := c.refs + 1 })

def release? (m : Mem) (p : Ptr) : Except Fault Mem :=
  if p.borrowed then .error .foreignFree
  else
    match m.cells p.prov.id with
    | none => .error .deadAllocation
    | some c =>
        if c.gen ≠ p.prov.gen then .error .staleProv
        else if c.owner = .borrowed then .error .foreignFree
        else if c.refs = 0 then .error .overRelease
        else .ok (m.setCell p.prov.id { c with refs := c.refs - 1 })

def borrow? (m : Mem) (p : Ptr) : Except Fault Mem :=
  match m.cells p.prov.id with
  | none => .error .deadAllocation
  | some c =>
      if c.gen ≠ p.prov.gen then .error .staleProv
      else .ok (m.setCell p.prov.id { c with borrows := c.borrows + 1 })

def unborrow? (m : Mem) (p : Ptr) : Except Fault Mem :=
  match m.cells p.prov.id with
  | none => .error .deadAllocation
  | some c =>
      if c.gen ≠ p.prov.gen then .error .staleProv
      else if c.borrows = 0 then .error .overRelease
      else .ok (m.setCell p.prov.id { c with borrows := c.borrows - 1 })

theorem retain?_eq_ok_iff {m m' : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    m.retain? p = .ok m' ↔
      p.borrowed = false ∧ c.gen = p.prov.gen ∧ c.owner ≠ .borrowed ∧
      m' = m.setCell p.prov.id { c with refs := c.refs + 1 } := by
  constructor
  · intro h
    by_cases hbor : p.borrowed = false
    · by_cases hgen : c.gen = p.prov.gen
      · by_cases hown : c.owner = .borrowed
        · simp [Mem.retain?, hbor, hl, hgen, hown] at h
        · refine ⟨hbor, hgen, hown, ?_⟩
          have hstep : m.retain? p =
              .ok (m.setCell p.prov.id { c with refs := c.refs + 1 }) := by
            simp [Mem.retain?, hbor, hl, hgen, hown]
          rw [hstep] at h
          injection h with h'
          exact h'.symm
      · simp [Mem.retain?, hbor, hl, hgen] at h
    · have hbt : p.borrowed = true := by cases hb : p.borrowed <;> simp_all
      simp [Mem.retain?, hbt] at h
  · rintro ⟨hbor, hgen, hown, hm'⟩
    subst hm'
    simp [Mem.retain?, hbor, hl, hgen, hown]

theorem release?_eq_ok_iff {m m' : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    m.release? p = .ok m' ↔
      p.borrowed = false ∧ c.gen = p.prov.gen ∧ c.owner ≠ .borrowed ∧ c.refs ≠ 0 ∧
      m' = m.setCell p.prov.id { c with refs := c.refs - 1 } := by
  constructor
  · intro h
    by_cases hbor : p.borrowed = false
    · by_cases hgen : c.gen = p.prov.gen
      · by_cases hown : c.owner = .borrowed
        · simp [Mem.release?, hbor, hl, hgen, hown] at h
        · by_cases hrefs : c.refs = 0
          · simp [Mem.release?, hbor, hl, hgen, hown, hrefs] at h
          · refine ⟨hbor, hgen, hown, hrefs, ?_⟩
            have hstep : m.release? p =
                .ok (m.setCell p.prov.id { c with refs := c.refs - 1 }) := by
              simp [Mem.release?, hbor, hl, hgen, hown, hrefs]
            rw [hstep] at h
            injection h with h'
            exact h'.symm
      · simp [Mem.release?, hbor, hl, hgen] at h
    · have hbt : p.borrowed = true := by cases hb : p.borrowed <;> simp_all
      simp [Mem.release?, hbt] at h
  · rintro ⟨hbor, hgen, hown, hrefs, hm'⟩
    subst hm'
    simp [Mem.release?, hbor, hl, hgen, hown, hrefs]

theorem borrow?_eq_ok_iff {m m' : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    m.borrow? p = .ok m' ↔
      c.gen = p.prov.gen ∧
      m' = m.setCell p.prov.id { c with borrows := c.borrows + 1 } := by
  constructor
  · intro h
    by_cases hgen : c.gen = p.prov.gen
    · refine ⟨hgen, ?_⟩
      have hstep : m.borrow? p =
          .ok (m.setCell p.prov.id { c with borrows := c.borrows + 1 }) := by
        simp [Mem.borrow?, hl, hgen]
      rw [hstep] at h
      injection h with h'
      exact h'.symm
    · simp [Mem.borrow?, hl, hgen] at h
  · rintro ⟨hgen, hm'⟩
    subst hm'
    simp [Mem.borrow?, hl, hgen]

theorem unborrow?_eq_ok_iff {m m' : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) :
    m.unborrow? p = .ok m' ↔
      c.gen = p.prov.gen ∧ c.borrows ≠ 0 ∧
      m' = m.setCell p.prov.id { c with borrows := c.borrows - 1 } := by
  constructor
  · intro h
    by_cases hgen : c.gen = p.prov.gen
    · by_cases hbr : c.borrows = 0
      · simp [Mem.unborrow?, hl, hgen, hbr] at h
      · refine ⟨hgen, hbr, ?_⟩
        have hstep : m.unborrow? p =
            .ok (m.setCell p.prov.id { c with borrows := c.borrows - 1 }) := by
          simp [Mem.unborrow?, hl, hgen, hbr]
        rw [hstep] at h
        injection h with h'
        exact h'.symm
    · simp [Mem.unborrow?, hl, hgen] at h
  · rintro ⟨hgen, hbr, hm'⟩
    subst hm'
    simp [Mem.unborrow?, hl, hgen, hbr]

theorem retain?_ok_shape {m m' : Mem} {p : Ptr} (h : m.retain? p = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.owner ≠ .borrowed ∧
      m' = m.setCell p.prov.id { c with refs := c.refs + 1 } := by
  cases hl : m.cells p.prov.id with
  | none =>
      cases hb : p.borrowed <;> simp [Mem.retain?, hl, hb] at h
  | some c =>
      obtain ⟨_, hgen, hown, hm'⟩ := (retain?_eq_ok_iff hl).mp h
      exact ⟨c, rfl, hgen, hown, hm'⟩

theorem release?_ok_shape {m m' : Mem} {p : Ptr} (h : m.release? p = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.owner ≠ .borrowed ∧
      c.refs ≠ 0 ∧ m' = m.setCell p.prov.id { c with refs := c.refs - 1 } := by
  cases hl : m.cells p.prov.id with
  | none =>
      cases hb : p.borrowed <;> simp [Mem.release?, hl, hb] at h
  | some c =>
      obtain ⟨_, hgen, hown, hrefs, hm'⟩ := (release?_eq_ok_iff hl).mp h
      exact ⟨c, rfl, hgen, hown, hrefs, hm'⟩

theorem borrow?_ok_shape {m m' : Mem} {p : Ptr} (h : m.borrow? p = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      m' = m.setCell p.prov.id { c with borrows := c.borrows + 1 } := by
  cases hl : m.cells p.prov.id with
  | none =>
      have hstep : m.borrow? p = .error .deadAllocation := by simp [Mem.borrow?, hl]
      rw [hstep] at h
      cases h
  | some c =>
      obtain ⟨hgen, hm'⟩ := (borrow?_eq_ok_iff hl).mp h
      exact ⟨c, rfl, hgen, hm'⟩

theorem unborrow?_ok_shape {m m' : Mem} {p : Ptr} (h : m.unborrow? p = .ok m') :
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.borrows ≠ 0 ∧
      m' = m.setCell p.prov.id { c with borrows := c.borrows - 1 } := by
  cases hl : m.cells p.prov.id with
  | none =>
      have hstep : m.unborrow? p = .error .deadAllocation := by simp [Mem.unborrow?, hl]
      rw [hstep] at h
      cases h
  | some c =>
      obtain ⟨hgen, hbr, hm'⟩ := (unborrow?_eq_ok_iff hl).mp h
      exact ⟨c, rfl, hgen, hbr, hm'⟩

theorem retain?_refs {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbor : p.borrowed = false) (hown : c.owner ≠ .borrowed) :
    m.retain? p = .ok (m.setCell p.prov.id { c with refs := c.refs + 1 }) := by
  simp [Mem.retain?, hbor, hl, hgen, hown]

theorem release?_refs {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbor : p.borrowed = false) (hown : c.owner ≠ .borrowed) (hrefs : c.refs ≠ 0) :
    m.release? p = .ok (m.setCell p.prov.id { c with refs := c.refs - 1 }) := by
  simp [Mem.release?, hbor, hl, hgen, hown, hrefs]

theorem release?_overRelease {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbor : p.borrowed = false) (hown : c.owner ≠ .borrowed) (hrefs : c.refs = 0) :
    m.release? p = .error .overRelease := by
  simp [Mem.release?, hbor, hl, hgen, hown, hrefs]

theorem retain?_borrowed {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbor : p.borrowed = false) (hown : c.owner = .borrowed) :
    m.retain? p = .error .foreignFree := by
  simp [Mem.retain?, hbor, hl, hgen, hown]

theorem release?_borrowed {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbor : p.borrowed = false) (hown : c.owner = .borrowed) :
    m.release? p = .error .foreignFree := by
  simp [Mem.release?, hbor, hl, hgen, hown]

/-- A borrowed view is not an owned reference: retain refuses it. -/
theorem retain?_borrowedPtr {m : Mem} {p : Ptr} (h : p.borrowed = true) :
    m.retain? p = .error .foreignFree := by
  simp [Mem.retain?, h]

theorem release?_borrowedPtr {m : Mem} {p : Ptr} (h : p.borrowed = true) :
    m.release? p = .error .foreignFree := by
  simp [Mem.release?, h]

/-- `borrow?` records one borrow on the cell. -/
theorem borrow?_count {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen) :
    m.borrow? p = .ok (m.setCell p.prov.id { c with borrows := c.borrows + 1 }) := by
  simp [Mem.borrow?, hl, hgen]

/-- `unborrow?` discharges one borrow from the cell. -/
theorem unborrow?_count {m : Mem} {p : Ptr} {c : Cell}
    (hl : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbr : c.borrows ≠ 0) :
    m.unborrow? p = .ok (m.setCell p.prov.id { c with borrows := c.borrows - 1 }) := by
  simp [Mem.unborrow?, hl, hgen, hbr]

theorem retain_wf {m m' : Mem} {p : Ptr} (hwf : m.WF) (h : m.retain? p = .ok m') :
    m'.WF := by
  obtain ⟨c, hl, _, _, hm'⟩ := retain?_ok_shape h
  subst hm'
  exact Mem.setCell_wf hwf hl rfl

theorem release_wf {m m' : Mem} {p : Ptr} (hwf : m.WF) (h : m.release? p = .ok m') :
    m'.WF := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := release?_ok_shape h
  subst hm'
  exact Mem.setCell_wf hwf hl rfl

theorem borrow_wf {m m' : Mem} {p : Ptr} (hwf : m.WF) (h : m.borrow? p = .ok m') :
    m'.WF := by
  obtain ⟨c, hl, _, hm'⟩ := borrow?_ok_shape h
  subst hm'
  exact Mem.setCell_wf hwf hl rfl

theorem unborrow_wf {m m' : Mem} {p : Ptr} (hwf : m.WF) (h : m.unborrow? p = .ok m') :
    m'.WF := by
  obtain ⟨c, hl, _, _, hm'⟩ := unborrow?_ok_shape h
  subst hm'
  exact Mem.setCell_wf hwf hl rfl

theorem retain_preserves_bounds {m m' : Mem} {p : Ptr} (h : m.retain? p = .ok m')
    {q : Ptr} {j : Nat} (hb : q.InBounds m j) : q.InBounds m' j := by
  obtain ⟨c, hl, _, _, hm'⟩ := retain?_ok_shape h
  subst hm'
  exact Mem.setCell_preserves_bounds (c₀ := c) (c := { c with refs := c.refs + 1 })
    hl rfl rfl hb

theorem release_preserves_bounds {m m' : Mem} {p : Ptr} (h : m.release? p = .ok m')
    {q : Ptr} {j : Nat} (hb : q.InBounds m j) : q.InBounds m' j := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := release?_ok_shape h
  subst hm'
  exact Mem.setCell_preserves_bounds (c₀ := c) (c := { c with refs := c.refs - 1 })
    hl rfl rfl hb

theorem borrow_preserves_bounds {m m' : Mem} {p : Ptr} (h : m.borrow? p = .ok m')
    {q : Ptr} {j : Nat} (hb : q.InBounds m j) : q.InBounds m' j := by
  obtain ⟨c, hl, _, hm'⟩ := borrow?_ok_shape h
  subst hm'
  exact Mem.setCell_preserves_bounds (c₀ := c) (c := { c with borrows := c.borrows + 1 })
    hl rfl rfl hb

theorem unborrow_preserves_bounds {m m' : Mem} {p : Ptr} (h : m.unborrow? p = .ok m')
    {q : Ptr} {j : Nat} (hb : q.InBounds m j) : q.InBounds m' j := by
  obtain ⟨c, hl, _, _, hm'⟩ := unborrow?_ok_shape h
  subst hm'
  exact Mem.setCell_preserves_bounds (c₀ := c) (c := { c with borrows := c.borrows - 1 })
    hl rfl rfl hb

/-- A borrow blocks the free of the borrowed allocation. -/
theorem borrow_then_free_stillBorrowed {m m₁ : Mem} {p : Ptr} {c : Cell}
    (h : m.borrow? p = .ok m₁) (hl : m.cells p.prov.id = some c)
    (hgen : c.gen = p.prov.gen) (hown : c.owner = .zig) (hrefs : c.refs = 0)
    (hoff : p.offset = 0) (hbor : p.borrowed = false) :
    m₁.free? p = .error .stillBorrowed := by
  obtain ⟨c', hlc', hgenc', hm₁⟩ := borrow?_ok_shape h
  have hcc : c' = c := by
    rw [hlc'] at hl
    exact Option.some.inj hl
  subst hm₁
  have hcell : (m.setCell p.prov.id { c' with borrows := c'.borrows + 1 }).cells p.prov.id
      = some { c' with borrows := c'.borrows + 1 } := by
    simp [Mem.setCell]
  refine Mem.free?_stillBorrowed hcell ?_ ?_ ?_ ?_ hoff hbor
  · exact hgenc'
  · rw [hcc]; exact hown
  · rw [hcc]; exact hrefs
  · simp

end Mem

/-! ## The machine -/

structure Handle where
  ptr : Ptr
  len : Nat
deriving DecidableEq, Repr

structure Machine where
  mem : Mem
  regs : List (Nat × Handle)
  nextReg : Nat

namespace Machine

def lookupReg : List (Nat × Handle) → Nat → Option Handle
  | [], _ => none
  | (r, h) :: rest, r' => if r = r' then some h else lookupReg rest r'

def dropAlloc (regs : List (Nat × Handle)) (id : AllocId) : List (Nat × Handle) :=
  regs.filter (fun e => decide (e.2.ptr.prov.id ≠ id))

inductive Instr where
  | alloc (extent : Nat) (owner : Owner) (reg : Nat)
  | free (r : Nat)
  | load (r : Nat) (i : Nat)
  | store (r : Nat) (i : Nat) (v : Nat)
  | retain (r : Nat)
  | release (r : Nat)
  | borrow (r : Nat)
  | unborrow (r : Nat)
deriving DecidableEq, Repr

/-- One instruction; `none` is the machine's memory-fault report. -/
def step (M : Machine) : Instr → Option Machine
  | .alloc extent owner reg =>
      let q := M.mem.alloc extent owner
      some { mem := q.2, regs := (reg, ⟨q.1, extent⟩) :: M.regs
             nextReg := M.nextReg + 1 }
  | .free r =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match M.mem.free? h.ptr with
          | .ok m' => some { M with mem := m', regs := dropAlloc M.regs h.ptr.prov.id }
          | .error _ => none
  | .load r i =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match h.ptr.load? M.mem i with
          | .ok _ => some M
          | .error _ => none
  | .store r i v =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match h.ptr.store? M.mem i v with
          | .ok m' => some { M with mem := m' }
          | .error _ => none
  | .retain r =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match M.mem.retain? h.ptr with
          | .ok m' => some { M with mem := m' }
          | .error _ => none
  | .release r =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match M.mem.release? h.ptr with
          | .ok m' => some { M with mem := m' }
          | .error _ => none
  | .borrow r =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match M.mem.borrow? h.ptr with
          | .ok m' =>
              some { M with
                     mem := m'
                     regs := M.regs.map (fun e =>
                       if e.1 = r then (e.1, { e.2 with ptr := e.2.ptr.asBorrowed })
                       else e) }
          | .error _ => none
  | .unborrow r =>
      match lookupReg M.regs r with
      | none => none
      | some h =>
          match M.mem.unborrow? h.ptr with
          | .ok m' =>
              some { M with
                     mem := m'
                     regs := M.regs.map (fun e =>
                       if e.1 = r then
                         (e.1, { e.2 with ptr := { e.2.ptr with borrowed := false } })
                       else e) }
          | .error _ => none

/-- The machine invariant: WF memory and every registered handle in bounds for
every index below its length. -/
structure Safe (M : Machine) : Prop where
  wf : M.mem.WF
  handles : ∀ (r : Nat) (h : Handle), (r, h) ∈ M.regs →
    ∀ i, i < h.len → h.ptr.InBounds M.mem i

theorem lookupReg_some {regs : List (Nat × Handle)} {r : Nat} {h : Handle}
    (hl : lookupReg regs r = some h) : (r, h) ∈ regs := by
  induction regs with
  | nil => simp [Machine.lookupReg] at hl
  | cons e rest ih =>
      obtain ⟨r', h'⟩ := e
      by_cases hrr : r' = r
      · simp only [Machine.lookupReg, ite_eq_left hrr] at hl
        have hh : h = h' := (Option.some.inj hl).symm
        rw [hh, ← hrr]
        exact List.mem_cons_self
      · simp only [Machine.lookupReg, ite_eq_right hrr] at hl
        exact List.mem_cons_of_mem (r', h') (ih hl)

theorem lookupReg_none {regs : List (Nat × Handle)} {r : Nat}
    (hl : lookupReg regs r = none) : ∀ h, (r, h) ∉ regs := by
  induction regs with
  | nil => intro h; simp
  | cons e rest ih =>
      obtain ⟨r', h'⟩ := e
      by_cases hrr : r' = r
      · simp only [Machine.lookupReg, ite_eq_left hrr] at hl
        cases hl
      · simp only [Machine.lookupReg, ite_eq_right hrr] at hl
        intro h hmem
        rw [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact hrr (congrArg Prod.fst heq).symm
        · exact ih hl h hmem

theorem mem_dropAlloc {regs : List (Nat × Handle)} {id : AllocId} {e : Nat × Handle}
    (h : e ∈ dropAlloc regs id) : e ∈ regs ∧ e.2.ptr.prov.id ≠ id := by
  unfold Machine.dropAlloc at h
  rw [List.mem_filter] at h
  obtain ⟨hmem, hdec⟩ := h
  exact ⟨hmem, of_decide_eq_true hdec⟩

/-- Two pointers with the same provenance, offset and width have the same
in-bounds elements. -/
theorem inBounds_congr {p q : Ptr} {m : Mem} {j : Nat} (h1 : p.prov = q.prov)
    (h2 : p.offset = q.offset) (h3 : p.width = q.width) (hb : p.InBounds m j) :
    q.InBounds m j := by
  obtain ⟨c, hc, hg, hbd⟩ := hb
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [← h1]; exact hc
  · rw [← h1]; exact hg
  · rw [← h2, ← h3]; exact hbd

/-- Inverting one entry of a register map that only changes the borrowed view. -/
theorem mem_map_regs {regs : List (Nat × Handle)} {r : Nat} {e' : Nat × Handle}
    {f : Handle → Handle}
    (hflen : ∀ h, (f h).len = h.len)
    (hfprov : ∀ h, h.ptr.prov = (f h).ptr.prov)
    (hfoff : ∀ h, h.ptr.offset = (f h).ptr.offset)
    (hfwid : ∀ h, h.ptr.width = (f h).ptr.width)
    (h : e' ∈ regs.map (fun e => if e.1 = r then (e.1, f e.2) else e)) :
    ∃ e, e ∈ regs ∧ e.2.len = e'.2.len ∧ e.2.ptr.prov = e'.2.ptr.prov ∧
      e.2.ptr.offset = e'.2.ptr.offset ∧ e.2.ptr.width = e'.2.ptr.width := by
  rw [List.mem_map] at h
  obtain ⟨e, he, hfe⟩ := h
  by_cases her : e.1 = r
  · have hpair : (e.1, f e.2) = e' := by simpa [her] using hfe
    have h2 : f e.2 = e'.2 := congrArg Prod.snd hpair
    refine ⟨e, he, ?_, ?_, ?_, ?_⟩
    · rw [← h2, hflen]
    · rw [← h2, hfprov]
    · rw [← h2, hfoff]
    · rw [← h2, hfwid]
  · have hpair : e = e' := by simpa [her] using hfe
    rw [← hpair]
    exact ⟨e, he, rfl, rfl, rfl, rfl⟩

/-- Every successful instruction of a safe machine leaves a safe machine. -/
theorem step_safe {M M' : Machine} {ins : Instr} (hM : M.Safe)
    (hs : step M ins = some M') : M'.Safe := by
  cases ins with
  | alloc extent owner reg =>
      have hstep : step M (.alloc extent owner reg) =
          some { mem := (M.mem.alloc extent owner).2,
                 regs := (reg, ⟨(M.mem.alloc extent owner).1, extent⟩) :: M.regs,
                 nextReg := M.nextReg + 1 } := by
        simp only [Machine.step]
      rw [hstep] at hs
      injection hs with hM'
      subst M'
      refine ⟨Mem.alloc_wf hM.wf extent owner, ?_⟩
      intro r h hmem i hi
      rw [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · obtain ⟨-, rfl⟩ := heq
        have hi' : i < extent := hi
        obtain ⟨c, hc, hgen, hext⟩ := Mem.alloc_cell M.mem extent owner
        refine ⟨c, hc, hgen, ?_⟩
        show (M.mem.alloc extent owner).1.offset + i * (M.mem.alloc extent owner).1.width
            + (M.mem.alloc extent owner).1.width ≤ c.extent
        rw [Mem.alloc_ptr_offset, Mem.alloc_ptr_width, hext]
        omega
      · exact Mem.alloc_preserves_bounds hM.wf (hM.handles r h hmem i hi)
  | free r =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.free r) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hfr : M.mem.free? hnd.ptr with
          | error f =>
              have hstep : step M (.free r) = none := by
                simp only [Machine.step, hlk, hfr]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.free r) =
                  some { M with mem := m₁, regs := dropAlloc M.regs hnd.ptr.prov.id } := by
                simp only [Machine.step, hlk, hfr]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Mem.free_wf hM.wf hfr, ?_⟩
              intro r' h' hmem i hi
              obtain ⟨hmem0, hid⟩ := mem_dropAlloc hmem
              exact Mem.free_preserves_bounds hM.wf hfr hid (hM.handles r' h' hmem0 i hi)
  | load r i =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.load r i) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hld : hnd.ptr.load? M.mem i with
          | error f =>
              have hstep : step M (.load r i) = none := by
                simp only [Machine.step, hlk, hld]
              rw [hstep] at hs
              cases hs
          | ok n =>
              have hstep : step M (.load r i) = some M := by
                simp only [Machine.step, hlk, hld]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              exact hM
  | store r i v =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.store r i v) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hst : hnd.ptr.store? M.mem i v with
          | error f =>
              have hstep : step M (.store r i v) = none := by
                simp only [Machine.step, hlk, hst]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.store r i v) = some { M with mem := m₁ } := by
                simp only [Machine.step, hlk, hst]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Ptr.store_wf hM.wf hst, ?_⟩
              intro r' h' hmem j hj
              exact Ptr.store_preserves_bounds hst (hM.handles r' h' hmem j hj)
  | retain r =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.retain r) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hrt : M.mem.retain? hnd.ptr with
          | error f =>
              have hstep : step M (.retain r) = none := by
                simp only [Machine.step, hlk, hrt]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.retain r) = some { M with mem := m₁ } := by
                simp only [Machine.step, hlk, hrt]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Mem.retain_wf hM.wf hrt, ?_⟩
              intro r' h' hmem j hj
              exact Mem.retain_preserves_bounds hrt (hM.handles r' h' hmem j hj)
  | release r =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.release r) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hrl : M.mem.release? hnd.ptr with
          | error f =>
              have hstep : step M (.release r) = none := by
                simp only [Machine.step, hlk, hrl]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.release r) = some { M with mem := m₁ } := by
                simp only [Machine.step, hlk, hrl]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Mem.release_wf hM.wf hrl, ?_⟩
              intro r' h' hmem j hj
              exact Mem.release_preserves_bounds hrl (hM.handles r' h' hmem j hj)
  | borrow r =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.borrow r) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hbr : M.mem.borrow? hnd.ptr with
          | error f =>
              have hstep : step M (.borrow r) = none := by
                simp only [Machine.step, hlk, hbr]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.borrow r) =
                  some { M with
                         mem := m₁
                         regs := M.regs.map (fun e =>
                           if e.1 = r then (e.1, { e.2 with ptr := e.2.ptr.asBorrowed })
                           else e) } := by
                simp only [Machine.step, hlk, hbr]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Mem.borrow_wf hM.wf hbr, ?_⟩
              intro r' h' hmem j hj
              obtain ⟨e, he, hlen, hprov, hoff, hwid⟩ :=
                mem_map_regs (f := fun h => { h with ptr := h.ptr.asBorrowed })
                  (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hmem
              have hj' : j < e.2.len := by rw [hlen]; exact hj
              exact inBounds_congr hprov hoff hwid
                (Mem.borrow_preserves_bounds hbr (hM.handles e.1 e.2 he j hj'))
  | unborrow r =>
      cases hlk : lookupReg M.regs r with
      | none =>
          have hstep : step M (.unborrow r) = none := by simp only [Machine.step, hlk]
          rw [hstep] at hs
          cases hs
      | some hnd =>
          cases hun : M.mem.unborrow? hnd.ptr with
          | error f =>
              have hstep : step M (.unborrow r) = none := by
                simp only [Machine.step, hlk, hun]
              rw [hstep] at hs
              cases hs
          | ok m₁ =>
              have hstep : step M (.unborrow r) =
                  some { M with
                         mem := m₁
                         regs := M.regs.map (fun e =>
                           if e.1 = r then
                             (e.1, { e.2 with ptr := { e.2.ptr with borrowed := false } })
                           else e) } := by
                simp only [Machine.step, hlk, hun]
              rw [hstep] at hs
              injection hs with hM'
              subst M'
              refine ⟨Mem.unborrow_wf hM.wf hun, ?_⟩
              intro r' h' hmem j hj
              obtain ⟨e, he, hlen, hprov, hoff, hwid⟩ :=
                mem_map_regs (f := fun h => { h with ptr := { h.ptr with borrowed := false } })
                  (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hmem
              have hj' : j < e.2.len := by rw [hlen]; exact hj
              exact inBounds_congr hprov hoff hwid
                (Mem.unborrow_preserves_bounds hun (hM.handles e.1 e.2 he j hj'))

end Machine

/-! ## Z0 compatibility -/

namespace Ptr

/-- View an M1 pointer as a Z0 pointer descriptor at a matching element type. -/
def toPtrDesc? (p : Ptr) (elem : Zjson.Core.Ty) : Option PtrDesc :=
  if elem.bytes = p.width then
    some ⟨p.prov.id, p.offset, elem, p.isConst, true⟩
  else none

theorem toPtrDesc?_elem {p : Ptr} {elem : Zjson.Core.Ty} {pd : PtrDesc}
    (h : p.toPtrDesc? elem = some pd) :
    pd.elem = elem ∧ pd.elem.bytes = p.width ∧ pd.alloc = p.prov.id ∧
      pd.offset = p.offset ∧ pd.isConst = p.isConst := by
  unfold Ptr.toPtrDesc? at h
  by_cases hc : elem.bytes = p.width
  · rw [ite_eq_left hc] at h
    injection h with hpd
    rw [← hpd]
    exact ⟨rfl, hc, rfl, rfl, rfl⟩
  · rw [ite_eq_right hc] at h
    cases h

end Ptr

/-- The model's initialization check agrees with a per-byte initialization fact. -/
theorem z0_uninit?_eq_none {a : Zjson.Semantics.Model.Alloc} {base n : Nat}
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Zjson.Semantics.Model.Ptr.uninit? a base n = none := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show (if a.readable (base + k) then
              Zjson.Semantics.Model.Ptr.uninit? a base k
            else some Zjson.Semantics.Model.MemFault.uninitializedRead) = none
      rw [h k (Nat.lt_succ_self k), ite_eq_left rfl]
      exact ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))

/-- A pointer descriptor whose element range is in bounds and initialized has a
fault-free Z0 read query. -/
private theorem z0_readFault?_eq_none {m : Mem} {p : Ptr} {pd : PtrDesc} {i : Nat}
    {c : Cell}
    (hall : pd.alloc = p.prov.id) (hoff : pd.offset = p.offset)
    (hbytes : pd.elem.bytes = p.width)
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hbnd : p.offset + i * p.width + p.width ≤ c.extent)
    (hinit : ∀ k, k < p.width → c.init (p.offset + i * p.width + k) = true) :
    Zjson.Semantics.Model.Ptr.readFault? pd m.toHeap i = none := by
  unfold Zjson.Semantics.Model.Ptr.readFault?
  have hlook : m.toHeap.lookup pd.alloc = some c.toAlloc := by
    rw [hall]
    simp [Mem.toHeap, Zjson.Semantics.Model.Heap.lookup, hc]
  simp only [hlook]
  have hbnd' : pd.offset + i * pd.elem.bytes + pd.elem.bytes ≤ c.toAlloc.extent := by
    rw [hoff, hbytes]
    exact hbnd
  rw [ite_eq_left (by rw [decide_eq_true_eq]; exact hbnd')]
  apply z0_uninit?_eq_none
  intro k hk
  have hkt : k < p.width := by rw [← hbytes]; exact hk
  have hlt : pd.offset + i * pd.elem.bytes + k < c.toAlloc.extent := by
    have hExt : c.toAlloc.extent = c.extent := rfl
    rw [hExt, hoff, hbytes]
    omega
  have hinit' : c.toAlloc.init (pd.offset + i * pd.elem.bytes + k) = true := by
    rw [hoff, hbytes]
    exact hinit k hkt
  simp [Zjson.Semantics.Model.Alloc.readable, Zjson.Semantics.Model.Alloc.inBounds,
    hlt, hinit']

/-- An M1 successful load is the same value as the Z0 read. -/
theorem z0_read_eq {m : Mem} {p : Ptr} {elem : Zjson.Core.Ty} {pd : PtrDesc}
    {i n : Nat} (hpd : p.toPtrDesc? elem = some pd) (h : p.load? m i = .ok n) :
    Zjson.Semantics.Model.Ptr.read? pd m.toHeap i = .ok n := by
  obtain ⟨c, hc, hgen, hbnd, hall, hn⟩ := Ptr.load?_ok_shape h
  obtain ⟨-, hpd_bytes, hpd_alloc, hpd_off, -⟩ := Ptr.toPtrDesc?_elem hpd
  have hinit : ∀ k, k < p.width → c.init (p.offset + i * p.width + k) = true :=
    fun k hk => List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  have hnf := z0_readFault?_eq_none hpd_alloc hpd_off hpd_bytes hc hgen hbnd hinit
  have hlook : m.toHeap.lookup pd.alloc = some c.toAlloc := by
    rw [hpd_alloc]
    simp [Mem.toHeap, Zjson.Semantics.Model.Heap.lookup, hc]
  rw [hn]
  unfold Zjson.Semantics.Model.Ptr.read?
  rw [hnf]
  simp only [hlook, hpd_off, hpd_bytes]
  rfl

/-- An M1 readable element reads through the Z0 pointer model. -/
theorem z0_read_sound {m : Mem} {p : Ptr} {elem : Zjson.Core.Ty} {pd : PtrDesc}
    {i : Nat} (hpd : p.toPtrDesc? elem = some pd) (h : p.Readable m i) :
    ∃ n, Zjson.Semantics.Model.Ptr.read? pd m.toHeap i = .ok n := by
  obtain ⟨n, hn⟩ := Ptr.readable_load h
  exact ⟨n, z0_read_eq hpd hn⟩

namespace Mem

/-- The heap image of a cell replacement is the replacement of the images. -/
theorem toHeap_setCell (m : Mem) (id : AllocId) (c : Cell) :
    (m.setCell id c).toHeap =
      Zjson.Semantics.Model.Heap.setAlloc m.toHeap id c.toAlloc := by
  cases m with
  | mk cells gens nextId freeList =>
    simp only [Mem.setCell, Mem.toHeap, Zjson.Semantics.Model.Heap.setAlloc,
      Zjson.Semantics.Model.Heap.mk.injEq]
    funext j
    by_cases hji : j = id <;> simp [hji]

end Mem

private theorem heap_setAlloc_lookup (h : Zjson.Semantics.Model.Heap) (id : AllocId)
    (a : Zjson.Semantics.Model.Alloc) :
    (Zjson.Semantics.Model.Heap.setAlloc h id a).lookup id = some a := by
  simp [Zjson.Semantics.Model.Heap.setAlloc, Zjson.Semantics.Model.Heap.lookup]

private theorem heap_setAlloc_self {h : Zjson.Semantics.Model.Heap} {id : AllocId}
    {a : Zjson.Semantics.Model.Alloc} (hl : h.lookup id = some a) :
    Zjson.Semantics.Model.Heap.setAlloc h id a = h := by
  cases h with
  | mk allocs =>
    simp only [Zjson.Semantics.Model.Heap.lookup] at hl
    simp only [Zjson.Semantics.Model.Heap.setAlloc,
      Zjson.Semantics.Model.Heap.mk.injEq]
    funext j
    by_cases hji : j = id
    · rw [hji]
      simp [hl]
    · simp [hji]

private theorem heap_setAlloc_setAlloc (h : Zjson.Semantics.Model.Heap) (id : AllocId)
    (a₁ a₂ : Zjson.Semantics.Model.Alloc) :
    Zjson.Semantics.Model.Heap.setAlloc
        (Zjson.Semantics.Model.Heap.setAlloc h id a₁) id a₂ =
      Zjson.Semantics.Model.Heap.setAlloc h id a₂ := by
  cases h with
  | mk allocs =>
    simp only [Zjson.Semantics.Model.Heap.setAlloc,
      Zjson.Semantics.Model.Heap.mk.injEq]
    funext j
    by_cases hji : j = id <;> simp [hji]

private theorem heap_setByte_setAlloc {h : Zjson.Semantics.Model.Heap} {id : AllocId}
    {a : Zjson.Semantics.Model.Alloc} (hl : h.lookup id = some a) (j : Nat)
    (w : UInt8) :
    h.setByte id j w =
      Zjson.Semantics.Model.Heap.setAlloc h id (a.setByte j w) := by
  simp [Zjson.Semantics.Model.Heap.setByte, hl]

/-- A byte write after a `setAlloc` at the same identity rewrites that
allocation; the composed heap is the `setAlloc` of the written allocation. -/
theorem z0_heap_setByte_setAlloc (h : Zjson.Semantics.Model.Heap) (id : AllocId)
    (a : Zjson.Semantics.Model.Alloc) (j : Nat) (w : UInt8) :
    (h.setAlloc id a).setByte id j w = h.setAlloc id (a.setByte j w) := by
  have hl : (Zjson.Semantics.Model.Heap.setAlloc h id a).lookup id = some a :=
    heap_setAlloc_lookup h id a
  rw [show (Zjson.Semantics.Model.Heap.setAlloc h id a).setByte id j w =
      Zjson.Semantics.Model.Heap.setAlloc
        (Zjson.Semantics.Model.Heap.setAlloc h id a) id (a.setByte j w)
        from heap_setByte_setAlloc hl j w]
  exact heap_setAlloc_setAlloc h id a (a.setByte j w)

/-- The store loop's step agrees with the range notation one index later. -/
private theorem alloc_setByte_range (a : Zjson.Semantics.Model.Alloc)
    (base v n k : Nat) (hk : k < n) :
    ({ a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))) with
        bytes := fun j =>
          if j < base + n ∧ base + (k + 1) ≤ j then
            UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
          else (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))).bytes j
        init := fun j =>
          if j < base + n ∧ base + (k + 1) ≤ j then true
          else (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))).init j }
        : Zjson.Semantics.Model.Alloc) =
      ({ a with
        bytes := fun j =>
          if j < base + n ∧ base + k ≤ j then
            UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
          else a.bytes j
        init := fun j =>
          if j < base + n ∧ base + k ≤ j then true else a.init j }
        : Zjson.Semantics.Model.Alloc) := by
  cases a with
  | mk ext byt ini =>
    rw [Zjson.Semantics.Model.Alloc.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · funext j
      by_cases h1 : j < base + n ∧ base + (k + 1) ≤ j
      · have h2 : j < base + n ∧ base + k ≤ j := ⟨h1.1, by omega⟩
        simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2]
      · by_cases h2 : j < base + n ∧ base + k ≤ j
        · have hjk : j = base + k := by
            have hlt : ¬ base + (k + 1) ≤ j := fun hle => h1 ⟨h2.1, hle⟩
            omega
          subst hjk
          simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2, Nat.add_sub_cancel]
        · have hjk : j ≠ base + k := by
            intro he
            apply h2
            rw [he]
            exact ⟨by omega, Nat.le_refl _⟩
          simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2, hjk]
    · funext j
      by_cases h1 : j < base + n ∧ base + (k + 1) ≤ j
      · have h2 : j < base + n ∧ base + k ≤ j := ⟨h1.1, by omega⟩
        simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2]
      · by_cases h2 : j < base + n ∧ base + k ≤ j
        · have hjk : j = base + k := by
            have hlt : ¬ base + (k + 1) ≤ j := fun hle => h1 ⟨h2.1, hle⟩
            omega
          subst hjk
          simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2]
        · have hjk : j ≠ base + k := by
            intro he
            apply h2
            rw [he]
            exact ⟨by omega, Nat.le_refl _⟩
          simp [Zjson.Semantics.Model.Alloc.setByte, h1, h2, hjk]

private theorem z0_storeLoop_aux (id : AllocId) (base v : Nat) :
    (m : Nat) → ∀ (h : Zjson.Semantics.Model.Heap)
      (a : Zjson.Semantics.Model.Alloc) (n k : Nat),
      n - k = m → k ≤ n → h.lookup id = some a →
      Zjson.Semantics.Model.Ptr.storeLoop h id base v n k =
        Zjson.Semantics.Model.Heap.setAlloc h id
          { a with
            bytes := fun j =>
              if j < base + n ∧ base + k ≤ j then
                UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
              else a.bytes j
            init := fun j =>
              if j < base + n ∧ base + k ≤ j then true else a.init j }
  | 0, h, a, n, k, hm, hk, hl => by
      have hnk : n ≤ k := by omega
      rw [Zjson.Semantics.Model.Ptr.storeLoop.eq_def,
        ite_eq_right (by omega : ¬ k < n)]
      have hr : ({ a with
            bytes := fun j =>
              if j < base + n ∧ base + k ≤ j then
                UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
              else a.bytes j
            init := fun j =>
              if j < base + n ∧ base + k ≤ j then true else a.init j }
          : Zjson.Semantics.Model.Alloc) = a := by
        cases a with
        | mk ext byt ini =>
          rw [Zjson.Semantics.Model.Alloc.mk.injEq]
          refine ⟨rfl, ?_, ?_⟩
          · funext j
            rw [ite_eq_right (by omega : ¬ (j < base + n ∧ base + k ≤ j))]
          · funext j
            rw [ite_eq_right (by omega : ¬ (j < base + n ∧ base + k ≤ j))]
      rw [hr]
      exact (heap_setAlloc_self hl).symm
  | m + 1, h, a, n, k, hm, hk, hl => by
      have hlt : k < n := by omega
      rw [Zjson.Semantics.Model.Ptr.storeLoop.eq_def, ite_eq_left hlt]
      rw [heap_setByte_setAlloc hl]
      cases a with
      | mk ext byt ini =>
        rw [z0_storeLoop_aux id base v m
          (Zjson.Semantics.Model.Heap.setAlloc h id
            ((Zjson.Semantics.Model.Alloc.mk ext byt ini).setByte (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k)))))
          ((Zjson.Semantics.Model.Alloc.mk ext byt ini).setByte (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          n (k + 1) (by omega) (by omega)
          (heap_setAlloc_lookup h id _)]
        rw [heap_setAlloc_setAlloc]
        refine congrArg
          (Zjson.Semantics.Model.Heap.setAlloc h id) ?_
        exact alloc_setByte_range (Zjson.Semantics.Model.Alloc.mk ext byt ini)
          base v n k hlt

/-- The Z0 byte-write loop started at step `k` is one range update of the
target allocation: bytes `[base + k, base + n)` carry the little-endian word
and are initialized, everything else is untouched. -/
theorem z0_storeLoop_eq (h : Zjson.Semantics.Model.Heap) (id : AllocId)
    (a : Zjson.Semantics.Model.Alloc) (hl : h.lookup id = some a)
    (base v n k : Nat) (hk : k ≤ n) :
    Zjson.Semantics.Model.Ptr.storeLoop h id base v n k =
      h.setAlloc id
        { a with
          bytes := fun j =>
            if j < base + n ∧ base + k ≤ j then
              UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
            else a.bytes j
          init := fun j =>
            if j < base + n ∧ base + k ≤ j then true else a.init j } :=
  z0_storeLoop_aux id base v (n - k) h a n k rfl hk hl

/-- The Z0 heap write is exactly the M1 image of the M1 store. -/
theorem z0_write_sound {m m' : Mem} {p : Ptr} {elem : Zjson.Core.Ty} {pd : PtrDesc}
    {i v : Nat} (hpd : p.toPtrDesc? elem = some pd) (h : p.store? m i v = .ok m') :
    Zjson.Semantics.Model.Ptr.write? pd m.toHeap i v = .ok m'.toHeap := by
  obtain ⟨c, hc, hconst, hgen, hbnd, hm'⟩ := Ptr.store?_ok_shape h
  obtain ⟨-, hpd_bytes, hpd_alloc, hpd_off, hpd_const⟩ := Ptr.toPtrDesc?_elem hpd
  have hlook : m.toHeap.lookup pd.alloc = some c.toAlloc := by
    rw [hpd_alloc]
    simp [Mem.toHeap, Zjson.Semantics.Model.Heap.lookup, hc]
  have hlook' : m.toHeap.lookup p.prov.id = some c.toAlloc := by
    rw [← hpd_alloc]
    exact hlook
  have hc0 : pd.isConst = false := by rw [hpd_const]; exact hconst
  have hnf : Zjson.Semantics.Model.Ptr.writeFault? pd m.toHeap i = none := by
    unfold Zjson.Semantics.Model.Ptr.writeFault?
    rw [ite_eq_right (by simp [hc0])]
    simp only [hlook]
    rw [ite_eq_left (by rw [decide_eq_true_eq, hpd_off, hpd_bytes]; exact hbnd)]
  have hwrite : Zjson.Semantics.Model.Ptr.write? pd m.toHeap i v =
      .ok (Zjson.Semantics.Model.Ptr.storeLoop m.toHeap pd.alloc
        (pd.offset + i * pd.elem.bytes) v pd.elem.bytes 0) := by
    simp [Zjson.Semantics.Model.Ptr.write?, hnf]
  rw [hwrite]
  rw [hm', hpd_alloc, hpd_off, hpd_bytes]
  rw [z0_storeLoop_eq m.toHeap p.prov.id c.toAlloc hlook'
    (p.offset + i * p.width) v p.width 0 (Nat.zero_le p.width)]
  rw [Mem.toHeap_setCell]
  refine congrArg Except.ok
    (congrArg (Zjson.Semantics.Model.Heap.setAlloc m.toHeap p.prov.id) ?_)
  cases c with
  | mk gen ext byt ini refs brs own =>
    rw [Zjson.Semantics.Model.Alloc.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · funext j
      simp [Cell.writeBytes, Cell.toAlloc, Nat.add_zero]
    · funext j
      simp [Cell.writeBytes, Cell.toAlloc, Nat.add_zero]

theorem z0_checked_ptr_read {m : Mem} {p : Ptr} {elem : Zjson.Core.Ty}
    {pd : PtrDesc} {i : Nat} (hpd : p.toPtrDesc? elem = some pd) (h : p.Readable m i) :
    Zjson.Semantics.Exec.CheckedPtrRead pd m.toHeap i := by
  exact Zjson.Semantics.Exec.checkedPtrRead_iff.mp (z0_read_sound hpd h)

/-- A one-byte-element handle that is in bounds at every index and whose bytes are
initialized is a checked Z0 slice read at every index below its length. -/
theorem z0_checked_read {m : Mem} {p : Ptr} {len k : Nat}
    (hwidth : p.width = 1) (hlen : 0 < len)
    (hb : ∀ i, i < len → p.InBounds m i)
    (hinit : ∀ j, j < len → ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.init (p.offset + j) = true)
    (hk : k < len) :
    Zjson.Semantics.Exec.CheckedRead ⟨p.prov.id, p.offset, len, .readOnly⟩ m.toHeap k := by
  obtain ⟨c, hc, hgen, hbnd⟩ := hb (len - 1) (by omega)
  obtain ⟨c', hc', hgen', hinit'⟩ := hinit k hk
  have hcc : c' = c := by
    rw [hc'] at hc
    exact Option.some.inj hc
  subst c'
  have hstop : p.offset + len ≤ c.extent := by
    rw [hwidth] at hbnd
    omega
  have hlook : m.toHeap.lookup p.prov.id = some c.toAlloc := by
    simp [Mem.toHeap, Zjson.Semantics.Model.Heap.lookup, hc]
  unfold Zjson.Semantics.Exec.CheckedRead
  unfold Zjson.Semantics.Model.Slice.readFault?
  have hbf : Zjson.Semantics.Model.Slice.boundsFault?
      ⟨p.prov.id, p.offset, len, .readOnly⟩ m.toHeap = none := by
    unfold Zjson.Semantics.Model.Slice.boundsFault?
    simp only [hlook]
    rw [ite_eq_left (by
      show p.offset + len ≤ c.extent
      exact hstop)]
  rw [hbf]
  rw [ite_eq_left hk]
  simp only [hlook]
  rw [ite_eq_left (by
    show c.init (p.offset + k) = true
    exact hinit')]

/-- A safe machine's handle, with its bytes initialized, is a checked Z0 pointer
read. -/
theorem machine_safe_checked_ptr_read {M : Machine} (h : M.Safe) {r : Nat}
    {h' : Handle} (hm : (r, h') ∈ M.regs) {elem : Zjson.Core.Ty} {pd : PtrDesc}
    {i : Nat} (hpd : h'.ptr.toPtrDesc? elem = some pd) (hi : i < h'.len)
    (hinit : h'.ptr.Initialized M.mem i) :
    Zjson.Semantics.Exec.CheckedPtrRead pd M.mem.toHeap i := by
  obtain ⟨c₁, hc₁, hg₁, hb₁⟩ := h.handles r h' hm i hi
  obtain ⟨c₂, hc₂, _, hi₂⟩ := hinit
  rw [hc₁] at hc₂
  have hcc : c₁ = c₂ := Option.some.inj hc₂
  subst c₂
  obtain ⟨-, hpd_bytes, hpd_alloc, hpd_off, -⟩ := Ptr.toPtrDesc?_elem hpd
  exact z0_readFault?_eq_none hpd_alloc hpd_off hpd_bytes hc₁ hg₁ hb₁ hi₂

/-! ## The CPython invocation image -/

/-- The largest heap id plus one, the image's id horizon. -/
def heapNextId (h : Zjson.CPython.Heap) : Nat :=
  h.foldl (fun acc e => Nat.max acc (e.1 + 1)) 0

theorem heapNextId_ge (h : Zjson.CPython.Heap) (acc : Nat) :
    acc ≤ h.foldl (fun a e => Nat.max a (e.1 + 1)) acc := by
  induction h generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons e rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc (e.1 + 1)) (ih (Nat.max acc (e.1 + 1)))

private theorem heap_lookup_lt_foldl (h : Zjson.CPython.Heap) :
    ∀ (acc : Nat) (id : Zjson.CPython.ObjId) (e : Zjson.CPython.HeapObject),
      h.lookup id = some e →
        id + 1 ≤ h.foldl (fun a e => Nat.max a (e.1 + 1)) acc := by
  induction h with
  | nil => intro acc id e hl; simp [Zjson.CPython.Heap.lookup] at hl
  | cons c rest ih =>
      intro acc id e hl
      obtain ⟨i, e₀⟩ := c
      simp only [Zjson.CPython.Heap.lookup] at hl
      by_cases hic : i = id
      · rw [ite_eq_left hic] at hl
        rw [List.foldl_cons]
        have h1 : id + 1 ≤ Nat.max acc (i + 1) := by
          rw [hic]
          exact Nat.le_max_right acc (id + 1)
        exact Nat.le_trans h1 (heapNextId_ge rest (Nat.max acc (i + 1)))
      · rw [ite_eq_right hic] at hl
        rw [List.foldl_cons]
        exact ih (Nat.max acc (i + 1)) id e hl

theorem heap_lookup_lt_heapNextId {h : Zjson.CPython.Heap}
    {id : Zjson.CPython.ObjId} {e : Zjson.CPython.HeapObject}
    (acc : Nat) (hl : h.lookup id = some e) :
    id + 1 ≤ h.foldl (fun a e => Nat.max a (e.1 + 1)) acc :=
  heap_lookup_lt_foldl h acc id e hl

namespace Mem

/-- The M1 image of a C2 invocation: one initialized byte cell per live object,
generation zero, refcount and borrow count read from the invocation. -/
def ofInvocation (s : Zjson.CPython.Invocation) : Mem :=
  { cells := fun id =>
      (s.heap.lookup id).map (fun _ =>
        { gen := 0
          extent := 1
          bytes := fun _ => 0
          init := fun _ => true
          refs := s.referenceCount id
          borrows := if id ∈ s.borrowed then 1 else 0
          owner := .cpython })
    gens := fun _ => 0
    nextId := heapNextId s.heap
    freeList := [] }

theorem ofInvocation_cells_ne_none {s : Zjson.CPython.Invocation} {id : AllocId} :
    (Mem.ofInvocation s).cells id ≠ none ↔ s.heap.live id = true := by
  cases h : s.heap.lookup id <;>
    simp [Mem.ofInvocation, Zjson.CPython.Heap.live, h]

theorem ofInvocation_cells_some {s : Zjson.CPython.Invocation} {id : AllocId}
    {c : Cell} (h : (Mem.ofInvocation s).cells id = some c) :
    c.refs = s.referenceCount id := by
  unfold Mem.ofInvocation at h
  cases hl : s.heap.lookup id with
  | none => simp [hl] at h
  | some e =>
      simp only [hl, Option.map_some] at h
      injection h with h'
      rw [← h']

theorem ofInvocation_WF (s : Zjson.CPython.Invocation) :
    (Mem.ofInvocation s).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mem.ofInvocation]
  · intro id hid; simp [Mem.ofInvocation] at hid
  · intro id c hc
    unfold Mem.ofInvocation at hc
    cases hl : s.heap.lookup id with
    | none => simp [hl] at hc
    | some e =>
        simp only [hl, Option.map_some] at hc
        injection hc with hc'
        rw [← hc']
        rfl
  · intro id hid; simp [Mem.ofInvocation] at hid
  · intro id hne
    have hl : ∃ e, s.heap.lookup id = some e := by
      cases h : s.heap.lookup id with
      | none =>
          exfalso
          apply hne
          simp [Mem.ofInvocation, h]
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hl
    have hlt := heap_lookup_lt_heapNextId 0 he
    show id < (Mem.ofInvocation s).nextId
    show id < heapNextId s.heap
    exact Nat.lt_of_succ_le hlt
  · intro id hid
    cases h : s.heap.lookup id with
    | none => simp [Mem.ofInvocation, h]
    | some e =>
        exfalso
        have hle : id + 1 ≤ heapNextId s.heap := heap_lookup_lt_heapNextId 0 h
        have hid' : heapNextId s.heap ≤ id := hid
        exact absurd hid' (Nat.not_le_of_lt (Nat.lt_of_succ_le hle))

theorem ofInvocation_owned_live {s : Zjson.CPython.Invocation}
    (h : Zjson.CPython.OwnershipInvariant s) :
    ∀ o, o ∈ s.owned → (Mem.ofInvocation s).cells o ≠ none := by
  intro o ho
  have hlive : s.heap.live o = true := List.all_eq_true.mp h.2.1 o ho
  exact (Mem.ofInvocation_cells_ne_none).mpr hlive

end Mem

/-- C2's `Invocation.WellFormed` carries the ownership conjuncts, so it yields the
ownership invariant the image lemma consumes. -/
theorem ownershipInvariant_of_wellFormed {S : Zjson.CPython.Singletons}
    {s : Zjson.CPython.Invocation} (h : Zjson.CPython.Invocation.WellFormed S s) :
    Zjson.CPython.OwnershipInvariant s := by
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem ownershipInvariant_of_safe {S : Zjson.CPython.Singletons}
    {s : Zjson.CPython.Invocation} (h : Zjson.CPython.Invocation.Safe S s) :
    Zjson.CPython.OwnershipInvariant s := by
  exact ownershipInvariant_of_wellFormed h.1

/-! ## The FFI boundary -/

/-- The operations the Zig fast path invokes across the CPython/allocator
boundary. `none` is a refused or failed call; the oracle is total. -/
structure FFIBoundary where
  cpyAlloc : Mem → Nat → Option (Ptr × Mem)
  cpyIncRef : Mem → Ptr → Option Mem
  cpyDecRef : Mem → Ptr → Option Mem
  exposeBuffer : Mem → Ptr → Nat → Option (Ptr × Mem)
  releaseBuffer : Mem → Ptr → Option Mem

namespace FFIBoundary

/-- The boundary contract: (a) successful allocation is WF and live with a
`cpython` cell of the requested extent; (b) a non-`zig` cell is never freed by
`free?`; (c) a borrowed view is never freed, retained or released; and each
reference/buffer operation has the model's own effect — `retain?`'s increment
for incRef, one of the two decrement shapes for decRef, `borrow?`'s increment
with a same-provenance view for exposure, `unborrow?`'s decrement for release. -/
def Admissible (F : FFIBoundary) : Prop :=
  (∀ (m : Mem) (ext : Nat) (p : Ptr) (m' : Mem), m.WF →
      F.cpyAlloc m ext = some (p, m') →
      m'.WF ∧ (∃ c, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .cpython ∧ c.extent = ext)) ∧
  (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → F.cpyIncRef m p = some m' →
      ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        m' = m.setCell p.prov.id { c with refs := c.refs + 1 }) ∧
  (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → F.cpyDecRef m p = some m' →
      (∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.refs ≠ 0 ∧
          m' = m.setCell p.prov.id { c with refs := c.refs - 1 }) ∨
        (∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.refs = 1 ∧
          c.borrows = 0 ∧ m' = m.eraseCell p.prov.id)) ∧
  (∀ (m : Mem) (p : Ptr) (len : Nat) (q : Ptr) (m' : Mem), m.WF →
      F.exposeBuffer m p len = some (q, m') →
      (∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        m' = m.setCell p.prov.id { c with borrows := c.borrows + 1 }) ∧
        q.prov = p.prov ∧ q.offset = p.offset ∧ q.width = 1 ∧
        q.isConst = true ∧ q.borrowed = true) ∧
  (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → p.borrowed = true →
      F.releaseBuffer m p = some m' →
      ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧ c.borrows ≠ 0 ∧
        m' = m.setCell p.prov.id { c with borrows := c.borrows - 1 }) ∧
  (∀ (m : Mem) (p : Ptr) (c : Cell), m.cells p.prov.id = some c → c.owner ≠ .zig →
      p.offset = 0 → p.borrowed = false → ∃ f, m.free? p = .error f) ∧
  (∀ (m : Mem) (p : Ptr), p.borrowed = true →
      (∃ f, m.free? p = .error f) ∧ (∃ f, m.retain? p = .error f) ∧
        (∃ f, m.release? p = .error f))

/-- Clauses (b) and (c) are the model's own refusals, so they hold for every
boundary and add no assumption to `Admissible`. -/
theorem admissible_foreign (F : FFIBoundary) :
    (∀ (m : Mem) (p : Ptr) (c : Cell), m.cells p.prov.id = some c → c.owner ≠ .zig →
        p.offset = 0 → p.borrowed = false → ∃ f, m.free? p = .error f) ∧
    (∀ (m : Mem) (p : Ptr), p.borrowed = true →
        (∃ f, m.free? p = .error f) ∧ (∃ f, m.retain? p = .error f) ∧
          (∃ f, m.release? p = .error f)) := by
  constructor
  · intro m p c hl hown hoff hbor
    by_cases hg : c.gen = p.prov.gen
    · exact ⟨.foreignFree, Mem.free?_foreign hl hg hown hoff hbor⟩
    · exact ⟨.invalidFree, Mem.free?_stale hl hg hoff hbor⟩
  · intro m p hbor
    refine ⟨?_, ⟨.foreignFree, Mem.retain?_borrowedPtr hbor⟩,
      ⟨.foreignFree, Mem.release?_borrowedPtr hbor⟩⟩
    by_cases hoff : p.offset = 0
    · exact ⟨.foreignFree, Mem.free?_borrowedPtr hoff hbor⟩
    · exact ⟨.invalidFree, Mem.free?_offset hoff⟩

/-- The boundary-preservation lemma. -/
theorem preserves {F : FFIBoundary} (hF : F.Admissible) :
    (∀ (m : Mem) (ext : Nat) (p : Ptr) (m' : Mem), m.WF →
        F.cpyAlloc m ext = some (p, m') → m'.WF ∧ p.Live m') ∧
    (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → F.cpyIncRef m p = some m' → m'.WF) ∧
    (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → F.cpyDecRef m p = some m' → m'.WF) ∧
    (∀ (m : Mem) (p : Ptr) (len : Nat) (q : Ptr) (m' : Mem), m.WF →
        F.exposeBuffer m p len = some (q, m') →
        m'.WF ∧ q.Live m' ∧ q.borrowed = true ∧ q.prov = p.prov ∧ q.width = 1) ∧
    (∀ (m : Mem) (p : Ptr) (m' : Mem), m.WF → p.borrowed = true →
        F.releaseBuffer m p = some m' → m'.WF) := by
  obtain ⟨hAlloc, hInc, hDec, hExp, hRel, _, _⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m ext p m' hwf ha
    obtain ⟨hwf', c, hc, hgen, _, _⟩ := hAlloc m ext p m' hwf ha
    exact ⟨hwf', ⟨c, hc, hgen⟩⟩
  · intro m p m' hwf hi
    obtain ⟨c, hc, hgen, hm'⟩ := hInc m p m' hwf hi
    rw [hm']
    exact Mem.setCell_wf hwf hc rfl
  · intro m p m' hwf hd
    rcases hDec m p m' hwf hd with ⟨c, hc, hgen, _, hm'⟩ | ⟨c, hc, hgen, _, _, hm'⟩
    · rw [hm']
      exact Mem.setCell_wf hwf hc rfl
    · rw [hm']
      exact Mem.eraseCell_wf hwf hc
  · intro m p len q m' hwf he
    obtain ⟨⟨c, hc, hgen, hm'⟩, hqprov, hqoff, hqw, hqc, hqb⟩ :=
      hExp m p len q m' hwf he
    refine ⟨?_, ?_, hqb, hqprov, hqw⟩
    · rw [hm']
      exact Mem.setCell_wf hwf hc rfl
    · refine ⟨{ c with borrows := c.borrows + 1 }, ?_, ?_⟩
      · rw [hm', hqprov]
        simp [Mem.setCell]
      · rw [hqprov]
        exact hgen
  · intro m p m' hwf hbor hr
    obtain ⟨c, hc, hgen, _, hm'⟩ := hRel m p m' hwf hbor hr
    rw [hm']
    exact Mem.setCell_wf hwf hc rfl

end FFIBoundary

end Zjson.Theory.ZigSubset.MemoryModel


/-! ## Axiom census -/

#print axioms Zjson.Theory.ZigSubset.MemoryModel.Owner
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Prov
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.toAlloc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.fresh
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.bytesNat
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes_gen
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes_extent
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes_init_self
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes_init_range
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.writeBytes_bytes_self
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Cell.bytesNat_one
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.empty
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.Live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.InBounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.Initialized
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.Readable
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.Writable
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.asBorrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Fault
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Fault.ofMemFault
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Fault.toMemFault?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Fault.toMemFault?_ofMemFault
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.toHeap
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.toHeap_lookup
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.WF
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.WF.nextId_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.empty_WF
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_cell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_cell_owner
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_ptr_offset
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_ptr_width
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_ptr_not_borrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_ptr_not_const
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_reuse_ptr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_reuse_cell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_fresh_ptr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.alloc_fresh_cell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_gens
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_nextId
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_freeList
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell_cells
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell_gens
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell_nextId
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell_freeList
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.eraseCell_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_kills
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_keeps_gens
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_keeps_nextId
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_freeList
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_other
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_ok_inv
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_offset
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_borrowedPtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_stale
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_foreign
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_stillOwned
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_stillBorrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free?_doubleFree
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_free_doubleFree
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.free_after_realloc_invalid
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_after_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_stale
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_oob
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_uninit
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_uninit_entry
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.readable_load
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.readable_of_inBounds_initialized
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_const
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_after_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_stale
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_oob
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_cells_other
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_readable
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.load_store_byte
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.writable_store
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.setCell_comm
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.store_store_comm
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow?_eq_ok_iff
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow?_ok_shape
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?_refs
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_refs
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_overRelease
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?_borrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_borrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain?_borrowedPtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release?_borrowedPtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow?_count
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow?_count
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.retain_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.release_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.unborrow_preserves_bounds
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.borrow_then_free_stillBorrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Handle
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.lookupReg
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.dropAlloc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.Instr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.step
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.Safe
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.lookupReg_some
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.lookupReg_none
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.mem_dropAlloc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.inBounds_congr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.mem_map_regs
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Machine.step_safe
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.toPtrDesc?
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Ptr.toPtrDesc?_elem
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_uninit?_eq_none
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_read_eq
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_read_sound
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.toHeap_setCell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_heap_setByte_setAlloc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_write_sound
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_checked_ptr_read
#print axioms Zjson.Theory.ZigSubset.MemoryModel.z0_checked_read
#print axioms Zjson.Theory.ZigSubset.MemoryModel.machine_safe_checked_ptr_read
#print axioms Zjson.Theory.ZigSubset.MemoryModel.heapNextId
#print axioms Zjson.Theory.ZigSubset.MemoryModel.heapNextId_ge
#print axioms Zjson.Theory.ZigSubset.MemoryModel.heap_lookup_lt_heapNextId
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.ofInvocation
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.ofInvocation_cells_ne_none
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.ofInvocation_cells_some
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.ofInvocation_WF
#print axioms Zjson.Theory.ZigSubset.MemoryModel.Mem.ofInvocation_owned_live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.ownershipInvariant_of_wellFormed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.ownershipInvariant_of_safe
#print axioms Zjson.Theory.ZigSubset.MemoryModel.FFIBoundary
#print axioms Zjson.Theory.ZigSubset.MemoryModel.FFIBoundary.Admissible
#print axioms Zjson.Theory.ZigSubset.MemoryModel.FFIBoundary.admissible_foreign
#print axioms Zjson.Theory.ZigSubset.MemoryModel.FFIBoundary.preserves
