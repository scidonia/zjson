/-
Kernel-checked witness for the heap and slice model: a fixed heap, the
concrete equations for allocation, slices, bounds and faults, permissions,
write visibility, and subslicing, with the descriptor-level universal lemmas.
-/

import Zjson.Semantics.Model.Basic

namespace Zjson.Semantics.Model.Witness

open Zjson.Core

deriving instance DecidableEq for Except

/-- The witness buffer: extent 4; byte 0 holds 7 and is initialized; byte 1
holds 0 and is uninitialized; byte 2 holds 9 and is uninitialized; byte 3
holds 0 and is uninitialized. -/
def buf : Alloc :=
  { extent := 4
    bytes  := fun j => if j = 0 then 7 else if j = 2 then 9 else 0
    init   := fun j => if j = 0 then true else false }

/-- The witness heap: `buf` at allocation identity 0, nothing else live. -/
def h : Heap := Heap.setAlloc Heap.empty 0 buf

/-- The read-only descriptor of the whole buffer. -/
def ro : Slice := ⟨0, 0, 4, .readOnly⟩

/-- The writable descriptor of bytes 1 and 2. -/
def rw : Slice := ⟨0, 1, 2, .writable⟩

/-- The empty descriptor at byte 2. -/
def wempty : Slice := ⟨0, 2, 0, .readOnly⟩

/-- The heap after writing 42 at absolute byte 1 through `rw`. -/
def h' : Heap := Heap.setByte h 0 1 42

/-- The heap after writing the zero byte 0 at absolute byte 1 through `rw`. -/
def h0 : Heap := Heap.setByte h 0 1 0

/-- `stop` is the exclusive end of the descriptor's index range. -/
theorem stop_eq (s : Slice) : s.stop = s.offset + s.length := rfl

/-- `stop` is monotone in `length` at a fixed offset. -/
theorem stop_mono {s t : Slice} (hoff : s.offset = t.offset)
    (hlen : s.length ≤ t.length) : s.stop ≤ t.stop := by
  simpa [Slice.stop, hoff] using Nat.add_le_add_left hlen t.offset

/-- `emptyAt` keeps the allocation identity. -/
theorem emptyAt_alloc (id : AllocId) (o : Nat) (m : AccessMode) :
    (Slice.emptyAt id o m).alloc = id := rfl

/-- `emptyAt` keeps the offset. -/
theorem emptyAt_offset (id : AllocId) (o : Nat) (m : AccessMode) :
    (Slice.emptyAt id o m).offset = o := rfl

/-- `emptyAt` has zero length. -/
theorem emptyAt_length (id : AllocId) (o : Nat) (m : AccessMode) :
    (Slice.emptyAt id o m).length = 0 := rfl

/-- `emptyAt` keeps the access mode. -/
theorem emptyAt_mode (id : AllocId) (o : Nat) (m : AccessMode) :
    (Slice.emptyAt id o m).mode = m := rfl

/-- An empty descriptor's exclusive end is its offset: equal endpoints. -/
theorem emptyAt_stop (id : AllocId) (o : Nat) (m : AccessMode) :
    (Slice.emptyAt id o m).stop = o := rfl

/-- Nothing is live in the empty heap. -/
theorem empty_heap_not_live (id : AllocId) : Heap.live Heap.empty id = false := rfl

/-- A zero-length descriptor overlaps nothing. -/
theorem empty_overlaps (a b : Slice) (hlen : a.length = 0) : a.overlaps b = false := by
  unfold Slice.overlaps
  rw [hlen]
  rfl

set_option synthInstance.maxSize 1024 in
/-- The model contract: concrete equations over the fixed witness heap for the
allocation, slice, bounds, fault, permission, write-visibility, and
subslicing families. -/
theorem model_contract :
    -- 1. allocation identity, extent, byte map, separate initialisation
    Heap.live h 0 = true
    ∧ Heap.live h 1 = false
    ∧ Heap.live Heap.empty 0 = false
    ∧ Heap.inBounds h 0 3 = true
    ∧ Heap.inBounds h 0 4 = false
    ∧ Heap.inBounds h 1 0 = false
    ∧ Alloc.inBounds buf 1 = true
    ∧ Alloc.readable buf 0 = true
    ∧ Alloc.readable buf 1 = false
    ∧ Alloc.readable buf 2 = false
    ∧ Alloc.readable buf 4 = false
    ∧ (Alloc.empty 4).extent = 4
    ∧ (Alloc.empty 4).bytes 3 = 0
    ∧ (Alloc.empty 4).init 3 = false
    ∧ Heap.initialized h 0 0 = true
    ∧ Heap.initialized h 0 1 = false
    ∧ Heap.initialized h 0 2 = false
    ∧ Heap.byte? h 0 0 = some 7
    ∧ Heap.byte? h 0 1 = some 0
    ∧ Heap.byte? h 0 2 = some 9
    ∧ Heap.byte? h 1 0 = none
    -- 2. slice identity, offset, length, access mode
    ∧ Slice.stop ro = 4
    ∧ Slice.stop rw = 3
    ∧ Slice.stop wempty = 2
    ∧ Slice.isEmpty wempty = true
    ∧ Slice.isEmpty ro = false
    ∧ Slice.writable rw = true
    ∧ Slice.writable ro = false
    ∧ Slice.readOnly ro = true
    ∧ Slice.readOnly rw = false
    ∧ Slice.emptyAt 0 2 .readOnly = wempty
    -- 3. equal endpoints yield an empty slice at the parent's identity and mode
    ∧ Slice.subBounds ro 2 2 = true
    ∧ Slice.subslice? ro 2 2 = .ok ⟨0, 2, 0, .readOnly⟩
    -- 4. an empty slice is never dereferenced
    ∧ Slice.read? wempty h 0 = .error .outOfBounds
    ∧ (match Slice.write? wempty h 0 42 with
        | .error f => some f
        | .ok _ => none) = some .outOfBounds
    ∧ Slice.readableAt wempty h 0 = false
    ∧ Slice.writableAt wempty h 0 = false
    -- 5. bounds rejection and dead allocations
    ∧ Slice.read? ro h 4 = .error .outOfBounds
    ∧ (match Slice.write? rw h 2 42 with
        | .error f => some f
        | .ok _ => none) = some .outOfBounds
    ∧ Slice.read? rw h 2 = .error .outOfBounds
    ∧ Slice.boundsFault? (⟨0, 2, 3, .readOnly⟩ : Slice) h = some .outOfBounds
    ∧ Slice.boundsFault? (⟨1, 0, 1, .readOnly⟩ : Slice) h = some .deadAllocation
    ∧ Slice.read? (⟨1, 0, 1, .readOnly⟩ : Slice) h 0 = .error .deadAllocation
    ∧ (match Slice.write? (⟨1, 0, 1, .readOnly⟩ : Slice) h 0 42 with
        | .error f => some f
        | .ok _ => none) = some .deadAllocation
    -- 6. overlap, aliasing, disjointness
    ∧ Slice.overlaps ro rw = true
    ∧ Slice.overlaps rw ro = true
    ∧ Slice.overlaps ro wempty = false
    ∧ Slice.overlaps wempty ro = false
    ∧ Slice.overlaps wempty wempty = false
    ∧ Slice.overlaps (⟨0, 0, 1, .readOnly⟩ : Slice) (⟨0, 1, 1, .readOnly⟩ : Slice) = false
    ∧ Slice.aliases ro ro = true
    ∧ Slice.aliases rw ro = true
    ∧ Slice.aliases wempty wempty = true
    ∧ Slice.aliases ro wempty = false
    ∧ Slice.disjoint ro rw = false
    ∧ Slice.disjoint ro (⟨0, 4, 2, .readOnly⟩ : Slice) = true
    -- 7. permissions and initialisation on access
    ∧ Slice.read? ro h 0 = .ok 7
    ∧ Slice.read? ro h 3 = .error .uninitializedRead
    ∧ Slice.read? rw h 0 = .error .uninitializedRead
    ∧ Slice.read? ro h 2 = .error .uninitializedRead
    ∧ (match Slice.write? ro h 0 42 with
        | .error f => some f
        | .ok _ => none) = some .readOnlyWrite
    ∧ Slice.writableAt ro h 0 = false
    ∧ Slice.writableAt rw h 0 = true
    -- 8. a write initialises its byte and is visible through every readable view
    ∧ Heap.initialized h 0 1 = false
    ∧ Heap.initialized h' 0 1 = true
    ∧ Heap.byte? h' 0 1 = some 42
    ∧ Slice.read? rw h' 0 = .ok 42
    ∧ Slice.read? ro h' 1 = .ok 42
    ∧ Slice.read? ro h' 0 = .ok 7
    ∧ Heap.initialized h0 0 1 = true
    ∧ Heap.byte? h0 0 1 = some 0
    ∧ Slice.read? rw h0 0 = .ok 0
    ∧ Slice.read? ro h0 1 = .ok 0
    ∧ (match Slice.write? rw h 0 42 with
        | .ok hh => hh.byte? 0 1
        | .error _ => none) = some 42
    -- 9. subslicing: logical bounds, faults, identity and mode preserved
    ∧ Slice.subBounds ro 0 5 = false
    ∧ Slice.subBounds ro 3 2 = false
    ∧ Slice.subslice? ro 0 5 = .error .outOfBounds
    ∧ Slice.subslice? ro 3 2 = .error .outOfBounds
    ∧ Slice.subslice? rw 1 2 = .ok ⟨0, 2, 1, .writable⟩
    ∧ Slice.subslice? wempty 0 0 = .ok ⟨0, 2, 0, .readOnly⟩
    := by decide

#print axioms stop_eq
#print axioms stop_mono
#print axioms emptyAt_alloc
#print axioms emptyAt_offset
#print axioms emptyAt_length
#print axioms emptyAt_mode
#print axioms emptyAt_stop
#print axioms empty_heap_not_live
#print axioms empty_overlaps
#print axioms model_contract

end Zjson.Semantics.Model.Witness
