/-
Z15 placement vocabulary and the fixture's logical heap.
-/

import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import LeanLLVM.Basic

namespace Zjson.Refinement.Z15

open Zjson.Core
open Zjson.Semantics.Model
open LeanLLVM

/-- Address the fixture's logical allocation is placed at. The retained caller
byte sits at `z15RetainedAddr`, outside the allocation's extent. -/
def z15Base : Nat := 16

/-- The retained caller byte's address, outside the allocation. -/
def z15RetainedAddr : Nat := 8

/-- The retained caller byte. -/
def z15Retained : UInt8 := 9

/-- The logical buffer: four bytes, none initialized. Offset 1 is the shared byte
both views cover. -/
def z15Buf : Alloc :=
  { extent := 4
    bytes  := fun _ => 0
    init   := fun _ => false }

/-- The logical heap: the buffer at allocation identity 0. -/
def z15Heap : Heap := Heap.setAlloc Heap.empty 0 z15Buf

/-- The writable view: allocation 0, offset 1, length 1. -/
def z15Rw : Slice := ⟨0, 1, 1, .writable⟩

/-- The read-only view of the same allocation and offset. -/
def z15Ro : Slice := ⟨0, 1, 1, .readOnly⟩

/-- The initial target memory: the retained caller byte alone. The allocation's
bytes are uninitialized, so none of them is present. -/
def z15Mem : Mem := [(z15RetainedAddr, z15Retained)]

def PlacedAt (h : Heap) (id : AllocId) (base : Nat) (mem : Mem) : Prop :=
  ∃ a, h.lookup id = some a ∧
    ∀ i, i < a.extent →
      readByte mem (base + i) = if a.init i then some (a.bytes i) else none

structure Related (h : Heap) (mem : Mem) (base : Nat)
    (rw ro : Slice) (p0 l0 p1 l1 : Nat) : Prop where
  placed    : PlacedAt h rw.alloc base mem
  sameAlloc : ro.alloc = rw.alloc
  rwPtr     : p0 = base + rw.offset
  roPtr     : p1 = base + ro.offset
  rwLen     : l0 = rw.length
  roLen     : l1 = ro.length
  rwMode    : rw.writable = true
  roMode    : ro.readOnly = true

theorem z15_initial_state :
    Heap.initialized z15Heap 0 z15Rw.offset = false ∧
    readByte z15Mem (z15Base + z15Rw.offset) = none ∧
    readByte z15Mem z15RetainedAddr = some z15Retained := by
  decide

theorem z15_initial_placed : PlacedAt z15Heap 0 z15Base z15Mem := by
  refine ⟨z15Buf, rfl, ?_⟩
  intro i hi
  change i < 4 at hi
  have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hlt with rfl | rfl | rfl | rfl <;> decide

theorem z15_views_placement
    {p0 l0 p1 l1 : Nat}
    (h : Related z15Heap z15Mem z15Base z15Rw z15Ro p0 l0 p1 l1) :
    p0 = p1 ∧ l0 = 1 ∧ l1 = 1 ∧
      z15Rw.writable = true ∧ z15Ro.readOnly = true := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · exact h.rwPtr.trans h.roPtr.symm
  · simpa [z15Rw] using h.rwLen
  · simpa [z15Ro] using h.roLen

theorem z15_model_write :
    Slice.write? z15Rw z15Heap 0 42 =
      .ok (Heap.setByte z15Heap 0 z15Rw.offset 42) := by
  rfl

theorem z15_model_initialized :
    Heap.initialized (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 z15Rw.offset
      = true := by
  decide

theorem z15_model_read :
    Slice.read? z15Ro (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 = .ok 42 := by
  rfl

theorem z15_model_readonly_write_fault :
    (match Slice.write? z15Ro z15Heap 0 42 with
     | .error f => some f
     | .ok _ => none) = some .readOnlyWrite := by
  decide

theorem z15_model_frame :
    Heap.initialized (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 0 = false ∧
    Heap.initialized (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 2 = false ∧
    Heap.initialized (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 3 = false ∧
    Heap.byte? (Heap.setByte z15Heap 0 z15Rw.offset 42) 0 0 = some 0 := by
  decide

theorem z15_write_placed :
    PlacedAt (Heap.setByte z15Heap 0 z15Rw.offset 42) z15Rw.alloc z15Base
      (writeByte z15Mem (z15Base + z15Rw.offset) 42) := by
  refine ⟨z15Buf.setByte z15Rw.offset 42, ?_, ?_⟩
  · rfl
  · intro i hi
    change i < 4 at hi
    have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hlt with rfl | rfl | rfl | rfl <;> decide

#print axioms z15_initial_state
#print axioms z15_initial_placed
#print axioms z15_views_placement
#print axioms z15_model_write
#print axioms z15_model_initialized
#print axioms z15_model_read
#print axioms z15_model_readonly_write_fault
#print axioms z15_model_frame
#print axioms z15_write_placed

end Zjson.Refinement.Z15
