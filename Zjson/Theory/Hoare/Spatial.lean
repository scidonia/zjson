/-
# Spatial rules: frame monotonicity and why disjointness is necessary

`Zjson.Semantics.Model.StoreFacts` states the byte, store-loop, pointer-read
and `HeapFrame` laws once, over the model's `Heap` and `PtrDesc`. This module
adds the two spatial facts the writer and entry-buffer proofs need and the
model layer does not state:

- `HeapFrame.mono`: enlarging an excluded footprint preserves a frame, so a
  store's `InElem` footprint can be relaxed to the interval a caller reports.
  It is stated in the model namespace beside `HeapFrame.trans`, because it is
  a general frame law and both clients use it.
- `overlap_store_read_changes`: a same-allocation overlap counterexample, so
  the disjointness hypothesis of `Ptr.read?_storeBytes_disjoint` is not
  removable.

The tape-prefix footprint and its store/disjointness law are writer-specific
and live in `Zjson.Writer.PushRecDefs`; this module imports no writer or
JSON module.
-/
import Zjson.Semantics.Model.StoreFacts

set_option autoImplicit false

namespace Zjson.Semantics.Model

open Zjson.Core

namespace HeapFrame

/-- Frame monotonicity: enlarging the excluded footprint preserves the frame. -/
theorem mono {h h' : Heap} {ex ex' : AllocId → Nat → Prop}
    (hfr : HeapFrame h h' ex) (hsub : ∀ id off, ex id off → ex' id off) :
    HeapFrame h h' ex' := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact hfr.1 id off (fun hx => hnot (hsub id off hx))
  · intro id off hnot
    exact hfr.2 id off (fun hx => hnot (hsub id off hx))

end HeapFrame

end Zjson.Semantics.Model

namespace Zjson.Spatial

open Zjson.Core
open Zjson.Semantics.Model

/-! ## Why disjointness is necessary -/

/-- A one-byte allocation holding zero, wholly initialised. -/
def overlapAlloc : Alloc where
  extent := 1
  bytes := fun _ => 0
  init := fun _ => true

/-- The overlap heap: the single allocation at identity zero. -/
def overlapHeap : Heap := Heap.setAlloc Heap.empty 0 overlapAlloc

/-- The overlapping `u8` pointer at offset zero. -/
def overlapPtr : PtrDesc := ⟨0, 0, .u8, false, true⟩

/-- Element zero of `overlapPtr` is not disjoint from itself. -/
theorem overlap_not_elemDisjoint : ¬ ElemDisjoint overlapPtr 0 overlapPtr 0 := by
  intro h
  have hb : overlapPtr.elem.bytes = 1 := rfl
  rcases h with h | h | h
  · exact h rfl
  · simp only [Nat.zero_mul, Nat.add_zero] at h
    omega
  · simp only [Nat.zero_mul, Nat.add_zero] at h
    omega

/-- Without disjointness the read changes: storing seven over the same element
turns a zero read into a seven read. This is why
`Ptr.read?_storeBytes_disjoint` needs `ElemDisjoint`. -/
theorem overlap_store_read_changes :
    Ptr.read? overlapPtr overlapHeap 0 = .ok 0 ∧
    Ptr.read? overlapPtr (storeBytes overlapHeap overlapPtr 0 7) 0 = .ok 7 := by
  constructor
  · simp [overlapPtr, overlapHeap, overlapAlloc, Ptr.read?, Ptr.readFault?,
      Ptr.uninit?, Heap.lookup, Heap.setAlloc, Alloc.inBounds, Alloc.readable,
      Ptr.bytesNat]
  · simp [overlapPtr, overlapHeap, overlapAlloc, storeBytes, Ptr.storeLoop,
      Ptr.read?, Ptr.readFault?, Ptr.uninit?, Heap.lookup, Heap.setAlloc,
      Heap.setByte, Alloc.setByte, Alloc.inBounds, Alloc.readable, Ptr.bytesNat]

end Zjson.Spatial

#print axioms Zjson.Semantics.Model.HeapFrame.mono
#print axioms Zjson.Spatial.overlap_not_elemDisjoint
#print axioms Zjson.Spatial.overlap_store_read_changes
