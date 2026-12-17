/-
Access: memory faults, checked read and write, and subslicing.
-/

import Zjson.Semantics.Model.Heap
import Zjson.Semantics.Model.Slice

namespace Zjson.Semantics.Model

open Zjson.Core

/-- The memory faults of the model. Execution embeds this type in its broader
fault type; no constructor is added here for arithmetic or control faults. -/
inductive MemFault where
  | deadAllocation
  | outOfBounds
  | uninitializedRead
  | readOnlyWrite
deriving Repr, DecidableEq

namespace Slice
/-- Dead allocation, then slice end within the allocation extent. -/
def boundsFault? (s : Slice) (h : Heap) : Option MemFault :=
  match h.lookup s.alloc with
  | none => some .deadAllocation
  | some a => if s.stop ≤ a.extent then none else some .outOfBounds
/-- Fault order: dead allocation, slice bounds, element index, then
initialisation. An empty slice has no element, so every index is out of
bounds and the byte map is never consulted. -/
def readFault? (s : Slice) (h : Heap) (i : Nat) : Option MemFault :=
  match s.boundsFault? h with
  | some f => some f
  | none =>
      if i < s.length then
        match h.lookup s.alloc with
        | some a => if a.init (s.offset + i) then none else some .uninitializedRead
        | none => some .deadAllocation
      else some .outOfBounds
/-- Fault order: dead allocation, slice bounds, element index, then access
mode. An empty slice is out of bounds at the index step. -/
def writeFault? (s : Slice) (h : Heap) (i : Nat) : Option MemFault :=
  match s.boundsFault? h with
  | some f => some f
  | none =>
      if i < s.length then
        if s.writable then none else some .readOnlyWrite
      else some .outOfBounds
def readableAt (s : Slice) (h : Heap) (i : Nat) : Bool := (s.readFault? h i).isNone
def writableAt (s : Slice) (h : Heap) (i : Nat) : Bool := (s.writeFault? h i).isNone
/-- Read one byte. The byte map is reached only on the no-fault branch, whose
`readFault?` result guarantees `i < s.length`. -/
def read? (s : Slice) (h : Heap) (i : Nat) : Except MemFault UInt8 :=
  match s.readFault? h i with
  | some f => .error f
  | none =>
      match h.lookup s.alloc with
      | some a => .ok (a.bytes (s.offset + i))
      | none => .error .deadAllocation
/-- Write one byte and initialize it in the heap. Any readable view of the same
allocation observes the value. -/
def write? (s : Slice) (h : Heap) (i : Nat) (v : UInt8) : Except MemFault Heap :=
  match s.writeFault? h i with
  | some f => .error f
  | none => .ok (h.setByte s.alloc (s.offset + i) v)
/-- Subslicing checks the parent's logical length only; the allocation extent
is an access check, so this operation needs no heap. Equal endpoints yield an
empty slice at `offset + lo`. -/
def subslice? (s : Slice) (lo hi : Nat) : Except MemFault Slice :=
  if s.subBounds lo hi then
    .ok ⟨s.alloc, s.offset + lo, hi - lo, s.mode⟩
  else .error .outOfBounds
end Slice

/-! Checked pointer reads over a heap. A pointer descriptor's byte offset and
element type determine the byte range of element `i`; the range must be within
the allocation extent and every byte must be initialized. Reads are
little-endian and produce the element's natural number, which execution reads
at the element type. -/
namespace Ptr

/-- Whether every byte of the element at `i` is initialized. `Ptr.readFault?`
consults this check; a readable byte is in bounds and initialized. -/
def uninit? (a : Alloc) (base : Nat) : Nat → Option MemFault
  | 0 => none
  | k + 1 =>
      if a.readable (base + k) then uninit? a base k else some .uninitializedRead

/-- Fault order: dead allocation, then the element range against the extent,
then initialisation of each byte. -/
def readFault? (p : PtrDesc) (h : Heap) (i : Nat) : Option MemFault :=
  match h.lookup p.alloc with
  | none => some .deadAllocation
  | some a =>
      let base := p.offset + i * p.elem.bytes
      if decide (base + p.elem.bytes ≤ a.extent) then uninit? a base p.elem.bytes
      else some .outOfBounds

/-- The little-endian value of `n` bytes at `base`: byte `k` of the range is
shifted by `8 * k`, so the low byte is the one at `base`. This is the byte
assembly behind `Ptr.read?`. -/
def bytesNat (a : Alloc) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.shiftLeft (a.bytes (base + k)).toNat (8 * k) + bytesNat a base k

/-- Read element `i` of a pointer as its little-endian natural number. The byte
assembly is reached only after `readFault?` reports no fault. Execution maps
the number to a value at the pointer's element type. -/
def read? (p : PtrDesc) (h : Heap) (i : Nat) : Except MemFault Nat :=
  match readFault? p h i with
  | some f => .error f
  | none =>
      match h.lookup p.alloc with
      | some a => .ok (bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes)
      | none => .error .deadAllocation

/-- Fault order for a pointer write: constness, dead allocation, then the
element range against the extent. -/
def writeFault? (p : PtrDesc) (h : Heap) (i : Nat) : Option MemFault :=
  if p.isConst then some .readOnlyWrite
  else
    match h.lookup p.alloc with
    | none => some .deadAllocation
    | some a =>
        let base := p.offset + i * p.elem.bytes
        if decide (base + p.elem.bytes ≤ a.extent) then none else some .outOfBounds

/-- Write the low `n` bytes of `v` at `base`, little-endian and initialising
each byte: byte `k` of the range receives `wordByte v k`. `Ptr.write?` starts
this loop at `k = 0`. This is the store behind `Ptr.write?`. -/
def storeLoop (h : Heap) (alloc : AllocId) (base v n k : Nat) : Heap :=
  if k < n then
    storeLoop (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
      alloc base v n (k + 1)
  else h
termination_by n - k

/-- Write element `i` of a pointer from a natural number. The write reaches the
heap only after `writeFault?` reports no fault, so the allocation exists and
the element range is storage. -/
def write? (p : PtrDesc) (h : Heap) (i : Nat) (v : Nat) : Except MemFault Heap :=
  match writeFault? p h i with
  | some f => .error f
  | none => .ok (storeLoop h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0)

end Ptr

end Zjson.Semantics.Model
