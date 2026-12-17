/-
# Generic pointer range, frame and byte-store vocabulary

`InElem`, `ElemDisjoint`, `HeapFrame`, `wordByte`, `readBytes` and
`storeBytes` are the width-independent vocabulary the writer and entry proofs
share. They are stated over the model's `Heap` and `PtrDesc`, before either
client module is imported.

The tape-specific `TapePrefix` and `PrefixDisjoint` remain in
`Zjson.Writer.PushRecDefs`.
-/
import Zjson.Semantics.Model.Access

namespace Zjson.Semantics.Model

open Zjson.Core

/-- A byte cell inside element `i` of a pointer. -/
def InElem (p : PtrDesc) (i : Nat) (id : AllocId) (off : Nat) : Prop :=
  id = p.alloc ∧ p.offset + i * p.elem.bytes ≤ off ∧
    off < p.offset + i * p.elem.bytes + p.elem.bytes

/-- Two pointer elements occupy disjoint byte ranges. -/
def ElemDisjoint (p : PtrDesc) (i : Nat) (q : PtrDesc) (j : Nat) : Prop :=
  p.alloc ≠ q.alloc ∨
    p.offset + i * p.elem.bytes + p.elem.bytes ≤ q.offset + j * q.elem.bytes ∨
    q.offset + j * q.elem.bytes + q.elem.bytes ≤ p.offset + i * p.elem.bytes

/-- Two heaps agree on every byte and initialisation bit outside `excluded`. -/
def HeapFrame (h h' : Heap) (excluded : AllocId → Nat → Prop) : Prop :=
  (∀ id off, ¬ excluded id off → h'.byte? id off = h.byte? id off) ∧
  (∀ id off, ¬ excluded id off →
    Heap.initialized h' id off = Heap.initialized h id off)

/-- The byte at position `j` of the little-endian word `v`. -/
def wordByte (v : Nat) (j : Nat) : UInt8 := UInt8.ofNat (v >>> (8 * j))

/-- The model's little-endian word read behind `Ptr.read?`. -/
def readBytes (h : Heap) (p : PtrDesc) (i : Nat) : Nat :=
  match h.lookup p.alloc with
  | some a => Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes
  | none => 0

/-- The model's little-endian word store behind `Ptr.write?`. -/
def storeBytes (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat) : Heap :=
  Ptr.storeLoop h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0

end Zjson.Semantics.Model
