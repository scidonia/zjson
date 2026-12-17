/-
Allocations and heaps: allocation identity, extent, byte contents, and
per-byte initialisation information.
-/

import Zjson.Core.Basic

namespace Zjson.Semantics.Model

open Zjson.Core

/-- A byte buffer: an extent, a total byte map, and separate per-byte
initialisation information. Offsets at or past `extent` are not storage; the
`init` and `bytes` functions are consulted only after an `inBounds` check. -/
structure Alloc where
  extent : Nat
  bytes  : Nat → UInt8
  init   : Nat → Bool

namespace Alloc
/-- A zeroed, wholly uninitialised buffer of the given extent. -/
def empty (extent : Nat) : Alloc := ⟨extent, fun _ => 0, fun _ => false⟩
def inBounds (a : Alloc) (i : Nat) : Bool := decide (i < a.extent)
/-- A byte is readable only when it is storage and initialized. -/
def readable (a : Alloc) (i : Nat) : Bool := a.inBounds i && a.init i
/-- Write a byte and mark that byte initialized. -/
def setByte (a : Alloc) (i : Nat) (v : UInt8) : Alloc :=
  { a with
    bytes := fun j => if j = i then v else a.bytes j,
    init  := fun j => if j = i then true else a.init j }
end Alloc

/-- A logical heap: a partial map from allocation identity to allocation. -/
structure Heap where
  allocs : AllocId → Option Alloc

namespace Heap
def empty : Heap := ⟨fun _ => none⟩
def lookup (h : Heap) (id : AllocId) : Option Alloc := h.allocs id
/-- Liveness is presence in the heap. -/
def live (h : Heap) (id : AllocId) : Bool := (h.lookup id).isSome
/-- Populate or replace an allocation at an identity. -/
def setAlloc (h : Heap) (id : AllocId) (a : Alloc) : Heap :=
  ⟨fun id' => if id' = id then some a else h.allocs id'⟩
def inBounds (h : Heap) (id : AllocId) (i : Nat) : Bool :=
  match h.lookup id with
  | some a => a.inBounds i
  | none => false
def initialized (h : Heap) (id : AllocId) (i : Nat) : Bool :=
  match h.lookup id with
  | some a => a.readable i
  | none => false
/-- The raw byte at an offset, only when that offset is storage. -/
def byte? (h : Heap) (id : AllocId) (i : Nat) : Option UInt8 :=
  (h.lookup id).bind (fun a => if a.inBounds i then some (a.bytes i) else none)
/-- Write through an allocation identity; leaves the heap unchanged when the
allocation is not live. Callers establish writability first. -/
def setByte (h : Heap) (id : AllocId) (i : Nat) (v : UInt8) : Heap :=
  match h.lookup id with
  | none => h
  | some a => h.setAlloc id (a.setByte i v)
end Heap

end Zjson.Semantics.Model
