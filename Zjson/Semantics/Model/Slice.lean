/-
Slices: the core descriptor reused unchanged, with derived operations for
identity, permissions, logical bounds, and aliasing.
-/

import Zjson.Core.Basic

namespace Zjson.Semantics.Model

open Zjson.Core

/-- A slice is the core descriptor: allocation identity, offset, length, and
access mode. Slicing never changes the identity. -/
abbrev Slice := SliceDesc

namespace Slice
/-- Exclusive end of the slice's logical index range. Arithmetic on the
descriptor only; no storage is consulted. -/
def stop (s : Slice) : Nat := s.offset + s.length
def isEmpty (s : Slice) : Bool := decide (s.length = 0)
/-- `[]u8` may write; `[]const u8` may not. Every admitted mode may read. -/
def writable (s : Slice) : Bool := decide (s.mode = .writable)
def readOnly (s : Slice) : Bool := decide (s.mode = .readOnly)
/-- A zero-length slice with equal endpoints at `offset`. -/
def emptyAt (id : AllocId) (offset : Nat) (mode : AccessMode) : Slice :=
  ⟨id, offset, 0, mode⟩
/-- Byte ranges of two descriptors in the same allocation intersect. An empty
slice overlaps nothing. -/
def overlaps (a b : Slice) : Bool :=
  decide (0 < a.length) && decide (0 < b.length) && a.alloc == b.alloc &&
    decide (a.offset < b.stop) && decide (b.offset < a.stop)
/-- Aliasing is descriptor equality or byte-range overlap of the storage. -/
def aliases (a b : Slice) : Bool := decide (a = b) || a.overlaps b
def disjoint (a b : Slice) : Bool := !a.aliases b
/-- The logical index bounds for a subslice: equal endpoints are admitted and
yield an empty slice. -/
def subBounds (s : Slice) (lo hi : Nat) : Bool := decide (lo ≤ hi ∧ hi ≤ s.length)
end Slice

end Zjson.Semantics.Model
