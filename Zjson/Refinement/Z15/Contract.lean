/-
Z15 boundary contract: the placed argument list, the pre, the post, and the
memory-aware record.
-/

import Zjson.Refinement.Z15.Model
import Zjson.Refinement.Z15.Fixture
import LeanLLVM.Refinement.Relation

namespace Zjson.Refinement.Z15

open Zjson.Semantics.Model
open LeanLLVM
open LeanLLVM.Refinement

/-- The argument list the emitted parameters take: the placed pointer and length
of each view, in parameter order. -/
def z15Args : List Value :=
  [.ptr (z15Base + z15Rw.offset), .int 64 (BitVec.ofNat 64 z15Rw.length),
   .ptr (z15Base + z15Ro.offset), .int 64 (BitVec.ofNat 64 z15Ro.length)]

/-- What the caller promises: its arguments are the placed views of one
allocation of the logical heap, that heap is placed in the caller's memory, and a
separate retained byte sits outside the allocation. The allocator base `next` is
not constrained: the fixture never allocates or calls. -/
def z15Pre (args : List Value) (mem : Mem) (_next : Nat) : Prop :=
  ∃ p0 l0 p1 l1,
    args = [.ptr p0, .int 64 (BitVec.ofNat 64 l0),
            .ptr p1, .int 64 (BitVec.ofNat 64 l1)] ∧
    readByte mem z15RetainedAddr = some z15Retained ∧
    Related z15Heap mem z15Base z15Rw z15Ro p0 l0 p1 l1

/-- What a run must guarantee: it returns the stored byte `42`; the memory is
exactly the write of that byte at the shared address; the shared byte is present
there and at the read-only view's placed address; the retained caller byte still
reads back; and every address other than the write is unchanged. `.ub` and every
other outcome are refused. -/
def z15Post (_args : List Value) (mem : Mem) (_next : Nat) : Outcome → Prop
  | .ret (some v) m =>
      v = .int 8 42 ∧
      m = writeByte mem (z15Base + z15Rw.offset) 42 ∧
      readByte m (z15Base + z15Rw.offset) = some 42 ∧
      readByte m (z15Base + z15Ro.offset) = some 42 ∧
      readByte m z15RetainedAddr = some z15Retained ∧
      (∀ a, a ≠ z15Base + z15Rw.offset → readByte m a = readByte mem a)
  | _ => False

/-- The fixture's memory-aware boundary contract. The budget is one control step:
the emitted body is a single block whose terminator is the return. -/
def z15Contract : MemContract where
  budget := fun _ _ => 1
  pre    := z15Pre
  post   := z15Post

end Zjson.Refinement.Z15
