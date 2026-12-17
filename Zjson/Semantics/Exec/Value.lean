import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic

namespace Zjson.Semantics.Exec

open Zjson.Core
open Zjson.Semantics.Model

/-! ## Faults and runtime values -/

/-- The semantic faults of execution: memory faults embedded from the model,
ordinary arithmetic overflow and subtraction underflow, a missing local, an
assignment to a constant, and a runtime type mismatch on an ill-formed input. -/
inductive Fault where
  | mem (f : MemFault)
  | overflow
  | underflow
  | unboundLocal (x : LocalId)
  | constAssign (x : LocalId)
  | typeMismatch
deriving Repr, DecidableEq

/-- A runtime value: a scalar core value or a slice descriptor. -/
inductive Value where
  | scalar (v : Zjson.Core.Value)
  | slice (desc : SliceDesc)
deriving Repr, DecidableEq

namespace Value

/-- The scalar payload of a scalar runtime value. -/
def asScalar : Value → Option Zjson.Core.Value
  | .scalar v => some v
  | .slice _ => none

/-- The natural-number reading of a scalar runtime value. -/
def toNat? : Value → Option Nat
  | .scalar (.bool b) => some (if b then 1 else 0)
  | .scalar (.u8 v) => some v.toNat
  | .scalar (.u32 v) => some v.toNat
  | .scalar (.u64 v) => some v.toNat
  | .scalar (.usize v) => some v.toNat
  | .slice _ => none

/-- The core type of a runtime value. -/
def ty? : Value → Option Ty
  | .scalar v => some v.ty
  | .slice s => some s.ty

/-- A runtime value at type `t` whose width-truncated numeral is `n`. -/
def ofNatAt (t : Ty) (n : Nat) : Option Value :=
  match t with
  | .bool => some (.scalar (.bool (decide (n ≠ 0))))
  | .u8 => some (.scalar (.u8 (UInt8.ofNat n)))
  | .u32 => some (.scalar (.u32 (UInt32.ofNat n)))
  | .u64 => some (.scalar (.u64 (UInt64.ofNat n)))
  | .usize => some (.scalar (.usize (UInt64.ofNat n)))
  | .sliceConstU8 => none
  | .sliceU8 => none
  | .manyPtr _ _ => none
  | .ptr _ _ => none

end Value

/-- A local binding: identifier, runtime value, and mutability. -/
structure Binding where
  id  : LocalId
  val : Value
  «mut» : Mutability
deriving Repr, DecidableEq

/-- The local environment, innermost binding first. -/
abbrev Env := List Binding

namespace Env

/-- Look up a binding by identifier. -/
def lookup : Env → LocalId → Option Binding
  | [], _ => none
  | b :: bs, x => if b.id = x then some b else lookup bs x

/-- Replace the value of a mutable binding. -/
def assign? : Env → LocalId → Value → Except Fault Env
  | [], x, _ => .error (.unboundLocal x)
  | b :: bs, x, v =>
      if b.id = x then
        if b.«mut» = Mutability.var then .ok ({ b with val := v } :: bs)
        else .error (.constAssign x)
      else
        match assign? bs x v with
        | .ok bs' => .ok (b :: bs')
        | .error e => .error e

/-- Drop the first binding of an identifier, ending its scope. -/
def drop : Env → LocalId → Env
  | [], _ => []
  | b :: bs, x => if b.id = x then bs else b :: drop bs x

end Env
