/-
The kernel ABI vocabulary: the type a kernel signature is checked at, its
admission predicate over runtime values, the recorded extern and function
signatures, the elided `comptime` parameter, and the boundary oracle.

`Aty` is the only place a C ABI value set is stated. It carries no core type
of its own: `c_int` and `c_uint` erase to the 32-bit unsigned scalar, a layout
pointer erases to a single-item `u8` pointer, and the rest is the corresponding
core type unchanged. The erasure itself is syntactic and lives in
`DenoteKernel.Resolve.eraseTy`, so there is no second, semantic erasure to
drift from it.
-/

import Zjson.JsonSurface.DenoteExt.Core
import Zjson.Core.Basic
import Zjson.Surface.Span

namespace Zjson.JsonSurface.DenoteKernel

open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model

/-- A kernel ABI type. `prim` is an admitted core type carried unchanged;
`cInt`/`cUInt` are the pinned target's 32-bit C scalars with their own value
sets; `layout` is an opaque named struct pointer with its constness. -/
inductive Aty where
  | cInt
  | cUInt
  | prim (t : Zjson.Core.Ty)
  | layout (isConst : Bool) (name : String)
deriving Repr, BEq, DecidableEq

namespace Aty

/-- The largest value the model admits for `c_int`: `2^31 - 1`. Named so the
boundary predicate and the literal rule cite one definition. -/
def cIntMax : Nat := 2 ^ 31 - 1

/-- The largest value the model admits for `c_uint`: the whole 32-bit unsigned
range. -/
def cUIntMax : Nat := 2 ^ 32 - 1

/-- Admission of a runtime value at an ABI type: the erased type for `prim`,
the non-negative `c_int` range, every 32-bit value for `c_uint`, and a
single-item, non-many `u8` pointer with matching constness for `layout`. -/
def admits : Aty → EValue → Bool
  | .cInt, v =>
      match v with
      | .scalar (.u32 n) => decide (n.toNat ≤ cIntMax)
      | _ => false
  | .cUInt, v =>
      match EValue.ty? v with
      | some .u32 => true
      | _ => false
  | .prim t, v => EValue.ty? v == some t
  | .layout isConst _, v =>
      match v with
      | .ptr p => !p.many && p.elem == .u8 && p.isConst == isConst
      | _ => false

/-- Admission of an argument list against a parameter list, position by
position and with equal length. -/
def listAdmits : List Aty → List EValue → Bool
  | [], [] => true
  | a :: as, v :: vs => admits a v && listAdmits as vs
  | _, _ => false

end Aty

/-- A resolved extern signature: its name, ABI parameter types, ABI result
type, and source span. The declaration has no body and is never a body. -/
structure ExternSig where
  name   : String
  params : List Aty
  ret    : Aty
  span   : Zjson.Surface.Span
deriving Repr, BEq

/-- A kernel function signature after `comptime` parameters are elided. -/
structure KFuncSig where
  name   : String
  params : List Aty
  ret    : Aty
deriving Repr, BEq

/-- A `comptime` parameter recorded by the signature scan: the owning
function, the parameter name, its specialisation type, and its span. It
contributes no runtime parameter and no core command. -/
structure KComptimeParam where
  fnName : String
  name   : String
  aty    : Aty
  span   : Zjson.Surface.Span
deriving Repr, BEq

/-- The boundary oracle: an extern name and its evaluated argument values
mapped to a result, or no answer. The simulation quantifies over every
oracle, so it makes no claim about the callee. -/
abbrev Oracle := String → List EValue → Option EValue

end Zjson.JsonSurface.DenoteKernel
