/-
Scalar core values and their types.
-/

import Zjson.Core.Ty

namespace Zjson.Core

/-- A scalar core value. Integer payloads are already in range for their
constructor's width. -/
inductive Value where
  | bool  (b : Bool)
  | u8    (v : UInt8)
  | u32   (v : UInt32)
  | u64   (v : UInt64)
  | usize (v : UInt64)
deriving Repr, DecidableEq

/-- The type of a scalar value. -/
def Value.ty : Value → Ty
  | .bool _ => .bool
  | .u8 _ => .u8
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .usize _ => .usize

/-- A value fits type `t` exactly when its type is `t`. -/
def Value.wfAt (t : Ty) (v : Value) : Bool := v.ty == t

end Zjson.Core
