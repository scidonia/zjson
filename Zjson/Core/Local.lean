/-
Local identifiers, mutability, declarations, parameters, and the local
context with its decidable well-formedness.
-/

import Zjson.Core.Span
import Zjson.Core.Ty

namespace Zjson.Core

/-- Identity of a local binding. -/
abbrev LocalId := Nat

/-- Whether a local binding may be assigned. -/
inductive Mutability where
  | const
  | var
deriving Repr, BEq, DecidableEq

/-- A local declaration: identifier, type, and mutability. -/
structure LocalDecl where
  id  : LocalId
  ty  : Ty
  «mut» : Mutability
deriving Repr, DecidableEq

/-- A function parameter: span, identifier, and type. -/
structure Param where
  span : Span
  id   : LocalId
  ty   : Ty
deriving Repr, DecidableEq

/-- The local context: the bindings visible at a program point, innermost
first. -/
abbrev LocalCtx := List LocalDecl

/-- Look up a local by identifier. -/
def LocalCtx.lookup : LocalCtx → LocalId → Option LocalDecl
  | [], _ => none
  | d :: ds, x => if d.id == x then some d else LocalCtx.lookup ds x

/-- Whether every identifier in the context occurs once. -/
def LocalCtx.idsUnique : LocalCtx → Bool
  | [] => true
  | d :: ds => (LocalCtx.lookup ds d.id).isNone && LocalCtx.idsUnique ds

/-- A context is well formed when its identifiers are unique and every
binding's type is admitted. -/
def LocalCtx.wf (Γ : LocalCtx) : Bool :=
  LocalCtx.idsUnique Γ && Γ.all (fun d => Ty.wf .any d.ty)

/-- The context of a function's parameters, all bound as `const`. -/
def LocalCtx.ofParams (ps : List Param) : LocalCtx :=
  ps.map (fun p => (⟨p.id, p.ty, .const⟩ : LocalDecl))

end Zjson.Core
