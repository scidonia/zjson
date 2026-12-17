/-
Elaboration rejections: the closed vocabulary of failure kinds and the error
value that pairs a kind with its source span.
-/

import Zjson.Core.Basic

namespace Zjson.Elab

/-- The closed vocabulary of elaboration failures. The surface admits no other
rejection, so a caller can dispatch on the whole set. -/
inductive ElabErrorKind where
  /-- A name is not bound in the current scope. -/
  | unboundName (name : String)
  /-- A binding repeats a name already in scope. -/
  | duplicateBinding (name : String)
  /-- A binding uses a type or keyword spelling. -/
  | reservedBinding (name : String)
  /-- An assignment targets a `const` binding or a parameter. -/
  | immutableWrite (name : String)
  /-- A store goes through a `[]const u8` view. -/
  | readonlyStore
  /-- A store base is not a plain local of a slice type. -/
  | nonStoreTarget
  /-- Two typed operands do not unify, or a condition is not `bool`. -/
  | typeMismatch (expected actual : Core.Ty)
  /-- An operand is not admitted at its position. -/
  | operandNotAdmitted (req : Core.TyReq) (actual : Core.Ty)
  /-- The pair is not an admitted coercion. -/
  | coercionRejected («from» to : Core.Ty)
  /-- An integer literal does not fit the destination type. -/
  | literalOutOfRange (value : Nat) (to : Core.Ty)
  /-- An integer literal has no expected type. -/
  | literalNeedsType
  /-- An integer literal appears where a non-integer type is expected. -/
  | literalAtNonInteger (to : Core.Ty)
  /-- `@intCast` has no expected type to cast to. -/
  | castNeedsExpected
  /-- A function result type is not scalar. -/
  | nonScalarResult (actual : Core.Ty)
  /-- A function body contains no terminating statement. -/
  | nonTerminatingBody
  /-- A module holds more than one function. -/
  | multipleFunctions
  /-- A module holds no function. -/
  | noFunction
  deriving Repr, BEq, DecidableEq

/-- An elaboration rejection: the failed construct's span and its kind. -/
structure ElabError where
  span : Core.Span
  kind : ElabErrorKind
  deriving Repr, BEq, DecidableEq

/-- Human-readable text for a failure kind. Callers dispatch on the kind, not
on this text. -/
def ElabErrorKind.describe : ElabErrorKind → String
  | .unboundName name => s!"unbound name '{name}'"
  | .duplicateBinding name => s!"duplicate binding '{name}'"
  | .reservedBinding name => s!"reserved name '{name}' used as a binding"
  | .immutableWrite name => s!"write to immutable binding '{name}'"
  | .readonlyStore => "store through a []const u8 view"
  | .nonStoreTarget => "store target is not a plain local slice"
  | .typeMismatch expected actual =>
      s!"type mismatch: expected {reprStr expected}, found {reprStr actual}"
  | .operandNotAdmitted req actual =>
      s!"operand of type {reprStr actual} is not admitted at a {reprStr req} position"
  | .coercionRejected «from» to =>
      s!"coercion from {reprStr «from»} to {reprStr to} is not admitted"
  | .literalOutOfRange value to =>
      s!"literal {value} does not fit {reprStr to}"
  | .literalNeedsType => "integer literal has no expected type"
  | .literalAtNonInteger to =>
      s!"integer literal where {reprStr to} is expected"
  | .castNeedsExpected => "@intCast has no expected type"
  | .nonScalarResult actual =>
      s!"function result type {reprStr actual} is not scalar"
  | .nonTerminatingBody => "function body contains no terminating statement"
  | .multipleFunctions => "more than one function in the module"
  | .noFunction => "no function in the module"

/-- Human-readable text for a rejection, with its span. -/
def ElabError.describe (e : ElabError) : String :=
  s!"{e.kind.describe} at bytes [{e.span.start}, {e.span.stop})"

end Zjson.Elab
