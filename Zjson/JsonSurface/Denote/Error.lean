/-
Denotation rejections: the closed vocabulary of forms the typed core cannot
express, the stable code of each, and the failing surface span.

The vocabulary is closed so a caller dispatches on `kind` without reading
rendered text. `code` fixes one stable string per kind; `describe` exists only
for human-facing diagnostics.
-/

import Zjson.Surface.Span
import Zjson.Elab.Error

namespace Zjson.JsonSurface.Denote

open Zjson.Surface (Span)

/-- Why a surface module does not denote. Every constructor names one class of
form outside the core's executable subset, or an elaboration rejection. -/
inductive DenoteErrorKind where
  /-- A file-scope `var`, a body-less function, or an extern with a body. -/
  | unsupportedItem (what : String)
  /-- A type outside the admitted core types. -/
  | unsupportedType (what : String)
  /-- An expression form outside the core's expression grammar. -/
  | unsupportedExpr (what : String)
  /-- A literal class outside the admitted core literals. -/
  | unsupportedLiteral (cls : String)
  /-- A statement form outside the core's statement grammar. -/
  | unsupportedStmt (what : String)
  /-- A binary or unary operator outside the admitted operator set. -/
  | unsupportedOperator (op : String)
  /-- A builtin with no core counterpart in an executable position. -/
  | unsupportedBuiltin (name : String)
  /-- A call in an executable function body. -/
  | unsupportedCall
  /-- A `comptime` parameter, expression, or block. -/
  | comptimeOutsideCore
  /-- A second body-carrying, non-extern function. -/
  | multipleFunctions
  /-- A rejection carried over from `Zjson.Elab.elaborate`. -/
  | elaboration (kind : Zjson.Elab.ElabErrorKind)
  /-- Elaboration succeeded but the produced function fails `Func.wf`; a guard
  that is not reachable by a fixture. -/
  | nonWellFormed
  deriving Repr, BEq

namespace DenoteErrorKind

/-- The stable rejection code for a kind. Total over the closed vocabulary. -/
def code : DenoteErrorKind → String
  | .unsupportedItem _ => "D_ITEM"
  | .unsupportedType _ => "D_TYPE"
  | .unsupportedExpr _ => "D_EXPR"
  | .unsupportedLiteral _ => "D_LITERAL"
  | .unsupportedStmt _ => "D_STMT"
  | .unsupportedOperator _ => "D_OPERATOR"
  | .unsupportedBuiltin _ => "D_BUILTIN"
  | .unsupportedCall => "D_CALL"
  | .comptimeOutsideCore => "D_COMPTIME"
  | .multipleFunctions => "D_MULTI_FN"
  | .elaboration _ => "D_ELAB"
  | .nonWellFormed => "D_NON_WF"

/-- Human-readable text for a kind. Fixtures assert on `kind`, `code`, and
`span`, never on this text. -/
def describe : DenoteErrorKind → String
  | .unsupportedItem what => s!"unsupported item: {what}"
  | .unsupportedType what => s!"unsupported type: {what}"
  | .unsupportedExpr what => s!"unsupported expression: {what}"
  | .unsupportedLiteral cls => s!"unsupported literal: {cls}"
  | .unsupportedStmt what => s!"unsupported statement: {what}"
  | .unsupportedOperator op => s!"unsupported operator {op}"
  | .unsupportedBuiltin name => s!"unsupported builtin {name}"
  | .unsupportedCall => "call in an executable function body"
  | .comptimeOutsideCore => "comptime outside the executable core"
  | .multipleFunctions => "more than one body-carrying function"
  | .elaboration kind => s!"elaboration failed: {kind.describe}"
  | .nonWellFormed => "elaborated function is not well formed"

end DenoteErrorKind

/-- A denotation rejection: the failing construct's surface span and the
reason. -/
structure DenoteError where
  span : Span
  kind : DenoteErrorKind
  deriving Repr, BEq

namespace DenoteError

/-- The stable rejection code: one fixed string per kind, read by
`denoteErrorCode?` instead of rendered text. -/
def code (e : DenoteError) : String := e.kind.code

/-- Human-readable text for a rejection. -/
def describe (e : DenoteError) : String :=
  s!"{e.kind.describe} at bytes [{e.span.start}, {e.span.stop})"

end DenoteError

end Zjson.JsonSurface.Denote
