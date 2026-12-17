/-
Rejections of the measured JSON fragment: the offending byte span, a closed
reason vocabulary, and one stable code per rejected form.

The vocabulary is closed so a caller can match on `ErrorKind` without reading
rendered text. `code` fixes the stable codes the reject table of the fragment
spec names; `describe` exists only for human-facing diagnostics.
-/

import Zjson.Surface.Span

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

/-- A construct the fragment census measured as absent. Every one is rejected
at the span where Zig would permit it rather than parsed as an admitted form. -/
inductive ForbiddenForm where
  | enumKw | unionKw | exportKw | noaliasKw
  | forKw | breakKw | continueKw | tryKw
  | switchKw | catchKw | orelseKw | deferKw | errdeferKw
  | alignCastBuiltin | optionalPointer | optionalSlice | optionalType
  deriving Repr, BEq, DecidableEq

namespace ForbiddenForm

/-- The stable rejection code for an absent form. -/
def code : ForbiddenForm → String
  | .enumKw => "E_ENUM"
  | .unionKw => "E_UNION"
  | .exportKw => "E_EXPORT"
  | .noaliasKw => "E_NOALIAS"
  | .forKw => "E_FOR"
  | .breakKw => "E_BREAK"
  | .continueKw => "E_CONTINUE"
  | .tryKw => "E_TRY"
  | .switchKw => "E_SWITCH"
  | .catchKw => "E_CATCH"
  | .orelseKw => "E_ORELSE"
  | .deferKw => "E_DEFER"
  | .errdeferKw => "E_ERRDEFER"
  | .alignCastBuiltin => "E_ALIGNCAST"
  | .optionalPointer => "E_OPT_PTR"
  | .optionalSlice => "E_OPT_SLICE"
  | .optionalType => "E_OPT_TYPE"

/-- Human-readable name of an absent form. -/
def describe : ForbiddenForm → String
  | .enumKw => "enum"
  | .unionKw => "union"
  | .exportKw => "export"
  | .noaliasKw => "noalias"
  | .forKw => "for"
  | .breakKw => "break"
  | .continueKw => "continue"
  | .tryKw => "try"
  | .switchKw => "switch"
  | .catchKw => "catch"
  | .orelseKw => "orelse"
  | .deferKw => "defer"
  | .errdeferKw => "errdefer"
  | .alignCastBuiltin => "@alignCast"
  | .optionalPointer => "?*"
  | .optionalSlice => "?["
  | .optionalType => "?T"

end ForbiddenForm

/-- Why a source text was rejected. -/
inductive ErrorKind where
  /-- A census-absent form, at the span where Zig would permit it. -/
  | forbidden (form : ForbiddenForm)
  /-- A different token was required at this position. -/
  | unexpectedToken (expected found : String)
  /-- The input ended where a token was required. -/
  | unexpectedEnd (expected : String)
  /-- An operator outside the admitted set (`^`, `/`, `%`, stray `/`). -/
  | unsupportedOperator (op : String)
  /-- A lexical class outside the admitted set (float, unterminated literal,
  unknown character, multiline string, non-decimal integer). -/
  | unsupportedLiteral (cls : String)
  /-- A builtin other than the measured set, named as `@name`. -/
  | unsupportedBuiltin (name : String)
  /-- A type outside the admitted set, naming what was attempted. -/
  | unsupportedType (what : String)
  /-- An admitted-position construct outside the grammar, naming the form. -/
  | unsupportedForm (what : String)
  /-- A postfix expression not followed by `=` that cannot be an assignment
  target, naming the token or expression found. -/
  | invalidAssignmentTarget (found : String)
  /-- A second comparison operator in one comparison chain, naming it. -/
  | chainedComparison (op : String)
  deriving Repr, BEq, DecidableEq

namespace ErrorKind

/-- The stable rejection code for a reason. Total over the closed vocabulary. -/
def code : ErrorKind → String
  | .forbidden form => form.code
  | .unexpectedToken _ _ => "E_UNEXPECTED_TOKEN"
  | .unexpectedEnd _ => "E_UNEXPECTED_END"
  | .unsupportedOperator _ => "E_OPERATOR"
  | .unsupportedLiteral _ => "E_LITERAL"
  | .unsupportedBuiltin _ => "E_BUILTIN"
  | .unsupportedType _ => "E_TYPE"
  | .unsupportedForm _ => "E_FORM"
  | .invalidAssignmentTarget _ => "E_ASSIGN_TARGET"
  | .chainedComparison _ => "E_CHAIN"

/-- Human-readable text for a rejection reason. Tests assert on `kind` and
`span`, never on this text. -/
def describe : ErrorKind → String
  | .forbidden form => s!"forbidden form {form.describe}"
  | .unexpectedToken expected found => s!"unexpected {found}, expected {expected}"
  | .unexpectedEnd expected => s!"unexpected end of input, expected {expected}"
  | .unsupportedOperator op => s!"unsupported operator {op}"
  | .unsupportedLiteral cls => s!"unsupported literal: {cls}"
  | .unsupportedBuiltin name => s!"unsupported builtin {name}"
  | .unsupportedType what => s!"unsupported type: {what}"
  | .unsupportedForm what => s!"unsupported form: {what}"
  | .invalidAssignmentTarget found => s!"invalid assignment target: {found}"
  | .chainedComparison op => s!"chained comparison at {op}"

end ErrorKind

/-- A rejection: the offending byte range and the reason. -/
structure SyntaxError where
  span : Span
  kind : ErrorKind
  deriving Repr, BEq, DecidableEq

namespace SyntaxError

/-- The stable rejection code, for the contract driver's report. -/
def code (e : SyntaxError) : String := e.kind.code

/-- Human-readable text for a rejection. -/
def describe (e : SyntaxError) : String :=
  s!"{e.kind.describe} at bytes [{e.span.start}, {e.span.stop})"

end SyntaxError

end Zjson.JsonSurface.Syntax
