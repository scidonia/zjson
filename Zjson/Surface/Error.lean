/-
Parse errors: the offending byte span and a machine-checkable reason.

The rejection vocabulary is closed: a caller can match on `ParseErrorKind`
without inspecting a rendered message. `ParseError.describe` exists only for
human-facing diagnostics.
-/

import Zjson.Surface.Span

namespace Zjson.Surface

/-- Why a source text was rejected. -/
inductive ParseErrorKind where
  /-- The input ended where a token was required. -/
  | unexpectedEnd (expected : String)
  /-- A different token was required at this position. -/
  | unexpectedToken (expected found : String)
  /-- An operator outside the admitted set (`*`, `/`, `%`, `&`, `|`, `^`, `~`,
  `!`, `<<`, `>>`, unary `-`, `and`, `or`). -/
  | unsupportedOperator (op : String)
  /-- A reserved word used where an identifier is expected (`for`, `u64`,
  `isize`, …): a spelling of the section 3 set or an `i`/`u`/`f`-digit shape,
  rejected at that token's span. -/
  | unsupportedKeyword (keyword : String)
  /-- A lexical class or literal form outside the admitted set (`string`,
  `char`, `float`, `non-decimal integer`, `numeric separator`, `unknown
  character`, `multiline string`, `unterminated literal`); `string` and `char`
  are reported when the parser reaches the token. -/
  | unsupportedLiteral (cls : String)
  /-- A type outside the admitted set, naming what was attempted. -/
  | unsupportedType (what : String)
  /-- A builtin other than `@as` and `@intCast`, named as `@name`. -/
  | unsupportedBuiltin (name : String)
  /-- A field access other than `.len`, naming the field as written. -/
  | unsupportedField (field : String)
  /-- An admitted-position construct outside the grammar, naming the form. -/
  | unsupportedForm (form : String)
  /-- An lvalue chain not followed by `=`, naming the token found. -/
  | invalidAssignmentTarget (found : String)
  /-- A second comparison operator after a comparison, naming the operator. -/
  | chainedComparison (op : String)
  deriving Repr, BEq, DecidableEq

structure ParseError where
  /-- The offending byte range. -/
  span : Span
  /-- The rejection constructor with its payload. -/
  kind : ParseErrorKind
  deriving Repr, BEq, DecidableEq

namespace ParseError

/-- Human-readable text for a rejection reason. Tests assert on `kind` and
`span`, never on this text. -/
def describeKind : ParseErrorKind → String
  | .unexpectedEnd expected => s!"unexpected end of input, expected {expected}"
  | .unexpectedToken expected found => s!"unexpected {found}, expected {expected}"
  | .unsupportedOperator op => s!"unsupported operator {op}"
  | .unsupportedKeyword keyword => s!"unsupported keyword {keyword}"
  | .unsupportedLiteral cls => s!"unsupported literal: {cls}"
  | .unsupportedType what => s!"unsupported type: {what}"
  | .unsupportedBuiltin name => s!"unsupported builtin {name}"
  | .unsupportedField field => s!"unsupported field .{field}"
  | .unsupportedForm form => s!"unsupported form: {form}"
  | .invalidAssignmentTarget found => s!"invalid assignment target: {found}"
  | .chainedComparison op => s!"chained comparison at {op}"

/-- Human-readable text for a parse error. -/
def describe (e : ParseError) : String :=
  s!"{describeKind e.kind} at bytes [{e.span.start}, {e.span.stop})"

end ParseError

end Zjson.Surface
