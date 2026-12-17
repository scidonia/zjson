/-
Lexical tokens of the measured JSON fragment.

Keywords are emitted as their own kinds; the census-absent words (`enum`,
`for`, `catch`, …) stay identifiers and are rejected contextually by the
parser, so the rejection names the form where Zig would permit it. `@name` is
one builtin token spanning both characters.
-/

import Zjson.Surface.Span

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

/-- A lexical token kind. Literal payloads are the source text without the
surrounding quotes; escapes are preserved. -/
inductive TokenKind where
  | ident (name : String)
  | intLit (value : Nat)
  | floatLit (text : String)
  | stringLit (text : String)
  | charLit (text : String)
  | builtin (name : String)
  | kwFn | kwConst | kwVar | kwStruct | kwExtern | kwPub | kwComptime | kwInline
  | kwIf | kwElse | kwWhile | kwReturn | kwAnd | kwOr | kwCallconv | kwAlign
  | kwTrue | kwFalse | kwNull | kwUndefined
  | lparen | rparen | lbrace | rbrace | lbracket | rbracket
  | comma | colon | semi | dot | dotDot | dotDotDot
  | eq | eqEq | neq | lt | le | gt | ge
  | plus | plusEq | plusPercent | minus | minusPercent | minusEq | star | starPercent
  | amp | ampEq | pipe | pipeEq | shl | shr | tilde | bang
  | arrow
  | question
  deriving Repr, BEq, DecidableEq

namespace TokenKind

/-- The source text a token was written as, for diagnostics. -/
def text : TokenKind → String
  | .ident n => n
  | .intLit v => toString v
  | .floatLit t => t
  | .stringLit t => t
  | .charLit t => t
  | .builtin n => "@" ++ n
  | .kwFn => "fn"
  | .kwConst => "const"
  | .kwVar => "var"
  | .kwStruct => "struct"
  | .kwExtern => "extern"
  | .kwPub => "pub"
  | .kwComptime => "comptime"
  | .kwInline => "inline"
  | .kwIf => "if"
  | .kwElse => "else"
  | .kwWhile => "while"
  | .kwReturn => "return"
  | .kwAnd => "and"
  | .kwOr => "or"
  | .kwCallconv => "callconv"
  | .kwAlign => "align"
  | .kwTrue => "true"
  | .kwFalse => "false"
  | .kwNull => "null"
  | .kwUndefined => "undefined"
  | .lparen => "("
  | .rparen => ")"
  | .lbrace => "{"
  | .rbrace => "}"
  | .lbracket => "["
  | .rbracket => "]"
  | .comma => ","
  | .colon => ":"
  | .semi => ";"
  | .dot => "."
  | .dotDot => ".."
  | .dotDotDot => "..."
  | .eq => "="
  | .eqEq => "=="
  | .neq => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .plus => "+"
  | .plusEq => "+="
  | .plusPercent => "+%"
  | .minus => "-"
  | .minusPercent => "-%"
  | .minusEq => "-="
  | .star => "*"
  | .starPercent => "*%"
  | .amp => "&"
  | .ampEq => "&="
  | .pipe => "|"
  | .pipeEq => "|="
  | .shl => "<<"
  | .shr => ">>"
  | .tilde => "~"
  | .bang => "!"
  | .arrow => "=>"
  | .question => "?"

end TokenKind

/-- A token: its kind and the byte span it occupies. -/
structure Tok where
  kind : TokenKind
  span : Span
  deriving Repr, BEq, DecidableEq

end Zjson.JsonSurface.Syntax
