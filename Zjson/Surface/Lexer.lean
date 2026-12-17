/-
Tokenizer for the admitted Zig surface.

The lexer scans an `Array Char` and tracks the UTF-8 byte offset
incrementally, so a span always counts bytes even though scanning counts
characters. Whitespace and `//` line comments are skipped.

Rejections raised here: unterminated string/character literals, multi-line
string literals, floats, non-decimal integers, digit separators, unknown
characters, and the operators outside the admitted set. `*`, `?`, and the
string and character literals are emitted as tokens, because the position they
occur in decides the rejection the parser reports (`unsupportedType` for a
pointer or optional type, `unsupportedOperator` for `*` or `?` outside a record
unit, `unsupportedLiteral` for a literal reached at any parse position).
-/

import Zjson.Surface.Span
import Zjson.Surface.Error

namespace Zjson.Surface

namespace Lexer

/-- A lexical token kind. -/
inductive TokenKind where
  | ident (name : String)
  | intLit (value : Nat)
  | stringLit (text : String)
  | charLit (text : String)
  | kwFn | kwConst | kwVar | kwIf | kwElse | kwWhile | kwReturn | kwTrue | kwFalse
  | lparen | rparen | lbrace | rbrace
  | comma | colon | semi | eq
  | eqEq | neq | lt | le | gt | ge
  | plus | plusPercent | minus
  | star
  | dot | dotDot | lbracket | rbracket | at
  | question
  deriving Repr, BEq, DecidableEq

namespace TokenKind

/-- The source text a token was written as, for diagnostics. -/
def text : TokenKind → String
  | .ident n => n
  | .intLit v => toString v
  | .stringLit t => t
  | .charLit t => t
  | .kwFn => "fn"
  | .kwConst => "const"
  | .kwVar => "var"
  | .kwIf => "if"
  | .kwElse => "else"
  | .kwWhile => "while"
  | .kwReturn => "return"
  | .kwTrue => "true"
  | .kwFalse => "false"
  | .lparen => "("
  | .rparen => ")"
  | .lbrace => "{"
  | .rbrace => "}"
  | .comma => ","
  | .colon => ":"
  | .semi => ";"
  | .eq => "="
  | .eqEq => "=="
  | .neq => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .plus => "+"
  | .plusPercent => "+%"
  | .minus => "-"
  | .star => "*"
  | .dot => "."
  | .dotDot => ".."
  | .lbracket => "["
  | .rbracket => "]"
  | .at => "@"
  | .question => "?"

end TokenKind

/-- A token: its kind and the byte span it occupies. -/
structure Tok where
  kind : TokenKind
  span : Span
  deriving Repr, BEq, DecidableEq

def isDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def isLower (c : Char) : Bool := decide (97 ≤ c.toNat ∧ c.toNat ≤ 122)

def isUpper (c : Char) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)

def isIdentStart (c : Char) : Bool := isLower c || isUpper c || decide (c = '_')

def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c

def isSpace (c : Char) : Bool :=
  decide (c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')

/-- UTF-8 length of a character, in bytes. -/
def charBytes (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x80 then 1 else if n < 0x800 then 2 else if n < 0x10000 then 3 else 4

def digitsToNat (ds : Array Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- Consume characters while `p` holds. Returns the character index and byte
offset just past the run. -/
partial def scanWhile (s : Array Char) (p : Char → Bool) (i off : Nat) : Nat × Nat :=
  match s[i]? with
  | some c => if p c then scanWhile s p (i + 1) (off + charBytes c) else (i, off)
  | none => (i, off)

/-- Consume up to (not including) the end of the current line. -/
partial def skipLine (s : Array Char) (i off : Nat) : Nat × Nat :=
  match s[i]? with
  | some c => if decide (c = '\n') then (i, off) else skipLine s (i + 1) (off + charBytes c)
  | none => (i, off)

/-- Consume a string body: through the closing quote, or up to a line end.
The third component records whether the closing quote was found. -/
partial def scanStringBody (s : Array Char) (i off : Nat) : Nat × Nat × Bool :=
  match s[i]? with
  | some c =>
    if decide (c = '"') then (i + 1, off + charBytes c, true)
    else if decide (c = '\n') then (i, off, false)
    else scanStringBody s (i + 1) (off + charBytes c)
  | none => (i, off, false)

/-- Consume a character-literal body: through the closing quote, or up to a
line end. The third component records whether the closing quote was found. -/
partial def scanCharBody (s : Array Char) (i off : Nat) : Nat × Nat × Bool :=
  match s[i]? with
  | some c =>
    if decide (c = '\'') then (i + 1, off + charBytes c, true)
    else if decide (c = '\n') then (i, off, false)
    else scanCharBody s (i + 1) (off + charBytes c)
  | none => (i, off, false)

def keywordOrIdent (text : String) : TokenKind :=
  if text = "fn" then .kwFn
  else if text = "const" then .kwConst
  else if text = "var" then .kwVar
  else if text = "if" then .kwIf
  else if text = "else" then .kwElse
  else if text = "while" then .kwWhile
  else if text = "return" then .kwReturn
  else if text = "true" then .kwTrue
  else if text = "false" then .kwFalse
  else .ident text

mutual

  /-- Scan tokens from character index `i`, byte offset `off`. -/
  partial def lexFrom (s : Array Char) (toks : Array Tok) (i off : Nat) :
      Except ParseError (Array Tok) :=
    match s[i]? with
    | none => .ok toks
    | some c =>
      if isSpace c then
        lexFrom s toks (i + 1) (off + charBytes c)
      else if decide (c = '/') then
        match s[i + 1]? with
        | some c2 =>
          if decide (c2 = '/') then
            let p := skipLine s (i + 2) (off + 2)
            lexFrom s toks p.1 p.2
          else
            .error ⟨Span.of off (off + 1), .unsupportedOperator "/"⟩
        | none => .error ⟨Span.of off (off + 1), .unsupportedOperator "/"⟩
      else if isIdentStart c then
        lexIdent s toks i off
      else if isDigit c then
        lexNumber s toks i off
      else if decide (c = '"') then
        lexStringLit s toks i off
      else if decide (c = '\'') then
        lexCharLit s toks i off
      else if decide (c = '\\') then
        match s[i + 1]? with
        | some c2 =>
          if decide (c2 = '\\') then
            let p := skipLine s (i + 2) (off + 2)
            .error ⟨Span.of off p.2, .unsupportedLiteral "multiline string"⟩
          else
            .error ⟨Span.of off (off + charBytes c), .unsupportedLiteral "unknown character"⟩
        | none =>
          .error ⟨Span.of off (off + 1), .unsupportedLiteral "unknown character"⟩
      else
        lexPunct s toks i off c

  /-- Emit a one-byte token and continue. -/
  partial def emit1 (s : Array Char) (toks : Array Tok) (k : TokenKind) (i off : Nat) :
      Except ParseError (Array Tok) :=
    lexFrom s (toks.push ⟨k, Span.of off (off + 1)⟩) (i + 1) (off + 1)

  /-- Emit a two-byte token and continue. -/
  partial def emit2 (s : Array Char) (toks : Array Tok) (k : TokenKind) (i off : Nat) :
      Except ParseError (Array Tok) :=
    lexFrom s (toks.push ⟨k, Span.of off (off + 2)⟩) (i + 2) (off + 2)

  /-- Scan an identifier or keyword. -/
  partial def lexIdent (s : Array Char) (toks : Array Tok) (i off : Nat) :
      Except ParseError (Array Tok) :=
    let p := scanWhile s isIdentCont (i + 1) (off + 1)
    let text := String.ofList (s.extract i p.1).toList
    lexFrom s (toks.push ⟨keywordOrIdent text, Span.of off p.2⟩) p.1 p.2

  /-- Scan a numeric literal, rejecting the non-decimal classes. -/
  partial def lexNumber (s : Array Char) (toks : Array Tok) (i off : Nat) :
      Except ParseError (Array Tok) :=
    let p := scanWhile s isDigit (i + 1) (off + 1)
    let value := digitsToNat (s.extract i p.1)
    let emitInt : Except ParseError (Array Tok) :=
      lexFrom s (toks.push ⟨.intLit value, Span.of off p.2⟩) p.1 p.2
    match s[p.1]? with
    | none => .ok (toks.push ⟨.intLit value, Span.of off p.2⟩)
    | some c =>
      if decide (c = '.') then
        match s[p.1 + 1]? with
        | some d =>
          if isDigit d then
            let q := scanWhile s (fun ch => isDigit ch || isIdentCont ch) (p.1 + 1) (p.2 + 1)
            .error ⟨Span.of off q.2, .unsupportedLiteral "float"⟩
          else emitInt
        | none => emitInt
      else if decide (c = '_') then
        let q := scanWhile s (fun ch => isDigit ch || decide (ch = '_')) p.1 p.2
        .error ⟨Span.of off q.2, .unsupportedLiteral "numeric separator"⟩
      else if isIdentStart c then
        let q := scanWhile s isIdentCont (p.1 + 1) (p.2 + charBytes c)
        .error ⟨Span.of off q.2, .unsupportedLiteral "non-decimal integer"⟩
      else
        emitInt

  /-- Scan a double-quoted string literal token. -/
  partial def lexStringLit (s : Array Char) (toks : Array Tok) (i off : Nat) :
      Except ParseError (Array Tok) :=
    let p := scanStringBody s (i + 1) (off + 1)
    if p.2.2 then
      let text := String.ofList (s.extract i p.1).toList
      lexFrom s (toks.push ⟨.stringLit text, Span.of off p.2.1⟩) p.1 p.2.1
    else
      .error ⟨Span.of off p.2.1, .unsupportedLiteral "unterminated literal"⟩

  /-- Scan a single-quoted character literal token. -/
  partial def lexCharLit (s : Array Char) (toks : Array Tok) (i off : Nat) :
      Except ParseError (Array Tok) :=
    let p := scanCharBody s (i + 1) (off + 1)
    if p.2.2 then
      let text := String.ofList (s.extract i p.1).toList
      lexFrom s (toks.push ⟨.charLit text, Span.of off p.2.1⟩) p.1 p.2.1
    else
      .error ⟨Span.of off p.2.1, .unsupportedLiteral "unterminated literal"⟩

  /-- Scan punctuation, applying maximal munch for the two-character tokens. -/
  partial def lexPunct (s : Array Char) (toks : Array Tok) (i off : Nat) (c : Char) :
      Except ParseError (Array Tok) :=
    if decide (c = '=') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '=') then emit2 s toks .eqEq i off else emit1 s toks .eq i off
      | none => .ok (toks.push ⟨.eq, Span.of off (off + 1)⟩)
    else if decide (c = '!') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '=') then emit2 s toks .neq i off
                   else .error ⟨Span.of off (off + 1), .unsupportedOperator "!"⟩
      | none => .error ⟨Span.of off (off + 1), .unsupportedOperator "!"⟩
    else if decide (c = '<') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '=') then emit2 s toks .le i off
        else if decide (c2 = '<') then .error ⟨Span.of off (off + 2), .unsupportedOperator "<<"⟩
        else emit1 s toks .lt i off
      | none => .ok (toks.push ⟨.lt, Span.of off (off + 1)⟩)
    else if decide (c = '>') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '=') then emit2 s toks .ge i off
        else if decide (c2 = '>') then .error ⟨Span.of off (off + 2), .unsupportedOperator ">>"⟩
        else emit1 s toks .gt i off
      | none => .ok (toks.push ⟨.gt, Span.of off (off + 1)⟩)
    else if decide (c = '+') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '%') then emit2 s toks .plusPercent i off else emit1 s toks .plus i off
      | none => .ok (toks.push ⟨.plus, Span.of off (off + 1)⟩)
    else if decide (c = '.') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '.') then emit2 s toks .dotDot i off else emit1 s toks .dot i off
      | none => .ok (toks.push ⟨.dot, Span.of off (off + 1)⟩)
    else if decide (c = '*') then emit1 s toks .star i off
    else if decide (c = '-') then emit1 s toks .minus i off
    else if decide (c = '(') then emit1 s toks .lparen i off
    else if decide (c = ')') then emit1 s toks .rparen i off
    else if decide (c = '{') then emit1 s toks .lbrace i off
    else if decide (c = '}') then emit1 s toks .rbrace i off
    else if decide (c = ',') then emit1 s toks .comma i off
    else if decide (c = ':') then emit1 s toks .colon i off
    else if decide (c = ';') then emit1 s toks .semi i off
    else if decide (c = '[') then emit1 s toks .lbracket i off
    else if decide (c = ']') then emit1 s toks .rbracket i off
    else if decide (c = '@') then emit1 s toks .at i off
    else if decide (c = '%') then .error ⟨Span.of off (off + 1), .unsupportedOperator "%"⟩
    else if decide (c = '&') then .error ⟨Span.of off (off + 1), .unsupportedOperator "&"⟩
    else if decide (c = '|') then .error ⟨Span.of off (off + 1), .unsupportedOperator "|"⟩
    else if decide (c = '^') then .error ⟨Span.of off (off + 1), .unsupportedOperator "^"⟩
    else if decide (c = '~') then .error ⟨Span.of off (off + 1), .unsupportedOperator "~"⟩
    else if decide (c = '?') then emit1 s toks .question i off
    else
      .error ⟨Span.of off (off + charBytes c), .unsupportedLiteral "unknown character"⟩

end

/-- Tokenize a source string. -/
def lex (src : String) : Except ParseError (Array Tok) :=
  lexFrom src.toList.toArray #[] 0 0

end Lexer

end Zjson.Surface
