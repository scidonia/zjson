/-
Tokenizer for the measured JSON fragment.

The lexer scans an `Array Char` and tracks the UTF-8 byte offset
incrementally, so a span always counts bytes even though scanning counts
characters. Whitespace and `//` line comments are skipped.

Strict lexing rejects `^`, `/`, bare `%`, floats, unterminated literals,
multiline strings, non-decimal integers, bad hex literals, lone `@`, and
unknown characters. Extension lexing (`lexExt`) instead emits decimal float
literals as `floatLit` tokens for the initializer subset. Bare `%` is rejected
while the wrapping forms `+%`, `-%` and `*%` are admitted as tokens. `?`, `*`,
`[`, `]` and `align` are emitted as tokens because the position they occur in
decides the rejection the parser reports (`E_OPT_PTR`, `E_OPT_SLICE`,
`E_OPT_TYPE`, or the admitted pointer forms).
-/

import Zjson.Surface.Span
import Zjson.JsonSurface.Syntax.Error
import Zjson.JsonSurface.Syntax.Token

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

namespace Lexer

def isDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def isHexDigit (c : Char) : Bool :=
  isDigit c || decide (97 ≤ c.toNat ∧ c.toNat ≤ 102) ||
    decide (65 ≤ c.toNat ∧ c.toNat ≤ 70)

def isLower (c : Char) : Bool := decide (97 ≤ c.toNat ∧ c.toNat ≤ 122)

def isUpper (c : Char) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)

def isIdentStart (c : Char) : Bool := isLower c || isUpper c || decide (c = '_')

def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c

def isSpace (c : Char) : Bool :=
  decide (c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')

def isDecOrUnderscore (c : Char) : Bool := isDigit c || decide (c = '_')

def isHexOrUnderscore (c : Char) : Bool := isHexDigit c || decide (c = '_')

/-- UTF-8 length of a character, in bytes. -/
def charBytes (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x80 then 1 else if n < 0x800 then 2 else if n < 0x10000 then 3 else 4

/-- The UTF-8 byte length of a source string. -/
def byteLength (src : String) : Nat :=
  src.toList.foldl (fun n c => n + charBytes c) 0

/-- Value of a hex digit. -/
def hexDigitVal (c : Char) : Nat :=
  let n := c.toNat
  if n ≤ 57 then n - 48 else if n ≤ 70 then n - 55 else n - 87

/-- The value of a run of digits in `base`, ignoring `_` separators. -/
def digitsToNat (base : Nat) (ds : Array Char) : Nat :=
  ds.foldl (fun acc c => if decide (c = '_') then acc else acc * base + hexDigitVal c) 0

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
Backslash escapes consume the following character. The third component records
whether the closing quote was found. -/
partial def scanStringBody (s : Array Char) (i off : Nat) : Nat × Nat × Bool :=
  match s[i]? with
  | some c =>
    if decide (c = '"') then (i + 1, off + charBytes c, true)
    else if decide (c = '\n') then (i, off, false)
    else if decide (c = '\\') then
      match s[i + 1]? with
      | some c2 => scanStringBody s (i + 2) (off + charBytes c + charBytes c2)
      | none => (i + 1, off + charBytes c, false)
    else scanStringBody s (i + 1) (off + charBytes c)
  | none => (i, off, false)

/-- Consume a character-literal body: through the closing quote, or up to a
line end. Backslash escapes consume the following character. The third
component records whether the closing quote was found. -/
partial def scanCharBody (s : Array Char) (i off : Nat) : Nat × Nat × Bool :=
  match s[i]? with
  | some c =>
    if decide (c = '\'') then (i + 1, off + charBytes c, true)
    else if decide (c = '\n') then (i, off, false)
    else if decide (c = '\\') then
      match s[i + 1]? with
      | some c2 => scanCharBody s (i + 2) (off + charBytes c + charBytes c2)
      | none => (i + 1, off + charBytes c, false)
    else scanCharBody s (i + 1) (off + charBytes c)
  | none => (i, off, false)

/-- Scan an optional decimal exponent at the character index `i` and byte
offset `off`: `e` or `E`, an optional sign, and a nonempty digit run. -/
private def scanFloatExp (s : Array Char) (i off : Nat) : Option (Nat × Nat) :=
  match s[i]? with
  | some c =>
    if decide (c = 'e') || decide (c = 'E') then
      let j := i + 1
      let offJ := off + 1
      match s[j]? with
      | some sign =>
        if decide (sign = '+') || decide (sign = '-') then
          let k := j + 1
          match s[k]? with
          | some d =>
            if isDigit d then
              some (scanWhile s isDecOrUnderscore (k + 1) (offJ + 2))
            else none
          | none => none
        else
          if isDigit sign then
            some (scanWhile s isDecOrUnderscore (j + 1) (offJ + 1))
          else none
      | none => none
    else none
  | none => none

def keywordOrIdent (text : String) : TokenKind :=
  if text = "fn" then .kwFn
  else if text = "const" then .kwConst
  else if text = "var" then .kwVar
  else if text = "struct" then .kwStruct
  else if text = "extern" then .kwExtern
  else if text = "pub" then .kwPub
  else if text = "comptime" then .kwComptime
  else if text = "inline" then .kwInline
  else if text = "if" then .kwIf
  else if text = "else" then .kwElse
  else if text = "while" then .kwWhile
  else if text = "return" then .kwReturn
  else if text = "and" then .kwAnd
  else if text = "or" then .kwOr
  else if text = "callconv" then .kwCallconv
  else if text = "align" then .kwAlign
  else if text = "true" then .kwTrue
  else if text = "false" then .kwFalse
  else if text = "null" then .kwNull
  else if text = "undefined" then .kwUndefined
  else .ident text

mutual

  /-- Scan tokens from character index `i`, byte offset `off`. -/
  partial def lexFrom (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    match s[i]? with
    | none => .ok toks
    | some c =>
      if isSpace c then
        lexFrom s toks (i + 1) (off + charBytes c) extended
      else if decide (c = '/') then
        match s[i + 1]? with
        | some c2 =>
          if decide (c2 = '/') then
            let p := skipLine s (i + 2) (off + 2)
            lexFrom s toks p.1 p.2 extended
          else
            .error ⟨Span.of off (off + 1), .unsupportedOperator "/"⟩
        | none => .error ⟨Span.of off (off + 1), .unsupportedOperator "/"⟩
      else if isIdentStart c then
        lexIdent s toks i off extended
      else if isDigit c then
        lexNumber s toks i off extended
      else if decide (c = '"') then
        lexStringLit s toks i off extended
      else if decide (c = '\'') then
        lexCharLit s toks i off extended
      else if decide (c = '@') then
        lexBuiltin s toks i off extended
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
        lexPunct s toks i off c extended

  /-- Emit a one-byte token and continue. -/
  partial def emit1 (s : Array Char) (toks : Array Tok) (k : TokenKind) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    lexFrom s (toks.push ⟨k, Span.of off (off + 1)⟩) (i + 1) (off + 1) extended

  /-- Emit a two-byte token and continue. -/
  partial def emit2 (s : Array Char) (toks : Array Tok) (k : TokenKind) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    lexFrom s (toks.push ⟨k, Span.of off (off + 2)⟩) (i + 2) (off + 2) extended

  /-- Emit a one-byte token at the end of the input. -/
  partial def emit1End (toks : Array Tok) (k : TokenKind) (off : Nat) :
      Except SyntaxError (Array Tok) :=
    .ok (toks.push ⟨k, Span.of off (off + 1)⟩)

  /-- Emit a two-byte token at the end of the input. -/
  partial def emit2End (toks : Array Tok) (k : TokenKind) (off : Nat) :
      Except SyntaxError (Array Tok) :=
    .ok (toks.push ⟨k, Span.of off (off + 2)⟩)

  /-- Scan an identifier or keyword. -/
  partial def lexIdent (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    let p := scanWhile s isIdentCont (i + 1) (off + 1)
    let text := String.ofList (s.extract i p.1).toList
    lexFrom s (toks.push ⟨keywordOrIdent text, Span.of off p.2⟩) p.1 p.2 extended

  /-- Scan a `@name` builtin token. A `@` not followed by an identifier is an
  unknown character. -/
  partial def lexBuiltin (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    match s[i + 1]? with
    | some c =>
      if isIdentStart c then
        let p := scanWhile s isIdentCont (i + 1) (off + 1)
        let name := String.ofList (s.extract (i + 1) p.1).toList
        lexFrom s (toks.push ⟨.builtin name, Span.of off p.2⟩) p.1 p.2 extended
      else
        .error ⟨Span.of off (off + 1), .unsupportedLiteral "unknown character"⟩
    | none =>
      .error ⟨Span.of off (off + 1), .unsupportedLiteral "unknown character"⟩

  /-- Scan a numeric literal: `0x` hex or decimal, both with `_` separators.
  Strict mode rejects floats and non-decimal integers with their whole span;
  extension mode lexes a decimal float as one `floatLit` token. -/
  partial def lexNumber (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    match s[i + 1]? with
    | some c =>
      if decide (c = 'x') then
        let p := scanWhile s isHexOrUnderscore (i + 2) (off + 2)
        if p.1 == i + 2 then
          .error ⟨Span.of off p.2, .unsupportedLiteral "hex literal"⟩
        else
          let value := digitsToNat 16 (s.extract (i + 2) p.1)
          lexFrom s (toks.push ⟨.intLit value, Span.of off p.2⟩) p.1 p.2 extended
      else lexDecimal s toks i off extended
    | none => lexDecimal s toks i off extended

  /-- Scan a decimal literal; strict mode rejects a float or suffix, while
  extension mode emits a decimal float as one `floatLit` token. -/
  partial def lexDecimal (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    let p := scanWhile s isDecOrUnderscore (i + 1) (off + 1)
    let value := digitsToNat 10 (s.extract i p.1)
    let emit : Except SyntaxError (Array Tok) :=
      lexFrom s (toks.push ⟨.intLit value, Span.of off p.2⟩) p.1 p.2 extended
    let emitFloat (endIdx endOff : Nat) : Except SyntaxError (Array Tok) :=
      let text := String.ofList (s.extract i endIdx).toList
      lexFrom s (toks.push ⟨.floatLit text, Span.of off endOff⟩) endIdx endOff
        extended
    match s[p.1]? with
    | none => emit
    | some c =>
      if decide (c = '.') then
        match s[p.1 + 1]? with
        | some d =>
          if isDigit d then
            let q := scanWhile s isDecOrUnderscore (p.1 + 1) (p.2 + 1)
            if extended then
              match scanFloatExp s q.1 q.2 with
              | some e => emitFloat e.1 e.2
              | none => emitFloat q.1 q.2
            else
              .error ⟨Span.of off q.2, .unsupportedLiteral "float"⟩
          else emit
        | none => emit
      else if extended && (decide (c = 'e') || decide (c = 'E')) then
        match scanFloatExp s p.1 p.2 with
        | some e => emitFloat e.1 e.2
        | none =>
          let q := scanWhile s isIdentCont p.1 p.2
          .error ⟨Span.of off q.2, .unsupportedLiteral "non-decimal integer"⟩
      else if isIdentStart c then
        let q := scanWhile s isIdentCont p.1 p.2
        .error ⟨Span.of off q.2, .unsupportedLiteral "non-decimal integer"⟩
      else emit

  /-- Scan a double-quoted string literal token. The stored text is the body
  between the quotes, with escapes preserved. -/
  partial def lexStringLit (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    let p := scanStringBody s (i + 1) (off + 1)
    if p.2.2 then
      let text := String.ofList (s.extract (i + 1) (p.1 - 1)).toList
      lexFrom s (toks.push ⟨.stringLit text, Span.of off p.2.1⟩) p.1 p.2.1 extended
    else
      .error ⟨Span.of off p.2.1, .unsupportedLiteral "unterminated literal"⟩

  /-- Scan a single-quoted character literal token. The stored text is the body
  between the quotes, with escapes preserved. -/
  partial def lexCharLit (s : Array Char) (toks : Array Tok) (i off : Nat)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    let p := scanCharBody s (i + 1) (off + 1)
    if p.2.2 then
      let text := String.ofList (s.extract (i + 1) (p.1 - 1)).toList
      lexFrom s (toks.push ⟨.charLit text, Span.of off p.2.1⟩) p.1 p.2.1 extended
    else
      .error ⟨Span.of off p.2.1, .unsupportedLiteral "unterminated literal"⟩

  /-- Scan punctuation, applying maximal munch for the two-character tokens.
  `^`, bare `%`, and a stray `/` are rejected here at their own span. -/
  partial def lexPunct (s : Array Char) (toks : Array Tok) (i off : Nat) (c : Char)
      (extended : Bool) :
      Except SyntaxError (Array Tok) :=
    if decide (c = '(') then emit1 s toks .lparen i off extended
    else if decide (c = ')') then emit1 s toks .rparen i off extended
    else if decide (c = '{') then emit1 s toks .lbrace i off extended
    else if decide (c = '}') then emit1 s toks .rbrace i off extended
    else if decide (c = '[') then emit1 s toks .lbracket i off extended
    else if decide (c = ']') then emit1 s toks .rbracket i off extended
    else if decide (c = ',') then emit1 s toks .comma i off extended
    else if decide (c = ':') then emit1 s toks .colon i off extended
    else if decide (c = ';') then emit1 s toks .semi i off extended
    else if decide (c = '.') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '.') then emit2 s toks .dotDot i off extended
                   else emit1 s toks .dot i off extended
      | none => emit1End toks .dot off
    else if decide (c = '=') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '=') then emit2 s toks .eqEq i off extended
                   else emit1 s toks .eq i off extended
      | none => emit1End toks .eq off
    else if decide (c = '!') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '=') then emit2 s toks .neq i off extended
                   else emit1 s toks .bang i off extended
      | none => emit1End toks .bang off
    else if decide (c = '<') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '=') then emit2 s toks .le i off extended
        else if decide (c2 = '<') then emit2 s toks .shl i off extended
        else emit1 s toks .lt i off extended
      | none => emit1End toks .lt off
    else if decide (c = '>') then
      match s[i + 1]? with
      | some c2 =>
        if decide (c2 = '=') then emit2 s toks .ge i off extended
        else if decide (c2 = '>') then emit2 s toks .shr i off extended
        else emit1 s toks .gt i off extended
      | none => emit1End toks .gt off
    else if decide (c = '+') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '=') then emit2 s toks .plusEq i off extended
                   else if decide (c2 = '%') then emit2 s toks .plusPercent i off extended
                   else emit1 s toks .plus i off extended
      | none => emit1End toks .plus off
    else if decide (c = '-') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '%') then emit2 s toks .minusPercent i off extended
                   else emit1 s toks .minus i off extended
      | none => emit1End toks .minus off
    else if decide (c = '*') then
      match s[i + 1]? with
      | some c2 => if decide (c2 = '%') then emit2 s toks .starPercent i off extended
                   else emit1 s toks .star i off extended
      | none => emit1End toks .star off
    else if decide (c = '&') then emit1 s toks .amp i off extended
    else if decide (c = '|') then emit1 s toks .pipe i off extended
    else if decide (c = '~') then emit1 s toks .tilde i off extended
    else if decide (c = '?') then emit1 s toks .question i off extended
    else if decide (c = '%') then
      .error ⟨Span.of off (off + 1), .unsupportedOperator "%"⟩
    else if decide (c = '^') then
      .error ⟨Span.of off (off + 1), .unsupportedOperator "^"⟩
    else if decide (c = '/') then
      .error ⟨Span.of off (off + 1), .unsupportedOperator "/"⟩
    else
      .error ⟨Span.of off (off + charBytes c), .unsupportedLiteral "unknown character"⟩

end

/-- Lex in extension mode: the strict tokens plus decimal float literals. -/
private def lexExtFrom (src : String) : Except SyntaxError (Array Tok) :=
  lexFrom src.toList.toArray #[] 0 0 true

/-- Lex a whole source string into tokens, or reject at the first lexical
error. -/
def lex (src : String) : Except SyntaxError (Array Tok) :=
  lexFrom src.toList.toArray #[] 0 0 false

/-- Combine adjacent strict-lexer token pairs into the extension tokens
`=>`, `-=`, `|=`, and `...` without changing strict `lex` output. -/
private partial def mergeExtTokensAux (toks : Array Tok) (i : Nat)
    (acc : Array Tok) : Array Tok :=
  match toks[i]? with
  | none => acc
  | some t1 =>
      match toks[i + 1]? with
      | none => acc.push t1
      | some t2 =>
          if t1.span.stop == t2.span.start then
            match t1.kind, t2.kind with
            | .eq, .gt =>
                mergeExtTokensAux toks (i + 2)
                  (acc.push ⟨.arrow, Span.of t1.span.start t2.span.stop⟩)
            | .minus, .eq =>
                mergeExtTokensAux toks (i + 2)
                  (acc.push ⟨.minusEq, Span.of t1.span.start t2.span.stop⟩)
            | .pipe, .eq =>
                mergeExtTokensAux toks (i + 2)
                  (acc.push ⟨.pipeEq, Span.of t1.span.start t2.span.stop⟩)
            | .amp, .eq =>
                mergeExtTokensAux toks (i + 2)
                  (acc.push ⟨.ampEq, Span.of t1.span.start t2.span.stop⟩)
            | .dotDot, .dot =>
                mergeExtTokensAux toks (i + 2)
                  (acc.push ⟨.dotDotDot, Span.of t1.span.start t2.span.stop⟩)
            | _, _ => mergeExtTokensAux toks (i + 1) (acc.push t1)
          else mergeExtTokensAux toks (i + 1) (acc.push t1)

/-- Lex a source under the opt-in extension grammar: strict tokenization plus
the extension tokens `=>`, `-=`, `|=`, `&=`, and `...`, and decimal float
literals for the initializer subset. -/
def lexExt (src : String) : Except SyntaxError (Array Tok) :=
  match lexExtFrom src with
  | .error e => .error e
  | .ok toks => .ok (mergeExtTokensAux toks 0 #[])

end Lexer

end Zjson.JsonSurface.Syntax
