/-
Recursive-descent parser for the measured JSON fragment.

`parse : String → Except SyntaxError Module` is the entry point. It lexes the
whole input, then walks the token array once with a cursor: deterministic, no
backtracking, first error wins. The parser is untrusted by design — no theorem
depends on it — so its recursive functions are `partial`, which keeps them
`#guard`-testable without termination proofs.

Census-absent words (`enum`, `union`, `export`, `noalias`, `for`, `break`,
`continue`, `try`, `switch`, `catch`, `orelse`, `defer`, `errdefer`) are lexed
as identifiers and rejected contextually, at every name, modifier, statement,
expression, type and operator position, with the form's own stable code.
-/

import Zjson.Surface.Span
import Zjson.JsonSurface.Syntax.Error
import Zjson.JsonSurface.Syntax.Token
import Zjson.JsonSurface.Syntax.Lexer
import Zjson.JsonSurface.Syntax.Ast

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

/-- Parser state: the token array, the cursor, and the input's byte length. -/
structure PState where
  toks : Array Tok
  pos : Nat
  srcStop : Nat
  extended : Bool := false

/-- A parser action: state-threading over `Except SyntaxError`. -/
abbrev P (α : Type) := StateT PState (Except SyntaxError) α

instance : Nonempty (P α) :=
  ⟨fun _ => .error ⟨Span.of 0 0, .unexpectedEnd ""⟩⟩

namespace Parser

/-! ## Small helpers -/

/-- The census-absent form a word names, if any. -/
def forbiddenOf (n : String) : Option ForbiddenForm :=
  if n = "enum" then some .enumKw
  else if n = "union" then some .unionKw
  else if n = "export" then some .exportKw
  else if n = "noalias" then some .noaliasKw
  else if n = "for" then some .forKw
  else if n = "break" then some .breakKw
  else if n = "continue" then some .continueKw
  else if n = "try" then some .tryKw
  else if n = "switch" then some .switchKw
  else if n = "catch" then some .catchKw
  else if n = "orelse" then some .orelseKw
  else if n = "defer" then some .deferKw
  else if n = "errdefer" then some .errdeferKw
  else none

/-- The decimal value of a run of digits. -/
def digitsToNat (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- The bit width of a `u<digits>`/`i<digits>` type name. -/
def widthBits (n : String) : Nat :=
  match n.toList with
  | _ :: rest => digitsToNat rest
  | [] => 0

/-- Abort with a rejection reason at the given span. -/
def failWith (span : Span) (kind : ErrorKind) : P α := fun _ => throw ⟨span, kind⟩

/-- The current token, if any. -/
def peek? : P (Option Tok) := do
  let s ← get
  pure s.toks[s.pos]?

/-- The token `n` positions after the cursor, if any. -/
def peekAt? (n : Nat) : P (Option Tok) := do
  let s ← get
  pure s.toks[s.pos + n]?

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

/-- Whether this parse admits the extension forms. -/
def isExtended : P Bool := do
  let s ← get
  pure s.extended

def endSpan : P Span := do
  let s ← get
  pure (Span.of s.srcStop s.srcStop)

def failEnd (expected : String) : P α := do
  failWith (← endSpan) (.unexpectedEnd expected)

/-- Consume a token of exactly this kind, returning its span. -/
def expectTok (k : TokenKind) (expected : String) : P Span := do
  match ← peek? with
  | some t =>
    if t.kind == k then do
      advance
      pure t.span
    else
      failWith t.span (.unexpectedToken expected t.kind.text)
  | none => failEnd expected

/-- Consume an identifier token, returning its name and span. A census-absent
word is rejected at its own span rather than consumed as a name. -/
def expectIdent : P (String × Span) := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .ident n =>
      match forbiddenOf n with
      | some f => failWith t.span (.forbidden f)
      | none => do
          advance
          pure (n, t.span)
    | k => failWith t.span (.unexpectedToken "identifier" k.text)
  | none => failEnd "identifier"

/-- Consume an integer literal, returning its value and span. -/
def expectInt : P (Nat × Span) := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .intLit v => do
        advance
        pure (v, t.span)
    | k => failWith t.span (.unexpectedToken "integer literal" k.text)
  | none => failEnd "integer literal"

/-- Consume a string-literal token, returning its body text and span. -/
def expectString : P (String × Span) := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .stringLit txt => do
        advance
        pure (txt, t.span)
    | k => failWith t.span (.unexpectedToken "string literal" k.text)
  | none => failEnd "string literal"

/-- Whether an optional `const` follows the `[]` or `[*]` of a pointer type. -/
def parseOptConst : P Bool := do
  match ← peek? with
  | some t => if t.kind == .kwConst then do advance; pure true else pure false
  | none => pure false

/-- Comparison operators, with their source spelling. -/
def cmpOpOf (k : TokenKind) : Option (BinOp × String) :=
  if k == .eqEq then some (.eq, "==")
  else if k == .neq then some (.ne, "!=")
  else if k == .lt then some (.lt, "<")
  else if k == .le then some (.le, "<=")
  else if k == .gt then some (.gt, ">")
  else if k == .ge then some (.ge, ">=")
  else none

/-- A census-absent word in operator position (`catch`, `orelse`) is rejected
at its own span instead of being left for the caller's `;` or `)` check. -/
def checkForbiddenInfix : P Unit := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .ident n =>
      match forbiddenOf n with
      | some f => failWith t.span (.forbidden f)
      | none => pure ()
    | _ => pure ()
  | none => pure ()

/-- Reject an optional type spelling with the span the fragment spec records:
`?*` through the star, `?[` through the bracket, any other `?T` at the `?`. -/
def parseOptionalTy : P Ty := do
  match ← peek? with
  | none => failEnd "type"
  | some q =>
    match ← peekAt? 1 with
    | some t =>
      if t.kind == .star then
        failWith (Span.of q.span.start t.span.stop) (.forbidden .optionalPointer)
      else if t.kind == .lbracket then
        failWith (Span.of q.span.start t.span.stop) (.forbidden .optionalSlice)
      else failWith q.span (.forbidden .optionalType)
    | none => failWith q.span (.forbidden .optionalType)

partial def parseCallconvOpt : P (Option String) := do
  match ← peek? with
  | some t =>
    if t.kind == .kwCallconv then do
      advance
      let _ ← expectTok .lparen "'('"
      let _ ← expectTok .dot "'.'"
      match ← peek? with
      | some t2 =>
        match t2.kind with
        | .ident n =>
          if n = "c" then do
            advance
            let _ ← expectTok .rparen "')'"
            pure (some n)
          else failWith t2.span (.unsupportedForm "callconv")
        | k => failWith t2.span (.unexpectedToken "callconv value" k.text)
      | none => failEnd "callconv value"
    else pure none
  | none => pure none

/-- Convert a parsed postfix expression into an assignment target, or reject
it at its own span. -/
partial def exprToLValue (e : Expr) : P LValue :=
  match e with
  | .ident sp n => pure (.ident sp n)
  | .field sp recv name => do
      let base ← exprToLValue recv
      pure (.field sp base name)
  | .deref sp recv =>
      match recv with
      | .ident .. | .field .. | .index .. | .deref .. => do
          let base ← exprToLValue recv
          pure (.deref sp base)
      | _ => pure (.derefExpr sp recv)
  | .index sp base idx =>
      match base with
      | .ident .. | .field .. | .index .. | .deref .. => do
          let b ← exprToLValue base
          pure (.index sp b idx)
      | _ => do
          let ext ← isExtended
          if ext then pure (.indexExpr sp base idx)
          else failWith e.span (.invalidAssignmentTarget "expression")
  | _ => failWith e.span (.invalidAssignmentTarget "expression")

/-! ## The mutually recursive grammar -/

mutual

  /-- Parse an optional type annotation, `: Type`. -/
  partial def parseOptTyAnn : P (Option Ty) := do
    match ← peek? with
    | some t => if t.kind == .colon then do advance; let ty ← parseTy; pure (some ty) else pure none
    | none => pure none

  /-- Parse a type, admitting optional types, error unions and `f64` only in
  the extension grammar. -/
  partial def parseTy : P Ty := do
    let base ← parseTyBase
    match ← peek? with
    | none => pure base
    | some t =>
      if t.kind == .bang then
        if ← isExtended then do
          advance
          let ok ← parseTy
          pure (.errorUnion (Span.of base.span.start ok.span.stop) base ok)
        else pure base
      else pure base

  /-- Parse a type atom: an identifier, bracket type, pointer, optional,
  vector, or the strict-mode rejection of a leading `?`. -/
  partial def parseTyBase : P Ty := do
    match ← peek? with
    | none => failEnd "type"
    | some t =>
      match t.kind with
      | .ident n =>
        match forbiddenOf n with
        | some f => failWith t.span (.forbidden f)
        | none =>
          if isWidthShapeName n then do
            advance
            let signed := match n.toList with
              | c :: _ => c == 'i'
              | [] => false
            pure (.int t.span signed (widthBits n))
          else if isFloatShapeName n then
            if ← isExtended then
              if n == "f64" then do
                advance
                pure (.prim t.span "f64")
              else failWith t.span (.unsupportedType n)
            else failWith t.span (.unsupportedType n)
          else do
            advance
            if ← isExtended then do
              let rec collect (name : String) (sp : Span) : P (String × Span) := do
                match ← peek? with
                | some dot =>
                  match dot.kind with
                  | .dot =>
                      match ← peekAt? 1 with
                      | some nm =>
                          match nm.kind with
                          | .ident seg =>
                              match forbiddenOf seg with
                              | some _ => pure (name, sp)
                              | none => do
                                  advance
                                  advance
                                  collect (name ++ "." ++ seg)
                                    (Span.of sp.start nm.span.stop)
                          | _ => pure (name, sp)
                      | none => pure (name, sp)
                  | _ => pure (name, sp)
                | none => pure (name, sp)
              let (full, fsp) ← collect n t.span
              pure (.prim fsp full)
            else pure (.prim t.span n)
      | .lbracket => parseBracketTy
      | .star => parsePtrTy
      | .question =>
        if ← isExtended then do
          advance
          let elem ← parseTy
          pure (.optional (Span.of t.span.start elem.span.stop) elem)
        else parseOptionalTy
      | .builtin n =>
        if n = "Vector" then parseVectorTy t
        else failWith t.span (.unsupportedBuiltin ("@" ++ n))
      | k => failWith t.span (.unsupportedType k.text)

  /-- Parse `[]T`, `[N]T`, or `[*]T`. -/
  partial def parseBracketTy : P Ty := do
    let lb ← expectTok .lbracket "'['"
    match ← peek? with
    | none => failEnd "']'"
    | some t =>
      if t.kind == .rbracket then do
        advance
        let isConst ← parseOptConst
        let elem ← parseTy
        pure (.slice (Span.of lb.start elem.span.stop) isConst elem)
      else if t.kind == .star then do
        advance
        let _ ← expectTok .rbracket "']'"
        let isConst ← parseOptConst
        let elem ← parseTy
        pure (.manyPtr (Span.of lb.start elem.span.stop) isConst elem)
      else
        match t.kind with
        | .intLit len => do
            advance
            let _ ← expectTok .rbracket "']'"
            let elem ← parseTy
            pure (.array (Span.of lb.start elem.span.stop) len elem)
        | k => failWith t.span (.unexpectedToken "']' or integer literal" k.text)

  /-- Parse `*T`, `*const T`, or `*align(N) const T`. -/
  partial def parsePtrTy : P Ty := do
    let star ← expectTok .star "'*'"
    let align ← match ← peek? with
      | some t =>
        if t.kind == .kwAlign then do
          advance
          let _ ← expectTok .lparen "'('"
          let (v, vsp) ← expectInt
          let _ ← expectTok .rparen "')'"
          pure (some (Expr.intLit vsp v))
        else pure none
      | none => pure none
    let isConst ← parseOptConst
    let elem ← parseTy
    pure (.ptr (Span.of star.start elem.span.stop) isConst align elem)

  /-- Parse `@Vector(N, T)` in type position. -/
  partial def parseVectorTy (t : Tok) : P Ty := do
    advance
    let _ ← expectTok .lparen "'('"
    let (lanes, _) ← expectInt
    let _ ← expectTok .comma "','"
    let elem ← parseTy
    let rp ← expectTok .rparen "')'"
    pure (.vector (Span.of t.span.start rp.stop) lanes elem)

  /-- Parse a full expression, rejecting a census-absent infix word. -/
  partial def parseExpr : P Expr := do
    let e ← parseExprCore
    checkForbiddenInfix
    pure e

  /-- The loosest expression forms: `if`, `comptime`, extension switch/return,
  then the operator ladder. -/
  partial def parseExprCore : P Expr := do
    match ← peek? with
    | none => failEnd "expression"
    | some t =>
      match t.kind with
      | .kwIf => parseIfExpr
      | .kwComptime => do
          let kw ← expectTok .kwComptime "comptime"
          let e ← parseExpr
          pure (.comptimeExpr (Span.of kw.start e.span.stop) e)
      | .ident "switch" => do
          if ← isExtended then parseSwitchExpr else parseCatch
      | .kwReturn => do
          if ← isExtended then parseRetExpr else parseCatch
      | _ => parseCatch

  /-- Parse the extension `catch [|e|] handler` infix. The capture is optional;
  a captured block handler produces `catchBlock`, and any other expression
  handler produces `catchExpr`. Strict `parse` leaves the word for its
  forbidden-form rejection. -/
  partial def parseCatch : P Expr := do
    let lhs ← parseOrelse
    match ← peek? with
    | none => pure lhs
    | some t =>
        match t.kind with
        | .ident "catch" => do
            let ext ← isExtended
            if ext then do
              advance
              let capture? : Option String ←
                match ← peek? with
                | some p =>
                    if p.kind == .pipe then do
                      advance
                      let (errName, _) ← expectIdent
                      let _ ← expectTok .pipe "'|'"
                      pure (some errName)
                    else pure none
                | none => pure none
              let errName := capture?.getD ""
              match ← peek? with
              | some lb =>
                if lb.kind == .lbrace && capture?.isSome then do
                  let body ← parseBlock
                  pure (.catchBlock (Span.of lhs.span.start body.span.stop)
                    lhs errName body)
                else do
                  let handler ← parseExpr
                  pure (.catchExpr (Span.of lhs.span.start handler.span.stop)
                    lhs errName handler)
              | none => failEnd "catch handler"
            else pure lhs
        | _ => pure lhs

  /-- Parse the extension `orelse` infix, right associative and looser than
  `or`. Strict `parse` leaves the word for its forbidden-form rejection. -/
  partial def parseOrelse : P Expr := do
    let lhs ← parseOr
    match ← peek? with
    | none => pure lhs
    | some t =>
        match t.kind with
        | .ident "orelse" =>
            if ← isExtended then do
              advance
              let rhs ← parseExpr
              pure (.orelseExpr (Span.of lhs.span.start rhs.span.stop) lhs rhs)
            else pure lhs
        | _ => pure lhs

  /-- Parse `return expr` in expression position, without consuming `;`. -/
  partial def parseRetExpr : P Expr := do
    match ← peek? with
    | none => failEnd "return expression"
    | some kw =>
        advance
        let v ← parseExpr
        pure (.retExpr (Span.of kw.span.start v.span.stop) v)

  /-- Parse one switch-pattern atom: integer literal, character literal, or
  global-constant identifier. -/
  partial def parseSwitchPatAtom : P SwitchPat := do
    match ← peek? with
    | none => failEnd "switch pattern"
    | some t =>
        match t.kind with
        | .intLit v => do
            advance
            pure (.intLit t.span v)
        | .charLit txt => do
            advance
            pure (.charLit t.span txt)
        | .ident n =>
            let plain : P SwitchPat := do
              match forbiddenOf n with
              | some f => failWith t.span (.forbidden f)
              | none => do
                  advance
                  pure (.ident t.span n)
            if n == "error" then do
              let ext ← isExtended
              if ext then
                match ← peekAt? 1, ← peekAt? 2 with
                | some t1, some t2 =>
                    if t1.kind == .dot then
                      match t2.kind with
                      | .ident nm => do
                          advance
                          advance
                          advance
                          pure (.errorName (Span.of t.span.start t2.span.stop) nm)
                      | _ => plain
                    else plain
                | _, _ => plain
              else plain
            else plain
        | k => failWith t.span (.unexpectedToken "switch pattern" k.text)

  /-- Parse an extended switch pattern: one atom, or `lo...hi` over two atoms. -/
  partial def parseSwitchPat : P SwitchPat := do
    let lo ← parseSwitchPatAtom
    match ← peek? with
    | some t =>
        if t.kind == .dotDotDot then do
          advance
          let hi ← parseSwitchPatAtom
          pure (.range (Span.of (SwitchPat.span lo).start (SwitchPat.span hi).stop) lo hi)
        else pure lo
    | none => pure lo

  /-- Parse the arm list of an extended switch expression; `else` supplies the
  default. Trailing commas are accepted. -/
  partial def parseSwitchArms (acc : Array SwitchArm) :
      P (Array SwitchArm × Option Expr) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
        if t.kind == .rbrace then pure (acc, none)
        else if t.kind == .kwElse then do
          advance
          let _ ← expectTok .arrow "'=>'"
          let body ← parseExpr
          match ← peek? with
          | some t2 => if t2.kind == .comma then advance else pure ()
          | none => pure ()
          pure (acc, some body)
        else do
          let pat ← parseSwitchPat
          let _ ← expectTok .arrow "'=>'"
          let arm ← match ← peek? with
            | some lb =>
                if lb.kind == .lbrace then do
                  let blk ← parseBlock
                  pure (SwitchArm.block pat blk
                    (Span.of (SwitchPat.span pat).start (Block.span blk).stop))
                else do
                  let body ← parseExpr
                  pure (SwitchArm.mk pat body
                    (Span.of (SwitchPat.span pat).start body.span.stop))
            | none => failEnd "switch arm body"
          let acc := acc.push arm
          match ← peek? with
          | none => failEnd "'}'"
          | some t2 =>
              if t2.kind == .comma then do
                advance
                parseSwitchArms acc
              else pure (acc, none)

  /-- Parse `switch (scrut) { pat => expr, …, else => expr, }`. -/
  partial def parseSwitchExpr : P Expr := do
    match ← peek? with
    | none => failEnd "switch expression"
    | some sw =>
        advance
        let _ ← expectTok .lparen "'('"
        let scrut ← parseExpr
        let _ ← expectTok .rparen "')'"
        let _ ← expectTok .lbrace "'{'"
        let (arms, dflt?) ← parseSwitchArms #[]
        let rb ← expectTok .rbrace "'}'"
        pure (.switchExpr (Span.of sw.span.start rb.stop) scrut arms dflt?)

  /-- Parse `if (c) e else e` in expression position. -/
  partial def parseIfExpr : P Expr := do
    let kw ← expectTok .kwIf "if"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let thenE ← parseExpr
    let _ ← expectTok .kwElse "else"
    let elseE ← parseExpr
    pure (.ifExpr (Span.of kw.start elseE.span.stop) cond thenE elseE)

  partial def parseOr : P Expr := do
    let lhs ← parseAnd
    parseOrLoop lhs

  partial def parseOrLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .kwOr then do
        advance
        let rhs ← parseAnd
        parseOrLoop (.bin (Span.of lhs.span.start rhs.span.stop) .orOp lhs rhs)
      else pure lhs

  partial def parseAnd : P Expr := do
    let lhs ← parseCmp
    parseAndLoop lhs

  partial def parseAndLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .kwAnd then do
        advance
        let rhs ← parseCmp
        parseAndLoop (.bin (Span.of lhs.span.start rhs.span.stop) .andOp lhs rhs)
      else pure lhs

  /-- Non-associative comparison; a second operator is `E_CHAIN`. -/
  partial def parseCmp : P Expr := do
    let lhs ← parseBitOr
    match ← peek? with
    | none => pure lhs
    | some t =>
      match cmpOpOf t.kind with
      | some (op, _) => do
          advance
          let rhs ← parseBitOr
          match ← peek? with
          | some t2 =>
            match cmpOpOf t2.kind with
            | some (_, op2) => failWith t2.span (.chainedComparison op2)
            | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
          | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
      | none => pure lhs

  partial def parseBitOr : P Expr := do
    let lhs ← parseBitAnd
    parseBitOrLoop lhs

  partial def parseBitOrLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .pipe then do
        advance
        let rhs ← parseBitAnd
        parseBitOrLoop (.bin (Span.of lhs.span.start rhs.span.stop) .bitOr lhs rhs)
      else pure lhs

  partial def parseBitAnd : P Expr := do
    let lhs ← parseShift
    parseBitAndLoop lhs

  partial def parseBitAndLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .amp then do
        advance
        let rhs ← parseShift
        parseBitAndLoop (.bin (Span.of lhs.span.start rhs.span.stop) .bitAnd lhs rhs)
      else pure lhs

  partial def parseShift : P Expr := do
    let lhs ← parseAdd
    parseShiftLoop lhs

  partial def parseShiftLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .shl then do
        advance
        let rhs ← parseAdd
        parseShiftLoop (.bin (Span.of lhs.span.start rhs.span.stop) .shl lhs rhs)
      else if t.kind == .shr then do
        advance
        let rhs ← parseAdd
        parseShiftLoop (.bin (Span.of lhs.span.start rhs.span.stop) .shr lhs rhs)
      else pure lhs

  partial def parseAdd : P Expr := do
    let lhs ← parseMul
    parseAddLoop lhs

  partial def parseAddLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .plus then do
        advance
        let rhs ← parseMul
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) .add lhs rhs)
      else if t.kind == .plusPercent then do
        advance
        let rhs ← parseMul
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) .addWrap lhs rhs)
      else if t.kind == .minus then do
        advance
        let rhs ← parseMul
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) .sub lhs rhs)
      else if t.kind == .minusPercent then do
        advance
        let rhs ← parseMul
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) .subWrap lhs rhs)
      else pure lhs

  partial def parseMul : P Expr := do
    let lhs ← parseUnary
    parseMulLoop lhs

  partial def parseMulLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | none => pure lhs
    | some t =>
      if t.kind == .star then do
        advance
        let rhs ← parseUnary
        parseMulLoop (.bin (Span.of lhs.span.start rhs.span.stop) .mul lhs rhs)
      else if t.kind == .starPercent then do
        advance
        let rhs ← parseUnary
        parseMulLoop (.bin (Span.of lhs.span.start rhs.span.stop) .mulWrap lhs rhs)
      else pure lhs

  partial def parseUnary : P Expr := do
    match ← peek? with
    | none => failEnd "expression"
    | some t =>
      match t.kind with
      | .ident "try" => do
          let ext ← isExtended
          if ext then do
            advance
            let e ← parseUnary
            pure (.tryExpr (Span.of t.span.start e.span.stop) e)
          else parsePostfix
      | .amp => do
          advance
          let e ← parseUnary
          pure (.unary (Span.of t.span.start e.span.stop) .addrOf e)
      | .star => do
          advance
          let e ← parseUnary
          pure (.unary (Span.of t.span.start e.span.stop) .deref e)
      | .minus => do
          advance
          let e ← parseUnary
          pure (.unary (Span.of t.span.start e.span.stop) .neg e)
      | .tilde => do
          advance
          let e ← parseUnary
          pure (.unary (Span.of t.span.start e.span.stop) .bitNot e)
      | .bang => do
          advance
          let e ← parseUnary
          pure (.unary (Span.of t.span.start e.span.stop) .not e)
      | _ => parsePostfix

  partial def parsePostfix : P Expr := do
    let p ← parsePrimary
    parsePostfixLoop p

  partial def parsePostfixLoop (e : Expr) : P Expr := do
    match ← peek? with
    | none => pure e
    | some t =>
      match t.kind with
      | .dot =>
        match ← peekAt? 1 with
        | none => failEnd "field name"
        | some t2 =>
          match t2.kind with
          | .star => do
              advance
              advance
              parsePostfixLoop (.deref (Span.of e.span.start t2.span.stop) e)
          | .ident n =>
            match forbiddenOf n with
            | some f => failWith t2.span (.forbidden f)
            | none => do
                advance
                advance
                parsePostfixLoop (.field (Span.of e.span.start t2.span.stop) e n)
          | k => failWith t2.span (.unexpectedToken "field name" k.text)
      | .lbracket => do
          advance
          let lo ← parseExpr
          match ← peek? with
          | none => failEnd "']'"
          | some t2 =>
            if t2.kind == .dotDot then do
              advance
              let extended ← isExtended
              match ← peek? with
              | some t3 =>
                  if t3.kind == .rbracket && extended then do
                    let rb ← expectTok .rbracket "']'"
                    parsePostfixLoop (.builtin (Span.of e.span.start rb.stop)
                      .sliceToEnd (.exprs #[e, lo]))
                  else do
                    let hi ← parseExpr
                    let rb ← expectTok .rbracket "']'"
                    parsePostfixLoop (.range (Span.of e.span.start rb.stop) e lo hi)
              | none => do
                  let hi ← parseExpr
                  let rb ← expectTok .rbracket "']'"
                  parsePostfixLoop (.range (Span.of e.span.start rb.stop) e lo hi)
            else do
              let rb ← expectTok .rbracket "']'"
              parsePostfixLoop (.index (Span.of e.span.start rb.stop) e lo)
      | .lparen => do
          advance
          let args ← parseArgList
          let rp ← expectTok .rparen "')'"
          parsePostfixLoop (.call (Span.of e.span.start rp.stop) e args)
      | _ => pure e

  /-- Parse an argument list's interior, after the opening `(`. -/
  partial def parseArgList : P (Array Expr) := do
    match ← peek? with
    | none => failEnd "')'"
    | some t => if t.kind == .rparen then pure #[] else parseArgs #[]

  partial def parseArgs (acc : Array Expr) : P (Array Expr) := do
    let e ← parseExpr
    let acc := acc.push e
    match ← peek? with
    | none => failEnd "')'"
    | some t =>
      if t.kind == .comma then do
        advance
        match ← peek? with
        | none => failEnd "')'"
        | some t2 => if t2.kind == .rparen then pure acc else parseArgs acc
      else pure acc

  /-- Parse an atomic expression. -/
  partial def parsePrimary : P Expr := do
    match ← peek? with
    | none => failEnd "expression"
    | some t =>
      match t.kind with
      | .intLit v => do
          advance
          pure (.intLit t.span v)
      | .charLit txt => do
          advance
          pure (.charLit t.span txt)
      | .stringLit txt => do
          advance
          pure (.stringLit t.span txt)
      | .kwTrue => do
          advance
          pure (.boolLit t.span true)
      | .kwFalse => do
          advance
          pure (.boolLit t.span false)
      | .kwNull => do
          advance
          pure (.nullLit t.span)
      | .kwUndefined => do
          advance
          pure (.undefinedLit t.span)
      | .ident n =>
        match forbiddenOf n with
        | some f => failWith t.span (.forbidden f)
        | none =>
          if n = "_" then
            failWith t.span (.unsupportedForm "discard outside assignment")
          else do
            advance
            match ← peek? with
            | some t2 =>
              if t2.kind == .lbrace then do
                let _ ← expectTok .lbrace "'{'"
                let fields ← parseFieldInitList
                let rb ← expectTok .rbrace "'}'"
                pure (.structLit (Span.of t.span.start rb.stop) (some n) fields)
              else pure (.ident t.span n)
            | none => pure (.ident t.span n)
      | .builtin n => parseBuiltinExpr t n
      | .dot =>
        match ← peekAt? 1 with
        | some t2 =>
          if t2.kind == .lbrace then do
            advance
            let _ ← expectTok .lbrace "'{'"
            let fields ← parseFieldInitList
            let rb ← expectTok .rbrace "'}'"
            pure (.structLit (Span.of t.span.start rb.stop) none fields)
          else
            match t2.kind with
            | .ident n =>
                if ← isExtended then do
                  advance
                  advance
                  pure (.ident (Span.of t.span.start t2.span.stop) ("." ++ n))
                else failWith t2.span (.unexpectedToken "'{'" t2.kind.text)
            | _ => failWith t2.span (.unexpectedToken "'{'" t2.kind.text)
        | none => failEnd "'{'"
      | .kwStruct => do
          let kw ← expectTok .kwStruct "struct"
          let _ ← expectTok .lbrace "'{'"
          let items ← parseStructItems
          let rb ← expectTok .rbrace "'}'"
          pure (.anonStruct (Span.of kw.start rb.stop) false items)
      | .kwExtern => do
          let kw ← expectTok .kwExtern "extern"
          let _ ← expectTok .kwStruct "struct"
          let _ ← expectTok .lbrace "'{'"
          let items ← parseStructItems
          let rb ← expectTok .rbrace "'}'"
          pure (.anonStruct (Span.of kw.start rb.stop) true items)
      | .lparen => do
          advance
          let e ← parseExpr
          let _ ← expectTok .rparen "')'"
          pure e
      | k => failWith t.span (.unexpectedToken "expression" k.text)

  /-- Parse a builtin call. `@alignCast` is admitted only by the extension
  grammar; `@Vector` is admitted only in type position. -/
  partial def parseBuiltinExpr (t : Tok) (name : String) : P Expr := do
    advance
    match name with
    | "alignCast" =>
        if ← isExtended then parseBuiltinOneArg t .alignCast
        else failWith t.span (.forbidden .alignCastBuiltin)
    | "sizeOf" => do
        let _ ← expectTok .lparen "'('"
        let ty ← parseTy
        let rp ← expectTok .rparen "')'"
        pure (.builtin (Span.of t.span.start rp.stop) .sizeOf (.sizeOf ty))
    | "offsetOf" => do
        let _ ← expectTok .lparen "'('"
        let ty ← parseTy
        let _ ← expectTok .comma "','"
        let (field, _) ← expectString
        let rp ← expectTok .rparen "')'"
        pure (.builtin (Span.of t.span.start rp.stop) .offsetOf (.offsetOf ty field))
    | "as" => do
        let _ ← expectTok .lparen "'('"
        let ty ← parseTy
        let _ ← expectTok .comma "','"
        let e ← parseExpr
        let rp ← expectTok .rparen "')'"
        pure (.builtin (Span.of t.span.start rp.stop) .asCast (.asArg ty e))
    | "import" => do
        let _ ← expectTok .lparen "'('"
        let (path, _) ← expectString
        let rp ← expectTok .rparen "')'"
        pure (.builtin (Span.of t.span.start rp.stop) .importModule (.importPath path))
    | "export" => do
        let _ ← expectTok .lparen "'('"
        let a ← parseExpr
        let _ ← expectTok .comma "','"
        let b ← parseExpr
        let rp ← expectTok .rparen "')'"
        pure (.builtin (Span.of t.span.start rp.stop) .exportSymbol (.exprs #[a, b]))
    | "intCast" => parseBuiltinOneArg t .intCast
    | "truncate" => parseBuiltinOneArg t .truncate
    | "bitCast" => parseBuiltinOneArg t .bitCast
    | "ptrCast" => parseBuiltinOneArg t .ptrCast
    | "splat" => parseBuiltinOneArg t .splat
    | "ctz" => parseBuiltinOneArg t .ctz
    | "clz" => parseBuiltinOneArg t .clz
    | "intFromBool" =>
        if ← isExtended then parseBuiltinOneArg t .intFromBool
        else failWith t.span (.unsupportedBuiltin "@intFromBool")
    | "intFromPtr" =>
        if ← isExtended then parseBuiltinOneArg t .intFromPtr
        else failWith t.span (.unsupportedBuiltin "@intFromPtr")
    | "atomicLoad" =>
        if ← isExtended then do
          let _ ← expectTok .lparen "'('"
          let tyE ← parseExpr
          let _ ← expectTok .comma "','"
          let ptrE ← parseExpr
          let _ ← expectTok .comma "','"
          let ordE ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.builtin (Span.of t.span.start rp.stop) .atomicLoad
            (.exprs #[tyE, ptrE, ordE]))
        else failWith t.span (.unsupportedBuiltin "@atomicLoad")
    | "atomicStore" =>
        if ← isExtended then do
          let _ ← expectTok .lparen "'('"
          let tyE ← parseExpr
          let _ ← expectTok .comma "','"
          let ptrE ← parseExpr
          let _ ← expectTok .comma "','"
          let valE ← parseExpr
          let _ ← expectTok .comma "','"
          let ordE ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.builtin (Span.of t.span.start rp.stop) .atomicStore
            (.exprs #[tyE, ptrE, valE, ordE]))
        else failWith t.span (.unsupportedBuiltin "@atomicStore")
    | "memset" =>
        if ← isExtended then parseBuiltinTwoArgs t .memset
        else failWith t.span (.unsupportedBuiltin "@memset")
    | "memcpy" =>
        if ← isExtended then parseBuiltinTwoArgs t .memcpy
        else failWith t.span (.unsupportedBuiltin "@memcpy")
    | "reduce" => do
        if ← isExtended then do
          let _ ← expectTok .lparen "'('"
          let _ ← expectTok .dot "'.'"
          match ← peek? with
          | none => failEnd "'.Or'"
          | some pt =>
              match pt.kind with
              | .ident n =>
                  if n = "Or" then do
                    advance
                    let _ ← expectTok .comma "','"
                    let e ← parseExpr
                    let rp ← expectTok .rparen "')'"
                    pure (.builtin (Span.of t.span.start rp.stop) .reduceOr
                      (.exprs #[e]))
                  else failWith t.span (.unsupportedBuiltin "@reduce")
              | k => failWith pt.span (.unexpectedToken "'.Or'" k.text)
        else failWith t.span (.unsupportedBuiltin "@reduce")
    | "compileError" => parseBuiltinOneArg t .compileError
    | "Vector" => failWith t.span (.unsupportedBuiltin "@Vector")
    | _ => failWith t.span (.unsupportedBuiltin ("@" ++ name))

  /-- Parse a one-expression builtin call. -/
  partial def parseBuiltinOneArg (t : Tok) (b : Builtin) : P Expr := do
    let _ ← expectTok .lparen "'('"
    let e ← parseExpr
    let rp ← expectTok .rparen "')'"
    pure (.builtin (Span.of t.span.start rp.stop) b (.exprs #[e]))

  /-- Parse a two-expression builtin call. -/
  partial def parseBuiltinTwoArgs (t : Tok) (b : Builtin) : P Expr := do
    let _ ← expectTok .lparen "'('"
    let a ← parseExpr
    let _ ← expectTok .comma "','"
    let bE ← parseExpr
    let rp ← expectTok .rparen "')'"
    pure (.builtin (Span.of t.span.start rp.stop) b (.exprs #[a, bE]))

  /-- Parse a field-initializer list's interior, after the opening `{`. -/
  partial def parseFieldInitList : P (Array FieldInit) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t => if t.kind == .rbrace then pure #[] else parseFieldInits #[]

  partial def parseFieldInits (acc : Array FieldInit) : P (Array FieldInit) := do
    let f ← parseFieldInit
    let acc := acc.push f
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
      if t.kind == .comma then do
        advance
        match ← peek? with
        | none => failEnd "'}'"
        | some t2 => if t2.kind == .rbrace then pure acc else parseFieldInits acc
      else pure acc

  partial def parseFieldInit : P FieldInit := do
    let dot ← expectTok .dot "'.'"
    let (name, nsp) ← expectIdent
    let _ ← expectTok .eq "'='"
    let v ← parseExpr
    pure (.mk name nsp v (Span.of dot.start v.span.stop))

  /-- Parse one statement. -/
  partial def parseStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "statement"
    | some t =>
      match t.kind with
      | .kwConst => parseLet true
      | .kwVar => parseLet false
      | .kwIf => parseIfStmt
      | .kwWhile => parseWhileStmt
      | .kwReturn => parseReturn
      | .kwInline =>
        if ← isExtended then parseInlineForStmt
        else failWith t.span (.unexpectedToken "statement" t.kind.text)
      | .lbrace => do
          let b ← parseBlock
          pure (.nestedBlock b)
      | .ident n =>
        match forbiddenOf n with
        | some f =>
            if ← isExtended then
              if n = "continue" then parseContinueStmt
              else if n = "break" then parseBreakStmt
              else if n = "switch" then parseSwitchStmt
              else if n = "try" then parseExprOrAssign
              else if n = "for" then parseSliceForStmt
              else if n = "defer" then parseDeferStmt
              else if n = "errdefer" then parseErrdeferStmt
              else failWith t.span (.forbidden f)
            else failWith t.span (.forbidden f)
        | none => parseExprOrAssign
      | _ => parseExprOrAssign

  partial def parseBlock : P Block := do
    let lb ← expectTok .lbrace "'{'"
    let stmts ← parseStmts #[]
    let rb ← expectTok .rbrace "'}'"
    pure (.mk stmts (Span.of lb.start rb.stop))

  partial def parseStmts (acc : Array Stmt) : P (Array Stmt) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t => if t.kind == .rbrace then pure acc else parseStmts (acc.push (← parseStmt))

  partial def parseLet (isConst : Bool) : P Stmt := do
    let kw ← if isConst then expectTok .kwConst "const" else expectTok .kwVar "var"
    let (name, _) ← expectIdent
    let ty? ← parseOptTyAnn
    let _ ← expectTok .eq "'='"
    let init ← parseExpr
    let semi ← expectTok .semi "';'"
    let span := Span.of kw.start semi.stop
    if isConst then pure (.letConst span name ty? init)
    else pure (.letVar span name ty? init)

  /-- Parse `if (c) Branch (else Branch)?` as a statement, and in extension
  mode `if (c) |name| Branch (else Branch)?` with an optional capture. -/
  partial def parseIfStmt : P Stmt := do
    let kw ← expectTok .kwIf "if"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let capture? : Option String ← do
      if ← isExtended then
        match ← peek? with
        | some t =>
          if t.kind == .pipe then do
            advance
            let (name, _) ← expectIdent
            let _ ← expectTok .pipe "'|'"
            pure (some name)
          else pure none
        | none => pure none
      else pure none
    match capture? with
    | some name => do
        let thenB ← parseBranch
        match ← peek? with
        | none =>
            pure (.ifOptThen (Span.of kw.start thenB.span.stop) cond name thenB none)
        | some t =>
          if t.kind == .kwElse then do
            advance
            let elseB ← parseBranch
            pure (.ifOptThen (Span.of kw.start elseB.span.stop) cond name thenB
              (some elseB))
          else
            pure (.ifOptThen (Span.of kw.start thenB.span.stop) cond name thenB none)
    | none =>
      let thenB ← parseBranch
      match ← peek? with
      | none => pure (.ifThen (Span.of kw.start thenB.span.stop) cond thenB none)
      | some t =>
        if t.kind == .kwElse then do
          advance
          let elseB ← parseBranch
          pure (.ifThen (Span.of kw.start elseB.span.stop) cond thenB (some elseB))
        else pure (.ifThen (Span.of kw.start thenB.span.stop) cond thenB none)

  /-- Parse `defer Statement` in extension mode. -/
  partial def parseDeferStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "defer"
    | some t =>
      match t.kind with
      | .ident "defer" => do
          advance
          let body ← parseStmt
          pure (.deferStmt (Span.of t.span.start body.span.stop) body)
      | k => failWith t.span (.unexpectedToken "defer" k.text)

  /-- Parse `errdefer Statement` in extension mode. -/
  partial def parseErrdeferStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "errdefer"
    | some t =>
      match t.kind with
      | .ident "errdefer" => do
          advance
          let body ← parseStmt
          pure (.errdeferStmt (Span.of t.span.start body.span.stop) body)
      | k => failWith t.span (.unexpectedToken "errdefer" k.text)

  /-- Parse `inline for (lo..hi) |elem| Branch` in extension mode. -/
  partial def parseInlineForStmt : P Stmt := do
    let kw ← expectTok .kwInline "inline"
    match ← peek? with
    | none => failEnd "for"
    | some ft =>
        match ft.kind with
        | .ident "for" => do
            advance
            let _ ← expectTok .lparen "'('"
            let lo ← parseExpr
            let _ ← expectTok .dotDot "'..'"
            let hi ← parseExpr
            let _ ← expectTok .rparen "')'"
            let _ ← expectTok .pipe "'|'"
            let (elem, _) ← expectIdent
            let _ ← expectTok .pipe "'|'"
            let body ← parseBranch
            pure (.inlineFor (Span.of kw.start body.span.stop) lo hi elem body)
        | k => failWith ft.span (.unexpectedToken "for" k.text)

  /-- Parse `for (iter) |elem| Branch` in extension mode. -/
  partial def parseSliceForStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "for"
    | some ft =>
        match ft.kind with
        | .ident "for" => do
            advance
            let _ ← expectTok .lparen "'('"
            let iter ← parseExpr
            let _ ← expectTok .rparen "')'"
            let _ ← expectTok .pipe "'|'"
            let (elem, _) ← expectIdent
            let _ ← expectTok .pipe "'|'"
            let body ← parseBranch
            pure (.sliceFor (Span.of ft.span.start body.span.stop) iter elem body)
        | k => failWith ft.span (.unexpectedToken "for" k.text)

  /-- Parse `while (c) (: (lvalue += e))? Branch`, as the kernel writes it at
  `walk.zig:271`. -/
  partial def parseWhileStmt : P Stmt := do
    let kw ← expectTok .kwWhile "while"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let cont ← match ← peek? with
      | some t =>
        if t.kind == .colon then do
          advance
          let _ ← expectTok .lparen "'('"
          let lvE ← parseExpr
          let lhs ← exprToLValue lvE
          let _ ← expectTok .plusEq "'+='"
          let v ← parseExpr
          let _ ← expectTok .rparen "')'"
          pure (some (Stmt.assign (Span.of lvE.span.start v.span.stop) lhs .addEq v))
        else pure none
      | none => pure none
    let body ← parseBranch
    pure (.whileLoop (Span.of kw.start body.span.stop) cond body cont)

  partial def parseReturn : P Stmt := do
    let kw ← expectTok .kwReturn "return"
    match ← peek? with
    | none => failEnd "';'"
    | some t =>
      if t.kind == .semi then do
        let semi ← expectTok .semi "';'"
        pure (.ret (Span.of kw.start semi.stop) none)
      else do
        let v ← parseExpr
        let semi ← expectTok .semi "';'"
        pure (.ret (Span.of kw.start semi.stop) (some v))

  /-- Parse a `continue;` statement in extension mode. -/
  partial def parseContinueStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "continue"
    | some t =>
        match t.kind with
        | .ident "continue" => do
            advance
            let semi ← expectTok .semi "';'"
            pure (.continueStmt (Span.of t.span.start semi.stop))
        | k => failWith t.span (.unexpectedToken "continue" k.text)

  /-- Parse a `break;` statement in extension mode. -/
  partial def parseBreakStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "break"
    | some t =>
        match t.kind with
        | .ident "break" => do
            advance
            let semi ← expectTok .semi "';'"
            pure (.breakStmt (Span.of t.span.start semi.stop))
        | k => failWith t.span (.unexpectedToken "break" k.text)

  /-- Parse one non-block switch-statement arm body, without a trailing
  semicolon: `return [expr]`, `continue`, an assignment, or an expression. -/
  partial def parseSwitchStmtArmStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "switch arm statement"
    | some t =>
        match t.kind with
        | .kwReturn => do
            let kw ← expectTok .kwReturn "return"
            match ← peek? with
            | none => pure (.ret kw none)
            | some t2 =>
                if t2.kind == .comma || t2.kind == .rbrace then
                  pure (.ret kw none)
                else do
                  let v ← parseExpr
                  pure (.ret (Span.of kw.start v.span.stop) (some v))
        | .ident "continue" => do
            advance
            pure (.continueStmt t.span)
        | _ => do
            let e ← parseExpr
            match ← peek? with
            | none => pure (.exprStmt e.span e)
            | some t2 =>
                match t2.kind with
                | .eq => do
                    advance
                    let lhs ← exprToLValue e
                    let v ← parseExpr
                    pure (.assign (Span.of e.span.start v.span.stop) lhs .eq v)
                | .plusEq => do
                    advance
                    let lhs ← exprToLValue e
                    let v ← parseExpr
                    pure (.assign (Span.of e.span.start v.span.stop) lhs .addEq v)
                | .minusEq => do
                    advance
                    let lhs ← exprToLValue e
                    let v ← parseExpr
                    pure (.assign (Span.of e.span.start v.span.stop) lhs .subEq v)
                | .pipeEq => do
                    advance
                    let lhs ← exprToLValue e
                    let v ← parseExpr
                    pure (.assign (Span.of e.span.start v.span.stop) lhs .orEq v)
                | .ampEq => do
                    advance
                    let lhs ← exprToLValue e
                    let v ← parseExpr
                    pure (.assign (Span.of e.span.start v.span.stop) lhs .andEq v)
                | _ => pure (.exprStmt e.span e)

  /-- Parse a switch-statement arm body: a block or one semicolon-free
  statement. -/
  partial def parseSwitchStmtArmBranch : P Branch := do
    match ← peek? with
    | none => failEnd "switch arm body"
    | some t =>
        if t.kind == .lbrace then do
          let b ← parseBlock
          pure (.block b)
        else do
          let s ← parseSwitchStmtArmStmt
          pure (.stmt s)

  /-- Parse the arm list of an extended switch statement; `else` supplies the
  default. Trailing commas are accepted. -/
  partial def parseSwitchStmtArms (acc : Array SwitchStmtArm) :
      P (Array SwitchStmtArm × Option Branch) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
        if t.kind == .rbrace then pure (acc, none)
        else if t.kind == .kwElse then do
          advance
          let _ ← expectTok .arrow "'=>'"
          let body ← parseSwitchStmtArmBranch
          match ← peek? with
          | some t2 => if t2.kind == .comma then advance else pure ()
          | none => pure ()
          pure (acc, some body)
        else do
          let pat ← parseSwitchPat
          let _ ← expectTok .arrow "'=>'"
          let body ← parseSwitchStmtArmBranch
          let arm := SwitchStmtArm.mk pat body
            (Span.of (SwitchPat.span pat).start (Branch.span body).stop)
          let acc := acc.push arm
          match ← peek? with
          | none => failEnd "'}'"
          | some t2 =>
              if t2.kind == .comma then do
                advance
                parseSwitchStmtArms acc
              else pure (acc, none)

  /-- Parse `switch (scrut) { pat => branch, …, else => branch, }` as a
  statement. -/
  partial def parseSwitchStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "switch statement"
    | some sw =>
        advance
        let _ ← expectTok .lparen "'('"
        let scrut ← parseExpr
        let _ ← expectTok .rparen "')'"
        let _ ← expectTok .lbrace "'{'"
        let (arms, dflt?) ← parseSwitchStmtArms #[]
        let rb ← expectTok .rbrace "'}'"
        pure (.switchStmt (Span.of sw.span.start rb.stop) scrut arms dflt?)

  /-- Parse an assignment target or an expression statement. -/
  partial def parseExprOrAssign : P Stmt := do
    match ← peek? with
    | none => failEnd "statement"
    | some t =>
      match t.kind with
      | .ident "_" => do
          advance
          let _ ← expectTok .eq "'='"
          let v ← parseExpr
          let semi ← expectTok .semi "';'"
          pure (.discard (Span.of t.span.start semi.stop) v)
      | _ => do
          let e ← parseExpr
          match ← peek? with
          | none => failEnd "';'"
          | some t2 =>
            match t2.kind with
            | .eq => do
                advance
                let lhs ← exprToLValue e
                let v ← parseExpr
                let semi ← expectTok .semi "';'"
                pure (.assign (Span.of e.span.start semi.stop) lhs .eq v)
            | .plusEq => do
                advance
                let lhs ← exprToLValue e
                let v ← parseExpr
                let semi ← expectTok .semi "';'"
                pure (.assign (Span.of e.span.start semi.stop) lhs .addEq v)
            | .minusEq => do
                if ← isExtended then do
                  advance
                  let lhs ← exprToLValue e
                  let v ← parseExpr
                  let semi ← expectTok .semi "';'"
                  pure (.assign (Span.of e.span.start semi.stop) lhs .subEq v)
                else failWith t2.span (.unexpectedToken "';'" t2.kind.text)
            | .pipeEq => do
                if ← isExtended then do
                  advance
                  let lhs ← exprToLValue e
                  let v ← parseExpr
                  let semi ← expectTok .semi "';'"
                  pure (.assign (Span.of e.span.start semi.stop) lhs .orEq v)
                else failWith t2.span (.unexpectedToken "';'" t2.kind.text)
            | .ampEq => do
                if ← isExtended then do
                  advance
                  let lhs ← exprToLValue e
                  let v ← parseExpr
                  let semi ← expectTok .semi "';'"
                  pure (.assign (Span.of e.span.start semi.stop) lhs .andEq v)
                else failWith t2.span (.unexpectedToken "';'" t2.kind.text)
            | _ => do
                let semi ← expectTok .semi "';'"
                pure (.exprStmt (Span.of e.span.start semi.stop) e)

  /-- A branch body: a block when `{` follows, otherwise one statement. -/
  partial def parseBranch : P Branch := do
    match ← peek? with
    | none => failEnd "branch"
    | some t =>
      if t.kind == .lbrace then do
        let b ← parseBlock
        pure (.block b)
      else do
        let s ← parseStmt
        pure (.stmt s)

  /-- Parse a function declaration. A `;` body is admitted only for `extern`. -/
  partial def parseFnDecl (isPub isInline isExtern : Bool) : P FnDecl := do
    let fnTok ← expectTok .kwFn "fn"
    let (name, _) ← expectIdent
    let _ ← expectTok .lparen "'('"
    let params ← parseParams
    let _ ← expectTok .rparen "')'"
    let callconv ← parseCallconvOpt
    let retTy ← parseTy
    match ← peek? with
    | none => failEnd "'{'"
    | some t =>
      if t.kind == .lbrace then do
        let b ← parseBlock
        pure (.mk name params retTy (some b) isPub isInline isExtern callconv
          (Span.of fnTok.start b.span.stop))
      else if t.kind == .semi && isExtern then do
        let semi ← expectTok .semi "';'"
        pure (.mk name params retTy none isPub isInline isExtern callconv
          (Span.of fnTok.start semi.stop))
      else failWith t.span (.unexpectedToken "'{'" t.kind.text)

  /-- Parse `inline` then a function declaration. -/
  partial def parseInlineFn (isPub : Bool) : P FnDecl := do
    let _ ← expectTok .kwInline "inline"
    match ← peek? with
    | none => failEnd "fn"
    | some t =>
      if t.kind == .kwFn then parseFnDecl isPub true false
      else failWith t.span (.unexpectedToken "fn" t.kind.text)

  partial def parseParams : P (Array Param) := do
    match ← peek? with
    | none => failEnd "')'"
    | some t => if t.kind == .rparen then pure #[] else parseParamsMore #[]

  partial def parseParamsMore (acc : Array Param) : P (Array Param) := do
    let p ← parseParam
    let acc := acc.push p
    match ← peek? with
    | none => failEnd "')'"
    | some t =>
      if t.kind == .comma then do
        advance
        match ← peek? with
        | none => failEnd "')'"
        | some t2 => if t2.kind == .rparen then pure acc else parseParamsMore acc
      else pure acc

  partial def parseParam : P Param := do
    match ← peek? with
    | none => failEnd "parameter"
    | some t =>
      if t.kind == .kwComptime then do
        advance
        let (name, _) ← expectIdent
        let _ ← expectTok .colon "':'"
        let ty ← parseTy
        pure (.mk name ty (Span.of t.span.start ty.span.stop) true)
      else do
        let (name, nsp) ← expectIdent
        let _ ← expectTok .colon "':'"
        let ty ← parseTy
        pure (.mk name ty (Span.of nsp.start ty.span.stop) false)

  /-- Parse a `struct { … }` body's items until its closing brace. -/
  partial def parseStructItems : P (Array StructItem) := parseStructItemsAux #[]

  partial def parseStructItemsAux (acc : Array StructItem) : P (Array StructItem) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
      match t.kind with
      | .rbrace => pure acc
      | .kwFn => do
          let f ← parseFnDecl false false false
          parseStructItemsAux (acc.push (.fnDecl f))
      | .kwPub => do
          advance
          let f ← parseStructFn true
          parseStructItemsAux (acc.push (.fnDecl f))
      | .kwInline => do
          let f ← parseInlineFn false
          parseStructItemsAux (acc.push (.fnDecl f))
      | .ident n =>
        match forbiddenOf n with
        | some f => failWith t.span (.forbidden f)
        | none => do
            let fd ← parseFieldDecl
            let _ ← expectTok .comma "','"
            parseStructItemsAux (acc.push (.field fd))
      | k => failWith t.span (.unexpectedToken "struct item" k.text)

  /-- Parse `inline? fn` after a `pub` in a struct body. -/
  partial def parseStructFn (isPub : Bool) : P FnDecl := do
    match ← peek? with
    | none => failEnd "fn"
    | some t =>
      if t.kind == .kwInline then parseInlineFn isPub
      else if t.kind == .kwFn then parseFnDecl isPub false false
      else failWith t.span (.unexpectedToken "fn" t.kind.text)

  partial def parseFieldDecl : P FieldDecl := do
    let (name, nsp) ← expectIdent
    let _ ← expectTok .colon "':'"
    let ty ← parseTy
    match ← peek? with
    | none => pure (.mk name nsp ty none (Span.of nsp.start ty.span.stop))
    | some t =>
      if t.kind == .eq then do
        advance
        let e ← parseExpr
        pure (.mk name nsp ty (some e) (Span.of nsp.start e.span.stop))
      else pure (.mk name nsp ty none (Span.of nsp.start ty.span.stop))

  /-- Parse a top-level declaration. -/
  partial def parseItem : P Item := do
    match ← peek? with
    | none => failEnd "item"
    | some t =>
      match t.kind with
      | .kwPub => do
          advance
          match ← peek? with
          | none => failEnd "const, var, or fn"
          | some t2 =>
            match t2.kind with
            | .kwConst => parseConstItem true t.span
            | .kwVar => parseVarItem true t.span
            | .kwFn => do
                let f ← parseFnDecl true false false
                pure (.fnItem f)
            | .kwInline => do
                let f ← parseInlineFn true
                pure (.fnItem f)
            | .ident n =>
              match forbiddenOf n with
              | some f => failWith t2.span (.forbidden f)
              | none =>
                  failWith t2.span (.unexpectedToken "const, var, inline, or fn" t2.kind.text)
            | k =>
                failWith t2.span (.unexpectedToken "const, var, inline, or fn" k.text)
      | .kwConst => parseConstItem false t.span
      | .kwVar => parseVarItem false t.span
      | .kwFn => do
          let f ← parseFnDecl false false false
          pure (.fnItem f)
      | .kwInline => do
          let f ← parseInlineFn false
          pure (.fnItem f)
      | .kwExtern => do
          let _ ← expectTok .kwExtern "extern"
          match ← peek? with
          | none => failEnd "fn"
          | some t2 =>
            if t2.kind == .kwFn then do
              let f ← parseFnDecl false false true
              pure (.fnItem f)
            else
              match t2.kind with
              | .kwStruct => failWith t2.span (.unsupportedForm "extern struct at item scope")
              | .ident n =>
                match forbiddenOf n with
                | some f => failWith t2.span (.forbidden f)
                | none => failWith t2.span (.unexpectedToken "fn" t2.kind.text)
              | k => failWith t2.span (.unexpectedToken "fn" k.text)
      | .kwComptime => do
          let kw ← expectTok .kwComptime "comptime"
          let b ← parseBlock
          pure (.comptimeBlock (Span.of kw.start b.span.stop) b)
      | .ident n =>
        match forbiddenOf n with
        | some f => failWith t.span (.forbidden f)
        | none => failWith t.span (.unsupportedForm "top-level declaration")
      | k => failWith t.span (.unexpectedToken "item" k.text)

  /-- Parse the comma-separated names of an inline `error{…}` set after its
  opening brace, returning the names and the closing brace span. -/
  partial def parseErrorSetNames (acc : Array String) : P (Array String × Span) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some u =>
        if u.kind == .rbrace then do
          advance
          pure (acc, u.span)
        else do
          let (nm, _) ← expectIdent
          let acc := acc.push nm
          match ← peek? with
          | none => failEnd "'}'"
          | some v =>
              if v.kind == .comma then do
                advance
                parseErrorSetNames acc
              else if v.kind == .rbrace then do
                advance
                pure (acc, v.span)
              else
                failWith v.span (.unexpectedToken "',' or '}'" v.kind.text)

  /-- Parse one part of an extended error-set declaration: a named alias or an
  inline `error{Name, …}` set. -/
  partial def parseErrorSetPart : P ErrorSetPart := do
    match ← peek? with
    | none => failEnd "error set"
    | some t =>
        match t.kind with
        | .ident n =>
            match forbiddenOf n with
            | some f => failWith t.span (.forbidden f)
            | none => do
                advance
                if n = "error" then
                  match ← peek? with
                  | some lb =>
                      if lb.kind == .lbrace then do
                        advance
                        let (names, stop) ← parseErrorSetNames #[]
                        pure (.inline (Span.of t.span.start stop.stop) names)
                      else pure (.alias t.span n)
                  | none => pure (.alias t.span n)
                else pure (.alias t.span n)
        | k => failWith t.span (.unexpectedToken "error set part" k.text)

  /-- Whether the upcoming tokens start an error-set declaration body: an
  inline `error{…}` or `Name || …`. -/
  partial def looksLikeErrorSet : P Bool := do
    match ← peek? with
    | none => pure false
    | some t =>
        match t.kind with
        | .ident "error" =>
            match ← peekAt? 1 with
            | some t2 => pure (t2.kind == .lbrace)
            | none => pure false
        | .ident n =>
            match forbiddenOf n with
            | some _ => pure false
            | none =>
                match ← peekAt? 1, ← peekAt? 2 with
                | some t2, some t3 => pure (t2.kind == .pipe && t3.kind == .pipe)
                | _, _ => pure false
        | _ => pure false

  /-- Parse the `||`-separated continuation of an error-set declaration. -/
  partial def parseErrorSetParts (acc : Array ErrorSetPart) : P (Array ErrorSetPart) := do
    match ← peek? with
    | none => pure acc
    | some t =>
        if t.kind == .pipe then
          match ← peekAt? 1 with
          | some t2 =>
              if t2.kind == .pipe then do
                advance
                advance
                let part ← parseErrorSetPart
                parseErrorSetParts (acc.push part)
              else failWith t.span (.unexpectedToken "'||'" t.kind.text)
          | none => failEnd "'||'"
        else pure acc

  partial def parseConstItem (isPub : Bool) (pubTok : Span) : P Item := do
    let kw ← expectTok .kwConst "const"
    let (name, _) ← expectIdent
    let ty? ← parseOptTyAnn
    let _ ← expectTok .eq "'='"
    let isES ← if ← isExtended then
        if ty?.isNone then looksLikeErrorSet else pure false
      else pure false
    if isES then do
      let first ← parseErrorSetPart
      let parts ← parseErrorSetParts #[first]
      let semi ← expectTok .semi "';'"
      let start := if isPub then pubTok.start else kw.start
      pure (.errorSetDecl (Span.of start semi.stop) isPub name parts)
    else do
      let init ← parseExpr
      let semi ← expectTok .semi "';'"
      let start := if isPub then pubTok.start else kw.start
      pure (.constDecl (Span.of start semi.stop) isPub name ty? init)

  partial def parseVarItem (isPub : Bool) (pubTok : Span) : P Item := do
    let kw ← expectTok .kwVar "var"
    let (name, _) ← expectIdent
    let ty? ← parseOptTyAnn
    let _ ← expectTok .eq "'='"
    let init ← parseExpr
    let semi ← expectTok .semi "';'"
    let start := if isPub then pubTok.start else kw.start
    pure (.varDecl (Span.of start semi.stop) isPub name ty? init)

  partial def parseItems (acc : Array Item) : P (Array Item) := do
    match ← peek? with
    | none => pure acc
    | some _ => parseItems (acc.push (← parseItem))

  /-- Parse the whole input as a sequence of top-level items. -/
  partial def parseModule : P Module := do
    let items ← parseItems #[]
    let s ← get
    pure { items := items, span := Span.of 0 s.srcStop }

end

end Parser

/-- Parse with the measured fragment (§`extended := false`) or the extension
grammar (§`extended := true`). -/
private def parseWith (extended : Bool) (src : String) :
    Except SyntaxError Module :=
  let lexed := if extended then Lexer.lexExt src else Lexer.lex src
  match lexed with
  | .error e => .error e
  | .ok toks =>
    let st : PState :=
      { toks := toks, pos := 0, srcStop := Lexer.byteLength src, extended := extended }
    match Parser.parseModule.run st with
    | .error e => .error e
    | .ok (m, _) => .ok m

/-- Parse a Zig source text into a span-carrying surface AST. -/
def parse (src : String) : Except SyntaxError Module :=
  parseWith false src

/-- Parse a Zig source text with the opt-in extension grammar (switch
expressions and statements with `...` ranges, `return` in expression position,
`continue`, `break`, `defer`, optional `if` capture `if (c) |x| branch`,
`for (iter) |elem| branch` slice-for loops, optional and error-union types,
`orelse`, local `-=`/`|=`, and `@reduce(.Or, …)`). Strict `parse` is unchanged. -/
def parseExt (src : String) : Except SyntaxError Module :=
  parseWith true src

end Zjson.JsonSurface.Syntax
