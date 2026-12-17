/-
Recursive-descent parser for the admitted Zig surface.

`parse : String → Except ParseError Module` is the entry point. It lexes the
whole input, then walks the token array once with a cursor: deterministic, no
backtracking, first error wins. The parser is untrusted by design — no theorem
depends on it — so its internal recursive functions are `partial`, which keeps
them `#guard`-testable without termination proofs.
-/

import Zjson.Surface.Span
import Zjson.Surface.Error
import Zjson.Surface.Ast
import Zjson.Surface.Lexer

namespace Zjson.Surface

open Lexer (TokenKind Tok)

/-- Parser state: the token array, the cursor, the input's byte length, and
the record-unit state. `nodeMode` is set once a record declaration is entered,
so the node type and expression grammar is used for the rest of the unit. -/
structure PState where
  toks : Array Tok
  pos : Nat
  srcStop : Nat
  nodeMode : Bool := false
  sawRecord : Bool := false
  recordDecl : Option RecordDecl := none

/-- A parser action: state-threading over `Except ParseError`. -/
abbrev P (α : Type) := StateT PState (Except ParseError) α

instance : Nonempty (P α) :=
  ⟨fun _ => .error ⟨Span.of 0 0, .unexpectedEnd ""⟩⟩

namespace Parser

/-- Abort with a rejection reason at the given span. -/
def failWith (span : Span) (kind : ParseErrorKind) : P α := fun _ => throw ⟨span, kind⟩

/-- The current token, rejecting a string or character literal at the position
where the parser reaches it, and rejecting `?` outside a record unit at its
own span (the lexer emits it as a token so a record unit can admit it). -/
def peek? : P (Option Tok) := do
  let s ← get
  match s.toks[s.pos]? with
  | some t =>
    match t.kind with
    | .stringLit _ => failWith t.span (.unsupportedLiteral "string")
    | .charLit _ => failWith t.span (.unsupportedLiteral "char")
    | .question =>
        if s.nodeMode then pure (some t)
        else failWith t.span (.unsupportedOperator "?")
    | _ => pure (some t)
  | none => pure none

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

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

/-- Consume an identifier token, returning its name and span. A word of the
surface's closed reserved set (`Surface.isReservedName`: the specification's
section 3 spellings and the `i`/`u`/`f`-digit shapes) is rejected at its own
span rather than consumed as a name; this is the shared check every identifier
position uses. -/
def expectIdent : P (String × Span) := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .ident n =>
      if isReservedName n then failWith t.span (.unsupportedKeyword n)
      else do
        advance
        pure (n, t.span)
    | k => failWith t.span (.unexpectedToken "identifier" k.text)
  | none => failEnd "identifier"

/-- Consume `=` or report the token found as an invalid assignment target. -/
def expectAssignEq : P Unit := do
  match ← peek? with
  | some t =>
    if t.kind == .eq then advance
    else failWith t.span (.invalidAssignmentTarget t.kind.text)
  | none => failEnd "'='"

/-- Comparison operators, with their source spelling. -/
def cmpOpOf (k : TokenKind) : Option (BinOp × String) :=
  if k == .eqEq then some (.eq, "==")
  else if k == .neq then some (.ne, "!=")
  else if k == .lt then some (.lt, "<")
  else if k == .le then some (.le, "<=")
  else if k == .gt then some (.gt, ">")
  else if k == .ge then some (.ge, ">=")
  else none

/-- Additive operators, with their source spelling. -/
def addOpOf (k : TokenKind) : Option (BinOp × String) :=
  if k == .plus then some (.add, "+")
  else if k == .plusPercent then some (.addWrap, "+%")
  else if k == .minus then some (.sub, "-")
  else none

/-- Operators accepted at an expression's operator position but outside the
admitted set, with their source spelling. -/
def unsupportedOpOf (k : TokenKind) : Option String :=
  if k == .star then some "*"
  else
    match k with
    | .ident n => if n = "and" then some "and" else if n = "or" then some "or" else none
    | _ => none

/-- Whether an optional `const` follows the `[]` of a slice type. -/
partial def parseSliceConst : P Bool := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .kwConst => do
      advance
      pure true
    | _ => pure false
  | none => pure false

/-- Parse an admitted type. In a record unit the set is `bool`, `u32`,
`*Node` and `?*Node`; the scalar grammar keeps its seven spellings. -/
partial def parseTy : P Ty := do
  let nodeMode := (← get).nodeMode
  match ← peek? with
  | none => failEnd "type"
  | some t =>
    if nodeMode then
      match t.kind with
      | .ident n =>
        if n = "bool" then do
          advance
          pure (Ty.bool t.span)
        else if n = "u32" then do
          advance
          pure (Ty.u32 t.span)
        else failWith t.span (.unsupportedType n)
      | .lbracket => failWith t.span (.unsupportedType "slice type")
      | .star => do
        advance
        match ← peek? with
        | none => failEnd "type"
        | some t2 =>
          match t2.kind with
          | .ident n =>
            if n = "Node" then do
              advance
              pure (.nodePtr (Span.of t.span.start t2.span.stop))
            else
              failWith (Span.of t.span.start t2.span.stop) (.unsupportedType "pointer type")
          | _ =>
            failWith (Span.of t.span.start t2.span.stop) (.unsupportedType "pointer type")
      | .question => do
        advance
        match ← peek? with
        | none => failWith t.span (.unsupportedType "optional type")
        | some t2 =>
          match t2.kind with
          | .star => do
            advance
            match ← peek? with
            | none => failWith t.span (.unsupportedType "optional type")
            | some t3 =>
              match t3.kind with
              | .ident n =>
                if n = "Node" then do
                  advance
                  pure (.nodeOptPtr (Span.of t.span.start t3.span.stop))
                else failWith t.span (.unsupportedType "optional type")
              | _ => failWith t.span (.unsupportedType "optional type")
          | _ => failWith t.span (.unsupportedType "optional type")
      | k => failWith t.span (.unsupportedType k.text)
    else
      match t.kind with
      | .ident n =>
        if n = "bool" then do
          advance
          pure (Ty.bool t.span)
        else if n = "u8" then do
          advance
          pure (Ty.u8 t.span)
        else if n = "u32" then do
          advance
          pure (Ty.u32 t.span)
        else if n = "u64" then do
          advance
          pure (Ty.u64 t.span)
        else if n = "usize" then do
          advance
          pure (Ty.usize t.span)
        else failWith t.span (.unsupportedType n)
      | .lbracket => do
        advance
        match ← peek? with
        | none => failEnd "']'"
        | some t2 =>
          match t2.kind with
          | .rbracket => do
            advance
            let isConst ← parseSliceConst
            let elem ← parseTy
            match elem with
            | .u8 _ => pure (.slice (Span.of t.span.start elem.span.stop) isConst elem)
            | _ => failWith elem.span (.unsupportedType "slice element type")
          | .intLit _ => failWith t2.span (.unexpectedToken "']'" t2.kind.text)
          | _ => failWith (Span.of t.span.start t2.span.stop) (.unsupportedType "array type")
      | .star => do
        advance
        let elem ← parseTy
        failWith (Span.of t.span.start elem.span.stop) (.unsupportedType "pointer type")
      | .question => failWith t.span (.unsupportedOperator "?")
      | k => failWith t.span (.unsupportedType k.text)

/-- Parse one parameter, `name: type`. -/
partial def parseParam : P Param := do
  let (name, nsp) ← expectIdent
  let _ ← expectTok .colon "':'"
  let ty ← parseTy
  pure { name := name, ty := ty, span := Span.of nsp.start ty.span.stop }

/-- Accumulated state while scanning lvalue suffixes. -/
structure LvAcc where
  e : Expr
  count : Nat
  lastIndex : Bool

mutual

  /-- Parse one statement. A reserved word at a statement's start — an
  assignment target or the start of an expression statement — is rejected at
  its own span. -/
  partial def parseStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "statement"
    | some t =>
      match t.kind with
      | .kwConst => parseLet true
      | .kwVar => parseLet false
      | .kwIf => parseIf
      | .kwWhile => parseWhile
      | .kwReturn => parseReturn
      | .lbrace => do
        let b ← parseBlock
        pure (.nestedBlock b)
      | .ident n =>
        if isReservedName n then failWith t.span (.unsupportedKeyword n)
        else parseAssign
      | k => failWith t.span (.unexpectedToken "statement" k.text)

  partial def parseBlock : P Block := do
    let lb ← expectTok .lbrace "'{'"
    let stmts ← parseStmts #[]
    let rb ← expectTok .rbrace "'}'"
    pure (.mk stmts (Span.of lb.start rb.stop))

  partial def parseStmts (acc : Array Stmt) : P (Array Stmt) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
      if t.kind == .rbrace then pure acc
      else parseStmts (acc.push (← parseStmt))

  partial def parseLet (isConst : Bool) : P Stmt := do
    let kw ← if isConst then expectTok .kwConst "const" else expectTok .kwVar "var"
    let (name, _) ← expectIdent
    let ty? ← parseOptTy
    let _ ← expectTok .eq "'='"
    let init ← parseExpr
    let semi ← expectTok .semi "';'"
    let span := Span.of kw.start semi.stop
    if isConst then pure (.letConst span name ty? init)
    else pure (.letVar span name ty? init)

  partial def parseOptTy : P (Option Ty) := do
    match ← peek? with
    | some t =>
      match t.kind with
      | .colon => do
        advance
        let ty ← parseTy
        pure (some ty)
      | _ => pure none
    | none => pure none

  partial def parseIf : P Stmt := do
    let ifSpan ← expectTok .kwIf "if"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let thenB ← parseBlock
    match ← peek? with
    | some t =>
      match t.kind with
      | .kwElse => do
        advance
        match ← peek? with
        | none => failEnd "else branch"
        | some t2 =>
          match t2.kind with
          | .kwIf => do
            let nested ← parseIf
            let elseB : Block := .mk #[nested] nested.span
            pure (.ifThen (Span.of ifSpan.start elseB.span.stop) cond thenB (some elseB))
          | _ => do
            let elseB ← parseBlock
            pure (.ifThen (Span.of ifSpan.start elseB.span.stop) cond thenB (some elseB))
      | _ => pure (.ifThen (Span.of ifSpan.start thenB.span.stop) cond thenB none)
    | none => pure (.ifThen (Span.of ifSpan.start thenB.span.stop) cond thenB none)

  partial def parseWhile : P Stmt := do
    let kw ← expectTok .kwWhile "while"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let body ← parseBlock
    pure (.whileLoop (Span.of kw.start body.span.stop) cond body)

  partial def parseReturn : P Stmt := do
    let kw ← expectTok .kwReturn "return"
    let value ← parseExpr
    let semi ← expectTok .semi "';'"
    pure (.ret (Span.of kw.start semi.stop) value)

  partial def parseAssign : P Stmt := do
    let lhs ← parseLValue
    expectAssignEq
    let value ← parseExpr
    let semi ← expectTok .semi "';'"
    pure (.assign (Span.of lhs.span.start semi.stop) lhs value)

  partial def parseLValue : P LValue := do
    let (name, nsp) ← expectIdent
    let nodeMode := (← get).nodeMode
    if nodeMode then
      match ← peek? with
      | some t =>
        if t.kind == .dot then do
          advance
          match ← peek? with
          | none => failEnd "field name"
          | some t2 =>
            match t2.kind with
            | .ident n =>
              if n = "payload" then do
                advance
                pure (.fieldStore (Span.of nsp.start t2.span.stop) (.var nsp name) .payload)
              else if n = "next" then do
                advance
                pure (.fieldStore (Span.of nsp.start t2.span.stop) (.var nsp name) .next)
              else failWith (Span.of t.span.start t2.span.stop) (.unsupportedField n)
            | .question => failWith t2.span (.invalidAssignmentTarget "?")
            | k => failWith (Span.of t.span.start t2.span.stop) (.unsupportedField k.text)
        else
          let acc ← parseLvSuffixes { e := .var nsp name, count := 0, lastIndex := false }
          if acc.count == 0 then
            pure (.local nsp name)
          else if acc.lastIndex then
            match acc.e with
            | .index sp base idx => pure (.byteStore sp base idx)
            | _ => failWith nsp (.invalidAssignmentTarget "assignment target")
          else
            match ← peek? with
            | some t => failWith t.span (.invalidAssignmentTarget t.kind.text)
            | none => failEnd "assignment target"
      | none => pure (.local nsp name)
    else
      let acc ← parseLvSuffixes { e := .var nsp name, count := 0, lastIndex := false }
      if acc.count == 0 then
        pure (.local nsp name)
      else if acc.lastIndex then
        match acc.e with
        | .index sp base idx => pure (.byteStore sp base idx)
        | _ => failWith nsp (.invalidAssignmentTarget "assignment target")
      else
        match ← peek? with
        | some t => failWith t.span (.invalidAssignmentTarget t.kind.text)
        | none => failEnd "assignment target"

  partial def parseLvSuffixes (acc : LvAcc) : P LvAcc := do
    match ← peek? with
    | some t =>
      match t.kind with
      | .lbracket => do
        advance
        let lo ← parseExpr
        match ← peek? with
        | none => failEnd "']'"
        | some t2 =>
          match t2.kind with
          | .dotDot => do
            advance
            let hi ← parseExpr
            let rb ← expectTok .rbracket "']'"
            parseLvSuffixes
              { e := .subslice (Span.of acc.e.span.start rb.stop) acc.e lo hi,
                count := acc.count + 1, lastIndex := false }
          | _ => do
            let rb ← expectTok .rbracket "']'"
            parseLvSuffixes
              { e := .index (Span.of acc.e.span.start rb.stop) acc.e lo,
                count := acc.count + 1, lastIndex := true }
      | _ => pure acc
    | none => pure acc

  partial def parseExpr : P Expr := parseCmp

  partial def parseCmp : P Expr := do
    let lhs ← parseAdd
    match ← peek? with
    | some t =>
      match cmpOpOf t.kind with
      | some (op, _) => do
        advance
        let rhs ← parseAdd
        match ← peek? with
        | some t2 =>
          match cmpOpOf t2.kind with
          | some (_, text2) => failWith t2.span (.chainedComparison text2)
          | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
        | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
      | none => pure lhs
    | none => pure lhs

  partial def parseAdd : P Expr := do
    let lhs ← parsePostfix
    parseAddLoop lhs

  partial def parseAddLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | some t =>
      match addOpOf t.kind with
      | some (op, _) => do
        advance
        let rhs ← parsePostfix
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
      | none =>
        match unsupportedOpOf t.kind with
        | some op => failWith t.span (.unsupportedOperator op)
        | none => pure lhs
    | none => pure lhs

  partial def parsePostfix : P Expr := do
    let p ← parsePrimary
    parsePostfixLoop p

  partial def parsePostfixLoop (e : Expr) : P Expr := do
    let nodeMode := (← get).nodeMode
    match ← peek? with
    | some t =>
      match t.kind with
      | .dot => do
        advance
        match ← peek? with
        | none => failEnd "field name"
        | some t2 =>
          match t2.kind with
          | .ident n =>
            if nodeMode && n = "payload" then do
              advance
              parsePostfixLoop (.field (Span.of e.span.start t2.span.stop) e .payload)
            else if nodeMode && n = "next" then do
              advance
              parsePostfixLoop (.field (Span.of e.span.start t2.span.stop) e .next)
            else if n = "len" then do
              advance
              parsePostfixLoop (.len (Span.of e.span.start t2.span.stop) e)
            else
              failWith (Span.of t.span.start t2.span.stop) (.unsupportedField n)
          | .question => do
            advance
            parsePostfixLoop (.unwrap (Span.of e.span.start t2.span.stop) e)
          | k => failWith (Span.of t.span.start t2.span.stop) (.unsupportedField k.text)
      | .lbracket => do
        advance
        let lo ← parseExpr
        match ← peek? with
        | none => failEnd "']'"
        | some t2 =>
          match t2.kind with
          | .dotDot => do
            advance
            let hi ← parseExpr
            let rb ← expectTok .rbracket "']'"
            parsePostfixLoop (.subslice (Span.of e.span.start rb.stop) e lo hi)
          | _ => do
            let rb ← expectTok .rbracket "']'"
            parsePostfixLoop (.index (Span.of e.span.start rb.stop) e lo)
      | .lparen =>
        failWith (Span.of e.span.start t.span.stop) (.unsupportedForm "function call")
      | _ => pure e
    | none => pure e

  /-- Parse an atomic expression. A reserved word at an expression start is
  rejected at its own span. -/
  partial def parsePrimary : P Expr := do
    match ← peek? with
    | none => failEnd "expression"
    | some t =>
      match t.kind with
      | .intLit v => do
        advance
        pure (.intLit t.span v)
      | .kwTrue => do
        advance
        pure (.boolLit t.span true)
      | .kwFalse => do
        advance
        pure (.boolLit t.span false)
      | .ident n =>
        if n = "null" && (← get).nodeMode then do
          advance
          pure (.nullLit t.span)
        else if isReservedName n then failWith t.span (.unsupportedKeyword n)
        else do
          advance
          pure (Expr.var t.span n)
      | .lparen => do
        advance
        let e ← parseExpr
        let _ ← expectTok .rparen "')'"
        pure e
      | .at => parseBuiltin
      | .minus => failWith t.span (.unsupportedOperator "-")
      | k =>
        match unsupportedOpOf k with
        | some op => failWith t.span (.unsupportedOperator op)
        | none => failWith t.span (.unexpectedToken "expression" k.text)

  partial def parseBuiltin : P Expr := do
    let atTok ← expectTok .at "'@'"
    match ← peek? with
    | none => failEnd "builtin name"
    | some t =>
      match t.kind with
      | .ident n =>
        if n = "as" then do
          advance
          let _ ← expectTok .lparen "'('"
          let ty ← parseTy
          let _ ← expectTok .comma "','"
          let e ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.ascribe (Span.of atTok.start rp.stop) ty e)
        else if n = "intCast" then do
          advance
          let _ ← expectTok .lparen "'('"
          let e ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.intCast (Span.of atTok.start rp.stop) e)
        else
          failWith (Span.of atTok.start t.span.stop) (.unsupportedBuiltin ("@" ++ n))
      | k => failWith t.span (.unexpectedToken "builtin name" k.text)

end

/-- Parse a parameter list's tail, after its first parameter. -/
partial def parseParamsMore (acc : Array Param) : P (Array Param) := do
  let p ← parseParam
  let acc := acc.push p
  match ← peek? with
  | some t =>
    if t.kind == .comma then do
      advance
      parseParamsMore acc
    else pure acc
  | none => failEnd "')'"

/-- Parse a parameter list's interior, after the opening `(`. -/
partial def parseParams : P (Array Param) := do
  match ← peek? with
  | none => failEnd "')'"
  | some t =>
    if t.kind == .rparen then pure #[]
    else parseParamsMore #[]

/-- Parse a function declaration. -/
partial def parseFunc : P Func := do
  let fnSpan ← expectTok .kwFn "fn"
  let (name, _) ← expectIdent
  let _ ← expectTok .lparen "'('"
  let params ← parseParams
  let _ ← expectTok .rparen "')'"
  let retTy ← parseTy
  let body ← parseBlock
  pure { name := name, params := params, retTy := retTy, body := body,
         span := Span.of fnSpan.start body.span.stop }

/-- Whether the cursor is at the four tokens that follow `const` in the
admitted record declaration: an identifier, `=`, `extern`, `struct`. -/
def isRecordStart : P Bool := do
  let s ← get
  match s.toks[s.pos]?, s.toks[s.pos + 1]?, s.toks[s.pos + 2]?,
        s.toks[s.pos + 3]?, s.toks[s.pos + 4]? with
  | some t0, some t1, some t2, some t3, some t4 =>
      pure (t0.kind == .kwConst &&
        match t1.kind, t2.kind, t3.kind, t4.kind with
        | .ident _, .eq, .ident "extern", .ident "struct" => true
        | _, _, _, _ => false)
  | _, _, _, _, _ => pure false

/-- Parse one record field, `name: Type`. -/
partial def parseRecordField : P RecordField := do
  let (name, nsp) ← expectIdent
  let _ ← expectTok .colon "':'"
  let ty ← parseTy
  pure { name := name, nameSpan := nsp, ty := ty, span := Span.of nsp.start ty.span.stop }

/-- Parse the admitted record declaration. The record body switches the
parser into node mode, so its field types and the following function use the
record type set. -/
partial def parseRecordDecl : P RecordDecl := do
  let kw ← expectTok .kwConst "const"
  let (name, nsp) ← expectIdent
  let _ ← expectTok .eq "'='"
  let _ ← expectTok (.ident "extern") "extern"
  let _ ← expectTok (.ident "struct") "struct"
  let _ ← expectTok .lbrace "'{'"
  modify fun s => { s with nodeMode := true }
  let f1 ← parseRecordField
  let _ ← expectTok .comma "','"
  let f2 ← parseRecordField
  match ← peek? with
  | some t =>
    if t.kind == .comma then do
      advance
      match ← peek? with
      | some t2 =>
        match t2.kind with
        | .rbrace => failWith t.span (.unexpectedToken "}" ",")
        | .ident _ => failWith t2.span (.unsupportedForm "record field")
        | k => failWith t2.span (.unexpectedToken "record field" k.text)
      | none => failEnd "'}'"
    else pure ()
  | none => failEnd "'}'"
  let _ ← expectTok .rbrace "'}'"
  let semi ← expectTok .semi "';'"
  pure { name := name, nameSpan := nsp, fields := #[f1, f2],
         span := Span.of kw.start semi.stop }

/-- Parse top-level declarations until the input is exhausted. A function name
is a name position: `parseFunc` consumes it through `expectIdent`, so a
reserved spelling there is rejected at its own span. A reserved word at a
top-level declaration position is likewise rejected at its own span. -/
partial def parseModuleAux (funcs : Array Func) : P (Array Func) := do
  match ← peek? with
  | none => pure funcs
  | some t =>
    match t.kind with
    | .kwFn => parseModuleAux (funcs.push (← parseFunc))
    | .ident n =>
      if isReservedName n then failWith t.span (.unsupportedKeyword n)
      else failWith t.span (.unsupportedForm "top-level declaration")
    | _ => failWith t.span (.unsupportedForm "top-level declaration")

/-- Parse a module: a record unit (the record declaration and exactly one
function) when the input starts with one, otherwise zero or more scalar
functions, whole input consumed. -/
partial def parseModule : P Module := do
  if ← isRecordStart then
    let record ← parseRecordDecl
    modify fun s => { s with sawRecord := true, recordDecl := some record }
    match ← peek? with
    | none => failEnd "fn"
    | some t =>
      match t.kind with
      | .kwFn => do
        let func ← parseFunc
        match ← peek? with
        | none => do
          let s ← get
          pure { funcs := #[], span := Span.of 0 s.srcStop,
                 nodeUnit := some { record := record, func := func } }
        | some t2 => failWith t2.span (.unsupportedForm "top-level declaration")
      | _ => failWith t.span (.unsupportedForm "top-level declaration")
  else do
    let funcs ← parseModuleAux #[]
    let s ← get
    pure { funcs := funcs, span := Span.of 0 s.srcStop }

end Parser

/-- The UTF-8 byte length of a source string. -/
def byteLength (src : String) : Nat :=
  src.toList.foldl (fun n c => n + Lexer.charBytes c) 0

/-- Parse a Zig source text into a span-carrying surface AST. -/
def parse (src : String) : Except ParseError Module :=
  match Lexer.lex src with
  | .error e => .error e
  | .ok toks =>
    let st : PState := { toks := toks, pos := 0, srcStop := byteLength src }
    match Parser.parseModule.run st with
    | .error e => .error e
    | .ok (m, _) => .ok m

end Zjson.Surface
