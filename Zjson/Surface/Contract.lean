/-
Behavior scenarios for the admitted Zig surface parser.

Each scenario drives the public entry point `parse : String → Except
ParseError Module` with a source string and asserts the whole resulting value
at build time. Source strings are defined here so the scenarios do not depend
on the implementation's fixtures, and every rejection span is derived from the
fixture's own bytes rather than retyped.
-/

import Zjson.Surface.Parser

namespace Zjson.Surface

/-! ## Scenario sources -/

/-- The handoff §5 demo kernel, byte-identical to the implementation fixture. -/
def demoKernel : String :=
  "fn packNonzero(src: []const u8, dst: []u8) usize {\n" ++
  "    var i: usize = 0;\n" ++
  "    var k: usize = 0;\n" ++
  "    while (i < src.len) {\n" ++
  "        const b = src[i];\n" ++
  "        if (b != 0) {\n" ++
  "            dst[k] = b;\n" ++
  "            k = k + 1;\n" ++
  "        }\n" ++
  "        i = i + 1;\n" ++
  "    }\n" ++
  "    return k;\n" ++
  "}"

/-- A `for` statement, outside the admitted grammar. -/
def forSource : String := "fn f(x: u64) u64 { for (i) { } return 0; }"

/-- An unadmitted builtin whose argument contains a string literal. -/
def importSource : String := "fn f() u64 { return @import(\"x\"); }"

/-- An admitted composition: `.len` applied to a subsliced view. -/
def subsliceLenSource : String := "fn f(x: []u8) usize { return x[0..1].len; }"

/-! ## Observation helpers -/

/-- The parsed module of a source, or `none` when it is rejected. -/
def okModule? (src : String) : Option Module :=
  match parse src with
  | .ok m => some m
  | .error _ => none

/-- The rejection of a source, or `none` when it parses. -/
def errOf? (src : String) : Option ParseError :=
  match parse src with
  | .ok _ => none
  | .error e => some e

/-- Character index of the first occurrence of `needle` in `hay`, scanning
from `off`. Every fixture source is ASCII, so a character index is a byte
offset. -/
def findList? (hay needle : List Char) (off : Nat) : Option Nat :=
  match hay with
  | [] => if needle.isEmpty then some off else none
  | _ :: rest =>
    if hay.take needle.length == needle then some off
    else findList? rest needle (off + 1)

/-- Character index of the first occurrence of `needle` in `src`. -/
def findToken? (src needle : String) : Option Nat :=
  findList? src.toList needle.toList 0

/-! ## The demo kernel parses to the specified AST -/

/-- The expected surface AST of `demoKernel`, with every span exact. -/
def expectedDemoModule : Module :=
  { funcs := #[
      { name := "packNonzero",
        params := #[
          { name := "src",
            ty := Ty.slice (Span.of 20 30) true (Ty.u8 (Span.of 28 30)),
            span := Span.of 15 30 },
          { name := "dst",
            ty := Ty.slice (Span.of 37 41) false (Ty.u8 (Span.of 39 41)),
            span := Span.of 32 41 } ],
        retTy := Ty.usize (Span.of 43 48),
        body := Block.mk #[
          Stmt.letVar (Span.of 55 72) "i" (some (Ty.usize (Span.of 62 67)))
            (Expr.intLit (Span.of 70 71) 0),
          Stmt.letVar (Span.of 77 94) "k" (some (Ty.usize (Span.of 84 89)))
            (Expr.intLit (Span.of 92 93) 0),
          Stmt.whileLoop (Span.of 99 250)
            (Expr.bin (Span.of 106 117) BinOp.lt (Expr.var (Span.of 106 107) "i")
              (Expr.len (Span.of 110 117) (Expr.var (Span.of 110 113) "src")))
            (Block.mk #[
              Stmt.letConst (Span.of 129 146) "b" none
                (Expr.index (Span.of 139 145) (Expr.var (Span.of 139 142) "src")
                  (Expr.var (Span.of 143 144) "i")),
              Stmt.ifThen (Span.of 155 225)
                (Expr.bin (Span.of 159 165) BinOp.ne (Expr.var (Span.of 159 160) "b")
                  (Expr.intLit (Span.of 164 165) 0))
                (Block.mk #[
                  Stmt.assign (Span.of 181 192)
                    (LValue.byteStore (Span.of 181 187)
                      (Expr.var (Span.of 181 184) "dst") (Expr.var (Span.of 185 186) "k"))
                    (Expr.var (Span.of 190 191) "b"),
                  Stmt.assign (Span.of 205 215) (LValue.local (Span.of 205 206) "k")
                    (Expr.bin (Span.of 209 214) BinOp.add (Expr.var (Span.of 209 210) "k")
                      (Expr.intLit (Span.of 213 214) 1)) ] (Span.of 167 225))
                none,
              Stmt.assign (Span.of 234 244) (LValue.local (Span.of 234 235) "i")
                (Expr.bin (Span.of 238 243) BinOp.add (Expr.var (Span.of 238 239) "i")
                  (Expr.intLit (Span.of 242 243) 1)) ] (Span.of 119 250)),
          Stmt.ret (Span.of 255 264) (Expr.var (Span.of 262 263) "k") ] (Span.of 49 266),
        span := Span.of 0 266 } ],
    span := Span.of 0 266 }

/-- The parsed demo kernel. -/
def demoParsed? : Option Module := okModule? demoKernel

#guard demoParsed? == some expectedDemoModule

/-! ## An unadmitted `for` statement is rejected at its own span -/

/-- The expected rejection of `forSource`, its span located in the source. -/
def expectedForError? : Option ParseError :=
  (findToken? forSource "for").map fun o =>
    { span := Span.of o (o + "for".length),
      kind := ParseErrorKind.unsupportedKeyword "for" }

/-- The observed rejection of `forSource`. -/
def forRejected? : Option ParseError := errOf? forSource

#guard forRejected? == expectedForError?

/-! ## An unadmitted builtin `@import` is rejected before its literal is read -/

/-- The expected rejection of `importSource`, its span located in the source. -/
def expectedImportError? : Option ParseError :=
  (findToken? importSource "@import").map fun o =>
    { span := Span.of o (o + "@import".length),
      kind := ParseErrorKind.unsupportedBuiltin "@import" }

/-- The observed rejection of `importSource`. -/
def importRejected? : Option ParseError := errOf? importSource

#guard importRejected? == expectedImportError?

/-! ## An admitted-expression boundary: `.len` on a subsliced view -/

/-- The expected surface AST of `subsliceLenSource`, with every span exact. -/
def expectedSubsliceLenModule : Module :=
  { funcs := #[
      { name := "f",
        params := #[
          { name := "x",
            ty := Ty.slice (Span.of 8 12) false (Ty.u8 (Span.of 10 12)),
            span := Span.of 5 12 } ],
        retTy := Ty.usize (Span.of 14 19),
        body := Block.mk #[
          Stmt.ret (Span.of 22 41)
            (Expr.len (Span.of 29 40)
              (Expr.subslice (Span.of 29 36) (Expr.var (Span.of 29 30) "x")
                (Expr.intLit (Span.of 31 32) 0) (Expr.intLit (Span.of 34 35) 1))) ]
          (Span.of 20 43),
        span := Span.of 0 43 } ],
    span := Span.of 0 43 }

/-- The parsed subsliced-length source. -/
def subsliceLenParsed? : Option Module := okModule? subsliceLenSource

#guard subsliceLenParsed? == some expectedSubsliceLenModule

/-! ## A reserved-word spelling is rejected at every identifier position -/

/-- A reserved type-name spelling in a binding name position. -/
def reservedBindingSource : String :=
  "fn f() u8 { const u64: u8 = 0; return 0; }"

/-- A reserved `f`-digit shape in a binding name position. -/
def reservedShapeBindingSource : String :=
  "fn f() u8 { const f99: u8 = 0; return 0; }"

/-- A reserved type-name spelling in a parameter name position. -/
def reservedParamSource : String := "fn f(u64: u8) u8 { return 0; }"

/-- A reserved type-name spelling in a function name position. -/
def reservedFuncNameSource : String := "fn u64() u8 { return 0; }"

/-- A reserved type-name spelling at an expression start. -/
def reservedExprSource : String := "fn f() u8 { return u64; }"

/-- The expected rejection of a reserved spelling at the first occurrence of
`word` in `src`, its span derived from the source's own bytes. -/
def expectedReservedError? (src word : String) : Option ParseError :=
  (findToken? src word).map fun o =>
    { span := Span.of o (o + word.length),
      kind := ParseErrorKind.unsupportedKeyword word }

/-- The expected rejection of a reserved binding name. -/
def expectedReservedBindingError? : Option ParseError :=
  expectedReservedError? reservedBindingSource "u64"

/-- The observed rejection of a reserved binding name. -/
def reservedBindingRejected? : Option ParseError := errOf? reservedBindingSource

#guard reservedBindingRejected? == expectedReservedBindingError?

/-- The expected rejection of a reserved `f`-digit shape as a binding name. -/
def expectedReservedShapeBindingError? : Option ParseError :=
  expectedReservedError? reservedShapeBindingSource "f99"

/-- The observed rejection of a reserved `f`-digit shape as a binding name. -/
def reservedShapeBindingRejected? : Option ParseError :=
  errOf? reservedShapeBindingSource

#guard reservedShapeBindingRejected? == expectedReservedShapeBindingError?

/-- The expected rejection of a reserved parameter name. -/
def expectedReservedParamError? : Option ParseError :=
  expectedReservedError? reservedParamSource "u64"

/-- The observed rejection of a reserved parameter name. -/
def reservedParamRejected? : Option ParseError := errOf? reservedParamSource

#guard reservedParamRejected? == expectedReservedParamError?

/-- The expected rejection of a reserved function name. -/
def expectedReservedFuncNameError? : Option ParseError :=
  expectedReservedError? reservedFuncNameSource "u64"

/-- The observed rejection of a reserved function name. -/
def reservedFuncNameRejected? : Option ParseError := errOf? reservedFuncNameSource

#guard reservedFuncNameRejected? == expectedReservedFuncNameError?

/-- The expected rejection of a reserved spelling at an expression start. -/
def expectedReservedExprError? : Option ParseError :=
  expectedReservedError? reservedExprSource "u64"

/-- The observed rejection of a reserved spelling at an expression start. -/
def reservedExprRejected? : Option ParseError := errOf? reservedExprSource

#guard reservedExprRejected? == expectedReservedExprError?

/-- A reserved type-name spelling at a top-level declaration position. -/
def reservedTopLevelSource : String := "u64 x;"

/-- The expected rejection of a reserved spelling at a top-level declaration
position. -/
def expectedReservedTopLevelError? : Option ParseError :=
  expectedReservedError? reservedTopLevelSource "u64"

/-- The observed rejection of a reserved spelling at a top-level declaration
position. -/
def reservedTopLevelRejected? : Option ParseError := errOf? reservedTopLevelSource

#guard reservedTopLevelRejected? == expectedReservedTopLevelError?

/-- A reserved type-name spelling in an assignment-target position. -/
def reservedAssignTargetSource : String := "fn f() u8 { u64 = 1; return 0; }"

/-- The expected rejection of a reserved spelling in an assignment-target
position. -/
def expectedReservedAssignTargetError? : Option ParseError :=
  expectedReservedError? reservedAssignTargetSource "u64"

/-- The observed rejection of a reserved spelling in an assignment-target
position. -/
def reservedAssignTargetRejected? : Option ParseError := errOf? reservedAssignTargetSource

#guard reservedAssignTargetRejected? == expectedReservedAssignTargetError?

/-! ## Names that only resemble a reserved word still parse -/

/-- An admitted function name whose spelling begins with `for`. -/
def admittedFormSource : String := "fn form() u8 { return 0; }"

/-- An admitted binding name whose spelling begins with `for`. -/
def admittedForkSource : String := "fn f() u8 { var fork = 1; return 0; }"

/-- An admitted binding name that is not a reserved spelling. -/
def admittedConstSource : String := "fn f() u8 { const x: u8 = 0; return x; }"

#guard (okModule? admittedFormSource).isSome

#guard (okModule? admittedForkSource).isSome

#guard (okModule? admittedConstSource).isSome

end Zjson.Surface
