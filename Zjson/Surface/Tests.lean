/-
Build-time structural checks for the surface parser.

Each `#guard` evaluates a closed expression with the compiler-backed evaluator,
so a false assertion fails this module's build at its own line. `parse` is a
`partial`-backed definition and is never unfolded in the kernel, so no `decide`
or `example` is used over parse results; comparisons use the derived `BEq`
instances.
-/

import Zjson.Surface.Ast
import Zjson.Surface.Parser
import Zjson.Surface.Fixtures

namespace Zjson.Surface

namespace Tests

/-! ## Accessors -/

def parseOk? (src : String) : Option Module :=
  match parse src with
  | .ok m => some m
  | .error _ => none

def funcOf? (src : String) : Option Func :=
  (parseOk? src).bind fun m => m.funcs[0]?

def funcCount (src : String) : Nat :=
  match parseOk? src with
  | some m => m.funcs.size
  | none => 0

def bodyOf? (src : String) : Option Block :=
  (funcOf? src).map fun f => f.body

def stmtsOf? (src : String) : Option (Array Stmt) :=
  (bodyOf? src).map fun b => b.stmts

def retExpr? (src : String) : Option Expr :=
  match stmtsOf? src with
  | some ss =>
    match ss[0]? with
    | some s =>
      match s with
      | .ret _ e => some e
      | _ => none
    | none => none
  | none => none

def paramTy? (src : String) : Option Ty :=
  (funcOf? src).bind fun f =>
    match f.params[0]? with
    | some p => some p.ty
    | none => none

def funcRetTy? (src : String) : Option Ty :=
  (funcOf? src).map fun f => f.retTy

def errOf? (src : String) : Option (ParseErrorKind × Span) :=
  match parse src with
  | .error e => some (e.kind, e.span)
  | .ok _ => none

/-- A statement's constructor tag, for shape assertions. -/
def stmtKind : Stmt → String
  | .letConst _ _ _ _ => "letConst"
  | .letVar _ _ _ _ => "letVar"
  | .assign _ _ _ => "assign"
  | .nestedBlock _ => "nestedBlock"
  | .ifThen _ _ _ _ => "ifThen"
  | .whileLoop _ _ _ => "whileLoop"
  | .ret _ _ => "ret"

def stmtKinds (ss : Array Stmt) : Array String := ss.map stmtKind

/-! ## Demo kernel accessors -/

def demoFunc : Option Func := funcOf? Fixtures.demoKernel

def demoBody : Option Block := bodyOf? Fixtures.demoKernel

def demoStmts : Option (Array Stmt) := stmtsOf? Fixtures.demoKernel

def demoWhileStmt : Option Stmt :=
  demoStmts.bind fun ss => ss[2]?

def demoWhileParts : Option (Expr × Block) :=
  match demoWhileStmt with
  | some s =>
    match s with
    | .whileLoop _ c b => some (c, b)
    | _ => none
  | none => none

def demoWhileBody : Option Block :=
  (demoWhileParts).map fun p => p.2

def demoIfStmt : Option Stmt :=
  match demoWhileBody with
  | some b => b.stmts[1]?
  | none => none

def demoIfParts : Option (Expr × Block × Option Block) :=
  match demoIfStmt with
  | some s =>
    match s with
    | .ifThen _ c t e => some (c, t, e)
    | _ => none
  | none => none

def demoIfBody : Option Block :=
  (demoIfParts).map fun p => p.2.1

def demoIfStmts : Option (Array Stmt) :=
  (demoIfBody).map fun b => b.stmts

/-! ## The demo kernel -/

#guard funcCount Fixtures.demoKernel == 1

#guard (demoFunc.map fun f => f.name) == some "packNonzero"

#guard (demoFunc.map fun f => f.span) == some (Span.of 0 266)

#guard (parseOk? Fixtures.demoKernel).map (fun m => m.span) == some (Span.of 0 266)

#guard (demoBody.map fun b => b.span) == some (Span.of 49 266)

#guard (demoFunc.map fun f => f.retTy) == some (Ty.usize (Span.of 43 48))

#guard (demoFunc.map fun f => f.params.map fun p => (p.name, p.span)) ==
  some #[("src", Span.of 15 30), ("dst", Span.of 32 41)]

#guard (demoFunc.map fun f => f.params.map fun p => p.ty) ==
  some #[Ty.slice (Span.of 20 30) true (Ty.u8 (Span.of 28 30)),
         Ty.slice (Span.of 37 41) false (Ty.u8 (Span.of 39 41))]

#guard (demoBody.map fun b => stmtKinds b.stmts) ==
  some #["letVar", "letVar", "whileLoop", "ret"]

#guard (demoStmts.map fun ss => ss.map Stmt.span) ==
  some #[Span.of 55 72, Span.of 77 94, Span.of 99 250, Span.of 255 264]

#guard (demoWhileParts.map fun p => p.1) ==
  some (Expr.bin (Span.of 106 117) BinOp.lt
          (Expr.var (Span.of 106 107) "i")
          (Expr.len (Span.of 110 117) (Expr.var (Span.of 110 113) "src")))

#guard (demoWhileBody.map fun b => b.span) == some (Span.of 119 250)

#guard (demoWhileBody.map fun b => stmtKinds b.stmts) ==
  some #["letConst", "ifThen", "assign"]

#guard (demoWhileBody.map fun b => b.stmts.map Stmt.span) ==
  some #[Span.of 129 146, Span.of 155 225, Span.of 234 244]

#guard (match demoWhileBody with
  | some b =>
    match b.stmts[0]? with
    | some s =>
      match s with
      | .letConst sp name none init => some (sp, name, init)
      | _ => none
    | none => none
  | none => none) ==
  some (Span.of 129 146, "b",
        Expr.index (Span.of 139 145) (Expr.var (Span.of 139 142) "src")
          (Expr.var (Span.of 143 144) "i"))

#guard (match demoWhileBody with
  | some b =>
    match b.stmts[2]? with
    | some s =>
      match s with
      | .assign sp (.local lsp lname) val => some (sp, lsp, lname, val)
      | _ => none
    | none => none
  | none => none) ==
  some (Span.of 234 244, Span.of 234 235, "i",
        Expr.bin (Span.of 238 243) BinOp.add
          (Expr.var (Span.of 238 239) "i") (Expr.intLit (Span.of 242 243) 1))

#guard (demoIfParts.map fun p => p.1) ==
  some (Expr.bin (Span.of 159 165) BinOp.ne
          (Expr.var (Span.of 159 160) "b") (Expr.intLit (Span.of 164 165) 0))

#guard (demoIfBody.map fun b => b.stmts.map Stmt.span) ==
  some #[Span.of 181 192, Span.of 205 215]

#guard (demoIfBody.map fun b => stmtKinds b.stmts) == some #["assign", "assign"]

#guard (demoIfParts.map fun p => p.2.1.span) == some (Span.of 167 225)

#guard (demoIfParts.map fun p => p.2.2) == some none

#guard (match demoIfStmts with
  | some ss =>
    match ss[0]? with
    | some s =>
      match s with
      | .assign _ (.byteStore bsp base idx) value => some (bsp, base, idx, value)
      | _ => none
    | none => none
  | none => none) ==
  some (Span.of 181 187, Expr.var (Span.of 181 184) "dst",
        Expr.var (Span.of 185 186) "k", Expr.var (Span.of 190 191) "b")

#guard (match demoIfStmts with
  | some ss =>
    match ss[1]? with
    | some s =>
      match s with
      | .assign _ (.local lsp lname) _ => some (lsp, lname)
      | _ => none
    | none => none
  | none => none) ==
  some (Span.of 205 206, "k")

#guard (match demoStmts with
  | some ss =>
    match ss[3]? with
    | some s =>
      match s with
      | .ret rsp v => some (rsp, v)
      | _ => none
    | none => none
  | none => none) ==
  some (Span.of 255 264, Expr.var (Span.of 262 263) "k")

/-! ## Types -/

#guard paramTy? Fixtures.tyBool == some (Ty.bool (Span.of 8 12))

#guard funcRetTy? Fixtures.tyBool == some (Ty.bool (Span.of 14 18))

#guard paramTy? Fixtures.tyU8 == some (Ty.u8 (Span.of 8 10))

#guard funcRetTy? Fixtures.tyU8 == some (Ty.u8 (Span.of 12 14))

#guard paramTy? Fixtures.tyU32 == some (Ty.u32 (Span.of 8 11))

#guard funcRetTy? Fixtures.tyU32 == some (Ty.u32 (Span.of 13 16))

#guard paramTy? Fixtures.tyU64 == some (Ty.u64 (Span.of 8 11))

#guard funcRetTy? Fixtures.tyU64 == some (Ty.u64 (Span.of 13 16))

#guard paramTy? Fixtures.tyUsize == some (Ty.usize (Span.of 8 13))

#guard funcRetTy? Fixtures.tyUsize == some (Ty.usize (Span.of 15 20))

#guard paramTy? Fixtures.tySliceConst ==
  some (Ty.slice (Span.of 8 18) true (Ty.u8 (Span.of 16 18)))

#guard funcRetTy? Fixtures.tySliceConst ==
  some (Ty.slice (Span.of 20 30) true (Ty.u8 (Span.of 28 30)))

#guard paramTy? Fixtures.tySliceMut ==
  some (Ty.slice (Span.of 8 12) false (Ty.u8 (Span.of 10 12)))

#guard funcRetTy? Fixtures.tySliceMut ==
  some (Ty.slice (Span.of 14 18) false (Ty.u8 (Span.of 16 18)))

/-! ## Expressions -/

#guard retExpr? Fixtures.intLit == some (Expr.intLit (Span.of 20 22) 42)

#guard retExpr? Fixtures.boolLit == some (Expr.boolLit (Span.of 21 25) true)

#guard retExpr? Fixtures.varExpr == some (Expr.var (Span.of 26 27) "x")

#guard retExpr? Fixtures.eq ==
  some (Expr.bin (Span.of 35 41) BinOp.eq
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 40 41) "y"))

#guard retExpr? Fixtures.ne ==
  some (Expr.bin (Span.of 35 41) BinOp.ne
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 40 41) "y"))

#guard retExpr? Fixtures.lt ==
  some (Expr.bin (Span.of 35 40) BinOp.lt
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 39 40) "y"))

#guard retExpr? Fixtures.le ==
  some (Expr.bin (Span.of 35 41) BinOp.le
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 40 41) "y"))

#guard retExpr? Fixtures.gt ==
  some (Expr.bin (Span.of 35 40) BinOp.gt
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 39 40) "y"))

#guard retExpr? Fixtures.ge ==
  some (Expr.bin (Span.of 35 41) BinOp.ge
          (Expr.var (Span.of 35 36) "x") (Expr.var (Span.of 40 41) "y"))

#guard retExpr? Fixtures.add ==
  some (Expr.bin (Span.of 34 39) BinOp.add
          (Expr.var (Span.of 34 35) "x") (Expr.var (Span.of 38 39) "y"))

#guard retExpr? Fixtures.addWrap ==
  some (Expr.bin (Span.of 34 40) BinOp.addWrap
          (Expr.var (Span.of 34 35) "x") (Expr.var (Span.of 39 40) "y"))

#guard retExpr? Fixtures.sub ==
  some (Expr.bin (Span.of 34 39) BinOp.sub
          (Expr.var (Span.of 34 35) "x") (Expr.var (Span.of 38 39) "y"))

#guard retExpr? Fixtures.lenExpr ==
  some (Expr.len (Span.of 35 40) (Expr.var (Span.of 35 36) "x"))

#guard retExpr? Fixtures.indexExpr ==
  some (Expr.index (Span.of 26 30) (Expr.var (Span.of 26 27) "x")
          (Expr.intLit (Span.of 28 29) 0))

#guard retExpr? Fixtures.subsliceExpr ==
  some (Expr.subslice (Span.of 28 35) (Expr.var (Span.of 28 29) "x")
          (Expr.intLit (Span.of 30 31) 0) (Expr.intLit (Span.of 33 34) 1))

#guard retExpr? Fixtures.asExpr ==
  some (Expr.ascribe (Span.of 24 34) (Ty.u8 (Span.of 28 30))
          (Expr.var (Span.of 32 33) "x"))

#guard retExpr? Fixtures.intCastExpr ==
  some (Expr.intCast (Span.of 25 36) (Expr.var (Span.of 34 35) "x"))

/-! ## Statements -/

#guard stmtsOf? Fixtures.letConstInferred ==
  some #[Stmt.letConst (Span.of 13 25) "x" none (Expr.intLit (Span.of 23 24) 1),
         Stmt.ret (Span.of 26 35) (Expr.var (Span.of 33 34) "x")]

#guard stmtsOf? Fixtures.letConstTyped ==
  some #[Stmt.letConst (Span.of 13 30) "x" (some (Ty.u64 (Span.of 22 25)))
           (Expr.intLit (Span.of 28 29) 1),
         Stmt.ret (Span.of 31 40) (Expr.var (Span.of 38 39) "x")]

#guard stmtsOf? Fixtures.letVarTyped ==
  some #[Stmt.letVar (Span.of 13 28) "x" (some (Ty.u64 (Span.of 20 23)))
           (Expr.intLit (Span.of 26 27) 1),
         Stmt.ret (Span.of 29 38) (Expr.var (Span.of 36 37) "x")]

#guard stmtsOf? Fixtures.letVarInferred ==
  some #[Stmt.letVar (Span.of 13 23) "x" none (Expr.intLit (Span.of 21 22) 1),
         Stmt.ret (Span.of 24 33) (Expr.var (Span.of 31 32) "x")]

#guard stmtsOf? Fixtures.assignLocal ==
  some #[Stmt.letVar (Span.of 13 23) "x" none (Expr.intLit (Span.of 21 22) 1),
         Stmt.assign (Span.of 24 30) (LValue.local (Span.of 24 25) "x")
           (Expr.intLit (Span.of 28 29) 2),
         Stmt.ret (Span.of 31 40) (Expr.var (Span.of 38 39) "x")]

#guard stmtsOf? Fixtures.assignStore ==
  some #[Stmt.assign (Span.of 19 28)
           (LValue.byteStore (Span.of 19 23) (Expr.var (Span.of 19 20) "x")
             (Expr.intLit (Span.of 21 22) 0))
           (Expr.intLit (Span.of 26 27) 1),
         Stmt.ret (Span.of 29 41)
           (Expr.index (Span.of 36 40) (Expr.var (Span.of 36 37) "x")
             (Expr.intLit (Span.of 38 39) 0))]

#guard stmtsOf? Fixtures.assignStoreChain ==
  some #[Stmt.assign (Span.of 19 34)
           (LValue.byteStore (Span.of 19 29)
             (Expr.subslice (Span.of 19 26) (Expr.var (Span.of 19 20) "y")
               (Expr.intLit (Span.of 21 22) 0) (Expr.intLit (Span.of 24 25) 1))
             (Expr.intLit (Span.of 27 28) 0))
           (Expr.intLit (Span.of 32 33) 1),
         Stmt.ret (Span.of 35 47)
           (Expr.index (Span.of 42 46) (Expr.var (Span.of 42 43) "y")
             (Expr.intLit (Span.of 44 45) 0))]

#guard stmtsOf? Fixtures.nestedBlock ==
  some #[Stmt.nestedBlock
           (Block.mk #[Stmt.letConst (Span.of 15 27) "x" none
                         (Expr.intLit (Span.of 25 26) 1)]
              (Span.of 13 29)),
         Stmt.ret (Span.of 30 39) (Expr.intLit (Span.of 37 38) 0)]

#guard stmtsOf? Fixtures.ifNoElse ==
  some #[Stmt.ifThen (Span.of 19 44)
           (Expr.bin (Span.of 23 29) BinOp.eq
             (Expr.var (Span.of 23 24) "x") (Expr.intLit (Span.of 28 29) 0))
           (Block.mk #[Stmt.ret (Span.of 33 42) (Expr.intLit (Span.of 40 41) 1)]
              (Span.of 31 44))
           none,
         Stmt.ret (Span.of 45 54) (Expr.intLit (Span.of 52 53) 2)]

#guard stmtsOf? Fixtures.ifElse ==
  some #[Stmt.ifThen (Span.of 19 63)
           (Expr.bin (Span.of 23 29) BinOp.eq
             (Expr.var (Span.of 23 24) "x") (Expr.intLit (Span.of 28 29) 0))
           (Block.mk #[Stmt.ret (Span.of 33 42) (Expr.intLit (Span.of 40 41) 1)]
              (Span.of 31 44))
           (some (Block.mk #[Stmt.ret (Span.of 52 61) (Expr.intLit (Span.of 59 60) 2)]
                    (Span.of 50 63)))]

#guard stmtsOf? Fixtures.elseIf ==
  some #[Stmt.ifThen (Span.of 19 94)
           (Expr.bin (Span.of 23 29) BinOp.eq
             (Expr.var (Span.of 23 24) "x") (Expr.intLit (Span.of 28 29) 0))
           (Block.mk #[Stmt.ret (Span.of 33 42) (Expr.intLit (Span.of 40 41) 1)]
              (Span.of 31 44))
           (some (Block.mk
             #[Stmt.ifThen (Span.of 50 94)
                 (Expr.bin (Span.of 54 60) BinOp.eq
                   (Expr.var (Span.of 54 55) "x") (Expr.intLit (Span.of 59 60) 1))
                 (Block.mk #[Stmt.ret (Span.of 64 73)
                               (Expr.intLit (Span.of 71 72) 2)] (Span.of 62 75))
                 (some (Block.mk #[Stmt.ret (Span.of 83 92)
                                     (Expr.intLit (Span.of 90 91) 3)]
                          (Span.of 81 94)))]
             (Span.of 50 94)))]

#guard stmtsOf? Fixtures.whileStmt ==
  some #[Stmt.whileLoop (Span.of 19 47)
           (Expr.bin (Span.of 26 31) BinOp.lt
             (Expr.var (Span.of 26 27) "x") (Expr.intLit (Span.of 30 31) 1))
           (Block.mk #[Stmt.assign (Span.of 35 45)
                         (LValue.local (Span.of 35 36) "x")
                         (Expr.bin (Span.of 39 44) BinOp.add
                           (Expr.var (Span.of 39 40) "x")
                           (Expr.intLit (Span.of 43 44) 1))]
              (Span.of 33 47)),
         Stmt.ret (Span.of 48 57) (Expr.var (Span.of 55 56) "x")]

#guard stmtsOf? Fixtures.retStmt ==
  some #[Stmt.ret (Span.of 13 22) (Expr.intLit (Span.of 20 21) 0)]

/-! ## Module -/

#guard ((parseOk? Fixtures.twoFunctions).map fun m => m.funcs.map fun f => f.name) ==
  some #["a", "b"]

#guard ((parseOk? Fixtures.twoFunctions).map fun m => m.funcs.map fun f => f.span) ==
  some #[Span.of 0 24, Span.of 25 49]

#guard ((parseOk? Fixtures.twoFunctions).map fun m => m.span) == some (Span.of 0 49)

/-! ## Byte spans under multi-byte UTF-8 -/

/-- A comment containing a two-byte character, before the function. -/
def multiByteSrc : String := "// é\nfn f() u8 { return 0; }"

#guard ((funcOf? multiByteSrc).map fun f => f.span) == some (Span.of 6 29)

#guard ((parseOk? multiByteSrc).map fun m => m.span) == some (Span.of 0 29)

/-! ## Worked span convention -/

/-- `fn f(x: u64) u64 { return x +% 1; }`: `x` is `[26,27)`, `+%` is
`[28,30)`, `1` is `[31,32)`, the wrapping addition is `[26,32)`, the return
statement is `[19,33)`, the body block is `[17,35)`, and the function and
module are `[0,35)`. -/
def conventionSrc : String := "fn f(x: u64) u64 { return x +% 1; }"

#guard retExpr? conventionSrc ==
  some (Expr.bin (Span.of 26 32) BinOp.addWrap
          (Expr.var (Span.of 26 27) "x") (Expr.intLit (Span.of 31 32) 1))

#guard stmtsOf? conventionSrc ==
  some #[Stmt.ret (Span.of 19 33)
           (Expr.bin (Span.of 26 32) BinOp.addWrap
             (Expr.var (Span.of 26 27) "x") (Expr.intLit (Span.of 31 32) 1))]

#guard ((bodyOf? conventionSrc).map fun b => b.span) == some (Span.of 17 35)

#guard ((funcOf? conventionSrc).map fun f => f.span) == some (Span.of 0 35)

#guard ((parseOk? conventionSrc).map fun m => m.span) == some (Span.of 0 35)

/-! ## Fixture inventory -/

#guard Fixtures.allFixtures.size == 39

#guard Fixtures.allFixtures.all fun p => (parse p.2).isOk

/-! ## Rejections -/

#guard errOf? "fn f() u8 { return 1 * 2; }" ==
  some (ParseErrorKind.unsupportedOperator "*", Span.of 21 22)

#guard errOf? "fn f() u8 { for (;;) {} }" ==
  some (ParseErrorKind.unsupportedKeyword "for", Span.of 12 15)

#guard errOf? "fn f() u8 { return \"hi\"; }" ==
  some (ParseErrorKind.unsupportedLiteral "string", Span.of 19 23)

#guard errOf? "fn f() u8 { return 'a'; }" ==
  some (ParseErrorKind.unsupportedLiteral "char", Span.of 19 22)

#guard errOf? "fn f() u8 { return 0x1f; }" ==
  some (ParseErrorKind.unsupportedLiteral "non-decimal integer", Span.of 19 23)

#guard errOf? "fn f(x: []u32) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedType "slice element type", Span.of 10 13)

#guard errOf? "fn f(x: *u8) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedType "pointer type", Span.of 8 11)

#guard errOf? "fn f() u8 { return @import(\"x\"); }" ==
  some (ParseErrorKind.unsupportedBuiltin "@import", Span.of 19 26)

#guard errOf? "fn f() u8 { x.y = 1; }" ==
  some (ParseErrorKind.invalidAssignmentTarget ".", Span.of 13 14)

#guard errOf? "fn f() u8 { return x.y; }" ==
  some (ParseErrorKind.unsupportedField "y", Span.of 20 22)

#guard errOf? "fn f() u8 { return 1 < 2 < 3; }" ==
  some (ParseErrorKind.chainedComparison "<", Span.of 25 26)

#guard errOf? "fn f() u8 { return ; }" ==
  some (ParseErrorKind.unexpectedToken "expression" ";", Span.of 19 20)

#guard errOf? "const x = 1;" ==
  some (ParseErrorKind.unsupportedForm "top-level declaration", Span.of 0 5)

#guard errOf? "fn f() void {}" ==
  some (ParseErrorKind.unsupportedType "void", Span.of 7 11)

#guard errOf? "pub fn f() u8 {}" ==
  some (ParseErrorKind.unsupportedKeyword "pub", Span.of 0 3)

#guard errOf? "fn for() u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "for", Span.of 3 6)

#guard errOf? "fn f(for: u8) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "for", Span.of 5 8)

#guard errOf? "fn f() u8 { const for = 1; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "for", Span.of 18 21)

#guard errOf? "fn f() u8 { var for = 1; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "for", Span.of 16 19)

/-! ### Reserved type-name spellings at every identifier position -/

#guard errOf? "fn f() u8 { const u64: u8 = 0; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "u64", Span.of 18 21)

#guard errOf? "fn f() u8 { const u16: u8 = 0; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "u16", Span.of 18 21)

#guard errOf? "fn f() u8 { const isize: u8 = 0; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "isize", Span.of 18 23)

#guard errOf? "fn f() u8 { const volatile: u8 = 0; return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "volatile", Span.of 18 26)

#guard errOf? "fn f(u64: u8) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "u64", Span.of 5 8)

#guard errOf? "fn u64() u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedKeyword "u64", Span.of 3 6)

#guard errOf? "fn f() u8 { return u64; }" ==
  some (ParseErrorKind.unsupportedKeyword "u64", Span.of 19 22)

#guard (parseOk? "fn form() u8 { return 0; }").isSome
#guard (parseOk? "fn f() u8 { var fork = 1; return 0; }").isSome

#guard errOf? "fn f(x: &u8) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedOperator "&", Span.of 8 9)

#guard errOf? "fn f(x: [4]u8) u8 { return 0; }" ==
  some (ParseErrorKind.unexpectedToken "']'" "4", Span.of 9 10)

#guard errOf? "fn f() u8 { return g(1); }" ==
  some (ParseErrorKind.unsupportedForm "function call", Span.of 19 21)

#guard errOf? "fn f(x: ?u8) u8 { return 0; }" ==
  some (ParseErrorKind.unsupportedOperator "?", Span.of 8 9)

#guard errOf? "fn f() u8 { return @(1); }" ==
  some (ParseErrorKind.unexpectedToken "builtin name" "(", Span.of 20 21)

#guard errOf? "fn f() u8 { return \"hi; }" ==
  some (ParseErrorKind.unsupportedLiteral "unterminated literal", Span.of 19 25)

#guard errOf? "fn f() u8 { return \\\\hi; }" ==
  some (ParseErrorKind.unsupportedLiteral "multiline string", Span.of 19 26)

end Tests

end Zjson.Surface
