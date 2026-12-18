/-
Build-time structural, reject and census checks for the JSON fragment parser.

Each `#guard` evaluates a closed expression with the compiler-backed evaluator,
so a false assertion fails this module's build at its own line. `parse` is a
`partial`-backed definition and is never unfolded in the kernel, so no `decide`
or `example` is used over parse results; comparisons use the derived `BEq`
instances.
-/

import Zjson.Surface.Span
import Zjson.JsonSurface.Syntax.Ast
import Zjson.JsonSurface.Syntax.Parser
import Zjson.JsonSurface.Syntax.Fixtures
import Zjson.JsonSurface.Syntax.Census

namespace Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

namespace Tests

/-! ## Accessors -/

def parseOk? (src : String) : Option Module :=
  match parse src with
  | .ok m => some m
  | .error _ => none

def errOf? (src : String) : Option SyntaxError :=
  match parse src with
  | .error e => some e
  | .ok _ => none

def items (src : String) : Array Item :=
  match parseOk? src with
  | some m => m.items
  | none => #[]

def itemAt? (src : String) (i : Nat) : Option Item := (items src)[i]?

def firstItem? (src : String) : Option Item := itemAt? src 0

structure ConstInfo where
  span : Span
  isPub : Bool
  name : String
  ty : Option Ty
  init : Expr

def constAt? (src : String) (i : Nat) : Option ConstInfo :=
  match itemAt? src i with
  | some (.constDecl sp p n t e) => some ⟨sp, p, n, t, e⟩
  | _ => none

def constInfo? (src : String) : Option ConstInfo := constAt? src 0

def varInfo? (src : String) : Option ConstInfo :=
  match firstItem? src with
  | some (.varDecl sp p n t e) => some ⟨sp, p, n, t, e⟩
  | _ => none

def fnAt? (src : String) (i : Nat) : Option FnDecl :=
  match itemAt? src i with
  | some (.fnItem f) => some f
  | _ => none

def fnOf? (src : String) : Option FnDecl := fnAt? src 0

def fnName : FnDecl → String
  | .mk n _ _ _ _ _ _ _ _ => n

def fnParams : FnDecl → Array Param
  | .mk _ ps _ _ _ _ _ _ _ => ps

def fnRetTy : FnDecl → Ty
  | .mk _ _ r _ _ _ _ _ _ => r

def fnBody : FnDecl → Option Block
  | .mk _ _ _ b _ _ _ _ _ => b

def fnIsPub : FnDecl → Bool
  | .mk _ _ _ _ p _ _ _ _ => p

def fnIsInline : FnDecl → Bool
  | .mk _ _ _ _ _ i _ _ _ => i

def fnIsExtern : FnDecl → Bool
  | .mk _ _ _ _ _ _ e _ _ => e

def fnCallconv : FnDecl → Option String
  | .mk _ _ _ _ _ _ _ c _ => c

def fnSpan : FnDecl → Span
  | .mk _ _ _ _ _ _ _ _ s => s

def paramName : Param → String
  | .mk n _ _ _ => n

def paramTy : Param → Ty
  | .mk _ t _ _ => t

def paramSpan : Param → Span
  | .mk _ _ s _ => s

def paramComptime : Param → Bool
  | .mk _ _ _ c => c

def fdName : FieldDecl → String
  | .mk n _ _ _ _ => n

def fdNameSpan : FieldDecl → Span
  | .mk _ ns _ _ _ => ns

def fdTy : FieldDecl → Ty
  | .mk _ _ t _ _ => t

def fdDefault : FieldDecl → Option Expr
  | .mk _ _ _ d _ => d

def fdSpan : FieldDecl → Span
  | .mk _ _ _ _ s => s

def fiName : FieldInit → String
  | .mk n _ _ _ => n

def fiValue : FieldInit → Expr
  | .mk _ _ v _ => v

def bodyStmts? (src : String) : Option (Array Stmt) :=
  match fnOf? src with
  | some f => match fnBody f with
    | some b => some b.stmts
    | none => none
  | none => none

/-- A typed index into a statement array, so a constructor pattern under
`some` knows the element type. -/
def stmtAt? (ss : Array Stmt) (i : Nat) : Option Stmt := ss[i]?

def exprAt? (es : Array Expr) (i : Nat) : Option Expr := es[i]?

def paramAt? (ps : Array Param) (i : Nat) : Option Param := ps[i]?

def structItemAt? (its : Array StructItem) (i : Nat) : Option StructItem := its[i]?

def fieldInitAt? (fs : Array FieldInit) (i : Nat) : Option FieldInit := fs[i]?

def retOf? (src : String) : Option (Span × Option Expr) :=
  match bodyStmts? src with
  | some ss => match stmtAt? ss 0 with
    | some (.ret sp v) => some (sp, v)
    | _ => none
  | none => none

def stmtKind : Stmt → String
  | .letConst .. => "letConst"
  | .letVar .. => "letVar"
  | .assign .. => "assign"
  | .discard .. => "discard"
  | .exprStmt .. => "exprStmt"
  | .ifThen .. => "ifThen"
  | .ifOptThen .. => "ifOptThen"
  | .whileLoop .. => "whileLoop"
  | .sliceFor .. => "sliceFor"
  | .inlineFor .. => "inlineFor"
  | .ret .. => "ret"
  | .nestedBlock .. => "nestedBlock"
  | .continueStmt .. => "continueStmt"
  | .breakStmt .. => "breakStmt"
  | .switchStmt .. => "switchStmt"
  | .deferStmt .. => "deferStmt"
  | .errdeferStmt .. => "errdeferStmt"

def itemKind : Item → String
  | .constDecl .. => "constDecl"
  | .varDecl .. => "varDecl"
  | .fnItem .. => "fnItem"
  | .comptimeBlock .. => "comptimeBlock"
  | .errorSetDecl .. => "errorSetDecl"

def tyKind : Ty → String
  | .prim .. => "prim"
  | .int .. => "int"
  | .slice .. => "slice"
  | .array .. => "array"
  | .manyPtr .. => "manyPtr"
  | .ptr .. => "ptr"
  | .vector .. => "vector"
  | .optional .. => "optional"
  | .errorUnion .. => "errorUnion"

def exprKind : Expr → String
  | .intLit .. => "intLit"
  | .charLit .. => "charLit"
  | .stringLit .. => "stringLit"
  | .boolLit .. => "boolLit"
  | .nullLit .. => "nullLit"
  | .undefinedLit .. => "undefinedLit"
  | .ident .. => "ident"
  | .field .. => "field"
  | .deref .. => "deref"
  | .index .. => "index"
  | .range .. => "range"
  | .call .. => "call"
  | .builtin .. => "builtin"
  | .structLit .. => "structLit"
  | .anonStruct .. => "anonStruct"
  | .unary .. => "unary"
  | .bin .. => "bin"
  | .ifExpr .. => "ifExpr"
  | .comptimeExpr .. => "comptimeExpr"
  | .switchExpr .. => "switchExpr"
  | .retExpr .. => "retExpr"
  | .orelseExpr .. => "orelseExpr"
  | .tryExpr .. => "tryExpr"
  | .catchBlock .. => "catchBlock"
  | .catchExpr .. => "catchExpr"

def lvalueKind : LValue → String
  | .ident .. => "ident"
  | .field .. => "field"
  | .deref .. => "deref"
  | .derefExpr .. => "derefExpr"
  | .index .. => "index"
  | .indexExpr .. => "indexExpr"

/-! ## Admitted corpus: every fixture parses, covering the whole input -/

#guard Fixtures.admittedCorpus.all (fun p => (parseOk? p.2).isSome)

#guard Fixtures.admittedCorpus.all fun p =>
  match parseOk? p.2 with
  | some m => m.span == Span.of 0 (Lexer.byteLength p.2)
  | none => false

#guard (parseOk? Fixtures.kernelHeader).map (fun m => m.span) == some (Span.of 0 223)
#guard (parseOk? Fixtures.writerStruct).map (fun m => m.span) == some (Span.of 0 186)
#guard (parseOk? Fixtures.configStruct).map (fun m => m.span) == some (Span.of 0 59)
#guard (parseOk? Fixtures.isWs).map (fun m => m.span) == some (Span.of 0 79)
#guard (parseOk? Fixtures.numGrammar).map (fun m => m.span) == some (Span.of 0 353)
#guard (parseOk? Fixtures.continueLoop).map (fun m => m.span) == some (Span.of 0 60)
#guard (parseOk? Fixtures.instanceContainer).map (fun m => m.span) == some (Span.of 0 155)
#guard (parseOk? Fixtures.matchedRoot).map (fun m => m.span) == some (Span.of 0 99)
#guard (parseOk? Fixtures.typesBeyondRows).map (fun m => m.span) == some (Span.of 0 136)
#guard (parseOk? Fixtures.unaryOps).map (fun m => m.span) == some (Span.of 0 105)
#guard (parseOk? Fixtures.nestedBlockFixture).map (fun m => m.span) == some (Span.of 0 32)
#guard (parseOk? Fixtures.topVar).map (fun m => m.span) == some (Span.of 0 21)

/-! ## `kernelHeader` -/

#guard (items Fixtures.kernelHeader).size == 5
#guard (items Fixtures.kernelHeader).map itemKind ==
  #["constDecl", "constDecl", "constDecl", "comptimeBlock", "fnItem"]

#guard (constAt? Fixtures.kernelHeader 0).map (fun c => (c.name, c.span, c.isPub, c.ty)) ==
  some ("REC_SIZE", Span.of 0 30, false, none)
#guard (match (constAt? Fixtures.kernelHeader 0).map (fun c => c.init) with
  | some (.builtin sp .sizeOf (.sizeOf ty)) => some (sp, ty)
  | _ => none) == some (Span.of 17 29, Ty.prim (Span.of 25 28) "Rec")

#guard (match (constAt? Fixtures.kernelHeader 1).map (fun c => c.init) with
  | some (.builtin sp .offsetOf (.offsetOf ty field)) => some (sp, ty, field)
  | _ => none) == some (Span.of 47 68, Ty.prim (Span.of 57 60) "Rec", "tag")

#guard (match (constAt? Fixtures.kernelHeader 2).map (fun c => c.init) with
  | some (.anonStruct sp true its) => some (sp, its.size)
  | _ => none) == some (Span.of 82 129, 2)
#guard (match (match (constAt? Fixtures.kernelHeader 2).map (fun c => c.init) with
    | some (.anonStruct _ _ its) => structItemAt? its 1
    | _ => none) with
  | some (.field f) => some (fdName f, fdTy f, fdSpan f)
  | _ => none) ==
  some ("win", Ty.manyPtr (Span.of 115 126) true (Ty.int (Span.of 124 126) false 8),
        Span.of 110 126)

#guard (match itemAt? Fixtures.kernelHeader 3 with
  | some (.comptimeBlock sp b) => some (sp, b.span, b.stmts.size)
  | _ => none) == some (Span.of 131 165, Span.of 140 165, 1)
#guard (match itemAt? Fixtures.kernelHeader 3 with
  | some (.comptimeBlock _ b) =>
      match stmtAt? b.stmts 0 with
      | some (.exprStmt sp (.builtin bsp .compileError (.exprs args))) => some (sp, bsp, args.size)
      | _ => none
  | _ => none) == some (Span.of 142 163, Span.of 142 162, 1)
#guard (match itemAt? Fixtures.kernelHeader 3 with
  | some (.comptimeBlock _ b) =>
      match stmtAt? b.stmts 0 with
      | some (.exprStmt _ (.builtin _ _ (.exprs args))) =>
          match exprAt? args 0 with
          | some (.stringLit sp txt) => some (sp, txt)
          | _ => none
      | _ => none
  | _ => none) == some (Span.of 156 161, "bad")

#guard (match itemAt? Fixtures.kernelHeader 4 with
  | some (.fnItem f) =>
      some (fnName f, fnIsExtern f, fnIsPub f, fnIsInline f, fnCallconv f,
            fnBody f, fnSpan f)
  | _ => none) == some ("write", true, false, false, none, none, Span.of 173 223)
#guard (match itemAt? Fixtures.kernelHeader 4 with
  | some (.fnItem f) => some ((fnParams f).map paramTy, fnRetTy f)
  | _ => none) ==
  some (#[Ty.manyPtr (Span.of 185 196) true (Ty.int (Span.of 194 196) false 8),
         Ty.ptr (Span.of 201 214) true none (Ty.prim (Span.of 208 214) "c_uint")],
        Ty.prim (Span.of 216 222) "c_uint")

/-! ## `writerStruct` -/

#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct sp false its) => some (sp, its.size)
  | _ => none) == some (Span.of 15 185, 3)
#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct _ _ its) => some (its.map StructItem.span)
  | _ => none) ==
  some #[Span.of 24 35, Span.of 37 47, Span.of 49 183]

#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct _ _ its) =>
      match structItemAt? its 2 with
      | some (.fnDecl f) =>
          some (fnName f, fnSpan f, (fnParams f).map paramName, fnRetTy f,
                fnIsPub f, fnIsInline f, fnIsExtern f, fnCallconv f)
      | _ => none
  | _ => none) ==
  some ("push", Span.of 49 183, #["t", "tag", "start", "stop"],
        Ty.prim (Span.of 99 103) "void", false, false, false, none)

#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct _ _ its) =>
      match structItemAt? its 2 with
      | some (.fnDecl f) => (fnBody f).map (fun b => b.stmts.map Stmt.span)
      | _ => none
  | _ => none) == some #[Span.of 106 167, Span.of 168 181]

#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct _ _ its) =>
      match structItemAt? its 2 with
      | some (.fnDecl f) =>
          match fnBody f with
          | some b =>
              match stmtAt? b.stmts 0 with
              | some (.assign sp (.index isp (.field fsp (.ident idsp "t") "rec") idx)
                    .eq rhs) => some (sp, isp, fsp, idsp, idx, rhs)
              | _ => none
          | none => none
      | _ => none
  | _ => none) ==
  some (Span.of 106 167, Span.of 106 130, Span.of 106 111, Span.of 106 107,
        Expr.builtin (Span.of 112 129) .intCast
          (.exprs #[Expr.field (Span.of 121 128) (Expr.ident (Span.of 121 122) "t") "count"]),
        Expr.bin (Span.of 133 165) .bitOr
          (Expr.bin (Span.of 133 150) .bitOr
            (Expr.ident (Span.of 133 136) "tag")
            (Expr.bin (Span.of 140 150) .shl
              (Expr.ident (Span.of 140 145) "start")
              (Expr.intLit (Span.of 149 150) 4)))
          (Expr.bin (Span.of 155 165) .shl
            (Expr.ident (Span.of 155 159) "stop")
            (Expr.intLit (Span.of 163 165) 34)))

#guard (match (constInfo? Fixtures.writerStruct).map (fun c => c.init) with
  | some (.anonStruct _ _ its) =>
      match structItemAt? its 2 with
      | some (.fnDecl f) =>
          match fnBody f with
          | some b =>
              match stmtAt? b.stmts 1 with
              | some (.assign sp (.field fsp (.ident idsp "t") "count") .addEq v) =>
                  some (sp, fsp, idsp, v)
              | _ => none
          | none => none
      | _ => none
  | _ => none) ==
  some (Span.of 168 181, Span.of 168 175, Span.of 168 169,
        Expr.intLit (Span.of 179 180) 1)

/-! ## `configStruct` and `ctxStruct` -/

#guard (constInfo? Fixtures.configStruct).map (fun c => (c.isPub, c.name, c.span, c.ty)) ==
  some (true, "Config", Span.of 0 59, none)
#guard (match (constInfo? Fixtures.configStruct).map (fun c => c.init) with
  | some (.anonStruct _ false its) =>
      match structItemAt? its 0 with
      | some (.field f) =>
          some (fdName f, fdNameSpan f, fdTy f, fdDefault f, fdSpan f)
      | _ => none
  | _ => none) ==
  some ("validate_only", Span.of 28 41, Ty.prim (Span.of 43 47) "bool",
        some (Expr.boolLit (Span.of 50 55) false), Span.of 28 55)

#guard (match (constInfo? Fixtures.ctxStruct).map (fun c => c.init) with
  | some (.anonStruct _ false its) =>
      some (its.size, its.map StructItem.span)
  | _ => none) == some (2, #[Span.of 21 31, Span.of 33 49])

#guard (match (constInfo? Fixtures.ctxStruct).map (fun c => c.init) with
  | some (.anonStruct _ false its) =>
      match structItemAt? its 1 with
      | some (.field f) => some (fdName f, tyKind (fdTy f))
      | _ => none
  | _ => none) == some ("win", "manyPtr")

/-! ## `isWs`: parameters, return type, and an `or` chain of `==` -/

#guard (fnOf? Fixtures.isWs).map fnSpan == some (Span.of 0 79)
#guard (fnOf? Fixtures.isWs).map fnRetTy == some (Ty.prim (Span.of 15 19) "bool")
#guard (fnOf? Fixtures.isWs).map (fun f =>
  (fnParams f).map (fun p => (paramName p, paramTy p, paramSpan p, paramComptime p))) ==
  some #[("c", Ty.int (Span.of 11 13) false 8, Span.of 8 13, false)]
#guard (bodyStmts? Fixtures.isWs).map (fun ss => (ss.size, ss.map stmtKind)) ==
  some (1, #["ret"])
#guard (retOf? Fixtures.isWs).map (fun r => r.1) == some (Span.of 22 77)
#guard (match retOf? Fixtures.isWs with
  | some (_, some (.bin sp .orOp
      (.bin sp2 .orOp
        (.bin sp3 .orOp
          (.bin sp4 .eq (.ident _ "c") (.charLit csp1 " "))
          (.bin _ .eq (.ident _ "c") (.charLit csp2 "\\n")))
        (.bin _ .eq (.ident _ "c") (.charLit csp3 "\\r")))
      (.bin sp5 .eq (.ident _ "c") (.charLit csp4 "\\t")))) =>
      some (sp, sp2, sp3, sp4, sp5, csp1, csp2, csp3, csp4)
  | _ => none) ==
  some (Span.of 29 76, Span.of 29 63, Span.of 29 50, Span.of 29 37, Span.of 67 76,
        Span.of 34 37, Span.of 46 50, Span.of 59 63, Span.of 72 76)

/-! ## `numGrammar` -/

#guard (fnOf? Fixtures.numGrammar).map (fun f =>
  (fnName f, fnIsInline f, fnIsPub f, (fnParams f).size, fnRetTy f, fnSpan f)) ==
  some ("numGrammar", true, false, 3, Ty.int (Span.of 70 73) false 64, Span.of 7 353)
#guard (fnOf? Fixtures.numGrammar).map (fun f =>
  match paramAt? (fnParams f) 0 with
  | some p => (paramName p, paramTy p, paramSpan p, paramComptime p)
  | none => ("", Ty.prim (Span.of 0 0) "", Span.of 0 0, false)) ==
  some ("fast_num", Ty.prim (Span.of 40 44) "bool", Span.of 21 44, true)

#guard (bodyStmts? Fixtures.numGrammar).map (fun ss => ss.map stmtKind) ==
  some #["letConst", "letVar", "letConst", "letConst", "letConst", "whileLoop", "ret"]
#guard (bodyStmts? Fixtures.numGrammar).map (fun ss => ss.map Stmt.span) ==
  some #[Span.of 76 154, Span.of 155 190, Span.of 191 214, Span.of 215 233,
         Span.of 234 296, Span.of 297 331, Span.of 332 351]

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.letConst _ "n" none (.ifExpr sp cond thenE elseE)) =>
          some (sp, cond, thenE, elseE)
      | _ => none
  | none => none) ==
  some (Span.of 86 153,
        Expr.bin (Span.of 90 101) .eq
          (Expr.ident (Span.of 90 91) "m") (Expr.intLit (Span.of 95 101) 65535),
        Expr.intLit (Span.of 103 105) 16,
        Expr.builtin (Span.of 111 153) .asCast
          (.asArg (Ty.int (Span.of 115 118) false 64)
            (Expr.builtin (Span.of 120 152) .bitCast
              (.exprs #[Expr.builtin (Span.of 129 151) .asCast
                (.asArg (Ty.int (Span.of 133 136) false 32)
                  (Expr.builtin (Span.of 138 150) .truncate
                    (.exprs #[Expr.ident (Span.of 148 149) "m"])))]))))

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 1 with
      | some (.letVar _ "v" (some ty) (.undefinedLit usp)) => some (ty, usp)
      | _ => none
  | none => none) ==
  some (Ty.vector (Span.of 162 177) 16 (Ty.int (Span.of 174 176) false 8),
        Span.of 180 189)

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 2 with
      | some (.letConst _ "s" none (.builtin sp .splat
          (.exprs #[Expr.index isp (.ident qsp "q") (.intLit xsp 0)]))) =>
          some (sp, isp, qsp, xsp)
      | _ => none
  | none => none) ==
  some (Span.of 201 213, Span.of 208 212, Span.of 208 209, Span.of 210 211)

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 3 with
      | some (.letConst _ "z" none (.builtin sp .ctz
          (.exprs #[Expr.ident msp "m"]))) =>
          some (sp, msp)
      | _ => none
  | none => none) ==
  some (Span.of 225 232, Span.of 230 231)

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 4 with
      | some (.letConst _ "w" none (.deref dsp (.builtin bsp .asCast
          (.asArg (.ptr psp true (some (.intLit asp 1))
              (.vector vsp 16 (.int _ false 8))) arg)))) =>
          some (dsp, bsp, psp, asp, vsp, arg)
      | _ => none
  | none => none) ==
  some (Span.of 244 295, Span.of 244 293, Span.of 248 279, Span.of 255 256,
        Span.of 264 279,
        Expr.builtin (Span.of 281 292) .ptrCast (.exprs #[Expr.ident (Span.of 290 291) "q"]))

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 5 with
      | some (.whileLoop sp
          (.bin bsp .andOp (.ident _ "fast_num") (.bin gsp .gt (.ident _ "n") (.intLit _ 0)))
          (.stmt (.assign asp (.ident _ "n") .addEq (.intLit _ 1))) none) =>
          some (sp, bsp, gsp, asp)
      | _ => none
  | none => none) ==
  some (Span.of 297 331, Span.of 304 322, Span.of 317 322, Span.of 324 331)

#guard (match bodyStmts? Fixtures.numGrammar with
  | some ss =>
      match stmtAt? ss 6 with
      | some (.ret _ (some (.builtin sp .intCast (.exprs args)))) =>
          match exprAt? args 0 with
          | some (.ident _ "n") => some sp
          | _ => none
      | _ => none
  | none => none) == some (Span.of 339 350)

/-! ## `walkBodyHeader`, `comptimeBranch`, `continueLoop` -/

#guard (fnOf? Fixtures.walkBodyHeader).map (fun f =>
  (fnName f, fnIsInline f, (fnParams f).map paramComptime)) ==
  some ("walkBody", true, #[true, false])
#guard (bodyStmts? Fixtures.walkBodyHeader).map (fun ss => ss.map stmtKind) ==
  some #["discard", "letVar", "ret"]
#guard (match bodyStmts? Fixtures.walkBodyHeader with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.discard sp (.ident vsp "is_key")) => some (sp, vsp)
      | _ => none
  | none => none).isSome

#guard (bodyStmts? Fixtures.comptimeBranch).map (fun ss => ss.map stmtKind) ==
  some #["ifThen"]
#guard (match bodyStmts? Fixtures.comptimeBranch with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.ifThen _ (.comptimeExpr _ (.field _ (.ident _ "cfg") "validate_only"))
            (.block _) (some (.block _))) => true
      | _ => false
  | none => false)

#guard (match bodyStmts? Fixtures.continueLoop with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.whileLoop sp (.bin csp .lt (.ident _ "i") (.ident _ "ln"))
            (.block b) (some (.assign asp (.ident _ "i") .addEq (.intLit _ 1)))) =>
          some (sp, csp, b.span, asp)
      | _ => none
  | none => none) ==
  some (Span.of 29 58, Span.of 36 42, Span.of 55 58, Span.of 47 53)

/-! ## `instanceContainer` -/

#guard (fnOf? Fixtures.instanceContainer).map (fun f =>
  (fnName f, fnIsPub f, fnIsInline f, fnIsExtern f, fnCallconv f, fnSpan f, fnRetTy f)) ==
  some ("Instance", true, false, false, none, Span.of 4 155,
        Ty.prim (Span.of 38 42) "type")
#guard (fnOf? Fixtures.instanceContainer).map (fun f =>
  match paramAt? (fnParams f) 0 with
  | some p => (paramName p, paramTy p, paramSpan p, paramComptime p)
  | none => ("", Ty.prim (Span.of 0 0) "", Span.of 0 0, false)) ==
  some ("cfg", Ty.prim (Span.of 30 36) "Config", Span.of 16 36, true)

#guard (match bodyStmts? Fixtures.instanceContainer with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.ret sp (some (.anonStruct asp false its))) => some (sp, asp, its.size)
      | _ => none
  | none => none) == some (Span.of 45 153, Span.of 52 152, 1)
#guard (match bodyStmts? Fixtures.instanceContainer with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.ret _ (some (.anonStruct _ _ its))) =>
          match structItemAt? its 0 with
          | some (.fnDecl f) =>
              some (fnName f, fnIsPub f, fnCallconv f, fnSpan f, fnRetTy f,
                    (fnBody f).map (fun b => b.stmts.map stmtKind))
          | _ => none
      | _ => none
  | none => none) ==
  some ("walkNopol", true, some "c", Span.of 65 150, Ty.prim (Span.of 114 119) "c_int",
        some #["discard", "discard", "ret"])

/-! ## `matchedRoot` -/

#guard (constInfo? Fixtures.matchedRoot).map (fun c => (c.name, c.span)) ==
  some ("walk", Span.of 0 33)
#guard (match (constInfo? Fixtures.matchedRoot).map (fun c => c.init) with
  | some (.builtin sp .importModule (.importPath path)) => some (sp, path)
  | _ => none) == some (Span.of 13 32, "walk.zig")

#guard (match itemAt? Fixtures.matchedRoot 1 with
  | some (.comptimeBlock sp b) => some (sp, b.span, b.stmts.size)
  | _ => none) == some (Span.of 34 99, Span.of 43 99, 1)
#guard (match itemAt? Fixtures.matchedRoot 1 with
  | some (.comptimeBlock _ b) =>
      match stmtAt? b.stmts 0 with
      | some (.exprStmt sp (.builtin bsp .exportSymbol (.exprs args))) =>
          some (sp, bsp, args.size)
      | _ => none
  | _ => none) == some (Span.of 45 97, Span.of 45 96, 2)
#guard (match itemAt? Fixtures.matchedRoot 1 with
  | some (.comptimeBlock _ b) =>
      match stmtAt? b.stmts 0 with
      | some (.exprStmt _ (.builtin _ .exportSymbol (.exprs args))) =>
          match exprAt? args 0 with
          | some (.unary usp .addrOf (.field fsp (.ident isp "Val") "walkNopol")) =>
              some (usp, fsp, isp)
          | _ => none
      | _ => none
  | _ => none) == some (Span.of 53 67, Span.of 54 67, Span.of 54 57)
#guard (match itemAt? Fixtures.matchedRoot 1 with
  | some (.comptimeBlock _ b) =>
      match stmtAt? b.stmts 0 with
      | some (.exprStmt _ (.builtin _ .exportSymbol (.exprs args))) =>
          match exprAt? args 1 with
          | some (.structLit sp none fields) =>
              match fieldInitAt? fields 0 with
              | some fi =>
                  some (sp, fields.size, fiName fi, fiValue fi)
              | none => none
          | _ => none
      | _ => none
  | _ => none) ==
  some (Span.of 69 95, 1, "name", Expr.stringLit (Span.of 80 92) "walk_nopol")

/-! ## `namedStructInit`, `scalarBranches` -/

#guard (bodyStmts? Fixtures.namedStructInit).map (fun ss => ss.map stmtKind) ==
  some #["letVar", "ret"]
#guard (match bodyStmts? Fixtures.namedStructInit with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.letVar _ "c" none (.structLit _ (some "Ctx") fields)) =>
          some (fields.map fiName, fields.map (fun f => exprKind (fiValue f)))
      | _ => none
  | none => none) == some (#["tw", "win"], #["structLit", "ident"])
#guard (match bodyStmts? Fixtures.namedStructInit with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.letVar _ "c" none (.structLit _ _ fields)) =>
          match fieldInitAt? fields 0 with
          | some fi =>
              match fiValue fi with
              | .structLit _ none inner => some (inner.map fiName)
              | _ => none
          | none => none
      | _ => none
  | none => none) == some #["rec"]

#guard (bodyStmts? Fixtures.scalarBranches).map (fun ss => ss.map stmtKind) ==
  some #["ifThen", "whileLoop", "ret"]
#guard (match bodyStmts? Fixtures.scalarBranches with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.ifThen _ (.bin _ .orOp _ _) (.block _) none) => true
      | _ => false
  | none => false)
#guard (match bodyStmts? Fixtures.scalarBranches with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.ifThen _ (.bin osp .orOp
          (.bin esp .eq (.ident _ "c0") (.charLit _ "-"))
          (.bin asp .andOp
            (.bin gesp .ge (.ident _ "c0") (.charLit _ "0"))
            (.bin lesp .le (.ident _ "c0") (.charLit _ "9")))) _ _) =>
          some (osp, esp, asp, gesp, lesp)
      | _ => none
  | none => none) ==
  some (Span.of 45 82, Span.of 45 54, Span.of 59 82, Span.of 59 68, Span.of 73 82)
#guard (match bodyStmts? Fixtures.scalarBranches with
  | some ss =>
      match stmtAt? ss 1 with
      | some (.whileLoop _ (.bin _ .andOp _ _)
            (.stmt (.assign _ (.ident _ "i") .addEq _)) none) => true
      | _ => false
  | none => false)

/-! ## `typesBeyondRows`: every admitted type constructor -/

#guard (fnOf? Fixtures.typesBeyondRows).map (fun f => (fnParams f).map paramTy) ==
  some #[
    Ty.slice (Span.of 8 18) true (Ty.int (Span.of 16 18) false 8),
    Ty.slice (Span.of 23 27) false (Ty.int (Span.of 25 27) false 8),
    Ty.array (Span.of 32 37) 4 (Ty.int (Span.of 35 37) false 8),
    Ty.manyPtr (Span.of 42 48) false (Ty.int (Span.of 45 48) false 64),
    Ty.ptr (Span.of 53 66) true none (Ty.prim (Span.of 60 66) "Limits"),
    Ty.ptr (Span.of 71 90) true (some (Expr.intLit (Span.of 78 79) 1))
      (Ty.int (Span.of 87 90) false 64),
    Ty.vector (Span.of 95 110) 16 (Ty.int (Span.of 107 109) false 8),
    Ty.int (Span.of 115 118) true 32
  ]
#guard (fnOf? Fixtures.typesBeyondRows).map (fun f => (fnParams f).map paramSpan) ==
  some #[Span.of 5 18, Span.of 20 27, Span.of 29 37, Span.of 39 48,
         Span.of 50 66, Span.of 68 90, Span.of 92 110, Span.of 112 118]
#guard (fnOf? Fixtures.typesBeyondRows).map fnRetTy ==
  some (Ty.prim (Span.of 120 124) "void")
#guard (retOf? Fixtures.typesBeyondRows).map (fun r => (r.1, r.2)) ==
  some (Span.of 127 134, none)

/-! ## Remaining expressions -/

#guard (match retOf? Fixtures.nullCompare with
  | some (sp, some (.bin bsp .ne (.ident _ "p") (.nullLit nsp))) => some (sp, bsp, nsp)
  | _ => none) == some (Span.of 26 43, Span.of 33 42, Span.of 38 42)

#guard (match retOf? Fixtures.sliceRange with
  | some (_, some (.range sp (.ident _ "x") (.intLit _ 0) (.intLit _ 1))) => some sp
  | _ => none) == some (Span.of 28 35)

#guard (match retOf? Fixtures.callExpr with
  | some (_, some (.call sp (.ident _ "g") args)) =>
      some (sp, args.map exprKind)
  | _ => none) == some (Span.of 24 28, #["ident"])

#guard (match bodyStmts? Fixtures.unaryOps with
  | some ss =>
      match stmtAt? ss 0, stmtAt? ss 1, stmtAt? ss 2, stmtAt? ss 3 with
      | some (.letConst _ "a" none (.unary s1 .bitNot (.ident _ "x"))),
        some (.letConst _ "b" none (.unary s2 .neg (.ident _ "x"))),
        some (.letConst _ "c" none (.unary s3 .not (.bin _ .eq (.ident _ "x") (.intLit _ 0)))),
        some (.letConst _ "d" none (.unary s4 .deref (.ident _ "p"))) =>
          some (s1, s2, s3, s4)
      | _, _, _, _ => none
  | none => none) ==
  some (Span.of 37 39, Span.of 51 53, Span.of 65 73, Span.of 86 88)
#guard (bodyStmts? Fixtures.unaryOps).map (fun ss => ss.map stmtKind) ==
  some #["letConst", "letConst", "letConst", "letConst", "ret"]

#guard (match retOf? Fixtures.binaryOps with
  | some (_, some (.bin sp .sub
      (.bin sp2 .add
        (.bin sp3 .bitAnd (.ident _ "x") (.ident _ "y"))
        (.bin sp4 .mul
          (.bin sp5 .shr (.ident _ "x") (.intLit _ 2)) (.intLit _ 3)))
      (.intLit _ 1))) => some (sp, sp2, sp3, sp4, sp5)
  | _ => none) ==
  some (Span.of 35 60, Span.of 35 56, Span.of 35 40, Span.of 45 56, Span.of 45 51)

#guard (match bodyStmts? Fixtures.derefAssign with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.assign sp (.deref dsp (.ident isp "p")) .eq (.ident vsp "v")) =>
          some (sp, dsp, isp, vsp)
      | _ => none
  | none => none) ==
  some (Span.of 27 35, Span.of 27 30, Span.of 27 28, Span.of 33 34)
#guard (bodyStmts? Fixtures.derefAssign).map (fun ss => ss.map (fun s =>
  match s with | .assign _ l _ _ => lvalueKind l | _ => "")) == some #["deref"]

#guard (match bodyStmts? Fixtures.nestedBlockFixture with
  | some ss =>
      match stmtAt? ss 0 with
      | some (.nestedBlock b) => some (b.span, b.stmts.size)
      | _ => none
  | none => none) == some (Span.of 14 30, 1)

/-! ## `topVar`: the top-level mutable declaration -/

#guard (varInfo? Fixtures.topVar).map (fun v => (v.name, v.span, v.isPub, v.ty, v.init)) ==
  some ("counter", Span.of 0 21, false,
        some (Ty.int (Span.of 13 16) false 64), Expr.intLit (Span.of 19 20) 0)
#guard (items Fixtures.topVar).map itemKind == #["varDecl"]

/-! ## Reject corpus: stable code and exact span -/

#guard Fixtures.rejectCorpus.all (fun c =>
  errOf? c.source == some ⟨Span.of c.start c.stop, .forbidden c.form⟩)

#guard (Fixtures.rejectCorpus.map (fun c => c.form.code)).toList ==
  ["E_ENUM", "E_UNION", "E_EXPORT", "E_NOALIAS", "E_FOR", "E_BREAK",
   "E_CONTINUE", "E_TRY", "E_SWITCH", "E_CATCH", "E_ORELSE", "E_DEFER",
   "E_ERRDEFER", "E_ALIGNCAST", "E_OPT_PTR", "E_OPT_SLICE", "E_OPT_TYPE"]

#guard Fixtures.syntaxRejects.all (fun c =>
  errOf? c.source == some ⟨Span.of c.start c.stop, c.kind⟩)

#guard (Fixtures.syntaxRejects.map (fun c => c.kind.code)).toList ==
  ["E_LITERAL", "E_OPERATOR", "E_BUILTIN", "E_CHAIN"]

/-! ## Census: the admitted corpus is the spec's 31-row present set -/

#guard Census.specAdmitted.size == 31
#guard Census.specAbsent.size == 16

#guard (match Census.rowSet Fixtures.admittedCorpus with
  | .ok rows => rows == Census.dedupSorted Census.specAdmitted && rows.size == 31
  | .error _ => false)

#guard (match Census.rowSet Fixtures.admittedCorpus with
  | .ok rows => Census.specAbsent.all (fun r => !(rows.any (fun x => x == r)))
  | .error _ => false)

/- Every absent row's census token appears in the reject corpus. -/
#guard Census.specAbsent.all (fun r =>
  (Census.rowSetLenient Fixtures.rejectSources).any (fun x => x == r))

/- The reported split is exactly the spec's: 31 present, 16 absent. -/
#guard (match Census.rowSet Fixtures.admittedCorpus with
  | .ok rows => rows.size == 31
  | .error _ => false) && Census.specAbsent.size == 16

/- Each admitted row occurs at least once in the corpus. -/
#guard Census.specAdmitted.all (fun r =>
  (Census.rowSetLenient Fixtures.admittedCorpus).any (fun x => x == r))

/-! ## Extended grammar: catch blocks, error patterns, try, index stores, f64 -/

def parseExtOk? (src : String) : Option Module :=
  match parseExt src with
  | .ok m => some m
  | .error _ => none

def extItemAt? (src : String) (i : Nat) : Option Item :=
  match parseExtOk? src with
  | some m =>
      if h : i < m.items.size then some m.items[i] else none
  | none => none

def extFnDecl? (src : String) : Option FnDecl :=
  match extItemAt? src 0 with
  | some (.fnItem f) => some f
  | _ => none

def extFnStmts? (src : String) : Option (Array Stmt) :=
  match extFnDecl? src with
  | some (.mk _ _ _ (some b) _ _ _ _ _) => some b.stmts
  | _ => none

def extStmtAt? (src : String) (i : Nat) : Option Stmt :=
  match extFnStmts? src with
  | some ss => if h : i < ss.size then some ss[i] else none
  | none => none

#guard (match extFnDecl? "fn f(out: *sink.Outcome) void {}\n" with
  | some (.mk _ ps _ _ _ _ _ _ _) =>
      match ps.toList with
      | [.mk _ (.ptr _ false none (.prim _ "sink.Outcome")) _ _] => true
      | _ => false
  | none => false)

#guard (match extStmtAt?
    ("fn f(out: *sink.Outcome) ?*PyObject {\n" ++
     "    return inner() catch |e| {\n" ++
     "        out.status = switch (e) {\n" ++
     "            error.NoMemory => a,\n" ++
     "            error.PyError => b,\n" ++
     "        };\n" ++
     "        return null;\n" ++
     "    };\n" ++
     "}\n") 0 with
  | some (.ret _ (some (.catchBlock _ _ "e" (.mk hs _)))) =>
      match hs.toList with
      | [.assign _ _ .eq (.switchExpr _ _ arms none),
         .ret _ (some (.nullLit _))] =>
          arms.size == 2 &&
            arms.toList.all (fun a =>
              match a with
              | .mk p _ _ | .block p _ _ =>
                  match p with
                  | .errorName _ _ => true
                  | _ => false)
      | _ => false
  | _ => false)

#guard (match extStmtAt?
    ("fn f(e: Fail!void) void {\n" ++
     "    foo() catch |e| switch (e) {\n" ++
     "        error.Refused => {\n" ++
     "            return null;\n" ++
     "        },\n" ++
     "    };\n" ++
     "}\n") 0 with
  | some (.exprStmt _ (.catchExpr _ _ "e"
        (.switchExpr _ (.ident _ "e") arms none))) =>
      match arms.toList with
      | [.block (.errorName _ "Refused") (.mk stmts _) _] => stmts.size == 1
      | _ => false
  | _ => false)

#guard (match extStmtAt?
    ("fn f(value: f64) EncodeError!void {\n" ++
     "    if (self.len >= self.cap) try self.ensure(1);\n" ++
     "    self.base()[self.len] = b;\n" ++
     "    self.len += 1;\n" ++
     "}\n") 0, extStmtAt?
    ("fn f(value: f64) EncodeError!void {\n" ++
     "    if (self.len >= self.cap) try self.ensure(1);\n" ++
     "    self.base()[self.len] = b;\n" ++
     "    self.len += 1;\n" ++
     "}\n") 1 with
  | some (.ifThen _ _ (.stmt (.exprStmt _ (.tryExpr _ _))) none),
    some (.assign _ (.indexExpr _ _ _) .eq _) => true
  | _, _ => false)

#guard (errOf? "fn f() void { for (s) |c| {} }") ==
  some ⟨Span.of 14 17, .forbidden .forKw⟩

#guard (match extStmtAt?
    ("fn f(s: []const u8) void {\n" ++
     "    for (s[0..2]) |c| {\n" ++
     "        use(c);\n" ++
     "    }\n" ++
     "}\n") 0 with
  | some (.sliceFor sp
        (.range rsp (.ident isp "s") (.intLit lsp 0) (.intLit hsp 2))
        "c" (.block (.mk bs _))) =>
      sp == Span.of 31 72 && rsp == Span.of 36 43 && isp == Span.of 36 37 &&
        lsp == Span.of 38 39 && hsp == Span.of 41 42 && bs.size == 1
  | _ => false)

#guard (match parseExt "fn f(s: []const u8) void { for (s) | {} }" with
  | .error e => e.span == Span.of 37 38 &&
      e.kind == .unexpectedToken "identifier" "{"
  | .ok _ => false)

end Tests

end Zjson.JsonSurface.Syntax
