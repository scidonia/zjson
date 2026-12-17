/-
Behavior contract for the elaborator.

Each scenario drives the public entry point `elaborate` on the parsed module
of a source string, or `elaborateFunc` on its single parsed function, and
asserts the whole `Except` value at build time: the exact `ElabError` (kind and
span) for a rejection, or the exact `Core.Func` for an accepted program.

Expected spans are derived from the parsed surface AST (the expression,
statement, lvalue, type, parameter, block, and closing-brace spans), never from
the elaborator's output. Expected values are those the admitted rules state.
Sources live here so the scenarios do not depend on implementation fixtures.
-/

import Zjson.Elab.Basic
import Zjson.Surface.Parser

namespace Zjson.Elab.Tests

/-! ## Conversions and derived spans -/

/-- Convert a surface span to a core span, field for field. -/
def cs (s : Zjson.Surface.Span) : Zjson.Core.Span := ⟨s.start, s.stop⟩

/-- The span from the first range's start to the second range's stop. -/
def jn (a b : Zjson.Core.Span) : Zjson.Core.Span := ⟨a.start, b.stop⟩

/-- Map a surface type to its core type. -/
def cty : Zjson.Surface.Ty → Zjson.Core.Ty
  | .bool _ => .bool
  | .u8 _ => .u8
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .usize _ => .usize
  | .slice _ isConst _ => if isConst then .sliceConstU8 else .sliceU8
  -- Record-node types never occur in the scalar scenarios; they map to the
  -- pointer-width image so this helper remains total over the surface type.
  | .nodePtr _ => .usize
  | .nodeOptPtr _ => .usize

/-! ## Structural equality over core expressions, statements, and functions -/

/-- Structural equality of core expressions. -/
def exprEq : Zjson.Core.Expr → Zjson.Core.Expr → Bool
  | .boolLit s1 b1, .boolLit s2 b2 => s1 == s2 && b1 == b2
  | .u8Lit s1 v1, .u8Lit s2 v2 => s1 == s2 && v1 == v2
  | .u32Lit s1 v1, .u32Lit s2 v2 => s1 == s2 && v1 == v2
  | .u64Lit s1 v1, .u64Lit s2 v2 => s1 == s2 && v1 == v2
  | .usizeLit s1 v1, .usizeLit s2 v2 => s1 == s2 && v1 == v2
  | .local s1 x1 t1, .local s2 x2 t2 => s1 == s2 && x1 == x2 && t1 == t2
  | .cmp s1 o1 a1 b1, .cmp s2 o2 a2 b2 =>
      s1 == s2 && o1 == o2 && exprEq a1 a2 && exprEq b1 b2
  | .addWrap s1 a1 b1, .addWrap s2 a2 b2 => s1 == s2 && exprEq a1 a2 && exprEq b1 b2
  | .add s1 a1 b1, .add s2 a2 b2 => s1 == s2 && exprEq a1 a2 && exprEq b1 b2
  | .sub s1 a1 b1, .sub s2 a2 b2 => s1 == s2 && exprEq a1 a2 && exprEq b1 b2
  | .loadByte s1 r1 i1, .loadByte s2 r2 i2 =>
      s1 == s2 && exprEq r1 r2 && exprEq i1 i2
  | .len s1 r1, .len s2 r2 => s1 == s2 && exprEq r1 r2
  | .coerce s1 c1 e1, .coerce s2 c2 e2 => s1 == s2 && c1 == c2 && exprEq e1 e2
  | .subslice s1 r1 lo1 hi1, .subslice s2 r2 lo2 hi2 =>
      s1 == s2 && exprEq r1 r2 && exprEq lo1 lo2 && exprEq hi1 hi2
  | _, _ => false

/-- Structural equality of core statements. -/
def stmtEq : Zjson.Core.Stmt → Zjson.Core.Stmt → Bool
  | .skip s1, .skip s2 => s1 == s2
  | .seq s1 a1 b1, .seq s2 a2 b2 => s1 == s2 && stmtEq a1 a2 && stmtEq b1 b2
  | .decl s1 m1 x1 t1 i1 b1, .decl s2 m2 x2 t2 i2 b2 =>
      s1 == s2 && m1 == m2 && x1 == x2 && t1 == t2 &&
      exprEq i1 i2 && stmtEq b1 b2
  | .assign s1 x1 r1, .assign s2 x2 r2 => s1 == s2 && x1 == x2 && exprEq r1 r2
  | .store s1 a1 i1 v1, .store s2 a2 i2 v2 =>
      s1 == s2 && exprEq a1 a2 && exprEq i1 i2 && exprEq v1 v2
  | .block s1 b1, .block s2 b2 => s1 == s2 && stmtEq b1 b2
  | .ite s1 c1 t1 e1, .ite s2 c2 t2 e2 =>
      s1 == s2 && exprEq c1 c2 && stmtEq t1 t2 && stmtEq e1 e2
  | .while s1 c1 b1, .while s2 c2 b2 => s1 == s2 && exprEq c1 c2 && stmtEq b1 b2
  | .ret s1 e1, .ret s2 e2 => s1 == s2 && exprEq e1 e2
  | _, _ => false

/-- Structural equality of core parameters. -/
def paramEq (a b : Zjson.Core.Param) : Bool :=
  a.span == b.span && a.id == b.id && a.ty == b.ty

/-- Structural equality of parameter lists. -/
def paramsEq : List Zjson.Core.Param → List Zjson.Core.Param → Bool
  | [], [] => true
  | a :: as, b :: bs => paramEq a b && paramsEq as bs
  | _, _ => false

/-- Structural equality of core functions. -/
def funcEq (a b : Zjson.Core.Func) : Bool :=
  a.span == b.span && a.name == b.name && paramsEq a.params b.params &&
  a.ret == b.ret && stmtEq a.body b.body

/-- Equality of two elaboration results: both accepted with equal terms, or
both rejected with equal errors. -/
def resultEq (a b : Except Zjson.Elab.ElabError Zjson.Core.Func) : Bool :=
  match a, b with
  | .ok x, .ok y => funcEq x y
  | .error x, .error y => x == y
  | _, _ => false

/-! ## Parsing and AST access -/

/-- Whether a source parses. -/
def parses (src : String) : Bool :=
  match Zjson.Surface.parse src with
  | .ok _ => true
  | .error _ => false

/-- The parsed module of a source. Its scenarios assert `parses` first. -/
def parsed (src : String) : Zjson.Surface.Module :=
  match Zjson.Surface.parse src with
  | .ok m => m
  | .error _ => { funcs := #[], span := ⟨0, 0⟩ }

/-- The first parsed function. -/
def f0 (m : Zjson.Surface.Module) : Zjson.Surface.Func :=
  match m.funcs.toList with
  | f :: _ => f
  | [] => ⟨"", #[], .u8 ⟨0, 0⟩, ⟨#[], ⟨0, 0⟩⟩, ⟨0, 0⟩⟩

/-- The second parsed function. -/
def f1 (m : Zjson.Surface.Module) : Zjson.Surface.Func :=
  match m.funcs.toList with
  | _ :: g :: _ => g
  | _ => f0 m

/-- The parsed parameters. -/
def paramList (m : Zjson.Surface.Module) : List Zjson.Surface.Param :=
  (f0 m).params.toList

/-- A parsed parameter by position. -/
def param (m : Zjson.Surface.Module) (i : Nat) : Zjson.Surface.Param :=
  (paramList m).getD i ⟨"", .u8 ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The parsed body statements. -/
def stmtList (m : Zjson.Surface.Module) : List Zjson.Surface.Stmt :=
  (f0 m).body.stmts.toList

/-- A parsed body statement by position. -/
def stmt (m : Zjson.Surface.Module) (i : Nat) : Zjson.Surface.Stmt :=
  (stmtList m).getD i (.ret ⟨0, 0⟩ (.intLit ⟨0, 0⟩ 0))

/-- A statement of a parsed block by position. -/
def blockStmt (b : Zjson.Surface.Block) (i : Nat) : Zjson.Surface.Stmt :=
  b.stmts.toList.getD i (.ret ⟨0, 0⟩ (.intLit ⟨0, 0⟩ 0))

/-! ## Span rules -/

/-- The expression's span. -/
def ee (e : Zjson.Surface.Expr) : Zjson.Core.Span := cs (Zjson.Surface.Expr.span e)

/-- The statement's span; a nested block's span is its block's span. -/
def se (s : Zjson.Surface.Stmt) : Zjson.Core.Span := cs (Zjson.Surface.Stmt.span s)

/-- The assignment target's span. -/
def lv (l : Zjson.Surface.LValue) : Zjson.Core.Span :=
  cs (Zjson.Surface.LValue.span l)

/-- The type's span. -/
def tp (t : Zjson.Surface.Ty) : Zjson.Core.Span := cs (Zjson.Surface.Ty.span t)

/-- The parameter's span. -/
def ps (p : Zjson.Surface.Param) : Zjson.Core.Span := cs p.span

/-- The function body block's span. -/
def mb (m : Zjson.Surface.Module) : Zjson.Core.Span :=
  cs (Zjson.Surface.Block.span (f0 m).body)

/-- A block's closing brace: its last byte. -/
def cb (b : Zjson.Surface.Block) : Zjson.Core.Span :=
  let s := Zjson.Surface.Block.span b
  ⟨s.stop - 1, s.stop⟩

/-! ## AST projectors -/

/-- The value of a return statement. -/
def retExpr : Zjson.Surface.Stmt → Zjson.Surface.Expr
  | .ret _ e => e
  | _ => .intLit ⟨0, 0⟩ 0

/-- The initializer of a declaration. -/
def initExpr : Zjson.Surface.Stmt → Zjson.Surface.Expr
  | .letConst _ _ _ e => e
  | .letVar _ _ _ e => e
  | _ => .intLit ⟨0, 0⟩ 0

/-- The annotation of a declaration. -/
def initTy : Zjson.Surface.Stmt → Zjson.Surface.Ty
  | .letConst _ _ (some t) _ => t
  | .letVar _ _ (some t) _ => t
  | _ => .u8 ⟨0, 0⟩

/-- The target of an assignment statement. -/
def assignLv : Zjson.Surface.Stmt → Zjson.Surface.LValue
  | .assign _ l _ => l
  | _ => .local ⟨0, 0⟩ ""

/-- The value of an assignment statement. -/
def assignVal : Zjson.Surface.Stmt → Zjson.Surface.Expr
  | .assign _ _ e => e
  | _ => .intLit ⟨0, 0⟩ 0

/-- The condition of an `if` or `while` statement. -/
def condExpr : Zjson.Surface.Stmt → Zjson.Surface.Expr
  | .ifThen _ c _ _ => c
  | .whileLoop _ c _ => c
  | _ => .intLit ⟨0, 0⟩ 0

/-- The then branch of an `if` statement. -/
def thenBlock : Zjson.Surface.Stmt → Zjson.Surface.Block
  | .ifThen _ _ t _ => t
  | _ => ⟨#[], ⟨0, 0⟩⟩

/-- The body of a `while` statement. -/
def whileBlock : Zjson.Surface.Stmt → Zjson.Surface.Block
  | .whileLoop _ _ b => b
  | _ => ⟨#[], ⟨0, 0⟩⟩

/-- The block of a nested block statement. -/
def nestedBlock : Zjson.Surface.Stmt → Zjson.Surface.Block
  | .nestedBlock b => b
  | _ => ⟨#[], ⟨0, 0⟩⟩

/-- The base of a byte store target. -/
def lvBase : Zjson.Surface.LValue → Zjson.Surface.Expr
  | .byteStore _ b _ => b
  | _ => .intLit ⟨0, 0⟩ 0

/-- The index of a byte store target. -/
def lvIdx : Zjson.Surface.LValue → Zjson.Surface.Expr
  | .byteStore _ _ i => i
  | _ => .intLit ⟨0, 0⟩ 0

/-- The left operand of a binary expression. -/
def binL : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .bin _ _ l _ => l
  | _ => .intLit ⟨0, 0⟩ 0

/-- The right operand of a binary expression. -/
def binR : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .bin _ _ _ r => r
  | _ => .intLit ⟨0, 0⟩ 0

/-- The receiver of an index expression. -/
def idxRecv : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .index _ r _ => r
  | _ => .intLit ⟨0, 0⟩ 0

/-- The index of an index expression. -/
def idxIdx : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .index _ _ i => i
  | _ => .intLit ⟨0, 0⟩ 0

/-- The receiver of a `.len` expression. -/
def lenRecv : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .len _ r => r
  | _ => .intLit ⟨0, 0⟩ 0

/-- The receiver of a subslicing expression. -/
def subRecv : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .subslice _ r _ _ => r
  | _ => .intLit ⟨0, 0⟩ 0

/-- The low endpoint of a subslicing expression. -/
def subLo : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .subslice _ _ lo _ => lo
  | _ => .intLit ⟨0, 0⟩ 0

/-- The high endpoint of a subslicing expression. -/
def subHi : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .subslice _ _ _ hi => hi
  | _ => .intLit ⟨0, 0⟩ 0

/-- The operand of an `@as` expression. -/
def asInner : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .ascribe _ _ e => e
  | _ => .intLit ⟨0, 0⟩ 0

/-- The operand of an `@intCast` expression. -/
def castInner : Zjson.Surface.Expr → Zjson.Surface.Expr
  | .intCast _ e => e
  | _ => .intLit ⟨0, 0⟩ 0

/-! ## Expected-value builders -/

/-- A parameter at position `i`, identified by its source position. -/
def coreParam (m : Zjson.Surface.Module) (i : Nat) : Zjson.Core.Param :=
  ⟨ps (param m i), i, cty (param m i).ty⟩

/-- The expected function of a module: signature from the parsed AST, body
given by the scenario. -/
def mkFunc (m : Zjson.Surface.Module) (params : List Zjson.Core.Param)
    (body : Zjson.Core.Stmt) : Zjson.Core.Func :=
  { span := cs (f0 m).span, name := (f0 m).name, params := params,
    ret := cty (f0 m).retTy, body := body }

/-- The body of a function whose only statement is a `return`. -/
def retOnlyBody (m : Zjson.Surface.Module) (value : Zjson.Core.Expr) :
    Zjson.Core.Stmt :=
  let s := stmt m 0
  .block (mb m) (.seq (jn (se s) (mb m)) (.ret (se s) value) (.skip (mb m)))

/-- The body of a function that declares one local and returns. -/
def declRetBody (m : Zjson.Surface.Module) (id : Zjson.Core.LocalId)
    (mt : Zjson.Core.Mutability) (ty : Zjson.Core.Ty)
    (init value : Zjson.Core.Expr) : Zjson.Core.Stmt :=
  let d := stmt m 0
  let r := stmt m 1
  .block (mb m) (.decl (se d) mt id ty init
    (.seq (jn (se r) (mb m)) (.ret (se r) value) (.skip (mb m))))

/-- An error value at a span. -/
def errAt (sp : Zjson.Core.Span) (k : Zjson.Elab.ElabErrorKind) :
    Zjson.Elab.ElabError := ⟨sp, k⟩

/-! ## SC01: the demo kernel elaborates to its exact core term -/

/-- The handoff §5 demo kernel. -/
def sc01Src : String :=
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

/-- The expected core term of the demo kernel, every span from the parsed AST. -/
def sc01Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let f := f0 m
  let sI := stmt m 0
  let sK := stmt m 1
  let sW := stmt m 2
  let sR := stmt m 3
  let wb := whileBlock sW
  let sB := blockStmt wb 0
  let sIf := blockStmt wb 1
  let sAI := blockStmt wb 2
  let tb := thenBlock sIf
  let sStore := blockStmt tb 0
  let sAK := blockStmt tb 1
  let MB := mb m
  let WB := cs (Zjson.Surface.Block.span wb)
  let TB := cs (Zjson.Surface.Block.span tb)
  let initI := initExpr sI
  let initK := initExpr sK
  let condW := condExpr sW
  let iW := binL condW
  let lenW := binR condW
  let srcW := lenRecv lenW
  let retK := retExpr sR
  let initB := initExpr sB
  let loadSrc := idxRecv initB
  let loadIdx := idxIdx initB
  let condIf := condExpr sIf
  let bIf := binL condIf
  let zeroIf := binR condIf
  let stLv := assignLv sStore
  let stBase := lvBase stLv
  let stIdx := lvIdx stLv
  let stVal := assignVal sStore
  let binK := assignVal sAK
  let kL := binL binK
  let kR := binR binK
  let binI := assignVal sAI
  let iL := binL binI
  let iR := binR binI
  let retSeq : Zjson.Core.Stmt :=
    .seq (jn (se sR) MB) (.ret (se sR) (.local (ee retK) 3 .usize)) (.skip MB)
  let whileCond : Zjson.Core.Expr :=
    .cmp (ee condW) .lt (.local (ee iW) 2 .usize)
      (.len (ee lenW) (.local (ee srcW) 0 .sliceConstU8))
  let assignK : Zjson.Core.Stmt :=
    .assign (se sAK) 3
      (.add (ee binK) (.local (ee kL) 3 .usize) (.usizeLit (ee kR) 1))
  let innerK : Zjson.Core.Stmt := .seq (jn (se sAK) TB) assignK (.skip TB)
  let storeN : Zjson.Core.Stmt :=
    .store (se sStore) (.local (ee stBase) 1 .sliceU8)
      (.local (ee stIdx) 3 .usize) (.local (ee stVal) 4 .u8)
  let thenStmt : Zjson.Core.Stmt :=
    .block TB (.seq (jn (se sStore) TB) storeN innerK)
  let iteN : Zjson.Core.Stmt :=
    .ite (se sIf)
      (.cmp (ee condIf) .ne (.local (ee bIf) 4 .u8) (.u8Lit (ee zeroIf) 0))
      thenStmt (.skip (se sIf))
  let assignI : Zjson.Core.Stmt :=
    .assign (se sAI) 2
      (.add (ee binI) (.local (ee iL) 2 .usize) (.usizeLit (ee iR) 1))
  let innerI : Zjson.Core.Stmt := .seq (jn (se sAI) WB) assignI (.skip WB)
  let ifSeq : Zjson.Core.Stmt := .seq (jn (se sIf) WB) iteN innerI
  let declB : Zjson.Core.Stmt :=
    .decl (se sB) .const 4 .u8
      (.loadByte (ee initB) (.local (ee loadSrc) 0 .sliceConstU8)
        (.local (ee loadIdx) 2 .usize)) ifSeq
  let whileBody : Zjson.Core.Stmt := .block WB declB
  let whileN : Zjson.Core.Stmt := .while (se sW) whileCond whileBody
  let outerSeq : Zjson.Core.Stmt := .seq (jn (se sW) MB) whileN retSeq
  let body : Zjson.Core.Stmt :=
    .block MB
      (.decl (se sI) .var 2 .usize (.usizeLit (ee initI) 0)
        (.decl (se sK) .var 3 .usize (.usizeLit (ee initK) 0) outerSeq))
  { span := cs f.span, name := f.name,
    params := [⟨ps (param m 0), 0, cty (param m 0).ty⟩,
               ⟨ps (param m 1), 1, cty (param m 1).ty⟩],
    ret := cty f.retTy, body := body }

#guard parses sc01Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc01Src))
  (.ok (sc01Expected (parsed sc01Src)))
#guard resultEq (Zjson.Elab.elaborateFunc (f0 (parsed sc01Src)))
  (.ok (sc01Expected (parsed sc01Src)))
#guard (match Zjson.Elab.elaborate (parsed sc01Src) with
  | .ok f => Zjson.Core.Func.wf f
  | .error _ => false)
#guard Zjson.Core.Func.wf (sc01Expected (parsed sc01Src))

/-! ## SC02–SC15: admitted coercions and result-rule sites -/

def sc02Src : String := "fn f(x: u8) u32 { return x; }"
def sc02Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let x := retExpr (stmt m 0)
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.coerce (ee x) .u8ToU32 (.local (ee x) 0 .u8)))
#guard parses sc02Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc02Src))
  (.ok (sc02Expected (parsed sc02Src)))

def sc03Src : String := "fn f(x: u8) u64 { const y: u64 = x; return y; }"
def sc03Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let x := initExpr (stmt m 0)
  let y := retExpr (stmt m 1)
  mkFunc m [coreParam m 0]
    (declRetBody m 1 .const .u64
      (.coerce (ee x) .u8ToU64 (.local (ee x) 0 .u8))
      (.local (ee y) 1 .u64))
#guard parses sc03Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc03Src))
  (.ok (sc03Expected (parsed sc03Src)))

def sc04Src : String := "fn f(s: []u8, i: u8) u8 { return s[i]; }"
def sc04Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let s := idxRecv e
  let i := idxIdx e
  mkFunc m [coreParam m 0, coreParam m 1]
    (retOnlyBody m (.loadByte (ee e) (.local (ee s) 0 .sliceU8)
      (.coerce (ee i) .u8ToUsize (.local (ee i) 1 .u8))))
#guard parses sc04Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc04Src))
  (.ok (sc04Expected (parsed sc04Src)))

def sc05Src : String := "fn f(a: u32) u64 { var y: u64 = 0; y = a; return y; }"
def sc05Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let d := stmt m 0
  let aSt := stmt m 1
  let r := stmt m 2
  let lit := initExpr d
  let a := assignVal aSt
  let y := retExpr r
  let MB := mb m
  let retSeq : Zjson.Core.Stmt :=
    .seq (jn (se r) MB) (.ret (se r) (.local (ee y) 1 .u64)) (.skip MB)
  let body : Zjson.Core.Stmt :=
    .block MB
      (.decl (se d) .var 1 .u64 (.u64Lit (ee lit) 0)
        (.seq (jn (se aSt) MB)
          (.assign (se aSt) 1 (.coerce (ee a) .u32ToU64 (.local (ee a) 0 .u32)))
          retSeq))
  mkFunc m [coreParam m 0] body
#guard parses sc05Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc05Src))
  (.ok (sc05Expected (parsed sc05Src)))

def sc06Src : String :=
  "fn f(s: []u8, n: u32) usize { const t = s[0..n]; return t.len; }"
def sc06Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let sub := initExpr (stmt m 0)
  let s := subRecv sub
  let lo := subLo sub
  let hi := subHi sub
  let t := retExpr (stmt m 1)
  let tRecv := lenRecv t
  let init : Zjson.Core.Expr :=
    .subslice (ee sub) (.local (ee s) 0 .sliceU8) (.usizeLit (ee lo) 0)
      (.coerce (ee hi) .u32ToUsize (.local (ee hi) 1 .u32))
  mkFunc m [coreParam m 0, coreParam m 1]
    (declRetBody m 2 .const .sliceU8 init
      (.len (ee t) (.local (ee tRecv) 2 .sliceU8)))
#guard parses sc06Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc06Src))
  (.ok (sc06Expected (parsed sc06Src)))

def sc07Src : String := "fn f(x: u64) usize { return @as(usize, x); }"
def sc07Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let x := asInner e
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.coerce (ee e) .u64ToUsize (.local (ee x) 0 .u64)))
#guard parses sc07Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc07Src))
  (.ok (sc07Expected (parsed sc07Src)))

def sc08Src : String := "fn f(x: usize) u64 { return @as(u64, x); }"
def sc08Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let x := asInner e
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.coerce (ee e) .usizeToU64 (.local (ee x) 0 .usize)))
#guard parses sc08Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc08Src))
  (.ok (sc08Expected (parsed sc08Src)))

def sc09Src : String :=
  "fn f(x: []u8) usize { const y: []const u8 = x; return y.len; }"
def sc09Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let x := initExpr (stmt m 0)
  let t := retExpr (stmt m 1)
  let y := lenRecv t
  mkFunc m [coreParam m 0]
    (declRetBody m 1 .const .sliceConstU8
      (.coerce (ee x) .sliceU8ToConst (.local (ee x) 0 .sliceU8))
      (.len (ee t) (.local (ee y) 1 .sliceConstU8)))
#guard parses sc09Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc09Src))
  (.ok (sc09Expected (parsed sc09Src)))

def sc10Src : String := "fn f(x: u8) u8 { return x; }"
def sc10Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let x := retExpr (stmt m 0)
  mkFunc m [coreParam m 0] (retOnlyBody m (.local (ee x) 0 .u8))
#guard parses sc10Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc10Src))
  (.ok (sc10Expected (parsed sc10Src)))

def sc11Src : String := "fn f() u8 { return 255; }"
def sc11Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  mkFunc m [] (retOnlyBody m (.u8Lit (ee e) 255))
#guard parses sc11Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc11Src))
  (.ok (sc11Expected (parsed sc11Src)))

def sc12Src : String := "fn f(x: u8) u32 { return @intCast(x); }"
def sc12Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let x := castInner e
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.coerce (ee e) .u8ToU32 (.local (ee x) 0 .u8)))
#guard parses sc12Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc12Src))
  (.ok (sc12Expected (parsed sc12Src)))

def sc13Src : String := "fn f(a: u8, b: u32) u32 { return a + b; }"
def sc13Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let a := binL e
  let b := binR e
  mkFunc m [coreParam m 0, coreParam m 1]
    (retOnlyBody m (.add (ee e) (.coerce (ee a) .u8ToU32 (.local (ee a) 0 .u8))
      (.local (ee b) 1 .u32)))
#guard parses sc13Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc13Src))
  (.ok (sc13Expected (parsed sc13Src)))

def sc14Src : String := "fn f(s: []u8) u32 { return s[0]; }"
def sc14Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let s := idxRecv e
  let i := idxIdx e
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.coerce (ee e) .u8ToU32
      (.loadByte (ee e) (.local (ee s) 0 .sliceU8) (.usizeLit (ee i) 0))))
#guard parses sc14Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc14Src))
  (.ok (sc14Expected (parsed sc14Src)))

def sc15Src : String :=
  "fn f(s: []u8) usize { const t: []const u8 = s[0..1]; return t.len; }"
def sc15Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let sub := initExpr (stmt m 0)
  let s := subRecv sub
  let lo := subLo sub
  let hi := subHi sub
  let t := retExpr (stmt m 1)
  let tRecv := lenRecv t
  let init : Zjson.Core.Expr :=
    .coerce (ee sub) .sliceU8ToConst
      (.subslice (ee sub) (.local (ee s) 0 .sliceU8) (.usizeLit (ee lo) 0)
        (.usizeLit (ee hi) 1))
  mkFunc m [coreParam m 0]
    (declRetBody m 1 .const .sliceConstU8 init
      (.len (ee t) (.local (ee tRecv) 1 .sliceConstU8)))
#guard parses sc15Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc15Src))
  (.ok (sc15Expected (parsed sc15Src)))

/-! ## SC16–SC28: rejected coercions and mixed operands -/

def sc16Src : String := "fn f(x: u32) u8 { return x; }"
def sc16Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .u32 .u8)
#guard parses sc16Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc16Src))
  (.error (sc16Expected (parsed sc16Src)))

def sc17Src : String := "fn f(x: u64) u32 { return x; }"
def sc17Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .u64 .u32)
#guard parses sc17Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc17Src))
  (.error (sc17Expected (parsed sc17Src)))

def sc18Src : String := "fn f(x: usize) u8 { return x; }"
def sc18Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .usize .u8)
#guard parses sc18Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc18Src))
  (.error (sc18Expected (parsed sc18Src)))

def sc19Src : String :=
  "fn f(x: []const u8) usize { var y: []u8 = x; return 0; }"
def sc19Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (initExpr (stmt m 0))) (.coercionRejected .sliceConstU8 .sliceU8)
#guard parses sc19Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc19Src))
  (.error (sc19Expected (parsed sc19Src)))

def sc20Src : String := "fn f(b: bool) u8 { return b; }"
def sc20Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .bool .u8)
#guard parses sc20Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc20Src))
  (.error (sc20Expected (parsed sc20Src)))

def sc21Src : String := "fn f(x: u8) bool { return x; }"
def sc21Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .u8 .bool)
#guard parses sc21Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc21Src))
  (.error (sc21Expected (parsed sc21Src)))

def sc22Src : String := "fn f(s: []const u8) u8 { return s; }"
def sc22Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .sliceConstU8 .u8)
#guard parses sc22Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc22Src))
  (.error (sc22Expected (parsed sc22Src)))

def sc23Src : String :=
  "fn f(x: u8) usize { var y: []u8 = x; return 0; }"
def sc23Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (initExpr (stmt m 0))) (.coercionRejected .u8 .sliceU8)
#guard parses sc23Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc23Src))
  (.error (sc23Expected (parsed sc23Src)))

def sc24Src : String := "fn f() u8 { return 256; }"
def sc24Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.literalOutOfRange 256 .u8)
#guard parses sc24Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc24Src))
  (.error (sc24Expected (parsed sc24Src)))

def sc25Src : String := "fn f() usize { return 18446744073709551616; }"
def sc25Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0)))
    (.literalOutOfRange 18446744073709551616 .usize)
#guard parses sc25Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc25Src))
  (.error (sc25Expected (parsed sc25Src)))

def sc26Src : String := "fn f(a: u64, b: usize) usize { return a + b; }"
def sc26Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.typeMismatch .u64 .usize)
#guard parses sc26Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc26Src))
  (.error (sc26Expected (parsed sc26Src)))

def sc27Src : String := "fn f(a: u64, b: usize) bool { return a < b; }"
def sc27Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.typeMismatch .u64 .usize)
#guard parses sc27Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc27Src))
  (.error (sc27Expected (parsed sc27Src)))

def sc28Src : String := "fn f(x: u32) u8 { return @intCast(x); }"
def sc28Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.coercionRejected .u32 .u8)
#guard parses sc28Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc28Src))
  (.error (sc28Expected (parsed sc28Src)))

/-! ## SC29–SC42: ill-typed and admitted writes -/

def sc29Src : String :=
  "fn f(s: []const u8, i: usize, v: u8) usize { s[i] = v; return 0; }"
def sc29Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 0))) .readonlyStore
#guard parses sc29Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc29Src))
  (.error (sc29Expected (parsed sc29Src)))

def sc30Src : String :=
  "fn f(s: []u8, i: usize, v: u8) usize { const t: []const u8 = s; t[i] = v; return 0; }"
def sc30Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 1))) .readonlyStore
#guard parses sc30Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc30Src))
  (.error (sc30Expected (parsed sc30Src)))

def sc31Src : String := "fn f() u8 { const c: u8 = 0; c = 1; return c; }"
def sc31Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 1))) (.immutableWrite "c")
#guard parses sc31Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc31Src))
  (.error (sc31Expected (parsed sc31Src)))

def sc32Src : String := "fn f(x: u8) u8 { x = 1; return x; }"
def sc32Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 0))) (.immutableWrite "x")
#guard parses sc32Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc32Src))
  (.error (sc32Expected (parsed sc32Src)))

def sc33Src : String := "fn f(s: []u8, b: bool) usize { s[0] = b; return 0; }"
def sc33Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (assignVal (stmt m 0))) (.coercionRejected .bool .u8)
#guard parses sc33Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc33Src))
  (.error (sc33Expected (parsed sc33Src)))

def sc34Src : String := "fn f(s: []u8, x: u32) usize { s[0] = x; return 0; }"
def sc34Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (assignVal (stmt m 0))) (.coercionRejected .u32 .u8)
#guard parses sc34Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc34Src))
  (.error (sc34Expected (parsed sc34Src)))

def sc35Src : String := "fn f(s: []u8) usize { s[0] = 300; return 0; }"
def sc35Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (assignVal (stmt m 0))) (.literalOutOfRange 300 .u8)
#guard parses sc35Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc35Src))
  (.error (sc35Expected (parsed sc35Src)))

def sc36Src : String := "fn f(s: []u8, t: []u8) usize { s[0] = t; return 0; }"
def sc36Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (assignVal (stmt m 0))) (.coercionRejected .sliceU8 .u8)
#guard parses sc36Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc36Src))
  (.error (sc36Expected (parsed sc36Src)))

def sc37Src : String := "fn f(s: []u8, b: bool) usize { s[b] = 0; return 0; }"
def sc37Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (lvIdx (assignLv (stmt m 0)))) (.coercionRejected .bool .usize)
#guard parses sc37Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc37Src))
  (.error (sc37Expected (parsed sc37Src)))

def sc38Src : String := "fn f(s: []u8, t: []u8) usize { s[t] = 0; return 0; }"
def sc38Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (lvIdx (assignLv (stmt m 0)))) (.coercionRejected .sliceU8 .usize)
#guard parses sc38Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc38Src))
  (.error (sc38Expected (parsed sc38Src)))

def sc39Src : String :=
  "fn f(s: []u8) usize { s[18446744073709551616] = 0; return 0; }"
def sc39Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (lvIdx (assignLv (stmt m 0))))
    (.literalOutOfRange 18446744073709551616 .usize)
#guard parses sc39Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc39Src))
  (.error (sc39Expected (parsed sc39Src)))

def sc40Src : String :=
  "fn f(s: []u8, k: usize, i: usize, v: u8) usize { s[0..k][i] = v; return 0; }"
def sc40Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 0))) .nonStoreTarget
#guard parses sc40Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc40Src))
  (.error (sc40Expected (parsed sc40Src)))

def sc41Src : String := "fn f(x: u8, i: usize, v: u8) u8 { x[i] = v; return x; }"
def sc41Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (lv (assignLv (stmt m 0))) .nonStoreTarget
#guard parses sc41Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc41Src))
  (.error (sc41Expected (parsed sc41Src)))

def sc42Src : String :=
  "fn f(s: []u8, i: usize, v: u8) usize { s[i] = v; return 0; }"
def sc42Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let a := stmt m 0
  let r := stmt m 1
  let base := lvBase (assignLv a)
  let idx := lvIdx (assignLv a)
  let val := assignVal a
  let zero := retExpr r
  let MB := mb m
  let retSeq : Zjson.Core.Stmt :=
    .seq (jn (se r) MB) (.ret (se r) (.usizeLit (ee zero) 0)) (.skip MB)
  let storeN : Zjson.Core.Stmt :=
    .store (se a) (.local (ee base) 0 .sliceU8) (.local (ee idx) 1 .usize)
      (.local (ee val) 2 .u8)
  mkFunc m [coreParam m 0, coreParam m 1, coreParam m 2]
    (.block MB (.seq (jn (se a) MB) storeN retSeq))
#guard parses sc42Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc42Src))
  (.ok (sc42Expected (parsed sc42Src)))

/-! ## SC43–SC60: names, literals, results, termination, conditions -/

def sc43Src : String := "fn f() u8 { return z; }"
def sc43Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (retExpr (stmt m 0))) (.unboundName "z")
#guard parses sc43Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc43Src))
  (.error (sc43Expected (parsed sc43Src)))

def sc44Src : String :=
  "fn f() u8 { const a: u8 = 0; const a: u8 = 1; return a; }"
def sc44Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (se (stmt m 1)) (.duplicateBinding "a")
#guard parses sc44Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc44Src))
  (.error (sc44Expected (parsed sc44Src)))

def sc45Src : String := "fn f(x: u8, x: u8) u8 { return x; }"
def sc45Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ps (param m 1)) (.duplicateBinding "x")
#guard parses sc45Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc45Src))
  (.error (sc45Expected (parsed sc45Src)))

/-! ### SC46–SC49: the retained reserved-binding guard on a hand-built module

The parser rejects every reserved spelling at an identifier position, so no
source string reaches the elaborator with such a binding. These scenarios build
the surface module directly, with the binding and statement spans defined here,
to exercise `elaborate`'s retained `reservedBinding` guard for a caller that
does not go through `parse`. -/

/-- A one-function module whose body declares `const <name>: u8 = 0;` at
`bindSpan` and then returns. -/
def reservedBindingModule (name : String) (bindSpan : Zjson.Surface.Span) :
    Zjson.Surface.Module :=
  { funcs := #[
      { name := "f", params := #[],
        retTy := .u8 ⟨0, 2⟩,
        body := .mk #[
          .letConst bindSpan name (some (.u8 ⟨0, 2⟩)) (.intLit ⟨0, 1⟩ 0),
          .ret ⟨21, 30⟩ (.intLit ⟨0, 1⟩ 0)] ⟨0, 30⟩,
        span := ⟨0, 30⟩ } ],
    span := ⟨0, 30⟩ }

def sc46BindingSpan : Zjson.Surface.Span := ⟨18, 21⟩
def sc47BindingSpan : Zjson.Surface.Span := ⟨18, 21⟩
def sc48BindingSpan : Zjson.Surface.Span := ⟨18, 23⟩
def sc49BindingSpan : Zjson.Surface.Span := ⟨18, 26⟩

#guard resultEq (Zjson.Elab.elaborate (reservedBindingModule "u64" sc46BindingSpan))
  (.error (errAt (cs sc46BindingSpan) (.reservedBinding "u64")))

#guard resultEq (Zjson.Elab.elaborate (reservedBindingModule "u16" sc47BindingSpan))
  (.error (errAt (cs sc47BindingSpan) (.reservedBinding "u16")))

#guard resultEq (Zjson.Elab.elaborate (reservedBindingModule "isize" sc48BindingSpan))
  (.error (errAt (cs sc48BindingSpan) (.reservedBinding "isize")))

#guard resultEq (Zjson.Elab.elaborate (reservedBindingModule "volatile" sc49BindingSpan))
  (.error (errAt (cs sc49BindingSpan) (.reservedBinding "volatile")))

def sc50Src : String := "fn f(x: u8) u8 { const x: u8 = 0; return x; }"
def sc50Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (se (stmt m 0)) (.duplicateBinding "x")
#guard parses sc50Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc50Src))
  (.error (sc50Expected (parsed sc50Src)))

def sc51Src : String := "fn f() usize { const x = 1; return x; }"
def sc51Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (initExpr (stmt m 0))) .literalNeedsType
#guard parses sc51Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc51Src))
  (.error (sc51Expected (parsed sc51Src)))

def sc52Src : String := "fn f() bool { const x: bool = 1; return x; }"
def sc52Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (initExpr (stmt m 0))) (.literalAtNonInteger .bool)
#guard parses sc52Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc52Src))
  (.error (sc52Expected (parsed sc52Src)))

def sc53Src : String := "fn f(x: []u8) []u8 { return x; }"
def sc53Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (tp (f0 m).retTy) (.nonScalarResult .sliceU8)
#guard parses sc53Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc53Src))
  (.error (sc53Expected (parsed sc53Src)))

def sc54Src : String := "fn f() u8 { return 0; } fn g() u8 { return 0; }"
def sc54Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (cs (f1 m).span) .multipleFunctions
#guard parses sc54Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc54Src))
  (.error (sc54Expected (parsed sc54Src)))

def sc55Src : String := ""
def sc55Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (cs m.span) .noFunction
#guard parses sc55Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc55Src))
  (.error (sc55Expected (parsed sc55Src)))

def sc56Src : String := "fn f(c: bool) u8 { if (c) { return 0; } }"
def sc56Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (cb (f0 m).body) .nonTerminatingBody
#guard parses sc56Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc56Src))
  (.error (sc56Expected (parsed sc56Src)))

def sc57Src : String := "fn f() u8 { while (true) { } }"
def sc57Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (cb (f0 m).body) .nonTerminatingBody
#guard parses sc57Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc57Src))
  (.error (sc57Expected (parsed sc57Src)))

def sc58Src : String := "fn f(x: u8) u8 { const y = @intCast(x); return y; }"
def sc58Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (initExpr (stmt m 0))) .castNeedsExpected
#guard parses sc58Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc58Src))
  (.error (sc58Expected (parsed sc58Src)))

def sc59Src : String := "fn f(x: u8) u8 { if (x) { } return x; }"
def sc59Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (condExpr (stmt m 0))) (.typeMismatch .bool .u8)
#guard parses sc59Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc59Src))
  (.error (sc59Expected (parsed sc59Src)))

def sc60Src : String := "fn f(x: u8) u8 { return x[0]; }"
def sc60Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (idxRecv (retExpr (stmt m 0)))) (.operandNotAdmitted .slice .u8)
#guard parses sc60Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc60Src))
  (.error (sc60Expected (parsed sc60Src)))

/-! ## SC61–SC64: chained postfix and an empty nested block -/

def sc61Src : String := "fn f(x: []u8) usize { return x[0..1].len; }"
def sc61Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let sub := lenRecv e
  let x := subRecv sub
  let lo := subLo sub
  let hi := subHi sub
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.len (ee e)
      (.subslice (ee sub) (.local (ee x) 0 .sliceU8) (.usizeLit (ee lo) 0)
        (.usizeLit (ee hi) 1))))
#guard parses sc61Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc61Src))
  (.ok (sc61Expected (parsed sc61Src)))

def sc62Src : String := "fn f(y: []u8) u8 { return y[0..1][0]; }"
def sc62Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let e := retExpr (stmt m 0)
  let sub := idxRecv e
  let z := idxIdx e
  let y := subRecv sub
  let lo := subLo sub
  let hi := subHi sub
  mkFunc m [coreParam m 0]
    (retOnlyBody m (.loadByte (ee e)
      (.subslice (ee sub) (.local (ee y) 0 .sliceU8) (.usizeLit (ee lo) 0)
        (.usizeLit (ee hi) 1))
      (.usizeLit (ee z) 0)))
#guard parses sc62Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc62Src))
  (.ok (sc62Expected (parsed sc62Src)))

def sc63Src : String := "fn f(x: []u8) usize { return x.len.len; }"
def sc63Expected (m : Zjson.Surface.Module) : Zjson.Elab.ElabError :=
  errAt (ee (lenRecv (retExpr (stmt m 0)))) (.operandNotAdmitted .slice .usize)
#guard parses sc63Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc63Src))
  (.error (sc63Expected (parsed sc63Src)))

def sc64Src : String := "fn f() usize { { } return 0; }"
def sc64Expected (m : Zjson.Surface.Module) : Zjson.Core.Func :=
  let s0 := stmt m 0
  let r := stmt m 1
  let b := nestedBlock s0
  let BB := cs (Zjson.Surface.Block.span b)
  let zero := retExpr r
  let MB := mb m
  let retSeq : Zjson.Core.Stmt :=
    .seq (jn (se r) MB) (.ret (se r) (.usizeLit (ee zero) 0)) (.skip MB)
  let nested : Zjson.Core.Stmt := .block BB (.skip BB)
  mkFunc m [] (.block MB (.seq (jn (se s0) MB) nested retSeq))
#guard parses sc64Src
#guard resultEq (Zjson.Elab.elaborate (parsed sc64Src))
  (.ok (sc64Expected (parsed sc64Src)))

end Zjson.Elab.Tests
