/-
The resolved surface IR for the extended denotation and its map to the
extended core.

`SExpr` and `SStmt` are the extended fragment's surface forms after name
resolution and typing. A local carries the identifier and type the extended
core entry binds, so `toEExpr`/`toEStmt` only convert spans and constructors.
The surface body and the extended core body therefore describe the same
program; the difference is the machine that executes it.
-/

import Zjson.Core.Basic
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.Surface.Span

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core (Ty LocalId Mutability CmpOp Coercion Param)
open Zjson.Surface (Span)

/-- Convert a surface span to a core span: the same half-open byte range. -/
def toCoreSpan (s : Span) : Zjson.Core.Span := ⟨s.start, s.stop⟩

/-- A resolved surface expression. -/
inductive SExpr where
  | boolLit  (span : Span) (b : Bool)
  | u8Lit    (span : Span) (v : UInt8)
  | u32Lit   (span : Span) (v : UInt32)
  | u64Lit   (span : Span) (v : UInt64)
  | usizeLit (span : Span) (v : UInt64)
  | local    (span : Span) (x : LocalId) (ty : Ty)
  | cmp      (span : Span) (op : CmpOp) (a b : SExpr)
  | addWrap  (span : Span) (a b : SExpr)
  | add      (span : Span) (a b : SExpr)
  | sub      (span : Span) (a b : SExpr)
  | bitOr    (span : Span) (a b : SExpr)
  | shl      (span : Span) (a b : SExpr)
  | andE     (span : Span) (a b : SExpr)
  | orE      (span : Span) (a b : SExpr)
  | notE     (span : Span) (e : SExpr)
  | loadByte (span : Span) (s i : SExpr)
  | len      (span : Span) (s : SExpr)
  | coerce   (span : Span) (c : Coercion) (e : SExpr)
  | subslice (span : Span) (s lo hi : SExpr)
  | addPtr   (span : Span) (p i : SExpr)
  | subPtr   (span : Span) (p i : SExpr)
  | ptrLoad  (span : Span) (p i : SExpr)
  | derefPtr (span : Span) (p : SExpr)
deriving Repr

namespace SExpr

/-- The source span of a resolved expression. -/
def span : SExpr → Span
  | .boolLit s _ => s
  | .u8Lit s _ => s
  | .u32Lit s _ => s
  | .u64Lit s _ => s
  | .usizeLit s _ => s
  | .local s _ _ => s
  | .cmp s _ _ _ => s
  | .addWrap s _ _ => s
  | .add s _ _ => s
  | .sub s _ _ => s
  | .bitOr s _ _ => s
  | .shl s _ _ => s
  | .andE s _ _ => s
  | .orE s _ _ => s
  | .notE s _ => s
  | .loadByte s _ _ => s
  | .len s _ => s
  | .coerce s _ _ => s
  | .subslice s _ _ _ => s
  | .addPtr s _ _ => s
  | .subPtr s _ _ => s
  | .ptrLoad s _ _ => s
  | .derefPtr s _ => s

/-- The type a resolved expression is classified at. -/
def ty : SExpr → Ty
  | .boolLit _ _ => .bool
  | .u8Lit _ _ => .u8
  | .u32Lit _ _ => .u32
  | .u64Lit _ _ => .u64
  | .usizeLit _ _ => .usize
  | .local _ _ ty => ty
  | .cmp _ _ _ _ => .bool
  | .andE _ _ _ => .bool
  | .orE _ _ _ => .bool
  | .notE _ _ => .bool
  | .addWrap _ a _ => a.ty
  | .add _ a _ => a.ty
  | .sub _ a _ => a.ty
  | .bitOr _ a _ => a.ty
  | .shl _ a _ => a.ty
  | .loadByte _ _ _ => .u8
  | .len _ _ => .usize
  | .coerce _ c _ => c.to
  | .subslice _ s _ _ => s.ty
  | .addPtr _ p _ => p.ty
  | .subPtr _ p _ => p.ty
  | .ptrLoad _ p _ => (p.ty.ptrElem?).getD .u8
  | .derefPtr _ p => (p.ty.ptrElem?).getD .u8

end SExpr

/- A resolved surface statement. A `call` to a value-returning function scopes
its result local over the continuation; a `call` to a void function resumes the
continuation without binding one. -/
mutual
inductive SStmt where
  | skip   (span : Span)
  | seq    (span : Span) (a b : SStmt)
  | decl   (span : Span) (m : Mutability) (x : LocalId) (ty : Ty)
           (init : SExpr) (body : SStmt)
  | assign (span : Span) (x : LocalId) (rhs : SExpr)
  | store  (span : Span) (slice idx val : SExpr)
  | block  (span : Span) (body : SStmt)
  | ite    (span : Span) (cond : SExpr) (then_ else_ : SStmt)
  | while  (span : Span) (cond : SExpr) (body : SStmt)
  | ret    (span : Span) (e : SExpr)
  | ptrStore   (span : Span) (p i v : SExpr)
  | derefStore (span : Span) (p v : SExpr)
  | call (span : Span) (callee : SFunc) (args : List SExpr)
         (m : Mutability) (x : LocalId) (body : SStmt)

/-- A resolved surface function. `ret = none` is the void result. -/
structure SFunc where
  name   : String
  span   : Span
  params : List Param
  ret    : Option Ty
  body   : SStmt
deriving Repr
end

deriving instance Repr for SStmt

namespace SStmt

/-- The source span of a resolved statement. -/
def span : SStmt → Span
  | .skip s => s
  | .seq s _ _ => s
  | .decl s _ _ _ _ _ => s
  | .assign s _ _ => s
  | .store s _ _ _ => s
  | .block s _ => s
  | .ite s _ _ _ => s
  | .while s _ _ => s
  | .ret s _ => s
  | .ptrStore s _ _ _ => s
  | .derefStore s _ _ => s
  | .call s _ _ _ _ _ => s

end SStmt

/- Map a resolved surface expression, statement, and function to the extended
core forms they denote. The three are mutually recursive because a call
statement embeds a resolved callee whose body is a surface statement. -/
mutual

def toEExpr (e : SExpr) : EExpr :=
  match e with
  | .boolLit s b => .boolLit (toCoreSpan s) b
  | .u8Lit s v => .u8Lit (toCoreSpan s) v
  | .u32Lit s v => .u32Lit (toCoreSpan s) v
  | .u64Lit s v => .u64Lit (toCoreSpan s) v
  | .usizeLit s v => .usizeLit (toCoreSpan s) v
  | .local s x ty => .local (toCoreSpan s) x ty
  | .cmp s op a b => .cmp (toCoreSpan s) op (toEExpr a) (toEExpr b)
  | .andE s a b => .andE (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .orE s a b => .orE (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .notE s e => .notE (toCoreSpan s) (toEExpr e)
  | .addWrap s a b => .addWrap (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .add s a b => .add (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .sub s a b => .sub (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .bitOr s a b => .bitOr (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .shl s a b => .shl (toCoreSpan s) (toEExpr a) (toEExpr b)
  | .loadByte s sl i => .loadByte (toCoreSpan s) (toEExpr sl) (toEExpr i)
  | .len s sl => .len (toCoreSpan s) (toEExpr sl)
  | .coerce s c e => .coerce (toCoreSpan s) c (toEExpr e)
  | .subslice s sl lo hi =>
      .subslice (toCoreSpan s) (toEExpr sl) (toEExpr lo) (toEExpr hi)
  | .addPtr s p i => .addPtr (toCoreSpan s) (toEExpr p) (toEExpr i)
  | .subPtr s p i => .subPtr (toCoreSpan s) (toEExpr p) (toEExpr i)
  | .ptrLoad s p i => .ptrLoad (toCoreSpan s) (toEExpr p) (toEExpr i)
  | .derefPtr s p => .derefPtr (toCoreSpan s) (toEExpr p)
termination_by sizeOf e
decreasing_by all_goals (simp_wf; omega)

/-- Map a resolved surface statement to the extended core statement it
denotes. -/
def toEStmt (s : SStmt) : EStmt :=
  match s with
  | .skip s => .skip (toCoreSpan s)
  | .seq s a b => .seq (toCoreSpan s) (toEStmt a) (toEStmt b)
  | .decl s m x ty init body =>
      .decl (toCoreSpan s) m x ty (toEExpr init) (toEStmt body)
  | .assign s x rhs => .assign (toCoreSpan s) x (toEExpr rhs)
  | .store s sl i v =>
      .store (toCoreSpan s) (toEExpr sl) (toEExpr i) (toEExpr v)
  | .block s body => .block (toCoreSpan s) (toEStmt body)
  | .ite s cond t e =>
      .ite (toCoreSpan s) (toEExpr cond) (toEStmt t) (toEStmt e)
  | .while s cond body =>
      .while (toCoreSpan s) (toEExpr cond) (toEStmt body)
  | .ret s e => .ret (toCoreSpan s) (toEExpr e)
  | .ptrStore s p i v =>
      .ptrStore (toCoreSpan s) (toEExpr p) (toEExpr i) (toEExpr v)
  | .derefStore s p v =>
      .derefStore (toCoreSpan s) (toEExpr p) (toEExpr v)
  | .call s callee args m x body =>
      .call (toCoreSpan s) callee.toE (args.map toEExpr) m x (toEStmt body)
termination_by sizeOf s
decreasing_by all_goals (simp_wf; omega)

/-- Map a resolved surface function to the extended core function it
denotes. -/
def SFunc.toE (f : SFunc) : EFunc :=
  { span := toCoreSpan f.span
    name := f.name
    params := f.params
    ret := f.ret
    body := toEStmt f.body }
termination_by sizeOf f
decreasing_by
  simp_wf
  cases f
  simp
  omega

end

end Zjson.JsonSurface.DenoteExt
