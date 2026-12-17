/-
The resolved surface IR: the command the denotation records beside the core
entry.

`SExpr` and `SStmt` are the measured fragment's surface forms after name
resolution and typing, not the core AST. A local carries the same identifier
and type the core entry binds, so `toCoreExpr`/`toCoreStmt` only convert spans
and constructors. The surface body and the core body therefore describe the
same program; the difference is the machine that executes it.
-/

import Zjson.Core.Basic
import Zjson.Surface.Span

namespace Zjson.JsonSurface.Denote

open Zjson.Surface (Span)

/-- Convert a surface span to a core span: the same half-open byte range. -/
def toCoreSpan (s : Span) : Zjson.Core.Span := ⟨s.start, s.stop⟩

/-- A resolved surface expression. Every node carries its source span; a local
carries the identifier and type the core entry binds. -/
inductive SExpr where
  | boolLit  (span : Span) (b : Bool)
  | u8Lit    (span : Span) (v : UInt8)
  | u32Lit   (span : Span) (v : UInt32)
  | u64Lit   (span : Span) (v : UInt64)
  | usizeLit (span : Span) (v : UInt64)
  | local    (span : Span) (x : Zjson.Core.LocalId) (ty : Zjson.Core.Ty)
  | cmp      (span : Span) (op : Zjson.Core.CmpOp) (a b : SExpr)
  | andE     (span : Span) (a b : SExpr)
  | orE      (span : Span) (a b : SExpr)
  | notE     (span : Span) (e : SExpr)
  | addWrap  (span : Span) (a b : SExpr)
  | add      (span : Span) (a b : SExpr)
  | sub      (span : Span) (a b : SExpr)
  | loadByte (span : Span) (s i : SExpr)
  | len      (span : Span) (s : SExpr)
  | coerce   (span : Span) (c : Zjson.Core.Coercion) (e : SExpr)
  | subslice (span : Span) (s lo hi : SExpr)
  deriving Repr

/-- A resolved surface statement, mirroring the core statement forms: a
`decl` scopes over its body and a `seq` is an explicit sequence. -/
inductive SStmt where
  | skip   (span : Span)
  | seq    (span : Span) (a b : SStmt)
  | decl   (span : Span) (m : Zjson.Core.Mutability)
           (x : Zjson.Core.LocalId) (ty : Zjson.Core.Ty)
           (init : SExpr) (body : SStmt)
  | assign (span : Span) (x : Zjson.Core.LocalId) (rhs : SExpr)
  | store  (span : Span) (sl i v : SExpr)
  | block  (span : Span) (body : SStmt)
  | ite    (span : Span) (cond : SExpr) (then_ else_ : SStmt)
  | while  (span : Span) (cond : SExpr) (body : SStmt)
  | ret    (span : Span) (e : SExpr)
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
  | .andE s _ _ => s
  | .orE s _ _ => s
  | .notE s _ => s
  | .addWrap s _ _ => s
  | .add s _ _ => s
  | .sub s _ _ => s
  | .loadByte s _ _ => s
  | .len s _ => s
  | .coerce s _ _ => s
  | .subslice s _ _ _ => s

/-- The type a resolved expression is classified at. -/
def ty : SExpr → Zjson.Core.Ty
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
  | .loadByte _ _ _ => .u8
  | .len _ _ => .usize
  | .coerce _ c _ => c.to
  | .subslice _ s _ _ => s.ty

end SExpr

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

end SStmt

/-- Map a resolved surface expression to the core expression it denotes. -/
def toCoreExpr : SExpr → Zjson.Core.Expr
  | .boolLit s b => .boolLit (toCoreSpan s) b
  | .u8Lit s v => .u8Lit (toCoreSpan s) v
  | .u32Lit s v => .u32Lit (toCoreSpan s) v
  | .u64Lit s v => .u64Lit (toCoreSpan s) v
  | .usizeLit s v => .usizeLit (toCoreSpan s) v
  | .local s x ty => .local (toCoreSpan s) x ty
  | .cmp s op a b => .cmp (toCoreSpan s) op (toCoreExpr a) (toCoreExpr b)
  | .andE s a b => .andE (toCoreSpan s) (toCoreExpr a) (toCoreExpr b)
  | .orE s a b => .orE (toCoreSpan s) (toCoreExpr a) (toCoreExpr b)
  | .notE s e => .notE (toCoreSpan s) (toCoreExpr e)
  | .addWrap s a b => .addWrap (toCoreSpan s) (toCoreExpr a) (toCoreExpr b)
  | .add s a b => .add (toCoreSpan s) (toCoreExpr a) (toCoreExpr b)
  | .sub s a b => .sub (toCoreSpan s) (toCoreExpr a) (toCoreExpr b)
  | .loadByte s sl i => .loadByte (toCoreSpan s) (toCoreExpr sl) (toCoreExpr i)
  | .len s sl => .len (toCoreSpan s) (toCoreExpr sl)
  | .coerce s c e => .coerce (toCoreSpan s) c (toCoreExpr e)
  | .subslice s sl lo hi =>
      .subslice (toCoreSpan s) (toCoreExpr sl) (toCoreExpr lo) (toCoreExpr hi)

/-- Map a resolved surface statement to the core statement it denotes. -/
def toCoreStmt : SStmt → Zjson.Core.Stmt
  | .skip s => .skip (toCoreSpan s)
  | .seq s a b => .seq (toCoreSpan s) (toCoreStmt a) (toCoreStmt b)
  | .decl s m x ty init body =>
      .decl (toCoreSpan s) m x ty (toCoreExpr init) (toCoreStmt body)
  | .assign s x rhs => .assign (toCoreSpan s) x (toCoreExpr rhs)
  | .store s sl i v => .store (toCoreSpan s) (toCoreExpr sl) (toCoreExpr i)
      (toCoreExpr v)
  | .block s body => .block (toCoreSpan s) (toCoreStmt body)
  | .ite s cond t e => .ite (toCoreSpan s) (toCoreExpr cond)
      (toCoreStmt t) (toCoreStmt e)
  | .while s cond body => .while (toCoreSpan s) (toCoreExpr cond) (toCoreStmt body)
  | .ret s e => .ret (toCoreSpan s) (toCoreExpr e)

end Zjson.JsonSurface.Denote
