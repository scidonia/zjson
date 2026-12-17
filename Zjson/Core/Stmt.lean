/-
Typed core statements, functions, and the admitted-core function subtype.
-/

import Zjson.Core.Span
import Zjson.Core.Ty
import Zjson.Core.Expr
import Zjson.Core.Local

namespace Zjson.Core

/-- A typed core statement. A `decl` scopes over its body, so a sequence of
declarations nests; `skip` is an empty block. -/
inductive Stmt where
  | skip   (span : Span)
  | seq    (span : Span) (a b : Stmt)
  | decl   (span : Span) (m : Mutability) (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
  | assign (span : Span) (x : LocalId) (rhs : Expr)
  | store  (span : Span) (slice idx val : Expr)
  | block  (span : Span) (body : Stmt)
  | ite    (span : Span) (cond : Expr) (then_ else_ : Stmt)
  | while  (span : Span) (cond : Expr) (body : Stmt)
  | ret    (span : Span) (e : Expr)
deriving Repr

/-- The source span of a statement. -/
def Stmt.span : Stmt → Span
  | .skip s => s
  | .seq s _ _ => s
  | .decl s _ _ _ _ _ => s
  | .assign s _ _ => s
  | .store s _ _ _ => s
  | .block s _ => s
  | .ite s _ _ _ => s
  | .while s _ _ => s
  | .ret s _ => s

/-- Decidable well-formedness of a statement at a return type and local
context. A `decl` checks its initializer in the context before the new local
and its body in the extended context. -/
def Stmt.wf (ret : Ty) (Γ : LocalCtx) : Stmt → Bool
  | .skip s => s.wf
  | .seq s a b => s.wf && a.wf ret Γ && b.wf ret Γ
  | .decl s m x ty init body =>
      s.wf && Ty.wf .any ty && init.wf Γ && init.ty == ty &&
      (LocalCtx.lookup Γ x).isNone &&
      body.wf ret ((⟨x, ty, m⟩ : LocalDecl) :: Γ)
  | .assign s x rhs =>
      s.wf &&
      (match LocalCtx.lookup Γ x with
       | some d => d.mut == .var && rhs.wf Γ && rhs.ty == d.ty
       | none => false)
  | .store s sl i v =>
      s.wf && sl.wf Γ && i.wf Γ && v.wf Γ &&
      Ty.wf .writableSlice sl.ty && i.ty == .usize && v.ty == .u8
  | .block s body => s.wf && body.wf ret Γ
  | .ite s c t e =>
      s.wf && c.wf Γ && c.ty == .bool && t.wf ret Γ && e.wf ret Γ
  | .while s c b =>
      s.wf && c.wf Γ && c.ty == .bool && b.wf ret Γ
  | .ret s e =>
      s.wf && e.wf Γ && e.ty == ret && Ty.wf .scalar ret

/-- Propositional form of `Stmt.wf`. -/
def Stmt.WF (ret : Ty) (Γ : LocalCtx) (s : Stmt) : Prop := s.wf ret Γ = true

/-- A core function: signature, parameters, and body. -/
structure Func where
  span   : Span
  name   : String
  params : List Param
  ret    : Ty
  body   : Stmt
deriving Repr

/-- Decidable well-formedness of a function. -/
def Func.wf (f : Func) : Bool :=
  f.span.wf &&
  Ty.wf .scalar f.ret &&
  LocalCtx.wf (LocalCtx.ofParams f.params) &&
  f.params.all (fun p => p.span.wf) &&
  f.body.wf f.ret (LocalCtx.ofParams f.params)

/-- Propositional form of `Func.wf`. -/
def Func.WF (f : Func) : Prop := f.wf = true

/-- A function carrying proof of its well-formedness: the admitted core
interface produced by elaboration and consumed by the interpreter and
lowering. -/
structure WellFormedFunc where
  func : Func
  wf   : func.WF

end Zjson.Core
