/-
Typed core expressions: comparison operators, coercions, the first-order `Expr`
syntax, its computed type, and its decidable well-formedness.
-/

import Zjson.Core.Span
import Zjson.Core.Ty
import Zjson.Core.Local

namespace Zjson.Core

/-- A comparison operator. `eq` and `ne` are defined on scalars; the order
operators only on the unsigned scalar types. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving Repr, DecidableEq

/-- An admitted coercion. Only widening unsigned conversion, the explicit
same-width `u64`/`usize` conversions, and `[]u8` to `[]const u8` are admitted. -/
inductive Coercion where
  | u8ToU32
  | u8ToU64
  | u8ToUsize
  | u32ToU64
  | u32ToUsize
  | u64ToUsize
  | usizeToU64
  | sliceU8ToConst
deriving Repr, DecidableEq

/-- The source type of a coercion. -/
def Coercion.from : Coercion → Ty
  | .u8ToU32 => .u8
  | .u8ToU64 => .u8
  | .u8ToUsize => .u8
  | .u32ToU64 => .u32
  | .u32ToUsize => .u32
  | .u64ToUsize => .u64
  | .usizeToU64 => .usize
  | .sliceU8ToConst => .sliceU8

/-- The target type of a coercion. -/
def Coercion.to : Coercion → Ty
  | .u8ToU32 => .u32
  | .u8ToU64 => .u64
  | .u8ToUsize => .usize
  | .u32ToU64 => .u64
  | .u32ToUsize => .usize
  | .u64ToUsize => .usize
  | .usizeToU64 => .u64
  | .sliceU8ToConst => .sliceConstU8

/-- A typed core expression. Every node carries its source span; ill-typed
combinations are rejected by `Expr.wf`, not by construction. -/
inductive Expr where
  | boolLit  (span : Span) (b : Bool)
  | u8Lit    (span : Span) (v : UInt8)
  | u32Lit   (span : Span) (v : UInt32)
  | u64Lit   (span : Span) (v : UInt64)
  | usizeLit (span : Span) (v : UInt64)
  | local    (span : Span) (x : LocalId) (ty : Ty)
  | cmp      (span : Span) (op : CmpOp) (a b : Expr)
  | addWrap  (span : Span) (a b : Expr)
  | add      (span : Span) (a b : Expr)
  | sub      (span : Span) (a b : Expr)
  | andE     (span : Span) (a b : Expr)
  | orE      (span : Span) (a b : Expr)
  | notE     (span : Span) (e : Expr)
  | loadByte (span : Span) (s i : Expr)
  | len      (span : Span) (s : Expr)
  | coerce   (span : Span) (c : Coercion) (e : Expr)
  | subslice (span : Span) (s lo hi : Expr)
deriving Repr

/-- The source span of an expression. -/
def Expr.span : Expr → Span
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
  | .andE s _ _ => s
  | .orE s _ _ => s
  | .notE s _ => s
  | .loadByte s _ _ => s
  | .len s _ => s
  | .coerce s _ _ => s
  | .subslice s _ _ _ => s

/-- The type an expression is classified at. -/
def Expr.ty : Expr → Ty
  | .boolLit _ _ => .bool
  | .u8Lit _ _ => .u8
  | .u32Lit _ _ => .u32
  | .u64Lit _ _ => .u64
  | .usizeLit _ _ => .usize
  | .local _ _ ty => ty
  | .cmp _ _ _ _ => .bool
  | .addWrap _ a _ => a.ty
  | .add _ a _ => a.ty
  | .sub _ a _ => a.ty
  | .andE _ _ _ => .bool
  | .orE _ _ _ => .bool
  | .notE _ _ => .bool
  | .loadByte _ _ _ => .u8
  | .len _ _ => .usize
  | .coerce _ c _ => c.to
  | .subslice _ s _ _ => s.ty

/-- Decidable well-formedness of an expression: every node's span is well
formed, operands agree with their operator's type rule, and locals resolve in
the context. -/
def Expr.wf (Γ : LocalCtx) : Expr → Bool
  | .boolLit s _ => s.wf
  | .u8Lit s _ => s.wf
  | .u32Lit s _ => s.wf
  | .u64Lit s _ => s.wf
  | .usizeLit s _ => s.wf
  | .local s x ty =>
      s.wf &&
      (match Γ.lookup x with
       | some d => d.ty == ty
       | none => false)
  | .cmp s op a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == b.ty &&
      (match op with
       | .eq | .ne => Ty.wf .scalar a.ty
       | .lt | .le | .gt | .ge => Ty.wf .unsigned a.ty)
  | .addWrap s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == b.ty && Ty.wf .unsigned a.ty
  | .add s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == b.ty && Ty.wf .unsigned a.ty
  | .sub s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == b.ty && Ty.wf .unsigned a.ty
  | .andE s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == .bool && b.ty == .bool
  | .orE s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == .bool && b.ty == .bool
  | .notE s e =>
      s.wf && e.wf Γ && e.ty == .bool
  | .loadByte s sl i =>
      s.wf && sl.wf Γ && i.wf Γ &&
      Ty.wf .readableSlice sl.ty && i.ty == .usize
  | .len s sl =>
      s.wf && sl.wf Γ && Ty.wf .slice sl.ty
  | .coerce s c e =>
      s.wf && e.wf Γ && e.ty == c.from && Ty.wf .any c.to
  | .subslice s sl lo hi =>
      s.wf && sl.wf Γ && lo.wf Γ && hi.wf Γ &&
      Ty.wf .slice sl.ty && lo.ty == .usize && hi.ty == .usize

/-- Propositional form of `Expr.wf`. -/
def Expr.WF (Γ : LocalCtx) (e : Expr) : Prop := e.wf Γ = true

end Zjson.Core
