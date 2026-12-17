/-
Expression lowering: every `Core.Expr` constructor maps to the pinned
Lean-LLVM instruction fragment.

Operand widths come from each lowered value's carried type, never from
`Core.Expr.ty`, so an emitted instruction is well typed whenever its operands
agree. Literals are immediate operands, not materialised registers; a
declaration initialised with a literal therefore emits no instruction.
-/

import Zjson.Lowering.Emit.Basic

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- Take a scalar's width and operand, refusing a slice. -/
def expectScalar (s : Core.Span) : Val → Except LowerError (Ty × Operand)
  | .scalar ty op => .ok (ty, op)
  | .slice _ _ => .error { span := s, kind := .typeMismatch .ptr .ptr }

/-- Take a slice's pointer and length, refusing a scalar. -/
def expectSlice (s : Core.Span) : Val → Except LowerError (Operand × Operand)
  | .slice p l => .ok (p, l)
  | .scalar ty _ => .error { span := s, kind := .typeMismatch .ptr ty }

/-- Run an `Except` result in the lowering monad. -/
def fromExcept {α : Type} (e : Except LowerError α) : LowerM α :=
  match e with
  | .ok a => pure a
  | .error err => throw err

/-- The integer width an LLVM type carries; `0` for the non-integer types the
lowering never places in a `Val.scalar`. -/
def widthOf : Ty → Nat
  | .int w => w
  | _ => 0

/-- The predicate a core comparison maps to: equality and the unsigned order. -/
def ipredOf : Core.CmpOp → IPred
  | .eq => .eq
  | .ne => .ne
  | .lt => .ult
  | .le => .ule
  | .gt => .ugt
  | .ge => .uge

/-- Require two scalar operands at one width. -/
def scalarPair (s : Core.Span) (va vb : Val) : LowerM (Ty × Operand × Operand) :=
  match va, vb with
  | .scalar ta oa, .scalar tb ob =>
      if ta == tb then pure (ta, oa, ob)
      else throw { span := s, kind := .typeMismatch ta tb }
  | .scalar ta _, .slice _ _ => throw { span := s, kind := .typeMismatch ta .ptr }
  | .slice _ _, .scalar tb _ => throw { span := s, kind := .typeMismatch tb .ptr }
  | .slice _ _, .slice _ _ => throw { span := s, kind := .typeMismatch .ptr .ptr }

/-- Require a scalar at `i64`, the width of every index and length here. -/
def indexOperand (s : Core.Span) : Val → LowerM Operand
  | .scalar ty op =>
      if ty == .int 64 then pure op
      else throw { span := s, kind := .typeMismatch (.int 64) ty }
  | .slice _ _ => throw { span := s, kind := .typeMismatch (.int 64) .ptr }

/-- Require a scalar at `i8`, the width a byte store writes. -/
def byteOperand (s : Core.Span) : Val → LowerM Operand
  | .scalar ty op =>
      if ty == .int 8 then pure op
      else throw { span := s, kind := .typeMismatch (.int 8) ty }
  | .slice _ _ => throw { span := s, kind := .typeMismatch (.int 8) .ptr }

/-- Emit an unflagged binary operation on two same-width scalars. -/
def binary (s : Core.Span) (op : BinOp) (va vb : Val) : LowerM Val := do
  let (ty, oa, ob) ← scalarPair s va vb
  let r ← freshReg
  emit (.binop r op (widthOf ty) oa ob)
  pure (.scalar ty (.reg r))

/-- Emit a zero extension, checking the operand against its source width. -/
def zextValue (s : Core.Span) (wIn wOut : Nat) : Val → LowerM Val
  | .scalar ty op =>
      if ty == .int wIn then do
        let r ← freshReg
        emit (.zext r wIn wOut op)
        pure (.scalar (.int wOut) (.reg r))
      else throw { span := s, kind := .typeMismatch (.int wIn) ty }
  | .slice _ _ => throw { span := s, kind := .typeMismatch (.int wIn) .ptr }

/-- A coercion's emission. The same-width `u64`/`usize` conversions and the
`[]u8`-to-`[]const u8` conversion are identities on the lowered value, so they
emit nothing. -/
def coerceValue (s : Core.Span) (c : Core.Coercion) (v : Val) : LowerM Val :=
  match c with
  | .u8ToU32 => zextValue s 8 32 v
  | .u8ToU64 => zextValue s 8 64 v
  | .u8ToUsize => zextValue s 8 64 v
  | .u32ToU64 => zextValue s 32 64 v
  | .u32ToUsize => zextValue s 32 64 v
  | .u64ToUsize => pure v
  | .usizeToU64 => pure v
  | .sliceU8ToConst => pure v

/-- Lower one core expression. Every constructor is matched by name. -/
def lowerExpr : Core.Expr → LowerM Val
  | .boolLit _ b => pure (.scalar (.int 1) (immInt 1 (if b then 1 else 0)))
  | .u8Lit _ v => pure (.scalar (.int 8) (immInt 8 v.toNat))
  | .u32Lit _ v => pure (.scalar (.int 32) (immInt 32 v.toNat))
  | .u64Lit _ v => pure (.scalar (.int 64) (immInt 64 v.toNat))
  | .usizeLit _ v => pure (.scalar (.int 64) (immInt 64 v.toNat))
  | .local s x _ => lookupLocal s x
  | .cmp s op a b => do
      let va ← lowerExpr a
      let vb ← lowerExpr b
      let (ty, oa, ob) ← scalarPair s va vb
      let r ← freshReg
      emit (.icmp r (ipredOf op) (widthOf ty) oa ob)
      pure (.scalar (.int 1) (.reg r))
  | .addWrap s a b => do
      let va ← lowerExpr a
      let vb ← lowerExpr b
      binary s .add va vb
  | .add s a b => do
      let va ← lowerExpr a
      let vb ← lowerExpr b
      binary s .add va vb
  | .sub s a b => do
      let va ← lowerExpr a
      let vb ← lowerExpr b
      binary s .sub va vb
  | .andE s _ _ => throw { span := s, kind := .unsupportedExpr "short-circuit and" }
  | .orE s _ _ => throw { span := s, kind := .unsupportedExpr "short-circuit or" }
  | .notE s _ => throw { span := s, kind := .unsupportedExpr "boolean not" }
  | .loadByte s sl i => do
      let vs ← lowerExpr sl
      let (p, _) ← fromExcept (expectSlice s vs)
      let vi ← lowerExpr i
      let oi ← indexOperand s vi
      let rp ← freshReg
      emit (.gep rp (.int 8) p oi)
      let r ← freshReg
      emit (.load r (.int 8) (.reg rp))
      pure (.scalar (.int 8) (.reg r))
  | .len s sl => do
      let vs ← lowerExpr sl
      let (_, l) ← fromExcept (expectSlice s vs)
      pure (.scalar (.int 64) l)
  | .coerce s c e => do
      let v ← lowerExpr e
      coerceValue s c v
  | .subslice s sl lo hi => do
      let vs ← lowerExpr sl
      let (p, _) ← fromExcept (expectSlice s vs)
      let vlo ← lowerExpr lo
      let olo ← indexOperand s vlo
      let vhi ← lowerExpr hi
      let ohi ← indexOperand s vhi
      let rp ← freshReg
      emit (.gep rp (.int 8) p olo)
      let rl ← freshReg
      emit (.binop rl .sub 64 ohi olo)
      pure (.slice (.reg rp) (.reg rl))

end Zjson.Lowering.Emit
