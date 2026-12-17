import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Value

namespace Zjson.Semantics.Exec

open Zjson.Core
open Zjson.Semantics.Model

/-! ## Expression evaluation -/

/-- Lifting a value function through one checked argument. -/
def lift1 (f : Value → Except Fault Value) : Except Fault Value → Except Fault Value
  | .ok v => f v
  | .error e => .error e

/-- Lifting a value function through two checked arguments, left to right. -/
def lift2 (f : Value → Value → Except Fault Value) :
    Except Fault Value → Except Fault Value → Except Fault Value
  | .ok a, .ok b => f a b
  | .error e, _ => .error e
  | _, .error e => .error e

/-- The common scalar type of two runtime values, when both are scalars of one
type. -/
def arithTy (a b : Value) : Option Ty :=
  match a, b with
  | .scalar va, .scalar vb => if va.ty = vb.ty then some va.ty else none
  | _, _ => none

/-- Ordinary addition: defined on non-overflowing unsigned inputs and a fault
otherwise. -/
def add? (a b : Value) : Except Fault Value :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        if m + n ≤ t.maxValue then
          match Value.ofNatAt t (m + n) with
          | some v => .ok v
          | none => .error .typeMismatch
        else .error .overflow
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Ordinary subtraction: defined on non-underflowing unsigned inputs and a
fault otherwise. -/
def sub? (a b : Value) : Except Fault Value :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        if n ≤ m then
          match Value.ofNatAt t (m - n) with
          | some v => .ok v
          | none => .error .typeMismatch
        else .error .underflow
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Wrapping addition, modulo the width of the operand type. -/
def addWrap? (a b : Value) : Except Fault Value :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        match Value.ofNatAt t (m + n) with
        | some v => .ok v
        | none => .error .typeMismatch
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Comparison of two numerals at an operator. -/
def cmpNat : CmpOp → Nat → Nat → Bool
  | .lt, m, n => decide (m < n)
  | .le, m, n => decide (m ≤ n)
  | .gt, m, n => decide (n < m)
  | .ge, m, n => decide (n ≤ m)
  | _, _, _ => false

/-- A comparison expression's operation: equality on any two runtime values,
ordering on scalar numerals. -/
def cmp? (op : CmpOp) (a b : Value) : Except Fault Value :=
  match op with
  | .eq => .ok (.scalar (.bool (decide (a = b))))
  | .ne => .ok (.scalar (.bool (decide (a ≠ b))))
  | .lt | .le | .gt | .ge =>
      match a.toNat?, b.toNat? with
      | some m, some n => .ok (.scalar (.bool (cmpNat op m n)))
      | _, _ => .error .typeMismatch

/-- An admitted coercion applied to a runtime value. -/
def coerce? (c : Coercion) (v : Value) : Except Fault Value :=
  match c with
  | .sliceU8ToConst =>
      match v with
      | .slice s => .ok (.slice { s with mode := AccessMode.readOnly })
      | .scalar _ => .error .typeMismatch
  | _ =>
      match v.toNat? with
      | some n =>
          match Value.ofNatAt (Coercion.to c) n with
          | some w => .ok w
          | none => .error .typeMismatch
      | none => .error .typeMismatch

/-- Evaluate a core expression in a local environment and a heap. Faults are
values, not exceptions. -/
def eval (l : Env) (h : Heap) : Expr → Except Fault Value
  | .boolLit _ b => .ok (.scalar (.bool b))
  | .u8Lit _ v => .ok (.scalar (.u8 v))
  | .u32Lit _ v => .ok (.scalar (.u32 v))
  | .u64Lit _ v => .ok (.scalar (.u64 v))
  | .usizeLit _ v => .ok (.scalar (.usize v))
  | .local _ x _ =>
      match Env.lookup l x with
      | some b => .ok b.val
      | none => .error (.unboundLocal x)
  | .cmp _ op a b => lift2 (cmp? op) (eval l h a) (eval l h b)
  | .addWrap _ a b => lift2 addWrap? (eval l h a) (eval l h b)
  | .add _ a b => lift2 add? (eval l h a) (eval l h b)
  | .sub _ a b => lift2 sub? (eval l h a) (eval l h b)
  | .andE _ a b =>
      match eval l h a with
      | .ok (.scalar (.bool false)) => .ok (.scalar (.bool false))
      | .ok (.scalar (.bool true)) =>
          match eval l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .orE _ a b =>
      match eval l h a with
      | .ok (.scalar (.bool true)) => .ok (.scalar (.bool true))
      | .ok (.scalar (.bool false)) =>
          match eval l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .notE _ e =>
      match eval l h e with
      | .ok (.scalar (.bool v)) => .ok (.scalar (.bool (!v)))
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .loadByte _ sl i =>
      match eval l h sl, eval l h i with
      | .ok (.slice sd), .ok iv =>
          match iv.toNat? with
          | some k =>
              match Slice.read? sd h k with
              | .ok b => .ok (.scalar (.u8 b))
              | .error f => .error (.mem f)
          | none => .error .typeMismatch
      | .error e, _ => .error e
      | _, .error e => .error e
      | _, _ => .error .typeMismatch
  | .len _ sl =>
      match eval l h sl with
      | .ok (.slice sd) => .ok (.scalar (.usize (UInt64.ofNat sd.length)))
      | .ok _ => .error .typeMismatch
      | .error e => .error e
  | .coerce _ c e => lift1 (coerce? c) (eval l h e)
  | .subslice _ sl lo hi =>
      match eval l h sl, eval l h lo, eval l h hi with
      | .ok (.slice sd), .ok lv, .ok hv =>
          match lv.toNat?, hv.toNat? with
          | some a, some b =>
              match Slice.subslice? sd a b with
              | .ok s' => .ok (.slice s')
              | .error f => .error (.mem f)
          | _, _ => .error .typeMismatch
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
      | _, _, _ => .error .typeMismatch
