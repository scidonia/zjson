/-
The extended core the L5 denotation targets.

L3's `Zjson.Semantics.Exec` module is immutable in this item, and its step
relation and proof terms are exhaustive over `Core.Stmt`, `Core.Expr`, and
`Exec.Value`; adding a statement or value constructor there breaks
`Zjson.JsonSurface.Denote.Simulation`. The extended machine therefore lives
in this owned path: it is the core counterpart for the L5 surface IR, with the
same statement grammar, pointer expressions, a pointer runtime value, pointer
stores, and executable calls under a frame model. `Zjson.JsonSurface.DenoteExt`
maps its surface IR to this machine and proves the simulation theorem against
its step relation.

The call model is a real stack/frame machine: starting a call saves the caller
environment, the result local and its mutability, and the continuation in a
`callDone` frame, binds the callee's parameters in a fresh environment, and runs
the callee body. A return drops every callee frame up to the nearest
`callDone`, binds the returned value as the result local in the saved caller
environment, and runs the continuation. Recursion cannot be represented as a
finite inline callee term and is rejected at resolution.
-/

import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Value

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core
open Zjson.Semantics.Model

/-- The broader fault vocabulary of the extended machine. It reuses the core
`Fault`; pointer accesses embed the model's `MemFault`. -/
abbrev Fault := Zjson.Semantics.Exec.Fault

/-! ## Runtime values and environments -/

/-- An extended runtime value: a scalar, a slice descriptor, or a pointer
descriptor. -/
inductive EValue where
  | scalar (v : Zjson.Core.Value)
  | slice (d : SliceDesc)
  | ptr (p : PtrDesc)
deriving Repr, DecidableEq

namespace EValue

/-- The scalar payload of a scalar value. -/
def asScalar : EValue → Option Zjson.Core.Value
  | .scalar v => some v
  | .slice _ => none
  | .ptr _ => none

/-- The natural-number reading of a scalar value. -/
def toNat? : EValue → Option Nat
  | .scalar (.bool b) => some (if b then 1 else 0)
  | .scalar (.u8 v) => some v.toNat
  | .scalar (.u32 v) => some v.toNat
  | .scalar (.u64 v) => some v.toNat
  | .scalar (.usize v) => some v.toNat
  | .slice _ => none
  | .ptr _ => none

/-- The static type of a runtime value. -/
def ty? : EValue → Option Ty
  | .scalar v => some v.ty
  | .slice s => some s.ty
  | .ptr p => some p.ty

/-- A value at type `t` whose width-truncated numeral is `n`. -/
def ofNatAt (t : Ty) (n : Nat) : Option EValue :=
  match t with
  | .bool => some (.scalar (.bool (decide (n ≠ 0))))
  | .u8 => some (.scalar (.u8 (UInt8.ofNat n)))
  | .u32 => some (.scalar (.u32 (UInt32.ofNat n)))
  | .u64 => some (.scalar (.u64 (UInt64.ofNat n)))
  | .usize => some (.scalar (.usize (UInt64.ofNat n)))
  | .sliceConstU8 => none
  | .sliceU8 => none
  | .manyPtr _ _ => none
  | .ptr _ _ => none

end EValue

/-- A local binding in the extended machine. -/
structure EBinding where
  id  : LocalId
  val : EValue
  «mut» : Mutability
deriving Repr, DecidableEq

/-- The extended local environment, innermost binding first. -/
abbrev EEnv := List EBinding

namespace EEnv

/-- Look up a binding by identifier. -/
def lookup : EEnv → LocalId → Option EBinding
  | [], _ => none
  | b :: bs, x => if b.id = x then some b else lookup bs x

/-- Replace the value of a mutable binding. -/
def assign? : EEnv → LocalId → EValue → Except Fault EEnv
  | [], x, _ => .error (.unboundLocal x)
  | b :: bs, x, v =>
      if b.id = x then
        if b.«mut» = Mutability.var then .ok ({ b with val := v } :: bs)
        else .error (.constAssign x)
      else
        match assign? bs x v with
        | .ok bs' => .ok (b :: bs')
        | .error e => .error e

/-- Drop the first binding of an identifier, ending its scope. -/
def drop : EEnv → LocalId → EEnv
  | [], _ => []
  | b :: bs, x => if b.id = x then bs else b :: drop bs x

end EEnv

/-! ## Expressions -/

/-- An extended core expression. It carries the core scalar and slice forms and
the four pointer forms; every node carries its source span and is classified at
an extended core type. -/
inductive EExpr where
  | boolLit  (span : Span) (b : Bool)
  | u8Lit    (span : Span) (v : UInt8)
  | u32Lit   (span : Span) (v : UInt32)
  | u64Lit   (span : Span) (v : UInt64)
  | usizeLit (span : Span) (v : UInt64)
  | local    (span : Span) (x : LocalId) (ty : Ty)
  | cmp      (span : Span) (op : CmpOp) (a b : EExpr)
  | addWrap  (span : Span) (a b : EExpr)
  | add      (span : Span) (a b : EExpr)
  | sub      (span : Span) (a b : EExpr)
  | bitOr    (span : Span) (a b : EExpr)
  | shl      (span : Span) (a b : EExpr)
  | andE     (span : Span) (a b : EExpr)
  | orE      (span : Span) (a b : EExpr)
  | notE     (span : Span) (e : EExpr)
  | loadByte (span : Span) (s i : EExpr)
  | len      (span : Span) (s : EExpr)
  | coerce   (span : Span) (c : Coercion) (e : EExpr)
  | subslice (span : Span) (s lo hi : EExpr)
  | addPtr   (span : Span) (p i : EExpr)
  | subPtr   (span : Span) (p i : EExpr)
  | ptrLoad  (span : Span) (p i : EExpr)
  | derefPtr (span : Span) (p : EExpr)
deriving Repr

namespace EExpr

/-- The source span of an expression. -/
def span : EExpr → Span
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

/-- The static type of an expression. -/
def ty : EExpr → Ty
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
  | .bitOr _ a _ => a.ty
  | .shl _ a _ => a.ty
  | .andE _ _ _ => .bool
  | .orE _ _ _ => .bool
  | .notE _ _ => .bool
  | .loadByte _ _ _ => .u8
  | .len _ _ => .usize
  | .coerce _ c _ => c.to
  | .subslice _ s _ _ => s.ty
  | .addPtr _ p _ => p.ty
  | .subPtr _ p _ => p.ty
  | .ptrLoad _ p _ => (p.ty.ptrElem?).getD .u8
  | .derefPtr _ p => (p.ty.ptrElem?).getD .u8

/-- Decidable well-formedness of an extended expression at a local context. -/
def wf (Γ : LocalCtx) : EExpr → Bool
  | .boolLit s _ => s.wf
  | .u8Lit s _ => s.wf
  | .u32Lit s _ => s.wf
  | .u64Lit s _ => s.wf
  | .usizeLit s _ => s.wf
  | .local s x ty =>
      s.wf &&
      (match LocalCtx.lookup Γ x with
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
  | .bitOr s a b =>
      s.wf && a.wf Γ && b.wf Γ && a.ty == b.ty && Ty.wf .unsigned a.ty
  | .shl s a b =>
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
  | .addPtr s p i =>
      s.wf && p.wf Γ && i.wf Γ && p.ty.isManyPtr && i.ty == .usize
  | .subPtr s p i =>
      s.wf && p.wf Γ && i.wf Γ && p.ty.isManyPtr && i.ty == .usize
  | .ptrLoad s p i =>
      s.wf && p.wf Γ && i.wf Γ && p.ty.isManyPtr && i.ty == .usize
  | .derefPtr s p =>
      s.wf && p.wf Γ && p.ty.isSinglePtr

end EExpr

/-! ## Statements and functions -/

/- An extended core statement. A `call` embeds the resolved callee and scopes
the result local `x` over its continuation. -/
mutual
inductive EStmt where
  | skip   (span : Span)
  | seq    (span : Span) (a b : EStmt)
  | decl   (span : Span) (m : Mutability) (x : LocalId) (ty : Ty)
           (init : EExpr) (body : EStmt)
  | assign (span : Span) (x : LocalId) (rhs : EExpr)
  | store  (span : Span) (slice idx val : EExpr)
  | block  (span : Span) (body : EStmt)
  | ite    (span : Span) (cond : EExpr) (then_ else_ : EStmt)
  | while  (span : Span) (cond : EExpr) (body : EStmt)
  | ret    (span : Span) (e : EExpr)
  | ptrStore   (span : Span) (p i v : EExpr)
  | derefStore (span : Span) (p v : EExpr)
  | call (span : Span) (callee : EFunc) (args : List EExpr)
         (m : Mutability) (x : LocalId) (body : EStmt)

/-- An extended core function. `ret = none` is the void result: the function
produces no value, and a call to it resumes its caller without binding one. -/
structure EFunc where
  span   : Span
  name   : String
  params : List Param
  ret    : Option Ty
  body   : EStmt
deriving Repr
end

deriving instance Repr for EStmt

namespace EStmt

/-- The source span of a statement. -/
def span : EStmt → Span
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

/-- Decidable well-formedness of an extended statement. `ret` is the enclosing
function's result type; `none` is the void result, which no `ret` statement may
produce. -/
def wf (ret : Option Ty) (Γ : LocalCtx) : EStmt → Bool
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
      s.wf && e.wf Γ &&
      (match ret with
       | some t => e.ty == t && Ty.wf .scalar t
       | none => false)
  | .ptrStore s p i v =>
      s.wf && p.wf Γ && i.wf Γ && v.wf Γ &&
      p.ty.isManyPtr && p.ty.ptrConst? == some false && i.ty == .usize &&
      v.ty == (p.ty.ptrElem?).getD .u8
  | .derefStore s p v =>
      s.wf && p.wf Γ && v.wf Γ &&
      p.ty.isSinglePtr && p.ty.ptrConst? == some false &&
      v.ty == (p.ty.ptrElem?).getD .u8
  /- The embedded callee's body is resolved and type-correct by construction
  from resolution, but `EFunc.wf` is not established for non-entry functions
  and is not checked here: this case checks the arguments, their types against
  the parameters, and the continuation under the result local, not `callee.wf`.
  Checking it here would also recurse into a value that is not a subterm of
  the statement. -/
  | .call s callee args m x body =>
      s.wf && args.all (fun a => a.wf Γ) &&
      args.length == callee.params.length &&
      (args.zip callee.params).all (fun ap => ap.1.ty == ap.2.ty) &&
      (match callee.ret with
       | some t => body.wf ret ((⟨x, t, m⟩ : LocalDecl) :: Γ)
       | none => body.wf ret Γ)

end EStmt

/-- Decidable well-formedness of an extended function. A void result has no
scalar type to check; a value result must be a scalar, and the body is checked
against it. -/
def EFunc.wf (f : EFunc) : Bool :=
  f.span.wf &&
  (match f.ret with
   | none => true
   | some t => Ty.wf .scalar t) &&
  LocalCtx.wf (LocalCtx.ofParams f.params) &&
  f.params.all (fun p => p.span.wf) &&
  f.body.wf f.ret (LocalCtx.ofParams f.params)

/-! ## Configurations -/

/-- A continuation frame. `callDone` saves the caller environment, the result
local and its mutability, and the continuation statement. `callDoneVoid` saves
the caller environment and continuation for a call that produces no value. -/
inductive EFrame where
  | seq (b : EStmt)
  | decl (x : LocalId)
  | block
  | while (cond : EExpr) (body : EStmt)
  | callDone (caller : EEnv) (x : LocalId) (m : Mutability) (body : EStmt)
  | callDoneVoid (caller : EEnv) (body : EStmt)
deriving Repr

/-- The extended machine's control. -/
inductive ECtrl where
  | run (s : EStmt)
  | ret (v : EValue)
  | done
  | faulted (f : Fault)
deriving Repr

/-- An extended machine configuration. -/
structure EConfig where
  locals : EEnv
  heap   : Heap
  ctrl   : ECtrl
  frames : List EFrame

namespace EConfig

/-- The initial configuration of a function body. -/
def initial (locals : EEnv) (heap : Heap) (body : EStmt) : EConfig :=
  ⟨locals, heap, .run body, []⟩

end EConfig

/-! ## Expression evaluation -/

/-- Lifting a value function through one checked argument. -/
def lift1 (f : EValue → Except Fault EValue) :
    Except Fault EValue → Except Fault EValue
  | .ok v => f v
  | .error e => .error e

/-- Lifting a value function through two checked arguments, left to right. -/
def lift2 (f : EValue → EValue → Except Fault EValue) :
    Except Fault EValue → Except Fault EValue → Except Fault EValue
  | .ok a, .ok b => f a b
  | .error e, _ => .error e
  | _, .error e => .error e

/-- The common scalar type of two runtime values. -/
def arithTy (a b : EValue) : Option Ty :=
  match a, b with
  | .scalar va, .scalar vb => if va.ty = vb.ty then some va.ty else none
  | _, _ => none

/-- Ordinary addition with overflow. -/
def add? (a b : EValue) : Except Fault EValue :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        if m + n ≤ t.maxValue then
          match EValue.ofNatAt t (m + n) with
          | some v => .ok v
          | none => .error .typeMismatch
        else .error .overflow
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Ordinary subtraction with underflow. -/
def sub? (a b : EValue) : Except Fault EValue :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        if n ≤ m then
          match EValue.ofNatAt t (m - n) with
          | some v => .ok v
          | none => .error .typeMismatch
        else .error .underflow
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Wrapping addition. -/
def addWrap? (a b : EValue) : Except Fault EValue :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        match EValue.ofNatAt t (m + n) with
        | some v => .ok v
        | none => .error .typeMismatch
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Bitwise or of two values of the same unsigned type. -/
def bitOr? (a b : EValue) : Except Fault EValue :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        match EValue.ofNatAt t (Nat.lor m n) with
        | some v => .ok v
        | none => .error .typeMismatch
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Left shift of a value by a shift count of the same unsigned type. A count
at or above the value's bit width faults; a smaller count shifts and truncates
to the type's width. -/
def shl? (a b : EValue) : Except Fault EValue :=
  match arithTy a b, a.toNat?, b.toNat? with
  | some t, some m, some n =>
      if t.isUnsigned then
        if n < t.bits then
          match EValue.ofNatAt t (Nat.shiftLeft m n) with
          | some v => .ok v
          | none => .error .typeMismatch
        else .error .overflow
      else .error .typeMismatch
  | _, _, _ => .error .typeMismatch

/-- Comparison of two numerals at an operator. -/
def cmpNat : CmpOp → Nat → Nat → Bool
  | .lt, m, n => decide (m < n)
  | .le, m, n => decide (m ≤ n)
  | .gt, m, n => decide (n < m)
  | .ge, m, n => decide (n ≤ m)
  | _, _, _ => false

/-- A comparison expression's operation. -/
def cmp? (op : CmpOp) (a b : EValue) : Except Fault EValue :=
  match op with
  | .eq => .ok (.scalar (.bool (decide (a = b))))
  | .ne => .ok (.scalar (.bool (decide (a ≠ b))))
  | .lt | .le | .gt | .ge =>
      match a.toNat?, b.toNat? with
      | some m, some n => .ok (.scalar (.bool (cmpNat op m n)))
      | _, _ => .error .typeMismatch

/-- An admitted coercion applied to a runtime value. -/
def coerce? (c : Coercion) (v : EValue) : Except Fault EValue :=
  match c with
  | .sliceU8ToConst =>
      match v with
      | .slice s => .ok (.slice { s with mode := AccessMode.readOnly })
      | _ => .error .typeMismatch
  | _ =>
      match v.toNat? with
      | some n =>
          match EValue.ofNatAt (Coercion.to c) n with
          | some w => .ok w
          | none => .error .typeMismatch
      | none => .error .typeMismatch

/-- Offsetting a many-item pointer by a `usize` element index. -/
def addPtr? (a b : EValue) : Except Fault EValue :=
  match a with
  | .ptr p =>
      if p.many then
        match b.toNat? with
        | some k => .ok (.ptr { p with offset := p.offset + k * p.elem.bytes })
        | none => .error .typeMismatch
      else .error .typeMismatch
  | _ => .error .typeMismatch

/-- Offsetting a many-item pointer backwards. -/
def subPtr? (a b : EValue) : Except Fault EValue :=
  match a with
  | .ptr p =>
      if p.many then
        match b.toNat? with
        | some k =>
            let d := k * p.elem.bytes
            if d ≤ p.offset then .ok (.ptr { p with offset := p.offset - d })
            else .error .underflow
        | none => .error .typeMismatch
      else .error .typeMismatch
  | _ => .error .typeMismatch

/-- Load a pointer's element. -/
def loadPtr? (p : PtrDesc) (h : Heap) : Except Fault EValue :=
  match Ptr.read? p h 0 with
  | .ok n =>
      match EValue.ofNatAt p.elem n with
      | some v => .ok v
      | none => .error .typeMismatch
  | .error f => .error (.mem f)

/-- Store a runtime value at a pointer's element. -/
def storePtr? (p : PtrDesc) (v : EValue) (h : Heap) : Except Fault Heap :=
  match v.toNat? with
  | some n =>
      match Ptr.write? p h 0 n with
      | .ok h' => .ok h'
      | .error f => .error (.mem f)
  | none => .error .typeMismatch

/-- Evaluate an extended expression. -/
def evalE (l : EEnv) (h : Heap) : EExpr → Except Fault EValue
  | .boolLit _ b => .ok (.scalar (.bool b))
  | .u8Lit _ v => .ok (.scalar (.u8 v))
  | .u32Lit _ v => .ok (.scalar (.u32 v))
  | .u64Lit _ v => .ok (.scalar (.u64 v))
  | .usizeLit _ v => .ok (.scalar (.usize v))
  | .local _ x _ =>
      match EEnv.lookup l x with
      | some b => .ok b.val
      | none => .error (.unboundLocal x)
  | .cmp _ op a b => lift2 (cmp? op) (evalE l h a) (evalE l h b)
  | .addWrap _ a b => lift2 addWrap? (evalE l h a) (evalE l h b)
  | .add _ a b => lift2 add? (evalE l h a) (evalE l h b)
  | .sub _ a b => lift2 sub? (evalE l h a) (evalE l h b)
  | .bitOr _ a b => lift2 bitOr? (evalE l h a) (evalE l h b)
  | .shl _ a b => lift2 shl? (evalE l h a) (evalE l h b)
  | .andE _ a b =>
      match evalE l h a with
      | .ok (.scalar (.bool false)) => .ok (.scalar (.bool false))
      | .ok (.scalar (.bool true)) =>
          match evalE l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .orE _ a b =>
      match evalE l h a with
      | .ok (.scalar (.bool true)) => .ok (.scalar (.bool true))
      | .ok (.scalar (.bool false)) =>
          match evalE l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .notE _ e =>
      match evalE l h e with
      | .ok (.scalar (.bool v)) => .ok (.scalar (.bool (!v)))
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .loadByte _ sl i =>
      match evalE l h sl, evalE l h i with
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
      match evalE l h sl with
      | .ok (.slice sd) => .ok (.scalar (.usize (UInt64.ofNat sd.length)))
      | .ok _ => .error .typeMismatch
      | .error e => .error e
  | .coerce _ c e => lift1 (coerce? c) (evalE l h e)
  | .subslice _ sl lo hi =>
      match evalE l h sl, evalE l h lo, evalE l h hi with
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
  | .addPtr _ p i =>
      match evalE l h p, evalE l h i with
      | .ok pv, .ok iv => addPtr? pv iv
      | .error e, _ => .error e
      | _, .error e => .error e
  | .subPtr _ p i =>
      match evalE l h p, evalE l h i with
      | .ok pv, .ok iv => subPtr? pv iv
      | .error e, _ => .error e
      | _, .error e => .error e
  | .ptrLoad _ p i =>
      match evalE l h p, evalE l h i with
      | .ok pv, .ok iv =>
          match addPtr? pv iv with
          | .ok (.ptr pd) => loadPtr? pd h
          | .ok _ => .error .typeMismatch
          | .error e => .error e
      | .error e, _ => .error e
      | _, .error e => .error e
  | .derefPtr _ p =>
      match evalE l h p with
      | .ok (.ptr pd) => loadPtr? pd h
      | .ok _ => .error .typeMismatch
      | .error e => .error e

/-! ## Configurations, results, and steps -/

/-- The result an extended configuration reports at zero fuel. -/
inductive EResult where
  | returned (v : EValue) (h : Heap)
  | halted (h : Heap)
  | faulted (f : Fault)
  | exhausted

/-- The decidable summary of an extended result. -/
inductive EOutcome where
  | returned (v : EValue)
  | halted
  | faulted (f : Fault)
  | exhausted
deriving Repr, DecidableEq

namespace EResult

/-- The outcome of a result. -/
def outcome : EResult → EOutcome
  | .returned v _ => .returned v
  | .halted _ => .halted
  | .faulted f => .faulted f
  | .exhausted => .exhausted

end EResult

/-- Resume after a completed statement by popping continuation frames. -/
def finishE (locals : EEnv) (heap : Heap) : List EFrame → EConfig
  | [] => ⟨locals, heap, .done, []⟩
  | .seq b :: fs => ⟨locals, heap, .run b, fs⟩
  | .decl x :: fs => finishE (EEnv.drop locals x) heap fs
  | .block :: fs => finishE locals heap fs
  | .while cond body :: fs =>
      match evalE locals heap cond with
      | .ok (.scalar (.bool true)) =>
          ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finishE locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  /- A callee that falls off the end has no return value to bind, so the call
  faults rather than resuming the caller with a missing result. -/
  | .callDone _ _ _ _ :: fs => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  /- A void callee that falls off the end produces no value, so the caller
  resumes its continuation from the saved environment. -/
  | .callDoneVoid caller body :: fs => ⟨caller, heap, .run body, fs⟩

/-- Evaluate an argument list left to right. -/
def evalArgsE (locals : EEnv) (heap : Heap) : List EExpr → Except Fault (List EValue)
  | [] => .ok []
  | a :: rest =>
      match evalE locals heap a with
      | .ok v =>
          match evalArgsE locals heap rest with
          | .ok vs => .ok (v :: vs)
          | .error f => .error f
      | .error f => .error f

/-- Bind a value list to a parameter list in order. -/
def bindParamsE : List Param → List EValue → Except Fault EEnv
  | [], [] => .ok []
  | p :: ps, v :: vs =>
      if v.ty? == some p.ty then
        match bindParamsE ps vs with
        | .ok env => .ok (⟨p.id, v, .const⟩ :: env)
        | .error f => .error f
      else .error .typeMismatch
  | _, _ => .error .typeMismatch

/-- The nearest enclosing call frame and the frames below it. A void call frame
binds no result, so it is not the frame a `ret` consumes. -/
def dropToCall : List EFrame → Option (EEnv × LocalId × Mutability × EStmt × List EFrame)
  | [] => none
  | .callDone caller x m body :: fs => some (caller, x, m, body, fs)
  | _ :: fs => dropToCall fs

/-- The transition of a `ret` statement, consuming the nearest call frame. -/
def stepRetE (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
    (e : EExpr) : EConfig :=
  match evalE locals heap e with
  | .ok v =>
      match dropToCall fs with
      | some (caller, x, m, body, fs') =>
          ⟨⟨x, v, m⟩ :: caller, heap, .run body, .decl x :: fs'⟩
      | none => ⟨locals, heap, .ret v, []⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `ptrStore` statement. -/
def stepPtrStoreE (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
    (p i v : EExpr) : EConfig :=
  match evalE locals heap p, evalE locals heap i, evalE locals heap v with
  | .ok pv, .ok iv, .ok vv =>
      match addPtr? pv iv with
      | .ok (.ptr pd) =>
          match storePtr? pd vv heap with
          | .ok heap' => finishE locals heap' fs
          | .error f => ⟨locals, heap, .faulted f, fs⟩
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩

/-- The transition of a `derefStore` statement. -/
def stepDerefStoreE (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
    (p v : EExpr) : EConfig :=
  match evalE locals heap p, evalE locals heap v with
  | .ok (.ptr pd), .ok vv =>
      match storePtr? pd vv heap with
      | .ok heap' => finishE locals heap' fs
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e => ⟨locals, heap, .faulted e, fs⟩
  | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩

/-- The transition of a `call` statement: evaluate arguments left to right,
check each against the callee's parameter type, bind the parameters in a fresh
callee environment, push the caller's frame, and run the callee body. A void
callee pushes `callDoneVoid`, which resumes the caller without a result local;
a value callee pushes `callDone` with the result local and its mutability. -/
def stepCallE (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
    (callee : EFunc) (args : List EExpr) (m : Mutability) (x : LocalId)
    (body : EStmt) : EConfig :=
  match evalArgsE locals heap args with
  | .ok vs =>
      match bindParamsE callee.params vs with
      | .ok env =>
          match callee.ret with
          | none => ⟨env, heap, .run callee.body, .callDoneVoid locals body :: fs⟩
          | some _ => ⟨env, heap, .run callee.body, .callDone locals x m body :: fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One deterministic step of the extended machine. -/
def stepE : EConfig → EConfig
  | ⟨locals, heap, .run (.skip sp), fs⟩ =>
      finishE locals heap fs
  | ⟨locals, heap, .run (.seq sp a b), fs⟩ =>
      ⟨locals, heap, .run a, .seq b :: fs⟩
  | ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩ =>
      match evalE locals heap init with
      | .ok v => ⟨⟨x, v, m⟩ :: locals, heap, .run body, .decl x :: fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.assign sp x rhs), fs⟩ =>
      match evalE locals heap rhs with
      | .ok v =>
          match EEnv.assign? locals x v with
          | .ok locals' => finishE locals' heap fs
          | .error f => ⟨locals, heap, .faulted f, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.store sp sl i v), fs⟩ =>
      match evalE locals heap sl, evalE locals heap i, evalE locals heap v with
      | .ok (.slice sd), .ok iv, .ok vv =>
          match iv.toNat?, vv.asScalar with
          | some k, some (.u8 b) =>
              match Slice.write? sd heap k b with
              | .ok heap' => finishE locals heap' fs
              | .error f => ⟨locals, heap, .faulted (.mem f), fs⟩
          | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
      | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
      | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩
      | _, _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | ⟨locals, heap, .run (.block sp body), fs⟩ =>
      ⟨locals, heap, .run body, .block :: fs⟩
  | ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩ =>
      match evalE locals heap cond with
      | .ok (.scalar (.bool true)) => ⟨locals, heap, .run then_, fs⟩
      | .ok (.scalar (.bool false)) => ⟨locals, heap, .run else_, fs⟩
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.while sp cond body), fs⟩ =>
      match evalE locals heap cond with
      | .ok (.scalar (.bool true)) =>
          ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finishE locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.ret sp e), fs⟩ => stepRetE locals heap fs sp e
  | ⟨locals, heap, .run (.ptrStore sp p i v), fs⟩ =>
      stepPtrStoreE locals heap fs sp p i v
  | ⟨locals, heap, .run (.derefStore sp p v), fs⟩ =>
      stepDerefStoreE locals heap fs sp p v
  | ⟨locals, heap, .run (.call sp callee args m x body), fs⟩ =>
      stepCallE locals heap fs sp callee args m x body
  | c => c

/-- The extended one-step relation. -/
inductive EStep : EConfig → EConfig → Prop where
  | skip (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span) :
      EStep ⟨locals, heap, .run (.skip sp), fs⟩ (finishE locals heap fs)
  | seq (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (a b : EStmt) :
      EStep ⟨locals, heap, .run (.seq sp a b), fs⟩
        ⟨locals, heap, .run a, .seq b :: fs⟩
  | decl (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (m : Mutability) (x : LocalId) (ty : Ty) (init : EExpr) (body : EStmt) :
      EStep ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩
        (stepE ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩)
  | assign (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (x : LocalId) (rhs : EExpr) :
      EStep ⟨locals, heap, .run (.assign sp x rhs), fs⟩
        (stepE ⟨locals, heap, .run (.assign sp x rhs), fs⟩)
  | store (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (sl i v : EExpr) :
      EStep ⟨locals, heap, .run (.store sp sl i v), fs⟩
        (stepE ⟨locals, heap, .run (.store sp sl i v), fs⟩)
  | block (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (body : EStmt) :
      EStep ⟨locals, heap, .run (.block sp body), fs⟩
        ⟨locals, heap, .run body, .block :: fs⟩
  | ite (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (cond : EExpr) (then_ else_ : EStmt) :
      EStep ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩
        (stepE ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩)
  | «while» (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (cond : EExpr) (body : EStmt) :
      EStep ⟨locals, heap, .run (.while sp cond body), fs⟩
        (stepE ⟨locals, heap, .run (.while sp cond body), fs⟩)
  | ret (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (e : EExpr) :
      EStep ⟨locals, heap, .run (.ret sp e), fs⟩ (stepRetE locals heap fs sp e)
  | ptrStore (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (p i v : EExpr) :
      EStep ⟨locals, heap, .run (.ptrStore sp p i v), fs⟩
        (stepPtrStoreE locals heap fs sp p i v)
  | derefStore (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (p v : EExpr) :
      EStep ⟨locals, heap, .run (.derefStore sp p v), fs⟩
        (stepDerefStoreE locals heap fs sp p v)
  | call (locals : EEnv) (heap : Heap) (fs : List EFrame) (sp : Span)
      (callee : EFunc) (args : List EExpr) (m : Mutability) (x : LocalId)
      (body : EStmt) :
      EStep ⟨locals, heap, .run (.call sp callee args m x body), fs⟩
        (stepCallE locals heap fs sp callee args m x body)

/-- Iterating the extended step function. -/
def iterateE : Nat → EConfig → EConfig
  | 0, c => c
  | n + 1, c => iterateE n (stepE c)

/-- A run of a fixed number of extended steps. -/
inductive ESteps : Nat → EConfig → EConfig → Prop where
  | zero (c : EConfig) : ESteps 0 c c
  | succ {n : Nat} {c c' c'' : EConfig} (h : EStep c c') (hs : ESteps n c' c'') :
      ESteps (n + 1) c c''

/-- Every extended step is the step function. -/
theorem stepE_sound {c c' : EConfig} (h : EStep c c') : stepE c = c' := by
  cases h <;> rfl

end Zjson.JsonSurface.DenoteExt
