/-
The independent surface machine.

It mirrors the core machine at statement granularity: one frame per core frame
form, one control state, one step constructor per resolved statement form, and
an expression evaluator defined structurally over the resolved IR. The
translation `toCoreConfig` relates a surface configuration to the core
configuration with the same locals, heap, and residual frames; `DenoteConfig`
is that relation. This module fixes the surface machine vocabulary that
`Simulation.lean` relates to the core.
-/

import Zjson.JsonSurface.Denote.IR
import Zjson.Semantics.Exec.Config
import Zjson.Semantics.Model.Basic
import Zjson.Core.Basic

namespace Zjson.JsonSurface.Denote

open Zjson.Core (LocalId Mutability Ty)
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## Surface configurations -/

/-- A surface continuation frame: what to resume when the current statement
completes. It mirrors `Exec.Frame`, carrying `SStmt` and `SExpr`. -/
inductive SFrame where
  | seq (b : SStmt)
  | decl (x : LocalId)
  | block
  | while (cond : SExpr) (body : SStmt)
deriving Repr

/-- The surface machine's control. -/
inductive SCtrl where
  | run (s : SStmt)
  | ret (v : Value)
  | done
  | faulted (f : Fault)
deriving Repr

/-- A surface machine configuration. -/
structure SConfig where
  locals : Env
  heap   : Heap
  ctrl   : SCtrl
  frames : List SFrame

namespace SConfig

/-- The initial configuration of a surface body. -/
def initial (locals : Env) (heap : Heap) (s : SStmt) : SConfig :=
  ⟨locals, heap, .run s, []⟩

end SConfig

/-! ## Surface expression evaluation -/

/-- Evaluate a resolved expression in a local environment and a heap. Its
cases mirror the core evaluator, including short-circuit `andE`/`orE` and the
direct `notE` case. Faults are values, not exceptions. -/
def evalS (l : Env) (h : Heap) : SExpr → Except Fault Value
  | .boolLit _ b => .ok (.scalar (.bool b))
  | .u8Lit _ v => .ok (.scalar (.u8 v))
  | .u32Lit _ v => .ok (.scalar (.u32 v))
  | .u64Lit _ v => .ok (.scalar (.u64 v))
  | .usizeLit _ v => .ok (.scalar (.usize v))
  | .local _ x _ =>
      match Env.lookup l x with
      | some b => .ok b.val
      | none => .error (.unboundLocal x)
  | .cmp _ op a b => lift2 (cmp? op) (evalS l h a) (evalS l h b)
  | .addWrap _ a b => lift2 addWrap? (evalS l h a) (evalS l h b)
  | .add _ a b => lift2 add? (evalS l h a) (evalS l h b)
  | .sub _ a b => lift2 sub? (evalS l h a) (evalS l h b)
  | .andE _ a b =>
      match evalS l h a with
      | .ok (.scalar (.bool false)) => .ok (.scalar (.bool false))
      | .ok (.scalar (.bool true)) =>
          match evalS l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .orE _ a b =>
      match evalS l h a with
      | .ok (.scalar (.bool true)) => .ok (.scalar (.bool true))
      | .ok (.scalar (.bool false)) =>
          match evalS l h b with
          | .ok (.scalar (.bool v)) => .ok (.scalar (.bool v))
          | .ok _ => .error .typeMismatch
          | .error f => .error f
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .notE _ e =>
      match evalS l h e with
      | .ok (.scalar (.bool v)) => .ok (.scalar (.bool (!v)))
      | .ok _ => .error .typeMismatch
      | .error f => .error f
  | .loadByte _ sl i =>
      match evalS l h sl, evalS l h i with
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
      match evalS l h sl with
      | .ok (.slice sd) => .ok (.scalar (.usize (UInt64.ofNat sd.length)))
      | .ok _ => .error .typeMismatch
      | .error e => .error e
  | .coerce _ c e => lift1 (coerce? c) (evalS l h e)
  | .subslice _ sl lo hi =>
      match evalS l h sl, evalS l h lo, evalS l h hi with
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

/-! ## Surface steps -/

/-- Resume after a completed statement by popping continuation frames. -/
def finishS (locals : Env) (heap : Heap) : List SFrame → SConfig
  | [] => ⟨locals, heap, .done, []⟩
  | .seq b :: fs => ⟨locals, heap, .run b, fs⟩
  | .decl x :: fs => finishS (Env.drop locals x) heap fs
  | .block :: fs => finishS locals heap fs
  | .while cond body :: fs =>
      match evalS locals heap cond with
      | .ok (.scalar (.bool true)) => ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finishS locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `skip` statement. -/
def stepSkipS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span) : SConfig :=
  finishS locals heap fs

/-- The transition of a `seq` statement. -/
def stepSeqS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (a b : SStmt) : SConfig :=
  ⟨locals, heap, .run a, .seq b :: fs⟩

/-- The transition of a `decl` statement. -/
def stepDeclS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (m : Mutability) (x : LocalId) (ty : Ty) (init : SExpr) (body : SStmt) : SConfig :=
  match evalS locals heap init with
  | .ok v => ⟨⟨x, v, m⟩ :: locals, heap, .run body, .decl x :: fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of an `assign` statement. -/
def stepAssignS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (x : LocalId) (rhs : SExpr) : SConfig :=
  match evalS locals heap rhs with
  | .ok v =>
      match Env.assign? locals x v with
      | .ok locals' => finishS locals' heap fs
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `store` statement. -/
def stepStoreS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (sl i v : SExpr) : SConfig :=
  match evalS locals heap sl, evalS locals heap i, evalS locals heap v with
  | .ok (.slice sd), .ok iv, .ok bv =>
      match iv.toNat?, bv.asScalar with
      | some k, some (.u8 b) =>
          match Slice.write? sd heap k b with
          | .ok heap' => finishS locals heap' fs
          | .error f => ⟨locals, heap, .faulted (.mem f), fs⟩
      | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩
  | _, _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩

/-- The transition of a `block` statement. -/
def stepBlockS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (body : SStmt) : SConfig :=
  ⟨locals, heap, .run body, .block :: fs⟩

/-- The transition of an `ite` statement. -/
def stepIteS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (cond : SExpr) (then_ else_ : SStmt) : SConfig :=
  match evalS locals heap cond with
  | .ok (.scalar (.bool true)) => ⟨locals, heap, .run then_, fs⟩
  | .ok (.scalar (.bool false)) => ⟨locals, heap, .run else_, fs⟩
  | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `while` statement. -/
def stepWhileS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (cond : SExpr) (body : SStmt) : SConfig :=
  match evalS locals heap cond with
  | .ok (.scalar (.bool true)) => ⟨locals, heap, .run body, .while cond body :: fs⟩
  | .ok (.scalar (.bool false)) => finishS locals heap fs
  | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `ret` statement. -/
def stepRetS (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (e : SExpr) : SConfig :=
  match evalS locals heap e with
  | .ok v => ⟨locals, heap, .ret v, []⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One deterministic surface step. Terminal configurations are fixed points. -/
def stepS : SConfig → SConfig
  | ⟨locals, heap, .run (.skip sp), fs⟩ => stepSkipS locals heap fs sp
  | ⟨locals, heap, .run (.seq sp a b), fs⟩ => stepSeqS locals heap fs sp a b
  | ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩ =>
      stepDeclS locals heap fs sp m x ty init body
  | ⟨locals, heap, .run (.assign sp x rhs), fs⟩ => stepAssignS locals heap fs sp x rhs
  | ⟨locals, heap, .run (.store sp sl i v), fs⟩ => stepStoreS locals heap fs sp sl i v
  | ⟨locals, heap, .run (.block sp body), fs⟩ => stepBlockS locals heap fs sp body
  | ⟨locals, heap, .run (.ite sp cond t e), fs⟩ => stepIteS locals heap fs sp cond t e
  | ⟨locals, heap, .run (.while sp cond body), fs⟩ =>
      stepWhileS locals heap fs sp cond body
  | ⟨locals, heap, .run (.ret sp e), fs⟩ => stepRetS locals heap fs sp e
  | c => c

/-- The one-step surface relation: one constructor for each resolved statement
form, mirroring the core `Step` constructors. -/
inductive SStep : SConfig → SConfig → Prop where
  | skip (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span) :
      SStep ⟨locals, heap, .run (.skip sp), fs⟩ (stepSkipS locals heap fs sp)
  | seq (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (a b : SStmt) :
      SStep ⟨locals, heap, .run (.seq sp a b), fs⟩ (stepSeqS locals heap fs sp a b)
  | decl (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (m : Mutability) (x : LocalId) (ty : Ty) (init : SExpr) (body : SStmt) :
      SStep ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩
        (stepDeclS locals heap fs sp m x ty init body)
  | assign (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (x : LocalId) (rhs : SExpr) :
      SStep ⟨locals, heap, .run (.assign sp x rhs), fs⟩
        (stepAssignS locals heap fs sp x rhs)
  | store (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (sl i v : SExpr) :
      SStep ⟨locals, heap, .run (.store sp sl i v), fs⟩
        (stepStoreS locals heap fs sp sl i v)
  | block (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (body : SStmt) :
      SStep ⟨locals, heap, .run (.block sp body), fs⟩ (stepBlockS locals heap fs sp body)
  | ite (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (cond : SExpr) (then_ else_ : SStmt) :
      SStep ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩
        (stepIteS locals heap fs sp cond then_ else_)
  | while (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (cond : SExpr) (body : SStmt) :
      SStep ⟨locals, heap, .run (.while sp cond body), fs⟩
        (stepWhileS locals heap fs sp cond body)
  | ret (locals : Env) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span) (e : SExpr) :
      SStep ⟨locals, heap, .run (.ret sp e), fs⟩ (stepRetS locals heap fs sp e)

/-- A run of a fixed number of surface steps. -/
inductive SSteps : Nat → SConfig → SConfig → Prop where
  | zero (sc : SConfig) : SSteps 0 sc sc
  | succ {n : Nat} {sc sc' sc'' : SConfig} (h : SStep sc sc') (hs : SSteps n sc' sc'') :
      SSteps (n + 1) sc sc''

/-! ## Translation to the core machine -/

/-- Map a surface frame to the core frame it mirrors. -/
def toCoreFrame : SFrame → Zjson.Semantics.Exec.Frame
  | .seq b => .seq (toCoreStmt b)
  | .decl x => .decl x
  | .block => .block
  | .while cond body => .while (toCoreExpr cond) (toCoreStmt body)

/-- Map surface control to core control. -/
def toCoreCtrl : SCtrl → Zjson.Semantics.Exec.Ctrl
  | .run s => .run (toCoreStmt s)
  | .ret v => .ret v
  | .done => .done
  | .faulted f => .faulted f

/-- Map a surface configuration to the core configuration with the same
locals, heap, and translated residual control and frames. -/
def toCoreConfig (sc : SConfig) : Zjson.Semantics.Exec.Config :=
  ⟨sc.locals, sc.heap, toCoreCtrl sc.ctrl, sc.frames.map toCoreFrame⟩

/-- The relation between a surface configuration and a core configuration: the
core configuration is exactly the translation of the surface one. -/
def DenoteConfig (sc : SConfig) (c : Zjson.Semantics.Exec.Config) : Prop :=
  c = toCoreConfig sc

/-! ## Outcomes and permissions -/

/-- The result a finished surface configuration reports at zero fuel. -/
def settleS (sc : SConfig) : Zjson.Semantics.Exec.Result :=
  match sc with
  | ⟨_, h, .done, _⟩ => .halted h
  | ⟨_, h, .ret v, _⟩ => .returned v h
  | ⟨_, _, .faulted f, _⟩ => .faulted f
  | ⟨_, _, .run _, _⟩ => .exhausted

/-- The decidable summary of a surface result. -/
def outcomeS (sc : SConfig) : Zjson.Semantics.Exec.Outcome :=
  (settleS sc).outcome

/-- The outcome a core configuration settles to at zero fuel. -/
def outcomeOf (c : Zjson.Semantics.Exec.Config) :
    Zjson.Semantics.Exec.Outcome :=
  c.settle.outcome

/-- Whether a fault is a dynamic fault: memory, overflow, or underflow. A
static fault (`unboundLocal`, `constAssign`, `typeMismatch`) is not. -/
def dynamicFault : Zjson.Semantics.Exec.Fault → Bool
  | .mem _ => true
  | .overflow => true
  | .underflow => true
  | .unboundLocal _ => false
  | .constAssign _ => false
  | .typeMismatch => false

/-- Whether an outcome is permitted at a result type: a return of that type, a
normal halt, a dynamic fault, or exhaustion. -/
def permits (ret : Zjson.Core.Ty) : Zjson.Semantics.Exec.Outcome → Bool
  | .returned v => decide (v.ty? = some ret)
  | .halted => true
  | .faulted f => dynamicFault f
  | .exhausted => true

/-- Propositional form of `permits`. -/
def Permits (ret : Zjson.Core.Ty) (o : Zjson.Semantics.Exec.Outcome) : Prop :=
  permits ret o = true

end Zjson.JsonSurface.Denote
