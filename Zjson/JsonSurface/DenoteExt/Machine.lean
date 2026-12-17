/-
The independent surface machine over the extended resolved IR.

It mirrors the extended core machine (`Zjson.JsonSurface.DenoteExt.Core`) at
statement granularity: one frame per core frame form (including the call frame),
one control state, one step constructor per resolved statement form, and an
expression evaluator defined structurally over the resolved IR. The translation
`toEConfig` relates a surface configuration to the extended core configuration
with the same locals, heap, and residual frames; `DenoteConfig` is that
relation. This module fixes the surface machine vocabulary that `Simulation.lean`
relates to the extended core.
-/

import Zjson.JsonSurface.DenoteExt.IR
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.Semantics.Model.Basic
import Zjson.Core.Basic

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core (LocalId Mutability Ty)
open Zjson.Semantics.Model

/-! ## Surface configurations -/

/-- A surface continuation frame. -/
inductive SFrame where
  | seq (b : SStmt)
  | decl (x : LocalId)
  | block
  | while (cond : SExpr) (body : SStmt)
  | callDone (caller : EEnv) (x : LocalId) (m : Mutability) (body : SStmt)
  | callDoneVoid (caller : EEnv) (body : SStmt)
deriving Repr

/-- The surface machine's control. -/
inductive SCtrl where
  | run (s : SStmt)
  | ret (v : EValue)
  | done
  | faulted (f : Fault)
deriving Repr

/-- A surface machine configuration. -/
structure SConfig where
  locals : EEnv
  heap   : Heap
  ctrl   : SCtrl
  frames : List SFrame

namespace SConfig

/-- The initial configuration of a surface body. -/
def initial (locals : EEnv) (heap : Heap) (s : SStmt) : SConfig :=
  ⟨locals, heap, .run s, []⟩

end SConfig

/-! ## Surface expression evaluation -/

/-- Evaluate a resolved expression in a local environment and a heap. Its cases
mirror the extended evaluator, including the four pointer forms and the
short-circuit connectives. -/
def evalS (l : EEnv) (h : Heap) : SExpr → Except Fault EValue
  | .boolLit _ b => .ok (.scalar (.bool b))
  | .u8Lit _ v => .ok (.scalar (.u8 v))
  | .u32Lit _ v => .ok (.scalar (.u32 v))
  | .u64Lit _ v => .ok (.scalar (.u64 v))
  | .usizeLit _ v => .ok (.scalar (.usize v))
  | .local _ x _ =>
      match EEnv.lookup l x with
      | some b => .ok b.val
      | none => .error (.unboundLocal x)
  | .cmp _ op a b => lift2 (cmp? op) (evalS l h a) (evalS l h b)
  | .addWrap _ a b => lift2 addWrap? (evalS l h a) (evalS l h b)
  | .add _ a b => lift2 add? (evalS l h a) (evalS l h b)
  | .sub _ a b => lift2 sub? (evalS l h a) (evalS l h b)
  | .bitOr _ a b => lift2 bitOr? (evalS l h a) (evalS l h b)
  | .shl _ a b => lift2 shl? (evalS l h a) (evalS l h b)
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
  | .addPtr _ p i =>
      match evalS l h p, evalS l h i with
      | .ok pv, .ok iv => addPtr? pv iv
      | .error e, _ => .error e
      | _, .error e => .error e
  | .subPtr _ p i =>
      match evalS l h p, evalS l h i with
      | .ok pv, .ok iv => subPtr? pv iv
      | .error e, _ => .error e
      | _, .error e => .error e
  | .ptrLoad _ p i =>
      match evalS l h p, evalS l h i with
      | .ok pv, .ok iv =>
          match addPtr? pv iv with
          | .ok (.ptr pd) => loadPtr? pd h
          | .ok _ => .error .typeMismatch
          | .error e => .error e
      | .error e, _ => .error e
      | _, .error e => .error e
  | .derefPtr _ p =>
      match evalS l h p with
      | .ok (.ptr pd) => loadPtr? pd h
      | .ok _ => .error .typeMismatch
      | .error e => .error e

/-! ## Surface steps -/

/-- Resume after a completed statement by popping continuation frames. -/
def finishS (locals : EEnv) (heap : Heap) : List SFrame → SConfig
  | [] => ⟨locals, heap, .done, []⟩
  | .seq b :: fs => ⟨locals, heap, .run b, fs⟩
  | .decl x :: fs => finishS (EEnv.drop locals x) heap fs
  | .block :: fs => finishS locals heap fs
  | .while cond body :: fs =>
      match evalS locals heap cond with
      | .ok (.scalar (.bool true)) =>
          ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finishS locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .callDone _ _ _ _ :: fs => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .callDoneVoid caller body :: fs => ⟨caller, heap, .run body, fs⟩

/-- Evaluate an argument list left to right. -/
def evalArgsS (locals : EEnv) (heap : Heap) : List SExpr → Except Fault (List EValue)
  | [] => .ok []
  | a :: rest =>
      match evalS locals heap a with
      | .ok v =>
          match evalArgsS locals heap rest with
          | .ok vs => .ok (v :: vs)
          | .error f => .error f
      | .error f => .error f

/-- Bind a value list to a parameter list in order. -/
def bindParamsS : List Zjson.Core.Param → List EValue → Except Fault EEnv
  | [], [] => .ok []
  | p :: ps, v :: vs =>
      if EValue.ty? v == some (Zjson.Core.Param.ty p) then
        match bindParamsS ps vs with
        | .ok env =>
            .ok (⟨Zjson.Core.Param.id p, v, .const⟩ :: env)
        | .error f => .error f
      else .error .typeMismatch
  | _, _ => .error .typeMismatch

/-- The nearest enclosing call frame and the frames below it. -/
def dropToCallS :
    List SFrame → Option (EEnv × LocalId × Mutability × SStmt × List SFrame)
  | [] => none
  | .callDone caller x m body :: fs => some (caller, x, m, body, fs)
  | _ :: fs => dropToCallS fs

/-- The transition of a `ret` statement, consuming the nearest call frame. -/
def stepRetS (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (e : SExpr) : SConfig :=
  match evalS locals heap e with
  | .ok v =>
      match dropToCallS fs with
      | some (caller, x, m, body, fs') =>
          ⟨⟨x, v, m⟩ :: caller, heap, .run body, .decl x :: fs'⟩
      | none => ⟨locals, heap, .ret v, []⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `ptrStore` statement. -/
def stepPtrStoreS (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (p i v : SExpr) : SConfig :=
  match evalS locals heap p, evalS locals heap i, evalS locals heap v with
  | .ok pv, .ok iv, .ok vv =>
      match addPtr? pv iv with
      | .ok (.ptr pd) =>
          match storePtr? pd vv heap with
          | .ok heap' => finishS locals heap' fs
          | .error f => ⟨locals, heap, .faulted f, fs⟩
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩

/-- The transition of a `derefStore` statement. -/
def stepDerefStoreS (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (p v : SExpr) : SConfig :=
  match evalS locals heap p, evalS locals heap v with
  | .ok (.ptr pd), .ok vv =>
      match storePtr? pd vv heap with
      | .ok heap' => finishS locals heap' fs
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e => ⟨locals, heap, .faulted e, fs⟩
  | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩

/-- The transition of a `call` statement. A void callee pushes
`callDoneVoid`; a value callee pushes `callDone` with the result local. -/
def stepCallS (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
    (callee : SFunc) (args : List SExpr) (m : Mutability) (x : LocalId)
    (body : SStmt) : SConfig :=
  match evalArgsS locals heap args with
  | .ok vs =>
      match bindParamsS callee.params vs with
      | .ok env =>
          match callee.ret with
          | none => ⟨env, heap, .run callee.body, .callDoneVoid locals body :: fs⟩
          | some _ => ⟨env, heap, .run callee.body, .callDone locals x m body :: fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One deterministic surface step. -/
def stepS : SConfig → SConfig
  | ⟨locals, heap, .run (.skip sp), fs⟩ => finishS locals heap fs
  | ⟨locals, heap, .run (.seq sp a b), fs⟩ =>
      ⟨locals, heap, .run a, .seq b :: fs⟩
  | ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩ =>
      match evalS locals heap init with
      | .ok v => ⟨⟨x, v, m⟩ :: locals, heap, .run body, .decl x :: fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.assign sp x rhs), fs⟩ =>
      match evalS locals heap rhs with
      | .ok v =>
          match EEnv.assign? locals x v with
          | .ok locals' => finishS locals' heap fs
          | .error f => ⟨locals, heap, .faulted f, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.store sp sl i v), fs⟩ =>
      match evalS locals heap sl, evalS locals heap i, evalS locals heap v with
      | .ok (.slice sd), .ok iv, .ok vv =>
          match iv.toNat?, EValue.asScalar vv with
          | some k, some (.u8 b) =>
              match Slice.write? sd heap k b with
              | .ok heap' => finishS locals heap' fs
              | .error f => ⟨locals, heap, .faulted (.mem f), fs⟩
          | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
      | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
      | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩
      | _, _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | ⟨locals, heap, .run (.block sp body), fs⟩ =>
      ⟨locals, heap, .run body, .block :: fs⟩
  | ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩ =>
      match evalS locals heap cond with
      | .ok (.scalar (.bool true)) => ⟨locals, heap, .run then_, fs⟩
      | .ok (.scalar (.bool false)) => ⟨locals, heap, .run else_, fs⟩
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.while sp cond body), fs⟩ =>
      match evalS locals heap cond with
      | .ok (.scalar (.bool true)) =>
          ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finishS locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | ⟨locals, heap, .run (.ret sp e), fs⟩ => stepRetS locals heap fs sp e
  | ⟨locals, heap, .run (.ptrStore sp p i v), fs⟩ =>
      stepPtrStoreS locals heap fs sp p i v
  | ⟨locals, heap, .run (.derefStore sp p v), fs⟩ =>
      stepDerefStoreS locals heap fs sp p v
  | ⟨locals, heap, .run (.call sp callee args m x body), fs⟩ =>
      stepCallS locals heap fs sp callee args m x body
  | c => c

/-- The one-step surface relation. -/
inductive SStep : SConfig → SConfig → Prop where
  | skip (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span) :
      SStep ⟨locals, heap, .run (.skip sp), fs⟩ (finishS locals heap fs)
  | seq (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (a b : SStmt) :
      SStep ⟨locals, heap, .run (.seq sp a b), fs⟩
        ⟨locals, heap, .run a, .seq b :: fs⟩
  | decl (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (m : Mutability) (x : LocalId) (ty : Ty) (init : SExpr) (body : SStmt) :
      SStep ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩
        (stepS ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩)
  | assign (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (x : LocalId) (rhs : SExpr) :
      SStep ⟨locals, heap, .run (.assign sp x rhs), fs⟩
        (stepS ⟨locals, heap, .run (.assign sp x rhs), fs⟩)
  | store (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (sl i v : SExpr) :
      SStep ⟨locals, heap, .run (.store sp sl i v), fs⟩
        (stepS ⟨locals, heap, .run (.store sp sl i v), fs⟩)
  | block (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (body : SStmt) :
      SStep ⟨locals, heap, .run (.block sp body), fs⟩
        ⟨locals, heap, .run body, .block :: fs⟩
  | ite (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (cond : SExpr) (then_ else_ : SStmt) :
      SStep ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩
        (stepS ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩)
  | «while» (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (cond : SExpr) (body : SStmt) :
      SStep ⟨locals, heap, .run (.while sp cond body), fs⟩
        (stepS ⟨locals, heap, .run (.while sp cond body), fs⟩)
  | ret (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span) (e : SExpr) :
      SStep ⟨locals, heap, .run (.ret sp e), fs⟩ (stepRetS locals heap fs sp e)
  | ptrStore (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (p i v : SExpr) :
      SStep ⟨locals, heap, .run (.ptrStore sp p i v), fs⟩
        (stepPtrStoreS locals heap fs sp p i v)
  | derefStore (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (p v : SExpr) :
      SStep ⟨locals, heap, .run (.derefStore sp p v), fs⟩
        (stepDerefStoreS locals heap fs sp p v)
  | call (locals : EEnv) (heap : Heap) (fs : List SFrame) (sp : Zjson.Surface.Span)
      (callee : SFunc) (args : List SExpr) (m : Mutability)
      (x : LocalId) (body : SStmt) :
      SStep ⟨locals, heap, .run (.call sp callee args m x body), fs⟩
        (stepCallS locals heap fs sp callee args m x body)

/-- A run of a fixed number of surface steps. -/
inductive SSteps : Nat → SConfig → SConfig → Prop where
  | zero (sc : SConfig) : SSteps 0 sc sc
  | succ {n : Nat} {sc sc' sc'' : SConfig} (h : SStep sc sc') (hs : SSteps n sc' sc'') :
      SSteps (n + 1) sc sc''

/-! ## Translation to the extended core machine -/

/-- Map a surface frame to the extended core frame it mirrors. -/
def toEFrame : SFrame → EFrame
  | .seq b => .seq (toEStmt b)
  | .decl x => .decl x
  | .block => .block
  | .while cond body => .while (toEExpr cond) (toEStmt body)
  | .callDone caller x m body => .callDone caller x m (toEStmt body)
  | .callDoneVoid caller body => .callDoneVoid caller (toEStmt body)

/-- Map surface control to extended core control. -/
def toECtrl : SCtrl → ECtrl
  | .run s => .run (toEStmt s)
  | .ret v => .ret v
  | .done => .done
  | .faulted f => .faulted f

/-- Map a surface configuration to the extended core configuration with the
same locals, heap, and translated residual control and frames. -/
def toEConfig (sc : SConfig) : EConfig :=
  ⟨sc.locals, sc.heap, toECtrl sc.ctrl, sc.frames.map toEFrame⟩

/-- The relation between a surface configuration and an extended core
configuration: the core configuration is exactly the translation. -/
def DenoteConfig (sc : SConfig) (c : EConfig) : Prop := c = toEConfig sc

/-! ## Outcomes and permissions -/

/-- The result a finished surface configuration reports. -/
def settleS (sc : SConfig) : EResult :=
  match sc with
  | ⟨_, h, .done, _⟩ => .halted h
  | ⟨_, h, .ret v, _⟩ => .returned v h
  | ⟨_, _, .faulted f, _⟩ => .faulted f
  | ⟨_, _, .run _, _⟩ => .exhausted

/-- The decidable summary of a surface result. -/
def outcomeS (sc : SConfig) : EOutcome := (settleS sc).outcome

/-- The outcome an extended core configuration settles to. -/
def outcomeOf (c : EConfig) : EOutcome :=
  match c with
  | ⟨_, h, .done, _⟩ => .halted
  | ⟨_, h, .ret v, _⟩ => .returned v
  | ⟨_, _, .faulted f, _⟩ => .faulted f
  | ⟨_, _, .run _, _⟩ => .exhausted

/-- Whether a fault is a dynamic fault: memory, overflow, or underflow. -/
def dynamicFault : Fault → Bool
  | .mem _ => true
  | .overflow => true
  | .underflow => true
  | .unboundLocal _ => false
  | .constAssign _ => false
  | .typeMismatch => false

/-- Whether an outcome is permitted at a result type. `none` is the void
result: no value may be returned, while a halt is the admitted completion. -/
def permits (ret : Option Ty) : EOutcome → Bool
  | .returned v =>
      match ret with
      | some t => decide (v.ty? = some t)
      | none => false
  | .halted => true
  | .faulted f => dynamicFault f
  | .exhausted => true

/-- Propositional form of `permits`. -/
def Permits (ret : Option Ty) (o : EOutcome) : Prop := permits ret o = true

end Zjson.JsonSurface.DenoteExt
