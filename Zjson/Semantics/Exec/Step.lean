import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Value
import Zjson.Semantics.Exec.Eval
import Zjson.Semantics.Exec.Config

namespace Zjson.Semantics.Exec

open Zjson.Core
open Zjson.Semantics.Model

/-! ## The step function and the step relation -/

/-- The transition of a `skip` statement. -/
def stepSkip (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) : Config :=
  finish locals heap fs

/-- The transition of a `seq` statement. -/
def stepSeq (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (a b : Stmt) : Config :=
  ⟨locals, heap, .run a, .seq b :: fs⟩

/-- The transition of a `decl` statement. -/
def stepDecl (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (m : Mutability) (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt) : Config :=
  match eval locals heap init with
  | .ok v => ⟨⟨x, v, m⟩ :: locals, heap, .run body, .decl x :: fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of an `assign` statement. -/
def stepAssign (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (x : LocalId) (rhs : Expr) : Config :=
  match eval locals heap rhs with
  | .ok v =>
      match Env.assign? locals x v with
      | .ok locals' => finish locals' heap fs
      | .error f => ⟨locals, heap, .faulted f, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `store` statement. -/
def stepStore (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (sl i v : Expr) : Config :=
  match eval locals heap sl, eval locals heap i, eval locals heap v with
  | .ok (.slice sd), .ok iv, .ok bv =>
      match iv.toNat?, bv.asScalar with
      | some k, some (.u8 b) =>
          match Slice.write? sd heap k b with
          | .ok heap' => finish locals heap' fs
          | .error f => ⟨locals, heap, .faulted (.mem f), fs⟩
      | _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error e, _, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, .error e, _ => ⟨locals, heap, .faulted e, fs⟩
  | _, _, .error e => ⟨locals, heap, .faulted e, fs⟩
  | _, _, _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩

/-- The transition of a `block` statement. -/
def stepBlock (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (body : Stmt) : Config :=
  ⟨locals, heap, .run body, .block :: fs⟩

/-- The transition of an `ite` statement. -/
def stepIte (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (cond : Expr) (then_ else_ : Stmt) : Config :=
  match eval locals heap cond with
  | .ok (.scalar (.bool true)) => ⟨locals, heap, .run then_, fs⟩
  | .ok (.scalar (.bool false)) => ⟨locals, heap, .run else_, fs⟩
  | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `while` statement. -/
def stepWhile (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (cond : Expr) (body : Stmt) : Config :=
  match eval locals heap cond with
  | .ok (.scalar (.bool true)) => ⟨locals, heap, .run body, .while cond body :: fs⟩
  | .ok (.scalar (.bool false)) => finish locals heap fs
  | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- The transition of a `ret` statement. -/
def stepRet (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
    (e : Expr) : Config :=
  match eval locals heap e with
  | .ok v => ⟨locals, heap, .ret v, []⟩
  | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One deterministic step. Terminal configurations are fixed points. -/
def step : Config → Config
  | ⟨locals, heap, .run (.skip sp), fs⟩ => stepSkip locals heap fs sp
  | ⟨locals, heap, .run (.seq sp a b), fs⟩ => stepSeq locals heap fs sp a b
  | ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩ =>
      stepDecl locals heap fs sp m x ty init body
  | ⟨locals, heap, .run (.assign sp x rhs), fs⟩ => stepAssign locals heap fs sp x rhs
  | ⟨locals, heap, .run (.store sp sl i v), fs⟩ => stepStore locals heap fs sp sl i v
  | ⟨locals, heap, .run (.block sp body), fs⟩ => stepBlock locals heap fs sp body
  | ⟨locals, heap, .run (.ite sp cond t e), fs⟩ => stepIte locals heap fs sp cond t e
  | ⟨locals, heap, .run (.while sp cond body), fs⟩ => stepWhile locals heap fs sp cond body
  | ⟨locals, heap, .run (.ret sp e), fs⟩ => stepRet locals heap fs sp e
  | c => c

/-- The one-step relation: one constructor for each admitted statement form. -/
inductive Step : Config → Config → Prop where
  | skip (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) :
      Step ⟨locals, heap, .run (.skip sp), fs⟩ (stepSkip locals heap fs sp)
  | seq (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) (a b : Stmt) :
      Step ⟨locals, heap, .run (.seq sp a b), fs⟩ (stepSeq locals heap fs sp a b)
  | decl (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) (m : Mutability)
      (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt) :
      Step ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩
        (stepDecl locals heap fs sp m x ty init body)
  | assign (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
      (x : LocalId) (rhs : Expr) :
      Step ⟨locals, heap, .run (.assign sp x rhs), fs⟩ (stepAssign locals heap fs sp x rhs)
  | store (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
      (sl i v : Expr) :
      Step ⟨locals, heap, .run (.store sp sl i v), fs⟩ (stepStore locals heap fs sp sl i v)
  | block (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) (body : Stmt) :
      Step ⟨locals, heap, .run (.block sp body), fs⟩ (stepBlock locals heap fs sp body)
  | ite (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
      (cond : Expr) (then_ else_ : Stmt) :
      Step ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩
        (stepIte locals heap fs sp cond then_ else_)
  | while (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span)
      (cond : Expr) (body : Stmt) :
      Step ⟨locals, heap, .run (.while sp cond body), fs⟩
        (stepWhile locals heap fs sp cond body)
  | ret (locals : Env) (heap : Heap) (fs : List Frame) (sp : Span) (e : Expr) :
      Step ⟨locals, heap, .run (.ret sp e), fs⟩ (stepRet locals heap fs sp e)

/-- Iterating the step function. -/
def iterate : Nat → Config → Config
  | 0, c => c
  | n + 1, c => iterate n (step c)

/-- A run of a fixed number of steps. -/
inductive Steps : Nat → Config → Config → Prop where
  | zero (c : Config) : Steps 0 c c
  | succ {n : Nat} {c c' c'' : Config} (h : Step c c') (hs : Steps n c' c'') :
      Steps (n + 1) c c''

/-- Every successful step is the step function. -/
theorem step_sound {c c' : Config} (h : Step c c') : step c = c' := by
  cases h <;> rfl

/-- The step relation is deterministic. -/
theorem step_deterministic {c c₁ c₂ : Config} (h₁ : Step c c₁) (h₂ : Step c c₂) :
    c₁ = c₂ := by
  rw [← step_sound h₁, ← step_sound h₂]

/-- A step starts from a run control. -/
theorem Step.ctrl_run {c c' : Config} (h : Step c c') : ∃ s : Stmt, c.ctrl = .run s := by
  cases h <;> exact ⟨_, rfl⟩

/-- A bounded run followed by the step function agrees with iteration. -/
theorem steps_sound {n : Nat} {c c' : Config} (h : Steps n c c') :
    iterate n c = c' := by
  induction h with
  | zero c => rfl
  | succ h hs ih =>
      simpa [iterate, step_sound h] using ih
