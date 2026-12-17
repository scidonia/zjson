import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Value
import Zjson.Semantics.Exec.Eval

namespace Zjson.Semantics.Exec

open Zjson.Core
open Zjson.Semantics.Model

/-! ## Configurations and results -/

/-- A continuation frame: what to resume when the current statement completes. -/
inductive Frame where
  | seq (b : Stmt)
  | decl (x : LocalId)
  | block
  | while (cond : Expr) (body : Stmt)
deriving Repr

/-- The machine's control. -/
inductive Ctrl where
  | run (s : Stmt)
  | ret (v : Value)
  | done
  | faulted (f : Fault)
deriving Repr

/-- A machine configuration: locals, heap, control, and continuation frames. -/
structure Config where
  locals : Env
  heap   : Heap
  ctrl   : Ctrl
  frames : List Frame

/-- The interpreter's result: a normal return, a normal completion without a
return, a semantic fault, or fuel exhaustion. -/
inductive Result where
  | returned (v : Value) (h : Heap)
  | halted (h : Heap)
  | faulted (f : Fault)
  | exhausted

/-- The decidable summary of an interpreter result. -/
inductive Outcome where
  | returned (v : Value)
  | halted
  | faulted (f : Fault)
  | exhausted
deriving Repr, BEq, DecidableEq

namespace Result

/-- The decidable summary of a result. -/
def outcome : Result → Outcome
  | .returned v _ => .returned v
  | .halted _ => .halted
  | .faulted f => .faulted f
  | .exhausted => .exhausted

/-- The byte at an allocation offset after a normal result. -/
def byteAt? : Result → AllocId → Nat → Option UInt8
  | .returned _ h, id, i => Heap.byte? h id i
  | .halted h, id, i => Heap.byte? h id i
  | _, _, _ => none

end Result

namespace Config

/-- Whether a configuration has finished, faulted, or returned. -/
def isTerminal (c : Config) : Bool :=
  match c.ctrl with
  | .run _ => false
  | _ => true

/-- The result a finished configuration reports at zero fuel. -/
def settle (c : Config) : Result :=
  match c with
  | ⟨_, h, .done, _⟩ => .halted h
  | ⟨_, h, .ret v, _⟩ => .returned v h
  | ⟨_, _, .faulted f, _⟩ => .faulted f
  | ⟨_, _, .run _, _⟩ => .exhausted

/-- The initial configuration of a function body. -/
def initial (locals : Env) (heap : Heap) (body : Stmt) : Config :=
  ⟨locals, heap, .run body, []⟩

end Config

/-- Resume after a completed statement by popping continuation frames. -/
def finish (locals : Env) (heap : Heap) : List Frame → Config
  | [] => ⟨locals, heap, .done, []⟩
  | .seq b :: fs => ⟨locals, heap, .run b, fs⟩
  | .decl x :: fs => finish (Env.drop locals x) heap fs
  | .block :: fs => finish locals heap fs
  | .while cond body :: fs =>
      match eval locals heap cond with
      | .ok (.scalar (.bool true)) => ⟨locals, heap, .run body, .while cond body :: fs⟩
      | .ok (.scalar (.bool false)) => finish locals heap fs
      | .ok _ => ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩
