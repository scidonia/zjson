/-
The kernel surface and kernel core machines.

`stepK`/`stepKE` are the L5 surface/core step functions (`stepS`/`stepE`) except
at two kernel boundaries. First, at a statement-root call whose callee name is
in the extern table the one step is the boundary: the arguments are evaluated
left to right, checked with `Aty.listAdmits`, the oracle is consulted, the
result is checked with `Aty.admits`, and the result local is bound under a
`.decl` frame with no heap effect. The callee's body is not a parameter of the
extraction — `ExtCall` drops the callee `SFunc` — so the boundary cannot run a
body. Second, every other step is L5's own step.

The relations `KStep` and `KStepE` carry a side condition that keeps the extern
call out of the `core` case; `KSteps`/`KESteps` are their fixed-length
closures.
-/

import Zjson.JsonSurface.DenoteKernel.Aty
import Zjson.JsonSurface.DenoteExt.Machine
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.DenoteExt.IR

namespace Zjson.JsonSurface.DenoteKernel

open Zjson.Core (LocalId Mutability)
open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model

/-! ## The surface boundary -/

/-- A resolved surface extern call. The callee's body is dropped at extraction,
so the boundary step cannot run it. -/
structure ExtCall where
  sig  : ExternSig
  span : Zjson.Surface.Span
  args : List SExpr
  m    : Mutability
  x    : LocalId
  body : SStmt
deriving Repr

/-- Recognise a surface configuration whose control is a statement-root call to
an extern, and return the boundary data. -/
def externCall? (X : List ExternSig) : SConfig → Option ExtCall
  | ⟨_, _, .run (.call sp callee args m x body), _⟩ =>
      match X.find? (fun s => s.name == callee.name) with
      | some sig => some ⟨sig, sp, args, m, x, body⟩
      | none => none
  | _ => none

/-- One extern boundary step on the surface: evaluate the arguments left to
right, admit them, consult the oracle, admit the result, and bind the result
local under a `.decl` frame. A missing answer and an out-of-range result are
both `.typeMismatch`. The heap is unchanged. -/
def stepExternS (Ω : Oracle) (ec : ExtCall) (sc : SConfig) : SConfig :=
  match sc with
  | ⟨locals, heap, _, fs⟩ =>
      match evalArgsS locals heap ec.args with
      | .ok vs =>
          if Aty.listAdmits ec.sig.params vs then
            match Ω ec.sig.name vs with
            | some v =>
                if ec.sig.ret.admits v then
                  ⟨⟨ec.x, v, ec.m⟩ :: locals, heap, .run ec.body,
                    SFrame.decl ec.x :: fs⟩
                else ⟨locals, heap, .faulted .typeMismatch, fs⟩
            | none => ⟨locals, heap, .faulted .typeMismatch, fs⟩
          else ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One kernel surface step: the boundary step when the control is an extern
call, and L5's surface step otherwise. -/
def stepK (X : List ExternSig) (Ω : Oracle) (sc : SConfig) : SConfig :=
  match externCall? X sc with
  | some ec => stepExternS Ω ec sc
  | none => stepS sc

/-- The kernel surface one-step relation. The `extern` case is the boundary
step and the `core` case is L5's surface step, excluded from the boundary. -/
inductive KStep (X : List ExternSig) (Ω : Oracle) : SConfig → SConfig → Prop where
  | core {sc sc' : SConfig} (h : SStep sc sc') (hx : externCall? X sc = none) :
      KStep X Ω sc sc'
  | extern {sc : SConfig} (ec : ExtCall) (hx : externCall? X sc = some ec) :
      KStep X Ω sc (stepExternS Ω ec sc)

/-- A run of a fixed number of kernel surface steps. -/
inductive KSteps (X : List ExternSig) (Ω : Oracle) :
    Nat → SConfig → SConfig → Prop where
  | zero (sc : SConfig) : KSteps X Ω 0 sc sc
  | succ {n : Nat} {sc sc' sc'' : SConfig}
      (h : KStep X Ω sc sc') (hs : KSteps X Ω n sc' sc'') :
      KSteps X Ω (n + 1) sc sc''

/-- Iterate the kernel surface step function. -/
def iterateK (X : List ExternSig) (Ω : Oracle) : Nat → SConfig → SConfig
  | 0, sc => sc
  | n + 1, sc => iterateK X Ω n (stepK X Ω sc)

/-! ## The core boundary -/

/-- A resolved core extern call, the translation of `ExtCall`. -/
structure ExtCallE where
  sig  : ExternSig
  span : Zjson.Core.Span
  args : List EExpr
  m    : Mutability
  x    : LocalId
  body : EStmt
deriving Repr

namespace ExtCall

/-- Translate a surface extern call to the core form. -/
def mapToE (ec : ExtCall) : ExtCallE :=
  { sig := ec.sig
    span := toCoreSpan ec.span
    args := ec.args.map toEExpr
    m := ec.m
    x := ec.x
    body := toEStmt ec.body }

end ExtCall

/-- Recognise a core configuration whose control is a statement-root call to an
extern, and return the boundary data. -/
def externCallE? (X : List ExternSig) : EConfig → Option ExtCallE
  | ⟨_, _, .run (.call sp callee args m x body), _⟩ =>
      match X.find? (fun s => s.name == callee.name) with
      | some sig => some ⟨sig, sp, args, m, x, body⟩
      | none => none
  | _ => none

/-- One extern boundary step on the core: the same construction as
`stepExternS` over `EValue`/`EExpr`/`EStmt`. -/
def stepExternE (Ω : Oracle) (ec : ExtCallE) (c : EConfig) : EConfig :=
  match c with
  | ⟨locals, heap, _, fs⟩ =>
      match evalArgsE locals heap ec.args with
      | .ok vs =>
          if Aty.listAdmits ec.sig.params vs then
            match Ω ec.sig.name vs with
            | some v =>
                if ec.sig.ret.admits v then
                  ⟨⟨ec.x, v, ec.m⟩ :: locals, heap, .run ec.body,
                    EFrame.decl ec.x :: fs⟩
                else ⟨locals, heap, .faulted .typeMismatch, fs⟩
            | none => ⟨locals, heap, .faulted .typeMismatch, fs⟩
          else ⟨locals, heap, .faulted .typeMismatch, fs⟩
      | .error f => ⟨locals, heap, .faulted f, fs⟩

/-- One kernel core step: the boundary step when the control is an extern call,
and L5's core step otherwise. -/
def stepKE (X : List ExternSig) (Ω : Oracle) (c : EConfig) : EConfig :=
  match externCallE? X c with
  | some ec => stepExternE Ω ec c
  | none => stepE c

/-- The kernel core one-step relation: the boundary step, and L5's core step
excluded from the boundary. -/
inductive KStepE (X : List ExternSig) (Ω : Oracle) : EConfig → EConfig → Prop where
  | core {c c' : EConfig} (h : EStep c c') (hx : externCallE? X c = none) :
      KStepE X Ω c c'
  | extern {c : EConfig} (ec : ExtCallE) (hx : externCallE? X c = some ec) :
      KStepE X Ω c (stepExternE Ω ec c)

/-- A run of a fixed number of kernel core steps. -/
inductive KESteps (X : List ExternSig) (Ω : Oracle) :
    Nat → EConfig → EConfig → Prop where
  | zero (c : EConfig) : KESteps X Ω 0 c c
  | succ {n : Nat} {c c' c'' : EConfig}
      (h : KStepE X Ω c c') (hs : KESteps X Ω n c' c'') :
      KESteps X Ω (n + 1) c c''

end Zjson.JsonSurface.DenoteKernel
