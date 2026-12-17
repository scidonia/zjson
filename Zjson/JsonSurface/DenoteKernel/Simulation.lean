/-
Simulation of the kernel surface machine by the kernel core machine.

Every non-extern kernel step is L5's `stepS`, and its translation is L5's
`stepE` (`toEConfig_stepS`). The extern boundary step evaluates the same
argument list (`evalArgsS_eq`), admits the same values, consults the same
oracle, admits the same result, and binds the same result local under the same
`.decl` frame, with no heap effect; `stepExternS_eq` is that commutation.
`toEConfig_stepK` covers both branches, and the one-step and run simulations
follow.
-/

import Zjson.JsonSurface.DenoteKernel.Resolve
import Zjson.JsonSurface.DenoteKernel.Machine
import Zjson.JsonSurface.DenoteExt.Simulation
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic

set_option linter.unusedSimpArgs false

namespace Zjson.JsonSurface.DenoteKernel

open Zjson.Core (LocalId Mutability Ty)
open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model

/-! ## The one-step relation is the step function -/

/-- A surface configuration whose control is `run s` takes one `SStep` to the
step function's result. -/
theorem sstep_run (locals : EEnv) (heap : Heap) (s : SStmt) (fs : List SFrame) :
    SStep ⟨locals, heap, .run s, fs⟩ (stepS ⟨locals, heap, .run s, fs⟩) := by
  cases s with
  | skip sp => exact SStep.skip locals heap fs sp
  | seq sp a b => exact SStep.seq locals heap fs sp a b
  | decl sp m x ty init body => exact SStep.decl locals heap fs sp m x ty init body
  | assign sp x rhs => exact SStep.assign locals heap fs sp x rhs
  | store sp sl i v => exact SStep.store locals heap fs sp sl i v
  | block sp body => exact SStep.block locals heap fs sp body
  | ite sp cond then_ else_ =>
      exact SStep.ite locals heap fs sp cond then_ else_
  | «while» sp cond body => exact SStep.while locals heap fs sp cond body
  | ret sp e => exact SStep.ret locals heap fs sp e
  | ptrStore sp p i v => exact SStep.ptrStore locals heap fs sp p i v
  | derefStore sp p v => exact SStep.derefStore locals heap fs sp p v
  | call sp callee args m x body =>
      exact SStep.call locals heap fs sp callee args m x body

/-! ## The boundary commutes with the translation -/

/-- The boundary extraction commutes with `toEConfig`. -/
theorem externCall?_toEConfig (X : List ExternSig) (sc : SConfig) :
    (externCall? X sc).map ExtCall.mapToE = externCallE? X (toEConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, fs⟩
  cases ctrl with
  | run s =>
      cases s with
      | call sp callee args m x body =>
          have hname : (callee.toE).name = callee.name := by simp [SFunc.toE]
          simp only [externCall?, externCallE?, toEConfig, toECtrl, toEStmt,
            ExtCall.mapToE, hname]
          cases h : X.find? (fun s => s.name == callee.name) <;>
            simp [h, ExtCall.mapToE]
      | _ => simp [externCall?, externCallE?, toEConfig, toECtrl, toEStmt]
  | ret v => simp [externCall?, externCallE?, toEConfig, toECtrl, toEStmt]
  | done => simp [externCall?, externCallE?, toEConfig, toECtrl, toEStmt]
  | faulted f => simp [externCall?, externCallE?, toEConfig, toECtrl, toEStmt]

/-- The boundary step commutes with the translation. -/
theorem stepExternS_eq (Ω : Oracle) (ec : ExtCall) (sc : SConfig) :
    toEConfig (stepExternS Ω ec sc) = stepExternE Ω (ec.mapToE) (toEConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, fs⟩
  have hcfg : toEConfig (⟨locals, heap, ctrl, fs⟩ : SConfig) =
      ⟨locals, heap, toECtrl ctrl, fs.map toEFrame⟩ := rfl
  rw [hcfg]
  simp only [stepExternS, stepExternE, ExtCall.mapToE]
  rw [evalArgsS_eq]
  cases hargs : evalArgsE locals heap (List.map toEExpr ec.args) with
  | error f => rfl
  | ok vs =>
      simp only [hargs]
      repeat' (split <;> try simp_all)
      all_goals rfl

/-- The boundary leaves the heap unchanged. -/
theorem stepExternS_heap (Ω : Oracle) (ec : ExtCall) (sc : SConfig) :
    (stepExternS Ω ec sc).heap = sc.heap := by
  rcases sc with ⟨locals, heap, ctrl, fs⟩
  simp only [stepExternS]
  repeat' split
  all_goals rfl

/-- The boundary either faults in place or pushes one `.decl` frame. -/
theorem stepExternS_frames (Ω : Oracle) (ec : ExtCall) (sc : SConfig) :
    (stepExternS Ω ec sc).frames = sc.frames ∨
    (stepExternS Ω ec sc).frames = SFrame.decl ec.x :: sc.frames := by
  rcases sc with ⟨locals, heap, ctrl, fs⟩
  simp only [stepExternS]
  repeat' split
  all_goals (first | exact Or.inl rfl | exact Or.inr rfl)

/-- The extraction ignores the callee body: two stubs with the same name but
different bodies are intercepted identically. -/
theorem externCall?_body_irrelevant (X : List ExternSig)
    (sp : Zjson.Surface.Span) (c1 c2 : SFunc) (args : List SExpr)
    (m : Mutability) (x : LocalId) (body : SStmt) (locals : EEnv)
    (heap : Heap) (fs : List SFrame) (hname : c1.name = c2.name) :
    externCall? X ⟨locals, heap, .run (.call sp c1 args m x body), fs⟩ =
    externCall? X ⟨locals, heap, .run (.call sp c2 args m x body), fs⟩ := by
  simp [externCall?, hname]

/-! ## Step commutation and the simulation theorems -/

/-- One kernel surface step is one kernel core step from the translated
configuration, for every extern table and oracle. -/
theorem toEConfig_stepK (X : List ExternSig) (Ω : Oracle) (sc : SConfig) :
    toEConfig (stepK X Ω sc) = stepKE X Ω (toEConfig sc) := by
  unfold stepK stepKE
  cases h : externCall? X sc with
  | some ec =>
      have hE : externCallE? X (toEConfig sc) = some (ec.mapToE) := by
        have hm := externCall?_toEConfig X sc
        rw [h] at hm
        simpa using hm.symm
      simp only [h, hE]
      exact stepExternS_eq Ω ec sc
  | none =>
      have hE : externCallE? X (toEConfig sc) = none := by
        have hm := externCall?_toEConfig X sc
        rw [h] at hm
        simpa using hm.symm
      simp only [h, hE]
      exact toEConfig_stepS sc

/-- Every kernel surface step ends at the kernel step function's result. -/
theorem KStep_sound {X : List ExternSig} {Ω : Oracle}
    {sc sc' : SConfig} (h : KStep X Ω sc sc') : stepK X Ω sc = sc' := by
  cases h with
  | core hss hx =>
      simp only [stepK, hx]
      exact stepS_sound hss
  | extern ec hx =>
      simp only [stepK, hx]

/-- Every kernel surface configuration either has a successor step or is a
fixed point of the kernel step function. -/
theorem KStep_complete (X : List ExternSig) (Ω : Oracle) (sc : SConfig) :
    (∃ sc', KStep X Ω sc sc' ∧ stepK X Ω sc = sc') ∨
      stepK X Ω sc = sc := by
  cases h : externCall? X sc with
  | some ec =>
      exact Or.inl ⟨stepExternS Ω ec sc, KStep.extern ec h,
        by simp [stepK, h]⟩
  | none =>
      rcases sc with ⟨locals, heap, ctrl, fs⟩
      cases ctrl with
      | run s =>
          exact Or.inl ⟨stepS ⟨locals, heap, .run s, fs⟩,
            KStep.core (sstep_run locals heap s fs) h,
            by simp [stepK, h]⟩
      | ret v =>
          exact Or.inr (by simp [stepK, h, stepS])
      | done =>
          exact Or.inr (by simp [stepK, h, stepS])
      | faulted f =>
          exact Or.inr (by simp [stepK, h, stepS])

/-- Every kernel surface step is one kernel core step at the translated
configurations. -/
theorem stepK_simulates {X : List ExternSig} {Ω : Oracle}
    {sc sc' : SConfig} (h : KStep X Ω sc sc') :
    KStepE X Ω (toEConfig sc) (toEConfig sc') := by
  have hm := externCall?_toEConfig X sc
  cases h with
  | core hss hx =>
      have hE : externCallE? X (toEConfig sc) = none := by
        rw [← hm]
        simp [hx]
      exact KStepE.core (stepS_simulates hss) hE
  | extern ec hx =>
      have hE : externCallE? X (toEConfig sc) = some (ec.mapToE) := by
        rw [← hm]
        simp [hx]
      rw [stepExternS_eq]
      exact KStepE.extern (ec.mapToE) hE

/-- A run of `n` kernel surface steps is a run of `n` kernel core steps. -/
theorem KSteps_simulates {X : List ExternSig} {Ω : Oracle}
    {n : Nat} {sc sc' : SConfig} (h : KSteps X Ω n sc sc') :
    KESteps X Ω n (toEConfig sc) (toEConfig sc') := by
  induction h with
  | zero sc => exact KESteps.zero (toEConfig sc)
  | succ h hs ih => exact KESteps.succ (stepK_simulates h) ih

/-! ## Denotation fidelity -/

/-- The kernel denotation simulates: the recorded core body is the translation
of the recorded surface body; every kernel surface step has exactly one kernel
core step from the related configuration and preserves the relation; terminal
and faulted outcomes agree. The extern table is the denotation's own recorded
table. -/
theorem denoteKernel_simulates
    {m : Zjson.JsonSurface.Syntax.Module}
    {d : Zjson.JsonSurface.DenoteKernel.KDenotation}
    (h : Zjson.JsonSurface.DenoteKernel.denoteKernel m = .ok d) :
    Option.map EFunc.body d.entry =
      Option.map Zjson.JsonSurface.DenoteExt.toEStmt d.surface ∧
    (∀ (X : List Zjson.JsonSurface.DenoteKernel.ExternSig)
      (Ω : Zjson.JsonSurface.DenoteKernel.Oracle),
      X = d.externs →
      ∀ (sc : Zjson.JsonSurface.DenoteExt.SConfig)
        (c : Zjson.JsonSurface.DenoteExt.EConfig),
        Zjson.JsonSurface.DenoteExt.DenoteConfig sc c →
        (∀ (sc' : Zjson.JsonSurface.DenoteExt.SConfig),
          Zjson.JsonSurface.DenoteKernel.KStep X Ω sc sc' →
          ∃ (n : Nat) (c' : Zjson.JsonSurface.DenoteExt.EConfig),
            Zjson.JsonSurface.DenoteKernel.KESteps X Ω n c c' ∧
            n = 1 ∧
            Zjson.JsonSurface.DenoteExt.DenoteConfig sc' c') ∧
        Zjson.JsonSurface.DenoteExt.outcomeS sc =
          Zjson.JsonSurface.DenoteExt.outcomeOf c) := by
  obtain ⟨m', hm'⟩ := denoteKernel_den h
  refine ⟨?_, ?_⟩
  · have hbody :=
      (Zjson.JsonSurface.DenoteExt.denote_core_eq hm')
    simpa [KDenotation.surface, KDenotation.entry] using hbody
  · intro X Ω _hX sc c hc
    subst hc
    refine ⟨?_, outcomeS_eq sc⟩
    intro sc' hstep
    exact ⟨1, toEConfig sc',
      KESteps.succ (stepK_simulates hstep) (KESteps.zero _), rfl, rfl⟩

end Zjson.JsonSurface.DenoteKernel
