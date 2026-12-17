/-
Soundness of the surface denotation against the core step relation.

The surface machine and the core machine have the same frames, the same
locals, and the same heap; `toCoreConfig` translates a surface configuration
into the core configuration for the same residual command. The proofs below
show that the surface expression evaluator agrees with the core evaluator, that
one surface step is one core step, that a run of `n` surface steps is a run of
`n` core steps, and that terminal and faulted outcomes agree.
-/

import Zjson.JsonSurface.Denote.Denote
import Zjson.JsonSurface.Denote.Machine
import Zjson.Semantics.Exec.Interp
import Zjson.Semantics.Model.Basic
import Zjson.Core.Basic

/- The step-correspondence proofs apply one uniform simplification set across
the branches of `split`; an argument unused in one branch is used in another. -/
set_option linter.unusedSimpArgs false

namespace Zjson.JsonSurface.Denote

open Zjson.Core (LocalId Mutability Ty)
open Zjson.Semantics.Exec
open Zjson.Semantics.Model

/-! ## Expression evaluation -/

/-- The surface evaluator agrees with the core evaluator on the translated
expression, for every resolved expression and every environment and heap. -/
theorem evalS_eq (l : Env) (h : Heap) (e : SExpr) :
    evalS l h e = eval l h (toCoreExpr e) := by
  induction e with
  | boolLit sp b => rfl
  | u8Lit sp v => rfl
  | u32Lit sp v => rfl
  | u64Lit sp v => rfl
  | usizeLit sp v => rfl
  | «local» sp x ty => rfl
  | cmp sp op a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | andE sp a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | orE sp a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | notE sp e ih =>
      simp only [evalS, toCoreExpr]
      rw [ih]
      rfl
  | addWrap sp a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | add sp a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | sub sp a b iha ihb =>
      simp only [evalS, toCoreExpr]
      rw [iha, ihb]
      rfl
  | loadByte sp s i ihs ihi =>
      simp only [evalS, toCoreExpr]
      rw [ihs, ihi]
      rfl
  | len sp s ihs =>
      simp only [evalS, toCoreExpr]
      rw [ihs]
      rfl
  | coerce sp c e ih =>
      simp only [evalS, toCoreExpr]
      rw [ih]
      rfl
  | subslice sp s lo hi ihs ihlo ihhi =>
      simp only [evalS, toCoreExpr]
      rw [ihs, ihlo, ihhi]
      rfl

/-! ## Frames and configurations -/

/-- Translating a finished frame stack distributes over `finishS`: the core
machine resumes the translated frames at the same locals and heap. -/
theorem finishS_eq : ∀ (locals : Env) (heap : Heap) (fs : List SFrame),
    toCoreConfig (finishS locals heap fs) = finish locals heap (fs.map toCoreFrame)
  | _, _, [] => rfl
  | _, _, .seq b :: fs => rfl
  | locals, heap, .decl x :: fs => finishS_eq (Env.drop locals x) heap fs
  | locals, heap, .block :: fs => finishS_eq locals heap fs
  | locals, heap, .while cond body :: fs => by
      simp only [finishS, finish, List.map, toCoreConfig, toCoreCtrl, toCoreFrame]
      rw [evalS_eq]
      cases h : eval locals heap (toCoreExpr cond) with
      | error f => rfl
      | ok v =>
          cases v with
          | scalar s =>
              cases s with
              | bool b =>
                  cases b with
                  | true => rfl
                  | false => exact finishS_eq locals heap fs
              | u8 n => rfl
              | u32 n => rfl
              | u64 n => rfl
              | usize n => rfl
          | slice sd => rfl

/-- Terminal and faulted outcomes agree across the translation: the surface
result at zero fuel is the core result of the translated configuration. -/
theorem outcomeS_eq (sc : SConfig) : outcomeS sc = outcomeOf (toCoreConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, frames⟩
  cases ctrl <;> rfl

/-! ## Denotation fidelity -/

/-- A denoted module records a core entry whose body is the translation of the
recorded surface body. -/
theorem denote_core_eq {m : Syntax.Module} {d : Denotation}
    (h : denote m = .ok d) :
    Option.map Zjson.Core.Func.body d.entry = Option.map toCoreStmt d.surface := by
  simp only [denote] at h
  cases hs : scanItems m.items.toList {} with
  | error e => simp [hs] at h
  | ok st =>
      simp only [hs] at h
      cases hf : st.func with
      | none =>
          simp only [hf] at h
          cases h
          rfl
      | some fd =>
          simp only [hf] at h
          cases hr : resolveFunction fd with
          | error e => simp [hr] at h
          | ok rf =>
              simp only [hr] at h
              split at h
              · cases h
                rfl
              · next hw => cases h


/-! ## Step correspondence -/

/-- The surface `skip` transition translates to the core `skip` transition. -/
theorem toCoreConfig_stepSkipS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) :
    toCoreConfig (stepSkipS locals heap fs sp) =
      stepSkip locals heap (fs.map toCoreFrame) (toCoreSpan sp) := by
  simp [stepSkipS, stepSkip, finishS_eq]

/-- The surface `seq` transition translates to the core `seq` transition. -/
theorem toCoreConfig_stepSeqS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (a b : SStmt) :
    toCoreConfig (stepSeqS locals heap fs sp a b) =
      stepSeq locals heap (fs.map toCoreFrame) (toCoreSpan sp)
        (toCoreStmt a) (toCoreStmt b) := by
  simp [stepSeqS, stepSeq, toCoreConfig, toCoreCtrl, toCoreFrame]

/-- The surface `decl` transition translates to the core `decl` transition. -/
theorem toCoreConfig_stepDeclS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : SExpr) (body : SStmt) :
    toCoreConfig (stepDeclS locals heap fs sp m x ty init body) =
      stepDecl locals heap (fs.map toCoreFrame) (toCoreSpan sp) m x ty
        (toCoreExpr init) (toCoreStmt body) := by
  simp only [stepDeclS, stepDecl, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- The surface `assign` transition translates to the core `assign` transition. -/
theorem toCoreConfig_stepAssignS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (x : LocalId) (rhs : SExpr) :
    toCoreConfig (stepAssignS locals heap fs sp x rhs) =
      stepAssign locals heap (fs.map toCoreFrame) (toCoreSpan sp) x (toCoreExpr rhs) := by
  simp only [stepAssignS, stepAssign, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- The surface `store` transition translates to the core `store` transition. -/
theorem toCoreConfig_stepStoreS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (sl i v : SExpr) :
    toCoreConfig (stepStoreS locals heap fs sp sl i v) =
      stepStore locals heap (fs.map toCoreFrame) (toCoreSpan sp)
        (toCoreExpr sl) (toCoreExpr i) (toCoreExpr v) := by
  simp only [stepStoreS, stepStore, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]))
  all_goals (try (split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- The surface `block` transition translates to the core `block` transition. -/
theorem toCoreConfig_stepBlockS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (body : SStmt) :
    toCoreConfig (stepBlockS locals heap fs sp body) =
      stepBlock locals heap (fs.map toCoreFrame) (toCoreSpan sp) (toCoreStmt body) := by
  simp [stepBlockS, stepBlock, toCoreConfig, toCoreCtrl, toCoreFrame]

/-- The surface `ite` transition translates to the core `ite` transition. -/
theorem toCoreConfig_stepIteS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (cond : SExpr) (then_ else_ : SStmt) :
    toCoreConfig (stepIteS locals heap fs sp cond then_ else_) =
      stepIte locals heap (fs.map toCoreFrame) (toCoreSpan sp) (toCoreExpr cond)
        (toCoreStmt then_) (toCoreStmt else_) := by
  simp only [stepIteS, stepIte, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- The surface `while` transition translates to the core `while` transition. -/
theorem toCoreConfig_stepWhileS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (cond : SExpr) (body : SStmt) :
    toCoreConfig (stepWhileS locals heap fs sp cond body) =
      stepWhile locals heap (fs.map toCoreFrame) (toCoreSpan sp) (toCoreExpr cond)
        (toCoreStmt body) := by
  simp only [stepWhileS, stepWhile, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- The surface `ret` transition translates to the core `ret` transition. -/
theorem toCoreConfig_stepRetS (locals : Env) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (e : SExpr) :
    toCoreConfig (stepRetS locals heap fs sp e) =
      stepRet locals heap (fs.map toCoreFrame) (toCoreSpan sp) (toCoreExpr e) := by
  simp only [stepRetS, stepRet, evalS_eq]
  split <;> simp_all [toCoreCtrl, toCoreFrame, finishS_eq]
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp [toCoreConfig, toCoreCtrl, toCoreFrame])

/-- One surface step is the translated core step: `toCoreConfig` commutes with
the step function on every configuration. -/
theorem toCoreConfig_stepS (sc : SConfig) :
    toCoreConfig (stepS sc) = step (toCoreConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, frames⟩
  cases ctrl with
  | run s =>
      cases s with
      | skip sp => exact toCoreConfig_stepSkipS locals heap frames sp
      | seq sp a b => exact toCoreConfig_stepSeqS locals heap frames sp a b
      | decl sp m x ty init body =>
          exact toCoreConfig_stepDeclS locals heap frames sp m x ty init body
      | assign sp x rhs => exact toCoreConfig_stepAssignS locals heap frames sp x rhs
      | store sp sl i v => exact toCoreConfig_stepStoreS locals heap frames sp sl i v
      | block sp body => exact toCoreConfig_stepBlockS locals heap frames sp body
      | ite sp cond then_ else_ =>
          exact toCoreConfig_stepIteS locals heap frames sp cond then_ else_
      | «while» sp cond body => exact toCoreConfig_stepWhileS locals heap frames sp cond body
      | ret sp e => exact toCoreConfig_stepRetS locals heap frames sp e
  | ret v => rfl
  | done => rfl
  | faulted f => rfl

/-- A surface step ends at the step function's result. -/
theorem stepS_sound {sc sc' : SConfig} (h : SStep sc sc') : stepS sc = sc' := by
  cases h <;> rfl

/-- A core configuration whose control is `run s` takes one step to the step
function's result. -/
theorem step_run (locals : Env) (heap : Heap) (s : Zjson.Core.Stmt)
    (fs : List Zjson.Semantics.Exec.Frame) :
    Step ⟨locals, heap, .run s, fs⟩ (step ⟨locals, heap, .run s, fs⟩) := by
  cases s with
  | skip sp => exact Step.skip locals heap fs sp
  | seq sp a b => exact Step.seq locals heap fs sp a b
  | decl sp m x ty init body => exact Step.decl locals heap fs sp m x ty init body
  | assign sp x rhs => exact Step.assign locals heap fs sp x rhs
  | store sp sl i v => exact Step.store locals heap fs sp sl i v
  | block sp body => exact Step.block locals heap fs sp body
  | ite sp cond then_ else_ => exact Step.ite locals heap fs sp cond then_ else_
  | «while» sp cond body => exact Step.while locals heap fs sp cond body
  | ret sp e => exact Step.ret locals heap fs sp e

/-- Every surface step is one core step at the translated configurations. -/
theorem stepS_simulates {sc sc' : SConfig} (h : SStep sc sc') :
    Step (toCoreConfig sc) (toCoreConfig sc') := by
  have hs : stepS sc = sc' := stepS_sound h
  rw [← hs, toCoreConfig_stepS]
  cases h with
  | skip locals heap fs sp =>
      exact step_run locals heap (.skip (toCoreSpan sp)) (fs.map toCoreFrame)
  | seq locals heap fs sp a b =>
      exact step_run locals heap (.seq (toCoreSpan sp) (toCoreStmt a) (toCoreStmt b))
        (fs.map toCoreFrame)
  | decl locals heap fs sp m x ty init body =>
      exact step_run locals heap
        (.decl (toCoreSpan sp) m x ty (toCoreExpr init) (toCoreStmt body))
        (fs.map toCoreFrame)
  | assign locals heap fs sp x rhs =>
      exact step_run locals heap (.assign (toCoreSpan sp) x (toCoreExpr rhs))
        (fs.map toCoreFrame)
  | store locals heap fs sp sl i v =>
      exact step_run locals heap
        (.store (toCoreSpan sp) (toCoreExpr sl) (toCoreExpr i) (toCoreExpr v))
        (fs.map toCoreFrame)
  | block locals heap fs sp body =>
      exact step_run locals heap (.block (toCoreSpan sp) (toCoreStmt body))
        (fs.map toCoreFrame)
  | ite locals heap fs sp cond then_ else_ =>
      exact step_run locals heap
        (.ite (toCoreSpan sp) (toCoreExpr cond) (toCoreStmt then_) (toCoreStmt else_))
        (fs.map toCoreFrame)
  | «while» locals heap fs sp cond body =>
      exact step_run locals heap
        (.while (toCoreSpan sp) (toCoreExpr cond) (toCoreStmt body)) (fs.map toCoreFrame)
  | ret locals heap fs sp e =>
      exact step_run locals heap (.ret (toCoreSpan sp) (toCoreExpr e)) (fs.map toCoreFrame)

/-- A run of `n` surface steps is a run of `n` core steps at the translated
configurations. -/
theorem ssteps_simulates {n : Nat} {sc sc' : SConfig} (h : SSteps n sc sc') :
    Zjson.Semantics.Exec.Steps n (toCoreConfig sc) (toCoreConfig sc') := by
  induction h with
  | zero sc => exact Zjson.Semantics.Exec.Steps.zero (toCoreConfig sc)
  | succ h hs ih => exact Zjson.Semantics.Exec.Steps.succ (stepS_simulates h) ih

/-- `Permits` agrees across the translation: a surface outcome is permitted at a
result type exactly when the translated core outcome is. -/
theorem outcomeS_permits_iff (ret : Zjson.Core.Ty) (sc : SConfig) :
    Permits ret (outcomeS sc) ↔ Permits ret (outcomeOf (toCoreConfig sc)) := by
  unfold Permits
  rw [outcomeS_eq]

/-! ## The simulation theorem -/

theorem denote_simulates
    {m : Zjson.JsonSurface.Syntax.Module}
    {d : Zjson.JsonSurface.Denote.Denotation}
    (h : Zjson.JsonSurface.Denote.denote m = .ok d) :
    Option.map Zjson.Core.Func.body d.entry =
      Option.map Zjson.JsonSurface.Denote.toCoreStmt d.surface ∧
    (∀ (sc : Zjson.JsonSurface.Denote.SConfig)
      (c : Zjson.Semantics.Exec.Config),
      Zjson.JsonSurface.Denote.DenoteConfig sc c →
      (∀ (sc' : Zjson.JsonSurface.Denote.SConfig),
        Zjson.JsonSurface.Denote.SStep sc sc' →
        ∃ (n : Nat) (c' : Zjson.Semantics.Exec.Config),
          Zjson.Semantics.Exec.Steps n c c' ∧ n = 1 ∧
          Zjson.JsonSurface.Denote.DenoteConfig sc' c') ∧
      Zjson.JsonSurface.Denote.outcomeS sc =
        Zjson.JsonSurface.Denote.outcomeOf c)
  := by
  refine ⟨denote_core_eq h, ?_⟩
  intro sc c hc
  subst hc
  refine ⟨?_, outcomeS_eq sc⟩
  intro sc' hss
  exact ⟨1, toCoreConfig sc',
    Zjson.Semantics.Exec.Steps.succ (stepS_simulates hss)
      (Zjson.Semantics.Exec.Steps.zero _), rfl, rfl⟩

end Zjson.JsonSurface.Denote
