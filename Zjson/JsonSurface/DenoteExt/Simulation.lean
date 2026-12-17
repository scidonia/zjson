/-
Soundness of the extended surface denotation against the extended core step
relation.

The surface machine and the extended core machine have the same locals, the
same heap, the same frames (including the call frame), and the same statement
grammar; `toEConfig` translates a surface configuration into the extended core
configuration for the same residual command. The proofs below show that the
surface evaluator agrees with the extended evaluator, that one surface step is
one extended core step, that a run of `n` surface steps is a run of `n`
extended core steps, and that terminal and faulted outcomes agree.
-/

import Zjson.JsonSurface.DenoteExt.Denote
import Zjson.JsonSurface.DenoteExt.Machine
import Zjson.Semantics.Exec.Interp
import Zjson.Semantics.Model.Basic
import Zjson.Core.Basic

set_option linter.unusedSimpArgs false

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core (LocalId Mutability Ty)
open Zjson.Semantics.Model

/-! ## Expression and argument evaluation -/

/-- The surface evaluator agrees with the extended evaluator on the translated
expression. -/
theorem evalS_eq (l : EEnv) (h : Heap) (e : SExpr) :
    evalS l h e = evalE l h (toEExpr e) := by
  induction e with
  | boolLit sp b => simp [evalS, toEExpr, evalE] <;> try rfl
  | u8Lit sp v => simp [evalS, toEExpr, evalE] <;> try rfl
  | u32Lit sp v => simp [evalS, toEExpr, evalE] <;> try rfl
  | u64Lit sp v => simp [evalS, toEExpr, evalE] <;> try rfl
  | usizeLit sp v => simp [evalS, toEExpr, evalE] <;> try rfl
  | «local» sp x ty => simp [evalS, toEExpr, evalE] <;> try rfl
  | cmp sp op a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | andE sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | orE sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | notE sp e ih =>
      simp only [evalS, toEExpr, evalE]; rw [ih]; try rfl
  | addWrap sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | add sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | sub sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | bitOr sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | shl sp a b iha ihb =>
      simp only [evalS, toEExpr, evalE]; rw [iha, ihb]; try rfl
  | loadByte sp s i ihs ihi =>
      simp only [evalS, toEExpr, evalE]; rw [ihs, ihi]; try rfl
  | len sp s ihs =>
      simp only [evalS, toEExpr, evalE]; rw [ihs]; try rfl
  | coerce sp c e ih =>
      simp only [evalS, toEExpr, evalE]; rw [ih]; try rfl
  | subslice sp s lo hi ihs ihlo ihhi =>
      simp only [evalS, toEExpr, evalE]; rw [ihs, ihlo, ihhi]; try rfl
  | addPtr sp p i ihp ihi =>
      simp only [evalS, toEExpr, evalE]; rw [ihp, ihi]; try rfl
  | subPtr sp p i ihp ihi =>
      simp only [evalS, toEExpr, evalE]; rw [ihp, ihi]; try rfl
  | ptrLoad sp p i ihp ihi =>
      simp only [evalS, toEExpr, evalE]; rw [ihp, ihi]; try rfl
  | derefPtr sp p ihp =>
      simp only [evalS, toEExpr, evalE]; rw [ihp]; try rfl

/-- The surface bitwise-or expression is the extended one at the translated
operands. -/
theorem evalS_bitOr (l : EEnv) (h : Heap) (sp : Zjson.Surface.Span)
    (a b : SExpr) :
    evalS l h (.bitOr sp a b) =
      evalE l h (.bitOr (toCoreSpan sp) (toEExpr a) (toEExpr b)) := by
  simpa [toEExpr] using evalS_eq l h (.bitOr sp a b)

/-- The surface left-shift expression is the extended one at the translated
operands. -/
theorem evalS_shl (l : EEnv) (h : Heap) (sp : Zjson.Surface.Span)
    (a b : SExpr) :
    evalS l h (.shl sp a b) =
      evalE l h (.shl (toCoreSpan sp) (toEExpr a) (toEExpr b)) := by
  simpa [toEExpr] using evalS_eq l h (.shl sp a b)

/-- The surface argument evaluator agrees with the extended one. -/
theorem evalArgsS_eq (l : EEnv) (h : Heap) : ∀ es : List SExpr,
    evalArgsS l h es = evalArgsE l h (es.map toEExpr)
  | [] => rfl
  | a :: rest => by
      simp only [evalArgsS, evalArgsE, List.map, evalS_eq, evalArgsS_eq l h rest]
      cases he : evalE l h (toEExpr a) with
      | error f => simp [he]
      | ok v =>
          simp only [he]
          cases h2 : evalArgsE l h (List.map toEExpr rest) <;> simp [h2]

/-- The surface parameter binder agrees with the extended one. -/
theorem bindParamsS_eq (ps : List Zjson.Core.Param) (vs : List EValue) :
    bindParamsS ps vs = bindParamsE ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [bindParamsS, bindParamsE]
          split
          · rw [ih vs]
            rfl
          · rfl

/-! ## Frames and configurations -/

/-- Translating a finished frame stack distributes over `finishS`. -/
theorem finishS_eq : ∀ (locals : EEnv) (heap : Heap) (fs : List SFrame),
    toEConfig (finishS locals heap fs) = finishE locals heap (fs.map toEFrame)
  | _, _, [] => rfl
  | _, _, .seq b :: fs => rfl
  | locals, heap, .decl x :: fs => finishS_eq (EEnv.drop locals x) heap fs
  | locals, heap, .block :: fs => finishS_eq locals heap fs
  | locals, heap, .while cond body :: fs => by
      simp only [finishS, finishE, List.map, toEConfig, toECtrl, toEFrame]
      rw [evalS_eq]
      cases hv : evalE locals heap (toEExpr cond) with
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
          | slice d => rfl
          | ptr p => rfl
  | _, _, .callDone _ _ _ _ :: fs => rfl
  | _, _, .callDoneVoid _ _ :: fs => rfl

/-- A void call frame resumes the caller without a result binding on the
surface side and on the extended side alike. -/
theorem finishS_callDoneVoid (caller : EEnv) (heap : Heap) (body : SStmt)
    (fs : List SFrame) :
    toEConfig (finishS caller heap (.callDoneVoid caller body :: fs)) =
      finishE caller heap
        (.callDoneVoid caller (toEStmt body) :: fs.map toEFrame) :=
  rfl

/-- Terminal and faulted outcomes agree across the translation. -/
theorem outcomeS_eq (sc : SConfig) : outcomeS sc = outcomeOf (toEConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, frames⟩
  cases ctrl <;> rfl

/-! ## Denotation fidelity -/

/-- The extended function image's body is the translation of the surface body. -/
theorem SFunc.toE_body (f : SFunc) : f.toE.body = toEStmt f.body := by
  simp [SFunc.toE]

/-- The extended function image keeps the surface parameter list. -/
theorem SFunc.toE_params (f : SFunc) : f.toE.params = f.params := by
  simp [SFunc.toE]

/-- A denoted module records an extended core entry whose body is the
translation of the recorded surface body. -/
theorem denote_core_eq {m : Zjson.JsonSurface.Syntax.Module} {d : Denotation}
    (h : denote m = .ok d) :
    Option.map EFunc.body d.entry = Option.map toEStmt d.surface := by
  simp only [denote] at h
  cases hs : scanItemsE m.items.toList {} with
  | error e => simp [hs] at h
  | ok st =>
      simp only [hs] at h
      cases hr : resolveAll st.funcs [] with
      | error e => simp [hr] at h
      | ok fs =>
          simp only [hr] at h
          cases hf : fs.getLast? with
          | none =>
              simp only [hf] at h
              cases h
              rfl
          | some sf =>
              simp only [hf] at h
              split at h
              · cases h
                simpa [SFunc.toE_body sf]
              · next hw => cases h

/-! ## Step correspondence -/

/-- The surface `skip` transition translates to the extended `skip` transition. -/
theorem toEConfig_stepSkipS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) :
    toEConfig (finishS locals heap fs) = finishE locals heap (fs.map toEFrame) :=
  finishS_eq locals heap fs

/-- The surface `seq` transition translates to the extended one. -/
theorem toEConfig_stepSeqS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (a b : SStmt) :
    toEConfig ⟨locals, heap, .run a, .seq b :: fs⟩ =
      ⟨locals, heap, .run (toEStmt a), .seq (toEStmt b) :: fs.map toEFrame⟩ := by
  simp [toEConfig, toECtrl, toEFrame]

/-- The surface `decl` transition translates to the extended one. -/
theorem toEConfig_stepDeclS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : SExpr) (body : SStmt) :
    toEConfig (stepS ⟨locals, heap, .run (.decl sp m x ty init body), fs⟩) =
      stepE ⟨locals, heap, .run (.decl (toCoreSpan sp) m x ty
        (toEExpr init) (toEStmt body)), fs.map toEFrame⟩ := by
  simp only [stepS, stepE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `assign` transition translates to the extended one. -/
theorem toEConfig_stepAssignS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (x : LocalId) (rhs : SExpr) :
    toEConfig (stepS ⟨locals, heap, .run (.assign sp x rhs), fs⟩) =
      stepE ⟨locals, heap, .run (.assign (toCoreSpan sp) x (toEExpr rhs)),
        fs.map toEFrame⟩ := by
  simp only [stepS, stepE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `store` transition translates to the extended one. -/
theorem toEConfig_stepStoreS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (sl i v : SExpr) :
    toEConfig (stepS ⟨locals, heap, .run (.store sp sl i v), fs⟩) =
      stepE ⟨locals, heap, .run (.store (toCoreSpan sp) (toEExpr sl)
        (toEExpr i) (toEExpr v)), fs.map toEFrame⟩ := by
  simp only [stepS, stepE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `block` transition translates to the extended one. -/
theorem toEConfig_stepBlockS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (body : SStmt) :
    toEConfig ⟨locals, heap, .run body, .block :: fs⟩ =
      ⟨locals, heap, .run (toEStmt body), .block :: fs.map toEFrame⟩ := by
  simp [toEConfig, toECtrl, toEFrame]

/-- The surface `ite` transition translates to the extended one. -/
theorem toEConfig_stepIteS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (cond : SExpr) (then_ else_ : SStmt) :
    toEConfig (stepS ⟨locals, heap, .run (.ite sp cond then_ else_), fs⟩) =
      stepE ⟨locals, heap, .run (.ite (toCoreSpan sp) (toEExpr cond)
        (toEStmt then_) (toEStmt else_)), fs.map toEFrame⟩ := by
  simp only [stepS, stepE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `while` transition translates to the extended one. -/
theorem toEConfig_stepWhileS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (cond : SExpr) (body : SStmt) :
    toEConfig (stepS ⟨locals, heap, .run (.while sp cond body), fs⟩) =
      stepE ⟨locals, heap, .run (.while (toCoreSpan sp) (toEExpr cond)
        (toEStmt body)), fs.map toEFrame⟩ := by
  simp only [stepS, stepE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The frame stack translation of the drop-to-call helper. -/
def mapDropS : (EEnv × LocalId × Mutability × SStmt × List SFrame) →
    (EEnv × LocalId × Mutability × EStmt × List EFrame)
  | (caller, x, m, body, fs) => (caller, x, m, toEStmt body, fs.map toEFrame)

theorem dropToCall_map : ∀ fs : List SFrame,
    dropToCall (fs.map toEFrame) = (dropToCallS fs).map mapDropS
  | [] => rfl
  | .seq b :: fs => dropToCall_map fs
  | .decl x :: fs => dropToCall_map fs
  | .block :: fs => dropToCall_map fs
  | .while cond body :: fs => dropToCall_map fs
  | .callDone caller x m body :: fs => rfl
  | .callDoneVoid caller body :: fs => dropToCall_map fs

/-- The surface `ret` transition translates to the extended one. -/
theorem toEConfig_stepRetS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (e : SExpr) :
    toEConfig (stepRetS locals heap fs sp e) =
      stepRetE locals heap (fs.map toEFrame) (toCoreSpan sp) (toEExpr e) := by
  cases he : evalE locals heap (toEExpr e) with
  | error f =>
      simp only [stepRetS, stepRetE, evalS_eq, he, toEConfig, toECtrl]
  | ok v =>
      simp only [stepRetS, stepRetE, evalS_eq, he]
      cases hd : dropToCallS fs with
      | none => simp [hd, dropToCall_map, toEConfig, toECtrl]
      | some t =>
          rcases t with ⟨caller, x, m, body, fs'⟩
          simp [hd, dropToCall_map, mapDropS, toEConfig, toECtrl, toEFrame]

/-- The surface `ptrStore` transition translates to the extended one. -/
theorem toEConfig_stepPtrStoreS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (p i v : SExpr) :
    toEConfig (stepPtrStoreS locals heap fs sp p i v) =
      stepPtrStoreE locals heap (fs.map toEFrame) (toCoreSpan sp)
        (toEExpr p) (toEExpr i) (toEExpr v) := by
  simp only [stepPtrStoreS, stepPtrStoreE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `derefStore` transition translates to the extended one. -/
theorem toEConfig_stepDerefStoreS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (p v : SExpr) :
    toEConfig (stepDerefStoreS locals heap fs sp p v) =
      stepDerefStoreE locals heap (fs.map toEFrame) (toCoreSpan sp)
        (toEExpr p) (toEExpr v) := by
  simp only [stepDerefStoreS, stepDerefStoreE, evalS_eq]
  split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (try (split <;> simp_all [toEConfig, toECtrl, toEFrame, finishS_eq]))
  all_goals (first | rfl | exact finishS_eq _ _ _ | simp_all [toEConfig, toECtrl, toEFrame, List.map])

/-- The surface `call` transition translates to the extended one. -/
theorem toEConfig_stepCallS (locals : EEnv) (heap : Heap) (fs : List SFrame)
    (sp : Zjson.Surface.Span) (callee : SFunc) (args : List SExpr)
    (m : Mutability) (x : LocalId) (body : SStmt) :
    toEConfig (stepCallS locals heap fs sp callee args m x body) =
      stepCallE locals heap (fs.map toEFrame) (toCoreSpan sp) callee.toE
        (args.map toEExpr) m x (toEStmt body) := by
  cases ha : evalArgsE locals heap (args.map toEExpr) with
  | error f => simp [stepCallS, stepCallE, evalArgsS_eq, ha, toEConfig, toECtrl]
  | ok vs =>
      cases hb : bindParamsE callee.params vs with
      | error f =>
          simp [stepCallS, stepCallE, evalArgsS_eq, bindParamsS_eq, ha, hb,
            SFunc.toE_params, toEConfig, toECtrl]
      | ok env =>
          cases hr : callee.ret with
          | none =>
              simp [stepCallS, stepCallE, evalArgsS_eq, bindParamsS_eq, ha, hb,
                hr, SFunc.toE, toEConfig, toECtrl, toEFrame, toEStmt, List.map]
          | some rt =>
              simp [stepCallS, stepCallE, evalArgsS_eq, bindParamsS_eq, ha, hb,
                hr, SFunc.toE, toEConfig, toECtrl, toEFrame, toEStmt, List.map]

/-- One surface step is the translated extended core step. -/
theorem toEConfig_stepS (sc : SConfig) :
    toEConfig (stepS sc) = stepE (toEConfig sc) := by
  rcases sc with ⟨locals, heap, ctrl, frames⟩
  cases ctrl with
  | run s =>
      cases s with
      | skip sp =>
          simp only [stepS, stepE, toEConfig, toECtrl, toEStmt]
          exact finishS_eq locals heap frames
      | seq sp a b =>
          simp only [stepS, stepE, toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      | decl sp m x ty init body =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepDeclS locals heap frames sp m x ty init body
      | assign sp x rhs =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepAssignS locals heap frames sp x rhs
      | store sp sl i v =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepStoreS locals heap frames sp sl i v
      | block sp body =>
          simp only [stepS, stepE, toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      | ite sp cond then_ else_ =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepIteS locals heap frames sp cond then_ else_
      | «while» sp cond body =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepWhileS locals heap frames sp cond body
      | ret sp e =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepRetS locals heap frames sp e
      | ptrStore sp p i v =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepPtrStoreS locals heap frames sp p i v
      | derefStore sp p v =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepDerefStoreS locals heap frames sp p v
      | call sp callee args m x body =>
          simp only [toEConfig, toECtrl, toEStmt]
          exact toEConfig_stepCallS locals heap frames sp callee args m x body
  | ret v => rfl
  | done => rfl
  | faulted f => rfl

/-- A surface step ends at the step function's result. -/
theorem stepS_sound {sc sc' : SConfig} (h : SStep sc sc') : stepS sc = sc' := by
  cases h <;> rfl

/-- An extended configuration whose control is `run s` takes one step to the
step function's result. -/
theorem stepE_run (locals : EEnv) (heap : Heap) (s : EStmt) (fs : List EFrame) :
    EStep ⟨locals, heap, .run s, fs⟩ (stepE ⟨locals, heap, .run s, fs⟩) := by
  cases s with
  | skip sp => exact EStep.skip locals heap fs sp
  | seq sp a b => exact EStep.seq locals heap fs sp a b
  | decl sp m x ty init body => exact EStep.decl locals heap fs sp m x ty init body
  | assign sp x rhs => exact EStep.assign locals heap fs sp x rhs
  | store sp sl i v => exact EStep.store locals heap fs sp sl i v
  | block sp body => exact EStep.block locals heap fs sp body
  | ite sp cond then_ else_ => exact EStep.ite locals heap fs sp cond then_ else_
  | «while» sp cond body => exact EStep.while locals heap fs sp cond body
  | ret sp e => exact EStep.ret locals heap fs sp e
  | ptrStore sp p i v => exact EStep.ptrStore locals heap fs sp p i v
  | derefStore sp p v => exact EStep.derefStore locals heap fs sp p v
  | call sp callee args m x body =>
      exact EStep.call locals heap fs sp callee args m x body

/-- Every surface step is one extended core step at the translated
configurations. -/
theorem stepS_simulates {sc sc' : SConfig} (h : SStep sc sc') :
    EStep (toEConfig sc) (toEConfig sc') := by
  have hs : stepS sc = sc' := stepS_sound h
  rw [← hs, toEConfig_stepS]
  cases h with
  | skip locals heap fs sp =>
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap (.skip (toCoreSpan sp)) (fs.map toEFrame)
  | seq locals heap fs sp a b =>
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap (.seq (toCoreSpan sp) (toEStmt a) (toEStmt b))
        (fs.map toEFrame)
  | decl locals heap fs sp m x ty init body =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.decl (toCoreSpan sp) m x ty (toEExpr init) (toEStmt body))
        (fs.map toEFrame)
  | assign locals heap fs sp x rhs =>
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap (.assign (toCoreSpan sp) x (toEExpr rhs))
        (fs.map toEFrame)
  | store locals heap fs sp sl i v =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.store (toCoreSpan sp) (toEExpr sl) (toEExpr i) (toEExpr v))
        (fs.map toEFrame)
  | block locals heap fs sp body =>
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap (.block (toCoreSpan sp) (toEStmt body))
        (fs.map toEFrame)
  | ite locals heap fs sp cond then_ else_ =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.ite (toCoreSpan sp) (toEExpr cond) (toEStmt then_) (toEStmt else_))
        (fs.map toEFrame)
  | «while» locals heap fs sp cond body =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.while (toCoreSpan sp) (toEExpr cond) (toEStmt body)) (fs.map toEFrame)
  | ret locals heap fs sp e =>
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap (.ret (toCoreSpan sp) (toEExpr e))
        (fs.map toEFrame)
  | ptrStore locals heap fs sp p i v =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.ptrStore (toCoreSpan sp) (toEExpr p) (toEExpr i) (toEExpr v))
        (fs.map toEFrame)
  | derefStore locals heap fs sp p v =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.derefStore (toCoreSpan sp) (toEExpr p) (toEExpr v)) (fs.map toEFrame)
  | call locals heap fs sp callee args m x body =>
      simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      try simp only [toEConfig, toECtrl, toEStmt, toEFrame, List.map]
      exact stepE_run locals heap
        (.call (toCoreSpan sp) callee.toE (args.map toEExpr) m x (toEStmt body))
        (fs.map toEFrame)

/-- A run of `n` surface steps is a run of `n` extended core steps. -/
theorem ssteps_simulates {n : Nat} {sc sc' : SConfig} (h : SSteps n sc sc') :
    ESteps n (toEConfig sc) (toEConfig sc') := by
  induction h with
  | zero sc => exact ESteps.zero (toEConfig sc)
  | succ h hs ih => exact ESteps.succ (stepS_simulates h) ih

/-- `Permits` agrees across the translation. -/
theorem outcomeS_permits_iff (ret : Option Ty) (sc : SConfig) :
    Permits ret (outcomeS sc) ↔ Permits ret (outcomeOf (toEConfig sc)) := by
  unfold Permits
  rw [outcomeS_eq]

/-! ## The simulation theorem -/

/-- The extended denotation simulates: the recorded extended core body is the
translation of the recorded surface body, every surface step has exactly one
extended core step from the related configuration, the relation is preserved,
and terminal outcomes agree. -/
theorem denote_simulates_ext
    {m : Zjson.JsonSurface.Syntax.Module}
    {d : Zjson.JsonSurface.DenoteExt.Denotation}
    (h : Zjson.JsonSurface.DenoteExt.denote m = .ok d) :
    Option.map EFunc.body d.entry =
      Option.map Zjson.JsonSurface.DenoteExt.toEStmt d.surface ∧
    (∀ (sc : Zjson.JsonSurface.DenoteExt.SConfig)
      (c : EConfig),
      Zjson.JsonSurface.DenoteExt.DenoteConfig sc c →
      (∀ (sc' : Zjson.JsonSurface.DenoteExt.SConfig),
        Zjson.JsonSurface.DenoteExt.SStep sc sc' →
        ∃ (n : Nat) (c' : EConfig),
          ESteps n c c' ∧ n = 1 ∧
          Zjson.JsonSurface.DenoteExt.DenoteConfig sc' c') ∧
      Zjson.JsonSurface.DenoteExt.outcomeS sc =
        Zjson.JsonSurface.DenoteExt.outcomeOf c) := by
  refine ⟨denote_core_eq h, ?_⟩
  intro sc c hc
  subst hc
  refine ⟨?_, outcomeS_eq sc⟩
  intro sc' hss
  exact ⟨1, toEConfig sc', ESteps.succ (stepS_simulates hss) (ESteps.zero _), rfl, rfl⟩

end Zjson.JsonSurface.DenoteExt
