/-
Unfolding and denotation lemmas for the core operational constructs of the
supported Zig subset.

Every theorem here is a direct equation for the existing fuel-indexed
`runTask` machine; no operational rule is added. The lemmas turn the common
imperative forms (sequencing, declarations, assignment, returns, branches,
blocks with defer cleanup, try/catch, loops, slice iteration, and calls) into
small step equations that later proofs can compose.
-/
import Zjson.Theory.ZigSubset.Semantics

set_option autoImplicit false
set_option linter.unusedVariables false

open Zjson.Core (SliceDesc PtrDesc)
open Zjson.Semantics.Model

namespace Zjson.Theory.ZigSubset

/-! ## Argument lists -/

theorem runTask_args_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) :
    runTask p o (fuel + 1) (.args st []) = .evArgs (.ok [] st) := by
  rw [runTask.eq_def]

theorem runTask_args_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o fuel (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o (fuel + 1) (.args st (e :: rest)) =
      .evArgs (.ok (v :: vs) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, he, hr]

/-! ## Statements -/

theorem runTask_stmt_skip (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

theorem runTask_stmt_seq_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (a b : Stmt) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st'))
    (hb : runTask p o fuel (.stmt st' b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (v : Val) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem runTask_stmt_seq_errored (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (e : Nat) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.errored e st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.errored e st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem runTask_stmt_seq_broke (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.broke st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.broke st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem runTask_stmt_seq_continued (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.continued st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.continued st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem runTask_stmt_seq_faulted (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (f : SemFault)
    (ha : runTask p o fuel (.stmt st a) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem runTask_stmt_decl_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : Expr) (body : Stmt) (v : Val) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st'))
    (hbody : runTask p o fuel
      (.stmt { st' with env := ⟨x, v, m⟩ :: st'.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

theorem runTask_stmt_assign_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (x : LocalId) (rhs : Expr) (v : Val) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st'))
    (hass : Env.assign? st'.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st' with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hass]

theorem runTask_stmt_assign_unbound
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (x : LocalId) (rhs : Expr) (v : Val)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st'))
    (hass : Env.assign? st'.env x v = .error (.unbound x)) :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.faulted (.unboundLocal x)) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hass]

theorem runTask_stmt_assign_const
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (x : LocalId) (rhs : Expr) (v : Val)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st'))
    (hass : Env.assign? st'.env x v = .error (.constAssign x)) :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.faulted (.constAssign x)) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hass]

theorem runTask_stmt_ret
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (e : Expr) (v : Val) :
    runTask p o fuel (.expr st e) = .ev (.ok v st') →
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.returned v st') := by
  intro h
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_stmt_ret_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (err : Nat) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.err err st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.errored err st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_stmt_ret_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (f : SemFault)
    (h : runTask p o fuel (.expr st e) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_stmt_ite_true
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (cond : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbranch : runTask p o fuel (.stmt st1 tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

theorem runTask_stmt_ite_false
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (cond : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hbranch : runTask p o fuel (.stmt st1 eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

theorem runTask_stmt_ifOpt_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (scrut : Expr) (x : LocalId)
    (tB eB : Stmt) (e : Ty) (payload : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt e (some payload)) st1))
    (hbranch : runTask p o fuel
      (.stmt { st1 with env := ⟨x, payload, .const⟩ :: st1.env } tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

theorem runTask_stmt_ifOpt_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (scrut : Expr) (x : LocalId)
    (tB eB : Stmt) (e : Ty) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt e none) st1))
    (hbranch : runTask p o fuel (.stmt st1 eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

theorem runTask_stmt_ifOpt_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (scrut : Expr) (x : LocalId)
    (tB eB : Stmt) (f : SemFault)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x tB eB)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut]

/-! ## Blocks and defer cleanup -/

theorem runTask_stmt_block_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (body : Stmt)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) =
        .defs (.ok st'')) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.normal { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdef]

theorem runTask_stmt_block_returned
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (body : Stmt) (v : Val)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) =
        .defs (.ok st'')) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.returned v { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdef]

theorem runTask_stmt_block_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (body : Stmt) (err : Nat)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.errored err st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } true st'.defers.reverse) =
        .defs (.ok st'')) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.errored err { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdef]

theorem runTask_stmt_block_broke
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (body : Stmt)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.broke st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) =
        .defs (.ok st'')) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.broke { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdef]

theorem runTask_stmt_block_continued
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (body : Stmt)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.continued st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) =
        .defs (.ok st'')) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.continued { st'' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdef]

theorem runTask_stmt_block_normal_defers_any
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (body : Stmt) (d : TaskRes)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) = d) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      (match d.asDefs with
       | .ok st'' => .ex (.normal { st'' with defers := st.defers })
       | .error f => .ex (.faulted f)) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]
  rw [hdef]
  rfl

theorem runTask_stmt_block_errored_defers_any
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (body : Stmt) (err : Nat) (d : TaskRes)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.errored err st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } true st'.defers.reverse) = d) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      (match d.asDefs with
       | .ok st'' => .ex (.errored err { st'' with defers := st.defers })
       | .error f => .ex (.faulted f)) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]
  rw [hdef]
  rfl

theorem runTask_stmt_block_returned_defers_any
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (body : Stmt) (v : Val) (d : TaskRes)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) = d) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      (match d.asDefs with
       | .ok st'' => .ex (.returned v { st'' with defers := st.defers })
       | .error f => .ex (.faulted f)) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]
  rw [hdef]
  rfl

theorem runTask_stmt_block_broke_defers_any
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (body : Stmt) (d : TaskRes)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.broke st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) = d) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      (match d.asDefs with
       | .ok st'' => .ex (.broke { st'' with defers := st.defers })
       | .error f => .ex (.faulted f)) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]
  rw [hdef]
  rfl

theorem runTask_stmt_block_continued_defers_any
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (body : Stmt) (d : TaskRes)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.continued st'))
    (hdef : runTask p o fuel
      (.defers { st' with defers := [] } false st'.defers.reverse) = d) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      (match d.asDefs with
       | .ok st'' => .ex (.continued { st'' with defers := st.defers })
       | .error f => .ex (.faulted f)) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]
  rw [hdef]
  rfl

theorem runTask_stmt_block_faulted_body
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (body : Stmt) (f : SemFault)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]

theorem runTask_stmt_block_exhausted_body
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (body : Stmt)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } body) = .exhausted) :
    runTask p o (fuel + 1) (.stmt st (.block s body)) = .exhausted := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]

/-! ## try statements -/

theorem runTask_stmt_tryStmt_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (e : Expr) (x : LocalId) (body : Stmt)
    (t : Ty) (payload : Val) (r : TaskRes)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.ok t payload) st1))
    (hbranch : runTask p o fuel
      (.stmt { st1 with env := ⟨x, payload, .const⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.tryStmt s e x body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h, hbranch]

theorem runTask_stmt_tryStmt_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (e : Expr) (x : LocalId) (body : Stmt)
    (t : Ty) (name : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.err t name) st1)) :
    runTask p o (fuel + 1) (.stmt st (.tryStmt s e x body)) =
      .ex (.errored name st1) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_stmt_tryStmt_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (x : LocalId) (body : Stmt)
    (f : SemFault)
    (h : runTask p o fuel (.expr st e) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.tryStmt s e x body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

theorem runTask_stmt_deferStmt
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.deferStmt s body)) =
      .ex (.normal { st with defers := st.defers ++ [⟨false, body⟩] }) := by
  rw [runTask.eq_def]

theorem runTask_stmt_errdeferStmt
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.errdeferStmt s body)) =
      .ex (.normal { st with defers := st.defers ++ [⟨true, body⟩] }) := by
  rw [runTask.eq_def]

/-! ## Defer stack -/

theorem runTask_defers_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (onError : Bool) :
    runTask p o (fuel + 1) (.defers st onError []) = .defs (.ok st) := by
  rw [runTask.eq_def]

theorem runTask_defers_skip_error
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (d : Defer) (rest : List Defer)
    (herr : d.isErr = true) :
    runTask p o (fuel + 1) (.defers st false (d :: rest)) =
      runTask p o fuel (.defers st false rest) := by
  rw [runTask.eq_def]
  simp [herr]

theorem runTask_defers_run_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (r : TaskRes)
    (hcond : (d.isErr && !onError) = false)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.normal st'))
    (hinner : runTask p o fuel
      (.defers { st' with defers := [] } onError st'.defers) =
        .defs (.ok st''))
    (hrest : runTask p o fuel (.defers st'' onError rest) = r) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) = r := by
  rw [runTask.eq_def]
  simp [hcond, TaskRes.asExit, TaskRes.asDefs, hbody, hinner, hrest]

theorem runTask_defers_run_body_faulted
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (f : SemFault)
    (hcond : (d.isErr && !onError) = false)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) =
      .defs (.error f) := by
  rw [runTask.eq_def]
  simp [hcond, TaskRes.asExit, hbody]

theorem runTask_defers_run_body_unsupported
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (e : Exit)
    (hcond : (d.isErr && !onError) = false)
    (hne : ∀ st' : State, e ≠ .normal st')
    (hnf : ∀ f : SemFault, e ≠ .faulted f)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex e) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) =
      .defs (.error .unsupported) := by
  rw [runTask.eq_def]
  cases e <;> simp_all [TaskRes.asExit]

theorem runTask_defers_run_inner_error
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (onError : Bool) (d : Defer) (rest : List Defer)
    (f : SemFault)
    (hcond : (d.isErr && !onError) = false)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.normal st'))
    (hinner : runTask p o fuel
      (.defers { st' with defers := [] } onError st'.defers) =
        .defs (.error f)) :
    runTask p o (fuel + 1) (.defers st onError (d :: rest)) =
      .defs (.error f) := by
  rw [runTask.eq_def]
  simp [hcond, TaskRes.asExit, TaskRes.asDefs, hbody, hinner]

/-! ## Expressions -/

theorem runTask_expr_tryE_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (a : Expr)
    (t : Ty) (payload : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.ok t payload) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.ok payload st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_tryE_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (a : Expr)
    (n : Nat)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.err ty n) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.err n st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_tryE_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (errs : ErrorSet) (a : Expr)
    (f : SemFault)
    (ha : runTask p o fuel (.expr st a) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_tryE_eval_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (a : Expr)
    (e : Nat)
    (ha : runTask p o fuel (.expr st a) = .ev (.err e st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.err e st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_catchE_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a d : Expr) (x : LocalId) (t : Ty) (payload : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.ok t payload) st')) :
    runTask p o (fuel + 1) (.expr st (.catchE s ty errs a x d)) =
      .ev (.ok payload st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_catchE_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a d : Expr) (x : LocalId) (n : Nat) (r : TaskRes)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.err ty n) st'))
    (hd : runTask p o fuel (.expr
      { st' with env := ⟨x, .err ty n, .const⟩ :: st'.env } d) = r) :
    runTask p o (fuel + 1)
      (.expr st (.catchE s ty errs a x d)) = r := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hd]

theorem runTask_expr_catchE_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a d : Expr) (x : LocalId) (f : SemFault)
    (ha : runTask p o fuel (.expr st a) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.catchE s ty errs a x d)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_catchE_eval_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a d : Expr) (x : LocalId) (e : Nat)
    (ha : runTask p o fuel (.expr st a) = .ev (.err e st')) :
    runTask p o (fuel + 1) (.expr st (.catchE s ty errs a x d)) =
      .ev (.err e st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_orelseE_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a d : Expr)
    (e : Ty) (x : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.opt e (some x)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s ty a d)) =
      .ev (.ok x st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_orelseE_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a d : Expr)
    (e : Ty)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.opt e none) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s ty a d)) =
      runTask p o fuel (.expr st' d) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_orelseE_none_result
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a d : Expr)
    (e : Ty) (r : TaskRes)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.opt e none) st'))
    (hd : runTask p o fuel (.expr st' d) = r) :
    runTask p o (fuel + 1) (.expr st (.orelseE s ty a d)) = r := by
  rw [runTask_expr_orelseE_none p o fuel st st' s ty a d e ha, hd]

theorem runTask_expr_unwrapOpt_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a : Expr)
    (e : Ty) (x : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.opt e (some x)) st')) :
    runTask p o (fuel + 1) (.expr st (.unwrapOpt s ty a)) =
      .ev (.ok x st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_unwrapOpt_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a : Expr)
    (e : Ty)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.opt e none) st')) :
    runTask p o (fuel + 1) (.expr st (.unwrapOpt s ty a)) =
      .ev (.fault .nullUnwrap) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_ifE_true
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (ty : Ty) (cond thenE elseE : Expr)
    (r : TaskRes)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hb : runTask p o fuel (.expr st1 thenE) = r) :
    runTask p o (fuel + 1) (.expr st (.ifE s ty cond thenE elseE)) = r := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, Val.asBool?, hc, hb]

theorem runTask_expr_ifE_false
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (ty : Ty) (cond thenE elseE : Expr)
    (r : TaskRes)
    (hc : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st1))
    (hb : runTask p o fuel (.expr st1 elseE) = r) :
    runTask p o (fuel + 1) (.expr st (.ifE s ty cond thenE elseE)) = r := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, Val.asBool?, hc, hb]

/-! ## Calls -/

theorem runTask_expr_call_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o fuel (.call fid vs st1) = .run (.ok v st2)) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

theorem runTask_expr_call_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (err : Nat)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o fuel (.call fid vs st1) = .run (.err err st2)) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.err err st2) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

theorem runTask_expr_call_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (f : SemFault)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o fuel (.call fid vs st1) = .run (.fault f)) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

theorem runTask_expr_call_exhausted
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o fuel (.call fid vs st1) = .exhausted) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) = .exhausted := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

theorem runTask_expr_callExtern_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (horacle : o.call fid vs st1.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st1 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, horacle]

theorem runTask_expr_callExtern_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (err : Nat)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (horacle : o.call fid vs st1.heap = some (.error err)) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.err err st1) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, horacle]

theorem runTask_expr_callExtern_unmodeled
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (horacle : o.call fid vs st1.heap = none) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.fault (.unmodeledExtern fid)) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, horacle]

theorem runTask_call_missing
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State)
    (hfunc : p.func? fid = none) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.fault (.missingFunction fid)) := by
  rw [runTask.eq_def]
  simp [hfunc]

theorem runTask_call_arity
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (hfunc : p.func? fid = some f)
    (hlen : args.length ≠ f.params.length) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.fault .arityMismatch) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen]

theorem runTask_call_returned
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
      (.stmt { st with env := Env.ofParams f.params args, defers := [] }
        (Stmt.block f.span f.body)) = .ex (.returned v st'))
    (hty : v.hasTy f.ret = true) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok v { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hty]

theorem runTask_expr_callIndirect_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (s : Span) (ty : Ty) (callee : Expr)
    (args : List Expr) (t : Ty) (fid : Nat) (vs : List Val) (v : Val)
    (hcallee : runTask p o fuel (.expr st callee) =
      .ev (.ok (.fnPtr t fid) st1))
    (hargs : runTask p o fuel (.args st1 args) = .evArgs (.ok vs st2))
    (hcall : runTask p o fuel (.call fid vs st2) = .run (.ok v st3)) :
    runTask p o (fuel + 1) (.expr st (.callIndirect s ty callee args)) =
      .ev (.ok v st3) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs,
    TaskRes.asRun, hcallee, hargs, hcall]

/-! ## Switch statements -/

theorem runTask_stmt_switchStmt_arm
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (scrut : Expr) (arms : List (Pat × Stmt))
    (dflt : Option Stmt) (v : Val) (body : Stmt) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st1))
    (harm : firstArm arms v = some body)
    (hbody : runTask p o fuel (.stmt st1 body) = r) :
    runTask p o (fuel + 1) (.stmt st (.switchStmt s scrut arms dflt)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, harm, hbody]

theorem runTask_stmt_switchStmt_default
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (scrut : Expr) (arms : List (Pat × Stmt))
    (body : Stmt) (v : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st1))
    (harm : firstArm arms v = none)
    (hbody : runTask p o fuel (.stmt st1 body) = r) :
    runTask p o (fuel + 1)
        (.stmt st (.switchStmt s scrut arms (some body))) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, harm, hbody]

theorem runTask_stmt_switchStmt_noMatch
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (scrut : Expr) (arms : List (Pat × Stmt))
    (v : Val)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st1))
    (harm : firstArm arms v = none) :
    runTask p o (fuel + 1)
        (.stmt st (.switchStmt s scrut arms none)) =
      .ex (.faulted .noMatch) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, harm]

/-! ## Loops -/

theorem runTask_stmt_while
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (cond : Expr) (cont : Option Expr) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.while s cond cont body)) =
      runTask p o fuel (.loop st cond cont body) := by
  rw [runTask.eq_def]

theorem runTask_loop_cond_false
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st1)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.normal st1) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

theorem runTask_loop_cond_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (f : SemFault)
    (hcond : runTask p o fuel (.expr st cond) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hcond]

theorem runTask_loop_cond_true_normal_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.normal st2)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st2 cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem runTask_loop_cond_true_normal_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (vc : Val)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.normal st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.ok vc st3)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      runTask p o fuel (.loop st3 cond (some c) body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

theorem runTask_loop_cond_true_continue_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.continued st2)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st2 cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem runTask_loop_cond_true_continue_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (vc : Val)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.continued st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.ok vc st3)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      runTask p o fuel (.loop st3 cond (some c) body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

theorem runTask_loop_cond_true_break
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.broke st2)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.normal st2) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem runTask_loop_cond_true_returned
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (v : Val)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.returned v st2)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.returned v st2) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem runTask_loop_cond_true_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (err : Nat)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.errored err st2)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.errored err st2) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem runTask_loop_cond_true_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (f : SemFault)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

/-! ## Slice iteration -/

theorem runTask_stmt_sliceFor_entry
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (iter : Expr) (x : LocalId) (body : Stmt)
    (d : SliceDesc) (elem : Ty) (n : Nat)
    (hiter : runTask p o fuel (.expr st iter) =
      .ev (.ok (.slice d elem) st1))
    (hcount : SliceOps.elemCount? d elem = some n) :
    runTask p o (fuel + 1) (.stmt st (.sliceFor s iter x body)) =
      runTask p o fuel (.sliceFor st1 d elem 0 n x body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hiter, hcount]

theorem runTask_stmt_sliceFor_badLayout
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (iter : Expr) (x : LocalId) (body : Stmt)
    (d : SliceDesc) (elem : Ty)
    (hiter : runTask p o fuel (.expr st iter) =
      .ev (.ok (.slice d elem) st1))
    (hcount : SliceOps.elemCount? d elem = none) :
    runTask p o (fuel + 1) (.stmt st (.sliceFor s iter x body)) =
      .ex (.faulted .unsupportedLayout) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hiter, hcount]

theorem runTask_sliceFor_done
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (hk : k ≥ n) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [hk]

theorem runTask_sliceFor_read_error
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (f : AccessFault)
    (hk : ¬ k ≥ n)
    (hread : SliceOps.readElem? d elem st.heap k = .error f) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.faulted (liftAccess f)) := by
  rw [runTask.eq_def]
  simp [hk, hread]

theorem runTask_sliceFor_step_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.normal st')) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      runTask p o fuel
        (.sliceFor { st' with env := Env.drop st'.env x } d elem (k + 1) n x body) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

theorem runTask_sliceFor_step_continue
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.continued st')) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      runTask p o fuel
        (.sliceFor { st' with env := Env.drop st'.env x } d elem (k + 1) n x body) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

theorem runTask_sliceFor_step_break
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.broke st')) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.normal { st' with env := Env.drop st'.env x }) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

theorem runTask_sliceFor_step_returned
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val) (ret : Val)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.returned ret st')) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.returned ret { st' with env := Env.drop st'.env x }) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

theorem runTask_sliceFor_step_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val) (err : Nat)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.errored err st')) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.errored err { st' with env := Env.drop st'.env x }) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

theorem runTask_sliceFor_step_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) (v : Val) (f : SemFault)
    (hk : k < n)
    (hread : SliceOps.readElem? d elem st.heap k = .ok v)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, v, .const⟩ :: st.env } body) =
        .ex (.faulted f)) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [show ¬ k ≥ n by omega, hread, TaskRes.asExit, hbody]

/-! ## Public evaluator wrappers -/

theorem eval_def (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) :
    eval p o fuel st e = (runTask p o fuel (.expr st e)).asEval := rfl

theorem exec_def (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Stmt) :
    exec p o fuel st s = (runTask p o fuel (.stmt st s)).asExit := rfl

theorem call_def (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) :
    call p o fuel fid args st = (runTask p o fuel (.call fid args st)).asRun := rfl

theorem eval_eq (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (r : EvalRes)
    (h : runTask p o fuel (.expr st e) = .ev r) :
    eval p o fuel st e = r := by
  simp [eval, TaskRes.asEval, h]

theorem exec_eq (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Stmt) (r : Exit)
    (h : runTask p o fuel (.stmt st s) = .ex r) :
    exec p o fuel st s = r := by
  simp [exec, TaskRes.asExit, h]

theorem call_eq (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (r : RunRes)
    (h : runTask p o fuel (.call fid args st) = .run r) :
    call p o fuel fid args st = r := by
  simp [call, TaskRes.asRun, h]

#print axioms runTask_stmt_seq_normal
#print axioms runTask_stmt_decl_ok
#print axioms runTask_stmt_assign_ok
#print axioms runTask_stmt_block_normal
#print axioms runTask_expr_tryE_err
#print axioms runTask_expr_catchE_err
#print axioms runTask_defers_run_normal
#print axioms runTask_stmt_sliceFor_entry
#print axioms runTask_loop_cond_true_normal_none
#print axioms eval_eq
#print axioms exec_eq

end Zjson.Theory.ZigSubset
