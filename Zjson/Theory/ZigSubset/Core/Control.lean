/-
Control-flow invariants and fuel accounting for the existing Z0 machine.

The loop and slice-iteration invariants are stated directly over the existing
`runTask` `.loop` and `.sliceFor` tasks, using the unfolding equations of
`Core.Constructs`. No second operational model is introduced. The remaining
theorems record the fuel relationship for function calls: a call at `F + 1`
evaluates its body at `F`, and a call expression at `F + 1` reaches its
`.call` task at `F`.
-/
import Zjson.Theory.ZigSubset.Core.Constructs
import Zjson.Theory.ZigSubset.Core.Slots

set_option autoImplicit false
set_option linter.unusedVariables false

open Zjson.Core (SliceDesc PtrDesc)

namespace Zjson.Theory.ZigSubset

/-! ## State-carrying exit observations -/

/-- A state-carrying exit satisfies `P` and stays within a rank bound. Fault
and exhaustion exits carry no state; a fault is allowed and exhaustion is
excluded. -/
def ExitSatisfies (P : State → Prop) (r : State → Nat) (bound : Nat) :
    Exit → Prop
  | .normal s => P s ∧ r s ≤ bound
  | .returned _ s => P s ∧ r s ≤ bound
  | .errored _ s => P s ∧ r s ≤ bound
  | .broke s => P s ∧ r s ≤ bound
  | .continued s => P s ∧ r s ≤ bound
  | .faulted _ => True
  | .exhausted => False

theorem ExitSatisfies.mono {P : State → Prop} {r : State → Nat} {e : Exit}
    {b1 b2 : Nat} (h : ExitSatisfies P r b1 e) (hle : b1 ≤ b2) :
    ExitSatisfies P r b2 e := by
  cases e <;> simp_all [ExitSatisfies] <;> omega

/-- One evaluation result preserves the state invariant and does not increase
the rank; an exhausted result is excluded. -/
def EvalInvariant (P : State → Prop) (r : State → Nat) (s : State) :
    EvalRes → Prop
  | .ok _ s1 => P s1 ∧ r s1 ≤ r s
  | .err _ s1 => P s1 ∧ r s1 ≤ r s
  | .fault _ => True
  | .exhausted => False

/-- One loop-body exit either continues with a strictly smaller rank or stops
with a non-exhausted exit preserving the invariant and not increasing rank. -/
def LoopBodyInvariant (P : State → Prop) (r : State → Nat) (s : State) :
    Exit → Prop
  | .normal s1 => P s1 ∧ r s1 < r s
  | .continued s1 => P s1 ∧ r s1 < r s
  | .broke s1 => P s1 ∧ r s1 ≤ r s
  | .returned _ s1 => P s1 ∧ r s1 ≤ r s
  | .errored _ s1 => P s1 ∧ r s1 ≤ r s
  | .faulted _ => True
  | .exhausted => False

/-- A state-carrying exit from a slice iteration lies at an index between the
initial index and the slice length. -/
def ExitIndexedSatisfies (Q : State → Nat → Prop) (lo hi : Nat) :
    Exit → Prop
  | .normal s => ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q s j
  | .returned _ s => ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q s j
  | .errored _ s => ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q s j
  | .broke s => ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q s j
  | .continued s => ∃ j, lo ≤ j ∧ j ≤ hi ∧ Q s j
  | .faulted _ => True
  | .exhausted => False

theorem ExitIndexedSatisfies.mono_lo {Q : State → Nat → Prop} {e : Exit}
    {lo1 lo2 hi : Nat} (h : ExitIndexedSatisfies Q lo1 hi e) (hle : lo2 ≤ lo1) :
    ExitIndexedSatisfies Q lo2 hi e := by
  cases e with
  | normal s =>
      rcases h with ⟨j, hj1, hj2, hQ⟩
      exact ⟨j, Nat.le_trans hle hj1, hj2, hQ⟩
  | returned v s =>
      rcases h with ⟨j, hj1, hj2, hQ⟩
      exact ⟨j, Nat.le_trans hle hj1, hj2, hQ⟩
  | errored err s =>
      rcases h with ⟨j, hj1, hj2, hQ⟩
      exact ⟨j, Nat.le_trans hle hj1, hj2, hQ⟩
  | broke s =>
      rcases h with ⟨j, hj1, hj2, hQ⟩
      exact ⟨j, Nat.le_trans hle hj1, hj2, hQ⟩
  | continued s =>
      rcases h with ⟨j, hj1, hj2, hQ⟩
      exact ⟨j, Nat.le_trans hle hj1, hj2, hQ⟩
  | faulted f => exact trivial
  | exhausted => exact h

private theorem val_eq_bool_of_asBool? {v : Val} {b : Bool}
    (h : v.asBool? = some b) : v = .scalar (.bool b) := by
  cases v with
  | scalar sv =>
      cases sv <;> simp_all [Val.asBool?]
  | _ => simp [Val.asBool?] at h

private theorem runTask_loop_cond_eval_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (err : Nat) (st1 : State)
    (hcond : runTask p o fuel (.expr st cond) = .ev (.err err st1)) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.errored err st1) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hcond]

private theorem runTask_loop_cond_nonbool
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
    (v : Val) (st1 : State)
    (hcond : runTask p o fuel (.expr st cond) = .ev (.ok v st1))
    (hv : v.asBool? = none) :
    runTask p o (fuel + 1) (.loop st cond cont body) =
      .ex (.faulted .typeMismatch) := by
  rw [runTask.eq_def]
  simp only [evalThenExitVal, TaskRes.asEval, hcond]
  rw [hv]

private theorem runTask_loop_cond_true_normal_some_eval_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (err : Nat)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.normal st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.err err st3)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      .ex (.errored err st3) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

private theorem runTask_loop_cond_true_normal_some_eval_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (f : SemFault)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.normal st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

private theorem runTask_loop_cond_true_continue_some_eval_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (err : Nat)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.continued st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.err err st3)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      .ex (.errored err st3) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

private theorem runTask_loop_cond_true_continue_some_eval_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (cond : Expr) (c : Expr) (body : Stmt)
    (f : SemFault)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st1))
    (hbody : runTask p o fuel (.stmt st1 body) = .ex (.continued st2))
    (hcont : runTask p o fuel (.expr st2 c) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.loop st cond (some c) body) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, evalThenExit, TaskRes.asEval, TaskRes.asExit,
    Val.asBool?, hcond, hbody, hcont]

/-- Loop invariant and ranking theorem over the existing `.loop` task.

At every loop guard/body/continue evaluation authorized by the rank bound
`r s < k`, the invariant `P` is preserved and ranks do not increase; body
normal/continue exits strictly decrease the rank. Starting with `r st + 1 < F`
ensures the `.loop` task at fuel `F` produces a non-exhausted exit whose
state-carrying results satisfy `P` and have rank at most `r st`. -/
theorem runTask_loop_invariant_ranking
    (p : Program) (o : ExternOracle)
    (cond : Expr) (cont : Option Expr) (body : Stmt)
    (P : State → Prop) (r : State → Nat)
    (hcond_runs : ∀ (k : Nat) (s : State), P s → r s < k →
      ∃ a : EvalRes, runTask p o k (.expr s cond) = .ev a)
    (hcond : ∀ (k : Nat) (s : State) (a : EvalRes), P s → r s < k →
      runTask p o k (.expr s cond) = .ev a → EvalInvariant P r s a)
    (hbody_runs : ∀ (k : Nat) (s : State), P s → r s < k →
      ∃ e : Exit, runTask p o k (.stmt s body) = .ex e)
    (hbody : ∀ (k : Nat) (s : State) (e : Exit), P s → r s < k →
      runTask p o k (.stmt s body) = .ex e →
      LoopBodyInvariant P r s e)
    (hcont_runs : ∀ (c : Expr), cont = some c →
      ∀ (k : Nat) (s : State), P s → r s < k →
      ∃ a : EvalRes, runTask p o k (.expr s c) = .ev a)
    (hcont : ∀ (c : Expr), cont = some c →
      ∀ (k : Nat) (s : State) (a : EvalRes), P s → r s < k →
      runTask p o k (.expr s c) = .ev a → EvalInvariant P r s a)
    (F : Nat) (st : State) (hP : P st) (hrank : r st + 1 < F) :
    ∃ e : Exit,
      runTask p o F (.loop st cond cont body) = .ex e ∧
      ExitSatisfies P r (r st) e := by
  induction F generalizing st with
  | zero => omega
  | succ K ih =>
      have hrankK : r st < K := by omega
      obtain ⟨a, ha⟩ := hcond_runs K st hP hrankK
      have hca := hcond K st a hP hrankK ha
      cases a with
      | exhausted =>
          simp [EvalInvariant] at hca
      | fault f =>
          refine ⟨.faulted f, ?_, by simp [ExitSatisfies]⟩
          exact runTask_loop_cond_fault p o K st cond cont body f ha
      | err err st1 =>
          simp [EvalInvariant] at hca
          refine ⟨.errored err st1, ?_, ?_⟩
          · exact runTask_loop_cond_eval_err p o K st cond cont body err st1 ha
          · exact hca
      | ok v st1 =>
          simp [EvalInvariant] at hca
          rcases hca with ⟨hP1, hr1⟩
          cases hv : v.asBool? with
          | none =>
              refine ⟨.faulted .typeMismatch, ?_, by simp [ExitSatisfies]⟩
              exact runTask_loop_cond_nonbool p o K st cond cont body v st1 ha hv
          | some b =>
              cases b with
              | false =>
                  have hv' : v = .scalar (.bool false) :=
                    val_eq_bool_of_asBool? hv
                  have hcond' : runTask p o K (.expr st cond) =
                      .ev (.ok (.scalar (.bool false)) st1) := by
                    simpa [hv'] using ha
                  refine ⟨.normal st1,
                    runTask_loop_cond_false p o K st st1 cond cont body hcond',
                    ?_⟩
                  exact ⟨hP1, hr1⟩
              | true =>
                  have hv' : v = .scalar (.bool true) :=
                    val_eq_bool_of_asBool? hv
                  have hcond' : runTask p o K (.expr st cond) =
                      .ev (.ok (.scalar (.bool true)) st1) := by
                    simpa [hv'] using ha
                  have hrank1 : r st1 < K := by omega
                  obtain ⟨eB, hb⟩ := hbody_runs K st1 hP1 hrank1
                  have hBi := hbody K st1 eB hP1 hrank1 hb
                  cases eB with
                  | normal st2 =>
                      simp [LoopBodyInvariant] at hBi
                      rcases hBi with ⟨hP2, hr2⟩
                      cases cont with
                      | none =>
                          have hloop :=
                            runTask_loop_cond_true_normal_none p o K st st1 st2
                              cond body hcond' hb
                          have hr2K : r st2 + 1 < K := by omega
                          obtain ⟨ef, hf, hs⟩ := ih st2 hP2 hr2K
                          refine ⟨ef, ?_, ?_⟩
                          · rw [hloop]; exact hf
                          · exact ExitSatisfies.mono hs (by omega)
                      | some c =>
                          have hP2' : P st2 := hP2
                          obtain ⟨ac, hc⟩ := hcont_runs c rfl K st2 hP2' (by omega)
                          have hcc := hcont c rfl K st2 ac hP2' (by omega) hc
                          cases ac with
                          | ok vc st3 =>
                              simp [EvalInvariant] at hcc
                              rcases hcc with ⟨hP3, hr3⟩
                              have hloop :=
                                runTask_loop_cond_true_normal_some p o K st st1
                                  st2 st3 cond c body vc hcond' hb hc
                              have hr3K : r st3 + 1 < K := by omega
                              obtain ⟨ef, hf, hs⟩ := ih st3 hP3 hr3K
                              refine ⟨ef, ?_, ?_⟩
                              · rw [hloop]; exact hf
                              · exact ExitSatisfies.mono hs (by omega)
                          | err err st3 =>
                              simp [EvalInvariant] at hcc
                              rcases hcc with ⟨hP3, hr3⟩
                              have hloop :=
                                runTask_loop_cond_true_normal_some_eval_err p o K
                                  st st1 st2 st3 cond c body err hcond' hb hc
                              refine ⟨.errored err st3, hloop, ?_⟩
                              exact ⟨hP3, by omega⟩
                          | fault f =>
                              have hloop :=
                                runTask_loop_cond_true_normal_some_eval_fault p o K
                                  st st1 st2 cond c body f hcond' hb hc
                              exact ⟨.faulted f, hloop, by simp [ExitSatisfies]⟩
                          | exhausted =>
                              simp [EvalInvariant] at hcc
                  | continued st2 =>
                      simp [LoopBodyInvariant] at hBi
                      rcases hBi with ⟨hP2, hr2⟩
                      cases cont with
                      | none =>
                          have hloop :=
                            runTask_loop_cond_true_continue_none p o K st st1 st2
                              cond body hcond' hb
                          have hr2K : r st2 + 1 < K := by omega
                          obtain ⟨ef, hf, hs⟩ := ih st2 hP2 hr2K
                          refine ⟨ef, ?_, ?_⟩
                          · rw [hloop]; exact hf
                          · exact ExitSatisfies.mono hs (by omega)
                      | some c =>
                          obtain ⟨ac, hc⟩ := hcont_runs c rfl K st2 hP2 (by omega)
                          have hcc := hcont c rfl K st2 ac hP2 (by omega) hc
                          cases ac with
                          | ok vc st3 =>
                              simp [EvalInvariant] at hcc
                              rcases hcc with ⟨hP3, hr3⟩
                              have hloop :=
                                runTask_loop_cond_true_continue_some p o K st st1
                                  st2 st3 cond c body vc hcond' hb hc
                              have hr3K : r st3 + 1 < K := by omega
                              obtain ⟨ef, hf, hs⟩ := ih st3 hP3 hr3K
                              refine ⟨ef, ?_, ?_⟩
                              · rw [hloop]; exact hf
                              · exact ExitSatisfies.mono hs (by omega)
                          | err err st3 =>
                              simp [EvalInvariant] at hcc
                              rcases hcc with ⟨hP3, hr3⟩
                              have hloop :=
                                runTask_loop_cond_true_continue_some_eval_err p o K
                                  st st1 st2 st3 cond c body err hcond' hb hc
                              refine ⟨.errored err st3, hloop, ?_⟩
                              exact ⟨hP3, by omega⟩
                          | fault f =>
                              have hloop :=
                                runTask_loop_cond_true_continue_some_eval_fault p o K
                                  st st1 st2 cond c body f hcond' hb hc
                              exact ⟨.faulted f, hloop, by simp [ExitSatisfies]⟩
                          | exhausted =>
                              simp [EvalInvariant] at hcc
                  | broke st2 =>
                      simp [LoopBodyInvariant] at hBi
                      rcases hBi with ⟨hP2, hr2⟩
                      have hloop :=
                        runTask_loop_cond_true_break p o K st st1 st2 cond cont
                          body hcond' hb
                      exact ⟨.normal st2, hloop, ⟨hP2, by omega⟩⟩
                  | returned ret st2 =>
                      simp [LoopBodyInvariant] at hBi
                      rcases hBi with ⟨hP2, hr2⟩
                      have hloop :=
                        runTask_loop_cond_true_returned p o K st st1 st2 cond cont
                          body ret hcond' hb
                      exact ⟨.returned ret st2, hloop, ⟨hP2, by omega⟩⟩
                  | errored err st2 =>
                      simp [LoopBodyInvariant] at hBi
                      rcases hBi with ⟨hP2, hr2⟩
                      have hloop :=
                        runTask_loop_cond_true_errored p o K st st1 st2 cond cont
                          body err hcond' hb
                      exact ⟨.errored err st2, hloop, ⟨hP2, by omega⟩⟩
                  | faulted f =>
                      have hloop :=
                        runTask_loop_cond_true_fault p o K st st1 cond cont body f
                          hcond' hb
                      exact ⟨.faulted f, hloop, by simp [ExitSatisfies]⟩
                  | exhausted =>
                      simp [LoopBodyInvariant] at hBi

/-- Slice-iteration invariant over the actual `.sliceFor` task.

The invariant `Q s i` relates the loop state and next index. Each body run for
element `v` at index `i < n` preserves `Q` at index `i + 1` after the local `x`
binding is dropped; normal/continue results continue to the next index, and
break/return/error results terminate at index `i + 1`. Starting with fuel
strictly larger than `n - k` ensures a non-exhausted exit whose state-carrying
results satisfy `Q` at some index in `[k, n]`. -/
theorem runTask_sliceFor_invariant
    (p : Program) (o : ExternOracle)
    (d : SliceDesc) (elem : Ty) (x : LocalId) (body : Stmt)
    (n : Nat) (Q : State → Nat → Prop)
    (hbody_runs : ∀ (fuel : Nat) (s : State) (i : Nat) (v : Val),
      Q s i → i < n → n - i ≤ fuel →
      ∃ e : Exit,
        runTask p o fuel
          (.stmt { s with env := ⟨x, v, .const⟩ :: s.env } body) = .ex e)
    (hbody : ∀ (fuel : Nat) (s : State) (i : Nat) (v : Val) (e : Exit),
      Q s i → i < n → n - i ≤ fuel →
      runTask p o fuel
        (.stmt { s with env := ⟨x, v, .const⟩ :: s.env } body) = .ex e →
      (match e with
       | .normal s' =>
           Q { s' with env := Env.drop s'.env x } (i + 1)
       | .continued s' =>
           Q { s' with env := Env.drop s'.env x } (i + 1)
       | .broke s' =>
           Q { s' with env := Env.drop s'.env x } (i + 1)
       | .returned _ s' =>
           Q { s' with env := Env.drop s'.env x } (i + 1)
       | .errored _ s' =>
           Q { s' with env := Env.drop s'.env x } (i + 1)
       | .faulted _ => True
       | .exhausted => False))
    (F : Nat) (st : State) (k : Nat) (hk : k ≤ n)
    (hbound : n - k < F) (hQ : Q st k) :
    ∃ e : Exit,
      runTask p o F (.sliceFor st d elem k n x body) = .ex e ∧
      ExitIndexedSatisfies Q k n e := by
  induction F generalizing st k with
  | zero => omega
  | succ K ih =>
      by_cases hdone : k ≥ n
      · have hkn : k = n := by omega
        refine ⟨.normal st,
          runTask_sliceFor_done p o K st d elem k n x body hdone, ?_⟩
        exact ⟨k, by omega, by omega, hQ⟩
      · have hklt : k < n := by omega
        have hrem : n - k ≤ K := by omega
        cases hread : SliceOps.readElem? d elem st.heap k with
        | error f =>
            refine ⟨.faulted (liftAccess f),
              runTask_sliceFor_read_error p o K st d elem k n x body f
                (by omega) hread,
              by simp [ExitIndexedSatisfies]⟩
        | ok v =>
            obtain ⟨eB, hb⟩ := hbody_runs K st k v hQ hklt hrem
            have hBi := hbody K st k v eB hQ hklt hrem hb
            cases eB with
            | normal st' =>
                have hQ' : Q { st' with env := Env.drop st'.env x } (k + 1) := hBi
                have hloop :=
                  runTask_sliceFor_step_normal p o K st st' d elem k n x body v
                    hklt hread hb
                have hbound' : n - (k + 1) < K := by omega
                obtain ⟨ef, hf, hs⟩ := ih
                  { st' with env := Env.drop st'.env x } (k + 1)
                  (by omega) hbound' hQ'
                refine ⟨ef, ?_, ?_⟩
                · rw [hloop]; exact hf
                · exact ExitIndexedSatisfies.mono_lo hs (by omega)
            | continued st' =>
                have hQ' : Q { st' with env := Env.drop st'.env x } (k + 1) := hBi
                have hloop :=
                  runTask_sliceFor_step_continue p o K st st' d elem k n x body v
                    hklt hread hb
                have hbound' : n - (k + 1) < K := by omega
                obtain ⟨ef, hf, hs⟩ := ih
                  { st' with env := Env.drop st'.env x } (k + 1)
                  (by omega) hbound' hQ'
                refine ⟨ef, ?_, ?_⟩
                · rw [hloop]; exact hf
                · exact ExitIndexedSatisfies.mono_lo hs (by omega)
            | broke st' =>
                have hQ' : Q { st' with env := Env.drop st'.env x } (k + 1) := hBi
                refine ⟨.normal { st' with env := Env.drop st'.env x },
                  runTask_sliceFor_step_break p o K st st' d elem k n x body v
                    hklt hread hb,
                  ?_⟩
                exact ⟨k + 1, by omega, by omega, hQ'⟩
            | returned ret st' =>
                have hQ' : Q { st' with env := Env.drop st'.env x } (k + 1) := hBi
                refine ⟨.returned ret { st' with env := Env.drop st'.env x },
                  runTask_sliceFor_step_returned p o K st st' d elem k n x body v
                    ret hklt hread hb,
                  ?_⟩
                exact ⟨k + 1, by omega, by omega, hQ'⟩
            | errored err st' =>
                have hQ' : Q { st' with env := Env.drop st'.env x } (k + 1) := hBi
                refine ⟨.errored err { st' with env := Env.drop st'.env x },
                  runTask_sliceFor_step_errored p o K st st' d elem k n x body v
                    err hklt hread hb,
                  ?_⟩
                exact ⟨k + 1, by omega, by omega, hQ'⟩
            | faulted f =>
                refine ⟨.faulted f,
                  runTask_sliceFor_step_fault p o K st d elem k n x body v f
                    hklt hread hb,
                  by simp [ExitIndexedSatisfies]⟩
            | exhausted =>
                simp at hBi

/-! ## Z0 recursion fuel -/

/-- The body task of a function call at its own fuel. -/
abbrev callBodyTask (f : Func) (st : State) (args : List Val) : Task :=
  .stmt { st with env := Env.ofParams f.params args, defers := [] }
    (Stmt.block f.span f.body)

theorem runTask_call_succ_normal_unit
    (p : Program) (o : ExternOracle) (fuel fid : Nat)
    (args : List Val) (st : State) (f : Func) (stBody : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .unit)
    (hbody : runTask p o fuel (callBodyTask f st args) =
      .ex (.normal stBody)) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.scalar .unit)
        { stBody with env := st.env, defers := st.defers }) := by
  have hbeq : (f.ret == .unit) = true := by
    rw [hret]
    exact Ty.eq_refl .unit
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hbeq]

theorem runTask_call_succ_returned
    (p : Program) (o : ExternOracle) (fuel fid : Nat)
    (args : List Val) (st : State) (f : Func)
    (v : Val) (stBody : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel (callBodyTask f st args) =
      .ex (.returned v stBody))
    (hty : v.hasTy f.ret = true) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok v { stBody with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hty]

theorem runTask_expr_call_call_task_fuel
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (r : RunRes)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o fuel (.call fid vs st1) = .run r) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      (match r with
       | .ok v st2 => .ev (.ok v st2)
       | .err e st2 => .ev (.err e st2)
       | .fault f => .ev (.fault f)
       | .exhausted => .exhausted) := by
  rw [runTask.eq_def]
  cases r with
  | ok v st2 =>
      simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]
  | err e st2 =>
      simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]
  | fault f =>
      simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]
  | exhausted =>
      simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

/-- A nested call expression evaluated at `F + 1` reaches its `.call` task at
`F`; that call's body is then evaluated at `F - 1`, strictly decreasing along
the call chain. -/
theorem runTask_nested_call_fuel_decrease
    (p : Program) (o : ExternOracle) (F : Nat)
    (st st1 : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (r : RunRes)
    (hargs : runTask p o F (.args st args) = .evArgs (.ok vs st1))
    (hcall : runTask p o F (.call fid vs st1) = .run r) :
    runTask p o (F + 1) (.expr st (.call s fid ty args)) =
      (match r with
       | .ok v st2 => .ev (.ok v st2)
       | .err e st2 => .ev (.err e st2)
       | .fault f => .ev (.fault f)
       | .exhausted => .exhausted) :=
  runTask_expr_call_call_task_fuel p o F st st1 s fid ty args vs r hargs hcall

/-! ## Concrete Z0 loop and call witnesses -/

private def witnessSpan : Span := ⟨0, 0⟩

private def witnessCond : Expr := .boolLit witnessSpan true

private def witnessBody : Stmt := .brk witnessSpan

private def witnessLoop : Stmt :=
  .while witnessSpan witnessCond none witnessBody

private def witnessFunc : Func :=
  { span := witnessSpan, id := 0, params := [], ret := .unit, body := witnessLoop }

private def witnessProgram : Program :=
  { funcs := [witnessFunc], externs := [], asserts := [], entry := 0, layout := [] }

private def witnessParamState : State :=
  { env := Env.ofParams witnessFunc.params []
    heap := initialState.heap
    defers := []
    nextAlloc := 0 }

private theorem witnessParamState_eq_initial : witnessParamState = initialState := by
  simp [witnessParamState, witnessFunc, Env.ofParams, initialState]

private theorem witnessParamState_update :
    ({ witnessParamState with env := initialState.env, defers := initialState.defers } : State) =
      initialState := by
  rw [witnessParamState_eq_initial]

theorem witness_loopProgram_loop :
    runTask witnessProgram ExternOracle.never 2
        (.loop initialState witnessCond none witnessBody) =
      .ex (.normal initialState) := by
  have hcond : runTask witnessProgram ExternOracle.never 1
      (.expr initialState witnessCond) =
      .ev (.ok (.scalar (.bool true)) initialState) := by
    rw [runTask.eq_def]
    simp [witnessCond]
  have hbody : runTask witnessProgram ExternOracle.never 1
      (.stmt initialState witnessBody) = .ex (.broke initialState) := by
    rw [runTask.eq_def]
    simp [witnessBody]
  exact runTask_loop_cond_true_break witnessProgram ExternOracle.never 1
    initialState initialState initialState witnessCond none witnessBody hcond hbody

theorem witness_loopProgram_while :
    runTask witnessProgram ExternOracle.never 3
        (.stmt initialState witnessLoop) =
      .ex (.normal initialState) := by
  have h1 := witness_loopProgram_loop
  have hw := runTask_stmt_while witnessProgram ExternOracle.never 2
    initialState witnessSpan witnessCond none witnessBody
  change runTask witnessProgram ExternOracle.never 3
    (.stmt initialState (.while witnessSpan witnessCond none witnessBody)) =
    .ex (.normal initialState)
  rw [hw]
  exact h1

theorem witness_loopProgram_invariant :
    ∃ e : Exit,
      runTask witnessProgram ExternOracle.never 2
          (.loop initialState witnessCond none witnessBody) = .ex e ∧
        ExitSatisfies (fun _ : State => True) (fun _ : State => 0) 0 e := by
  have hcond_runs : ∀ (k : Nat) (s : State), True → 0 < k →
      ∃ a : EvalRes,
        runTask witnessProgram ExternOracle.never k (.expr s witnessCond) = .ev a := by
    intro k s _ hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨.ok (.scalar (.bool true)) s, ?_⟩
    rw [runTask.eq_def]
    simp [witnessCond]
  have hcond : ∀ (k : Nat) (s : State) (a : EvalRes), True → 0 < k →
      runTask witnessProgram ExternOracle.never k (.expr s witnessCond) = .ev a →
      EvalInvariant (fun _ : State => True) (fun _ : State => 0) s a := by
    intro k s a _ hk hres
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hrun : runTask witnessProgram ExternOracle.never (j + 1)
        (.expr s witnessCond) =
        .ev (.ok (.scalar (.bool true)) s) := by
      rw [runTask.eq_def]
      simp [witnessCond]
    rw [hrun] at hres
    cases hres
    simp [EvalInvariant]
  have hbody_runs : ∀ (k : Nat) (s : State), True → 0 < k →
      ∃ e : Exit,
        runTask witnessProgram ExternOracle.never k (.stmt s witnessBody) = .ex e := by
    intro k s _ hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨.broke s, ?_⟩
    rw [runTask.eq_def]
    simp [witnessBody]
  have hbody : ∀ (k : Nat) (s : State) (e : Exit), True → 0 < k →
      runTask witnessProgram ExternOracle.never k (.stmt s witnessBody) = .ex e →
      LoopBodyInvariant (fun _ : State => True) (fun _ : State => 0) s e := by
    intro k s e _ hk hres
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hrun : runTask witnessProgram ExternOracle.never (j + 1)
        (.stmt s witnessBody) = .ex (.broke s) := by
      rw [runTask.eq_def]
      simp [witnessBody]
    rw [hrun] at hres
    cases hres
    simp [LoopBodyInvariant]
  have hcont_runs : ∀ (c : Expr), none = some c →
      ∀ (k : Nat) (s : State), True → 0 < k →
      ∃ a : EvalRes,
        runTask witnessProgram ExternOracle.never k (.expr s c) = .ev a := by
    intro c hc
    cases hc
  have hcont : ∀ (c : Expr), none = some c →
      ∀ (k : Nat) (s : State) (a : EvalRes), True → 0 < k →
      runTask witnessProgram ExternOracle.never k (.expr s c) = .ev a →
      EvalInvariant (fun _ : State => True) (fun _ : State => 0) s a := by
    intro c hc
    cases hc
  exact runTask_loop_invariant_ranking witnessProgram ExternOracle.never
    witnessCond none witnessBody
    (fun _ : State => True) (fun _ : State => 0)
    hcond_runs hcond hbody_runs hbody hcont_runs hcont
    2 initialState trivial (by omega)

theorem witness_callProgram_runs :
    runTask witnessProgram ExternOracle.never 5 (.call 0 [] initialState) =
      .run (.ok (.scalar .unit) initialState) := by
  have hfunc : witnessProgram.func? 0 = some witnessFunc := by
    simp [witnessProgram, witnessFunc, Program.func?]
  have hlen : ([] : List Val).length = witnessFunc.params.length := rfl
  have hret : witnessFunc.ret = .unit := rfl
  have hcond : runTask witnessProgram ExternOracle.never 1
      (.expr initialState witnessCond) =
      .ev (.ok (.scalar (.bool true)) initialState) := by
    rw [runTask.eq_def]
    simp [witnessCond]
  have hbrk : runTask witnessProgram ExternOracle.never 1
      (.stmt initialState witnessBody) = .ex (.broke initialState) := by
    rw [runTask.eq_def]
    simp [witnessBody]
  have hloop : runTask witnessProgram ExternOracle.never 2
      (.loop initialState witnessCond none witnessBody) =
      .ex (.normal initialState) :=
    runTask_loop_cond_true_break witnessProgram ExternOracle.never 1
      initialState initialState initialState witnessCond none witnessBody hcond hbrk
  have hwhile : runTask witnessProgram ExternOracle.never 3
      (.stmt initialState witnessLoop) =
      .ex (.normal initialState) := by
    change runTask witnessProgram ExternOracle.never 3
      (.stmt initialState (.while witnessSpan witnessCond none witnessBody)) =
      .ex (.normal initialState)
    rw [runTask_stmt_while witnessProgram ExternOracle.never 2
      initialState witnessSpan witnessCond none witnessBody]
    exact hloop
  have hdefers : runTask witnessProgram ExternOracle.never 3
      (.defers initialState false initialState.defers.reverse) =
      .defs (.ok initialState) := by
    have hrev : initialState.defers.reverse = [] := rfl
    rw [hrev]
    exact runTask_defers_nil witnessProgram ExternOracle.never 2
      initialState false
  have hparam := witnessParamState_eq_initial
  have hb0 : runTask witnessProgram ExternOracle.never 3
      (.stmt witnessParamState witnessLoop) = .ex (.normal witnessParamState) := by
    rw [hparam]
    exact hwhile
  have hd0 : runTask witnessProgram ExternOracle.never 3
      (.defers witnessParamState false witnessParamState.defers.reverse) =
      .defs (.ok witnessParamState) := by
    rw [hparam]
    exact hdefers
  have hb : runTask witnessProgram ExternOracle.never 3
      (.stmt { witnessParamState with defers := [] } witnessLoop) =
      .ex (.normal witnessParamState) := by
    have : ({ witnessParamState with defers := [] } : State) = witnessParamState := by
      simp [witnessParamState]
    rw [this]
    exact hb0
  have hd : runTask witnessProgram ExternOracle.never 3
      (.defers { witnessParamState with defers := [] } false
        witnessParamState.defers.reverse) =
      .defs (.ok witnessParamState) := by
    have h1 : ({ witnessParamState with defers := [] } : State) = witnessParamState := by
      simp [witnessParamState]
    have h2 : witnessParamState.defers.reverse = [] := by
      simp [witnessParamState]
    rw [h1, h2]
    exact hd0
  have hblock : runTask witnessProgram ExternOracle.never 4
      (callBodyTask witnessFunc initialState []) =
      .ex (.normal witnessParamState) := by
    have hst : ({ initialState with env := Env.ofParams witnessFunc.params [], defers := [] } : State) =
        witnessParamState := by
      simp [witnessParamState, initialState, witnessFunc, Env.ofParams]
    unfold callBodyTask
    rw [hst]
    exact runTask_stmt_block_normal witnessProgram ExternOracle.never 3
      witnessParamState witnessParamState witnessParamState
      witnessFunc.span witnessFunc.body hb hd
  have hres := runTask_call_succ_normal_unit witnessProgram ExternOracle.never 4 0 []
    initialState witnessFunc initialState hfunc hlen hret hblock
  simpa [witnessParamState_update] using hres

#print axioms ExitSatisfies
#print axioms ExitSatisfies.mono
#print axioms EvalInvariant
#print axioms LoopBodyInvariant
#print axioms ExitIndexedSatisfies
#print axioms ExitIndexedSatisfies.mono_lo
#print axioms runTask_loop_invariant_ranking
#print axioms runTask_sliceFor_invariant
#print axioms runTask_call_succ_normal_unit
#print axioms runTask_call_succ_returned
#print axioms runTask_expr_call_call_task_fuel
#print axioms runTask_nested_call_fuel_decrease
#print axioms witness_loopProgram_loop
#print axioms witness_loopProgram_while
#print axioms witness_loopProgram_invariant
#print axioms witness_callProgram_runs

end Zjson.Theory.ZigSubset
