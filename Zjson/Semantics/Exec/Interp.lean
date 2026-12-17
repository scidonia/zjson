import Zjson.Semantics.Exec.Config
import Zjson.Semantics.Exec.Step

namespace Zjson.Semantics.Exec

open Zjson.Core

/-! ## Fuel interpreter and agreement -/

/-- Run a configuration for at most the given fuel. Fuel exhaustion is a
distinct result and says nothing about divergence or a source fault. -/
def interp : Nat → Config → Result
  | 0, c => c.settle
  | n + 1, c =>
      match c.ctrl with
      | .run _ => interp n (step c)
      | _ => c.settle

/-- A terminal configuration reports its settled result at any fuel. -/
theorem interp_terminal : ∀ (n : Nat) {c : Config}, c.isTerminal = true →
    interp n c = c.settle
  | 0, _, _ => rfl
  | n + 1, c, h => by
      cases c with
      | mk locals heap ctrl fs =>
        cases ctrl with
        | run s => exact absurd h (by simp [Config.isTerminal])
        | ret v => rfl
        | done => rfl
        | faulted f => rfl

/-- One interpreter step from a run configuration. -/
theorem interp_succ_run (n : Nat) {c : Config} {s : Stmt} (h : c.ctrl = .run s) :
    interp (n + 1) c = interp n (step c) := by
  cases c with
  | mk locals heap ctrl fs =>
    cases ctrl with
    | run s' => rfl
    | ret v => cases h
    | done => cases h
    | faulted f => cases h

/-- The interpreter agrees with the step relation at sufficient fuel: if a run
of `n` steps reaches a terminal configuration, any fuel of at least `n` reports
that configuration's settled result. -/
theorem interp_agrees {n fuel : Nat} {c c' : Config} (hfuel : n ≤ fuel)
    (hsteps : Steps n c c') (hterm : c'.isTerminal = true) :
    interp fuel c = c'.settle := by
  induction fuel generalizing n c c' with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero hfuel
      subst hn
      cases hsteps with
      | zero => rfl
  | succ fuel ih =>
      cases n with
      | zero =>
          cases hsteps with
          | zero => exact interp_terminal _ hterm
      | succ m =>
          cases hsteps with
          | succ h hs =>
              have hm : m ≤ fuel := Nat.le_of_succ_le_succ hfuel
              obtain ⟨s, hrun⟩ := Step.ctrl_run h
              rw [interp_succ_run fuel hrun, step_sound h]
              exact ih hm hs hterm
