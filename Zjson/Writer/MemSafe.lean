import Zjson.Core.Alloc
import Zjson.Semantics.Model.Heap
import Zjson.Semantics.Exec.MemSafe
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.DenoteExt.IR
import Zjson.Writer.PushRecProof
import Zjson.JsonSurface.Writer.Fixture

namespace Zjson.Writer

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.JsonSurface.DenoteExt

/-!
# Memory safety of the pinned writer on the extended machine

`Zjson.Semantics.Exec.MemSafe` is stated over an arbitrary reachability
relation, so the writer's machine instantiates it directly: `EReachable` is the
extended machine's finite run relation and `ENoMemFault` is `MemSafe` at it.
The alignment theorem `enoMemFault_of_reachesNormal` turns a run to a normal
terminal into the universal statement that no reachable configuration is a
memory-fault terminal, which `pushRec_total_correct` supplies for every state
satisfying `PushRecPre`.

Claimed: the pinned four-line body (`kernel/json/zig/walk.zig:425-428`,
`pushRecBody`) performs no memory fault on any reachable configuration when it
starts from a `PushRecPre` state. Not claimed: the caller's own execution, the
compiled program, or any JSON document's safety.
-/

/-! ## Terminal vocabulary -/

/-- A configuration whose control is a memory-fault terminal. -/
def EMemFaultTerminal (c : EConfig) : Prop :=
  ∃ f : MemFault, c.ctrl = .faulted (.mem f)

/-- A configuration whose control has completed normally. -/
def ENormalTerminal (c : EConfig) : Prop :=
  c.ctrl = .done ∨ ∃ v : EValue, c.ctrl = .ret v

/-! ## The interface instance -/

/-- `c'` is reachable from `c` in finitely many extended steps. -/
def EReachable (c c' : EConfig) : Prop := ∃ n : Nat, ESteps n c c'

/-- No configuration reachable from `c` is a memory-fault terminal. -/
def ENoMemFault (c : EConfig) : Prop :=
  MemSafe EReachable EMemFaultTerminal c

/-! ## Reachability -/

/-- Bounded extended runs compose. -/
theorem esteps_trans {n m : Nat} {a b c : EConfig}
    (h₁ : ESteps n a b) (h₂ : ESteps m b c) : ESteps (n + m) a c := by
  revert h₂
  induction h₁ with
  | zero =>
      intro h₂
      simpa using h₂
  | succ h _ ih =>
      intro h₂
      simpa only [Nat.succ_add] using ESteps.succ h (ih h₂)

/-- Zero-step reachability. -/
theorem ereachable_refl (c : EConfig) : EReachable c c :=
  ⟨0, ESteps.zero c⟩

/-- Reachability composes. -/
theorem ereachable_trans {a b c : EConfig}
    (h₁ : EReachable a b) (h₂ : EReachable b c) : EReachable a c := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, esteps_trans hn hm⟩

/-- The predicate is closed under reachability. -/
theorem enoMemFault_of_reachable {c c' : EConfig}
    (h : ENoMemFault c) (hr : EReachable c c') : ENoMemFault c' := by
  intro d hd
  exact h d (ereachable_trans hr hd)

/-! ## Alignment helpers -/

/-- An extended step is determined by its source configuration. -/
private theorem estep_deterministic {c c' c'' : EConfig}
    (h₁ : EStep c c') (h₂ : EStep c c'') : c' = c'' := by
  rw [← stepE_sound h₁, ← stepE_sound h₂]

/-- Every extended step starts at a run control. -/
private theorem estep_ctrl_run {c c' : EConfig} (h : EStep c c') :
    ∃ s : EStmt, c.ctrl = .run s := by
  cases h <;> exact ⟨_, rfl⟩

/-- A normal terminal is not a memory-fault terminal. -/
private theorem enormalTerminal_not_memFault {c : EConfig}
    (h : ENormalTerminal c) : ¬ EMemFaultTerminal c := by
  rintro ⟨f, hf⟩
  rcases h with hd | ⟨v, hv⟩
  · rw [hd] at hf
    cases hf
  · rw [hv] at hf
    cases hf

/-- A normal terminal admits no extended step. -/
private theorem enormalTerminal_not_run {c : EConfig} (h : ENormalTerminal c) :
    ¬ ∃ s : EStmt, c.ctrl = .run s := by
  rintro ⟨s, hs⟩
  rcases h with hd | ⟨v, hv⟩
  · rw [hd] at hs
    cases hs
  · rw [hv] at hs
    cases hs

/-- A memory-fault terminal admits no extended step. -/
private theorem ememFaultTerminal_not_run {c : EConfig}
    (h : EMemFaultTerminal c) : ¬ ∃ s : EStmt, c.ctrl = .run s := by
  rintro ⟨s, hs⟩
  obtain ⟨f, hf⟩ := h
  rw [hf] at hs
  cases hs

/-- A run that starts at a configuration with no run control has length zero. -/
private theorem esteps_eq_zero_of_not_run {k : Nat} {a b : EConfig}
    (h : ¬ ∃ s : EStmt, a.ctrl = .run s) (hs : ESteps k a b) : b = a := by
  revert h
  induction hs with
  | zero => intro _; rfl
  | succ hst _ _ =>
      intro h
      exact absurd (estep_ctrl_run hst) h

/-- Extending a run by `k` steps from the same configuration: the first `i`
steps are a prefix and the remaining `k` steps run from the prefix's end. -/
private theorem esteps_split (i k : Nat) :
    ∀ {a b c : EConfig}, ESteps i a b → ESteps (i + k) a c → ESteps k b c := by
  induction i with
  | zero =>
      intro a b c h₁ h₂
      cases h₁ with
      | zero => simpa using h₂
  | succ i ih =>
      intro a b c h₁ h₂
      rw [Nat.succ_add] at h₂
      cases h₁ with
      | succ hst hs =>
          cases h₂ with
          | succ hst' hs' =>
              have heq : _ = _ := estep_deterministic hst hst'
              cases heq
              exact ih hs hs'

/-- A run that reaches a normal terminal never visits a memory-fault terminal.
The proof aligns the two runs by determinism: the shorter prefix is a prefix of
the longer one, and a normal terminal has no step. -/
private theorem esteps_no_memFaultTerminal {n : Nat} {c c' : EConfig}
    (hs : ESteps n c c') (hn : ENormalTerminal c') :
    ∀ {d : EConfig}, EReachable c d → ¬ EMemFaultTerminal d := by
  intro d hreach hbad
  obtain ⟨m, hms⟩ := hreach
  have hnr : ¬ ∃ s : EStmt, c'.ctrl = .run s := enormalTerminal_not_run hn
  by_cases hnm : n ≤ m
  · have hms' : ESteps (n + (m - n)) c d := by
      rw [Nat.add_sub_of_le hnm]
      exact hms
    have hst : ESteps (m - n) c' d := esteps_split n (m - n) hs hms'
    have hdc : d = c' := esteps_eq_zero_of_not_run hnr hst
    have hnm' : ¬ EMemFaultTerminal c' := enormalTerminal_not_memFault hn
    rw [← hdc] at hnm'
    exact hnm' hbad
  · have hmn : m ≤ n := by omega
    have hs' : ESteps (m + (n - m)) c c' := by
      rw [Nat.add_sub_of_le hmn]
      exact hs
    have hst : ESteps (n - m) d c' := esteps_split m (n - m) hms hs'
    have hdnr : ¬ ∃ s : EStmt, d.ctrl = .run s := ememFaultTerminal_not_run hbad
    have hdc : c' = d := esteps_eq_zero_of_not_run hdnr hst
    have hnm' : ¬ EMemFaultTerminal c' := enormalTerminal_not_memFault hn
    rw [hdc] at hnm'
    exact hnm' hbad

/-! ## Alignment with a normal terminal -/

/-- `c` reaches a normally completed configuration in finitely many steps. -/
def EReachesNormal (c : EConfig) : Prop :=
  ∃ n : Nat, ∃ c' : EConfig, ESteps n c c' ∧ ENormalTerminal c'

/-- A run that reaches a normal terminal never visits a memory-fault terminal. -/
theorem enoMemFault_of_reachesNormal {c : EConfig} (h : EReachesNormal c) :
    ENoMemFault c := by
  obtain ⟨n, c', hs, hn⟩ := h
  intro d hrd
  exact esteps_no_memFaultTerminal hs hn hrd

/-! ## The pinned writer -/

/-- The pinned `pushRec` entry body has no memory fault on any configuration
reachable from a state satisfying the writer's precondition. -/
theorem pushRec_noMemFault
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ENoMemFault (EConfig.initial env h (toEStmt pushRecBody)) := by
  obtain ⟨_, n, h', _, _, _, _, hsteps, _⟩ :=
    pushRec_total_correct env h rec cnt tag start stop k capacity ws hpre
  exact enoMemFault_of_reachesNormal ⟨n, ⟨env, h', .done, []⟩, hsteps, Or.inl rfl⟩

/-- The writer fixture is a state the theorem applies to. -/
theorem pushRec_fixture_noMemFault :
    ENoMemFault
      (EConfig.initial Zjson.JsonSurface.Writer.writerLocals
        Zjson.JsonSurface.Writer.writerHeap (toEStmt pushRecBody)) :=
  pushRec_noMemFault _ _ _ _ _ _ _ _ _ _ pushRecPre_witness

/-! ## Non-triviality witnesses -/

/-- The predicate is discriminating: a memory-fault terminal is not safe. -/
example : ¬ ENoMemFault (⟨[], Heap.empty, .faulted (.mem .outOfBounds), []⟩ : EConfig) := by
  intro h
  exact h ⟨[], Heap.empty, .faulted (.mem .outOfBounds), []⟩
    (ereachable_refl _) ⟨.outOfBounds, rfl⟩

/-- The detector finds a memory fault while one is present. -/
example : EMemFaultTerminal
    (⟨[], Heap.empty, .faulted (.mem .outOfBounds), []⟩ : EConfig) :=
  ⟨.outOfBounds, rfl⟩

/-- A completed configuration is a normal terminal. -/
example : ENormalTerminal (⟨[], Heap.empty, .done, []⟩ : EConfig) := Or.inl rfl

/-- A real one-step run reaches a normal terminal. -/
example : EReachesNormal (EConfig.initial [] Heap.empty (.skip default)) :=
  ⟨1, ⟨[], Heap.empty, .done, []⟩,
    ESteps.succ (EStep.skip [] Heap.empty [] default) (ESteps.zero _), Or.inl rfl⟩

/-- The predicate holds of a state reached by a normal-terminating run. -/
example : ENoMemFault (⟨[], Heap.empty, .done, []⟩ : EConfig) :=
  enoMemFault_of_reachesNormal ⟨0, _, ESteps.zero _, Or.inl rfl⟩

/-- The algebra at zero-step runs. -/
example : ESteps (0 + 0) (⟨[], Heap.empty, .done, []⟩ : EConfig)
    (⟨[], Heap.empty, .done, []⟩ : EConfig) :=
  esteps_trans (ESteps.zero _) (ESteps.zero _)

/-- Reachability composes at the same configuration. -/
example : EReachable (⟨[], Heap.empty, .done, []⟩ : EConfig)
    (⟨[], Heap.empty, .done, []⟩ : EConfig) :=
  ereachable_trans (ereachable_refl _) (ereachable_refl _)

/-- The closure lemma carries safety across the zero-step run. -/
example : ENoMemFault (⟨[], Heap.empty, .done, []⟩ : EConfig) :=
  enoMemFault_of_reachable
    (enoMemFault_of_reachesNormal ⟨0, _, ESteps.zero _, Or.inl rfl⟩)
    (ereachable_refl _)

/-! ## Axiom census -/

#print axioms EMemFaultTerminal
#print axioms ENormalTerminal
#print axioms EReachable
#print axioms ENoMemFault
#print axioms EReachesNormal
#print axioms esteps_trans
#print axioms ereachable_refl
#print axioms ereachable_trans
#print axioms enoMemFault_of_reachable
#print axioms enoMemFault_of_reachesNormal
#print axioms pushRec_noMemFault
#print axioms pushRec_fixture_noMemFault
