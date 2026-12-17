/-
A minimal continuation-indexed Hoare layer over the surface machine.

A `SSpec` describes a statement that runs in finitely many surface steps and
then hands control to its continuation through `finishS`. The continuation is
represented by the frame list, so the contract is local: it holds for every
continuation. `STriple` is the closed form at the empty frame list.

There is no separation logic here. The store contracts state only the
evaluation and store facts a single store needs; the caller keeps the spatial,
frame, and permission obligations.
-/

import Zjson.JsonSurface.DenoteExt.Machine
import Zjson.Semantics.Model.StoreFacts

namespace Zjson.Theory.Hoare

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.DenoteExt

/-! ## Contracts -/

/-- A predicate over the surface machine's locals and heap. -/
abbrev SPre := EEnv → Heap → Prop

/-- A continuation-indexed total-correctness contract: from every state
satisfying `P`, the statement runs in finitely many steps and resumes its
continuation with a state satisfying `Q`. -/
def SSpec (P : SPre) (s : SStmt) (Q : SPre) : Prop :=
  ∀ env h fs, P env h →
    ∃ n env' h', SSteps n ⟨env, h, .run s, fs⟩ (finishS env' h' fs) ∧ Q env' h'

/-- The closed form of a statement contract: from `P` the initial
configuration runs to `.done` with the empty frame list, satisfying `Q`. -/
def STriple (P : SPre) (s : SStmt) (Q : SPre) : Prop :=
  ∀ env h, P env h →
    ∃ n env' h',
      SSteps n (SConfig.initial env h s) ⟨env', h', .done, []⟩ ∧ Q env' h'

/-- A closed triple is a contract at the empty continuation. -/
theorem triple_of_spec {P : SPre} {s : SStmt} {Q : SPre}
    (h : SSpec P s Q) : STriple P s Q := by
  intro env h₀ hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := h env h₀ [] hP
  exact ⟨n, env', h', hsteps, hQ⟩

theorem ssteps_trans {a b : Nat} {c c' c'' : SConfig}
    (h₁ : SSteps a c c') (h₂ : SSteps b c' c'') : SSteps (a + b) c c'' := by
  induction h₁ with
  | zero c => simpa using h₂
  | succ h hs ih =>
      have := ih h₂
      simpa [Nat.succ_add] using SSteps.succ h this

/-! ## Statement rules -/

/-- A skip hands control to the continuation without changing the state. -/
theorem skip_spec (env : EEnv) (h : Heap) (sp : Zjson.Surface.Span) :
    SSpec (fun env' h' => env' = env ∧ h' = h) (.skip sp)
      (fun env' h' => env' = env ∧ h' = h) := by
  intro env' h' fs hpre
  obtain ⟨henv, hheap⟩ := hpre
  subst env'
  subst h'
  exact ⟨1, env, h, SSteps.succ (SStep.skip env h fs sp) (SSteps.zero _), rfl, rfl⟩

/-- Sequencing: run `a` under the continuation `b`, then run `b` under the
caller's continuation. The link premise turns `a`'s exit state into `b`'s
entry state. -/
theorem seq_spec {sp : Zjson.Surface.Span} {a b : SStmt} {P Q R : SPre}
    {P₂ : SPre}
    (ha : SSpec P a Q) (hlink : ∀ env h, Q env h → P₂ env h)
    (hb : SSpec P₂ b R) : SSpec P (.seq sp a b) R := by
  intro env h fs hP
  obtain ⟨n, env₁, h₁, hsteps, hQ⟩ := ha env h (.seq b :: fs) hP
  have hsteps' : SSteps n ⟨env, h, .run a, .seq b :: fs⟩
      (finishS env₁ h₁ (.seq b :: fs)) := hsteps
  rw [show finishS env₁ h₁ (.seq b :: fs) = ⟨env₁, h₁, .run b, fs⟩ from rfl] at hsteps'
  obtain ⟨m, env₂, h₂, hsteps₂, hR⟩ := hb env₁ h₁ fs (hlink env₁ h₁ hQ)
  have hstep : SSteps 1 ⟨env, h, .run (.seq sp a b), fs⟩
      ⟨env, h, .run a, .seq b :: fs⟩ :=
    SSteps.succ (SStep.seq env h fs sp a b) (SSteps.zero _)
  exact ⟨1 + (n + m), env₂, h₂,
    ssteps_trans hstep (ssteps_trans hsteps' hsteps₂), hR⟩

/-- A block runs its body under one extra continuation frame. -/
theorem block_spec {sp : Zjson.Surface.Span} {body : SStmt} {P Q : SPre}
    (h : SSpec P body Q) : SSpec P (.block sp body) Q := by
  intro env h₀ fs hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := h env h₀ (.block :: fs) hP
  have hsteps' : SSteps n ⟨env, h₀, .run body, .block :: fs⟩
      (finishS env' h' (.block :: fs)) := hsteps
  rw [show finishS env' h' (.block :: fs) = finishS env' h' fs from rfl] at hsteps'
  have hstep : SSteps 1 ⟨env, h₀, .run (.block sp body), fs⟩
      ⟨env, h₀, .run body, .block :: fs⟩ :=
    SSteps.succ (SStep.block env h₀ fs sp body) (SSteps.zero _)
  exact ⟨1 + n, env', h', ssteps_trans hstep hsteps', hQ⟩

/-! ## Store contracts -/

/-- A pointer store. The caller supplies the evaluation facts, the resolved
element pointer, and the successful store. -/
theorem ptrStore_spec (env : EEnv) (h : Heap) {sp : Zjson.Surface.Span}
    {p i v : SExpr} {pd pd' : PtrDesc} {iv vv : EValue} {h' : Heap}
    (hp : evalS env h p = .ok (.ptr pd))
    (hi : evalS env h i = .ok iv)
    (hv : evalS env h v = .ok vv)
    (ha : addPtr? (.ptr pd) iv = .ok (.ptr pd'))
    (hs : storePtr? pd' vv h = .ok h') :
    SSpec (fun env' h₀ => env' = env ∧ h₀ = h) (.ptrStore sp p i v)
      (fun env' h₀ => env' = env ∧ h₀ = h') := by
  intro env' h₀ fs hpre
  obtain ⟨henv, hheap⟩ := hpre
  subst env'
  subst h₀
  refine ⟨1, env, h', ?_, rfl, rfl⟩
  have := SSteps.succ (SStep.ptrStore env h fs sp p i v) (SSteps.zero _)
  simpa [stepPtrStoreS, hp, hi, hv, ha, hs] using this

/-- A dereference store. The caller supplies the evaluation facts and the
successful store. -/
theorem derefStore_spec (env : EEnv) (h : Heap) {sp : Zjson.Surface.Span}
    {p v : SExpr} {pd : PtrDesc} {vv : EValue} {h' : Heap}
    (hp : evalS env h p = .ok (.ptr pd))
    (hv : evalS env h v = .ok vv)
    (hs : storePtr? pd vv h = .ok h') :
    SSpec (fun env' h₀ => env' = env ∧ h₀ = h) (.derefStore sp p v)
      (fun env' h₀ => env' = env ∧ h₀ = h') := by
  intro env' h₀ fs hpre
  obtain ⟨henv, hheap⟩ := hpre
  subst env'
  subst h₀
  refine ⟨1, env, h', ?_, rfl, rfl⟩
  have := SSteps.succ (SStep.derefStore env h fs sp p v) (SSteps.zero _)
  simpa [stepDerefStoreS, hp, hv, hs] using this

/-- Pre-strengthening and post-weakening for a continuation-indexed contract. -/
theorem consequence_spec {P P' Q Q' : SPre} {s : SStmt}
    (hpre : ∀ env h, P' env h → P env h)
    (h : SSpec P s Q)
    (hpost : ∀ env h, Q env h → Q' env h) : SSpec P' s Q' := by
  intro env h₀ fs hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := h env h₀ fs (hpre env h₀ hP)
  exact ⟨n, env', h', hsteps, hpost env' h' hQ⟩

/-- The closed form of the consequence rule. -/
theorem consequence_triple {P P' Q Q' : SPre} {s : SStmt}
    (hpre : ∀ env h, P' env h → P env h)
    (h : STriple P s Q)
    (hpost : ∀ env h, Q env h → Q' env h) : STriple P' s Q' := by
  intro env h₀ hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := h env h₀ (hpre env h₀ hP)
  exact ⟨n, env', h', hsteps, hpost env' h' hQ⟩

/-- A branch whose condition evaluates to a fixed boolean under the
precondition. -/
theorem ite_spec {sp : Zjson.Surface.Span} {cond : SExpr}
    {t e : SStmt} {P Q : SPre} (b : Bool)
    (hcond : ∀ env h, P env h → evalS env h cond = .ok (.scalar (.bool b)))
    (hbr : SSpec P (if b then t else e) Q) :
    SSpec P (.ite sp cond t e) Q := by
  intro env h fs hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := hbr env h fs hP
  have hstep : SSteps 1 ⟨env, h, .run (.ite sp cond t e), fs⟩
      ⟨env, h, .run (if b then t else e), fs⟩ := by
    cases b with
    | true =>
        have := SSteps.succ (SStep.ite env h fs sp cond t e) (SSteps.zero _)
        simpa [stepS, hcond env h hP] using this
    | false =>
        have := SSteps.succ (SStep.ite env h fs sp cond t e) (SSteps.zero _)
        simpa [stepS, hcond env h hP] using this
  exact ⟨1 + n, env', h', ssteps_trans hstep hsteps, hQ⟩

/-- Total correctness of a loop: invariant `I`, decreasing natural measure `m`,
a fault-free decidable condition, exit post `Q`, and a body contract under the
true condition that preserves `I` and decreases `m`. -/
theorem while_spec {sp : Zjson.Surface.Span} {cond : SExpr} {body : SStmt}
    {I Q : SPre} (m : EEnv → Heap → Nat)
    (hcond : ∀ env h, I env h →
      evalS env h cond = .ok (.scalar (.bool true)) ∨
      evalS env h cond = .ok (.scalar (.bool false)))
    (hexit : ∀ env h, I env h →
      evalS env h cond = .ok (.scalar (.bool false)) → Q env h)
    (hbody : ∀ env h, I env h →
      evalS env h cond = .ok (.scalar (.bool true)) →
      SSpec I body (fun env' h' => I env' h' ∧ m env' h' < m env h)) :
    SSpec I (.while sp cond body) Q := by
  have Hbody : ∀ k env h fs, I env h →
      evalS env h cond = .ok (.scalar (.bool true)) → m env h = k →
      ∃ n env' h', SSteps n ⟨env, h, .run body, .while cond body :: fs⟩
        (finishS env' h' fs) ∧ Q env' h' := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro env h fs hI ht hm
      obtain ⟨nb, env₁, h₁, hsb, hpost⟩ :=
        hbody env h hI ht env h (.while cond body :: fs) hI
      obtain ⟨hI₁, hm₁⟩ := hpost
      have hsb' : SSteps nb ⟨env, h, .run body, .while cond body :: fs⟩
          (finishS env₁ h₁ (.while cond body :: fs)) := hsb
      rcases hcond env₁ h₁ hI₁ with ht₁ | hf₁
      · have hfin : finishS env₁ h₁ (.while cond body :: fs) =
            ⟨env₁, h₁, .run body, .while cond body :: fs⟩ := by
          simp [finishS, ht₁]
        obtain ⟨nr, env₂, h₂, hsr, hQ⟩ :=
          ih (m env₁ h₁) (by omega) env₁ h₁ fs hI₁ ht₁ rfl
        exact ⟨nb + nr, env₂, h₂,
          ssteps_trans (by rw [hfin] at hsb'; exact hsb') hsr, hQ⟩
      · have hfin : finishS env₁ h₁ (.while cond body :: fs) = finishS env₁ h₁ fs := by
          simp [finishS, hf₁]
        exact ⟨nb, env₁, h₁, by rw [hfin] at hsb'; exact hsb',
          hexit env₁ h₁ hI₁ hf₁⟩
  intro env h fs hI
  rcases hcond env h hI with ht | hf
  · have hstep : SSteps 1 ⟨env, h, .run (.while sp cond body), fs⟩
        ⟨env, h, .run body, .while cond body :: fs⟩ := by
      have := SSteps.succ (SStep.«while» env h fs sp cond body) (SSteps.zero _)
      simpa [stepS, ht] using this
    obtain ⟨nb, env', h', hsb, hQ⟩ := Hbody (m env h) env h fs hI ht rfl
    exact ⟨1 + nb, env', h', ssteps_trans hstep hsb, hQ⟩
  · have hstep : SSteps 1 ⟨env, h, .run (.while sp cond body), fs⟩
        (finishS env h fs) := by
      have := SSteps.succ (SStep.«while» env h fs sp cond body) (SSteps.zero _)
      simpa [stepS, hf] using this
    exact ⟨1, env, h, hstep, hexit env h hI hf⟩

/-- The spatial-frame adapter: carry a heap predicate `R` through a contract. -/
theorem frame_spec {P Q : SPre} {s : SStmt} {R : Heap → Prop}
    (h : SSpec P s Q)
    (hstable : ∀ env h env' h', P env h → Q env' h' → R h → R h') :
    SSpec (fun env h => P env h ∧ R h) s (fun env' h' => Q env' h' ∧ R h') := by
  intro env h₀ fs hP
  obtain ⟨hP, hR⟩ := hP
  obtain ⟨n, env', h', hsteps, hQ⟩ := h env h₀ fs hP
  exact ⟨n, env', h', hsteps, hQ, hstable env h₀ env' h' hP hQ hR⟩

/-- The frame adapter at the spatial core's `HeapFrame` predicate, carrying an
excluded byte set through a contract. -/
theorem frame_spec_heapFrame {P Q : SPre} {s : SStmt}
    {h0 : Heap} {ex : AllocId → Nat → Prop}
    (h : SSpec P s Q)
    (hstable : ∀ env h env' h', P env h → Q env' h' →
      HeapFrame h0 h ex → HeapFrame h0 h' ex) :
    SSpec (fun env h => P env h ∧ HeapFrame h0 h ex) s
      (fun env' h' => Q env' h' ∧ HeapFrame h0 h' ex) :=
  frame_spec (R := fun h => HeapFrame h0 h ex) h hstable

#print axioms triple_of_spec
#print axioms ssteps_trans
#print axioms skip_spec
#print axioms seq_spec
#print axioms block_spec
#print axioms ptrStore_spec
#print axioms derefStore_spec
#print axioms consequence_spec
#print axioms consequence_triple
#print axioms ite_spec
#print axioms while_spec
#print axioms frame_spec
#print axioms frame_spec_heapFrame

end Zjson.Theory.Hoare
