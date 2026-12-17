/-
# Shape of the body-step-parameterized walk

`WalkRepair` abstracts the walk's string body step as `B`; `WalkCoverage`
produces the accepting-policy coverage invariant along each phase. This file
supplies the complementary structural fact every phase run enjoys regardless of
its result: the `Shape` induction of the parameterized six-phase machine, the
root consequences at `pinnedWalk`, and the two body steps the pinned arm can run.

The body sites are the only place `B` is consulted, so the induction is the
model's own (`ModelFull.valueAt_shape` and friends) with the plain body step
replaced by `stagedWalkBody`. The root consequences read the parse's `limit` or
`aborted` shape through `rootCheck`, which returns a non-`ok` parse unchanged.
-/
import Zjson.ReleaseFast.Public.WalkCoverage

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.JsonSurface.Writer (packedWord)
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin

/-! ## The two body steps -/

/-- The policy body step has the phase shape: its `ok` branch is the successful
push, its invalid branches are `step_refl`, and its abort branches are the
noncharacter refusal and the failed push. -/
theorem policyBodyFull_shape (base : PhaseInput) (quote close k : Nat)
    (s : PhaseState) : Shape base.n s (policyBodyFull base quote close k s) := by
  unfold policyBodyFull
  by_cases hc : close < base.n
  · rw [if_pos hc]
    cases hb : ModelFull.bodyVerdict s.doc quote close with
    | some x => exact Shape.of_invalid (step_refl s)
    | none =>
        by_cases hn : (policyScan s.doc quote close).nonchar = true
        · rw [if_pos hn]
          exact Shape.of_abort (step_refl s)
        · rw [if_neg hn]
          by_cases hp : (pushWord s (packedWord TAG_STRING quote (close + 1))).2 = true
          · rw [if_pos hp]
            exact Shape.of_ok (pushWord_step_true' hp)
          · rw [if_neg hp]
            exact Shape.of_abort (step_refl s)
  · rw [if_neg hc]
    exact Shape.of_invalid (step_refl s)

/-- The arm-selected staged body step has the phase shape, whichever step the
flags and the runtime gate pick. -/
theorem stagedWalkBody_shape (st : Staged) (cfg : WalkConfig) (base : PhaseInput)
    (quote close k : Nat) (s : PhaseState) :
    Shape base.n s (stagedWalkBody st cfg base quote close k s) := by
  unfold stagedWalkBody
  by_cases hg : (cfg.validateOnly && cfg.policy && st.anyHi) = true
  · rw [if_pos hg]
    exact policyBodyFull_shape base quote close k s
  · rw [if_neg hg]
    exact stringCore_shape base quote close k s

/-! ## Shape of the six-phase machine -/

mutual
theorem valueAtG_shape (st : Staged) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      Shape i.base.n s
        (valueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s)
  | 0, i, s => by
      simp only [valueAtG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s => by
      simp only [valueAtG]
      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]
            exact Shape.of_limit (Nat.not_le.mp h1) (step_refl s)
          · rw [if_neg h3]
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4]
              exact Shape.mono
                (objectLoopG_shape st f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k)
                (pushWord_step_true' h4)
            · rw [if_neg h4]
              exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h6]
              exact Shape.of_limit (Nat.not_le.mp h1) (step_refl s)
            · rw [if_neg h6]
              by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h7]
                exact Shape.mono
                  (arrayLoopG_shape st f { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k)
                  (pushWord_step_true' h7)
              · rw [if_neg h7]
                exact Shape.of_abort (step_refl s)
          · rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]
              exact stagedWalkBody_shape st (armConfig (dispatchArm st.nxp st.anyHi))
                i.base i.p (epAt i.base i.k) (i.k + 1) s
            · rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10]
                  exact scalarFull_shape i s
                · rw [if_neg h10]
                  exact Shape.of_abort (step_refl s)
              · rw [if_neg h9]
                exact Shape.of_invalid (step_refl s)

theorem objectLoopG_shape (st : Staged) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      Shape i.base.n s
        (objectLoopG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s k)
  | 0, i, s, k => by
      simp only [objectLoopG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [objectLoopG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            exact objectKeyG_shape st f i s (k + 1) (epAt i.base k)

theorem objectKeyG_shape (st : Staged) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      Shape i.base.n s
        (objectKeyG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s k quote)
  | 0, i, s, k, _ => by
      simp only [objectKeyG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k, quote => by
      simp only [objectKeyG]
      generalize hrb : stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))
        i.base quote (epAt i.base k) k s = rb
      generalize hcp : epAt i.base (k + 1) = cp
      have hshape : Shape i.base.n s rb := by
        rw [← hrb]
        exact stagedWalkBody_shape st (armConfig (dispatchArm st.nxp st.anyHi))
          i.base quote (epAt i.base k) k s
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : rb.res = .ok
        · rw [if_pos h2]
          have hstep : Step s rb.state := Shape.step_of_ok hshape h2
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · rw [if_pos h3]
            exact Shape.mono (Shape.of_invalid (step_refl rb.state)) hstep
          · rw [if_neg h3]
            by_cases h4 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true
            · rw [if_pos h4]
              have hstep2 : Step rb.state
                  (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 :=
                pushWord_step_true' h4
              generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
              rw [hs2] at hstep2
              generalize hvi : ({ base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) } : ValueInput) = vi
              generalize hrv : valueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
                f vi s2 = rv
              have hvshape : Shape i.base.n s2 rv := by
                rw [← hrv, ← hvi]
                exact valueAtG_shape st f { base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) } s2
              by_cases h5 : rv.res = .ok
              · rw [if_pos h5]
                have hstep3 : Step s2 rv.state := Shape.step_of_ok hvshape h5
                exact Shape.mono (objectAfterG_shape st f i rv.state rv.k)
                  (step_trans hstep (step_trans hstep2 hstep3))
              · rw [if_neg h5]
                exact Shape.mono hvshape (step_trans hstep hstep2)
            · rw [if_neg h4]
              exact Shape.mono (Shape.of_abort (step_refl rb.state)) hstep
        · rw [if_neg h2]
          exact hshape

theorem objectAfterG_shape (st : Staged) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      Shape i.base.n s
        (objectAfterG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s k)
  | 0, i, s, k => by
      simp only [objectAfterG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [objectAfterG]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5]
              have hstep : Step s (pushWord s (packedWord TAG_COMMA a (a + 1))).1 :=
                pushWord_step_true' h5
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              rw [hs2] at hstep
              generalize hpk : epAt i.base (k + 1) = pk
              by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
              · rw [if_pos h6]
                exact Shape.mono (Shape.of_invalid (step_refl s2)) hstep
              · rw [if_neg h6]
                exact Shape.mono
                  (objectKeyG_shape st f i s2 (k + 2) pk) hstep
            · rw [if_neg h5]
              exact Shape.of_abort (step_refl s)

theorem arrayLoopG_shape (st : Staged) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      Shape i.base.n s
        (arrayLoopG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s k)
  | 0, i, s, k => by
      simp only [arrayLoopG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [arrayLoopG]
      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          generalize hvi : ({ base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) } : ValueInput) = vi
          generalize hrv : valueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
            f vi s = rv
          have hvshape : Shape i.base.n s rv := by
            rw [← hrv, ← hvi]
            exact valueAtG_shape st f { base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) } s
          by_cases h4 : rv.res = .ok
          · rw [if_pos h4]
            exact Shape.mono (arrayAfterG_shape st f i rv.state rv.k)
              (Shape.step_of_ok hvshape h4)
          · rw [if_neg h4]
            exact hvshape

theorem arrayAfterG_shape (st : Staged) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      Shape i.base.n s
        (arrayAfterG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) f i s k)
  | 0, i, s, k => by
      simp only [arrayAfterG]
      exact Shape.of_invalid (step_refl s)
  | f + 1, i, s, k => by
      simp only [arrayAfterG]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact Shape.of_invalid (step_refl s)
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true
          · rw [if_pos h3]
            exact Shape.of_ok (pushWord_step_true' h3)
          · rw [if_neg h3]
            exact Shape.of_abort (step_refl s)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact Shape.of_invalid (step_refl s)
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5]
              have hstep : Step s (pushWord s (packedWord TAG_COMMA a (a + 1))).1 :=
                pushWord_step_true' h5
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              rw [hs2] at hstep
              generalize hvi : ({ base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) } : ValueInput) = vi
              generalize hrv : valueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
                f vi s2 = rv
              have hvshape : Shape i.base.n s2 rv := by
                rw [← hrv, ← hvi]
                exact valueAtG_shape st f { base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) } s2
              by_cases h6 : rv.res = .ok
              · rw [if_pos h6]
                have hstep2 : Step s2 rv.state := Shape.step_of_ok hvshape h6
                exact Shape.mono (arrayAfterG_shape st f i rv.state rv.k)
                  (step_trans hstep hstep2)
              · rw [if_neg h6]
                exact Shape.mono hvshape hstep
            · rw [if_neg h5]
              exact Shape.of_abort (step_refl s)
end

/-- The staged dispatch has the phase shape: its guarded branch is the value
dispatch and its else branch is `step_refl`. -/
theorem parseValueAtG_shape (st : Staged) :
    ∀ (i : ParseInput) (s : PhaseState),
      Shape i.base.n s
        (parseValueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))) i s) := by
  intro i s
  simp only [parseValueAtG]
  by_cases h : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · rw [if_pos h]
    exact valueAtG_shape st (machineFuel i.base)
      { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1, ip := epAt i.base (i.k + 1) } s
  · rw [if_neg h]
    exact Shape.of_invalid (step_refl s)

/-! ## Root consequences at `pinnedWalk` -/

/-- A limit outcome of the pinned root is the parse's limit, so its error is the
`depthExceeded` limit error the shape gives. -/
theorem pinnedWalk_limit_error {st : Staged} (h : (pinnedWalk st).res = .limit) :
    ∃ off, (pinnedWalk st).state.error = some ⟨.limit, .depthExceeded, off⟩ := by
  unfold pinnedWalk walkG at h ⊢
  generalize hparse : parseValueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
      { base := (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base, depth := 0, k := 0 } (stagedState st) = r at h ⊢
  have hshape : Shape (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n
      (stagedState st) r := by
    rw [← hparse]
    exact parseValueAtG_shape st _ _
  unfold rootCheck at h ⊢
  by_cases hok : r.res = .ok
  · rw [if_pos hok] at h
    by_cases ht : epAt (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base r.k <
        (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n
    · rw [if_pos ht] at h
      simp [invOut] at h
    · rw [if_neg ht] at h
      simp [okOut] at h
  · rw [if_neg hok] at h ⊢
    obtain ⟨off, -, he, -, -, -⟩ := Shape.facts_of_limit hshape h
    exact ⟨off, he⟩

/-- An aborted outcome of the pinned root is the parse's abort, so its refusal
is the noncharacter refusal the abort shape gives. -/
theorem pinnedWalk_abort_refusal {st : Staged} (h : (pinnedWalk st).res = .aborted) :
    ∃ off, (pinnedWalk st).state.refusal =
      some (⟨TAPE_REJECT_NONCHARACTER, off⟩ : Zjson.ParserProof.Core.Refusal) := by
  unfold pinnedWalk walkG at h ⊢
  generalize hparse : parseValueAtG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
      { base := (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base, depth := 0, k := 0 } (stagedState st) = r at h ⊢
  have hshape : Shape (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n
      (stagedState st) r := by
    rw [← hparse]
    exact parseValueAtG_shape st _ _
  unfold rootCheck at h ⊢
  by_cases hok : r.res = .ok
  · rw [if_pos hok] at h
    by_cases ht : epAt (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base r.k <
        (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n
    · rw [if_pos ht] at h
      simp [invOut] at h
    · rw [if_neg ht] at h
      simp [okOut] at h
  · rw [if_neg hok] at h ⊢
    obtain ⟨refuseOff, errOff, hab⟩ := Shape.facts_of_abort hshape h
    exact ⟨refuseOff, hab.2.1⟩

end Zjson.ReleaseFast.Public

#print axioms Zjson.ReleaseFast.Public.policyBodyFull_shape
#print axioms Zjson.ReleaseFast.Public.stagedWalkBody_shape
#print axioms Zjson.ReleaseFast.Public.valueAtG_shape
#print axioms Zjson.ReleaseFast.Public.objectLoopG_shape
#print axioms Zjson.ReleaseFast.Public.objectKeyG_shape
#print axioms Zjson.ReleaseFast.Public.objectAfterG_shape
#print axioms Zjson.ReleaseFast.Public.arrayLoopG_shape
#print axioms Zjson.ReleaseFast.Public.arrayAfterG_shape
#print axioms Zjson.ReleaseFast.Public.parseValueAtG_shape
#print axioms Zjson.ReleaseFast.Public.pinnedWalk_limit_error
#print axioms Zjson.ReleaseFast.Public.pinnedWalk_abort_refusal
