/-
# The repaired walk is the model walk on an accepting staged input

`pinnedWalk` runs the arm-selected body step at the two string-body sites of the
model walk. `ModelAccepts` says the model walk accepts the staged input and that
no read entry's policy body step refuses. Under those two facts and the staged
geometry, the arm-selected body step is the plain model body step at every body
site the walk actually reaches, so the repaired walk is the model walk
(`pinnedWalk_eq_stagedWalk_of_modelAccepts`) and accepts
(`ModelAccepts_pinned_ok`).

The comparison is a simulation of the six mutually recursive phases: at every
branch the two walks take the same decision and push the same word, and at the
two string-body sites the body step is rewritten to the plain step. The
simulation is carried jointly with the outside-carries invariant the walk needs
to know its string-body sites are guarded, and with the document preservation
each phase leaves behind.
-/
import Zjson.ReleaseFast.Public.WalkCoverage
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Body.Policy
import Zjson.ReleaseFast.Policy.Refusal
import Zjson.ReleaseFast.Body.ScanBranch

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.JsonSurface.Writer (packedWord)
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Boundary

/-- The body step the pinned walk runs: the arm-selected staged body step at the
dispatch's configuration. -/
abbrev stagedBody (st : Staged) : BodyStep :=
  stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi))

/-! ## The arm selections -/

/-- The policy arm's configuration is `stagedCfgPol`. -/
theorem armConfig_dispatch_true (nxp : Nat) :
    armConfig (dispatchArm nxp true) = stagedCfgPol := by
  simp [dispatchArm, armConfig]

/-- On the policy arm the staged body step is the policy body step. -/
theorem stagedBody_eq_policy {st : Staged} (hany : st.anyHi = true)
    (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    stagedBody st base quote close k s = policyBodyFull base quote close k s := by
  have hcond : (stagedCfgPol.validateOnly && stagedCfgPol.policy && true) = true := by
    decide
  simp only [stagedBody, stagedWalkBody, hany, armConfig_dispatch_true]
  rw [if_pos hcond]

/-- On the skipping arms the staged body step is the plain model body step. -/
theorem stagedBody_eq_core {st : Staged} (hany : st.anyHi = false)
    (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    stagedBody st base quote close k s = stringCoreFull base quote close k s := by
  simp only [stagedBody, stagedWalkBody, hany]
  simp

/-! ## On a guarded entry a non-refusing policy body is the plain body -/

/-- An accepting plain body step reports a closing position inside the document
and a valid body verdict. -/
private theorem stringCoreFull_ok_facts {base : PhaseInput} {quote close k : Nat}
    {s : PhaseState} (hok : (stringCoreFull base quote close k s).res = .ok) :
    close < base.n ∧ ModelFull.bodyVerdict s.doc quote close = none := by
  unfold stringCoreFull at hok
  by_cases hc : close < base.n
  · rw [if_pos hc] at hok
    cases hb : ModelFull.bodyVerdict s.doc quote close with
    | some x =>
        rw [hb] at hok
        simp [invOut] at hok
    | none => exact ⟨hc, rfl⟩
  · rw [if_neg hc] at hok
    simp [invOut] at hok

/-- The policy body step, at a guarded entry whose body the plain step accepts
and whose policy scan is clean, is the plain body step. -/
theorem stagedBody_eq_plain_of_guarded_not_refuses {st : Staged}
    (hbranch : StagedBodySpanBranch st) {quote close k : Nat} {s : PhaseState}
    {j : Nat}
    (hsd : s.doc = st.doc) (hq : quote = StagedBodyQuote st j)
    (hc : close = StagedBodyClose st j) (hg : StagedGuarded st j)
    (hnr : ¬ StagedBodyStepRefuses st j)
    (hok : (stringCoreFull (stagedBase st) (StagedBodyQuote st j)
      (StagedBodyClose st j) k s).res = .ok) :
    stagedBody st (stagedBase st) (StagedBodyQuote st j) (StagedBodyClose st j) k s =
      stringCoreFull (stagedBase st) (StagedBodyQuote st j) (StagedBodyClose st j) k s := by
  have hfacts := stringCoreFull_ok_facts hok
  have hcl : StagedBodyClose st j < st.n := hfacts.1
  have hbd : ModelFull.bodyVerdict st.doc (StagedBodyQuote st j) (StagedBodyClose st j) = none := by
    have h := hfacts.2
    rwa [hsd] at h
  have hnc : (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = false := by
    by_cases htrue :
        (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = true
    · exfalso
      have hraw : RawSpanOk st.doc st.n (StagedBodyQuote st j) (StagedBodyClose st j) := by
        rcases hbranch j hg.1 hg.2.1 hg.2.2 with h | ⟨hclose, -⟩
        · exact h
        · exact absurd (hclose ▸ hcl) (Nat.lt_irrefl st.n)
      refine hnr ⟨hbd, ?_⟩
      generalize hscanEq :
        policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j) = sc
      cases sc with
      | mk nf sf ncv sv =>
          have hnf : nf = true := by
            rw [hscanEq] at htrue
            exact htrue
          subst hnf
          refine ⟨ncv, sf, sv, rfl, ?_, ?_, ?_, ?_⟩
          · exact policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st) hraw hbd hscanEq
          · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st) hraw hbd hscanEq]
            simp [abortOut]
          · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st) hraw hbd hscanEq]
            simp [abortOut]
          · exact policy_noncharacter_refuses hraw (by simpa [policyScan] using htrue)
    · cases hb : (policyScan st.doc (StagedBodyQuote st j)
          (StagedBodyClose st j)).nonchar with
      | false => rfl
      | true => exact absurd hb htrue
  by_cases hany : st.anyHi = true
  · rw [stagedBody_eq_policy hany]
    exact policyBodyFull_eq_stringCoreFull_of_nonchar_false (base := stagedBase st) (s := s) (by
      rw [hsd]
      exact hnc)
  · have hfalse : st.anyHi = false := by
      cases h : st.anyHi with
      | false => rfl
      | true => exact absurd h hany
    rw [stagedBody_eq_core hfalse]

/-! ## The phase simulation relation -/

/-- The facts the walk comparison reads from a phase: it leaves the document
alone; on an accepting model phase it is the model phase's result; and on an
accepting policy phase its cursor is outside a string. -/
structure PhaseEq (st : Staged) (s : PhaseState) (rp r0 : FullOut) : Prop where
  doc : rp.res = .ok → rp.state.doc = s.doc
  eq : r0.res = .ok → rp = r0
  outside : rp.res = .ok → StagedOutside st rp.k

/-- Two non-accepting results are related. -/
private theorem phaseEq_notOk {st : Staged} {s : PhaseState} {rp r0 : FullOut}
    (hrp : rp.res ≠ .ok) (hr0 : r0.res ≠ .ok) : PhaseEq st s rp r0 :=
  ⟨fun h => absurd h hrp, fun h => absurd h hr0, fun h => absurd h hrp⟩

/-! ## The phases leave the document alone -/

mutual
/-- The body-step-parameterized value phase leaves the document alone. -/
theorem valueAtG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      (valueAtG B f i s).state.doc = s.doc
  | 0, i, s => by simp [valueAtG, invOut]
  | f + 1, i, s => by
      simp only [valueAtG]
      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]; simp [limOut]
          · rw [if_neg h3]
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4]
              exact (objectLoopG_doc B hB f _ _ i.k).trans (pushWord_fst_doc s _)
            · rw [if_neg h4]; simp [abortOut]
        · rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]
            by_cases h3 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h3]; simp [limOut]
            · rw [if_neg h3]
              by_cases h4 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h4]
                exact (arrayLoopG_doc B hB f _ _ i.k).trans (pushWord_fst_doc s _)
              · rw [if_neg h4]; simp [abortOut]
          · rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]
              exact hB i.base i.p (epAt i.base i.k) (i.k + 1) s
            · rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10]; exact scalarFull_doc i s
                · rw [if_neg h10]; simp [abortOut]
              · rw [if_neg h9]; simp [invOut]

/-- The body-step-parameterized object loop leaves the document alone. -/
theorem objectLoopG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      (objectLoopG B f i s k).state.doc = s.doc
  | 0, i, s, k => by simp [objectLoopG, invOut]
  | f + 1, i, s, k => by
      simp only [objectLoopG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; exact pushWord_fst_doc s _
          · rw [if_neg h3]; simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]; simp [invOut]
          · rw [if_neg h4]
            exact objectKeyG_doc B hB f i s (k + 1) (epAt i.base k)

/-- The body-step-parameterized object key phase leaves the document alone. -/
theorem objectKeyG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      (objectKeyG B f i s k quote).state.doc = s.doc
  | 0, i, s, k, quote => by simp [objectKeyG, invOut]
  | f + 1, i, s, k, quote => by
      simp only [objectKeyG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : (B i.base quote (epAt i.base k) k s).res = .ok
        · rw [if_pos h2]
          by_cases h3 : i.base.n ≤ epAt i.base (k + 1) ∨
              s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x3A
          · rw [if_pos h3]
            simpa [invOut] using hB i.base quote (epAt i.base k) k s
          · rw [if_neg h3]
            by_cases h4 : (pushWord (B i.base quote (epAt i.base k) k s).state
                (packedWord TAG_COLON (epAt i.base (k + 1))
                  (epAt i.base (k + 1) + 1))).2 = true
            · rw [if_pos h4]
              by_cases h5 : (valueAtG B f
                  { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                    k := k + 3, ip := epAt i.base (k + 3) }
                  (pushWord (B i.base quote (epAt i.base k) k s).state
                    (packedWord TAG_COLON (epAt i.base (k + 1))
                      (epAt i.base (k + 1) + 1))).1).res = .ok
              · rw [if_pos h5]
                exact (objectAfterG_doc B hB f i _ _).trans
                  ((valueAtG_doc B hB f _ _).trans
                    ((pushWord_fst_doc _ _).trans (hB _ _ _ _ _)))
              · rw [if_neg h5]
                exact (valueAtG_doc B hB f _ _).trans
                  ((pushWord_fst_doc _ _).trans (hB _ _ _ _ _))
            · rw [if_neg h4]
              simpa [abortOut] using hB i.base quote (epAt i.base k) k s
        · rw [if_neg h2]
          exact hB i.base quote (epAt i.base k) k s

/-- The body-step-parameterized object after-value leaves the document alone. -/
theorem objectAfterG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      (objectAfterG B f i s k).state.doc = s.doc
  | 0, i, s, k => by simp [objectAfterG, invOut]
  | f + 1, i, s, k => by
      simp only [objectAfterG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; exact pushWord_fst_doc s _
          · rw [if_neg h3]; simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]; simp [invOut]
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]
              by_cases h6 : i.base.n ≤ epAt i.base (k + 1) ∨
                  s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x22
              · rw [if_pos h6]
                simpa [invOut] using pushWord_fst_doc s _
              · rw [if_neg h6]
                exact (objectKeyG_doc B hB f i _ (k + 2) (epAt i.base (k + 1))).trans
                  (pushWord_fst_doc s _)
            · rw [if_neg h5]; simp [abortOut]

/-- The body-step-parameterized array loop leaves the document alone. -/
theorem arrayLoopG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      (arrayLoopG B f i s k).state.doc = s.doc
  | 0, i, s, k => by simp [arrayLoopG, invOut]
  | f + 1, i, s, k => by
      simp only [arrayLoopG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; exact pushWord_fst_doc s _
          · rw [if_neg h3]; simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : (valueAtG B f
              { base := i.base, p := epAt i.base k, depth := i.depth,
                k := k + 1, ip := epAt i.base (k + 1) } s).res = .ok
          · rw [if_pos h4]
            exact (arrayAfterG_doc B hB f i _ _).trans
              (valueAtG_doc B hB f _ _)
          · rw [if_neg h4]
            exact valueAtG_doc B hB f _ _

/-- The body-step-parameterized array after-value leaves the document alone. -/
theorem arrayAfterG_doc (B : BodyStep)
    (hB : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      (arrayAfterG B f i s k).state.doc = s.doc
  | 0, i, s, k => by simp [arrayAfterG, invOut]
  | f + 1, i, s, k => by
      simp only [arrayAfterG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; exact pushWord_fst_doc s _
          · rw [if_neg h3]; simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]; simp [invOut]
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]
              by_cases h6 : (valueAtG B f
                  { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                    k := k + 2, ip := epAt i.base (k + 2) }
                  (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                    (epAt i.base k + 1))).1).res = .ok
              · rw [if_pos h6]
                exact (arrayAfterG_doc B hB f i _ _).trans
                  ((valueAtG_doc B hB f _ _).trans (pushWord_fst_doc s _))
              · rw [if_neg h6]
                exact (valueAtG_doc B hB f _ _).trans (pushWord_fst_doc s _)
            · rw [if_neg h5]; simp [abortOut]
end


/-! ## Acceptance and document facts of the staged body step -/

/-- The staged body step leaves the document alone. -/
private theorem stagedBody_doc (st : Staged) (base : PhaseInput) (quote close k : Nat)
    (s : PhaseState) : (stagedBody st base quote close k s).state.doc = s.doc :=
  stagedWalkBody_doc st (armConfig (dispatchArm st.nxp st.anyHi)) base quote close k s

/-- The staged body step returns its entry cursor. -/
private theorem stagedBody_k (st : Staged) (base : PhaseInput) (quote close k : Nat)
    (s : PhaseState) : (stagedBody st base quote close k s).k = k :=
  stagedWalkBody_k st (armConfig (dispatchArm st.nxp st.anyHi)) base quote close k s

/-- An accepting staged body step ends strictly inside the document. -/
private theorem stagedBody_ok_close_lt {st : Staged} {base : PhaseInput} {quote close k : Nat}
    {s : PhaseState} (hok : (stagedBody st base quote close k s).res = .ok) :
    close < base.n := by
  by_cases hany : st.anyHi = true
  · rw [stagedBody_eq_policy hany] at hok
    unfold policyBodyFull at hok
    by_cases hc : close < base.n
    · exact hc
    · simp only [if_neg hc] at hok
      simp [invOut] at hok
  · have hfalse : st.anyHi = false := by
      cases h : st.anyHi with
      | false => rfl
      | true => exact absurd h hany
    rw [stagedBody_eq_core hfalse] at hok
    exact (stringCoreFull_ok_facts hok).1

/-- An accepting staged body step's plain body step accepts. -/
private theorem stagedBody_ok_imp {st : Staged} {base : PhaseInput} {quote close k : Nat}
    {s : PhaseState} (hok : (stagedBody st base quote close k s).res = .ok) :
    (stringCoreFull base quote close k s).res = .ok := by
  by_cases hany : st.anyHi = true
  · rw [stagedBody_eq_policy hany] at hok
    have hnc := policyBodyFull_nonchar_false_of_ok hok
    rw [policyBodyFull_eq_stringCoreFull_of_nonchar_false hnc] at hok
    exact hok
  · have hfalse : st.anyHi = false := by
      cases h : st.anyHi with
      | false => rfl
      | true => exact absurd h hany
    rw [stagedBody_eq_core hfalse] at hok
    exact hok

/-- A real quote position below the document end sits at an entry index whose
predecessor is inside the staged entry array. -/
private theorem stagedEntry_index_of_real {st : Staged} {k : Nat}
    (h : ModelFull.epAt (stagedBase st) k < st.n) : k - 1 < st.ep.length := by
  by_cases hk : k - 1 < st.ep.length
  · exact hk
  · exfalso
    have hge : st.ep.length ≤ k := by omega
    have hq : ModelFull.epAt (stagedBase st) k = st.n := by
      rw [show ModelFull.epAt (stagedBase st) k =
        (if k < st.ep.length then st.ep.getD k 0 else st.n) from rfl]
      rw [ite_eq_right (by omega : ¬ k < st.ep.length)]
    rw [hq] at h
    exact Nat.lt_irrefl st.n h

/-! ## Arithmetic on entry cursors -/

private theorem nat_add_one_sub_one (k : Nat) : k + 1 - 1 = k := by omega

private theorem nat_add_two_sub_one (k : Nat) : k + 2 - 1 = k + 1 := by omega

private theorem nat_add_three_sub_one (k : Nat) : k + 3 - 1 = k + 2 := by omega

/-! ## The joint phase simulation -/

/-- The comparison of a phase with the model phase: the three `PhaseEq` facts
and acceptance preservation (the policy phase accepts only where the model phase
accepts). -/
private structure PhaseSim (st : Staged) (s : PhaseState) (rp r0 : FullOut) : Prop where
  eqv : PhaseEq st s rp r0
  okImp : rp.res = .ok → r0.res = .ok

/-- Two phases returning the same result are related. -/
private theorem phaseSim_self {st : Staged} {s : PhaseState} {r : FullOut}
    (hdoc : r.state.doc = s.doc) (hout : r.res = .ok → StagedOutside st r.k) :
    PhaseSim st s r r :=
  ⟨⟨fun _ => hdoc, fun _ => rfl, hout⟩, fun h => h⟩

/-- Neither side accepts: the phase relation is vacuous. -/
private theorem phaseSim_notOk {st : Staged} {s : PhaseState} {rp r0 : FullOut}
    (hrp : rp.res ≠ .ok) (hr0 : r0.res ≠ .ok) :
    PhaseSim st s rp r0 :=
  ⟨phaseEq_notOk hrp hr0, fun h => absurd h hrp⟩

/-- A phase relation at a state whose document agrees with the parent's. -/
private theorem phaseSim_congr {st : Staged} {s s' : PhaseState} {rp r0 : FullOut}
    (h : PhaseSim st s' rp r0) (hs : s'.doc = s.doc) : PhaseSim st s rp r0 :=
  ⟨⟨fun hk => (h.eqv.doc hk).trans hs, h.eqv.eq, h.eqv.outside⟩, h.okImp⟩

mutual

/-- The value phase: the policy walk accepts only where the model walk accepts
and then agrees with it. -/
private theorem valueAtG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      i.base = stagedBase st → s.doc = st.doc → 1 ≤ i.k →
      i.p = StagedBodyQuote st (i.k - 1) → StagedOutside st (i.k - 1) →
      PhaseSim st s (valueAtG (stagedBody st) f i s) (valueAtFull f i s)
  | 0, i, s, hbase, hdoc, hk, hlink, hout =>
      phaseSim_notOk (by simp [valueAtG, invOut]) (by simp [valueAtFull, invOut])
  | f + 1, i, s, hbase, hdoc, hk, hlink, hout => by
      simp only [valueAtG, valueAtFull]
      by_cases h1 : i.base.n ≤ i.p
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = s.doc.getD i.p 0 := by
          rw [hlink, hdoc]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · simp only [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · simp only [if_pos h3]
            exact phaseSim_notOk (by simp [limOut]) (by simp [limOut])
          · simp only [if_neg h3]
            have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
              rw [hq, h2]; decide
            have houtK : StagedOutside st i.k := by
              have h' := outside_succ_of_outside_nonquote hwf hout hnq
              rwa [show i.k - 1 + 1 = i.k from by omega] at h'
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · simp only [if_pos h4]
              exact phaseSim_congr (s' := (pushWord s
                (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1)
                (objectLoopG_sim_aux st hwf hbranch hnr f
                  { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
                  hbase (by rw [pushWord_fst_doc, hdoc]) houtK)
                (pushWord_fst_doc s _)
            · simp only [if_neg h4]
              exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
        · simp only [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · simp only [if_pos h5]
            by_cases h3 : i.depth ≥ i.base.depthLimit
            · simp only [if_pos h3]
              exact phaseSim_notOk (by simp [limOut]) (by simp [limOut])
            · simp only [if_neg h3]
              have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
                rw [hq, h5]; decide
              have houtK : StagedOutside st i.k := by
                have h' := outside_succ_of_outside_nonquote hwf hout hnq
                rwa [show i.k - 1 + 1 = i.k from by omega] at h'
              by_cases h4 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · simp only [if_pos h4]
                exact phaseSim_congr (s' := (pushWord s
                  (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1)
                  (arrayLoopG_sim_aux st hwf hbranch hnr f
                    { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
                    hbase (by rw [pushWord_fst_doc, hdoc]) houtK)
                  (pushWord_fst_doc s _)
              · simp only [if_neg h4]
                exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
          · simp only [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · simp only [if_pos h8]
              have hcl : epAt i.base i.k = StagedBodyClose st (i.k - 1) := by
                unfold StagedBodyClose
                rw [hbase]
                congr 1
                omega
              have hquoteb : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = 0x22 := by
                rw [hq, h8]
              by_cases hok : (stringCoreFull i.base i.p (epAt i.base i.k) (i.k + 1) s).res = .ok
              · have hfacts := stringCoreFull_ok_facts hok
                have hreal : StagedBodyQuote st i.k < st.n := by
                  have hlt := hfacts.1
                  rw [hbase] at hlt
                  simpa [StagedBodyQuote, stagedBase] using hlt
                have hidx : i.k - 1 < st.ep.length := stagedEntry_index_of_real hreal
                have hg : StagedGuarded st (i.k - 1) := ⟨hidx, hout, hquoteb⟩
                have hokCanon : (stringCoreFull (stagedBase st) (StagedBodyQuote st (i.k - 1))
                    (StagedBodyClose st (i.k - 1)) (i.k + 1) s).res = .ok := by
                  rw [← hcl, ← hlink, ← hbase]
                  exact hok
                have hbody : stagedBody st i.base i.p (epAt i.base i.k) (i.k + 1) s =
                    stringCoreFull i.base i.p (epAt i.base i.k) (i.k + 1) s := by
                  rw [hcl, hlink, hbase]
                  exact stagedBody_eq_plain_of_guarded_not_refuses hbranch hdoc hlink hcl hg
                    (hnr _ hg) hokCanon
                refine ⟨⟨fun _ => stagedBody_doc st _ _ _ _ _, ?_, ?_⟩, ?_⟩
                · intro _
                  exact hbody
                · intro h
                  have hkres := stagedBody_k st i.base i.p (epAt i.base i.k) (i.k + 1) s
                  rw [hkres]
                  have hinsK := succ_inside_of_guarded hwf hg
                  have hinsj : (alignCarry (docU8 st.doc st.n)
                      (StagedBodyQuote st i.k)).inside = true := by
                    rwa [show i.k - 1 + 1 = i.k from by omega] at hinsK
                  exact outside_succ_of_inside hwf hreal hinsj
                    (quote_of_inside_real hwf hreal hinsj)
                · intro h
                  exact stagedBody_ok_imp h
              · have hres : (stagedBody st i.base i.p (epAt i.base i.k) (i.k + 1) s).res ≠ .ok :=
                  fun h => hok (stagedBody_ok_imp h)
                exact ⟨⟨fun _ => stagedBody_doc st _ _ _ _ _, fun h => absurd h hok,
                  fun h => absurd h hres⟩, fun h => absurd h hres⟩
            · simp only [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · simp only [if_pos h9]
                have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
                  rw [hq]
                  exact scalarStart_ne_quote h9
                have houtK : StagedOutside st i.k := by
                  have h' := outside_succ_of_outside_nonquote hwf hout hnq
                  rwa [show i.k - 1 + 1 = i.k from by omega] at h'
                by_cases h10 : s.count < s.capacity
                · simp only [if_pos h10]
                  exact phaseSim_self (scalarFull_doc i s)
                    (fun _ => by rw [scalarFull_k i s]; exact houtK)
                · simp only [if_neg h10]
                  exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
              · simp only [if_neg h9]
                exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])

/-- The object loop: the policy walk accepts only where the model walk accepts
and then agrees with it. -/
private theorem objectLoopG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseSim st s (objectLoopG (stagedBody st) f i s k) (objectLoopFull f i s k)
  | 0, i, s, k, hbase, hdoc, hout =>
      phaseSim_notOk (by simp [objectLoopG, invOut]) (by simp [objectLoopFull, invOut])
  | f + 1, i, s, k, hbase, hdoc, hout => by
      simp only [objectLoopG, objectLoopFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hq : ModelFull.epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · simp only [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · simp only [if_pos h3]
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x7D := by
                rw [← hdoc, ← hq]; exact h2
              rw [h]; decide
            exact phaseSim_self (pushWord_fst_doc s _)
              (fun _ => outside_succ_of_outside_nonquote hwf hout hnq)
          · simp only [if_neg h3]
            exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · simp only [if_pos h4]
            exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
          · simp only [if_neg h4]
            have hbyte : st.doc.getD (epAt i.base k) 0 = 0x22 := by
              rw [← hdoc]
              by_cases hb : s.doc.getD (epAt i.base k) 0 = 0x22
              · exact hb
              · exact absurd hb h4
            exact objectKeyG_sim_aux st hwf hbranch hnr f i s (k + 1) (epAt i.base k)
              (by exact Nat.le_add_left 1 k) hbase hdoc
              (by rw [hbase, nat_add_one_sub_one k]; rfl)
              hbyte hout

/-- One object member: the policy walk accepts only where the model walk accepts
and then agrees with it. -/
private theorem objectKeyG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      1 ≤ k → i.base = stagedBase st → s.doc = st.doc →
      quote = StagedBodyQuote st (k - 1) →
      st.doc.getD quote 0 = 0x22 → StagedOutside st (k - 1) →
      PhaseSim st s (objectKeyG (stagedBody st) f i s k quote) (objectKeyFull f i s k quote)
  | 0, i, s, k, quote, hk, hbase, hdoc, hlink, hbyte, hout =>
      phaseSim_notOk (by simp [objectKeyG, invOut]) (by simp [objectKeyFull, invOut])
  | f + 1, i, s, k, quote, hk, hbase, hdoc, hlink, hbyte, hout => by
      simp only [objectKeyG, objectKeyFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hcl : epAt i.base k = StagedBodyClose st (k - 1) := by
          unfold StagedBodyClose
          rw [hbase]
          congr 1
          omega
        have hquoteb : st.doc.getD (StagedBodyQuote st (k - 1)) 0 = 0x22 := by
          rw [← hlink]
          exact hbyte
        by_cases h2 : (stringCoreFull i.base quote (epAt i.base k) k s).res = .ok
        · have hfacts := stringCoreFull_ok_facts h2
          have hreal : StagedBodyQuote st k < st.n := by
            have hlt := hfacts.1
            rw [hbase] at hlt
            simpa [StagedBodyQuote, stagedBase] using hlt
          have hidx : k - 1 < st.ep.length := stagedEntry_index_of_real hreal
          have hg : StagedGuarded st (k - 1) := ⟨hidx, hout, hquoteb⟩
          have hokCanon : (stringCoreFull (stagedBase st) (StagedBodyQuote st (k - 1))
              (StagedBodyClose st (k - 1)) k s).res = .ok := by
            rw [← hcl, ← hlink, ← hbase]
            exact h2
          have hbody : stagedBody st i.base quote (epAt i.base k) k s =
              stringCoreFull i.base quote (epAt i.base k) k s := by
            rw [hcl, hlink, hbase]
            exact stagedBody_eq_plain_of_guarded_not_refuses hbranch hdoc hlink hcl hg
              (hnr _ hg) hokCanon
          rw [hbody]
          simp only [if_pos h2]
          by_cases h3 : i.base.n ≤ epAt i.base (k + 1) ∨
              s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x3A
          · simp only [if_pos h3]
            exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
          · simp only [if_neg h3]
            -- the closing quote and its successor
            have hinsK := succ_inside_of_guarded hwf hg
            have hinsj : (alignCarry (docU8 st.doc st.n)
                (StagedBodyQuote st k)).inside = true := by
              rwa [show k - 1 + 1 = k from by omega] at hinsK
            have hquotej := quote_of_inside_real hwf hreal hinsj
            have houtK1 : StagedOutside st (k + 1) :=
              outside_succ_of_inside hwf hreal hinsj hquotej
            have hcol : st.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x3A := by
              have hs : s.doc.getD (epAt i.base (k + 1)) 0 = 0x3A := by
                by_cases hb : s.doc.getD (epAt i.base (k + 1)) 0 = 0x3A
                · exact hb
                · exact absurd (Or.inr hb) h3
              unfold StagedBodyQuote
              rw [← hdoc, ← hbase]
              exact hs
            have hnq1 : st.doc.getD (StagedBodyQuote st (k + 1)) 0 ≠ 0x22 := by
              rw [hcol]; decide
            have houtK2 : StagedOutside st (k + 2) := by
              have h' := outside_succ_of_outside_nonquote hwf houtK1 hnq1
              rwa [show k + 1 + 1 = k + 2 from rfl] at h'
            by_cases h4 : (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                (packedWord TAG_COLON (epAt i.base (k + 1))
                  (epAt i.base (k + 1) + 1))).2 = true
            · simp only [if_pos h4]
              have hs2 : (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                  (packedWord TAG_COLON (epAt i.base (k + 1))
                    (epAt i.base (k + 1) + 1))).1.doc = st.doc := by
                rw [pushWord_fst_doc, stringCoreFull_doc]
                exact hdoc
              have hchild := valueAtG_sim_aux st hwf hbranch hnr f
                { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                  k := k + 3, ip := epAt i.base (k + 3) }
                (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                  (packedWord TAG_COLON (epAt i.base (k + 1))
                    (epAt i.base (k + 1) + 1))).1
                hbase hs2 (by exact Nat.le_add_left 1 (k + 2))
                (by rw [hbase, nat_add_three_sub_one k]; rfl)
                (by simpa using houtK2)
              by_cases h5 : (valueAtFull f
                  { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                    k := k + 3, ip := epAt i.base (k + 3) }
                  (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                    (packedWord TAG_COLON (epAt i.base (k + 1))
                      (epAt i.base (k + 1) + 1))).1).res = .ok
              · have hgok : (valueAtG (stagedBody st) f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1).res = .ok := by
                  rw [hchild.eqv.eq h5]
                  exact h5
                rw [hchild.eqv.eq h5]
                simp only [if_pos h5]
                have houtA : StagedOutside st (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1).k := by
                  rw [← hchild.eqv.eq h5]
                  exact hchild.eqv.outside hgok
                have hdocA : (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1).state.doc = st.doc := by
                  rw [← hchild.eqv.eq h5]
                  exact (hchild.eqv.doc hgok).trans hs2
                exact phaseSim_congr (s' := (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1).state)
                  (objectAfterG_sim_aux st hwf hbranch hnr f i _ _ hbase hdocA houtA)
                  (hdocA.trans hdoc.symm)
              · have hg5 : (valueAtG (stagedBody st) f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1).res ≠ .ok :=
                  fun h => h5 (hchild.okImp h)
                simp only [if_neg hg5, if_neg h5]
                exact ⟨⟨fun _ => (valueAtG_doc (stagedBody st)
                    (fun base quote close k s => stagedBody_doc st base quote close k s) f _ _).trans
                    (hs2.trans hdoc.symm),
                  fun h => absurd h h5, hchild.eqv.outside⟩, fun h => absurd h hg5⟩
            · simp only [if_neg h4]
              exact phaseSim_self (by
                  simpa [abortOut] using
                    stringCoreFull_doc i.base quote (epAt i.base k) k s)
                (fun h => absurd h (by simp [abortOut]))
        · have hres : (stagedBody st i.base quote (epAt i.base k) k s).res ≠ .ok :=
            fun h => h2 (stagedBody_ok_imp h)
          simp only [if_neg hres, if_neg h2]
          exact ⟨⟨fun _ => stagedBody_doc st i.base quote (epAt i.base k) k s,
            fun h => absurd h h2, fun h => absurd h hres⟩, fun h => absurd h hres⟩

/-- The object frame's after-value: the policy walk accepts only where the model
walk accepts and then agrees with it. -/
private theorem objectAfterG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseSim st s (objectAfterG (stagedBody st) f i s k) (objectAfterFull f i s k)
  | 0, i, s, k, hbase, hdoc, hout =>
      phaseSim_notOk (by simp [objectAfterG, invOut]) (by simp [objectAfterFull, invOut])
  | f + 1, i, s, k, hbase, hdoc, hout => by
      simp only [objectAfterG, objectAfterFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hq : ModelFull.epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · simp only [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · simp only [if_pos h3]
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x7D := by
                rw [← hdoc, ← hq]; exact h2
              rw [h]; decide
            exact phaseSim_self (pushWord_fst_doc s _)
              (fun _ => outside_succ_of_outside_nonquote hwf hout hnq)
          · simp only [if_neg h3]
            exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · simp only [if_pos h4]
            exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
          · simp only [if_neg h4]
            have hcomma : st.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
              have h : s.doc.getD (epAt i.base k) 0 = 0x2C := by
                by_cases hb : s.doc.getD (epAt i.base k) 0 = 0x2C
                · exact hb
                · exact absurd hb h4
              rw [← hdoc, ← hq]
              exact h
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              rw [hcomma]; decide
            have houtK1 : StagedOutside st (k + 1) :=
              outside_succ_of_outside_nonquote hwf hout hnq
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · simp only [if_pos h5]
              have hs2 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1.doc = s.doc := pushWord_fst_doc s _
              by_cases h6 : i.base.n ≤ epAt i.base (k + 1) ∨
                  s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x22
              · simp only [if_pos h6]
                exact phaseSim_self (by simpa [invOut] using hs2)
                  (fun h => absurd h (by simp [invOut]))
              · simp only [if_neg h6]
                have hbyte : st.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x22 := by
                  have hs : s.doc.getD (epAt i.base (k + 1)) 0 = 0x22 := by
                    by_cases hb : s.doc.getD (epAt i.base (k + 1)) 0 = 0x22
                    · exact hb
                    · exact absurd (Or.inr hb) h6
                  unfold StagedBodyQuote
                  rw [← hdoc, ← hbase]
                  exact hs
                exact phaseSim_congr (s' := (pushWord s
                  (packedWord TAG_COMMA (epAt i.base k) (epAt i.base k + 1))).1)
                  (objectKeyG_sim_aux st hwf hbranch hnr f i _ (k + 2)
                    (epAt i.base (k + 1)) (by exact Nat.le_add_left 1 (k + 1))
                    hbase (hs2.trans hdoc)
                    (by rw [hbase, nat_add_two_sub_one k]; rfl)
                    (by rw [hbase]; exact hbyte) (by simpa using houtK1)) hs2
            · simp only [if_neg h5]
              exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])

/-- The array loop: the policy walk accepts only where the model walk accepts
and then agrees with it. -/
private theorem arrayLoopG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseSim st s (arrayLoopG (stagedBody st) f i s k) (arrayLoopFull f i s k)
  | 0, i, s, k, hbase, hdoc, hout =>
      phaseSim_notOk (by simp [arrayLoopG, invOut]) (by simp [arrayLoopFull, invOut])
  | f + 1, i, s, k, hbase, hdoc, hout => by
      simp only [arrayLoopG, arrayLoopFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hq : ModelFull.epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · simp only [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · simp only [if_pos h3]
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x5D := by
                rw [← hdoc, ← hq]; exact h2
              rw [h]; decide
            exact phaseSim_self (pushWord_fst_doc s _)
              (fun _ => outside_succ_of_outside_nonquote hwf hout hnq)
          · simp only [if_neg h3]
            exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
        · simp only [if_neg h2]
          have hchild := valueAtG_sim_aux st hwf hbranch hnr f
            { base := i.base, p := epAt i.base k, depth := i.depth,
              k := k + 1, ip := epAt i.base (k + 1) } s
            hbase hdoc (by exact Nat.le_add_left 1 k)
            (by rw [hbase, nat_add_one_sub_one k]; rfl)
            hout
          by_cases h4 : (valueAtFull f
              { base := i.base, p := epAt i.base k, depth := i.depth,
                k := k + 1, ip := epAt i.base (k + 1) } s).res = .ok
          · have hg4 : (valueAtG (stagedBody st) f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s).res = .ok := by
              rw [hchild.eqv.eq h4]
              exact h4
            rw [hchild.eqv.eq h4]
            simp only [if_pos h4]
            have houtA : StagedOutside st (valueAtFull f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s).k := by
              rw [← hchild.eqv.eq h4]
              exact hchild.eqv.outside hg4
            have hdocA : (valueAtFull f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s).state.doc = st.doc := by
              rw [← hchild.eqv.eq h4]
              exact (hchild.eqv.doc hg4).trans hdoc
            exact phaseSim_congr (s' := (valueAtFull f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s).state)
              (arrayAfterG_sim_aux st hwf hbranch hnr f i _ _ hbase hdocA houtA)
              (hdocA.trans hdoc.symm)
          · have hg4 : (valueAtG (stagedBody st) f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s).res ≠ .ok :=
              fun h => h4 (hchild.okImp h)
            simp only [if_neg hg4, if_neg h4]
            exact ⟨⟨fun _ => valueAtG_doc (stagedBody st)
              (fun base quote close k s => stagedBody_doc st base quote close k s) f _ s,
              fun h => absurd h h4, hchild.eqv.outside⟩, fun h => absurd h hg4⟩

/-- The array frame's after-value: the policy walk accepts only where the model
walk accepts and then agrees with it. -/
private theorem arrayAfterG_sim_aux (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseSim st s (arrayAfterG (stagedBody st) f i s k) (arrayAfterFull f i s k)
  | 0, i, s, k, hbase, hdoc, hout =>
      phaseSim_notOk (by simp [arrayAfterG, invOut]) (by simp [arrayAfterFull, invOut])
  | f + 1, i, s, k, hbase, hdoc, hout => by
      simp only [arrayAfterG, arrayAfterFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]
        exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
      · simp only [if_neg h1]
        have hq : ModelFull.epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · simp only [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · simp only [if_pos h3]
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x5D := by
                rw [← hdoc, ← hq]; exact h2
              rw [h]; decide
            exact phaseSim_self (pushWord_fst_doc s _)
              (fun _ => outside_succ_of_outside_nonquote hwf hout hnq)
          · simp only [if_neg h3]
            exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · simp only [if_pos h4]
            exact phaseSim_notOk (by simp [invOut]) (by simp [invOut])
          · simp only [if_neg h4]
            have hcomma : st.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
              have h : s.doc.getD (epAt i.base k) 0 = 0x2C := by
                by_cases hb : s.doc.getD (epAt i.base k) 0 = 0x2C
                · exact hb
                · exact absurd hb h4
              rw [← hdoc, ← hq]
              exact h
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              rw [hcomma]; decide
            have houtK1 : StagedOutside st (k + 1) :=
              outside_succ_of_outside_nonquote hwf hout hnq
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · simp only [if_pos h5]
              have hs2 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1.doc = s.doc := pushWord_fst_doc s _
              have hchild := valueAtG_sim_aux st hwf hbranch hnr f
                { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                  k := k + 2, ip := epAt i.base (k + 2) }
                (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1
                hbase (hs2.trans hdoc) (by exact Nat.le_add_left 1 (k + 1))
                (by rw [hbase, nat_add_two_sub_one k]; rfl)
                (by simpa using houtK1)
              by_cases h6 : (valueAtFull f
                  { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                    k := k + 2, ip := epAt i.base (k + 2) }
                  (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                    (epAt i.base k + 1))).1).res = .ok
              · have hg6 : (valueAtG (stagedBody st) f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1).res = .ok := by
                  rw [hchild.eqv.eq h6]
                  exact h6
                rw [hchild.eqv.eq h6]
                simp only [if_pos h6]
                have houtA : StagedOutside st (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1).k := by
                  rw [← hchild.eqv.eq h6]
                  exact hchild.eqv.outside hg6
                have hdocA : (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1).state.doc = st.doc := by
                  rw [← hchild.eqv.eq h6]
                  exact (hchild.eqv.doc hg6).trans (hs2.trans hdoc)
                exact phaseSim_congr (s' := (valueAtFull f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1).state)
                  (arrayAfterG_sim_aux st hwf hbranch hnr f i _ _ hbase hdocA houtA)
                  (hdocA.trans hdoc.symm)
              · have hg6 : (valueAtG (stagedBody st) f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1).res ≠ .ok :=
                  fun h => h6 (hchild.okImp h)
                simp only [if_neg hg6, if_neg h6]
                exact ⟨⟨fun h => (hchild.eqv.doc h).trans hs2,
                  fun h => absurd h h6, hchild.eqv.outside⟩, fun h => absurd h hg6⟩
            · simp only [if_neg h5]
              exact phaseSim_notOk (by simp [abortOut]) (by simp [abortOut])

end

/-! ## The six phases agree with the model phases -/

theorem valueAtG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      i.base = stagedBase st → s.doc = st.doc → 1 ≤ i.k →
      i.p = StagedBodyQuote st (i.k - 1) → StagedOutside st (i.k - 1) →
      PhaseEq st s (valueAtG (stagedBody st) f i s) (valueAtFull f i s) :=
  fun f i s h1 h2 h3 h4 h5 =>
    (valueAtG_sim_aux st hwf hbranch hnr f i s h1 h2 h3 h4 h5).eqv

theorem objectLoopG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseEq st s (objectLoopG (stagedBody st) f i s k) (objectLoopFull f i s k) :=
  fun f i s k h1 h2 h3 =>
    (objectLoopG_sim_aux st hwf hbranch hnr f i s k h1 h2 h3).eqv

theorem objectKeyG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      1 ≤ k → i.base = stagedBase st → s.doc = st.doc →
      quote = StagedBodyQuote st (k - 1) →
      st.doc.getD quote 0 = 0x22 → StagedOutside st (k - 1) →
      PhaseEq st s (objectKeyG (stagedBody st) f i s k quote)
        (objectKeyFull f i s k quote) :=
  fun f i s k quote h1 h2 h3 h4 h5 h6 =>
    (objectKeyG_sim_aux st hwf hbranch hnr f i s k quote h1 h2 h3 h4 h5 h6).eqv

theorem objectAfterG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseEq st s (objectAfterG (stagedBody st) f i s k) (objectAfterFull f i s k) :=
  fun f i s k h1 h2 h3 =>
    (objectAfterG_sim_aux st hwf hbranch hnr f i s k h1 h2 h3).eqv

theorem arrayLoopG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseEq st s (arrayLoopG (stagedBody st) f i s k) (arrayLoopFull f i s k) :=
  fun f i s k h1 h2 h3 =>
    (arrayLoopG_sim_aux st hwf hbranch hnr f i s k h1 h2 h3).eqv

theorem arrayAfterG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st k →
      PhaseEq st s (arrayAfterG (stagedBody st) f i s k) (arrayAfterFull f i s k) :=
  fun f i s k h1 h2 h3 =>
    (arrayAfterG_sim_aux st hwf hbranch hnr f i s k h1 h2 h3).eqv

/-- The staged dispatch agrees with the model dispatch on an accepting model
dispatch. -/
theorem parseValueAtG_policy_eq (st : Staged) (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st)
    (hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j) :
    ∀ (i : ParseInput) (s : PhaseState),
      i.base = stagedBase st → s.doc = st.doc → StagedOutside st i.k →
      PhaseEq st s (parseValueAtG (stagedBody st) i s) (parseValueAtFull i s) := by
  intro i s hbase hdoc hout
  simp only [parseValueAtG, parseValueAtFull]
  by_cases h : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · simp only [if_pos h]
    exact valueAtG_policy_eq st hwf hbranch hnr (machineFuel i.base)
      { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1,
        ip := epAt i.base (i.k + 1) } s hbase hdoc (by exact Nat.le_add_left 1 i.k)
      (by rw [hbase, nat_add_one_sub_one i.k]; rfl) hout
  · simp only [if_neg h]
    exact phaseEq_notOk (by simp [invOut]) (by simp [invOut])

/-! ## The repaired walk is the model walk -/

/-- An accepting staged input's repaired walk is the model walk. -/
theorem pinnedWalk_eq_stagedWalk_of_modelAccepts {st : Staged}
    (hwf : StagedWellFormed st) (hbranch : StagedBodySpanBranch st)
    (hacc : ModelAccepts st) : pinnedWalk st = stagedWalk st := by
  have hnr : ∀ j, StagedGuarded st j → ¬ StagedBodyStepRefuses st j :=
    fun j hg => hacc.2 j hg.1 hg.2.1 hg.2.2
  have hparse : (parseValueAtFull { base := stagedBase st, depth := 0, k := 0 }
      (stagedState st)).res = .ok := by
    have hok := hacc.1
    unfold stagedWalk walkFull rootCheck at hok
    rw [show (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base =
      stagedBase st from rfl] at hok
    by_cases hr : (parseValueAtFull { base := stagedBase st, depth := 0, k := 0 }
        (stagedState st)).res = .ok
    · exact hr
    · simp only [if_neg hr] at hok
      exact absurd hok hr
  have hpe := (parseValueAtG_policy_eq st hwf hbranch hnr
    { base := stagedBase st, depth := 0, k := 0 } (stagedState st) rfl rfl
    (outside_zero hwf)).eq hparse
  unfold pinnedWalk stagedWalk walkG walkFull
  change rootCheck (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)
      (parseValueAtG (stagedBody st) { base := stagedBase st, depth := 0, k := 0 }
        (stagedState st)) =
    rootCheck (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)
      (parseValueAtFull { base := stagedBase st, depth := 0, k := 0 } (stagedState st))
  rw [hpe]

/-- The repaired walk accepts an accepting staged input. -/
theorem ModelAccepts_pinned_ok {st : Staged} (hwf : StagedWellFormed st)
    (hbranch : StagedBodySpanBranch st) (hacc : ModelAccepts st) :
    (pinnedWalk st).res = .ok := by
  rw [pinnedWalk_eq_stagedWalk_of_modelAccepts hwf hbranch hacc]
  exact hacc.1

end Zjson.ReleaseFast.Public

#print axioms Zjson.ReleaseFast.Public.stagedBody_eq_policy
#print axioms Zjson.ReleaseFast.Public.stagedBody_eq_core
#print axioms Zjson.ReleaseFast.Public.stagedBody_eq_plain_of_guarded_not_refuses
#print axioms Zjson.ReleaseFast.Public.valueAtG_policy_eq
#print axioms Zjson.ReleaseFast.Public.objectLoopG_policy_eq
#print axioms Zjson.ReleaseFast.Public.objectKeyG_policy_eq
#print axioms Zjson.ReleaseFast.Public.objectAfterG_policy_eq
#print axioms Zjson.ReleaseFast.Public.arrayLoopG_policy_eq
#print axioms Zjson.ReleaseFast.Public.arrayAfterG_policy_eq
#print axioms Zjson.ReleaseFast.Public.parseValueAtG_policy_eq
#print axioms Zjson.ReleaseFast.Public.pinnedWalk_eq_stagedWalk_of_modelAccepts
#print axioms Zjson.ReleaseFast.Public.ModelAccepts_pinned_ok
