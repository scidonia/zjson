/-
# Coverage of the policy-aware pinned walk

`PhaseCov` records, along each phase of the body-step-parameterized walk, the
three facts the walk-soundness argument reads from an accepting run: the cursor
does not move backwards, the entry at the returned cursor is outside a string,
and every guarded entry the phase consumed has a policy scan free of a
noncharacter.

The precondition at each phase is the outside carry at the entry the phase reads
as a token; it is maintained by the successor lemmas of `WalkGeometry`, which
need the real-position premise `StagedBodyQuote st j < st.n`. Sentinel slots are
never guarded, so the induction never quantifies over an unreachable entry.

The body step is only consulted at the two string-body sites; its refusal on a
flagged noncharacter is the `BodyProps.refuses` field. `pinnedWalk_covers` is the
result for the policy arm.
-/
import Zjson.ReleaseFast.Public.WalkGeometry
import Zjson.ReleaseFast.Policy.Defs
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Staging.Entry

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
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Body

/-- What the coverage induction reads from the body step: it returns its cursor,
it leaves the document alone, and on a guarded entry whose policy scan flags a
noncharacter it does not return `ok`. -/
structure BodyProps (st : Staged) (B : BodyStep) : Prop where
  k : ∀ base quote close k s, (B base quote close k s).k = k
  doc : ∀ base quote close k s, (B base quote close k s).state.doc = s.doc
  okClose : ∀ (a k : Nat) (s : PhaseState),
    (B (stagedBase st) (StagedBodyQuote st a) (StagedBodyClose st a) k s).res = .ok →
    StagedBodyClose st a < st.n
  refuses : ∀ (a k : Nat) (s : PhaseState), s.doc = st.doc → StagedGuarded st a →
    (policyScan st.doc (StagedBodyQuote st a) (StagedBodyClose st a)).nonchar = true →
    (B (stagedBase st) (StagedBodyQuote st a) (StagedBodyClose st a) k s).res ≠ .ok

/-- The per-phase coverage invariant. `A` is the first entry the phase reads;
`r` is its result. -/
structure PhaseCov (st : Staged) (A : Nat) (s : PhaseState) (r : FullOut) : Prop where
  le : A ≤ r.k
  outside : r.res = .ok → StagedOutside st r.k
  covers : r.res = .ok → ∀ j, A ≤ j → j < r.k → StagedGuarded st j →
    (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = false
  doc : r.state.doc = s.doc

@[simp] theorem okOut_k (s : PhaseState) (k : Nat) : (okOut s k).k = k := rfl
@[simp] theorem invOut_k (s : PhaseState) (k : Nat) (r : LoadsReason) (o : Nat) :
    (invOut s k r o).k = k := rfl
@[simp] theorem limOut_k (s : PhaseState) (k : Nat) (o : Nat) : (limOut s k o).k = k := rfl
@[simp] theorem abortOut_k (s : PhaseState) (k : Nat) (r o : Nat) :
    (abortOut s k r o).k = k := rfl

/-! ## The body step's cursor and document -/

theorem pushWord_fst_doc (s : PhaseState) (w : Nat) : (pushWord s w).1.doc = s.doc := by
  unfold pushWord
  split <;> rfl

theorem policyBodyFull_k (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    (policyBodyFull base quote close k s).k = k := by
  unfold policyBodyFull
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl

theorem policyBodyFull_doc (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    (policyBodyFull base quote close k s).state.doc = s.doc := by
  unfold policyBodyFull
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · exact pushWord_fst_doc s _
        · rfl
  · rfl

theorem stringCoreFull_k (base : PhaseInput) (p close k : Nat) (s : PhaseState) :
    (stringCoreFull base p close k s).k = k := by
  unfold stringCoreFull
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem stringCoreFull_doc (base : PhaseInput) (p close k : Nat) (s : PhaseState) :
    (stringCoreFull base p close k s).state.doc = s.doc := by
  unfold stringCoreFull
  split
  · split
    · rfl
    · split
      · exact pushWord_fst_doc s _
      · rfl
  · rfl

theorem stagedWalkBody_k (st : Staged) (cfg : WalkConfig) (base : PhaseInput)
    (quote close k : Nat) (s : PhaseState) :
    (stagedWalkBody st cfg base quote close k s).k = k := by
  unfold stagedWalkBody
  split
  · exact policyBodyFull_k _ _ _ _ _
  · exact stringCoreFull_k _ _ _ _ _

theorem stagedWalkBody_doc (st : Staged) (cfg : WalkConfig) (base : PhaseInput)
    (quote close k : Nat) (s : PhaseState) :
    (stagedWalkBody st cfg base quote close k s).state.doc = s.doc := by
  unfold stagedWalkBody
  split
  · exact policyBodyFull_doc _ _ _ _ _
  · exact stringCoreFull_doc _ _ _ _ _

/-- On the policy arm the body step is the policy body step. -/
theorem stagedWalkBody_of_pol {st : Staged} {cfg : WalkConfig}
    (hval : cfg.validateOnly = true) (hpol : cfg.policy = true) (hany : st.anyHi = true)
    (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    stagedWalkBody st cfg base quote close k s = policyBodyFull base quote close k s := by
  simp [stagedWalkBody, hval, hpol, hany]

/-- The policy body step, on a flagged guarded entry, does not return `ok`. -/
theorem policyBodyFull_refuses {st : Staged} {a k : Nat} {s : PhaseState}
    (hdc : s.doc = st.doc) (hg : StagedGuarded st a)
    (hnc : (policyScan st.doc (StagedBodyQuote st a) (StagedBodyClose st a)).nonchar = true) :
    (policyBodyFull (stagedBase st) (StagedBodyQuote st a) (StagedBodyClose st a) k s).res ≠ .ok := by
  intro hok
  have hnc' : (policyScan s.doc (StagedBodyQuote st a) (StagedBodyClose st a)).nonchar = true := by
    rw [hdc]; exact hnc
  unfold policyBodyFull at hok
  by_cases hc : StagedBodyClose st a < (stagedBase st).n
  · rw [if_pos hc] at hok
    cases hb : ModelFull.bodyVerdict s.doc (StagedBodyQuote st a) (StagedBodyClose st a) with
    | some x =>
        rw [hb] at hok
        simp [invOut] at hok
    | none =>
        rw [hb] at hok
        rw [if_pos hnc'] at hok
        simp [abortOut] at hok
  · rw [if_neg hc] at hok
    simp [invOut] at hok

theorem stagedWalkBody_props {st : Staged} {cfg : WalkConfig}
    (hval : cfg.validateOnly = true) (hpol : cfg.policy = true) (hany : st.anyHi = true) :
    BodyProps st (stagedWalkBody st cfg) := by
  refine ⟨stagedWalkBody_k st cfg, stagedWalkBody_doc st cfg, ?_, ?_⟩
  · intro a k s hok
    rw [stagedWalkBody_of_pol hval hpol hany] at hok
    unfold policyBodyFull at hok
    by_cases hc : StagedBodyClose st a < (stagedBase st).n
    · exact hc
    · rw [if_neg hc] at hok
      simp [invOut] at hok
  · intro a k s hdc hg hnc
    rw [stagedWalkBody_of_pol hval hpol hany]
    exact policyBodyFull_refuses hdc hg hnc

/-! ## Guarded entries and their neighbours -/

theorem guarded_real {st : Staged} (hwf : StagedWellFormed st) {a : Nat}
    (hg : StagedGuarded st a) : StagedBodyQuote st a < st.n := by
  have hdoc := hwf.1
  have hle : StagedBodyQuote st a ≤ st.n := by
    rw [stagedQuote_eq_stage1 hwf a]
    exact stagedPos_getD_le hwf a
  by_cases h : StagedBodyQuote st a < st.n
  · exact h
  · exfalso
    have heq : StagedBodyQuote st a = st.n := by omega
    have hzero : st.doc.getD st.n 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    have hbyte := hg.2.2
    rw [heq, hzero] at hbyte
    exact absurd hbyte (by decide)

theorem guarded_of_outside_quote {st : Staged} (hwf : StagedWellFormed st) {a : Nat}
    (hout : StagedOutside st a)
    (hq : st.doc.getD (StagedBodyQuote st a) 0 = 0x22) : StagedGuarded st a := by
  refine ⟨?_, hout, hq⟩
  by_cases ha : a < st.ep.length
  · exact ha
  · exfalso
    have hge : st.ep.length ≤ a := Nat.le_of_not_lt ha
    have hval : StagedBodyQuote st a = st.n := by
      unfold StagedBodyQuote ModelFull.epAt stagedBase
      rw [ite_eq_right (by
        change ¬ a < st.ep.length
        exact Nat.not_lt.mpr hge)]
    have hzero : st.doc.getD st.n 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        have := hwf.1
        omega)]
      rfl
    rw [hval, hzero] at hq
    exact absurd hq (by decide)

theorem not_guarded_of_nonquote {st : Staged} {a : Nat}
    (hq : st.doc.getD (StagedBodyQuote st a) 0 ≠ 0x22) :
    ¬ StagedGuarded st a := by
  intro hg
  exact hq hg.2.2

theorem not_guarded_of_inside {st : Staged} {a : Nat}
    (hins : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st a)).inside = true) :
    ¬ StagedGuarded st a := by
  intro hg
  have hout := hg.2.1
  unfold StagedOutside at hout
  rw [hins] at hout
  exact absurd hout (by decide)

/-- A guarded entry's index is strictly below the real stage-1 position count. -/
theorem guarded_index_lt {st : Staged} (hwf : StagedWellFormed st) {a : Nat}
    (hg : StagedGuarded st a) :
    a < (stage1Positions (docU8 st.doc st.n)).length :=
  stage1_real_succ hwf (guarded_real hwf hg)

/-- Above the real-position count the quote position is the document end. -/
theorem quote_of_index_ge {st : Staged} (hwf : StagedWellFormed st) {a : Nat}
    (hge : (stage1Positions (docU8 st.doc st.n)).length ≤ a) :
    StagedBodyQuote st a = st.n :=
  stagedQuote_sentinel hwf hge


/-! ## The six-phase coverage induction -/

theorem quote_of_inside_real {st : Staged} (hwf : StagedWellFormed st) {a : Nat}
    (hreal : StagedBodyQuote st a < st.n)
    (hins : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st a)).inside = true) :
    st.doc.getD (StagedBodyQuote st a) 0 = 0x22 := by
  have hentry := real_docEntry hwf hreal
  have huchar := docEntry_inside_true_implies_quote (bs := docU8 st.doc st.n)
    (j := StagedBodyQuote st a) hins hentry
  have hqband : (IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st a)) &&
      !(alignCarry (docU8 st.doc st.n) (StagedBodyQuote st a)).oddRun) = true := by
    simpa [alignByte, isUnescapedQuote] using huchar
  have hqb : IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st a)) = true :=
    (Bool.and_eq_true_iff.mp hqband).1
  exact (isQuoteB_stagedQuote_iff hwf a).mp hqb

theorem scalarStart_ne_quote {c : Nat} (h : scalarStart c = true) : c ≠ 0x22 := by
  unfold scalarStart at h
  simp only [decide_eq_true_eq] at h
  rcases h with h | h | h | h | h <;> omega

private theorem phaseCov_notOk {st : Staged} {A : Nat} {s : PhaseState} {r : FullOut}
    (hle : A ≤ r.k) (hdoc : r.state.doc = s.doc) (hr : r.res ≠ .ok) :
    PhaseCov st A s r :=
  ⟨hle, fun h => absurd h hr, fun h => absurd h hr, hdoc⟩

private theorem phaseCov_of_ok {st : Staged} {A : Nat} {s : PhaseState} {r : FullOut}
    (hle : A ≤ r.k) (hout : StagedOutside st r.k)
    (hcov : ∀ j, A ≤ j → j < r.k → StagedGuarded st j →
      (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = false)
    (hdoc : r.state.doc = s.doc) : PhaseCov st A s r :=
  ⟨hle, fun _ => hout, fun _ => hcov, hdoc⟩


theorem Shape_doc {n : Nat} {s : PhaseState} {o : FullOut} (h : Shape n s o) :
    o.state.doc = s.doc := by
  rcases o with ⟨s', k, r⟩
  cases r with
  | ok => exact (Shape.step_of_ok h rfl).frame.1
  | invalid =>
      obtain ⟨_, _, _, _, _, hf⟩ := Shape.facts_of_invalid h rfl
      exact hf.1
  | limit =>
      obtain ⟨_, _, _, _, _, hf⟩ := Shape.facts_of_limit h rfl
      exact hf.1
  | aborted =>
      obtain ⟨_, _, ha⟩ := Shape.facts_of_abort h rfl
      exact ha.2.2.2.1

theorem scalarFull_doc (i : ValueInput) (s : PhaseState) :
    (scalarFull i s).state.doc = s.doc :=
  Shape_doc (scalarFull_shape i s)

open Zjson.ReleaseFast.Pin

theorem scalarFull_k (i : ValueInput) (s : PhaseState) : (scalarFull i s).k = i.k := by
  unfold scalarFull
  split
  · split <;> rfl
  · rfl

theorem invOut_doc (s : PhaseState) (k : Nat) (r : LoadsReason) (o : Nat) :
    (invOut s k r o).state.doc = s.doc := by simp [invOut]

theorem abortOut_doc (s : PhaseState) (k : Nat) (refuseOff errOff : Nat) :
    (abortOut s k refuseOff errOff).state.doc = s.doc := by simp [abortOut]

mutual
theorem valueAtG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      0 < i.k → i.base = stagedBase st → i.p = StagedBodyQuote st (i.k - 1) →
      StagedOutside st (i.k - 1) → s.doc = st.doc →
      PhaseCov st (i.k - 1) s (valueAtG B f i s)
  | 0, i, s, hk, hbase, hlink, hout, hdc => by
      apply phaseCov_notOk
      · simp only [valueAtG, invOut_k]; omega
      · simp [valueAtG, invOut]
      · simp [valueAtG, invOut]
  | f + 1, i, s, hk, hbase, hlink, hout, hdc => by
      simp only [valueAtG]
      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; omega
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]
            apply phaseCov_notOk
            · simp only [limOut_k]; omega
            · simp [limOut]
            · simp [limOut]
          · rw [if_neg h3]
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4]
              have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
                have h : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = 0x7B := by
                  rw [← hdc, ← hlink]; exact h2
                rw [h]; decide
              have houtK : StagedOutside st i.k := by
                have h' := outside_succ_of_outside_nonquote hwf hout hnq
                rwa [show i.k - 1 + 1 = i.k from by omega] at h'
              have hdcK : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1.doc = st.doc := by
                rw [pushWord_fst_doc, hdc]
              have hchild := objectLoopG_cov hwf hB f
                { base := i.base, depth := i.depth + 1 }
                (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
                hbase houtK hdcK
              refine ⟨Nat.le_trans (by omega) hchild.le, hchild.outside, ?_, ?_⟩
              · intro hok j hjA hjK hg
                by_cases hj : j = i.k - 1
                · subst hj
                  exact absurd hg (not_guarded_of_nonquote hnq)
                · exact hchild.covers hok j (by omega) hjK hg
              · exact hchild.doc.trans (by rw [hdcK, ← hdc])
            · rw [if_neg h4]
              apply phaseCov_notOk
              · simp only [abortOut_k]; omega
              · simp [abortOut]
              · simp [abortOut]
        · rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]
            by_cases h3 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h3]
              apply phaseCov_notOk
              · simp only [limOut_k]; omega
              · simp [limOut]
              · simp [limOut]
            · rw [if_neg h3]
              by_cases h4 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h4]
                have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
                  have h : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = 0x5B := by
                    rw [← hdc, ← hlink]; exact h5
                  rw [h]; decide
                have houtK : StagedOutside st i.k := by
                  have h' := outside_succ_of_outside_nonquote hwf hout hnq
                  rwa [show i.k - 1 + 1 = i.k from by omega] at h'
                have hdcK : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1.doc = st.doc := by
                  rw [pushWord_fst_doc, hdc]
                have hchild := arrayLoopG_cov hwf hB f
                  { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
                  hbase houtK hdcK
                refine ⟨Nat.le_trans (by omega) hchild.le, hchild.outside, ?_, ?_⟩
                · intro hok j hjA hjK hg
                  by_cases hj : j = i.k - 1
                  · subst hj
                    exact absurd hg (not_guarded_of_nonquote hnq)
                  · exact hchild.covers hok j (by omega) hjK hg
                · exact hchild.doc.trans (by rw [hdcK, ← hdc])
              · rw [if_neg h4]
                apply phaseCov_notOk
                · simp only [abortOut_k]; omega
                · simp [abortOut]
                · simp [abortOut]
          · rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]
              have hquote : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = 0x22 := by
                rw [← hdc, ← hlink]; exact h8
              have hg : StagedGuarded st (i.k - 1) := guarded_of_outside_quote hwf hout hquote
              have hbEq : B i.base i.p (ModelFull.epAt i.base i.k) (i.k + 1) s =
                  B (stagedBase st) (StagedBodyQuote st (i.k - 1))
                    (StagedBodyClose st (i.k - 1)) (i.k + 1) s := by
                rw [hbase, hlink]
                congr 1
                unfold StagedBodyClose
                congr 1
                omega
              rw [hbEq]
              have hinsj : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st i.k)).inside = true := by
                have h := succ_inside_of_guarded hwf hg
                rwa [show StagedBodyQuote st (i.k - 1 + 1) = StagedBodyQuote st i.k from by
                  congr 1; omega] at h
              have hkres := hB.k (stagedBase st) (StagedBodyQuote st (i.k - 1))
                (StagedBodyClose st (i.k - 1)) (i.k + 1) s
              refine ⟨?_, ?_, ?_, hB.doc _ _ _ _ _⟩
              · rw [hkres]; omega
              · intro hok
                rw [hkres]
                have hrealj : StagedBodyQuote st i.k < st.n := by
                  have hc := hB.okClose (i.k - 1) (i.k + 1) s hok
                  rwa [show StagedBodyClose st (i.k - 1) = StagedBodyQuote st i.k from by
                    unfold StagedBodyClose StagedBodyQuote
                    congr 1
                    omega] at hc
                have hquotej := quote_of_inside_real hwf hrealj hinsj
                exact outside_succ_of_inside hwf hrealj hinsj hquotej
              · intro hok j hjA hjK hg'
                rw [hkres] at hjK
                have hjcases : j = i.k - 1 ∨ j = i.k := by omega
                rcases hjcases with hj | hj
                · subst hj
                  by_cases hnc : (policyScan st.doc (StagedBodyQuote st (i.k - 1))
                      (StagedBodyClose st (i.k - 1))).nonchar = true
                  · exact absurd hok (hB.refuses (i.k - 1) (i.k + 1) s hdc hg hnc)
                  · simpa using hnc
                · subst hj
                  exact absurd hg' (not_guarded_of_inside hinsj)
            · rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]
                have hnq : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 ≠ 0x22 := by
                  have h : st.doc.getD (StagedBodyQuote st (i.k - 1)) 0 = s.doc.getD i.p 0 := by
                    rw [← hdc, ← hlink]
                  rw [h]; exact scalarStart_ne_quote h9
                have houtK : StagedOutside st i.k := by
                  have h' := outside_succ_of_outside_nonquote hwf hout hnq
                  rwa [show i.k - 1 + 1 = i.k from by omega] at h'
                by_cases hcap : s.count < s.capacity
                · rw [if_pos hcap]
                  have hkres := scalarFull_k i s
                  refine ⟨?_, ?_, ?_, scalarFull_doc i s⟩
                  · rw [hkres]; omega
                  · intro _; rw [hkres]; exact houtK
                  · intro hok j hjA hjK hg
                    rw [hkres] at hjK
                    have : j = i.k - 1 := by omega
                    subst this
                    exact absurd hg (not_guarded_of_nonquote hnq)
                · rw [if_neg hcap]
                  apply phaseCov_notOk
                  · simp only [abortOut_k]; omega
                  · simp [abortOut]
                  · simp [abortOut]
              · rw [if_neg h9]
                apply phaseCov_notOk
                · simp only [invOut_k]; omega
                · simp [invOut]
                · simp [invOut]

theorem objectLoopG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → StagedOutside st k → s.doc = st.doc →
      PhaseCov st k s (objectLoopG B f i s k)
  | 0, i, s, k, hbase, hout, hdc => by
      apply phaseCov_notOk
      · simp only [objectLoopG, invOut_k]; exact Nat.le_refl k
      · simp [objectLoopG, invOut]
      · simp [objectLoopG, invOut]
  | f + 1, i, s, k, hbase, hout, hdc => by
      simp only [objectLoopG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; exact Nat.le_refl k
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x7D := by
                rw [← hdc, ← hq]; exact h2
              rw [h]; decide
            refine ⟨by simp only [okOut_k]; omega, ?_, ?_, pushWord_fst_doc s _⟩
            · intro _; exact outside_succ_of_outside_nonquote hwf hout hnq
            · intro hok j hjA hjK hg
              have hkK : j < k + 1 := by simpa using hjK
              have : j = k := by omega
              subst this
              exact absurd hg (not_guarded_of_nonquote hnq)
          · rw [if_neg h3]
            apply phaseCov_notOk
            · simp only [abortOut_k]; omega
            · simp [abortOut]
            · simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]
            apply phaseCov_notOk
            · simp only [invOut_k]; exact Nat.le_refl k
            · simp [invOut]
            · simp [invOut]
          · rw [if_neg h4]
            have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
            have hbyte : st.doc.getD (StagedBodyQuote st k) 0 = 0x22 := by
              have h : s.doc.getD (StagedBodyQuote st k) 0 = 0x22 := by
                by_cases hb : s.doc.getD (StagedBodyQuote st k) 0 = 0x22
                · exact hb
                · exact absurd (by rw [hq]; exact hb) h4
              rwa [← hdc]
            have hchild := objectKeyG_cov hwf hB f i s (k + 1) (epAt i.base k)
              (by omega) hbase (by show epAt i.base k = StagedBodyQuote st k; rw [hq]) hout hdc hbyte
            exact hchild

theorem objectKeyG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      0 < k → i.base = stagedBase st → quote = StagedBodyQuote st (k - 1) →
      StagedOutside st (k - 1) → s.doc = st.doc →
      st.doc.getD (StagedBodyQuote st (k - 1)) 0 = 0x22 →
      PhaseCov st (k - 1) s (objectKeyG B f i s k quote)
  | 0, i, s, k, quote, hk, hbase, hlink, hout, hdc, hbyte => by
      apply phaseCov_notOk
      · simp only [objectKeyG, invOut_k]; omega
      · simp [objectKeyG, invOut]
      · simp [objectKeyG, invOut]
  | f + 1, i, s, k, quote, hk, hbase, hlink, hout, hdc, hbyte => by
      simp only [objectKeyG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; omega
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        have hkres : (B i.base quote (epAt i.base k) k s).k = k := hB.k _ _ _ _ _
        have hdocb : (B i.base quote (epAt i.base k) k s).state.doc = s.doc := hB.doc _ _ _ _ _
        by_cases h2 : (B i.base quote (epAt i.base k) k s).res = .ok
        · rw [if_pos h2]
          by_cases h3 : i.base.n ≤ epAt i.base (k + 1) ∨
              s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x3A
          · rw [if_pos h3]
            apply phaseCov_notOk
            · simp only [invOut_k]; rw [hkres]; omega
            · rw [invOut_doc]; exact hdocb
            · simp [invOut]
          · rw [if_neg h3]
            by_cases h4 : (pushWord (B i.base quote (epAt i.base k) k s).state
                (packedWord TAG_COLON (epAt i.base (k + 1))
                  (epAt i.base (k + 1) + 1))).2 = true
            · rw [if_pos h4]
              have hqk : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
              have hqk1 : epAt i.base (k + 1) = StagedBodyQuote st (k + 1) := by
                rw [hbase]; rfl
              have hqk2 : epAt i.base (k + 2) = StagedBodyQuote st (k + 2) := by
                rw [hbase]; rfl
              have hgKey : StagedGuarded st (k - 1) := guarded_of_outside_quote hwf hout hbyte
              have hinsK : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = true := by
                have h := succ_inside_of_guarded hwf hgKey
                rwa [show (k - 1) + 1 = k from by omega] at h
              have hclose_real : StagedBodyQuote st k < st.n := by
                have h1' : ¬ (stagedBase st).n ≤ epAt (stagedBase st) k := by
                  have h := h1
                  rw [hbase] at h
                  exact h
                have hlt : epAt (stagedBase st) k < (stagedBase st).n := Nat.lt_of_not_ge h1'
                rwa [← hqk, hbase]
              have hclose_quote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22 :=
                quote_of_inside_real hwf hclose_real hinsK
              have houtK1 : StagedOutside st (k + 1) :=
                outside_succ_of_inside hwf hclose_real hinsK hclose_quote
              have hcolon : st.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x3A := by
                have hne := (not_or.mp h3).2
                have h : s.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x3A := by
                  by_cases hh : s.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x3A
                  · exact hh
                  · exact absurd (by rw [hqk1]; exact hh) hne
                rwa [← hdc]
              have hnq1 : st.doc.getD (StagedBodyQuote st (k + 1)) 0 ≠ 0x22 := by
                rw [hcolon]; decide
              have houtK2 : StagedOutside st (k + 2) := by
                have h' := outside_succ_of_outside_nonquote hwf houtK1 hnq1
                rwa [show k + 1 + 1 = k + 2 from by omega] at h'
              have hdc2 : (pushWord (B i.base quote (epAt i.base k) k s).state
                  (packedWord TAG_COLON (epAt i.base (k + 1))
                    (epAt i.base (k + 1) + 1))).1.doc = st.doc := by
                rw [pushWord_fst_doc, hdocb, hdc]
              have hbEq : B i.base quote (epAt i.base k) k s =
                  B (stagedBase st) (StagedBodyQuote st (k - 1))
                    (StagedBodyClose st (k - 1)) k s := by
                rw [hbase, hlink]
                congr 1
                unfold StagedBodyClose
                congr 1
                omega
              let s2 : PhaseState := (pushWord (B i.base quote (epAt i.base k) k s).state
                (packedWord TAG_COLON (epAt i.base (k + 1))
                  (epAt i.base (k + 1) + 1))).1
              let rv : FullOut := valueAtG B f
                { base := i.base, depth := i.depth, p := epAt i.base (k + 2), k := k + 3,
                  ip := epAt i.base (k + 3) } s2
              change PhaseCov st (k - 1) s
                (if rv.res = .ok then objectAfterG B f i rv.state rv.k else rv)
              have hchild := valueAtG_cov hwf hB f
                { base := i.base, depth := i.depth, p := epAt i.base (k + 2), k := k + 3,
                  ip := epAt i.base (k + 3) } s2 (by show 0 < k + 3; omega) hbase
                (by show epAt i.base (k + 2) = StagedBodyQuote st (k + 2); rw [hqk2])
                houtK2 hdc2
              have hle_child : k + 2 ≤ rv.k := by simpa using hchild.le
              by_cases hrv : rv.res = .ok
              · rw [if_pos hrv]
                have houtRV : StagedOutside st rv.k := hchild.outside hrv
                have hdcRV : rv.state.doc = st.doc := hchild.doc.trans hdc2
                have hchild2 := objectAfterG_cov hwf hB f i rv.state rv.k hbase houtRV hdcRV
                refine ⟨Nat.le_trans (by omega) hchild2.le, hchild2.outside, ?_, ?_⟩
                · intro hok j hjA hjK hg
                  have hcases : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ k + 2 ≤ j := by omega
                  rcases hcases with hj | hj | hj | hj
                  · subst hj
                    by_cases hnc : (policyScan st.doc (StagedBodyQuote st (k - 1))
                        (StagedBodyClose st (k - 1))).nonchar = true
                    · have hres : (B (stagedBase st) (StagedBodyQuote st (k - 1))
                          (StagedBodyClose st (k - 1)) k s).res = .ok := by
                        rw [← hbEq]; exact h2
                      exact absurd hres (hB.refuses (k - 1) k s hdc hgKey hnc)
                    · simpa using hnc
                  · subst hj
                    exact absurd hg (not_guarded_of_inside hinsK)
                  · subst hj
                    exact absurd hg (not_guarded_of_nonquote hnq1)
                  · by_cases hlt : j < rv.k
                    · exact hchild.covers hrv j (by simpa using hj) hlt hg
                    · exact hchild2.covers hok j (by omega) hjK hg
                · exact hchild2.doc.trans (by rw [hdcRV, ← hdc])
              · rw [if_neg hrv]
                exact phaseCov_notOk (by omega) (by rw [hchild.doc, hdc2, ← hdc]) hrv
            · rw [if_neg h4]
              apply phaseCov_notOk
              · simp only [abortOut_k]; rw [hkres]; omega
              · rw [abortOut_doc]; exact hdocb
              · simp [abortOut]
        · rw [if_neg h2]
          exact phaseCov_notOk (by rw [hkres]; omega) hdocb h2

theorem objectAfterG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → StagedOutside st k → s.doc = st.doc →
      PhaseCov st k s (objectAfterG B f i s k)
  | 0, i, s, k, hbase, hout, hdc => by
      apply phaseCov_notOk
      · simp only [objectAfterG, invOut_k]; exact Nat.le_refl k
      · simp [objectAfterG, invOut]
      · simp [objectAfterG, invOut]
  | f + 1, i, s, k, hbase, hout, hdc => by
      simp only [objectAfterG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; exact Nat.le_refl k
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x7D := by
                rw [← hdc, ← hq]; exact h2
              rw [h]; decide
            refine ⟨by simp only [okOut_k]; omega, ?_, ?_, pushWord_fst_doc s _⟩
            · intro _; exact outside_succ_of_outside_nonquote hwf hout hnq
            · intro hok j hjA hjK hg
              have hkK : j < k + 1 := by simpa using hjK
              have : j = k := by omega
              subst this
              exact absurd hg (not_guarded_of_nonquote hnq)
          · rw [if_neg h3]
            apply phaseCov_notOk
            · simp only [abortOut_k]; omega
            · simp [abortOut]
            · simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]
            apply phaseCov_notOk
            · simp only [invOut_k]; exact Nat.le_refl k
            · simp [invOut]
            · simp [invOut]
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]
              have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
              have hcomma : st.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
                have h : s.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
                  by_cases hh : s.doc.getD (StagedBodyQuote st k) 0 = 0x2C
                  · exact hh
                  · exact absurd (by rw [hq]; exact hh) h4
                rwa [← hdc]
              have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
                rw [hcomma]; decide
              have houtK1 : StagedOutside st (k + 1) :=
                outside_succ_of_outside_nonquote hwf hout hnq
              have hqk1 : epAt i.base (k + 1) = StagedBodyQuote st (k + 1) := by
                rw [hbase]; rfl
              have hdc2 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1.doc = st.doc := by
                rw [pushWord_fst_doc, hdc]
              by_cases h6 : i.base.n ≤ epAt i.base (k + 1) ∨
                  s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x22
              · rw [if_pos h6]
                apply phaseCov_notOk
                · simp only [invOut_k]; omega
                · rw [invOut_doc, hdc2, ← hdc]
                · simp [invOut]
              · rw [if_neg h6]
                have hbyte : st.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x22 := by
                  have hne := (not_or.mp h6).2
                  have h : s.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x22 := by
                    by_cases hh : s.doc.getD (StagedBodyQuote st (k + 1)) 0 = 0x22
                    · exact hh
                    · exact absurd (by rw [hqk1]; exact hh) hne
                  rwa [← hdc]
                have hchild := objectKeyG_cov hwf hB f i
                  (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                    (epAt i.base k + 1))).1
                  (k + 2) (epAt i.base (k + 1))
                  (by omega) hbase (by show epAt i.base (k + 1) = StagedBodyQuote st (k + 1); rw [hqk1]) houtK1 hdc2 hbyte
                refine ⟨Nat.le_trans (by omega) hchild.le, hchild.outside, ?_, ?_⟩
                · intro hok j hjA hjK hg
                  by_cases hj : j = k
                  · subst hj
                    exact absurd hg (not_guarded_of_nonquote hnq)
                  · exact hchild.covers hok j (by omega) hjK hg
                · exact hchild.doc.trans (by rw [hdc2, ← hdc])
            · rw [if_neg h5]
              apply phaseCov_notOk
              · simp only [abortOut_k]; omega
              · simp [abortOut]
              · simp [abortOut]

theorem arrayLoopG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → StagedOutside st k → s.doc = st.doc →
      PhaseCov st k s (arrayLoopG B f i s k)
  | 0, i, s, k, hbase, hout, hdc => by
      apply phaseCov_notOk
      · simp only [arrayLoopG, invOut_k]; exact Nat.le_refl k
      · simp [arrayLoopG, invOut]
      · simp [arrayLoopG, invOut]
  | f + 1, i, s, k, hbase, hout, hdc => by
      simp only [arrayLoopG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; exact Nat.le_refl k
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x5D := by
                rw [← hdc, ← hq]; exact h2
              rw [h]; decide
            refine ⟨by simp only [okOut_k]; omega, ?_, ?_, pushWord_fst_doc s _⟩
            · intro _; exact outside_succ_of_outside_nonquote hwf hout hnq
            · intro hok j hjA hjK hg
              have hkK : j < k + 1 := by simpa using hjK
              have : j = k := by omega
              subst this
              exact absurd hg (not_guarded_of_nonquote hnq)
          · rw [if_neg h3]
            apply phaseCov_notOk
            · simp only [abortOut_k]; omega
            · simp [abortOut]
            · simp [abortOut]
        · rw [if_neg h2]
          have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
          let rv : FullOut := valueAtG B f
            { base := i.base, depth := i.depth, p := epAt i.base k, k := k + 1,
              ip := epAt i.base (k + 1) } s
          change PhaseCov st k s (if rv.res = .ok then arrayAfterG B f i rv.state rv.k else rv)
          have hchild := valueAtG_cov hwf hB f
            { base := i.base, depth := i.depth, p := epAt i.base k, k := k + 1,
              ip := epAt i.base (k + 1) } s (by show 0 < k + 1; omega) hbase
            (by show epAt i.base k = StagedBodyQuote st k; rw [hq]) hout hdc
          have hle_child : k ≤ rv.k := by simpa using hchild.le
          by_cases hrv : rv.res = .ok
          · rw [if_pos hrv]
            have houtRV : StagedOutside st rv.k := hchild.outside hrv
            have hdcRV : rv.state.doc = st.doc := hchild.doc.trans hdc
            have hchild2 := arrayAfterG_cov hwf hB f i rv.state rv.k hbase houtRV hdcRV
            refine ⟨Nat.le_trans (by omega) hchild2.le, hchild2.outside, ?_, ?_⟩
            · intro hok j hjA hjK hg
              by_cases hlt : j < rv.k
              · exact hchild.covers hrv j hjA hlt hg
              · exact hchild2.covers hok j (by omega) hjK hg
            · exact hchild2.doc.trans (by rw [hdcRV, ← hdc])
          · rw [if_neg hrv]
            exact phaseCov_notOk (by omega) hchild.doc hrv

theorem arrayAfterG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      i.base = stagedBase st → StagedOutside st k → s.doc = st.doc →
      PhaseCov st k s (arrayAfterG B f i s k)
  | 0, i, s, k, hbase, hout, hdc => by
      apply phaseCov_notOk
      · simp only [arrayAfterG, invOut_k]; exact Nat.le_refl k
      · simp [arrayAfterG, invOut]
      · simp [arrayAfterG, invOut]
  | f + 1, i, s, k, hbase, hout, hdc => by
      simp only [arrayAfterG]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]
        apply phaseCov_notOk
        · simp only [invOut_k]; exact Nat.le_refl k
        · simp [invOut]
        · simp [invOut]
      · rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
              (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]
            have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
            have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
              have h : st.doc.getD (StagedBodyQuote st k) 0 = 0x5D := by
                rw [← hdc, ← hq]; exact h2
              rw [h]; decide
            refine ⟨by simp only [okOut_k]; omega, ?_, ?_, pushWord_fst_doc s _⟩
            · intro _; exact outside_succ_of_outside_nonquote hwf hout hnq
            · intro hok j hjA hjK hg
              have hkK : j < k + 1 := by simpa using hjK
              have : j = k := by omega
              subst this
              exact absurd hg (not_guarded_of_nonquote hnq)
          · rw [if_neg h3]
            apply phaseCov_notOk
            · simp only [abortOut_k]; omega
            · simp [abortOut]
            · simp [abortOut]
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]
            apply phaseCov_notOk
            · simp only [invOut_k]; exact Nat.le_refl k
            · simp [invOut]
            · simp [invOut]
          · rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]
              have hq : epAt i.base k = StagedBodyQuote st k := by rw [hbase]; rfl
              have hcomma : st.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
                have h : s.doc.getD (StagedBodyQuote st k) 0 = 0x2C := by
                  by_cases hh : s.doc.getD (StagedBodyQuote st k) 0 = 0x2C
                  · exact hh
                  · exact absurd (by rw [hq]; exact hh) h4
                rwa [← hdc]
              have hnq : st.doc.getD (StagedBodyQuote st k) 0 ≠ 0x22 := by
                rw [hcomma]; decide
              have houtK1 : StagedOutside st (k + 1) :=
                outside_succ_of_outside_nonquote hwf hout hnq
              have hqk1 : epAt i.base (k + 1) = StagedBodyQuote st (k + 1) := by
                rw [hbase]; rfl
              have hdc2 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1.doc = st.doc := by
                rw [pushWord_fst_doc, hdc]
              let rv : FullOut := valueAtG B f
                { base := i.base, depth := i.depth, p := epAt i.base (k + 1), k := k + 2,
                  ip := epAt i.base (k + 2) }
                (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1
              change PhaseCov st k s (if rv.res = .ok then arrayAfterG B f i rv.state rv.k else rv)
              have hchild := valueAtG_cov hwf hB f
                { base := i.base, depth := i.depth, p := epAt i.base (k + 1), k := k + 2,
                  ip := epAt i.base (k + 2) }
                (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                  (epAt i.base k + 1))).1
                (by show 0 < k + 2; omega) hbase
                (by show epAt i.base (k + 1) = StagedBodyQuote st (k + 1); rw [hqk1])
                houtK1 hdc2
              have hle_child : k + 1 ≤ rv.k := by simpa using hchild.le
              by_cases hrv : rv.res = .ok
              · rw [if_pos hrv]
                have houtRV : StagedOutside st rv.k := hchild.outside hrv
                have hdcRV : rv.state.doc = st.doc := hchild.doc.trans hdc2
                have hchild2 := arrayAfterG_cov hwf hB f i rv.state rv.k hbase houtRV hdcRV
                refine ⟨Nat.le_trans (by omega) hchild2.le, hchild2.outside, ?_, ?_⟩
                · intro hok j hjA hjK hg
                  by_cases hj : j = k
                  · subst hj
                    exact absurd hg (not_guarded_of_nonquote hnq)
                  · by_cases hlt : j < rv.k
                    · exact hchild.covers hrv j (by show k + 1 ≤ j; omega) hlt hg
                    · exact hchild2.covers hok j (by omega) hjK hg
                · exact hchild2.doc.trans (by rw [hdcRV, ← hdc])
              · rw [if_neg hrv]
                exact phaseCov_notOk (by omega) (by rw [hchild.doc, hdc2, ← hdc]) hrv
            · rw [if_neg h5]
              apply phaseCov_notOk
              · simp only [abortOut_k]; omega
              · simp [abortOut]
              · simp [abortOut]
end

/-! ## The root check and the parse entry -/

theorem rootCheck_cov {st : Staged} {A : Nat} {i : EntryInput} {s : PhaseState} {r : FullOut}
    (h : PhaseCov st A s r) : PhaseCov st A s (rootCheck i s r) := by
  by_cases hok : r.res = .ok
  · simp only [rootCheck]
    rw [if_pos hok]
    by_cases ht : epAt i.base r.k < i.base.n
    · rw [if_pos ht]
      exact phaseCov_notOk h.le (by rw [invOut_doc]; exact h.doc) (by simp [invOut])
    · rw [if_neg ht]
      exact ⟨h.le, fun _ => h.outside hok, fun _ => h.covers hok,
        by simp [okOut]; exact h.doc⟩
  · simp only [rootCheck]
    rw [if_neg hok]
    exact h

theorem parseValueAtG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) (i : ParseInput) (s : PhaseState)
    (hbase : i.base = stagedBase st) (hout : StagedOutside st i.k) (hdc : s.doc = st.doc) :
    PhaseCov st i.k s (parseValueAtG B i s) := by
  simp only [parseValueAtG]
  by_cases h : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · rw [if_pos h]
    exact valueAtG_cov hwf hB (machineFuel i.base)
      { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1,
        ip := epAt i.base (i.k + 1) } s (by show 0 < i.k + 1; omega) hbase
      (by show epAt i.base i.k = StagedBodyQuote st i.k; rw [hbase]; rfl) hout hdc
  · rw [if_neg h]
    apply phaseCov_notOk
    · simp only [invOut_k]; exact Nat.le_refl i.k
    · simp [invOut]
    · simp [invOut]

theorem walkG_cov {st : Staged} (hwf : StagedWellFormed st) {B : BodyStep}
    (hB : BodyProps st B) (i : EntryInput) (s : PhaseState)
    (hbase : i.base = stagedBase st) (hdc : s.doc = st.doc) :
    PhaseCov st 0 s (walkG B i s) := by
  simp only [walkG]
  exact rootCheck_cov (parseValueAtG_cov hwf hB { base := i.base, depth := 0, k := 0 } s
    hbase (outside_zero hwf) hdc)

theorem pinnedWalk_covers {st : Staged} (hwf : StagedWellFormed st) (hany : st.anyHi = true)
    (hok : (pinnedWalk st).res = .ok) :
    ∀ j, StagedGuarded st j →
      (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = false := by
  intro j hg
  have hval : (armConfig (dispatchArm st.nxp st.anyHi)).validateOnly = true := by
    rw [hany, dispatchArm_true]; rfl
  have hpol : (armConfig (dispatchArm st.nxp st.anyHi)).policy = true := by
    rw [hany, dispatchArm_true]; rfl
  have hB := stagedWalkBody_props hval hpol hany
  have hcov : PhaseCov st 0 (stagedState st) (pinnedWalk st) := by
    simp only [pinnedWalk]
    exact walkG_cov hwf hB
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) rfl rfl
  have hok' : (walkG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)).res = .ok := by
    simpa only [pinnedWalk] using hok
  have hcur := rootCheckG_ok_cursor (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
    (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) hok'
  have hcur' : st.n ≤ StagedBodyQuote st (pinnedWalk st).k := by
    simpa only [pinnedWalk, StagedBodyQuote, stagedEntryInput, stagedBase] using hcur
  have hreal : StagedBodyQuote st j < st.n := guarded_real hwf hg
  have hlt : j < (pinnedWalk st).k := by
    by_cases hjk : j < (pinnedWalk st).k
    · exact hjk
    · exfalso
      have hle : (pinnedWalk st).k ≤ j := Nat.le_of_not_lt hjk
      have hmono : StagedBodyQuote st (pinnedWalk st).k ≤ StagedBodyQuote st j := by
        simpa only [StagedBodyQuote] using epAt_mono hwf hle
      omega
  exact hcov.covers hok j (Nat.zero_le j) hlt hg


#print axioms valueAtG_cov
#print axioms objectLoopG_cov
#print axioms objectKeyG_cov
#print axioms objectAfterG_cov
#print axioms arrayLoopG_cov
#print axioms arrayAfterG_cov
#print axioms rootCheck_cov
#print axioms parseValueAtG_cov
#print axioms walkG_cov
#print axioms stagedWalkBody_props
#print axioms pinnedWalk_covers
#print axioms guarded_real
#print axioms guarded_of_outside_quote
#print axioms quote_of_inside_real

end Zjson.ReleaseFast.Public
