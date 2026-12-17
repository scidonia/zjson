/-
# Public walk repair: the body-step-parameterized walk

The pinned ReleaseFast walk calls the policy-aware body step at its two
string-body points (`valueAt`'s string branch and the object-key body), not the
plain model body step that `walkFull` uses. `walkG` is the model walk with the
body step abstracted: the six mutually recursive functions of
`ModelFull.Containers` and `ModelFull.GapTrailing` with the two
`stringCoreFull` call sites replaced by a parameter `B`. With `B` the plain
body step, `walkG` is `walkFull` (`walkG_core_eq`); with `B` the arm-selected
step that the pinned binary runs, `walkG` is the repaired walk
(`pinnedWalk`).

The lemmas here are the first half of the walk-soundness argument: the
arm-selected body step is the policy step on the staged input
(`stagedWalkBody_eq_policyArmBody`), a body step that does not abort is the
plain body step (`policyBodyFull_of_not_aborted`), and a walk whose body steps
do not abort is the plain walk (`walkG_eq_walkFull_of_not_aborted`, hence
`pinnedWalk_eq_stagedWalk_of_not_aborted`). Coverage — that an accepting policy
walk leaves no refused read body — is the remaining piece.
-/
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ReleaseFast.Public.WalkFacts
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.Stage1.QuoteOpen
import Zjson.ParserProof.Stage1.Defs

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Body
open Zjson.JsonSurface.Writer (packedWord)

/-- A string body step: base geometry, opening and closing positions, the
resulting entry cursor, and the current state. -/
abbrev BodyStep := PhaseInput → Nat → Nat → Nat → PhaseState → FullOut

/-! ## The body-step-parameterized walk -/

mutual
/-- The first-byte dispatch with the string body step abstracted. Identical to
`valueAtFull` except that the string branch runs `B`. -/
def valueAtG (B : BodyStep) : Nat → ValueInput → PhaseState → FullOut
  | 0, i, s => invOut s i.k .unexpectedByte 0
  | f + 1, i, s =>
      let c := s.doc.getD i.p 0
      if i.base.n ≤ i.p then invOut s i.k .unexpectedByte i.p
      else if c = 0x7B then
        if i.depth ≥ i.base.depthLimit then limOut s i.k i.p
        else if (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true then
          objectLoopG B f { base := i.base, depth := i.depth + 1 }
            (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
        else abortOut s i.k (i.p + 1) i.p
      else if c = 0x5B then
        if i.depth ≥ i.base.depthLimit then limOut s i.k i.p
        else if (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true then
          arrayLoopG B f { base := i.base, depth := i.depth + 1 }
            (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
        else abortOut s i.k (i.p + 1) i.p
      else if c = 0x22 then
        B i.base i.p (epAt i.base i.k) (i.k + 1) s
      else if scalarStart c = true then
        if s.count < s.capacity then scalarFull i s
        else abortOut s i.k (i.p + 1) i.p
      else invOut s i.k .unexpectedByte i.p

/-- The object loop with the string body step abstracted. -/
def objectLoopG (B : BodyStep) : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let p := epAt i.base k
      if i.base.n ≤ p then invOut s k .unexpectedByte p
      else if s.doc.getD p 0 = 0x7D then
        if (pushWord s (packedWord TAG_CLOSE_OBJECT p (p + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_OBJECT p (p + 1))).1 (k + 1)
        else abortOut s (k + 1) (p + 1) p
      else if s.doc.getD p 0 ≠ 0x22 then invOut s k .unexpectedByte p
      else objectKeyG B f i s (k + 1) p

/-- One object member with the key body step abstracted. -/
def objectKeyG (B : BodyStep) : Nat → ContainerInput → PhaseState → Nat → Nat → FullOut
  | 0, _, s, k, _ => invOut s k .unexpectedByte 0
  | f + 1, i, s, k, quote =>
      let rb := B i.base quote (epAt i.base k) k s
      let cp := epAt i.base (k + 1)
      if i.base.n ≤ epAt i.base k then invOut s k .unexpectedEnd quote
      else if rb.res = .ok then
        if i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A then
          invOut rb.state rb.k .expectedColon cp
        else if (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true then
          let s2 := (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1
          let vi : ValueInput := { base := i.base, p := epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := epAt i.base (k + 3) }
          let rv := valueAtG B f vi s2
          if rv.res = .ok then objectAfterG B f i rv.state rv.k else rv
        else abortOut rb.state rb.k (cp + 1) cp
      else rb

/-- The object frame's after-value with the string body step abstracted. -/
def objectAfterG (B : BodyStep) : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let a := epAt i.base k
      if i.base.n ≤ a then invOut s k .expectedComma a
      else if s.doc.getD a 0 = 0x7D then
        if (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).1 (k + 1)
        else abortOut s (k + 1) (a + 1) a
      else if s.doc.getD a 0 ≠ 0x2C then invOut s k .expectedComma a
      else if (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true then
        let s2 := (pushWord s (packedWord TAG_COMMA a (a + 1))).1
        let pk := epAt i.base (k + 1)
        if i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22 then
          invOut s2 (k + 1) .unexpectedByte pk
        else objectKeyG B f i s2 (k + 2) pk
      else abortOut s (k + 1) (a + 1) a

/-- The array loop with the string body step abstracted. -/
def arrayLoopG (B : BodyStep) : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let p := epAt i.base k
      if i.base.n ≤ p then invOut s k .unexpectedByte p
      else if s.doc.getD p 0 = 0x5D then
        if (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).1 (k + 1)
        else abortOut s (k + 1) (p + 1) p
      else
        let vi : ValueInput := { base := i.base, p := p, depth := i.depth, k := k + 1, ip := epAt i.base (k + 1) }
        let rv := valueAtG B f vi s
        if rv.res = .ok then arrayAfterG B f i rv.state rv.k else rv

/-- The array frame's after-value with the string body step abstracted. -/
def arrayAfterG (B : BodyStep) : Nat → ContainerInput → PhaseState → Nat → FullOut
  | 0, _, s, k => invOut s k .unexpectedByte 0
  | f + 1, i, s, k =>
      let a := epAt i.base k
      if i.base.n ≤ a then invOut s k .expectedComma a
      else if s.doc.getD a 0 = 0x5D then
        if (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).1 (k + 1)
        else abortOut s (k + 1) (a + 1) a
      else if s.doc.getD a 0 ≠ 0x2C then invOut s k .expectedComma a
      else if (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true then
        let s2 := (pushWord s (packedWord TAG_COMMA a (a + 1))).1
        let vi : ValueInput := { base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) }
        let rv := valueAtG B f vi s2
        if rv.res = .ok then arrayAfterG B f i rv.state rv.k else rv
      else abortOut s (k + 1) (a + 1) a
end

/-- The staged dispatch with the string body step abstracted. -/
def parseValueAtG (B : BodyStep) (i : ParseInput) (s : PhaseState) : FullOut :=
  if i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k) then
    valueAtG B (machineFuel i.base) { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1, ip := epAt i.base (i.k + 1) } s
  else invOut s i.k .unexpectedByte (epAt i.base i.k)

/-- The root walk with the string body step abstracted. -/
def walkG (B : BodyStep) (i : EntryInput) (s : PhaseState) : FullOut :=
  rootCheck i s (parseValueAtG B { base := i.base, depth := 0, k := 0 } s)

/-! ## The plain body step recovers `walkFull` -/

/-- The plain model body step as a `B`. -/
def coreBody : BodyStep := fun base q c k s => stringCoreFull base q c k s

mutual
theorem valueAtG_core_eq : ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
    valueAtG coreBody f i s = valueAtFull f i s
  | 0, i, s => by simp only [valueAtG, valueAtFull]
  | f + 1, i, s => by
      simp only [valueAtG, valueAtFull, coreBody]
      simp only [valueAtG_core_eq f, objectLoopG_core_eq f, arrayLoopG_core_eq f]

theorem objectLoopG_core_eq : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    objectLoopG coreBody f i s k = objectLoopFull f i s k
  | 0, i, s, k => by simp only [objectLoopG, objectLoopFull]
  | f + 1, i, s, k => by
      simp only [objectLoopG, objectLoopFull, coreBody]
      simp only [objectKeyG_core_eq f]

theorem objectKeyG_core_eq : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
    objectKeyG coreBody f i s k quote = objectKeyFull f i s k quote
  | 0, i, s, k, q => by simp only [objectKeyG, objectKeyFull]
  | f + 1, i, s, k, q => by
      simp only [objectKeyG, objectKeyFull, coreBody]
      simp only [valueAtG_core_eq f, objectAfterG_core_eq f]

theorem objectAfterG_core_eq : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    objectAfterG coreBody f i s k = objectAfterFull f i s k
  | 0, i, s, k => by simp only [objectAfterG, objectAfterFull]
  | f + 1, i, s, k => by
      simp only [objectAfterG, objectAfterFull, coreBody]
      simp only [objectKeyG_core_eq f]

theorem arrayLoopG_core_eq : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    arrayLoopG coreBody f i s k = arrayLoopFull f i s k
  | 0, i, s, k => by simp only [arrayLoopG, arrayLoopFull]
  | f + 1, i, s, k => by
      simp only [arrayLoopG, arrayLoopFull, coreBody]
      simp only [valueAtG_core_eq f, arrayAfterG_core_eq f]

theorem arrayAfterG_core_eq : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    arrayAfterG coreBody f i s k = arrayAfterFull f i s k
  | 0, i, s, k => by simp only [arrayAfterG, arrayAfterFull]
  | f + 1, i, s, k => by
      simp only [arrayAfterG, arrayAfterFull, coreBody]
      simp only [valueAtG_core_eq f, arrayAfterG_core_eq f]
end

/-- With the plain body step the parameterized walk is the model walk. -/
theorem walkG_core_eq (i : EntryInput) (s : PhaseState) :
    walkG coreBody i s = walkFull i s := by
  simp only [walkG, walkFull, parseValueAtG, parseValueAtFull, coreBody,
    valueAtG_core_eq]

/-! ## Staged geometry and the guard vocabulary -/

/-- The staged geometry the coverage argument reads: the document is exactly the
logical bytes, the entry array is the stage-1 array, and every document byte is
a byte. -/
def StagedWellFormed (st : Staged) : Prop :=
  st.doc.length = st.n ∧ st.ep = entryArray st.doc st.n ∧
    (∀ j, j < st.n → st.doc.getD j 0 < 256)

/-- The entry's classifier carry is outside a string. -/
def StagedOutside (st : Staged) (j : Nat) : Prop :=
  (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st j)).inside = false

/-- A read entry that is an opening quote outside a string. -/
def StagedGuarded (st : Staged) (j : Nat) : Prop :=
  j < st.ep.length ∧ StagedOutside st j ∧
    st.doc.getD (StagedBodyQuote st j) 0 = 0x22

/-- The policy scan of the entry's body finds no noncharacter. -/
def StagedBodySafe (st : Staged) (j : Nat) : Prop :=
  (policyScan st.doc (StagedBodyQuote st j) (StagedBodyClose st j)).nonchar = false

theorem stagedWellFormed_of_staged {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    StagedWellFormed st := by
  obtain ⟨hdoc, hep, -, hbytes⟩ := stagedBodyFields hpre hrun
  exact ⟨hdoc, hep, hbytes⟩

/-! ## Model entries are stage-1 positions -/

/-- The staged opening position is the stage-1 position list's entry. -/
theorem stagedQuote_eq_stage1 {st : Staged} (hwf : StagedWellFormed st) (k : Nat) :
    StagedBodyQuote st k = (stage1Positions (docU8 st.doc st.n)).getD k st.n := by
  obtain ⟨hdoc, hep, -⟩ := hwf
  unfold StagedBodyQuote
  rw [modelEpAt_eq_stage1_epAt st k]
  rw [show Stage1.epAt st.ep st.n k = Stage1.epAt (entryArray st.doc st.n) st.n k
    from by rw [hep]]
  rw [entryArray_epAt_eq_stage1 st.doc st.n k hdoc]

/-- The staged closing position is the stage-1 position list's successor. -/
theorem stagedClose_eq_stage1 {st : Staged} (hwf : StagedWellFormed st) (k : Nat) :
    StagedBodyClose st k = (stage1Positions (docU8 st.doc st.n)).getD (k + 1) st.n := by
  obtain ⟨hdoc, hep, -⟩ := hwf
  unfold StagedBodyClose
  rw [modelEpAt_eq_stage1_epAt st (k + 1)]
  rw [show Stage1.epAt st.ep st.n (k + 1) =
      Stage1.epAt (entryArray st.doc st.n) st.n (k + 1) from by rw [hep]]
  rw [entryArray_epAt_eq_stage1 st.doc st.n (k + 1) hdoc]

/-! ## Byte and quote helpers on the staged document -/

private theorem padded_getD_zero {bs : List UInt8} {p : Nat} (hp : bs.length ≤ p) :
    (padded bs).getD p 0 = 0 := by
  unfold padded
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  rw [List.getElem?_replicate]
  by_cases h : p - bs.length < 64 * blocksOf bs.length - bs.length
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

/-- A position's byte is a quote exactly when the stage-1 classifier reads a
quote byte, including the padded sentinel positions (both sides false). -/
theorem isQuoteB_stagedQuote_iff {st : Staged} (hwf : StagedWellFormed st) (j : Nat) :
    IsQuoteB (alignByte (docU8 st.doc st.n) (StagedBodyQuote st j)) = true ↔
      st.doc.getD (StagedBodyQuote st j) 0 = 0x22 := by
  obtain ⟨hdoc, -, hbytes⟩ := hwf
  by_cases hp : StagedBodyQuote st j < st.n
  · exact isQuoteB_alignByte_of_doc (by omega) hp (hbytes _ hp)
  · have hlen : (docU8 st.doc st.n).length ≤ StagedBodyQuote st j := by
      rw [docU8_length_eq st.doc st.n (by omega)]
      exact Nat.le_of_not_lt hp
    constructor
    · intro h
      have hb0 : alignByte (docU8 st.doc st.n) (StagedBodyQuote st j) = 0 := by
        unfold alignByte
        exact padded_getD_zero hlen
      rw [hb0] at h
      simp [IsQuoteB] at h
    · intro h
      have hzero : st.doc.getD (StagedBodyQuote st j) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hzero] at h
      exact absurd h (by decide)

/-- The position list is nondecreasing, hence so is the entry position. -/
theorem stagedPos_getD_le {st : Staged} (hwf : StagedWellFormed st) (m : Nat) :
    (stage1Positions (docU8 st.doc st.n)).getD m st.n ≤ st.n := by
  by_cases hm : m < (stage1Positions (docU8 st.doc st.n)).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    exact Nat.le_of_lt (stage1Positions_docU8_lt st.doc st.n (List.getElem_mem hm))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.le_refl st.n

theorem stagedPos_getD_mono {st : Staged} (hwf : StagedWellFormed st) {j k : Nat}
    (hjk : j ≤ k) :
    (stage1Positions (docU8 st.doc st.n)).getD j st.n ≤
      (stage1Positions (docU8 st.doc st.n)).getD k st.n := by
  by_cases hk : k < (stage1Positions (docU8 st.doc st.n)).length
  · have hj : j < (stage1Positions (docU8 st.doc st.n)).length := Nat.lt_of_le_of_lt hjk hk
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · have hlt' : (stage1Positions (docU8 st.doc st.n)).getD j st.n <
          (stage1Positions (docU8 st.doc st.n)).getD k st.n := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.Pairwise.rel_getElem_of_lt hj hk (stage1Positions_pairwise _) hlt
      exact Nat.le_of_lt hlt'
    · rw [heq]
      exact Nat.le_refl _
  · have hkge : (stage1Positions (docU8 st.doc st.n)).length ≤ k := Nat.le_of_not_lt hk
    have hgetk : (stage1Positions (docU8 st.doc st.n)).getD k st.n = st.n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hkge]
      rfl
    rw [hgetk]
    exact stagedPos_getD_le hwf j

/-- Entry positions are nondecreasing. -/
theorem epAt_mono {st : Staged} (hwf : StagedWellFormed st) {j k : Nat} (hjk : j ≤ k) :
    epAt (stagedBase st) j ≤ epAt (stagedBase st) k := by
  have hj := stagedQuote_eq_stage1 hwf j
  have hk := stagedQuote_eq_stage1 hwf k
  show StagedBodyQuote st j ≤ StagedBodyQuote st k
  rw [hj, hk]
  exact stagedPos_getD_mono hwf hjk

/-- An accepting parameterized walk's cursor is past every real entry. -/
theorem rootCheckG_ok_cursor (B : BodyStep) (i : EntryInput) (s : PhaseState)
    (h : (walkG B i s).res = .ok) :
    i.base.n ≤ epAt i.base (walkG B i s).k := by
  unfold walkG rootCheck at h ⊢
  by_cases hr : (parseValueAtG B { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h ⊢
    by_cases ht : epAt i.base (parseValueAtG B { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos ht] at h
      exact absurd h (by simp [invOut])
    · rw [if_neg ht]
      exact Nat.le_of_not_lt ht
  · rw [if_neg hr] at h
    exact absurd h hr

/-! ## A body-ok policy step is clean and equal -/

theorem policyBodyFull_eq_stringCoreFull_of_nonchar_false
    {base : PhaseInput} {s : PhaseState} {quote close k : Nat}
    (h : (policyScan s.doc quote close).nonchar = false) :
    policyBodyFull base quote close k s = stringCoreFull base quote close k s := by
  unfold policyBodyFull stringCoreFull
  by_cases hc : close < base.n
  · rw [if_pos hc, if_pos hc]
    cases hb : ModelFull.bodyVerdict s.doc quote close with
    | some x => rfl
    | none =>
        rw [if_neg (by rw [h]; decide)]
  · rw [if_neg hc, if_neg hc]

theorem policyBodyFull_nonchar_false_of_ok
    {base : PhaseInput} {s : PhaseState} {quote close k : Nat}
    (h : (policyBodyFull base quote close k s).res = .ok) :
    (policyScan s.doc quote close).nonchar = false := by
  unfold policyBodyFull at h
  by_cases hc : close < base.n
  · rw [if_pos hc] at h
    cases hb : ModelFull.bodyVerdict s.doc quote close with
    | some x =>
        rw [hb] at h
        simp [invOut] at h
    | none =>
        rw [hb] at h
        by_cases hn : (policyScan s.doc quote close).nonchar = true
        · rw [if_pos hn] at h
          simp [abortOut] at h
        · simpa using hn
  · rw [if_neg hc] at h
    simp [invOut] at h

/-! ## The arm-selected staged body step -/

/-- The body step the pinned walk runs at a string body, on the walk's evolving
state: the policy step when the compiled validate-only/policy flags and the
runtime `any_hi` gate select it, else the plain model step. -/
def stagedWalkBody (st : Staged) (cfg : WalkConfig) (base : PhaseInput)
    (quote close k : Nat) (s : PhaseState) : FullOut :=
  if (cfg.validateOnly && cfg.policy && st.anyHi) = true then
    policyBodyFull base quote close k s
  else stringCoreFull base quote close k s

/-- The repaired walk: the parameterized walk with the arm-selected staged body
step, over the staged geometry and initial state. -/
def pinnedWalk (st : Staged) : FullOut :=
  walkG (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
    (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
    (stagedState st)

/-- On the staged input the arm-selected staged body step is exactly the
pinned arm's body step. -/
theorem stagedWalkBody_eq_policyArmBody (st : Staged) (cfg : WalkConfig)
    (quote close k : Nat) :
    stagedWalkBody st cfg (stagedBase st) quote close k (stagedState st)
      = policyArmBody cfg st quote close k := by
  simp [stagedWalkBody, policyArmBody]

/-! ## A non-aborting body step is the plain body step -/

/-- The policy body step, when it does not abort, is the plain body step: its
only abort branches are the noncharacter scan and the failed push, and
otherwise the two definitions agree field for field. -/
theorem policyBodyFull_of_not_aborted {base : PhaseInput} {quote close k : Nat}
    {s : PhaseState}
    (h : (policyBodyFull base quote close k s).res ≠ .aborted) :
    policyBodyFull base quote close k s = stringCoreFull base quote close k s := by
  unfold policyBodyFull stringCoreFull
  by_cases hc : close < base.n
  · rw [if_pos hc, if_pos hc]
    cases hb : ModelFull.bodyVerdict s.doc quote close with
    | some x => rfl
    | none =>
        by_cases hn : (policyScan s.doc quote close).nonchar = true
        · exfalso
          exact h (by simp [policyBodyFull, hc, hn, hb, abortOut])
        · rw [if_neg hn]
  · rw [if_neg hc, if_neg hc]

/-- The arm-selected staged body step, when it does not abort, is the plain
body step. -/
theorem stagedWalkBody_of_not_aborted {st : Staged} {cfg : WalkConfig}
    {base : PhaseInput} {quote close k : Nat} {s : PhaseState}
    (h : (stagedWalkBody st cfg base quote close k s).res ≠ .aborted) :
    stagedWalkBody st cfg base quote close k s = stringCoreFull base quote close k s := by
  unfold stagedWalkBody at h ⊢
  by_cases hg : (cfg.validateOnly && cfg.policy && st.anyHi) = true
  · rw [if_pos hg] at h ⊢
    exact policyBodyFull_of_not_aborted h
  · rw [if_neg hg] at h ⊢

/-- The arm-selected staged body step either is the plain body step or aborts. -/
theorem policyBodyFull_eq_or_aborted (base : PhaseInput) (quote close k : Nat)
    (s : PhaseState) :
    policyBodyFull base quote close k s = stringCoreFull base quote close k s ∨
      (policyBodyFull base quote close k s).res = .aborted := by
  by_cases h : (policyBodyFull base quote close k s).res = .aborted
  · exact Or.inr h
  · exact Or.inl (policyBodyFull_of_not_aborted h)

theorem stagedWalkBody_eq_or_aborted (st : Staged) (cfg : WalkConfig)
    (base : PhaseInput) (quote close k : Nat) (s : PhaseState) :
    stagedWalkBody st cfg base quote close k s = stringCoreFull base quote close k s ∨
      (stagedWalkBody st cfg base quote close k s).res = .aborted := by
  by_cases h : (stagedWalkBody st cfg base quote close k s).res = .aborted
  · exact Or.inr h
  · exact Or.inl (stagedWalkBody_of_not_aborted h)

/-! ## A non-aborting walk is the plain walk -/

mutual
theorem valueAtG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
      valueAtG B f i s = valueAtFull f i s ∨
        (valueAtG B f i s).res = .aborted
  | 0, i, s => by simp only [valueAtG, valueAtFull]; simp
  | f + 1, i, s => by
      simp only [valueAtG, valueAtFull]
      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; try rw [if_neg h3]
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · rw [if_pos h4]; try rw [if_pos h4]
              exact objectLoopG_abort_eq B hB f _ _ _
            · rw [if_neg h4]; (try rw [if_neg h4]); simp
        · rw [if_neg h2]; try rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]; try rw [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h6]; (try rw [if_pos h6]); simp
            · rw [if_neg h6]; try rw [if_neg h6]
              by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · rw [if_pos h7]; try rw [if_pos h7]
                exact arrayLoopG_abort_eq B hB f _ _ _
              · rw [if_neg h7]; (try rw [if_neg h7]); simp
          · rw [if_neg h5]; try rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]; try rw [if_pos h8]
              exact hB i.base i.p (epAt i.base i.k) (i.k + 1) s
            · rw [if_neg h8]; try rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]; try rw [if_pos h9]
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10]; (try rw [if_pos h10]); simp
                · rw [if_neg h10]; (try rw [if_neg h10]); simp
              · rw [if_neg h9]; (try rw [if_neg h9]); simp

theorem objectLoopG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      objectLoopG B f i s k = objectLoopFull f i s k ∨
        (objectLoopG B f i s k).res = .aborted
  | 0, i, s, k => by simp only [objectLoopG, objectLoopFull]; simp
  | f + 1, i, s, k => by
      simp only [objectLoopG, objectLoopFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; (try rw [if_neg h3]); simp
        · rw [if_neg h2]; try rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]; (try rw [if_pos h4]); simp
          · rw [if_neg h4]; try rw [if_neg h4]
            exact objectKeyG_abort_eq B hB f i s (k + 1) (epAt i.base k)

theorem objectKeyG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat),
      objectKeyG B f i s k quote = objectKeyFull f i s k quote ∨
        (objectKeyG B f i s k quote).res = .aborted
  | 0, i, s, k, q => by simp only [objectKeyG, objectKeyFull]; simp
  | f + 1, i, s, k, quote => by
      simp only [objectKeyG, objectKeyFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : (B i.base quote (epAt i.base k) k s).res = .ok
        · have hrb : B i.base quote (epAt i.base k) k s
              = stringCoreFull i.base quote (epAt i.base k) k s := by
            rcases hB i.base quote (epAt i.base k) k s with h | h
            · exact h
            · rw [h] at h2; simp at h2
          rw [hrb] at h2 ⊢
          rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : i.base.n ≤ epAt i.base (k + 1) ∨
              s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x3A
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; try rw [if_neg h3]
            by_cases h4 : (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                (packedWord TAG_COLON (epAt i.base (k + 1))
                  (epAt i.base (k + 1) + 1))).2 = true
            · rw [if_pos h4]; try rw [if_pos h4]
              by_cases h5 : (valueAtG B f
                  { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                    k := k + 3, ip := epAt i.base (k + 3) }
                  (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                    (packedWord TAG_COLON (epAt i.base (k + 1))
                      (epAt i.base (k + 1) + 1))).1).res = .ok
              · have hrv : valueAtG B f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1
                    = valueAtFull f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1 := by
                  rcases valueAtG_abort_eq B hB f
                    { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                      k := k + 3, ip := epAt i.base (k + 3) }
                    (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                      (packedWord TAG_COLON (epAt i.base (k + 1))
                        (epAt i.base (k + 1) + 1))).1 with h | h
                  · exact h
                  · rw [h] at h5; simp at h5
                rw [hrv] at h5 ⊢
                rw [if_pos h5]; try rw [if_pos h5]
                exact objectAfterG_abort_eq B hB f i _ _
              · rcases valueAtG_abort_eq B hB f
                  { base := i.base, p := epAt i.base (k + 2), depth := i.depth,
                    k := k + 3, ip := epAt i.base (k + 3) }
                  (pushWord (stringCoreFull i.base quote (epAt i.base k) k s).state
                    (packedWord TAG_COLON (epAt i.base (k + 1))
                      (epAt i.base (k + 1) + 1))).1 with h | h
                · rw [h] at h5 ⊢
                  rw [if_neg h5]; try rw [if_neg h5]
                  simp
                · rw [if_neg h5]
                  exact Or.inr h
            · rw [if_neg h4]; (try rw [if_neg h4]); simp
        · rcases hB i.base quote (epAt i.base k) k s with h | h
          · rw [h] at h2 ⊢
            rw [if_neg h2]; try rw [if_neg h2]
            simp
          · rw [if_neg h2]
            exact Or.inr h

theorem objectAfterG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      objectAfterG B f i s k = objectAfterFull f i s k ∨
        (objectAfterG B f i s k).res = .aborted
  | 0, i, s, k => by simp only [objectAfterG, objectAfterFull]; simp
  | f + 1, i, s, k => by
      simp only [objectAfterG, objectAfterFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; (try rw [if_neg h3]); simp
        · rw [if_neg h2]; try rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]; (try rw [if_pos h4]); simp
          · rw [if_neg h4]; try rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
              (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]; try rw [if_pos h5]
              by_cases h6 : i.base.n ≤ epAt i.base (k + 1) ∨
                  s.doc.getD (epAt i.base (k + 1)) 0 ≠ 0x22
              · rw [if_pos h6]; (try rw [if_pos h6]); simp
              · rw [if_neg h6]; try rw [if_neg h6]
                exact objectKeyG_abort_eq B hB f i _ (k + 2) (epAt i.base (k + 1))
            · rw [if_neg h5]; (try rw [if_neg h5]); simp

theorem arrayLoopG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      arrayLoopG B f i s k = arrayLoopFull f i s k ∨
        (arrayLoopG B f i s k).res = .aborted
  | 0, i, s, k => by simp only [arrayLoopG, arrayLoopFull]; simp
  | f + 1, i, s, k => by
      simp only [arrayLoopG, arrayLoopFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; (try rw [if_neg h3]); simp
        · rw [if_neg h2]; try rw [if_neg h2]
          by_cases h4 : (valueAtG B f
              { base := i.base, p := epAt i.base k, depth := i.depth,
                k := k + 1, ip := epAt i.base (k + 1) } s).res = .ok
          · have hrv : valueAtG B f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s
                = valueAtFull f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s := by
              rcases valueAtG_abort_eq B hB f
                { base := i.base, p := epAt i.base k, depth := i.depth,
                  k := k + 1, ip := epAt i.base (k + 1) } s with h | h
              · exact h
              · rw [h] at h4; simp at h4
            rw [hrv] at h4 ⊢
            rw [if_pos h4]; try rw [if_pos h4]
            exact arrayAfterG_abort_eq B hB f i _ _
          · rcases valueAtG_abort_eq B hB f
              { base := i.base, p := epAt i.base k, depth := i.depth,
                k := k + 1, ip := epAt i.base (k + 1) } s with h | h
            · rw [h] at h4 ⊢
              rw [if_neg h4]; try rw [if_neg h4]
              simp
            · rw [if_neg h4]
              exact Or.inr h

theorem arrayAfterG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted) :
    ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
      arrayAfterG B f i s k = arrayAfterFull f i s k ∨
        (arrayAfterG B f i s k).res = .aborted
  | 0, i, s, k => by simp only [arrayAfterG, arrayAfterFull]; simp
  | f + 1, i, s, k => by
      simp only [arrayAfterG, arrayAfterFull]
      by_cases h1 : i.base.n ≤ epAt i.base k
      · rw [if_pos h1]; (try rw [if_pos h1]); simp
      · rw [if_neg h1]; try rw [if_neg h1]
        by_cases h2 : s.doc.getD (epAt i.base k) 0 = 0x5D
        · rw [if_pos h2]; try rw [if_pos h2]
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY (epAt i.base k)
            (epAt i.base k + 1))).2 = true
          · rw [if_pos h3]; (try rw [if_pos h3]); simp
          · rw [if_neg h3]; (try rw [if_neg h3]); simp
        · rw [if_neg h2]; try rw [if_neg h2]
          by_cases h4 : s.doc.getD (epAt i.base k) 0 ≠ 0x2C
          · rw [if_pos h4]; (try rw [if_pos h4]); simp
          · rw [if_neg h4]; try rw [if_neg h4]
            by_cases h5 : (pushWord s (packedWord TAG_COMMA (epAt i.base k)
              (epAt i.base k + 1))).2 = true
            · rw [if_pos h5]; try rw [if_pos h5]
              by_cases h6 : (valueAtG B f
                  { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                    k := k + 2, ip := epAt i.base (k + 2) }
                  (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                    (epAt i.base k + 1))).1).res = .ok
              · have hrv : valueAtG B f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1
                    = valueAtFull f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1 := by
                  rcases valueAtG_abort_eq B hB f
                    { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                      k := k + 2, ip := epAt i.base (k + 2) }
                    (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                      (epAt i.base k + 1))).1 with h | h
                  · exact h
                  · rw [h] at h6; simp at h6
                rw [hrv] at h6 ⊢
                rw [if_pos h6]; try rw [if_pos h6]
                exact arrayAfterG_abort_eq B hB f i _ _
              · rcases valueAtG_abort_eq B hB f
                  { base := i.base, p := epAt i.base (k + 1), depth := i.depth,
                    k := k + 2, ip := epAt i.base (k + 2) }
                  (pushWord s (packedWord TAG_COMMA (epAt i.base k)
                    (epAt i.base k + 1))).1 with h | h
                · rw [h] at h6 ⊢
                  rw [if_neg h6]; try rw [if_neg h6]
                  simp
                · rw [if_neg h6]
                  exact Or.inr h
            · rw [if_neg h5]; (try rw [if_neg h5]); simp
end

/-- The staged dispatch is the plain dispatch unless it aborts. -/
theorem parseValueAtG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted)
    (i : ParseInput) (s : PhaseState) :
    parseValueAtG B i s = parseValueAtFull i s ∨
      (parseValueAtG B i s).res = .aborted := by
  simp only [parseValueAtG, parseValueAtFull]
  by_cases h : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · rw [if_pos h, if_pos h]
    exact valueAtG_abort_eq B hB (machineFuel i.base) _ s
  · rw [if_neg h, if_neg h]; simp

/-- The parameterized walk is the plain walk unless it aborts. -/
theorem walkG_abort_eq (B : BodyStep)
    (hB : ∀ base quote close k s,
      B base quote close k s = stringCoreFull base quote close k s ∨
        (B base quote close k s).res = .aborted)
    (i : EntryInput) (s : PhaseState) :
    walkG B i s = walkFull i s ∨ (walkG B i s).res = .aborted := by
  simp only [walkG, walkFull, rootCheck]
  rcases parseValueAtG_abort_eq B hB { base := i.base, depth := 0, k := 0 } s with h | h
  · rw [h]; simp
  · by_cases hr : (parseValueAtG B { base := i.base, depth := 0, k := 0 } s).res = .ok
    · rw [hr] at h; simp at h
    · rw [if_neg hr]; exact Or.inr h

/-- An accepting or rejecting (non-aborting) repaired walk is exactly the model
walk at the staged input, hence `stagedWalk`. -/
theorem pinnedWalk_eq_stagedWalk_of_not_aborted {st : Staged}
    (h : (pinnedWalk st).res ≠ .aborted) : pinnedWalk st = stagedWalk st := by
  unfold pinnedWalk stagedWalk
  rcases walkG_abort_eq (stagedWalkBody st (armConfig (dispatchArm st.nxp st.anyHi)))
      (fun base quote close k s =>
        stagedWalkBody_eq_or_aborted st (armConfig (dispatchArm st.nxp st.anyHi))
          base quote close k s)
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st)
    with heq | hab
  · exact heq
  · exact absurd hab h

end Zjson.ReleaseFast.Public

#print axioms Zjson.ReleaseFast.Public.valueAtG_core_eq
#print axioms Zjson.ReleaseFast.Public.walkG_core_eq
#print axioms Zjson.ReleaseFast.Public.policyBodyFull_of_not_aborted
#print axioms Zjson.ReleaseFast.Public.policyBodyFull_nonchar_false_of_ok
#print axioms Zjson.ReleaseFast.Public.walkG_abort_eq
#print axioms Zjson.ReleaseFast.Public.pinnedWalk_eq_stagedWalk_of_not_aborted
#print axioms Zjson.ReleaseFast.Public.epAt_mono
#print axioms Zjson.ReleaseFast.Public.rootCheckG_ok_cursor
