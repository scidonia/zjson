import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Body.NoncharByte
import LeanLLVM.JSON.Refinement.JsonEscapeSpec

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open Classical
open Zjson.ParserProof
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Public

noncomputable section

/-- Outcome of one allocation site: either it returned memory, or it was
exhausted. The two sites of `StageRun` are recorded independently. -/
inductive AllocOutcome where
  | sufficient
  | exhausted
deriving Repr, DecidableEq

/-- The runtime observations a public execution carries. `adapterAlloc` and
`stagingAlloc` are the two allocation sites of `StageRun`; `xp`/`nxp` are the
escape list and its used prefix (constrained only by `nxple`, since the
compiled escape-list build is not modeled); `noncharHi` is the noncharacter
prefilter carry: at a produced runtime it is the modeled candidate-byte helper,
while an arbitrary runtime may carry any value. -/
structure RuntimeState where
  adapterAlloc : AllocOutcome
  stagingAlloc : AllocOutcome
  xp : List Nat
  nxp : Nat
  noncharHi : Bool
  nxple : nxp ≤ xp.length

/-- The staged payload built from the input and the runtime observations. Its
nine `StageRun.staged` premises are discharged from the guard facts and the
carried observations. -/
def stagedOf (a : AdapterInput) (rt : RuntimeState) : Staged :=
  { n := a.n, doc := a.data.take a.n, win := paddedWindow a.data a.n,
    ep := entryArray (a.data.take a.n) a.n,
    xp := rt.xp, nxp := rt.nxp, asciiOk := asciiDocument a.data a.n,
    noncharHi := rt.noncharHi,
    anyHi := (!asciiDocument a.data a.n && rt.noncharHi),
    capacity := a.maxTokens, depthLimit := a.maxDepth }

/-- The deterministic staging outcome of the pinned call, walking the
`StageRun` branch order. -/
def stageOutcomeOf (a : AdapterInput) (rt : RuntimeState) : StageOutcome :=
  if h1 : ¬ adapterCheckPasses a then .adapterInputTooLong a.n
  else if h2 : ¬ capGuardPasses a then .adapterCapGuard
  else if rt.adapterAlloc = .exhausted then .adapterNoMemory
  else if h3 : ¬ fallbackPasses a then .capacityFallback
  else if h4 : ¬ stagingCheckPasses a then .stagingInputTooLong a.n
  else if HasBOMB (bytesOf (a.data.take a.n)) = true then .byteOrderMark
  else if h5 : ¬ allocPasses a then .allocOverflow
  else if rt.stagingAlloc = .exhausted then .allocFail
  else if utf8Ok (a.data.take a.n) = false then .badUtf8 a.n
  else .staged (stagedOf a rt)

/-- Every value `stageOutcomeOf` returns satisfies the staging relation: the
outcome is forced, not chosen. -/
theorem stageRun_stageOutcomeOf (a : AdapterInput) (rt : RuntimeState) :
    StageRun a (stageOutcomeOf a rt) := by
  unfold stageOutcomeOf
  split
  · next h1 => exact StageRun.adapterInputTooLong h1
  · next h1 =>
    split
    · next h2 => exact StageRun.adapterCapGuard (Classical.not_not.mp h1) h2
    · next h2 =>
      split
      · next hm =>
        exact StageRun.adapterNoMemory (Classical.not_not.mp h1) (Classical.not_not.mp h2)
      · next hm =>
        split
        · next h3 =>
          exact StageRun.capacityFallback (Classical.not_not.mp h1) (Classical.not_not.mp h2) h3
        · next h3 =>
          split
          · next h4 =>
            exact StageRun.stagingInputTooLong (Classical.not_not.mp h1)
              (Classical.not_not.mp h2) (Classical.not_not.mp h3) h4
          · next h4 =>
            split
            · next hb =>
              exact StageRun.byteOrderMark (Classical.not_not.mp h1)
                (Classical.not_not.mp h2) (Classical.not_not.mp h3)
                (Classical.not_not.mp h4) hb
            · next hb =>
              split
              · next h5 =>
                exact StageRun.allocOverflow (Classical.not_not.mp h1)
                  (Classical.not_not.mp h2) (Classical.not_not.mp h3)
                  (Classical.not_not.mp h4)
                  (by cases h : HasBOMB (bytesOf (a.data.take a.n)) <;> simp_all) h5
              · next h5 =>
                split
                · next hs =>
                  exact StageRun.allocFail (Classical.not_not.mp h1)
                    (Classical.not_not.mp h2) (Classical.not_not.mp h3)
                    (Classical.not_not.mp h4)
                    (by cases h : HasBOMB (bytesOf (a.data.take a.n)) <;> simp_all)
                    (Classical.not_not.mp h5)
                · next hs =>
                  split
                  · next hu =>
                    exact StageRun.badUtf8 (Classical.not_not.mp h1)
                      (Classical.not_not.mp h2) (Classical.not_not.mp h3)
                      (Classical.not_not.mp h4)
                      (by cases h : HasBOMB (bytesOf (a.data.take a.n)) <;> simp_all)
                      (Classical.not_not.mp h5) hu
                  · next hu =>
                    exact StageRun.staged (stagedOf a rt)
                      (Classical.not_not.mp h1) (Classical.not_not.mp h2)
                      (Classical.not_not.mp h3) (Classical.not_not.mp h4)
                      (by cases h : HasBOMB (bytesOf (a.data.take a.n)) <;> simp_all)
                      (Classical.not_not.mp h5)
                      (by cases h : utf8Ok (a.data.take a.n) <;> simp_all)
                      rfl rfl rfl rfl rt.nxple rfl rfl rfl rfl

/-- The allocator outcome as the execution stores it: both sites. -/
structure AllocatorOutcome where
  adapter : AllocOutcome
  staging : AllocOutcome
deriving Repr, DecidableEq

/-- Package the two runtime allocation sites as the stored allocator outcome. -/
def RuntimeState.allocator (rt : RuntimeState) : AllocatorOutcome :=
  { adapter := rt.adapterAlloc, staging := rt.stagingAlloc }

/-- One actual public execution: its input, runtime observations, allocator
outcome, staging outcome and returned object. Every derived component is tied
to the input and runtime state by a field equation, so a direct construction
cannot store a disagreeing value. -/
structure Execution where
  input : ByteArray
  runtime : RuntimeState
  allocator : AllocatorOutcome
  allocatorEq : allocator = runtime.allocator
  staging : StageOutcome
  stagingEq : staging = stageOutcomeOf (adapterOf input) runtime
  returned : ByteArray
  returnedEq : returned = nativeObject input

/-- The pinned call's execution at a given input and runtime state. -/
def Execution.ofCall (bs : ByteArray) (rt : RuntimeState) : Execution :=
  { input := bs, runtime := rt, allocator := rt.allocator, allocatorEq := rfl,
    staging := stageOutcomeOf (adapterOf bs) rt, stagingEq := rfl,
    returned := nativeObject bs, returnedEq := rfl }

/-- The execution's own staging outcome induces a `StageRun`; the run is a
theorem about the record, not a field selecting an outcome. -/
theorem Execution.stageRun (e : Execution) :
    StageRun (adapterOf e.input) e.staging := by
  rw [e.stagingEq]
  exact stageRun_stageOutcomeOf _ _

/-- The runtime observations the pinned call produces at an input: both
allocation sites returned memory, the escape list is the escape
specification's positions for the input's bytes with every position used, and
the noncharacter carry is the modeled candidate-byte helper on the document's
logical bytes. -/
def producedRuntime (bs : ByteArray) : RuntimeState :=
  { adapterAlloc := .sufficient,
    stagingAlloc := .sufficient,
    xp := LeanLLVM.Refinement.escapePositions bs.toList,
    nxp := (LeanLLVM.Refinement.escapePositions bs.toList).length,
    noncharHi := twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n),
    nxple := Nat.le_refl _ }

/-- The call produces `rt` at `bs`: the runtime is the one `producedRuntime`
assigns, leaving no further choice. -/
def ProducedRuntime (bs : ByteArray) (rt : RuntimeState) : Prop :=
  rt = producedRuntime bs

/-- The public execution at an input, with its runtime observations produced
rather than supplied. -/
def producedExecution (bs : ByteArray) : Execution :=
  Execution.ofCall bs (producedRuntime bs)

/-- Every input has a produced runtime. -/
theorem producedRuntime_exists (bs : ByteArray) :
    ∃ rt, ProducedRuntime bs rt := by
  exact ⟨producedRuntime bs, rfl⟩

/-- Determinism: the call produces exactly one runtime per input. -/
theorem producedRuntime_unique {bs : ByteArray} {rt₁ rt₂ : RuntimeState}
    (h₁ : ProducedRuntime bs rt₁) (h₂ : ProducedRuntime bs rt₂) :
    rt₁ = rt₂ := by
  change rt₁ = producedRuntime bs at h₁
  change rt₂ = producedRuntime bs at h₂
  rw [h₁, h₂]

/-- The produced runtime exists and is unique. -/
theorem producedRuntime_existsUnique (bs : ByteArray) :
    ∃ rt, ProducedRuntime bs rt ∧ ∀ rt', ProducedRuntime bs rt' → rt' = rt := by
  exact ⟨producedRuntime bs, rfl, fun rt' h => h⟩

/-- The produced runtime's escape list is the escape specification at the
input's bytes. -/
theorem producedRuntime_xp (bs : ByteArray) :
    (producedRuntime bs).xp =
      LeanLLVM.Refinement.escapePositions bs.toList := by
  rfl

/-- The produced runtime uses the whole specified escape list. -/
theorem producedRuntime_nxp (bs : ByteArray) :
    (producedRuntime bs).nxp =
      (LeanLLVM.Refinement.escapePositions bs.toList).length := by
  rfl

/-- The produced runtime's noncharacter carry is the modeled candidate-byte
helper on the document's logical bytes. -/
theorem producedRuntime_noncharHi (bs : ByteArray) :
    (producedRuntime bs).noncharHi =
      twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n) := by
  rfl

/-- The adapter's logical length is its whole byte list, so the helper's
`take n` is the full adapter data. -/
theorem adapterOf_take_n (bs : ByteArray) :
    (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data := by
  simp only [adapterOf, AdapterInput.n]
  exact List.take_length

/-- The produced staged payload's dispatch flag is the pinned expression
`!ascii_doc && tw_has_nonchar_byte(data, n)`, with `ascii_doc` modeled by
`asciiDocument` and the helper by `twHasNoncharByte`. -/
theorem producedStaged_anyHi (bs : ByteArray) :
    (stagedOf (adapterOf bs) (producedRuntime bs)).anyHi =
      (!asciiDocument (adapterOf bs).data (adapterOf bs).n &&
        twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n)) := by
  rfl

/-- Both allocation sites of the produced runtime returned memory. -/
theorem producedRuntime_sites (bs : ByteArray) :
    (producedRuntime bs).adapterAlloc = .sufficient ∧
      (producedRuntime bs).stagingAlloc = .sufficient := by
  exact ⟨rfl, rfl⟩

/-- The produced execution's runtime field is the produced runtime. -/
theorem producedExecution_runtime (bs : ByteArray) :
    (producedExecution bs).runtime = producedRuntime bs := by
  rfl

/-- The produced execution's staging outcome is the pinned call's deterministic
outcome at the produced runtime. -/
theorem producedExecution_staging (bs : ByteArray) :
    (producedExecution bs).staging =
      stageOutcomeOf (adapterOf bs) (producedRuntime bs) := by
  rfl

/-- The produced execution's returned bytes are the pinned call's object. -/
theorem producedExecution_returned (bs : ByteArray) :
    (producedExecution bs).returned = nativeObject bs := by
  rfl

/-- The produced execution's staging outcome is admitted by the staging
relation. -/
theorem producedExecution_stageRun (bs : ByteArray) :
    StageRun (adapterOf bs) (producedExecution bs).staging := by
  exact (producedExecution bs).stageRun

/-- Equal input and runtime state force the same staging outcome. -/
theorem staging_eq_of_input_runtime_eq {e₁ e₂ : Execution}
    (hi : e₁.input = e₂.input) (hr : e₁.runtime = e₂.runtime) :
    e₁.staging = e₂.staging := by
  rw [e₁.stagingEq, e₂.stagingEq, hi, hr]

/-- The record's word observations are the pinned call's words at the same
input. -/
theorem Execution.readWord_eq_call (e : Execution) (k : Nat) :
    readWord e.returned k = readWord (nativeObject e.input) k := by
  rw [e.returnedEq]

/-- The staged payload, if the outcome is staged. -/
def Execution.staged? (e : Execution) : Option Staged :=
  match e.staging with
  | .staged st => some st
  | _ => none

/-- The carried dispatch arm, read at the staged payload's `nxp` and `anyHi`. -/
def Execution.arm? (e : Execution) : Option WalkArm :=
  e.staged?.map (fun st => dispatchArm st.nxp st.anyHi)

/-- The status word, low byte. -/
def Execution.status (e : Execution) : Nat :=
  (readWord e.returned 0 &&& 0xFF).toNat

/-- The `i`-th record word. -/
def Execution.record (e : Execution) (i : Nat) : Nat :=
  (readWord e.returned (recordOffset i)).toNat

/-- The first `count` record words. -/
def Execution.records (e : Execution) (count : Nat) : List Nat :=
  (List.range count).map (fun i => e.record i)

/-- The returned extent in bytes. -/
def Execution.extent (e : Execution) : Nat :=
  e.returned.size

/-- The payload is `some st` exactly on the staged outcome. -/
theorem Execution.staged?_eq_some_iff (e : Execution) (st : Staged) :
    e.staged? = some st ↔ e.staging = .staged st := by
  cases h : e.staging <;> simp [Execution.staged?, h]

/-- A staged execution induces the corresponding `StageRun`. -/
theorem Execution.stageRun_of_staged? (e : Execution) {st : Staged}
    (h : e.staged? = some st) :
    StageRun (adapterOf e.input) (.staged st) := by
  have hs : e.staging = .staged st := (e.staged?_eq_some_iff st).mp h
  rw [← hs]
  exact e.stageRun

/-- The carried dispatch arm at the staged payload. -/
theorem Execution.arm?_eq (e : Execution) {st : Staged}
    (h : e.staged? = some st) :
    e.arm? = some (dispatchArm st.nxp st.anyHi) := by
  unfold Execution.arm?
  rw [h]
  rfl

/-- The status word is the pinned call's status word. -/
theorem Execution.status_eq_call (e : Execution) :
    e.status = (readWord (nativeObject e.input) 0 &&& 0xFF).toNat := by
  unfold Execution.status
  rw [e.returnedEq]

/-- The `i`-th record word is the pinned call's. -/
theorem Execution.record_eq_call (e : Execution) (i : Nat) :
    e.record i = (readWord (nativeObject e.input) (recordOffset i)).toNat := by
  unfold Execution.record
  rw [e.returnedEq]

/-- The full record list is the pinned call's. -/
theorem Execution.records_eq_call (e : Execution) (count : Nat) :
    e.records count =
      (List.range count).map
        (fun i => (readWord (nativeObject e.input) (recordOffset i)).toNat) := by
  simp [Execution.records, Execution.record_eq_call]

/-- The extent is the pinned object's size. -/
theorem Execution.extent_eq_call (e : Execution) :
    e.extent = (nativeObject e.input).size := by
  unfold Execution.extent
  rw [e.returnedEq]

/-- Branch equation: the adapter check fails. -/
theorem stageOutcomeOf_adapterInputTooLong {a : AdapterInput} {rt : RuntimeState}
    (h : ¬ adapterCheckPasses a) :
    stageOutcomeOf a rt = .adapterInputTooLong a.n := by
  unfold stageOutcomeOf
  rw [dite_eq_left h]

/-- Branch equation: the capacity guard fails. -/
theorem stageOutcomeOf_adapterCapGuard {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h : ¬ capGuardPasses a) :
    stageOutcomeOf a rt = .adapterCapGuard := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_left h]

/-- Branch equation: the adapter allocation is exhausted. -/
theorem stageOutcomeOf_adapterNoMemory {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (h : rt.adapterAlloc = .exhausted) :
    stageOutcomeOf a rt = .adapterNoMemory := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_pos h]

/-- Branch equation: the capacity fallback is taken. -/
theorem stageOutcomeOf_capacityFallback {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : ¬ fallbackPasses a) :
    stageOutcomeOf a rt = .capacityFallback := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_left h3]

/-- Branch equation: the staging input check fails. -/
theorem stageOutcomeOf_stagingInputTooLong {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : ¬ stagingCheckPasses a) :
    stageOutcomeOf a rt = .stagingInputTooLong a.n := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_left h4]

/-- Branch equation: the BOM is present. -/
theorem stageOutcomeOf_byteOrderMark {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : stagingCheckPasses a)
    (hb : HasBOMB (bytesOf (a.data.take a.n)) = true) :
    stageOutcomeOf a rt = .byteOrderMark := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_right (not_not_intro h4), if_pos hb]

/-- Branch equation: the staging allocation overflows. -/
theorem stageOutcomeOf_allocOverflow {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : stagingCheckPasses a)
    (hb : HasBOMB (bytesOf (a.data.take a.n)) = false)
    (h5 : ¬ allocPasses a) :
    stageOutcomeOf a rt = .allocOverflow := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_right (not_not_intro h4)]
  have hb' : ¬ HasBOMB (bytesOf (a.data.take a.n)) = true := by rw [hb]; decide
  rw [if_neg hb', dite_eq_left h5]

/-- Branch equation: the staging allocation is exhausted. -/
theorem stageOutcomeOf_allocFail {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : stagingCheckPasses a)
    (hb : HasBOMB (bytesOf (a.data.take a.n)) = false)
    (h5 : allocPasses a) (hs : rt.stagingAlloc = .exhausted) :
    stageOutcomeOf a rt = .allocFail := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_right (not_not_intro h4)]
  have hb' : ¬ HasBOMB (bytesOf (a.data.take a.n)) = true := by rw [hb]; decide
  rw [if_neg hb', dite_eq_right (not_not_intro h5), if_pos hs]

/-- Branch equation: the input is not valid UTF-8. -/
theorem stageOutcomeOf_badUtf8 {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : stagingCheckPasses a)
    (hb : HasBOMB (bytesOf (a.data.take a.n)) = false)
    (h5 : allocPasses a) (hs : rt.stagingAlloc ≠ .exhausted)
    (hu : utf8Ok (a.data.take a.n) = false) :
    stageOutcomeOf a rt = .badUtf8 a.n := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_right (not_not_intro h4)]
  have hb' : ¬ HasBOMB (bytesOf (a.data.take a.n)) = true := by rw [hb]; decide
  rw [if_neg hb', dite_eq_right (not_not_intro h5), if_neg hs, if_pos hu]

/-- Branch equation: the call stages. -/
theorem stageOutcomeOf_staged {a : AdapterInput} {rt : RuntimeState}
    (h1 : adapterCheckPasses a) (h2 : capGuardPasses a)
    (ha : rt.adapterAlloc ≠ .exhausted) (h3 : fallbackPasses a)
    (h4 : stagingCheckPasses a) (hb : HasBOMB (bytesOf (a.data.take a.n)) = false)
    (h5 : allocPasses a) (hs : rt.stagingAlloc ≠ .exhausted)
    (hu : utf8Ok (a.data.take a.n) = true) :
    stageOutcomeOf a rt = .staged (stagedOf a rt) := by
  unfold stageOutcomeOf
  rw [dite_eq_right (not_not_intro h1), dite_eq_right (not_not_intro h2), if_neg ha,
      dite_eq_right (not_not_intro h3), dite_eq_right (not_not_intro h4)]
  have hb' : ¬ HasBOMB (bytesOf (a.data.take a.n)) = true := by rw [hb]; decide
  rw [if_neg hb', dite_eq_right (not_not_intro h5), if_neg hs]
  have hu' : ¬ utf8Ok (a.data.take a.n) = false := by rw [hu]; decide
  rw [if_neg hu']

/-- The empty input. -/
def emptyBytes : ByteArray := ByteString.literal []

theorem empty_n : (adapterOf emptyBytes).n = 0 := by
  simp [adapterOf, AdapterInput.n, emptyBytes]

theorem empty_cap : (adapterOf emptyBytes).cap = 0 := by
  simp [adapterOf, AdapterInput.cap, emptyBytes]

theorem empty_adapterCheck : adapterCheckPasses (adapterOf emptyBytes) := by
  have hn := empty_n
  exact ⟨by rw [hn]; exact Nat.zero_le _, by rw [hn]; exact Nat.zero_le _⟩

theorem empty_capGuard : capGuardPasses (adapterOf emptyBytes) := by
  show (adapterOf emptyBytes).cap ≤ (sizeMax64 - 16) / 8
  rw [empty_cap, sizeMax64_capBound]
  exact Nat.zero_le _

theorem empty_fallback : fallbackPasses (adapterOf emptyBytes) := by
  have hn := empty_n
  exact ⟨by rw [hn, empty_cap]; exact Nat.zero_le _, by rw [hn]; exact Nat.zero_le _⟩

theorem empty_stagingCheck : stagingCheckPasses (adapterOf emptyBytes) := empty_adapterCheck

theorem empty_bom :
    HasBOMB (bytesOf ((adapterOf emptyBytes).data.take (adapterOf emptyBytes).n)) = false := by
  rw [empty_n]
  with_unfolding_all decide

theorem empty_allocPasses : allocPasses (adapterOf emptyBytes) := by
  unfold allocPasses
  rw [empty_n]
  decide

theorem empty_utf8 :
    utf8Ok ((adapterOf emptyBytes).data.take (adapterOf emptyBytes).n) = true := by
  rw [empty_n]
  with_unfolding_all decide

/-- A runtime whose two allocation sites both returned memory and whose carried
observations are the trivial ones. -/
def sufficientRuntime : RuntimeState :=
  { adapterAlloc := .sufficient, stagingAlloc := .sufficient, xp := [], nxp := 0,
    noncharHi := false, nxple := Nat.zero_le _ }

/-- The same runtime with the adapter allocation exhausted. -/
def exhaustedRuntime : RuntimeState :=
  { sufficientRuntime with adapterAlloc := .exhausted }

theorem empty_sufficient_staged :
    (Execution.ofCall emptyBytes sufficientRuntime).staging =
      .staged (stagedOf (adapterOf emptyBytes) sufficientRuntime) := by
  unfold Execution.ofCall
  exact stageOutcomeOf_staged empty_adapterCheck empty_capGuard (by decide) empty_fallback
    empty_stagingCheck empty_bom empty_allocPasses (by decide) empty_utf8

theorem empty_exhausted_nomem :
    (Execution.ofCall emptyBytes exhaustedRuntime).staging = .adapterNoMemory := by
  unfold Execution.ofCall
  exact stageOutcomeOf_adapterNoMemory empty_adapterCheck empty_capGuard rfl

theorem empty_same_object :
    (Execution.ofCall emptyBytes sufficientRuntime).returned =
      (Execution.ofCall emptyBytes exhaustedRuntime).returned := rfl

theorem empty_exhausted_run :
    StageRun (adapterOf emptyBytes) .adapterNoMemory := by
  have h := (Execution.ofCall emptyBytes exhaustedRuntime).stageRun
  rwa [empty_exhausted_nomem] at h

theorem empty_sufficient_run :
    StageRun (adapterOf emptyBytes)
        (Execution.ofCall emptyBytes sufficientRuntime).staging ∧
      (Execution.ofCall emptyBytes sufficientRuntime).staging ≠ .adapterNoMemory ∧
      (Execution.ofCall emptyBytes sufficientRuntime).staging ≠ .allocFail := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Execution.ofCall emptyBytes sufficientRuntime).stageRun
  · rw [empty_sufficient_staged]; intro h; cases h
  · rw [empty_sufficient_staged]; intro h; cases h

theorem empty_outcomes_differ :
    (Execution.ofCall emptyBytes sufficientRuntime).staging ≠
      (Execution.ofCall emptyBytes exhaustedRuntime).staging := by
  rw [empty_sufficient_staged, empty_exhausted_nomem]
  intro h
  cases h

theorem empty_reference_refusal :
    parseBytes Limits.default emptyBytes = .error (.invalid (.unexpectedEnd 0)) := by
  unfold emptyBytes
  with_unfolding_all rfl

#print axioms stageRun_stageOutcomeOf
#print axioms Execution.stageRun
#print axioms staging_eq_of_input_runtime_eq
#print axioms Execution.readWord_eq_call
#print axioms Execution.staged?_eq_some_iff
#print axioms Execution.stageRun_of_staged?
#print axioms Execution.arm?_eq
#print axioms Execution.status_eq_call
#print axioms Execution.record_eq_call
#print axioms Execution.records_eq_call
#print axioms Execution.extent_eq_call
#print axioms stageOutcomeOf_adapterInputTooLong
#print axioms stageOutcomeOf_adapterCapGuard
#print axioms stageOutcomeOf_adapterNoMemory
#print axioms stageOutcomeOf_capacityFallback
#print axioms stageOutcomeOf_stagingInputTooLong
#print axioms stageOutcomeOf_byteOrderMark
#print axioms stageOutcomeOf_allocOverflow
#print axioms stageOutcomeOf_allocFail
#print axioms stageOutcomeOf_badUtf8
#print axioms stageOutcomeOf_staged
#print axioms empty_n
#print axioms empty_cap
#print axioms empty_adapterCheck
#print axioms empty_capGuard
#print axioms empty_fallback
#print axioms empty_stagingCheck
#print axioms empty_bom
#print axioms empty_allocPasses
#print axioms empty_utf8
#print axioms empty_sufficient_staged
#print axioms empty_exhausted_nomem
#print axioms empty_same_object
#print axioms empty_exhausted_run
#print axioms empty_sufficient_run
#print axioms empty_outcomes_differ
#print axioms empty_reference_refusal
#print axioms producedRuntime
#print axioms ProducedRuntime
#print axioms producedExecution
#print axioms producedRuntime_exists
#print axioms producedRuntime_unique
#print axioms producedRuntime_existsUnique
#print axioms producedRuntime_xp
#print axioms producedRuntime_nxp
#print axioms producedRuntime_noncharHi
#print axioms adapterOf_take_n
#print axioms producedStaged_anyHi
#print axioms producedRuntime_sites
#print axioms producedExecution_runtime
#print axioms producedExecution_staging
#print axioms producedExecution_returned
#print axioms producedExecution_stageRun

end

end Zjson.ReleaseFast.Public
