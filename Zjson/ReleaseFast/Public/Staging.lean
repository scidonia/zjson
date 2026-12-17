/-
# The public staging contract

The kernel-checked relation between the ReleaseFast staging run and the model's
entry facts, and between the staging run's reachable outcomes and the public
early-refusal contract.

The staged half packages the premises (`AdapterPre`, `StageRun`) with the
document and window lengths, the window padding and copy, the entry array's
length, spec, link, sentinel and read bounds, the capacity and depth, the
encoder equations, and the allocator's size shape and bound. The entry and
window readable ranges fit the compiled allocation's recorded slot counts, as
`FREEZE.md` §4 names. The escape-list premise is constrained only by
`nxp ≤ xp.length`; its compiled relation is not derived, and the module names
it, shows the run does not imply it, and states its consequence. Every
reachable non-staged outcome (BOM, bad UTF-8, allocation failure, allocation
refusal) meets the public early-refusal contract under `AdapterPre` and the
named `AdapterReplay` premise; the five excluded constructors cannot occur.

This module composes landed theorems and adds the slot-fit arithmetic, the
packages, the assumption-register ties, and the non-vacuity witnesses. It
re-proves no landed theorem and edits no existing file.
-/
import Zjson.ReleaseFast.Public.Freeze
import Zjson.ParserProof.Core.Inventory
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.Core.State
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Stage1.StageContract
import Zjson.ParserProof.ModelFull.Containers
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.Provenance.HeapLink
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.Semantics.Model.Basic
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ReleaseFast.Staging.Run
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ReleaseFast.Safety.Access
import Zjson.ReleaseFast.Safety.Alloc
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Boundary.Register
import Zjson.ReleaseFast.Boundary.Witnesses
import Zjson.ReleaseFast.Release.Claim
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Provenance
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.StringBytes
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Release

/-! ## Entry, encoder, allocator and slot vocabulary -/

/-- The `slots` field of `StagingEntryPackage`: modeled ranges fit the compiled counts. -/
structure StagingSlotFit (st : Staged) : Prop where
  ep : st.n + 8 ≤ compiledEpSlots st.n
  window : st.n + padAfter ≤ compiledWindowBytes st.n
  doc : st.n ≤ compiledScratchBytes st.n

/-- The named assumed premise behind the second conjunct of `stagingPublicContract`:
the model escape list fits the compiled escape-list allocation. Not derived from
`StageRun`; see `escapeListFit_not_derivable`. -/
def EscapeListFit (st : Staged) : Prop := st.xp.length ≤ compiledXpSlots st.n

/-- The `encoder` field of `StagingEntryPackage`: encoder equations and guard carries. -/
structure StagingEncoderFacts (a : AdapterInput) (st : Staged) : Prop where
  nEq : st.n = a.n
  docEq : st.doc = a.data.take a.n
  winEq : st.win = paddedWindow a.data a.n
  epEq : st.ep = entryArray (a.data.take a.n) a.n
  asciiEq : st.asciiOk = asciiDocument a.data a.n
  anyHiEq : st.anyHi = (!st.asciiOk && st.noncharHi)
  bomClear : HasBOMB (bytesOf (a.data.take a.n)) = false
  utf8Ok : StringBytes.utf8Ok (a.data.take a.n) = true

/-- The `alloc` field of `StagingEntryPackage`: allocation shape, bound and `size_t` fit. -/
structure StagingAllocFacts (a : AdapterInput) : Prop where
  allocPasses : allocPasses a
  capGuard : capGuardPasses a
  shape : stageBytes a.n = 520 * blockCount a.n + 2 * a.n + 611
  bound : stageBytes a.n ≤ 2 ^ 40
  fitsSizeMax : stageBytes a.n ≤ sizeMax64

/-- The `entry` field of `StagingEntryPackage`: readable ranges, entry array, capacity. -/
structure StagingEntryFacts (a : AdapterInput) (st : Staged) : Prop where
  docLength : st.doc.length = st.n
  docBytesWf : ∀ j, j < st.n → st.doc.getD j 0 < 256
  winLength : st.win.length = st.n + padAfter
  winAgree : ∀ j, j < st.n → st.win.getD j 0 = st.doc.getD j 0
  winPad : ∀ j, st.n ≤ j → j < st.n + padAfter → st.win.getD j 0 = 0
  surface : st.doc.take st.n = st.win.take st.n
  epLength : st.ep.length = st.n + 8
  epSpec : Spec st.doc st.n st.ep
  epLink : ∀ k, k + 1 < st.ep.length → StagingLink st.n st.ep k
  epSentinel : ∀ k, (stage1Positions (docU8 st.doc st.n)).length ≤ k →
    k < st.n + 8 → st.ep.getD k 0 = st.n
  epReadBound : ∀ k, k < st.n + 8 → st.ep.getD k 0 ≤ st.n
  epAtLe : ∀ k, ModelFull.epAt (stagedBase st) k ≤ st.n
  epAtByte : ∀ k, ModelFull.epAt (stagedBase st) k < st.n →
    ModelFull.epAt (stagedBase st) k < st.doc.length ∧
      st.doc.getD (ModelFull.epAt (stagedBase st) k) 0 < 256
  capacity : st.capacity = Limits.default.maxTokens
  depthLimit : st.depthLimit = Limits.default.maxDepth
  depthClamp : min st.depthLimit maxDepthBound = st.depthLimit
  xpLength : st.nxp ≤ st.xp.length

/-! ## Package, exclusion and outcome-contract vocabulary -/

/-- The staged half of `stagingPublicContract`. -/
structure StagingEntryPackage (a : AdapterInput) (st : Staged) : Prop where
  pre : AdapterPre a
  run : StageRun a (.staged st)
  encoder : StagingEncoderFacts a st
  entry : StagingEntryFacts a st
  alloc : StagingAllocFacts a
  slots : StagingSlotFit st

/-- The fourth conjunct of `stagingPublicContract`: the five excluded constructors. -/
def StagingExclusion (o : StageOutcome) : Prop :=
  (∀ off, o ≠ .adapterInputTooLong off) ∧ o ≠ .adapterCapGuard ∧
    o ≠ .capacityFallback ∧ (∀ off, o ≠ .stagingInputTooLong off) ∧ o ≠ .allocOverflow

/-- The third conjunct of `stagingPublicContract`: the early-outcome contract. -/
structure StagingOutcomeContract (a : AdapterInput) (o : StageOutcome)
    (expose : ParseError → Option LoadsError) : Prop where
  pre : AdapterPre a
  run : StageRun a o
  replay : AdapterReplay a expose
  classified : (∃ st, o = .staged st) ∨ o = .byteOrderMark ∨
    (∃ off, o = .badUtf8 off) ∨ o = .allocFail ∨ o = .adapterNoMemory
  bomRefuses : o = .byteOrderMark →
    parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid .byteOrderMark)
  utf8Replays : ∀ off, o = .badUtf8 off →
    ∃ e reason off', parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid e) ∧
      expose (.invalid e) = some ⟨.invalid, reason, off'⟩

/-! ## Named-assumption vocabulary and list -/

/-- The named staging premises; `escapeListUnmodeled` is the assumed premise. -/
inductive StagingAssumption where
  | escapeListUnmodeled
  | utf8RefusalReplay
deriving Repr, DecidableEq

/-- The human-readable statement of each named premise. -/
def StagingAssumption.statement : StagingAssumption → String
  | .escapeListUnmodeled =>
      "the model escape list is constrained only by nxp ≤ xp.length; no compiled relation is derived"
  | .utf8RefusalReplay =>
      "on the bad-UTF-8 branch the adapter replays parseBytes and returns its ParseError through expose"

/-- The `Boundary.trustedRows` row each premise maps to. -/
def StagingAssumption.trustedRow : StagingAssumption → TrustedRow
  | .escapeListUnmodeled => .escapeListRepresentation
  | .utf8RefusalReplay => .adapterRefusalReplay

/-- The two named premises, in register order. -/
def stagingAssumptions : List StagingAssumption := [.escapeListUnmodeled, .utf8RefusalReplay]

theorem stagingAssumptions_rows :
    stagingAssumptions.map StagingAssumption.trustedRow =
      [.escapeListRepresentation, .adapterRefusalReplay] := rfl

theorem stagingAssumptions_trusted :
    stagingAssumptions.all (fun r => decide (r.trustedRow ∈ trustedRows)) = true := by
  decide

theorem stagingAssumptions_named :
    stagingAssumptions.all (fun r => decide (r.statement ≠ "")) = true := by
  decide

/-! ## Register ties -/

set_option maxRecDepth 1000000 in
theorem stagingEscListGate_assumed :
    (BranchId.stagingEscListGate,
      Disposition.assumed "escape list is not consumed by the model"
        "R3 A6; R6 RECORD limits") ∈ coverageRows := by
  decide

set_option maxRecDepth 1000000 in
theorem stagingUtf8Gate_conditional :
    (BranchId.stagingUtf8Gate,
      Disposition.dischargedConditional "AdapterReplay" "earlyRefusal") ∈ coverageRows := by
  decide

theorem stagingRefusalReplay_external :
    ExternalAssumption.adapterRefusalReplay ∈ externalAssumptions := by
  decide

/-! ## Slot fits -/

theorem le_blockCount_mul_64 (n : Nat) : n ≤ blockCount n * 64 := by
  unfold blockCount
  have h := Nat.div_add_mod (n + 63) 64
  have h2 := Nat.mod_lt (n + 63) (by decide : 0 < 64)
  omega

set_option linter.unusedVariables false in
theorem stagedSlotFit {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) : StagingSlotFit st := by
  refine ⟨?_, ?_, ?_⟩
  · have hb := le_blockCount_mul_64 st.n
    unfold compiledEpSlots
    omega
  · unfold compiledWindowBytes padAfter
    omega
  · unfold compiledScratchBytes
    omega

/-! ## The staged facts -/

theorem stagedEntryFacts {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) : StagingEntryFacts a st := by
  have hr := staged_readable h
  have hb := staged_readable_bytes hpre h
  have hcd := staged_capacity_depth hpre h
  exact
    { docLength := hr.docLength
      docBytesWf := fun j hj => (hb.1 j hj).2
      winLength := hr.winLength
      winAgree := hr.winAgree
      winPad := hr.winPad
      surface := hr.surface
      epLength := hr.epLength
      epSpec := staged_ep_spec h
      epLink := hr.epLink
      epSentinel := hr.epSentinel
      epReadBound := fun k hk => staged_entry_read_bound h hk
      epAtLe := fun k => staged_epAt_le h k
      epAtByte := fun k hk => staged_epAt_byte hpre h hk
      capacity := hcd.1
      depthLimit := hcd.2
      depthClamp := staged_depth_clamp hpre h
      xpLength := hr.xpLength }

theorem stagedEncoderFacts {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) : StagingEncoderFacts a st := by
  have hs := staged_fields h
  exact ⟨hs.nEq, hs.docEq, hs.winEq, hs.epEq, hs.asciiEq, hs.anyHiEq,
    hs.bomFalse, hs.utf8True⟩

theorem stagedAllocFacts {a : AdapterInput} (h : AdapterPre a) : StagingAllocFacts a := by
  refine ⟨staged_allocPasses h, staged_capGuardPasses h, stageBytes_shape a.n,
    stageBytes_le (adapterPre_inputBound h), ?_⟩
  exact Nat.le_trans (stageBytes_le (adapterPre_inputBound h)) (by decide)

theorem stagedEntryPackage {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) : StagingEntryPackage a st :=
  { pre := hpre
    run := h
    encoder := stagedEncoderFacts h
    entry := stagedEntryFacts hpre h
    alloc := stagedAllocFacts hpre
    slots := stagedSlotFit h }

/-! ## Exclusions and the outcome contract -/

theorem stagingExclusion_of_reachable {o : StageOutcome}
    (h : (∃ st, o = .staged st) ∨ o = .byteOrderMark ∨ (∃ off, o = .badUtf8 off) ∨
      o = .allocFail ∨ o = .adapterNoMemory) : StagingExclusion o := by
  rcases h with ⟨st, rfl⟩ | rfl | ⟨off, rfl⟩ | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro _ hc; cases hc
    | intro hc; cases hc

theorem stagedExclusions {a : AdapterInput} {o : StageOutcome}
    (hpre : AdapterPre a) (h : StageRun a o) : StagingExclusion o :=
  stagingExclusion_of_reachable (stageRun_outcomes_of_adapterPre hpre h)

theorem stagedOutcomeContract {a : AdapterInput} {o : StageOutcome}
    (hpre : AdapterPre a) (h : StageRun a o)
    (expose : ParseError → Option LoadsError) (hreplay : AdapterReplay a expose) :
    StagingOutcomeContract a o expose := by
  obtain ⟨cls, bom, utf8⟩ := earlyRefusal hpre expose hreplay h
  exact ⟨hpre, h, hreplay, cls, bom, utf8⟩

/-! ## Initialized readable range -/

theorem staged_initialized_readable {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hl : InitLink h c (stagedState st)) (hn : st.n = c.n) :
    ∀ p, p < st.n →
      (peek (stagedState st) p).fault = false ∧
        ∃ alloc, h.lookup c.docPtr.alloc = some alloc ∧ alloc.init p = true ∧
          (peek (stagedState st) p).val = (alloc.bytes p).toNat :=
  (staged_mem_safe hpre hrun hl hn stagedCfgEmpty).2.1

/-! ## The escape-list premise and its non-derivability -/

theorem staged_nxp_fits {st : Staged} (hr : StagedReadable st) (he : EscapeListFit st) :
    st.nxp ≤ compiledXpSlots st.n :=
  Nat.le_trans hr.xpLength he

def stEscapeOver : Staged :=
  { stTrue with xp := List.replicate (compiledXpSlots 4 + 1) 0, nxp := 0 }

theorem stEscapeOver_run : StageRun aTrue (.staged stEscapeOver) := by
  cases stTrue_run with
  | staged st h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact StageRun.staged stEscapeOver h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep
        (by simp [stEscapeOver]) hascii hany hcap hdepth

theorem escapeListFit_true : EscapeListFit stTrue := by
  simp [EscapeListFit, stTrue]

theorem escapeListFit_not_derivable :
    ∃ st : Staged, StageRun aTrue (.staged st) ∧ ¬ EscapeListFit st :=
  ⟨stEscapeOver, stEscapeOver_run, by
    intro hle
    unfold EscapeListFit at hle
    simp only [stEscapeOver, stTrue, List.length_replicate] at hle
    omega⟩

/-! ## The public contract -/

def stagingPublicContract : Prop :=
  (∀ {a : AdapterInput} {st : Staged}, AdapterPre a → StageRun a (.staged st) →
    StagingEntryPackage a st) ∧
  (∀ {a : AdapterInput} {st : Staged}, AdapterPre a → StageRun a (.staged st) →
    EscapeListFit st → st.nxp ≤ compiledXpSlots st.n) ∧
  (∀ {a : AdapterInput} {o : StageOutcome} (expose : ParseError → Option LoadsError),
    AdapterPre a → AdapterReplay a expose → StageRun a o →
      StagingOutcomeContract a o expose) ∧
  (∀ {a : AdapterInput} {o : StageOutcome}, AdapterPre a → StageRun a o →
    StagingExclusion o)

theorem stagingPublicContract_holds : stagingPublicContract := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a st hpre hrun
    exact stagedEntryPackage hpre hrun
  · intro a st hpre hrun he
    exact staged_nxp_fits (staged_readable hrun) he
  · intro a o expose hpre hreplay hrun
    exact stagedOutcomeContract hpre hrun expose hreplay
  · intro a o hpre hrun
    exact stagedExclusions hpre hrun

/-! ## Non-vacuity witnesses -/

theorem adapterReplay_vacuous_true : AdapterReplay aTrue (fun _ => none) := by
  intro off hrun
  cases hrun with
  | badUtf8 h1 h2 h3 h4 h5 h6 h7 =>
      have ht : StringBytes.utf8Ok (aTrue.data.take aTrue.n) = true := by
        with_unfolding_all decide
      rw [ht] at h7
      exact absurd h7 (by decide)

theorem adapterReplay_vacuous_bom : AdapterReplay aBom (fun _ => none) := by
  intro off hrun
  cases hrun with
  | badUtf8 h1 h2 h3 h4 h5 h6 h7 =>
      have ht : StringBytes.utf8Ok (aBom.data.take aBom.n) = true := by
        with_unfolding_all decide
      rw [ht] at h7
      exact absurd h7 (by decide)

theorem aTrue_allocFail : StageRun aTrue .allocFail := by
  cases stTrue_run with
  | staged st h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact StageRun.allocFail h1 h2 h3 h4 h5 h6

theorem aTrue_noMemory : StageRun aTrue .adapterNoMemory := by
  cases stTrue_run with
  | staged st h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact StageRun.adapterNoMemory h1 h2

theorem stagingEntryPackage_true : StagingEntryPackage aTrue stTrue :=
  stagedEntryPackage aTrue_pre stTrue_run

theorem stagingOutcomeContract_bom : StagingOutcomeContract aBom .byteOrderMark (fun _ => none) := by
  refine
    { pre := aBom_pre
      run := bom_run
      replay := adapterReplay_vacuous_bom
      classified := Or.inr (Or.inl rfl)
      bomRefuses := fun _ => by
        simpa [aBom, bomData, AdapterInput.n] using bom_refuses
      utf8Replays := fun off h => by cases h }

theorem stagingOutcomeContract_badUtf8 :
    StagingOutcomeContract aBadUtf8 (.badUtf8 3) (pinErrorFull aBadUtf8.data aBadUtf8.n) := by
  refine
    { pre := aBadUtf8_pre
      run := badUtf8_run
      replay := adapterReplay_badUtf8
      classified := Or.inr (Or.inr (Or.inl ⟨3, rfl⟩))
      bomRefuses := fun h => by cases h
      utf8Replays := fun off h => by
        cases h
        obtain ⟨e, hP, reason, off', hQ⟩ := adapterReplay_badUtf8 3 badUtf8_run
        exact ⟨e, reason, off', hP, hQ⟩ }

theorem stagingOutcomeContract_allocFail : StagingOutcomeContract aTrue .allocFail (fun _ => none) := by
  refine
    { pre := aTrue_pre
      run := aTrue_allocFail
      replay := adapterReplay_vacuous_true
      classified := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      bomRefuses := fun h => by cases h
      utf8Replays := fun off h => by cases h }

theorem stagingOutcomeContract_noMemory :
    StagingOutcomeContract aTrue .adapterNoMemory (fun _ => none) := by
  refine
    { pre := aTrue_pre
      run := aTrue_noMemory
      replay := adapterReplay_vacuous_true
      classified := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      bomRefuses := fun h => by cases h
      utf8Replays := fun off h => by cases h }

theorem stagingExclusion_true : StagingExclusion (.staged stTrue) :=
  stagingExclusion_of_reachable (Or.inl ⟨stTrue, rfl⟩)

theorem staged_nxp_fits_true : stTrue.nxp ≤ compiledXpSlots stTrue.n :=
  staged_nxp_fits (staged_readable stTrue_run) escapeListFit_true

theorem staged_initialized_readable_true :
    ∀ p, p < stTrue.n →
      (peek (stagedState stTrue) p).fault = false ∧
        ∃ alloc, r4Heap.lookup r4Ctor.docPtr.alloc = some alloc ∧ alloc.init p = true ∧
          (peek (stagedState stTrue) p).val = (alloc.bytes p).toNat :=
  staged_initialized_readable aTrue_pre stTrue_run r4InitLink rfl

theorem stagingContract_witness :
    StagingEntryPackage aTrue stTrue ∧
    stTrue.nxp ≤ compiledXpSlots stTrue.n ∧
    StagingOutcomeContract aBom .byteOrderMark (fun _ => none) ∧
    StagingOutcomeContract aBadUtf8 (.badUtf8 3) (pinErrorFull aBadUtf8.data aBadUtf8.n) ∧
    StagingOutcomeContract aTrue .allocFail (fun _ => none) ∧
    StagingOutcomeContract aTrue .adapterNoMemory (fun _ => none) ∧
    StagingExclusion (.staged stTrue) :=
  ⟨stagingEntryPackage_true, staged_nxp_fits_true, stagingOutcomeContract_bom,
    stagingOutcomeContract_badUtf8, stagingOutcomeContract_allocFail,
    stagingOutcomeContract_noMemory, stagingExclusion_true⟩

/-! ## Axiom reports -/

#print axioms stagingAssumptions_rows
#print axioms stagingAssumptions_trusted
#print axioms stagingAssumptions_named
#print axioms stagingEscListGate_assumed
#print axioms stagingUtf8Gate_conditional
#print axioms stagingRefusalReplay_external
#print axioms le_blockCount_mul_64
#print axioms stagedSlotFit
#print axioms stagedEntryFacts
#print axioms stagedEncoderFacts
#print axioms stagedAllocFacts
#print axioms stagedEntryPackage
#print axioms stagedExclusions
#print axioms stagedOutcomeContract
#print axioms staged_initialized_readable
#print axioms staged_nxp_fits
#print axioms escapeListFit_not_derivable
#print axioms stagingPublicContract_holds
#print axioms stagingContract_witness
#print axioms stagingExclusion_of_reachable
#print axioms stEscapeOver_run
#print axioms escapeListFit_true
#print axioms adapterReplay_vacuous_true
#print axioms adapterReplay_vacuous_bom
#print axioms aTrue_allocFail
#print axioms aTrue_noMemory
#print axioms stagingEntryPackage_true
#print axioms stagingOutcomeContract_bom
#print axioms stagingOutcomeContract_badUtf8
#print axioms stagingOutcomeContract_allocFail
#print axioms stagingOutcomeContract_noMemory
#print axioms stagingExclusion_true
#print axioms staged_nxp_fits_true
#print axioms staged_initialized_readable_true

end Zjson.ReleaseFast.Public
