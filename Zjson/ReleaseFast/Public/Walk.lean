/-
# The walk entry record

The compiled public walk related to the Lean model on its actual E1 dispatch
arms. The empty-escape, no-policy and policy arms each select their
configuration walk on the guard the compiled dispatch tests; every admitted
staged walk terminates at the pinned fuel, reads only initialized bytes, leaves
the read surface (`doc`, `win`, `capacity`, `anyHi`) unchanged, and on success
extends the staged tape by the packed reference tokens. The policy arm consumes
the split refusal surface (`WalkSplit`, `WalkComposed`). One entry record,
`WalkEntryOutcome`, re-exposes every premise and classifies every trusted
register row the walk claim rests on.

`walkFull`'s body step is `stringCoreFull` and `walkFull` is configuration-blind
(`walkFull_cfg_irrel`): the walk runs the same body step on every arm. The policy
abort is modelled at `policyArmBody`/`PolicyRefusalBoundary`, not at the walk,
and the compiled wrapper's wiring to that body step is the trusted row
`TrustedRow.walkBodyStepWiring` named in `Boundary/Register.lean`. Nothing in
this module claims a walk-level noncharacter refusal.
-/
import Zjson.ReleaseFast.Public.Freeze
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Boundary.Register
import Zjson.ReleaseFast.Safety.Fuel
import Zjson.ReleaseFast.Safety.Access
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.Provenance.HeapLink
import Zjson.ParserProof.Provenance.Tape
import Zjson.ParserProof.StringBody.Domains
import Zjson.ParserProof.StringBytes.Composition
import Zjson.Semantics.Model.Heap
import LeanLLVM.JSON.Parse

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Provenance
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary

/-- The read-surface facts the staged geometry gives every admitted walk. -/
def WalkReads (st : Staged) : Prop :=
  (∀ j, j < st.n → j < st.doc.length ∧ st.doc.getD j 0 < 256) ∧
  (∀ j, j < st.n → j < st.win.length ∧ st.win.getD j 0 = st.doc.getD j 0) ∧
  st.doc.take st.n = st.win.take st.n ∧
  (∀ k, k < st.n + 8 → st.ep.getD k 0 ≤ st.n) ∧
  (∀ k, epAt (stagedBase st) k ≤ st.n) ∧
  (∀ k, epAt (stagedBase st) k < st.n →
    epAt (stagedBase st) k < st.doc.length ∧
      st.doc.getD (epAt (stagedBase st) k) 0 < 256)

/-- The per-entry clean-or-refusal split on the scanning (policy) arm. -/
def WalkSplit (st : Staged) : Prop :=
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
    st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
    ((policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
        stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
          (stagedState st) ∧
      ReferenceFull.BodyVerdictAt st.doc st.n
        (StagedBodyQuote st k) (StagedBodyClose st k)) ∨
     (StagedBodyStepRefuses st k ∧
      policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
        policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
          (stagedState st)))

/-- The scanning arm's composed outcome: no abort, and each read entry either
agrees with the model body step or carries the public refusal boundary. -/
def WalkComposed (st : Staged) : Prop :=
  (stagedWalk st).res ≠ .aborted ∧
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
    st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
    ((policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
        stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
          (stagedState st) ∧
      ReferenceFull.BodyVerdictAt st.doc st.n
        (StagedBodyQuote st k) (StagedBodyClose st k)) ∨
     PolicyRefusalBoundary st k)

/-- The success tape: the walk's tape is the staged tape plus the reference's
packed tokens, and its count is the reference's token count. -/
def WalkTapeProjection (st : Staged) : Prop :=
  ∀ tape : Tape,
    parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape →
      (stagedWalk st).state.tape = (stagedState st).tape ++ packedTokens tape.tokens ∧
      (stagedWalk st).state.count = tape.tokens.length

/-- The heap-level safety conclusion `covered_mem_safe` delivers, at the
configuration an arm runs. -/
def WalkHeapSafe (st : Staged) (h : Heap) (c : Ctor) (cfg : WalkConfig) : Prop :=
  (walkM (stagedEntryInput cfg st) (stagedState st)).fault = false ∧
  (∀ p, p < st.n →
    (peek (stagedState st) p).fault = false ∧
    (∃ a, h.lookup c.docPtr.alloc = some a ∧ a.init p = true ∧
      (peek (stagedState st) p).val = (a.bytes p).toNat)) ∧
  (∀ k, k < st.n + 8 → st.ep.getD k 0 ≤ st.n) ∧
  (∀ k, k < st.n + 8 → st.ep.getD k 0 < st.n →
    ∃ a, h.lookup c.docPtr.alloc = some a ∧
      a.inBounds (st.ep.getD k 0) = true ∧ a.init (st.ep.getD k 0) = true) ∧
  (∀ tag start stop, Emitted (stagedState st) st.n tag start stop →
    TokenWithin st.n tag start stop) ∧
  (∀ s' tag start stop, TapePush (stagedState st) s' tag start stop →
    Emitted (stagedState st) st.n tag start stop → TapeWithin st.n (stagedState st) →
      TapeWithin st.n s')

/-- Every premise the walk entry carries. Nothing here is derived from
`AdapterPre` or `StageRun`. -/
structure WalkEntryPremises (a : AdapterInput) (st : Staged) (h : Heap) (c : Ctor) : Prop where
  pre : AdapterPre a
  run : StageRun a (.staged st)
  clean : StagedBodyClean st
  pref : StagedPrefilterSound st
  link : InitLink h c (stagedState st)
  nEq : st.n = c.n

/-- Every register row the walk entry classifies. -/
def walkEntryLeanRows : List TrustedRow :=
  [.bodySpanGeometry, .bodyUtf8Slice, .polNoRawNoncharacter]

def walkEntryNamedRows : List TrustedRow :=
  [.prefilterSoundness, .walkBodyStepWiring, .adapterRefusalReplay,
   .safety .externBodyTrust, .safety .stockZigTranscription]

def walkEntryNotCrossedRows : List TrustedRow :=
  [.modelSourceNoncharacter, .sourceAbortChannel, .escapeListRepresentation,
   .unterminatedBodySpans, .safety .cMemoryAbiFidelity, .safety .noFallback,
   .safety .writerContract]

def walkEntryRows : List TrustedRow :=
  walkEntryLeanRows ++ walkEntryNamedRows ++ walkEntryNotCrossedRows

structure WalkEntryOutcome (a : AdapterInput) (st : Staged) (h : Heap) (c : Ctor) : Prop where
  premises : WalkEntryPremises a st h c
  armTotal : dispatchArm st.nxp st.anyHi = .empty ∨
    dispatchArm st.nxp st.anyHi = .pol ∨ dispatchArm st.nxp st.anyHi = .nopol
  armEmpty : emptyGuard st.nxp st.anyHi →
    stagedWalk st = walkFull (stagedEntryInput stagedCfgEmpty st) (stagedState st)
  armNopol : nopolGuard st.nxp st.anyHi →
    stagedWalk st = walkFull (stagedEntryInput stagedCfgNopol st) (stagedState st)
  armPol : polGuard st.nxp st.anyHi →
    stagedWalk st = walkFull (stagedEntryInput stagedCfgPol st) (stagedState st)
  polBodyStep : st.anyHi = true → ∀ k,
    policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st)
  skipBodyStep : st.anyHi = false → ∀ k,
    policyArmBody stagedCfgNopol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st)
  emptyBodyStep : ∀ k,
    policyArmBody stagedCfgEmpty st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st)
  nopolArgumentStep : st.anyHi = false → ∀ k,
    policyArmBody { stagedCfgNopol with policy := nopolPolicyArgument } st
        (StagedBodyQuote st k) (StagedBodyClose st k) k =
      policyArmBody stagedCfgNopol st (StagedBodyQuote st k) (StagedBodyClose st k) k
  fuel : ∀ m,
    stagedWalk st =
      walkFuel (2 * (st.n + 9) + 4 + m)
        (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st)
  reads : WalkReads st
  frame : Frame (stagedState st) (stagedWalk st).state
  okExtends : (stagedWalk st).res = .ok →
    TapeExtends (stagedState st) (stagedWalk st).state
  memSafe : WalkHeapSafe st h c (armConfig (dispatchArm st.nxp st.anyHi))
  skipBoundary : st.anyHi = false → PublicBoundary a st
  skipTape : st.anyHi = false → WalkTapeProjection st
  polSplit : st.anyHi = true → WalkSplit st
  polComposed : st.anyHi = true → WalkComposed st
  polArgument : polPolicyArgument = stagedCfgPol.policy
  nopolArgumentDiverges : nopolPolicyArgument ≠ stagedCfgNopol.policy
  rowsComplete : ∀ r : TrustedRow, r ∈ walkEntryRows

theorem packedTokens_length (l : List Token) : (packedTokens l).length = l.length := by
  simp [packedTokens]

theorem walkArm_empty {a : AdapterInput} {st : Staged} (hrun : StageRun a (.staged st))
    (hg : emptyGuard st.nxp st.anyHi) :
    dispatchArm st.nxp st.anyHi = .empty ∧
      stagedWalk st = walkFull (stagedEntryInput stagedCfgEmpty st) (stagedState st) := by
  obtain ⟨hz, hhi⟩ := hg
  exact ⟨staged_dispatch_empty hrun hz hhi,
    (publicBoundary_selectedArm st).1 (staged_dispatch_empty hrun hz hhi)⟩

theorem walkArm_nopol {a : AdapterInput} {st : Staged} (hrun : StageRun a (.staged st))
    (hg : nopolGuard st.nxp st.anyHi) :
    dispatchArm st.nxp st.anyHi = .nopol ∧
      stagedWalk st = walkFull (stagedEntryInput stagedCfgNopol st) (stagedState st) := by
  obtain ⟨hz, hhi⟩ := hg
  exact ⟨staged_dispatch_nopol hrun hz hhi,
    (publicBoundary_selectedArm st).2.2 (staged_dispatch_nopol hrun hz hhi)⟩

theorem walkArm_pol {a : AdapterInput} {st : Staged} (hrun : StageRun a (.staged st))
    (hg : polGuard st.nxp st.anyHi) :
    dispatchArm st.nxp st.anyHi = .pol ∧
      stagedWalk st = walkFull (stagedEntryInput stagedCfgPol st) (stagedState st) ∧
      (∀ k, policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
        policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
          (stagedState st)) := by
  exact ⟨staged_dispatch_pol hrun hg,
    (publicBoundary_selectedArm st).2.1 (staged_dispatch_pol hrun hg),
    fun k => stagedBody_pol_step hg k⟩

theorem walkArm_skip_body {st : Staged} (k : Nat) :
    (st.anyHi = false →
      policyArmBody stagedCfgNopol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
        stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
          (stagedState st)) ∧
    policyArmBody stagedCfgEmpty st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st) := by
  refine ⟨fun hany => ?_, ?_⟩
  · simp [policyArmBody, stagedCfgNopol, hany]
  · simp [policyArmBody, stagedCfgEmpty]

theorem walkArm_nopol_argument {st : Staged} (hany : st.anyHi = false) (k : Nat) :
    policyArmBody { stagedCfgNopol with policy := nopolPolicyArgument } st
        (StagedBodyQuote st k) (StagedBodyClose st k) k =
      policyArmBody stagedCfgNopol st (StagedBodyQuote st k) (StagedBodyClose st k) k ∧
    nopolPolicyArgument ≠ stagedCfgNopol.policy := by
  refine ⟨?_, by decide⟩
  simp [policyArmBody, stagedCfgNopol, nopolPolicyArgument, hany]

theorem walkAdmitted_fuel {a : AdapterInput} {st : Staged}
    (hrun : StageRun a (.staged st)) (m : Nat) :
    stagedWalk st =
      walkFuel (2 * (st.n + 9) + 4 + m)
        (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) := by
  simpa [stagedWalk] using
    staged_walkFuel_adequate hrun (armConfig (dispatchArm st.nxp st.anyHi)) m

theorem walkAdmitted_reads {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    WalkReads st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (staged_readable_bytes hpre hrun).1
  · exact (staged_readable_bytes hpre hrun).2.1
  · exact (staged_readable_bytes hpre hrun).2.2
  · exact fun k hk => staged_entry_read_bound hrun hk
  · exact fun k => staged_epAt_le hrun k
  · exact fun k hk => staged_epAt_byte hpre hrun hk

theorem walkAdmitted_frame {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    Frame (stagedState st) (stagedWalk st).state := by
  simpa [stagedWalk] using
    staged_walkFrame hpre hrun (armConfig (dispatchArm st.nxp st.anyHi))

theorem walkAdmitted_ok_tape_extends {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hok : (stagedWalk st).res = .ok) :
    TapeExtends (stagedState st) (stagedWalk st).state := by
  have hpre' : walkContract.pre
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) :=
    ⟨staged_phasePre hpre hrun, rfl, rfl, rfl, rfl⟩
  have hok' :
      (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
        (stagedState st)).res = .ok := by
    simpa [stagedWalk] using hok
  obtain ⟨records, hf⟩ :=
    walk_ok_final (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) hpre' hok'
  have htape : (stagedWalk st).state.tape = records := by
    simpa [stagedWalk] using hf.2.2.1
  have hcount : (stagedWalk st).state.count = records.length := by
    simpa [stagedWalk] using hf.2.2.2.1
  refine ⟨records, ?_, ?_⟩
  · rw [htape, hf.1]; simp
  · rw [hcount, hf.2.1]; simp

theorem walkSkip_boundary {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) :
    PublicBoundary a st ∧ WalkTapeProjection st := by
  have hpb := (publicBoundary_split hpre hrun hclean hpref).2 hany
  refine ⟨hpb, ?_⟩
  intro tape hok
  exact ⟨(hpb.success tape hok).tapeEq, (hpb.success tape hok).countEq⟩

theorem walkPol_stepSplit {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = true) :
    WalkSplit st := by
  simpa [WalkSplit] using (publicBoundary_split hpre hrun hclean hpref).1 hany

theorem walkPol_noAbort_refusal {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = true) :
    WalkComposed st := by
  simpa [WalkComposed] using
    (composedBoundary (a := a) (st := st) hpre hrun hclean hpref).2 hany

theorem walkAdmitted_memSafe {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hl : InitLink h c (stagedState st)) (hn : st.n = c.n) :
    WalkHeapSafe st h c (armConfig (dispatchArm st.nxp st.anyHi)) := by
  simpa [WalkHeapSafe] using
    staged_mem_safe (cfg := armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun hl hn

theorem walkEntryRows_accounted (r : TrustedRow) :
    r ∈ walkEntryRows ∧ TrustedRow.statement r ≠ "" := by
  refine ⟨?_, ?_⟩
  · cases r with
    | bodySpanGeometry => decide
    | bodyUtf8Slice => decide
    | prefilterSoundness => decide
    | polNoRawNoncharacter => decide
    | modelSourceNoncharacter => decide
    | sourceAbortChannel => decide
    | escapeListRepresentation => decide
    | unterminatedBodySpans => decide
    | walkBodyStepWiring => decide
    | adapterRefusalReplay => decide
    | safety b => cases b <;> decide
  · have hnamed := trustedRows_named
    rw [List.all_eq_true] at hnamed
    exact of_decide_eq_true (hnamed r (trustedRows_complete r))

theorem walkEntry {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor}
    (hp : WalkEntryPremises a st h c) :
    WalkEntryOutcome a st h c := by
  refine {
    premises := hp
    armTotal := dispatchArm_total _ _
    armEmpty := fun hg => (walkArm_empty hp.run hg).2
    armNopol := fun hg => (walkArm_nopol hp.run hg).2
    armPol := fun hg => (walkArm_pol hp.run hg).2.1
    polBodyStep := fun hany k => (walkArm_pol hp.run hany).2.2 k
    skipBodyStep := fun hany k => (walkArm_skip_body (st := st) k).1 hany
    emptyBodyStep := fun k => (walkArm_skip_body (st := st) k).2
    nopolArgumentStep := fun hany k => (walkArm_nopol_argument hany k).1
    fuel := fun m => walkAdmitted_fuel hp.run m
    reads := walkAdmitted_reads hp.pre hp.run
    frame := walkAdmitted_frame hp.pre hp.run
    okExtends := fun hok => walkAdmitted_ok_tape_extends hp.pre hp.run hok
    memSafe := walkAdmitted_memSafe hp.pre hp.run hp.link hp.nEq
    skipBoundary := fun hany => (walkSkip_boundary hp.pre hp.run hp.clean hp.pref hany).1
    skipTape := fun hany => (walkSkip_boundary hp.pre hp.run hp.clean hp.pref hany).2
    polSplit := fun hany => walkPol_stepSplit hp.pre hp.run hp.clean hp.pref hany
    polComposed := fun hany => walkPol_noAbort_refusal hp.pre hp.run hp.clean hp.pref hany
    polArgument := rfl
    nopolArgumentDiverges := by decide
    rowsComplete := fun r => (walkEntryRows_accounted r).1
  }

#print axioms packedTokens_length
#print axioms walkArm_empty
#print axioms walkArm_nopol
#print axioms walkArm_pol
#print axioms walkArm_skip_body
#print axioms walkArm_nopol_argument
#print axioms walkAdmitted_fuel
#print axioms walkAdmitted_reads
#print axioms walkAdmitted_frame
#print axioms walkAdmitted_ok_tape_extends
#print axioms walkSkip_boundary
#print axioms walkPol_stepSplit
#print axioms walkPol_noAbort_refusal
#print axioms walkAdmitted_memSafe
#print axioms walkEntryRows_accounted
#print axioms walkEntry
