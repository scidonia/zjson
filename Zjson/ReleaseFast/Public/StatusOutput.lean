/-
# Produced-execution status and returned bytes

For the pinned call's produced execution at an input, the public status word is
the source's status word at that same execution under the writer/ABI image
`NativeObjectImage`: nonzero on the early refusal branches and on a staged
refusal, and zero exactly when the model accepts the staged payload: the pinned
walk's acceptance is the model's acceptance and conversely. A refusal replays the reference parser's `ParseError`
verbatim; on a reference success the returned object carries the
`16 + 8 * count` extent and the ordered packed records. The status, refusal,
layout and output facts are all read at `producedExecution`, derived from the
one-row `image` bundle, the theorem `producedPremises_polRefines`, and the
derived body branch (`stagedBodySpanScan`), with no `WriteObservation` premise
and no `StagedBodyClean` fact. The composition of these facts into
`publicTargetAt` is left to the caller.
-/

import Zjson.ReleaseFast.Public.Observe
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ReleaseFast.Public.Write
import Zjson.ReleaseFast.Public.TermBranch
import Zjson.ReleaseFast.Public.Utf8Body
import Zjson.ReleaseFast.Public.Utf8Refusal
import Zjson.ReleaseFast.Public.WalkEntailment
import Zjson.ReleaseFast.Public.WalkComplete
import Zjson.ReleaseFast.Public.PolicyWalkComplete
import Zjson.ReleaseFast.Public.WalkShape

set_option autoImplicit false

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBytes
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Boundary

namespace Zjson.ReleaseFast.Public

noncomputable section

/-- The branch/refinement row the public-theorem composition still supplies at
the produced execution: the writer/ABI image of the returned object. The source
status, the repaired walk's acceptance and its soundness, and the scanning arm's
reference-to-model direction (the theorem `producedPremises_polRefines`) are
derived, not carried. -/
structure ProducedPremises (bs : ByteArray) : Prop where
  image : NativeObjectImage bs

/-- The produced execution is allocation-sufficient: both produced allocation
sites returned memory. -/
theorem producedExecution_sufficient (bs : ByteArray) :
    (producedExecution bs).AllocationSufficient := by
  change (producedRuntime bs).adapterAlloc = .sufficient ∧
    (producedRuntime bs).stagingAlloc = .sufficient
  exact producedRuntime_sites bs

private theorem not_adapterCheckPasses_of_gt {bs : ByteArray}
    (hlt : Limits.default.maxInput < bs.size) :
    ¬ adapterCheckPasses (adapterOf bs) := by
  intro hc
  have h1 : bs.size ≤ Limits.default.maxInput := by
    simpa [adapterCheckPasses, adapterOf, AdapterInput.n] using hc.1
  exact (Nat.not_le.mpr hlt) h1

private theorem producedStaging_adapterInputTooLong_of_gt {bs : ByteArray}
    (hlt : Limits.default.maxInput < bs.size) :
    (producedExecution bs).staging = .adapterInputTooLong (adapterOf bs).n := by
  rw [producedExecution_staging]
  exact stageOutcomeOf_adapterInputTooLong (rt := producedRuntime bs)
    (not_adapterCheckPasses_of_gt hlt)

private theorem producedStagedRun {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) :
    StageRun (adapterOf bs) (.staged st) := by
  rw [← hst]
  exact (producedExecution bs).stageRun

private theorem adapterPre_of_producedStaged {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) :
    AdapterPre (adapterOf bs) := by
  have hrun := producedStagedRun hst
  cases hrun with
  | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
      exact adapterPre_adapterOf (by
        simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)

/-- The source status word is zero exactly on an accepting pinned walk. -/
theorem sourceStatus_eq_zero_iff {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = StageOutcome.staged st) :
    sourceStatus bs = 0 ↔ (pinnedWalk st).res = LoadsResult.ok := by
  rw [sourceStatus_staged hst]
  exact stagedSourceStatus_eq_zero_iff st

/-- The three early refusal branches write a nonzero status word. -/
theorem producedEarlyStatus_ne {bs : ByteArray} (himg : NativeObjectImage bs) :
    (Limits.default.maxInput < bs.size →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    ((producedExecution bs).staging = .byteOrderMark →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    (∀ off, (producedExecution bs).staging = .badUtf8 off →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) := by
  have hstatus := (producedExecution_sourceWrite bs himg).status
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [hstatus, sourceStatus_adapterInputTooLong
      (producedStaging_adapterInputTooLong_of_gt hlt)]
    decide
  · intro hb
    rw [hstatus, sourceStatus_byteOrderMark hb]
    decide
  · intro off ho
    rw [hstatus, sourceStatus_badUtf8 ho]
    decide

/-- At a produced staged branch the status word is zero exactly when the model
accepts the staged payload. -/
theorem producedStagedStatus_iff {bs : ByteArray} (hP : ProducedPremises bs)
    {st : Staged} (hst : (producedExecution bs).staging = .staged st) :
    ((readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 ↔ ModelAccepts st) := by
  have hstatus := (producedExecution_sourceWrite bs hP.image).status
  rw [hstatus, sourceStatus_eq_zero_iff hst]
  constructor
  · intro h
    have hrun := producedStagedRun hst
    have hpre := adapterPre_of_producedStaged hst
    have hwf := stagedWellFormed_of_staged hpre hrun
    have hutf := producedExecution_utf8 bs
    have hpref := producedExecution_prefilterSound bs hutf
    exact pinnedWalk_modelAccepts hwf (hpref st hst) h
  · intro hacc
    have hrun := producedStagedRun hst
    have hpre := adapterPre_of_producedStaged hst
    have hwf := stagedWellFormed_of_staged hpre hrun
    have hbranch := stagedBodySpanBranch hpre hrun
    exact ModelAccepts_pinned_ok hwf hbranch hacc

theorem producedExecution_outcomes (bs : ByteArray) :
    (producedExecution bs).staging ≠ .adapterCapGuard ∧
    (producedExecution bs).staging ≠ .adapterNoMemory ∧
    (producedExecution bs).staging ≠ .capacityFallback ∧
    (∀ off, (producedExecution bs).staging ≠ .stagingInputTooLong off) ∧
    (producedExecution bs).staging ≠ .allocOverflow ∧
    (producedExecution bs).staging ≠ .allocFail ∧
    (∀ off, (producedExecution bs).staging = .adapterInputTooLong off ↔
      off = (adapterOf bs).n ∧ Limits.default.maxInput < bs.size) := by
  have hsite := producedRuntime_sites bs
  have hrun : StageRun (adapterOf bs) (producedExecution bs).staging :=
    (producedExecution bs).stageRun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact adapter_cap_guard_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    rw [producedExecution_staging] at h
    exact stageOutcomeOf_ne_adapterNoMemory (a := adapterOf bs)
      (rt := producedRuntime bs) (by rw [hsite.1]; decide) h
  · intro h
    by_cases hlt : Limits.default.maxInput < bs.size
    · rw [producedStaging_adapterInputTooLong_of_gt hlt] at h
      cases h
    · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
      exact (staging_fallback_excluded (adapterPre_adapterOf hfit)) (h ▸ hrun)
  · intro off h
    exact staging_input_too_long_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    exact alloc_overflow_uninhabited (a := adapterOf bs) (h ▸ hrun)
  · intro h
    rw [producedExecution_staging] at h
    exact stageOutcomeOf_ne_allocFail (a := adapterOf bs)
      (rt := producedRuntime bs) (by rw [hsite.2]; decide) h
  · intro off
    constructor
    · intro h
      have hrun' : StageRun (adapterOf bs) (.adapterInputTooLong off) := h ▸ hrun
      cases hrun' with
      | adapterInputTooLong hg =>
          refine ⟨rfl, ?_⟩
          exact Nat.lt_of_not_le (by
            intro hle
            have h2 : (adapterOf bs).n ≤ Limits.default.maxInput := by
              simpa [adapterOf, AdapterInput.n] using hle
            exact hg ⟨h2, Nat.le_trans h2 inputBound_compatible⟩)
    · intro h
      obtain ⟨rfl, hlt⟩ := h
      exact producedStaging_adapterInputTooLong_of_gt hlt

/-- The source writes only the four reachable status words. -/
theorem sourceStatus_reachable (bs : ByteArray) :
    sourceStatus bs = 0 ∨ sourceStatus bs = 1 ∨
      sourceStatus bs = 2 ∨ sourceStatus bs = 3 := by
  obtain ⟨hcap, hmem, hfall, hstg, hovf, hfail, -⟩ := producedExecution_outcomes bs
  cases h : (producedExecution bs).staging with
  | staged st =>
      cases hr : (pinnedWalk st).res with
      | ok =>
          exact Or.inl (by rw [sourceStatus_staged h]; exact stagedSourceStatus_ok hr)
      | invalid =>
          exact Or.inr (Or.inl (by
            rw [sourceStatus_staged h]; exact stagedSourceStatus_invalid hr))
      | limit =>
          exact Or.inr (Or.inr (Or.inr (by
            rw [sourceStatus_staged h]; exact stagedSourceStatus_limit hr)))
      | aborted =>
          obtain ⟨off, href⟩ := pinnedWalk_abort_refusal hr
          exact Or.inr (Or.inl (by
            rw [sourceStatus_staged h]
            unfold stagedSourceStatus
            rw [hr, href]
            simp [Zjson.ParserProof.Core.TAPE_REJECT_NONCHARACTER]))
  | adapterInputTooLong off =>
      exact Or.inr (Or.inr (Or.inl (sourceStatus_adapterInputTooLong h)))
  | adapterCapGuard => exact absurd h hcap
  | adapterNoMemory => exact absurd h hmem
  | capacityFallback => exact absurd h hfall
  | stagingInputTooLong off => exact absurd h (hstg off)
  | byteOrderMark => exact Or.inr (Or.inl (sourceStatus_byteOrderMark h))
  | badUtf8 off => exact Or.inr (Or.inl (sourceStatus_badUtf8 h))
  | allocOverflow => exact absurd h hovf
  | allocFail => exact absurd h hfail

/-- The status word is zero exactly when the reference accepts. -/
theorem producedStatusAgrees {bs : ByteArray} (hP : ProducedPremises bs) :
    StatusAgreesAt bs (nativeObject bs) := by
  have hutf := producedExecution_utf8 bs
  have hpref := producedExecution_prefilterSound bs hutf
  have hne := producedEarlyStatus_ne hP.image
  unfold StatusAgreesAt
  by_cases hlt : Limits.default.maxInput < bs.size
  · have hz : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := hne.1 hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    constructor
    · intro h0
      exact absurd h0 hz
    · rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    have haccAlloc := producedExecution_sufficient bs
    rcases (producedExecution bs).outcome_trichotomy hpre haccAlloc with
      ⟨st, hst⟩ | hb | ⟨off, hoff⟩
    · have hrun := producedStagedRun hst
      have hstat := producedStagedStatus_iff hP hst
      constructor
      · intro h0
        have hma : ModelAccepts st := hstat.mp h0
        have hwf := stagedWellFormed_of_staged hpre hrun
        have hbranch := stagedBodySpanBranch hpre hrun
        have hpin : (pinnedWalk st).res = LoadsResult.ok :=
          ModelAccepts_pinned_ok hwf hbranch hma
        exact walkSound bs st hst hpin
      · rintro ⟨rt, hp⟩
        apply hstat.mpr
        by_cases hany : st.anyHi = true
        · exact producedPremises_polRefines hst hany ⟨rt, hp⟩
        · have hfalse : st.anyHi = false := by
            cases h : st.anyHi with
            | false => rfl
            | true => exact absurd h hany
          exact (modelAccepts_iff_refOk_skip_branch hpre hrun (hutf st hst)
            (hpref st hst) hfalse).mpr ⟨rt, by
              rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
              exact hp⟩
    · have hz := (producedEarlyStatus_ne hP.image).2.1 hb
      have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
        have h := byteOrderMark_refuses (a := adapterOf bs) hpre
          (by rw [← hb]; exact (producedExecution bs).stageRun)
        rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
          simp [AdapterInput.n], bytesOf_adapterOf] at h
        exact h
      constructor
      · intro h0
        exact absurd h0 hz
      · rintro ⟨rt, hok⟩
        rw [hpar] at hok
        cases hok
    · have hz := (producedEarlyStatus_ne hP.image).2.2 off hoff
      obtain ⟨err, hpar⟩ := utf8Refuses hoff
      constructor
      · intro h0
        exact absurd h0 hz
      · rintro ⟨rt, hok⟩
        rw [hpar] at hok
        cases hok

/-- A refusal replays the reference parser's own `ParseError` and the compiled
entry refuses with it. -/
theorem producedRefusalReplay {bs : ByteArray} (hP : ProducedPremises bs) :
    ∀ err : ParseError, parseBytes Limits.default bs = .error err →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
        parseBytesNativeTape Limits.default bs = .error err := by
  intro err he
  have hstatus := producedStatusAgrees hP
  have hne : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
    intro h0
    exact absurd (hstatus.mp h0) (by
      rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok)
  refine ⟨hne, ?_⟩
  have hdec := decodeNativeOut_error_of_status (l := Limits.default) (input := bs)
    (out := nativeObject bs) (e := err) hne he
  simpa [parseBytesNativeTape, nativeObject] using hdec

theorem producedRefusal_overLimit {bs : ByteArray} (hP : ProducedPremises bs)
    (hlt : Limits.default.maxInput < bs.size) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error .inputTooLong ∧
        parseBytesNativeTape Limits.default bs = .error .inputTooLong := by
  have he : parseBytes Limits.default bs = .error .inputTooLong :=
    parseRef_inputTooLong Limits.default bs (by simpa using hlt)
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hP .inputTooLong he
  exact ⟨hne, he, hnat⟩

theorem producedRefusal_byteOrderMark {bs : ByteArray} (hP : ProducedPremises bs)
    (hb : (producedExecution bs).staging = .byteOrderMark) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error (.invalid .byteOrderMark) ∧
        parseBytesNativeTape Limits.default bs = .error (.invalid .byteOrderMark) := by
  have hrun : StageRun (adapterOf bs) .byteOrderMark := by
    rw [← hb]
    exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    cases hrun with
    | byteOrderMark h1 h2 h3 h4 h5 =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
    have h := byteOrderMark_refuses (a := adapterOf bs) hpre hrun
    rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
      simp [AdapterInput.n], bytesOf_adapterOf] at h
    exact h
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hP (.invalid .byteOrderMark) hpar
  exact ⟨hne, hpar, hnat⟩

theorem producedRefusal_badUtf8 {bs : ByteArray} (hP : ProducedPremises bs) {off : Nat}
    (ho : (producedExecution bs).staging = .badUtf8 off) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ err : ParseError,
        parseBytes Limits.default bs = .error err ∧
          parseBytesNativeTape Limits.default bs = .error err := by
  obtain ⟨err, hpar⟩ := utf8Refuses ho
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hP err hpar
  exact ⟨hne, err, hpar, hnat⟩

theorem producedRefusal_staged {bs : ByteArray} (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hnacc : ¬ ModelAccepts st) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ err : ParseError,
        parseBytes Limits.default bs = .error err ∧
          parseBytesNativeTape Limits.default bs = .error err := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hutf := producedExecution_utf8 bs
  have hpref := producedExecution_prefilterSound bs hutf
  have hstat := producedStagedStatus_iff hP hst
  have hne : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
    intro h0
    exact hnacc (hstat.mp h0)
  have hnr : ¬ ∃ rt : Tape, parseBytes Limits.default bs = .ok rt := by
    rintro ⟨rt, hok⟩
    by_cases hany : st.anyHi = true
    · exact hnacc (producedPremises_polRefines hst hany ⟨rt, hok⟩)
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      exact hnacc ((modelAccepts_iff_refOk_skip_branch hpre hrun
        (hutf st hst) (hpref st hst) hfalse).mpr ⟨rt, by
          rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
          exact hok⟩)
  have herr : ∃ err : ParseError, parseBytes Limits.default bs = .error err := by
    cases hp : parseBytes Limits.default bs with
    | ok rt => exact absurd ⟨rt, hp⟩ hnr
    | error e => exact ⟨e, rfl⟩
  obtain ⟨err, he⟩ := herr
  obtain ⟨-, hnat⟩ := producedRefusalReplay hP err he
  exact ⟨hne, err, he, hnat⟩

private theorem packedToken_lt_two_pow_64 (t : Token)
    (hb : t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
    packedToken t < 2 ^ 64 := by
  obtain ⟨hs, hp⟩ := hb
  cases t with
  | punct p s =>
      cases p <;> exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | null s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | bool b s => cases b <;> exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | number s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp
  | string s => exact packedWord_lt_two_pow_64 _ _ _ (by decide) hs hp

private theorem packedTokens_getD_lt {l : List Token}
    (hb : ∀ t ∈ l, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30)
    {i : Nat} (hi : i < l.length) :
    (packedTokens l).getD i 0 < 2 ^ 64 := by
  have hget : (packedTokens l).getD i 0 = packedToken (l.get ⟨i, hi⟩) := by
    rw [packedTokens, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  rw [hget]
  exact packedToken_lt_two_pow_64 _ (hb _ (List.getElem_mem hi))

private theorem range_getD_map (l : List Nat) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      have hcomp : List.map ((fun i => (a :: t).getD i 0) ∘ Nat.succ)
          (List.range t.length) = List.map (fun i => t.getD i 0) (List.range t.length) := by
        apply List.map_congr_left
        intro i _
        rfl
      rw [hcomp, ih]
      rfl

/-- The accepting walk's success, from the derived body branch: the reference
accepts the same bytes, the walk's tape is the reference's packed tokens, and
the public success projection holds. -/
private theorem producedWalkSuccess (bs : ByteArray) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) (hacc : ModelAccepts st) :
    ∃ rt : Tape, parseBytes Limits.default bs = .ok rt ∧
      (stagedWalk st).state.tape = packedTokens rt.tokens ∧
      (stagedWalk st).state.count = rt.tokens.length ∧ PublicSuccess st rt := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hutf := producedExecution_utf8 bs
  have hpref := producedExecution_prefilterSound bs hutf
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) := by
    by_cases hany : st.anyHi = true
    · exact bodyOracle_of_spanScan (stagedBodySpanScan hpre hrun)
        (hutf st hst) (hpref st hst) hacc.2
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      exact bodyOracle_of_spanScan_skip (stagedBodySpanScan hpre hrun)
        (hutf st hst) (hpref st hst) hfalse
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hwalk : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .ok := by
    simpa [stagedWalk] using hacc.1
  obtain ⟨tape, hparse, htape, hcount, herror, hrefusal, hframe⟩ :=
    scored_accept_tape hsc hbody hwalk
  have hparse' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .ok tape := by
    simpa [stagedEntryInput, stagedBase] using hparse
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  obtain ⟨rt, hrefDoc⟩ :=
    modelAccepts_refOk_branch hpre hrun (hutf st hst) (hpref st hst) hacc
  have hrt : tape = rt := by
    rw [hrefDoc] at hparse'
    injection hparse' with h
    exact h.symm
  have href : parseBytes Limits.default bs = .ok rt := by
    rw [← hdoc]
    exact hrefDoc
  have htapeEq : (stagedWalk st).state.tape =
      (stagedState st).tape ++ packedTokens rt.tokens := by
    simpa [stagedWalk, hrt] using htape
  have hwalkTape : (stagedWalk st).state.tape = packedTokens rt.tokens := by
    rw [htapeEq]
    rfl
  have hwalkCount : (stagedWalk st).state.count = rt.tokens.length := by
    simpa [stagedWalk, hrt] using hcount
  have hpub : PublicSuccess st rt :=
    { tapeEq := htapeEq
      countEq := hwalkCount
      errorEq := by simpa [stagedWalk] using herror
      refusalEq := by simpa [stagedWalk] using hrefusal
      frameEq := by simpa [stagedWalk] using hframe }
  exact ⟨rt, href, hwalkTape, hwalkCount, hpub⟩

theorem producedRefusal_invalid_skip {bs : ByteArray} (hP : ProducedPremises bs)
    {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hany : st.anyHi = false) (hinv : (stagedWalk st).res = .invalid) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      ∃ e : Reject,
        parseBytes Limits.default bs = .error (.invalid e) ∧
          parseBytesNativeTape Limits.default bs = .error (.invalid e) := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hutf := producedExecution_utf8 bs
  have hpref := producedExecution_prefilterSound bs hutf
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) :=
    bodyOracle_of_spanScan_skip (stagedBodySpanScan hpre hrun)
      (hutf st hst) (hpref st hst) hany
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hinv' : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .invalid := by
    simpa [stagedWalk] using hinv
  obtain ⟨e, he⟩ := (scored_reject_class hsc hbody).1 hinv'
  have he' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .error (.invalid e) := by
    simpa [stagedEntryInput, stagedBase] using he
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  have hbs : parseBytes Limits.default bs = .error (.invalid e) := by
    rw [← hdoc]
    exact he'
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hP (.invalid e) hbs
  exact ⟨hne, e, hbs, hnat⟩

theorem producedRefusal_limit_skip {bs : ByteArray} (hP : ProducedPremises bs)
    {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hany : st.anyHi = false) (hlim : (stagedWalk st).res = .limit) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytes Limits.default bs = .error .depthExceeded ∧
        parseBytesNativeTape Limits.default bs = .error .depthExceeded := by
  have hrun := producedStagedRun hst
  have hpre := adapterPre_of_producedStaged hst
  have hutf := producedExecution_utf8 bs
  have hpref := producedExecution_prefilterSound bs hutf
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
      (stagedState st) :=
    bodyOracle_of_spanScan_skip (stagedBodySpanScan hpre hrun)
      (hutf st hst) (hpref st hst) hany
  have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hlim' : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi))
      st) (stagedState st)).res = .limit := by
    simpa [stagedWalk] using hlim
  have he := (scored_reject_class hsc hbody).2.1 hlim'
  have he' : parseBytes Limits.default (docBytes (stagedState st) st.n) =
      .error .depthExceeded := by
    simpa [stagedEntryInput, stagedBase] using he
  have hdoc : docBytes (stagedState st) st.n = bs := by
    rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
  have hbs : parseBytes Limits.default bs = .error .depthExceeded := by
    rw [← hdoc]
    exact he'
  obtain ⟨hne, hnat⟩ := producedRefusalReplay hP .depthExceeded hbs
  exact ⟨hne, hbs, hnat⟩

theorem producedSuccess_layout {bs : ByteArray} (hP : ProducedPremises bs) {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (hacc : ModelAccepts st) :
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape ∧
      (∀ i, i < (stagedWalk st).state.count →
        (producedExecution bs).record i =
          (stagedWalk st).state.tape.getD i 0) := by
  obtain ⟨rt, href, hwalkTape, hwalkCount, -⟩ := producedWalkSuccess bs hst hacc
  have hobs := producedExecution_sourceWrite bs hP.image
  have hrunL := producedStagedRun hst
  have hpreL := adapterPre_of_producedStaged hst
  have hwfL := stagedWellFormed_of_staged hpreL hrunL
  have hbranchL := stagedBodySpanBranch hpreL hrunL
  have hpinL : (pinnedWalk st).res = LoadsResult.ok :=
    ModelAccepts_pinned_ok hwfL hbranchL hacc
  have hpEqL : pinnedWalk st = stagedWalk st :=
    pinnedWalk_eq_stagedWalk_of_not_aborted (by rw [hpinL]; simp)
  have hrecords : sourceRecords bs = (stagedWalk st).state.tape := by
    have hpr : sourceRecords bs = (pinnedWalk st).state.tape := by
      simp [sourceRecords, hst, hpinL]
    rw [hpr, hpEqL]
  have hcount : sourceCount bs = (stagedWalk st).state.count := by
    have hpn : sourceCount bs = (pinnedWalk st).state.count := by
      simp [sourceCount, hst, hpinL]
    rw [hpn, hpEqL]
  have hcountTape : (stagedWalk st).state.count =
      (stagedWalk st).state.tape.length := by
    rw [hwalkCount, hwalkTape]
    simp [packedTokens]
  have hextent : (producedExecution bs).extent =
      16 + 8 * (stagedWalk st).state.count := by
    rw [Execution.extent_eq_call]
    change (nativeObject bs).size = 16 + 8 * (stagedWalk st).state.count
    rw [hobs.extent, hcount]
  have hpoint : ∀ i, i < (stagedWalk st).state.count →
      (producedExecution bs).record i = (stagedWalk st).state.tape.getD i 0 := by
    intro i hi
    have hiLen : i < (sourceRecords bs).length := by
      rw [hrecords, ← hcountTape]
      exact hi
    have hword := hobs.record i hiLen
    have hgetD : (sourceRecords bs).getD i 0 =
        (stagedWalk st).state.tape.getD i 0 := by
      rw [hrecords]
    have hlt : (stagedWalk st).state.tape.getD i 0 < 2 ^ 64 := by
      rw [hwalkTape]
      have hiT : i < rt.tokens.length := by
        rw [← hwalkCount]
        exact hi
      exact packedTokens_getD_lt (tape_spans_bounded href) hiT
    rw [Execution.record_eq_call]
    change (readWord (nativeObject bs) (recordOffset i)).toNat =
      (stagedWalk st).state.tape.getD i 0
    rw [hword, hgetD]
    exact UInt64.toNat_ofNat_of_lt' hlt
  have hrecordsEq : (producedExecution bs).records (stagedWalk st).state.count =
      (stagedWalk st).state.tape := by
    rw [Execution.records_eq_call]
    change (List.range (stagedWalk st).state.count).map
        (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
      (stagedWalk st).state.tape
    have hcongr : (List.range (stagedWalk st).state.count).map
          (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
        (List.range (stagedWalk st).state.count).map
          (fun i => (stagedWalk st).state.tape.getD i 0) := by
      apply List.map_congr_left
      intro i hi
      change (producedExecution bs).record i =
        (stagedWalk st).state.tape.getD i 0
      exact hpoint i (List.mem_range.mp hi)
    rw [hcongr, hcountTape]
    exact range_getD_map (stagedWalk st).state.tape
  exact ⟨hextent, hrecordsEq, hpoint⟩

theorem producedNativeTapeOutput {bs : ByteArray} (hP : ProducedPremises bs) {rt : Tape}
    (href : parseBytes Limits.default bs = .ok rt) :
    NativeTapeOutput (nativeObject bs) rt := by
  by_cases hlt : Limits.default.maxInput < bs.size
  · have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    rw [he] at href
    cases href
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    have haccAlloc := producedExecution_sufficient bs
    have hutf := producedExecution_utf8 bs
    have hpref := producedExecution_prefilterSound bs hutf
    rcases (producedExecution bs).outcome_trichotomy hpre haccAlloc with
      ⟨st, hst⟩ | hb | ⟨off, hoff⟩
    · have hrun := producedStagedRun hst
      have hacc : ModelAccepts st := by
        by_cases hany : st.anyHi = true
        · exact producedPremises_polRefines hst hany ⟨rt, href⟩
        · have hfalse : st.anyHi = false := by
            cases h : st.anyHi with
            | false => rfl
            | true => exact absurd h hany
          exact (modelAccepts_iff_refOk_skip_branch hpre hrun (hutf st hst)
            (hpref st hst) hfalse).mpr ⟨rt, by
              rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
              exact href⟩
      obtain ⟨rt', href', hwalkTape, hwalkCount, hpub⟩ :=
        producedWalkSuccess bs hst hacc
      have hrt : rt' = rt := by
        rw [href] at href'
        injection href' with h
        exact h.symm
      subst rt'
      have hlay := producedSuccess_layout hP hst hacc
      have hext : (nativeObject bs).size =
          16 + 8 * (stagedWalk st).state.count := by
        have h := hlay.1
        rw [Execution.extent_eq_call] at h
        change (nativeObject bs).size = 16 + 8 * (stagedWalk st).state.count at h
        exact h
      have hpack : (List.range (stagedWalk st).state.count).map
          (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
            (stagedWalk st).state.tape := by
        have h := hlay.2.1
        rw [Execution.records_eq_call] at h
        simpa [producedExecution, Execution.ofCall] using h
      have hw : NativeWalkOutput (nativeObject bs) st rt :=
        nativeWalkOutput_of_layout hext hpack hwalkCount hwalkTape
          (tape_spans_bounded href)
      exact nativeTapeOutput_of_walk hpub hw
    · have hpar : parseBytes Limits.default bs = .error (.invalid .byteOrderMark) := by
        have h := byteOrderMark_refuses (a := adapterOf bs) hpre
          (by rw [← hb]; exact (producedExecution bs).stageRun)
        rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
          simp [AdapterInput.n], bytesOf_adapterOf] at h
        exact h
      rw [hpar] at href
      cases href
    · obtain ⟨err, hpar⟩ := utf8Refuses hoff
      rw [hpar] at href
      cases href

structure ProducedStatusOutput (bs : ByteArray) : Prop where
  status : StatusAgreesAt bs (nativeObject bs)
  early : (Limits.default.maxInput < bs.size →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    ((producedExecution bs).staging = .byteOrderMark →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0) ∧
    (∀ off, (producedExecution bs).staging = .badUtf8 off →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0)
  staged : ∀ st, (producedExecution bs).staging = .staged st →
    ((readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 ↔ ModelAccepts st)
  outcomes : (producedExecution bs).staging ≠ .adapterCapGuard ∧
    (producedExecution bs).staging ≠ .adapterNoMemory ∧
    (producedExecution bs).staging ≠ .capacityFallback ∧
    (∀ off, (producedExecution bs).staging ≠ .stagingInputTooLong off) ∧
    (producedExecution bs).staging ≠ .allocOverflow ∧
    (producedExecution bs).staging ≠ .allocFail ∧
    (∀ off, (producedExecution bs).staging = .adapterInputTooLong off ↔
      off = (adapterOf bs).n ∧ Limits.default.maxInput < bs.size)
  replay : ∀ err : ParseError, parseBytes Limits.default bs = .error err →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 ∧
      parseBytesNativeTape Limits.default bs = .error err
  layout : ∀ st, (producedExecution bs).staging = .staged st →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 →
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape
  write : ∀ st, (producedExecution bs).staging = .staged st → ModelAccepts st →
    (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
      (producedExecution bs).records (stagedWalk st).state.count =
        (stagedWalk st).state.tape ∧
      (∀ i, i < (stagedWalk st).state.count →
        (producedExecution bs).record i = (stagedWalk st).state.tape.getD i 0)
  output : ∀ rt : Tape, parseBytes Limits.default bs = .ok rt →
    NativeTapeOutput (nativeObject bs) rt

theorem producedStatusOutput (bs : ByteArray) (hP : ProducedPremises bs) :
    ProducedStatusOutput bs := by
  refine
    { status := producedStatusAgrees hP
      early := producedEarlyStatus_ne hP.image
      staged := fun st hst => producedStagedStatus_iff hP hst
      outcomes := producedExecution_outcomes bs
      replay := fun err he => producedRefusalReplay hP err he
      layout := ?_
      write := ?_
      output := fun rt href => producedNativeTapeOutput hP href }
  · intro st hst hzero
    have hacc : ModelAccepts st := (producedStagedStatus_iff hP hst).mp hzero
    exact ⟨(producedSuccess_layout hP hst hacc).1,
      (producedSuccess_layout hP hst hacc).2.1⟩
  · intro st hst hacc
    exact producedSuccess_layout hP hst hacc

#check ProducedPremises
#check producedExecution_sufficient
#check sourceStatus_eq_zero_iff
#check producedEarlyStatus_ne
#check producedStagedStatus_iff
#check producedExecution_outcomes
#check sourceStatus_reachable
#check producedStatusAgrees
#check producedRefusalReplay
#check producedRefusal_overLimit
#check producedRefusal_byteOrderMark
#check producedRefusal_badUtf8
#check producedRefusal_staged
#check producedRefusal_invalid_skip
#check producedRefusal_limit_skip
#check producedSuccess_layout
#check producedNativeTapeOutput
#check ProducedStatusOutput
#check producedStatusOutput

#print axioms ProducedPremises
#print axioms producedExecution_sufficient
#print axioms sourceStatus_eq_zero_iff
#print axioms producedEarlyStatus_ne
#print axioms producedStagedStatus_iff
#print axioms producedExecution_outcomes
#print axioms sourceStatus_reachable
#print axioms producedStatusAgrees
#print axioms producedRefusalReplay
#print axioms producedRefusal_overLimit
#print axioms producedRefusal_byteOrderMark
#print axioms producedRefusal_badUtf8
#print axioms producedRefusal_staged
#print axioms producedRefusal_invalid_skip
#print axioms producedRefusal_limit_skip
#print axioms producedSuccess_layout
#print axioms producedNativeTapeOutput
#print axioms producedStatusOutput

end

end Zjson.ReleaseFast.Public
