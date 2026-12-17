/-
# Status and output observations for one execution

For one actual public execution the producer status word is zero exactly when
the reference accepts the same bytes, the reference's `ParseError` is replayed
verbatim on refusal, and a reference success carries the packed object's
`16 + 8 * count` extent and ordered records. The implementation-side facts are
stated per execution and read off the execution's actual staging outcome; the
staged payload's walk obligations are derived from body cleanliness, prefilter
soundness and the landed walk lemmas. At the empty sufficient execution the
obligations are inhabited.
-/

import Zjson.ReleaseFast.Public.Alloc
import Zjson.ReleaseFast.Public.Entry

set_option autoImplicit false

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Provenance
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBytes
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Boundary

namespace Zjson.ReleaseFast.Public

  structure ExecutionFacts (e : Execution) : Prop where
    overLimit : Limits.default.maxInput < e.input.size → e.status ≠ 0
    bomStatus : e.staging = .byteOrderMark → e.status ≠ 0
    utf8Status : ∀ off, e.staging = .badUtf8 off → e.status ≠ 0
    utf8Refuses : ∀ off, e.staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default e.input = .error err
    stagedStatus : ∀ st, e.staging = .staged st → (e.status = 0 ↔ ModelAccepts st)
    clean : ∀ st, e.staging = .staged st → StagedBodyClean st
    prefilter : ∀ st, e.staging = .staged st → StagedPrefilterSound st
    layout : ∀ st, e.staging = .staged st → e.status = 0 →
      e.extent = 16 + 8 * (stagedWalk st).state.count ∧
        e.records (stagedWalk st).state.count = (stagedWalk st).state.tape
    polRefines : ∀ st, e.staging = .staged st → st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default e.input = .ok rt) → ModelAccepts st

  structure StagedObligations (a : AdapterInput) (st : Staged) : Prop where
    run : StageRun a (.staged st)
    clean : StagedBodyClean st
    pref : StagedPrefilterSound st
    fuel : ∀ m,
      stagedWalk st =
        walkFuel (2 * (st.n + 9) + 4 + m)
          (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st)
    reads : WalkReads st
    frame : Frame (stagedState st) (stagedWalk st).state
    okExtends : (stagedWalk st).res = .ok →
      TapeExtends (stagedState st) (stagedWalk st).state

  theorem StagedObligations.ofFacts {a : AdapterInput} {st : Staged}
      (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
      (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st) :
      StagedObligations a st := by
    exact ⟨hrun, hclean, hpref, fun m => walkAdmitted_fuel hrun m,
      walkAdmitted_reads hpre hrun, walkAdmitted_frame hpre hrun,
      walkAdmitted_ok_tape_extends hpre hrun⟩

  def ExecutionObligations (e : Execution) : Prop :=
    ∀ st, e.staging = .staged st → AdapterPre (adapterOf e.input) →
      StagedObligations (adapterOf e.input) st

  theorem ExecutionObligations.ofFacts (e : Execution) (F : ExecutionFacts e) :
      ExecutionObligations e := by
    intro st hst hpre
    have hrun : StageRun (adapterOf e.input) (.staged st) := by
      rw [← hst]
      exact e.stageRun
    exact StagedObligations.ofFacts hpre hrun (F.clean st hst) (F.prefilter st hst)

  theorem statusAgreesAt_of_error {bs out : ByteArray} {err : ParseError}
      (hne : (readWord out 0 &&& 0xFF).toNat ≠ 0)
      (he : parseBytes Limits.default bs = .error err) :
      StatusAgreesAt bs out := by
    unfold StatusAgreesAt
    constructor
    · intro h0
      exact absurd h0 hne
    · rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok

  theorem Execution.status_overLimit (e : Execution) (F : ExecutionFacts e)
      (hlt : Limits.default.maxInput < e.input.size) :
      StatusAgreesAt e.input e.returned := by
    exact statusAgreesAt_of_error (err := .inputTooLong) (F.overLimit hlt)
      (parseRef_inputTooLong Limits.default e.input (by simpa using hlt))

  theorem Execution.status_byteOrderMark (e : Execution) (F : ExecutionFacts e)
      (hpre : AdapterPre (adapterOf e.input)) (hb : e.staging = .byteOrderMark) :
      StatusAgreesAt e.input e.returned := by
    have hrun : StageRun (adapterOf e.input) .byteOrderMark := by
      rw [← hb]
      exact e.stageRun
    refine statusAgreesAt_of_error (err := .invalid .byteOrderMark) (F.bomStatus hb) ?_
    have h := byteOrderMark_refuses (a := adapterOf e.input) hpre hrun
    rwa [show (adapterOf e.input).data.take (adapterOf e.input).n =
          (adapterOf e.input).data from by simp [AdapterInput.n],
        bytesOf_adapterOf] at h

  theorem Execution.status_badUtf8 (e : Execution) (F : ExecutionFacts e)
      {off : Nat} (hoff : e.staging = .badUtf8 off) :
      StatusAgreesAt e.input e.returned := by
    obtain ⟨err, he⟩ := F.utf8Refuses off hoff
    exact statusAgreesAt_of_error (F.utf8Status off hoff) he

  theorem Execution.no_capacityFallback (e : Execution) :
      e.staging ≠ .capacityFallback := by
    intro h
    have hrun : StageRun (adapterOf e.input) .capacityFallback := by
      rw [← h]
      exact e.stageRun
    cases hrun with
    | capacityFallback h1 h2 h3 =>
        apply h3
        refine ⟨?_, ?_⟩
        · show (adapterOf e.input).n ≤ (adapterOf e.input).cap
          exact Nat.le_refl _
        · show (adapterOf e.input).n ≤ (adapterOf e.input).maxTokens
          rw [show (adapterOf e.input).maxTokens = Limits.default.maxTokens from rfl,
            default_limits_maxTokens]
          simpa only [adapterOf] using h1.1

  theorem Execution.status_policy (e : Execution) (F : ExecutionFacts e)
      (hpre : AdapterPre (adapterOf e.input)) {st : Staged}
      (hst : e.staging = .staged st) (hany : st.anyHi = true) :
      StatusAgreesAt e.input e.returned := by
    unfold StatusAgreesAt
    have hrun : StageRun (adapterOf e.input) (.staged st) := by
      rw [← hst]
      exact e.stageRun
    have hdoc : docBytes (stagedState st) st.n = e.input := by
      rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
    have hstatus := F.stagedStatus st hst
    constructor
    · intro h0
      have hacc : ModelAccepts st :=
        hstatus.mp (by simpa [Execution.status] using h0)
      obtain ⟨rt, hp⟩ :=
        modelAccepts_refOk hpre hrun (F.clean st hst) (F.prefilter st hst) hacc
      exact ⟨rt, by rwa [hdoc] at hp⟩
    · rintro ⟨rt, hp⟩
      simpa [Execution.status] using
        hstatus.mpr (F.polRefines st hst hany ⟨rt, hp⟩)

  theorem Execution.status_ordinary (e : Execution) (F : ExecutionFacts e)
      (hpre : AdapterPre (adapterOf e.input)) {st : Staged}
      (hst : e.staging = .staged st) (hany : st.anyHi = false) :
      StatusAgreesAt e.input e.returned := by
    unfold StatusAgreesAt
    have hrun : StageRun (adapterOf e.input) (.staged st) := by
      rw [← hst]
      exact e.stageRun
    have hdoc : docBytes (stagedState st) st.n = e.input := by
      rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
    have hstatus := F.stagedStatus st hst
    constructor
    · intro h0
      have hacc : ModelAccepts st :=
        hstatus.mp (by simpa [Execution.status] using h0)
      obtain ⟨rt, hp⟩ :=
        modelAccepts_refOk hpre hrun (F.clean st hst) (F.prefilter st hst) hacc
      exact ⟨rt, by rwa [hdoc] at hp⟩
    · rintro ⟨rt, hp⟩
      have hacc : ModelAccepts st :=
        (modelAccepts_iff_refOk_skip hpre hrun (F.clean st hst) (F.prefilter st hst)
          hany).mpr ⟨rt, by rw [hdoc]; exact hp⟩
      simpa [Execution.status] using hstatus.mpr hacc

  theorem Execution.statusAgrees (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) :
      StatusAgreesAt e.input e.returned := by
    by_cases hlt : Limits.default.maxInput < e.input.size
    · exact e.status_overLimit F hlt
    · have hfit : e.input.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
      have hpre : AdapterPre (adapterOf e.input) := adapterPre_adapterOf hfit
      rcases e.outcome_trichotomy hpre h with ⟨st, hst⟩ | hb | ⟨off, hoff⟩
      · by_cases hany : st.anyHi = true
        · exact e.status_policy F hpre hst hany
        · have hfalse : st.anyHi = false := by
            cases hh : st.anyHi with
            | false => rfl
            | true => exact absurd hh hany
          exact e.status_ordinary F hpre hst hfalse
      · exact e.status_byteOrderMark F hpre hb
      · exact e.status_badUtf8 F hoff

  theorem Execution.nativeStatusAgrees (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) :
      NativeStatusAgrees e.input := by
    simpa [NativeStatusAgrees, e.returnedEq] using e.statusAgrees F h

  theorem Execution.refusal_replay (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) (err : ParseError) :
      parseBytesNativeTape Limits.default e.input = .error err ↔
        parseBytes Limits.default e.input = .error err := by
    simpa [parseBytesNativeTape, nativeObject, refRefuses, e.returnedEq] using
      decodeRefuses_iff_refRefuses (bs := e.input) (out := e.returned) (e := err)
        (e.statusAgrees F h)

  theorem nativeWalkOutput_of_layout {out : ByteArray} {st : Staged} {rt : Tape}
      (hextent : out.size = 16 + 8 * (stagedWalk st).state.count)
      (hpack : (List.range (stagedWalk st).state.count).map
        (fun i => (readWord out (recordOffset i)).toNat) =
          (stagedWalk st).state.tape)
      (hcount : (stagedWalk st).state.count = rt.tokens.length)
      (htape : (stagedWalk st).state.tape = packedTokens rt.tokens)
      (hbounds : ∀ t ∈ rt.tokens, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
      NativeWalkOutput out st rt := by
    refine ⟨hextent, hpack, ?_⟩
    rw [hcount]
    have h1 : (List.range rt.tokens.length).map
          (fun i => recordToken (readWord out (recordOffset i))) =
        (List.range rt.tokens.length).map
          (fun i => recordToken (UInt64.ofNat ((readWord out (recordOffset i)).toNat))) := by
      apply List.map_congr_left
      intro i hi
      rw [UInt64.ofNat_toNat]
    rw [h1]
    have h2 : (List.range rt.tokens.length).map
          (fun i => (readWord out (recordOffset i)).toNat) = packedTokens rt.tokens := by
      rw [show rt.tokens.length = (stagedWalk st).state.count from hcount.symm]
      exact hpack.trans htape
    have h3 : List.map (fun i => recordToken (UInt64.ofNat ((readWord out (recordOffset i)).toNat)))
          (List.range rt.tokens.length)
        = List.map (fun w => recordToken (UInt64.ofNat w))
          (List.map (fun i => (readWord out (recordOffset i)).toNat)
            (List.range rt.tokens.length)) := by
      rw [List.map_map]
      rfl
    rw [h3, h2]
    exact recordToken_packedTokens rt.tokens hbounds

  theorem Execution.nativeTapeOutput (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) {rt : Tape}
      (href : parseBytes Limits.default e.input = .ok rt) :
      NativeTapeOutput e.returned rt := by
    by_cases hlt : Limits.default.maxInput < e.input.size
    · have he : parseBytes Limits.default e.input = .error .inputTooLong :=
        parseRef_inputTooLong Limits.default e.input (by simpa using hlt)
      rw [he] at href
      cases href
    · have hfit : e.input.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
      have hpre : AdapterPre (adapterOf e.input) := adapterPre_adapterOf hfit
      rcases e.outcome_trichotomy hpre h with ⟨st, hst⟩ | hb | ⟨off, hoff⟩
      · have hrun : StageRun (adapterOf e.input) (.staged st) := by
          rw [← hst]
          exact e.stageRun
        have hdoc : docBytes (stagedState st) st.n = e.input := by
          rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
        have hhref : parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
          rw [hdoc]
          exact href
        have hacc : ModelAccepts st := by
          by_cases hany : st.anyHi = true
          · exact F.polRefines st hst hany ⟨rt, href⟩
          · have hfalse : st.anyHi = false := by
              cases hh : st.anyHi with
              | false => rfl
              | true => exact absurd hh hany
            exact (modelAccepts_iff_refOk_skip hpre hrun (F.clean st hst)
              (F.prefilter st hst) hfalse).mpr ⟨rt, hhref⟩
        have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩
            (stagedState st) := by
          by_cases hany : st.anyHi = true
          · intro k hk hcarry hquote
            rcases stagedBody_step_split (F.clean st hst) hk hcarry hquote with
              hag | hrefuse
            · exact hag.2
            · exact absurd hrefuse (hacc.2 k hk hcarry hquote)
          · have hfalse : st.anyHi = false := by
              cases hh : st.anyHi with
              | false => rfl
              | true => exact absurd hh hany
            exact bodyOracle_of_stagedBodySafe
              (stagedBodySafe_of_stagedBodyClean (F.clean st hst)
                (stagedBodyNoNoncharacter_of_skip (F.prefilter st hst) hfalse))
        have hsc := staged_scoredPre (a := adapterOf e.input) (st := st)
          (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
        have hwalk : (walkFull
            (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st)).res = .ok := by
          simpa [stagedWalk] using hacc.1
        obtain ⟨tape, hparse, htape, hcount, -, -, -⟩ :=
          scored_accept_tape hsc hbody hwalk
        have hparse' : parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape := by
          simpa [stagedEntryInput, stagedBase] using hparse
        have hwalkCount : (stagedWalk st).state.count = tape.tokens.length := by
          simpa [stagedWalk] using hcount
        have hwalkTape : (stagedWalk st).state.tape =
            (stagedState st).tape ++ packedTokens tape.tokens := by
          simpa [stagedWalk] using htape
        have hrt : tape = rt := by
          rw [hhref] at hparse'
          cases hparse'
          rfl
        have hwalkCount' : (stagedWalk st).state.count = rt.tokens.length := by
          rw [hwalkCount, hrt]
        have htapeRt : (stagedWalk st).state.tape = packedTokens rt.tokens := by
          rw [hwalkTape, hrt]
          simp [stagedState]
        have hlayout := F.layout st hst (F.stagedStatus st hst |>.mpr hacc)
        have hw : NativeWalkOutput e.returned st rt :=
          nativeWalkOutput_of_layout hlayout.1 hlayout.2 hwalkCount' htapeRt
            (tape_spans_bounded href)
        refine ⟨?_, ?_, ?_⟩
        · rw [hw.extent, hwalkCount']
        · rw [← hwalkCount', hw.packed, htapeRt]
        · rw [← hwalkCount']
          exact hw.decode
      · have hrun : StageRun (adapterOf e.input) .byteOrderMark := by
          rw [← hb]
          exact e.stageRun
        have hpar : parseBytes Limits.default e.input = .error (.invalid .byteOrderMark) := by
          have h' := byteOrderMark_refuses (a := adapterOf e.input) hpre hrun
          rwa [show (adapterOf e.input).data.take (adapterOf e.input).n =
                (adapterOf e.input).data from by simp [AdapterInput.n],
              bytesOf_adapterOf] at h'
        rw [hpar] at href
        cases href
      · obtain ⟨err, hpar⟩ := F.utf8Refuses off hoff
        rw [hpar] at href
        cases href

  theorem Execution.outputProjections (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) {rt : Tape}
      (href : parseBytes Limits.default e.input = .ok rt) :
      e.extent = 16 + 8 * rt.tokens.length ∧
        e.records rt.tokens.length = packedTokens rt.tokens := by
    obtain ⟨hext, hpack⟩ := e.nativeTapeOutput F h href
    exact ⟨by simpa [Execution.extent] using hext, hpack⟩

  structure ExecutionObservations (e : Execution) : Prop where
    status : StatusAgreesAt e.input e.returned
    replay : ∀ err : ParseError,
      parseBytesNativeTape Limits.default e.input = .error err ↔
        parseBytes Limits.default e.input = .error err
    output : ∀ rt : Tape, parseBytes Limits.default e.input = .ok rt →
      NativeTapeOutput e.returned rt
    obligations : ExecutionObligations e

  theorem Execution.observations (e : Execution) (F : ExecutionFacts e)
      (h : e.AllocationSufficient) :
      ExecutionObservations e := by
    exact
      { status := e.statusAgrees F h
        replay := e.refusal_replay F h
        output := fun rt href => e.nativeTapeOutput F h (rt := rt) href
        obligations := ExecutionObligations.ofFacts e F }

  theorem witness_clean :
      StagedBodyClean (stagedOf (adapterOf emptyBytes) sufficientRuntime) := by
    have hdoc : (stagedOf (adapterOf emptyBytes) sufficientRuntime).doc = [] := by
      simp [stagedOf, adapterOf, emptyBytes, AdapterInput.n]
    refine ⟨⟨?_⟩, ?_⟩
    · intro k hk hcarry hquote
      rw [hdoc] at hquote
      simp at hquote
    · intro k hk hcarry hquote
      rw [hdoc] at hquote
      simp at hquote

  theorem witness_prefilter :
      StagedPrefilterSound (stagedOf (adapterOf emptyBytes) sufficientRuntime) := by
    have hdoc : (stagedOf (adapterOf emptyBytes) sufficientRuntime).doc = [] := by
      simp [stagedOf, adapterOf, emptyBytes, AdapterInput.n]
    intro hany k hk hcarry hquote
    rw [hdoc] at hquote
    simp at hquote

  theorem witness :
      ExecutionObligations (Execution.ofCall emptyBytes sufficientRuntime) ∧
        StatusAgreesAt adapterTrueBytes adapterOutTrue ∧
        NativeTapeOutput adapterOutTrue adapterReferenceTrue := by
    refine ⟨?_, statusAgrees_witness, nativeOutput_witness⟩
    intro st hst hpre
    have hs : st = stagedOf (adapterOf emptyBytes) sufficientRuntime :=
      StageOutcome.staged.inj (hst.symm.trans empty_sufficient_staged)
    have hrun : StageRun (adapterOf emptyBytes) (.staged st) := by
      rw [← hst]
      exact (Execution.ofCall emptyBytes sufficientRuntime).stageRun
    rw [hs] at hrun ⊢
    exact StagedObligations.ofFacts hpre hrun witness_clean witness_prefilter

#print axioms StagedObligations.ofFacts
#print axioms ExecutionObligations.ofFacts
#print axioms statusAgreesAt_of_error
#print axioms Execution.status_overLimit
#print axioms Execution.status_byteOrderMark
#print axioms Execution.status_badUtf8
#print axioms Execution.no_capacityFallback
#print axioms Execution.status_policy
#print axioms Execution.status_ordinary
#print axioms Execution.statusAgrees
#print axioms Execution.nativeStatusAgrees
#print axioms Execution.refusal_replay
#print axioms nativeWalkOutput_of_layout
#print axioms Execution.nativeTapeOutput
#print axioms Execution.outputProjections
#print axioms Execution.observations
#print axioms witness_clean
#print axioms witness_prefilter
#print axioms witness

end Zjson.ReleaseFast.Public
