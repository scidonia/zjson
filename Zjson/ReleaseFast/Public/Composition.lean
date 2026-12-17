/-
# Public JSON entry composition under a reduced premise bundle

For every input `bs`, the produced execution's staging is one of the four
reachable outcomes and, on the staged one, the modeled walk terminates with the
step bound, run existence and fuel adequacy (`producedExecution_terminates`);
soundness and bounded completeness at the default limits are composed from the
produced execution's staging facts and the reference parser's correctness
theorems. The instrumented walk terminates at every produced staged outcome with
no premise
(`producedWalk_terminates`); a native refusal is the reference's own
`ParseError` (`produced_native_refuses`); a native success decodes to a
`ValidDocument` over the caller's bytes (`produced_native_sound`); and every
valid document within the default input, depth and token limits is accepted and
decodes to itself (`produced_native_complete`). The status and output
derivations yield `publicTargetAt bs` (`publicTargetAt_of_releasePremises`).

Termination of the compiled entry is not a theorem here: `parseBytesNativeTape`
calls the `opaque` `nativeTapeRun`, whose body is the pinned C adapter, so its
progress is the pin's stock-compiler obligation
(`ExternalAssumption.zigCompilerFidelity`), not a kernel-reduced fact. What the
kernel checks is the modeled produced execution (`producedExecution_terminates`).

The hypothesis is the reduced bundle `ReleasePremises bs`, one row: `image` is
the writer/ABI object layout at the produced execution. The scanning arm's
reference-success-to-model-acceptance direction is the theorem
`producedPremises_polRefines` (and `PolicyWalkComplete`), not a bundle row. The
repaired walk's soundness is the theorem `walkSound`, not a bundle row. The
per-body UTF-8 form
(`producedExecution_utf8`), its prefilter soundness, the derived body branch and
the bad-UTF-8 refusal are theorems at every produced staging, not bundle fields.

The trust row left is the writer/ABI object layout (`image`, the
`writerContract`/`abiObjectLayout` register row: the producer is `opaque`); the
compiled decision's agreement with the model is now the theorem
`producedPremises_polRefines` plus the proved repaired-walk soundness. No
`∀ bs, ReleasePremises bs → …` form and no unconditional `publicTarget`
corollary is stated. The scanning-arm refinement (the derived theorem) is
inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`), the
writer/ABI row excepted. The bundle is conditional per input; `WalkSound`
derives the repaired walk's soundness, and `noncharBytes_pinnedWalk_aborted`
records the raw U+FDD0 refusal.
-/

import Zjson.ReleaseFast.Public.Repaired
import Zjson.ReleaseFast.Public.StatusOutput
import Zjson.ReleaseFast.Public.TermBranch
import Zjson.ReleaseFast.Public.Walk
import Zjson.ReleaseFast.Public.Output
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ParserProof.Safety.Entry
import Zjson.ParserProof.Agreement.ContractEntry
import Zjson.ParserProof.ReferenceFull.FuelAdequacy
import LeanLLVM.JSON.Correct
import LeanLLVM.JSON.ParseNative

set_option autoImplicit false

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.Safety
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Boundary

namespace Zjson.ReleaseFast.Public

noncomputable section

/-- The reduced premise bundle at one input: the writer/ABI object image. The
scanning-arm refinement is the theorem `producedPremises_polRefines` (and
`PolicyWalkComplete`); the per-body UTF-8 form, prefilter soundness, the body
branch, the bad-UTF-8 refusal, and the walk's agreement with the model are
derived, not carried. -/
structure ReleasePremises (bs : ByteArray) : Prop where
  image : NativeObjectImage bs

/-- The bundle is the module bundle `ProducedPremises`, field for field. -/
theorem ReleasePremises.toProducedPremises {bs : ByteArray}
    (h : ReleasePremises bs) : ProducedPremises bs :=
  { image := h.image }

/-- At every produced staged outcome the instrumented walk performs at most
`2 * st.n + 6` steps, its run exists, and the shipped full walk is the
fuel-bounded walk at the pinned fuel and at every larger fuel. -/
theorem producedWalk_terminates (bs : ByteArray) :
    ∀ st, (producedExecution bs).staging = .staged st →
      (walkM (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st)).steps ≤ 2 * st.n + 6 ∧
      (∃ s' r, walkRun (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st) = some (s', r)) ∧
      (∀ m, stagedWalk st =
        walkFuel (2 * (st.n + 9) + 4 + m)
          (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st)) := by
  intro st hst
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]
    exact (producedExecution bs).stageRun
  have hfit : bs.size ≤ Limits.default.maxInput := by
    by_cases hlt : Limits.default.maxInput < bs.size
    · rcases producedExecution_outcomes bs with ⟨_, _, _, _, _, _, hsev⟩
      have hstg := (hsev (adapterOf bs).n).mpr ⟨rfl, hlt⟩
      rw [hstg] at hst
      cases hst
    · exact Nat.le_of_not_gt hlt
  have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
  have hpre' : walkContract.pre
      (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) :=
    ⟨staged_phasePre hpre hrun, rfl, rfl, rfl, rfl⟩
  obtain ⟨hsteps, hrunex⟩ := walk_terminates hpre'
  refine ⟨?_, hrunex, fun m => walkAdmitted_fuel hrun m⟩
  simpa [stagedEntryInput, stagedBase] using hsteps

/-- The produced execution is total: its staging is one of the four reachable
outcomes, and on the staged outcome the instrumented walk terminates with the
step bound, the run existence and the fuel equation. -/
theorem producedExecution_terminates (bs : ByteArray) :
    (∃ off, (producedExecution bs).staging = .adapterInputTooLong off) ∨
      (producedExecution bs).staging = .byteOrderMark ∨
      (∃ off, (producedExecution bs).staging = .badUtf8 off) ∨
      (∃ st, (producedExecution bs).staging = .staged st ∧
        (walkM (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st)).steps ≤ 2 * st.n + 6 ∧
        (∃ s' r, walkRun (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st) = some (s', r)) ∧
        (∀ m, stagedWalk st =
          walkFuel (2 * (st.n + 9) + 4 + m)
            (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st))) := by
  rcases producedExecution_outcomes bs with
    ⟨hcap, hnomem, hfall, hstaging, hover, hfail, -⟩
  cases h : (producedExecution bs).staging with
  | adapterInputTooLong off => exact Or.inl ⟨off, rfl⟩
  | adapterCapGuard => exact absurd h hcap
  | adapterNoMemory => exact absurd h hnomem
  | capacityFallback => exact absurd h hfall
  | stagingInputTooLong off => exact absurd h (hstaging off)
  | byteOrderMark => exact Or.inr (Or.inl rfl)
  | badUtf8 off => exact Or.inr (Or.inr (Or.inl ⟨off, rfl⟩))
  | allocOverflow => exact absurd h hover
  | allocFail => exact absurd h hfail
  | staged st =>
      obtain ⟨hsteps, hrunex, hfuel⟩ := producedWalk_terminates bs st h
      exact Or.inr (Or.inr (Or.inr ⟨st, rfl, hsteps, hrunex, hfuel⟩))

/-- The bundle derives the whole status/output record at the produced
execution. -/
theorem producedStatusOutput_of_releasePremises (bs : ByteArray)
    (h : ReleasePremises bs) : ProducedStatusOutput bs := by
  exact producedStatusOutput bs h.toProducedPremises

/-- Refusal soundness: a native refusal reports the reference parser's own
`ParseError` for the same bytes. -/
theorem produced_native_refuses {bs : ByteArray} (h : ReleasePremises bs)
    {e : ParseError}
    (hbad : parseBytesNativeTape Limits.default bs = .error e) :
    parseBytes Limits.default bs = .error e := by
  have hP := h.toProducedPremises
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees hP
  have hdec : decodeNativeOut Limits.default bs (nativeObject bs) = .error e := by
    simpa [parseBytesNativeTape, nativeObject] using hbad
  have hreff := (decodeRefuses_iff_refRefuses (bs := bs) (out := nativeObject bs)
    (e := e) hstatus).mp hdec
  simpa [refRefuses] using hreff

/-- Soundness: a successful native tape carries the caller's input and the
produced object, its records are the reference's ordered tokens with the
`16 + 8 * count` extent, and it decodes to a value the accepted language
assigns to the input. -/
theorem produced_native_sound {bs : ByteArray} (h : ReleasePremises bs) {t : NativeTape}
    (hok : parseBytesNativeTape Limits.default bs = .ok t) :
    ∃ rt v, parseBytes Limits.default bs = .ok rt ∧
      t.input = bs ∧ t.buffer = (producedExecution bs).returned ∧
      t.tokens = rt.tokens ∧ t.count = rt.tokens.length ∧
      t.buffer.size = 16 + 8 * t.count ∧
      decodeTape { input := t.input, tokens := t.tokens } = some v ∧
      ValidDocument bs v := by
  have hP := h.toProducedPremises
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees hP
  have hok' : decodeNativeOut Limits.default bs (nativeObject bs) = .ok t := by
    simpa [parseBytesNativeTape, nativeObject] using hok
  obtain ⟨hzero, ht⟩ := decodeNativeOut_ok_decompose hok'
  obtain ⟨rt, href⟩ := hstatus.mp hzero
  have hout : NativeTapeOutput (nativeObject bs) rt :=
    producedNativeTapeOutput hP href
  obtain ⟨hrin, htin, htok, hcnt, hext⟩ := nativeSuccess_of_entry hok href hout
  obtain ⟨v, hdec, -, hvalid⟩ := decodeTape_correct Limits.default bs rt href
  have hbuf : t.buffer = nativeObject bs := by rw [ht]
  have htapes : ({ input := t.input, tokens := t.tokens } : Tape) = rt := by
    have h1 : t.input = rt.input := by rw [htin, hrin]
    have h2 : t.tokens = rt.tokens := htok
    rw [h1, h2]
  refine ⟨rt, v, href, htin, ?_, htok, hcnt, hext, ?_, hvalid⟩
  · rw [hbuf, producedExecution_returned]
  · rw [htapes]
    exact hdec

/-- Bounded completeness: every valid document within the default input, depth
and token limits is accepted and decodes to itself. -/
theorem produced_native_complete {bs : ByteArray} (h : ReleasePremises bs)
    {v : LeanLLVM.JSON.Value} (hvalid : ValidDocument bs v)
    (hinput : bs.size ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : NativeTape, parseBytesNativeTape Limits.default bs = .ok t ∧
      t.input = bs ∧ t.buffer = (producedExecution bs).returned ∧
      decodeTape { input := t.input, tokens := t.tokens } = some v := by
  have hP := h.toProducedPremises
  obtain ⟨rt, href, hrin, hdec⟩ := parseRef_complete Limits.default bs v hvalid
    (by simpa [ByteString.length_eq_size] using hinput) hdepth htokens
  have hstatus : StatusAgreesAt bs (nativeObject bs) :=
    producedStatusAgrees hP
  have hzero : (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 :=
    hstatus.mpr ⟨rt, href⟩
  have hok : parseBytesNativeTape Limits.default bs =
      .ok { input := bs, buffer := nativeObject bs,
            count := ((nativeObject bs).size - 16) / 8 } := by
    simpa [parseBytesNativeTape, nativeObject] using
      (decodeNativeOut_ok_of_status (l := Limits.default) (input := bs)
        (out := nativeObject bs) hzero)
  have hout : NativeTapeOutput (nativeObject bs) rt :=
    producedNativeTapeOutput hP href
  obtain ⟨-, htin, htok, -, -⟩ := nativeSuccess_of_entry hok href hout
  let nt : NativeTape := { input := bs, buffer := nativeObject bs,
                           count := ((nativeObject bs).size - 16) / 8 }
  have hok' : parseBytesNativeTape Limits.default bs = .ok nt := hok
  refine ⟨nt, hok', rfl, ?_, ?_⟩
  · exact (producedExecution_returned bs).symm
  · have h1 : nt.input = bs := rfl
    have h2 : nt.tokens = rt.tokens := htok
    rw [h1, h2]
    have htapeeq : ({ input := bs, tokens := rt.tokens } : Tape) = rt := by
      rw [← hrin]
    rw [htapeeq]
    exact hdec

/-- The per-input public target under the reduced bundle. -/
theorem publicTargetAt_of_releasePremises (bs : ByteArray) (h : ReleasePremises bs) :
    publicTargetAt bs := by
  have hP := h.toProducedPremises
  exact publicTargetAt_of_status_output
    (producedStatusAgrees hP)
    (fun _ href => producedNativeTapeOutput hP href)

/-- The scanning-arm refinement (now the derived theorem
`producedPremises_polRefines`) holds at the empty input. -/
theorem releasePremises_residual_holds_at_empty :
    (∀ st, (producedExecution emptyBytes).staging = .staged st → st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default emptyBytes = .ok rt) → ModelAccepts st) := by
  intro st hst hany href
  exact producedPremises_polRefines hst hany href

/-- The lone-quote input refutes the no-unterminated-read residual. -/
theorem loneQuote_not_term : ¬ StagedNoUnterminatedRead loneQuoteStaged := by
  intro hterm
  have hrun : StageRun (adapterOf loneQuoteBytes) (.staged loneQuoteStaged) := by
    have h := (producedExecution loneQuoteBytes).stageRun
    rwa [loneQuote_staged] at h
  have hpre : AdapterPre (adapterOf loneQuoteBytes) := by
    apply adapterPre_adapterOf
    with_unfolding_all decide
  obtain ⟨-, hep, heplen, -⟩ := stagedBodyFields hpre hrun
  have hs := staged_fields hrun
  have hn : loneQuoteStaged.n = 1 := by
    rw [hs.nEq]
    simp [adapterOf, loneQuoteBytes, AdapterInput.n]
  have hdoc : loneQuoteStaged.doc = [0x22] := by
    rw [hs.docEq]
    simp [adapterOf, loneQuoteBytes, AdapterInput.n]
  obtain ⟨hq0, hc1, -, -⟩ := singleQuote_branch_unterminated hpre hrun hn hdoc
  have hk : 0 < loneQuoteStaged.ep.length := by
    rw [heplen, hn]
    omega
  have hcarry : (Zjson.ParserProof.Stage1.alignCarry
      (Zjson.ParserProof.Stage1.docU8 loneQuoteStaged.doc loneQuoteStaged.n)
      (StagedBodyQuote loneQuoteStaged 0)).inside = false := by
    rw [hq0, hdoc, hn]
    with_unfolding_all decide
  have hquote : loneQuoteStaged.doc.getD (StagedBodyQuote loneQuoteStaged 0) 0 = 0x22 := by
    rw [hq0, hdoc]
    rfl
  exact (hterm 0 hk hcarry hquote) hc1

/-- The produced staged payload at the raw U+FDD0 document accepts in the walk:
the policy refusal does not abort the model walk. -/
theorem noncharBytes_stagedWalk_ok :
    (stagedWalk (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))).res =
      LoadsResult.ok := by
  with_unfolding_all decide

/-- The produced staged payload at the raw U+FDD0 document is not a model
acceptance: the policy body step refuses the noncharacter, so the walk's `ok`
does not imply model acceptance. -/
theorem noncharBytes_not_modelAccepts :
    ¬ ModelAccepts (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) := by
  intro hacc
  have hst : (producedExecution noncharBytes).staging =
      .staged (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) :=
    noncharBytes_staged
  have hrun : StageRun (adapterOf noncharBytes)
      (.staged (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))) := by
    rw [← hst]
    exact (producedExecution noncharBytes).stageRun
  have hpre : AdapterPre (adapterOf noncharBytes) := by
    apply adapterPre_adapterOf
    with_unfolding_all decide
  have hk : 0 < (stagedOf (adapterOf noncharBytes)
      (producedRuntime noncharBytes)).ep.length := by
    with_unfolding_all decide
  have hcarry :
      (alignCarry
        (docU8 (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).doc
          (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).n)
        (StagedBodyQuote
          (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)).inside =
        false := by
    with_unfolding_all decide
  have hquote :
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).doc.getD
        (StagedBodyQuote
          (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0) 0 =
        0x22 := by
    with_unfolding_all decide
  have hclose :
      StagedBodyClose
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0 ≠
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).n := by
    with_unfolding_all decide
  have hspan : RawSpanOk
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).doc
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).n
      (StagedBodyQuote
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)
      (StagedBodyClose
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0) := by
    rcases (stagedBodySpanScan hpre hrun).1 0 hk hcarry hquote with hraw | ⟨hc, -⟩
    · exact hraw
    · exact absurd hc hclose
  have hutf : utf8Ok (bodyList
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).doc
      (StagedBodyQuote
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)
      (StagedBodyClose
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)) = true :=
    producedExecution_utf8 noncharBytes
      (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) hst
      0 hk hcarry hquote
  have hne : policyBodyFull
      (stagedBase (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)))
      (StagedBodyQuote
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)
      (StagedBodyClose
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0) 0
      (stagedState (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))) ≠
      stringCoreFull
      (stagedBase (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)))
      (StagedBodyQuote
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0)
      (StagedBodyClose
        (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) 0) 0
      (stagedState (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes))) := by
    with_unfolding_all decide
  rcases stagedBody_step_split_at hspan hutf with hag | href
  · exact hne hag.1
  · exact absurd href (hacc.2 0 hk hcarry hquote)

#print axioms ReleasePremises
#print axioms ReleasePremises.toProducedPremises
#print axioms producedWalk_terminates
#print axioms producedExecution_terminates
#print axioms producedStatusOutput_of_releasePremises
#print axioms produced_native_refuses
#print axioms produced_native_sound
#print axioms produced_native_complete
#print axioms publicTargetAt_of_releasePremises
#print axioms releasePremises_residual_holds_at_empty
#print axioms loneQuote_not_term
#print axioms noncharBytes_stagedWalk_ok
#print axioms noncharBytes_not_modelAccepts

end

end Zjson.ReleaseFast.Public
