/-
# The repaired public target under the per-execution trust boundary

For every input, the public target holds at that input once the eight
per-execution facts of the compiled producer are supplied at the execution the
pinned call produces for that input: the status word agrees with the
reference's decision, a refusal replays the reference's `ParseError`, the
scanning arm refines the model, and a reference success carries the packed
object's `16 + 8 * count` extent and ordered records. The eight facts are
separate hypotheses, read at `producedExecution bs` for each input; the ninth,
prefilter soundness, is derived at every produced staging from the carried
per-body UTF-8 premise, so the public theorems do not take it as a hypothesis.
The produced execution's adapter and staging allocations both succeed by
construction, so the public theorems carry no separate allocation hypothesis.
The stock-Zig, FFI, ABI and helper trust is recorded separately by reusing the
safety boundary and pin assumption registers.
The produced runtime's escape list is the vendored escape specification's
positions and its noncharacter carry is the modeled candidate-byte helper
`twHasNoncharByte` on the document's logical bytes; the compiled escape-list
builder is not modeled, so the staging assumption `escapeListUnmodeled`
carries that trust. Prefilter soundness is derived at every produced staging
from that carry and the carried per-body UTF-8 form, so the trust row
`prefilterSoundness` remains about the abstract boundary rather than the
produced execution.
`publicTarget` and
`allocationSufficientTarget` are both proved conditional on the eight universal
hypotheses; neither is proved unconditionally, and `repairedTargetStatus`
records that scope.
-/

import Zjson.ReleaseFast.Public.Alloc
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Observe
import Zjson.ReleaseFast.Safety.Boundary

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
open Zjson.ReleaseFast.Safety

namespace Zjson.ReleaseFast.Public

inductive ExecutionFactsField where
  | overLimit
  | bomStatus
  | utf8Status
  | utf8Refuses
  | stagedStatus
  | clean
  | prefilter
  | layout
  | polRefines
deriving Repr, DecidableEq

def ExecutionFactsField.statement : ExecutionFactsField → String
  | .overLimit => "an input above the default limit has a nonzero producer status word"
  | .bomStatus => "the byte-order-mark staging branch has a nonzero producer status word"
  | .utf8Status => "the bad-UTF-8 staging branch has a nonzero producer status word"
  | .utf8Refuses => "the bad-UTF-8 staging branch's reference parse is refused"
  | .stagedStatus => "on a staged outcome the status word is zero exactly when the compiled model accepts"
  | .clean => "the staged walk body is clean"
  | .prefilter => "the staged walk's noncharacter prefilter is sound"
  | .layout => "on a zero status the object is the header plus one record per walk word, in walk order"
  | .polRefines => "on the scanning arm a reference success is a model acceptance"

def ExecutionFactsField.assumption : ExecutionFactsField → ExternalAssumption
  | .overLimit => .abiObjectLayout
  | .bomStatus => .abiObjectLayout
  | .utf8Status => .abiObjectLayout
  | .utf8Refuses => .adapterRefusalReplay
  | .stagedStatus => .nativeDecisionAgreement
  | .clean => .externContracts
  | .prefilter => .externContracts
  | .layout => .abiObjectLayout
  | .polRefines => .nativeDecisionAgreement

def executionFactFields : List ExecutionFactsField :=
  [.overLimit, .bomStatus, .utf8Status, .utf8Refuses, .stagedStatus,
   .clean, .prefilter, .layout, .polRefines]

theorem executionFactFields_complete (f : ExecutionFactsField) :
    f ∈ executionFactFields := by
  cases f <;> decide

set_option maxRecDepth 1000000 in
theorem executionFactFields_named :
    executionFactFields.all (fun f => decide (f.statement ≠ "")) = true := by
  decide

theorem executionFactFields_pinned :
    executionFactFields.all
      (fun f => decide (f.assumption ∈ externalAssumptions)) = true := by
  decide

def trustBoundaryItems : List BoundaryItem :=
  [.externBodyTrust, .cMemoryAbiFidelity, .stockZigTranscription, .noFallback,
   .writerContract]

structure TrustBoundary : Prop where
  items : trustBoundaryItems = boundaryItems
  itemsComplete : ∀ b : BoundaryItem, b ∈ trustBoundaryItems
  itemsNamed : trustBoundaryItems.all
    (fun b => decide (b.statement ≠ "")) = true
  itemsPinned : trustBoundaryItems.all
    (fun b => decide (b.r1Assumption ∈ externalAssumptions)) = true
  factsPinned : executionFactFields.all
    (fun f => decide (f.assumption ∈ externalAssumptions)) = true
  pinAssumptionsNamed : externalAssumptions.all
    (fun a => decide (a.statement ≠ "")) = true

theorem trustBoundary : TrustBoundary := by
  refine ⟨rfl, ?_, ?_, ?_, executionFactFields_pinned, externalAssumptions_named⟩
  · intro b
    cases b <;> decide
  · rw [List.all_eq_true]
    intro b _
    exact decide_eq_true (boundaryItem_explicit b).2
  · rw [List.all_eq_true]
    intro b _
    exact decide_eq_true (boundaryItem_r1 b)

theorem publicTargetAt_of_status_output {bs : ByteArray}
    (hstatus : NativeStatusAgrees bs)
    (houtput : ∀ (rt : Tape), parseBytes Limits.default bs = .ok rt →
      NativeTapeOutput (nativeObject bs) rt) :
    publicTargetAt bs := by
  unfold publicTargetAt
  refine ⟨?_, ?_⟩
  · intro _
    refine ⟨nativeOk_iff_refOk hstatus, ?_,
      fun e => nativeRefuses_iff_refRefuses hstatus⟩
    intro t hok
    have hrok : refOk bs := (nativeOk_iff_refOk hstatus).mp ⟨t, hok⟩
    unfold refOk at hrok
    obtain ⟨rt, href⟩ := hrok
    have hproj := nativeSuccess_of_entry (bs := bs) (t := t) (rt := rt) hok href
      (houtput rt href)
    exact ⟨rt, href, hproj.1, hproj.2.1, hproj.2.2.1, hproj.2.2.2.1,
      hproj.2.2.2.2⟩
  · intro hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    have hs : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
      intro h0
      obtain ⟨rt, hok⟩ := hstatus.mp h0
      rw [he] at hok
      cases hok
    exact ⟨decodeNativeOut_error_of_status hs he, he⟩

theorem publicTargetAt_of_executionFacts (e : Execution)
    (hAlloc : e.AllocationSufficient)
    (overLimit : Limits.default.maxInput < e.input.size → e.status ≠ 0)
    (bomStatus : e.staging = .byteOrderMark → e.status ≠ 0)
    (utf8Status : ∀ off, e.staging = .badUtf8 off → e.status ≠ 0)
    (utf8Refuses : ∀ off, e.staging = .badUtf8 off →
      ∃ err : ParseError, parseBytes Limits.default e.input = .error err)
    (stagedStatus : ∀ st, e.staging = .staged st →
      (e.status = 0 ↔ ModelAccepts st))
    (clean : ∀ st, e.staging = .staged st → StagedBodyClean st)
    (prefilter : ∀ st, e.staging = .staged st → StagedPrefilterSound st)
    (layout : ∀ st, e.staging = .staged st → e.status = 0 →
      e.extent = 16 + 8 * (stagedWalk st).state.count ∧
        e.records (stagedWalk st).state.count = (stagedWalk st).state.tape)
    (polRefines : ∀ st, e.staging = .staged st → st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default e.input = .ok rt) → ModelAccepts st) :
    publicTargetAt e.input := by
  have F : ExecutionFacts e :=
    ⟨overLimit, bomStatus, utf8Status, utf8Refuses, stagedStatus, clean, prefilter,
      layout, polRefines⟩
  refine publicTargetAt_of_status_output (e.nativeStatusAgrees F hAlloc) ?_
  intro rt href
  have h := e.nativeTapeOutput F hAlloc href
  rw [e.returnedEq] at h
  exact h

/-- Invert the staging outcome: a `.staged` result carries exactly the staged
payload that `stagedOf` builds from the runtime observations. -/
private theorem stagedOf_of_stageOutcomeOf_staged {a : AdapterInput}
    {rt : RuntimeState} {st : Staged} (h : stageOutcomeOf a rt = .staged st) :
    st = stagedOf a rt := by
  unfold stageOutcomeOf at h
  repeat' split at h
  all_goals (try cases h)
  all_goals rfl

/-- At a produced staging the model's prefilter premise is a theorem,
conditional on the carried per-body UTF-8 form: a false dispatch flag
`!asciiDocument && twHasNoncharByte` forces the candidate helper false, and a
UTF-8-valid, candidate-free body carries no policy noncharacter. -/
theorem producedExecution_prefilterSound (bs : ByteArray)
    (hutf : ∀ st, (producedExecution bs).staging = .staged st → StagedBodyUtf8 st) :
    ∀ st, (producedExecution bs).staging = .staged st →
      StagedPrefilterSound st := by
  intro st hst
  rw [producedExecution_staging] at hst
  have hst' : st = stagedOf (adapterOf bs) (producedRuntime bs) :=
    stagedOf_of_stageOutcomeOf_staged hst
  subst hst'
  intro hany
  have hhelper : twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n) = false := by
    by_cases hh : twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n) = true
    · exfalso
      have had : asciiDocument (adapterOf bs).data (adapterOf bs).n = true := by
        by_cases h : asciiDocument (adapterOf bs).data (adapterOf bs).n = true
        · exact h
        · exfalso
          have hf : asciiDocument (adapterOf bs).data (adapterOf bs).n = false := by
            cases h' : asciiDocument (adapterOf bs).data (adapterOf bs).n <;> simp_all
          have htrue : (stagedOf (adapterOf bs) (producedRuntime bs)).anyHi = true := by
            simp [stagedOf, producedRuntime, hf, hh]
          rw [hany] at htrue
          cases htrue
      have hall : ∀ b ∈ (adapterOf bs).data.take (adapterOf bs).n, b < 0x80 := by
        simpa [asciiDocument] using had
      have hfalse := twHasNoncharByte_eq_false_of_all_lt hall
      rw [hh] at hfalse
      cases hfalse
    · cases h' : twHasNoncharByte ((adapterOf bs).data.take (adapterOf bs).n) with
      | false => rfl
      | true => exact absurd h' hh
  intro k hk hcarry hquote
  exact twBodyScan_nonchar_false_of_utf8Ok_of_noCandidate _
    (hutf _ hst k hk hcarry hquote)
    (twHasNoncharByte_eq_false_of_bodyList hhelper)

/-- The produced execution is allocation-sufficient: both produced allocation
sites returned memory. -/
theorem producedExecution_allocationSufficient (bs : ByteArray) :
    (producedExecution bs).AllocationSufficient := by
  change (producedRuntime bs).adapterAlloc = .sufficient ∧
    (producedRuntime bs).stagingAlloc = .sufficient
  exact producedRuntime_sites bs

/-- The per-input public target at the produced execution, with prefilter
soundness derived there rather than supplied. -/
theorem publicTargetAt_of_producedExecutionFacts (bs : ByteArray)
    (overLimit : Limits.default.maxInput < (producedExecution bs).input.size →
      (producedExecution bs).status ≠ 0)
    (bomStatus : (producedExecution bs).staging = .byteOrderMark →
      (producedExecution bs).status ≠ 0)
    (utf8Status : ∀ off, (producedExecution bs).staging = .badUtf8 off →
      (producedExecution bs).status ≠ 0)
    (utf8Refuses : ∀ off, (producedExecution bs).staging = .badUtf8 off →
      ∃ err : ParseError,
        parseBytes Limits.default (producedExecution bs).input = .error err)
    (stagedStatus : ∀ st, (producedExecution bs).staging = .staged st →
      ((producedExecution bs).status = 0 ↔ ModelAccepts st))
    (clean : ∀ st, (producedExecution bs).staging = .staged st →
      StagedBodyClean st)
    (layout : ∀ st, (producedExecution bs).staging = .staged st →
      (producedExecution bs).status = 0 →
      (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
        (producedExecution bs).records (stagedWalk st).state.count =
          (stagedWalk st).state.tape)
    (polRefines : ∀ st, (producedExecution bs).staging = .staged st →
      st.anyHi = true →
        (∃ rt : Tape,
          parseBytes Limits.default (producedExecution bs).input = .ok rt) →
          ModelAccepts st) :
    publicTargetAt bs := by
  have h := publicTargetAt_of_executionFacts (producedExecution bs)
    (producedExecution_allocationSufficient bs) overLimit bomStatus utf8Status
    utf8Refuses stagedStatus clean
    (producedExecution_prefilterSound bs (fun st hst => (clean st hst).utf8)) layout
    polRefines
  have hinput : (producedExecution bs).input = bs := rfl
  rw [hinput] at h
  exact h

/-- The allocation-sufficient public target, conditional on the eight facts
read at each input's produced execution. -/
theorem allocationSufficientTarget_of_executionFacts
    (overLimit : ∀ bs : ByteArray,
      Limits.default.maxInput < (producedExecution bs).input.size →
        (producedExecution bs).status ≠ 0)
    (bomStatus : ∀ bs : ByteArray,
      (producedExecution bs).staging = .byteOrderMark →
        (producedExecution bs).status ≠ 0)
    (utf8Status : ∀ (bs : ByteArray) (off : Nat),
      (producedExecution bs).staging = .badUtf8 off →
        (producedExecution bs).status ≠ 0)
    (utf8Refuses : ∀ (bs : ByteArray) (off : Nat),
      (producedExecution bs).staging = .badUtf8 off →
        ∃ err : ParseError,
          parseBytes Limits.default (producedExecution bs).input = .error err)
    (stagedStatus : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st →
        ((producedExecution bs).status = 0 ↔ ModelAccepts st))
    (clean : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st → StagedBodyClean st)
    (layout : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st →
        (producedExecution bs).status = 0 →
        (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
          (producedExecution bs).records (stagedWalk st).state.count =
            (stagedWalk st).state.tape)
    (polRefines : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st → st.anyHi = true →
        (∃ rt : Tape,
          parseBytes Limits.default (producedExecution bs).input = .ok rt) →
          ModelAccepts st) :
    allocationSufficientTarget := by
  intro e _
  exact publicTargetAt_of_producedExecutionFacts e.input
    (overLimit e.input) (bomStatus e.input) (utf8Status e.input)
    (utf8Refuses e.input) (stagedStatus e.input) (clean e.input)
    (layout e.input) (polRefines e.input)

/-- The public target, conditional on the eight facts read at each input's
produced execution. -/
theorem publicTarget_of_executionFacts
    (overLimit : ∀ bs : ByteArray,
      Limits.default.maxInput < (producedExecution bs).input.size →
        (producedExecution bs).status ≠ 0)
    (bomStatus : ∀ bs : ByteArray,
      (producedExecution bs).staging = .byteOrderMark →
        (producedExecution bs).status ≠ 0)
    (utf8Status : ∀ (bs : ByteArray) (off : Nat),
      (producedExecution bs).staging = .badUtf8 off →
        (producedExecution bs).status ≠ 0)
    (utf8Refuses : ∀ (bs : ByteArray) (off : Nat),
      (producedExecution bs).staging = .badUtf8 off →
        ∃ err : ParseError,
          parseBytes Limits.default (producedExecution bs).input = .error err)
    (stagedStatus : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st →
        ((producedExecution bs).status = 0 ↔ ModelAccepts st))
    (clean : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st → StagedBodyClean st)
    (layout : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st →
        (producedExecution bs).status = 0 →
        (producedExecution bs).extent = 16 + 8 * (stagedWalk st).state.count ∧
          (producedExecution bs).records (stagedWalk st).state.count =
            (stagedWalk st).state.tape)
    (polRefines : ∀ (bs : ByteArray) (st : Staged),
      (producedExecution bs).staging = .staged st → st.anyHi = true →
        (∃ rt : Tape,
          parseBytes Limits.default (producedExecution bs).input = .ok rt) →
          ModelAccepts st) :
    publicTarget := by
  exact allocationSufficientTarget_iff_publicTarget.mp
    (allocationSufficientTarget_of_executionFacts
      overLimit bomStatus utf8Status utf8Refuses stagedStatus clean layout
      polRefines)

theorem witness_executionFacts :
    ExecutionFacts (Execution.ofCall emptyBytes exhaustedRuntime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    have hsize : emptyBytes.size = 0 := by with_unfolding_all decide
    have hlt' : Limits.default.maxInput < emptyBytes.size := hlt
    rw [hsize] at hlt'
    exact absurd hlt' (by omega)
  · intro h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro off h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro off h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h _
    rw [empty_exhausted_nomem] at h
    cases h
  · intro st h _ _
    rw [empty_exhausted_nomem] at h
    cases h

theorem witness_agreement :
    StatusAgreesAt adapterTrueBytes adapterOutTrue ∧
      (∀ (rt : Tape), parseBytes Limits.default adapterTrueBytes = .ok rt →
        NativeTapeOutput adapterOutTrue rt) := by
  refine ⟨statusAgrees_witness, ?_⟩
  intro rt href
  rw [stTrue_ref_true] at href
  cases href
  exact nativeOutput_witness

theorem witness_families :
    ExecutionFacts (Execution.ofCall emptyBytes exhaustedRuntime) ∧
      StatusAgreesAt adapterTrueBytes adapterOutTrue ∧
      NativeTapeOutput adapterOutTrue adapterReferenceTrue ∧
      (Execution.ofCall emptyBytes sufficientRuntime).AllocationSufficient := by
  exact ⟨witness_executionFacts, witness_agreement.1, nativeOutput_witness,
    empty_sufficient_staged_and_sufficient.1⟩

/-- The raw U+FDD0 input: valid UTF-8 and non-ASCII. -/
def noncharBytes : ByteArray :=
  ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]

/-- The pinned call never produces `sufficientRuntime` at `noncharBytes`: the
noncharacter carries differ. -/
theorem sufficientRuntime_not_producedRuntime_nonchar :
    ¬ ProducedRuntime noncharBytes sufficientRuntime := by
  intro h
  change sufficientRuntime = producedRuntime noncharBytes at h
  have hnc : (producedRuntime noncharBytes).noncharHi = true := by
    rw [producedRuntime_noncharHi, twHasNoncharByte_eq_any]
    with_unfolding_all decide
  have hfalse : sufficientRuntime.noncharHi = false := rfl
  have h' := congrArg RuntimeState.noncharHi h
  rw [hfalse, hnc] at h'
  cases h'

/-- The `"é"` document: a valid two-byte UTF-8 body inside a JSON string. -/
def eAcuteBytes : ByteArray := ByteString.literal [0x22, 0xC3, 0xA9, 0x22]

/-- The pinned dispatch flag is false on `"é"`: the document is not ASCII, but
its logical bytes carry no candidate byte. -/
theorem eAcute_pin_anyHi :
    (!asciiDocument (adapterOf eAcuteBytes).data (adapterOf eAcuteBytes).n &&
      twHasNoncharByte
        ((adapterOf eAcuteBytes).data.take (adapterOf eAcuteBytes).n)) = false := by
  rw [twHasNoncharByte_eq_any]
  with_unfolding_all decide

/-- The produced staged payload's dispatch flag is false on `"é"`. -/
theorem eAcute_produced_anyHi :
    (stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)).anyHi = false := by
  rw [producedStaged_anyHi]
  exact eAcute_pin_anyHi

/-- The pinned call stages `"é"`. -/
theorem eAcute_staged :
    (producedExecution eAcuteBytes).staging =
      .staged (stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)) := by
  change stageOutcomeOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes) = _
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses,
      stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

/-- The `"é"` document selects the empty arm: no escape list and a false
dispatch flag. -/
theorem eAcute_arm :
    (producedExecution eAcuteBytes).arm? = some .empty := by
  have hsome : (producedExecution eAcuteBytes).staged? =
      some (stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)) := by
    rw [Execution.staged?_eq_some_iff]
    exact eAcute_staged
  rw [Execution.arm?_eq _ hsome]
  have hnxp : (stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)).nxp = 0 := by
    with_unfolding_all decide
  rw [hnxp, eAcute_produced_anyHi, dispatchArm_false_zero]

/-- The produced staged payload's dispatch flag is true on raw U+FDD0: the
candidate byte `0xB7` occurs in the document. -/
theorem noncharBytes_produced_anyHi :
    (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).anyHi = true := by
  rw [producedStaged_anyHi]
  have hnot : asciiDocument (adapterOf noncharBytes).data
      (adapterOf noncharBytes).n = false := by
    with_unfolding_all decide
  have hcand : twHasNoncharByte
      ((adapterOf noncharBytes).data.take (adapterOf noncharBytes).n) = true := by
    rw [twHasNoncharByte_eq_any]
    with_unfolding_all decide
  rw [hnot, hcand]
  rfl

/-- The pinned call stages raw U+FDD0. -/
theorem noncharBytes_staged :
    (producedExecution noncharBytes).staging =
      .staged (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) := by
  change stageOutcomeOf (adapterOf noncharBytes) (producedRuntime noncharBytes) = _
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses,
      stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

/-- The raw U+FDD0 document selects the scanning arm. -/
theorem noncharBytes_arm :
    (producedExecution noncharBytes).arm? = some .pol := by
  have hsome : (producedExecution noncharBytes).staged? =
      some (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)) := by
    rw [Execution.staged?_eq_some_iff]
    exact noncharBytes_staged
  rw [Execution.arm?_eq _ hsome]
  have hnxp : (stagedOf (adapterOf noncharBytes) (producedRuntime noncharBytes)).nxp = 0 := by
    with_unfolding_all decide
  rw [hnxp, noncharBytes_produced_anyHi, dispatchArm_true]

/-- Every input has a produced runtime. -/
theorem producedRuntime_exists_all_inputs :
    ∀ bs : ByteArray, ∃ rt, ProducedRuntime bs rt := by
  exact producedRuntime_exists

/-- The lone-quote input: a one-byte document holding only the opening quote. -/
def loneQuoteBytes : ByteArray :=
  ByteString.literal [0x22]

/-- The adapter view of `loneQuoteBytes` at the default limits. -/
private def loneQuoteInput : AdapterInput :=
  { data := [0x22], maxInput := Limits.default.maxInput,
    maxDepth := Limits.default.maxDepth, maxTokens := Limits.default.maxTokens }

/-- The adapter view of the lone-quote input is `loneQuoteInput`. -/
private theorem loneQuote_adapter : adapterOf loneQuoteBytes = loneQuoteInput := by
  simp [adapterOf, loneQuoteBytes, loneQuoteInput]

/-- The staged payload the pinned call produces at the lone-quote input. -/
noncomputable def loneQuoteStaged : Staged :=
  stagedOf loneQuoteInput (producedRuntime loneQuoteBytes)

/-- The lone-quote regression: the produced payload's span is not terminated, so
`StagedBodyClean` is false there. -/
theorem loneQuote_not_clean : ¬ StagedBodyClean loneQuoteStaged := by
  intro hc
  have hs := hc.span.spanOk 0 (by with_unfolding_all decide)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
  have impossible := hs.2.2.1
  exact (by with_unfolding_all decide :
    ¬ (epAt (stagedBase loneQuoteStaged) (0+1) < loneQuoteStaged.n)) impossible

/-- The pinned call stages the lone-quote input at `loneQuoteStaged`. -/
theorem loneQuote_staged :
    (producedExecution loneQuoteBytes).staging = .staged loneQuoteStaged := by
  change stageOutcomeOf (adapterOf loneQuoteBytes)
    (producedRuntime loneQuoteBytes) = _
  rw [loneQuote_adapter]
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses,
      stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

def repairedTargetStatus : String :=
  "publicTarget and allocationSufficientTarget are proved conditional on eight universal per-execution fact hypotheses at the produced execution, with prefilter soundness derived there; no unconditional correctness is claimed"

#print axioms ExecutionFactsField
#print axioms ExecutionFactsField.statement
#print axioms ExecutionFactsField.assumption
#print axioms executionFactFields
#print axioms executionFactFields_complete
#print axioms executionFactFields_named
#print axioms executionFactFields_pinned
#print axioms trustBoundaryItems
#print axioms TrustBoundary
#print axioms trustBoundary
#print axioms publicTargetAt_of_status_output
#print axioms publicTargetAt_of_executionFacts
#print axioms allocationSufficientTarget_of_executionFacts
#print axioms publicTarget_of_executionFacts
#print axioms witness_executionFacts
#print axioms witness_agreement
#print axioms witness_families
#print axioms repairedTargetStatus
#print axioms noncharBytes
#print axioms producedExecution_allocationSufficient
#print axioms publicTargetAt_of_producedExecutionFacts
#print axioms sufficientRuntime_not_producedRuntime_nonchar
#print axioms producedRuntime_exists_all_inputs
#print axioms producedExecution_prefilterSound
#print axioms eAcuteBytes
#print axioms eAcute_pin_anyHi
#print axioms eAcute_produced_anyHi
#print axioms eAcute_staged
#print axioms eAcute_arm
#print axioms noncharBytes_produced_anyHi
#print axioms noncharBytes_staged
#print axioms noncharBytes_arm
#print axioms loneQuoteBytes
#print axioms loneQuoteStaged
#print axioms loneQuote_not_clean
#print axioms loneQuote_staged

end Zjson.ReleaseFast.Public
