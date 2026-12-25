/-
Source entry-point contracts, reachability, fused-model agreement and
non-vacuity witnesses.

This module closes the four parser entry rows over the concrete full source
operation instance `sourceFullInvOps`:

* C14: `parseValueHere`, `parseArray` and `parseObject` composed method
  outcomes unconditionally over `sourceFullInvOps`;
* C15: the full `Parser.run` composed outcome, cursor/refusal facts and
  no-fuel-exhaustion contract without a `ParserInvOps` premise;
* C16: the source `parseLiteralRun` dispatch sites require nonempty frames;
* C17: source `Parser.run` agreement with `ModelFused.fusedParseWith` and the
  DOM value denotation `ParserValueDenotes`;
* C18: concrete non-vacuity witnesses for accepted and refused documents.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntryFrameLemmas
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntryFusedAgreement
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18WitnessLemmas
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTrace
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserInvOpsWiring
import Zjson.ParserProof.FusedRefinement.ParserDocumentMem
import Zjson.ParserProof.FusedRefinement.ParserScratchPayload
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.Entry

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## C14: entry and container source contracts over `sourceFullInvOps` -/

theorem parseValueHere_source_contract_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (depth : Nat) {s : ParserState} (hinv : ParserInv S s) :
    ParserComposedMethodOutcome S s
      (parseValueHereSourceInv (sourceFullInvOps S A E hA hL hU) depth s) := by
  exact parseValueHereSourceInv_contract (S := S)
    (sourceFullInvOps S A E hA hL hU) hA depth hinv

theorem parseArray_source_contract_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (depth : Nat) {s : ParserState} (hinv : ParserInv S s)
    (hlt : s.i < s.n) :
    ParserComposedMethodOutcome S s
      (parseArraySourceInv (sourceFullInvOps S A E hA hL hU) depth s) := by
  exact parseArraySourceInv_contract (S := S)
    (sourceFullInvOps S A E hA hL hU) hA depth hinv hlt

theorem parseObject_source_contract_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (depth : Nat) {s : ParserState} (hinv : ParserInv S s)
    (hlt : s.i < s.n) :
    ParserComposedMethodOutcome S s
      (parseObjectSourceInv (sourceFullInvOps S A E hA hL hU) depth s) := by
  exact parseObjectSourceInv_contract (S := S)
    (sourceFullInvOps S A E hA hL hU) hA depth hinv hlt

/-- Concrete entry/container contract instances over the sample singletons,
`m1Alloc` and `dictEnv`. -/
theorem parseEntrySource_witnesses :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    (let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseValueHereSourceInv H 0 s0)) ∧
    (let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseArraySourceInv H 0 s0)) ∧
    (let s0 := witnessState (ByteString.literal [0x7B, 0x7D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseObjectSourceInv H 0 s0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ParserInv sampleSingletons
        (witnessState (ByteString.literal [0x5B, 0x5D]) 0
          witnessRootSink) :=
      witnessRootSink_parserInv (ByteString.literal [0x5B, 0x5D]) 0
        (Nat.zero_le _)
    exact parseValueHere_source_contract_full (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) 0 h0
  · have h0 : ParserInv sampleSingletons
        (witnessState (ByteString.literal [0x5B, 0x5D]) 0
          witnessRootSink) :=
      witnessRootSink_parserInv (ByteString.literal [0x5B, 0x5D]) 0
        (Nat.zero_le _)
    have hlt : (witnessState (ByteString.literal [0x5B, 0x5D]) 0
        witnessRootSink).i <
        (witnessState (ByteString.literal [0x5B, 0x5D]) 0
          witnessRootSink).n := by decide
    exact parseArray_source_contract_full (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) 0 h0 hlt
  · have h0 : ParserInv sampleSingletons
        (witnessState (ByteString.literal [0x7B, 0x7D]) 0
          witnessRootSink) :=
      witnessRootSink_parserInv (ByteString.literal [0x7B, 0x7D]) 0
        (Nat.zero_le _)
    have hlt : (witnessState (ByteString.literal [0x7B, 0x7D]) 0
        witnessRootSink).i <
        (witnessState (ByteString.literal [0x7B, 0x7D]) 0
          witnessRootSink).n := by decide
    exact parseObject_source_contract_full (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) 0 h0 hlt

/-! ## C15: full `Parser.run` contract -/

theorem parserRun_source_contract_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) :
    ParserRunComposedOutcome S s
        (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s) ∧
    (∀ t, parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s = .ok t →
      t.cacheOn = parserCacheUsable s ∧ t.i = s.n ∧
        t.refusal = s.refusal) ∧
    (∀ t e, parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s =
        .error t e →
      t.cacheOn = parserCacheUsable s ∧
        (e ≠ .refused → t.refusal = s.refusal)) ∧
    ParserOutcomeNotOutOfFuel
      (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s) := by
  exact parserRunSourceInv_contract (S := S)
    (sourceFullInvOps S A E hA hL hU) hA hinv

/-! ## C16: reachable `parseLiteralRun` call sites have nonempty frames -/

/-- A source `parseArrayLoop` literal-run dispatch step: the loop dispatches on
the leading literal byte (`t`, `f` or `n`) at `s` and invokes
`ops.parseLiteralRun s`, yielding post-state `s'`. -/
def ParserArrayLoopLiteralDispatch (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (s s' : ParserState) : Prop :=
  s.i < s.n ∧
    ∃ (lead : UInt8),
      s.doc[s.i]? = some lead ∧
        (lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E) ∧
          ∃ r : ScanOutcome ParserState,
            (sourceFullInvOps S A E hA hL hU).ops.parseLiteralRun s = r ∧
              r.state = s'

/-- States reachable in the source `parseArrayLoop` from an array entry:
`parseArray`'s nonempty-array branch opens an array frame through
`sinkBeginCall false` after `openState`, and each loop continuation follows
the source value dispatch `arrayAfterValueInv` and the
`arrayTailChoiceInv` continuation. -/
inductive ParserArrayLoopReachable (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    Nat → Nat → ParserState → ParserState → Prop
  /-- The nonempty-array branch enters the loop with a freshly opened array
  frame. -/
  | beginArray (fuel depth : Nat) (s s1 s2 : ParserState)
      (hshape : s.n = s.doc.size)
      (hstart : s.i < s.n)
      (hopenByte : s.doc[s.i]? = some 0x5B)
      (hopenState : s1 = openState s)
      (hnonempty : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D))
      (hbegin : sinkBeginCall false s1 = (s2, .ok ())) :
      ParserArrayLoopReachable S A E hA hL hU (fuel + 1) depth s s2
  /-- One source loop iteration advances to its tail continuation state. -/
  | continue (fuel depth : Nat) (s_entry s s' : ParserState)
      (hreach : ParserArrayLoopReachable S A E hA hL hU (fuel + 1) depth
        s_entry s)
      (hi : s.i < s.n)
      (lead : UInt8) (hlead : s.doc[s.i]? = some lead)
      (htail : ∃ s1 : ParserState,
        arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) fuel depth s lead =
            .ok s1 ∧
          arrayTailChoiceInv (sourceFullInvOps S A E hA hL hU) s1 = .cont s') :
      ParserArrayLoopReachable S A E hA hL hU fuel depth s_entry s'

/-- A source `parseLiteralRun` call reachable inside the loop: `s` is a loop
state reachable from an array entry through `beginArray` and loop
continuations, whose leading byte is literal so the loop dispatches
`ops.parseLiteralRun s`, yielding post-state `s'`. -/
def ParserLiteralRunReachableCall (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (fuel depth : Nat) (s s' : ParserState) : Prop :=
  (∃ s_entry : ParserState,
      ParserArrayLoopReachable S A E hA hL hU (fuel + 1) depth s_entry s) ∧
    ParserArrayLoopLiteralDispatch S A E hA hL hU s s'

theorem ParserArrayLoopReachable_frames_nonempty {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    ∀ (fuel depth : Nat) (sEntry s : ParserState),
      ParserArrayLoopReachable S A E hA hL hU fuel depth sEntry s →
        s.snk.base.frames ≠ [] := by
  intro fuel depth sEntry s hreach
  induction hreach with
  | beginArray fuel depth s s1 s2 hshape hstart hopenByte hopenState hnonempty hbegin =>
      have hlen := sinkBeginCall_ok_frames_length (isObject := false) hbegin
      intro h0
      rw [h0, List.length_nil] at hlen
      omega
  | «continue» fuel depth s_entry s s' hreach hi lead hlead htail ih =>
      intro h0
      obtain ⟨s1, hafter, htailc⟩ := htail
      have hlenAfter := arrayAfterValueInv_ok_frames_length
        (sourceFullInvOps S A E hA hL hU)
        (sourceFullOps_frames_hU S A E hA hL hU) hafter
      have hcons := arrayTailChoiceInv_cont_frames
        (sourceFullInvOps S A E hA hL hU) htailc
      have hs1eq : s1.snk.base.frames = [] := by
        rw [← hcons]
        exact h0
      have hlen1 : s1.snk.base.frames.length = 0 := by
        rw [hs1eq, List.length_nil]
      rw [hlen1] at hlenAfter
      apply ih
      exact List.length_eq_zero_iff.mp hlenAfter.symm

/-- Every source loop `parseLiteralRun` dispatch reached from an array entry
occurs with a nonempty frame stack. -/
theorem parseLiteralRun_callsite_frames_nonempty {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) {fuel depth : Nat}
    {s s' : ParserState}
    (hcall : ParserLiteralRunReachableCall S A E hA hL hU fuel depth s s') :
    s.snk.base.frames ≠ [] := by
  rcases hcall with ⟨⟨s_entry, hreach⟩, _⟩
  exact ParserArrayLoopReachable_frames_nonempty (S := S) (A := A) (E := E)
    hA hL hU (fuel + 1) depth s_entry s hreach

/-- Run-level literal-run dispatch invariant: every source array-loop
literal-run call reachable along an entry trace from `s0` occurs with a
nonempty frame stack. -/
def ParserRunLiteralRunCallsFramesNonempty (S : Singletons) (A : AllocOp)
    (E : Env) (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (s0 : ParserState) : Prop :=
  ∀ (fuel depth : Nat) (s s' : ParserState),
    ParserArrayLoopReachable S A E hA hL hU (fuel + 1) depth s0 s →
      ParserArrayLoopLiteralDispatch S A E hA hL hU s s' →
        s.snk.base.frames ≠ []

theorem parseLiteralRun_empty_frames_unreachable_from_run {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) {s0 : ParserState}
    (hinv : ParserInv S s0) :
    ParserRunLiteralRunCallsFramesNonempty S A E hA hL hU s0 := by
  intro fuel depth s s' hreach hdispatch
  exact parseLiteralRun_callsite_frames_nonempty (S := S) (A := A) (E := E)
    hA hL hU ⟨⟨s0, hreach⟩, hdispatch⟩

/-! ## C17: source run agreement with `ModelFused` and DOM denotation -/

theorem parserRun_fusedModel_agreement {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s0 : ParserState} (hinv0 : ParserInv S s0)
    (hcacheContent : ParserKeyCacheContent s0)
    (hsize : s0.n = s0.doc.size) (hpos : s0.i = 0)
    (hnoBOM : ¬ HasBOMB s0.doc)
    (hutf : ModelFused.strictUtf8 s0.doc = true)
    (r : ScanOutcome ParserState)
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s0 = r) :
    match r with
    | .ok t =>
        ∃ p : ModelFused.Parsed 0,
          ModelFused.fusedParseWith s0.doc (ModelFused.docFuel s0.doc) =
            .ok p.value ∧
          ∃ slot, ParserRootSlot t.snk slot ∧
            (ParserValueDenotes S t.mem t.snk slot p.value ∨
             ParserNullPlaceholder t.snk slot)
    | .error t .refused =>
        ∃ out, ModelFused.fusedParseWith s0.doc (ModelFused.docFuel s0.doc) =
            out ∧
          ((t.refusal.depth = true ∧
              out = .depthExceeded t.refusal.offset) ∨
            (t.refusal.depth = false ∧
              ∃ rr, out = .invalid rr ∧
                rr.offset = t.refusal.offset ∧
                sinkReasonOfModel rr.reason = t.refusal.reason))
    | .error t e => e ≠ .refused
    | .outOfFuel t => False := by
  exact parserRun_fusedModel_agreement_aux (S := S) (A := A) (E := E)
    hA hL hU hinv0 hcacheContent hsize hpos hnoBOM hutf r h

/-- Total C17 agreement without a strict-UTF-8 premise: accepted runs give the
model value and DOM denotation; refused runs either resolve to the structural
refusal/depth mapping under strict UTF-8 or to the whole-document `badUtf8`
verdict otherwise; and the run is never out of fuel.  Non-refused error
outcomes are left untouched here; their propagation is handled at the catch
switch by `ParserFrameCoverage.materializeInnerParserExit_nonRefused_error`. -/
theorem parserRun_fusedModel_agreement_total {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s0 : ParserState} (hinv0 : ParserInv S s0)
    (hcacheContent : ParserKeyCacheContent s0)
    (hsize : s0.n = s0.doc.size) (hpos : s0.i = 0)
    (hnoBOM : ¬ HasBOMB s0.doc)
    (r : ScanOutcome ParserState)
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s0 = r) :
    (∀ t, r = .ok t →
        ∃ p : ModelFused.Parsed 0,
          ModelFused.fusedParseWith s0.doc (ModelFused.docFuel s0.doc) =
            .ok p.value ∧
          ∃ slot, ParserRootSlot t.snk slot ∧
            (ParserValueDenotes S t.mem t.snk slot p.value ∨
             ParserNullPlaceholder t.snk slot)) ∧
    (∀ t, r = .error t .refused →
        ∃ out, ModelFused.fusedParseWith s0.doc (ModelFused.docFuel s0.doc) =
            out ∧
          ((ModelFused.strictUtf8 s0.doc = true ∧
              ((t.refusal.depth = true ∧
                  out = .depthExceeded t.refusal.offset) ∨
                (t.refusal.depth = false ∧
                  ∃ rr, out = .invalid rr ∧
                    rr.offset = t.refusal.offset ∧
                    sinkReasonOfModel rr.reason = t.refusal.reason))) ∨
            (ModelFused.strictUtf8 s0.doc = false ∧
              out = .invalid ⟨.badUtf8, s0.doc.length⟩))) ∧
    (∀ t, r = .outOfFuel t → False) := by
  let H := sourceFullInvOps S A E hA hL hU
  cases r with
  | ok t =>
      refine ⟨?_, ?_, ?_⟩
      · intro t' hEq
        injection hEq with ht
        subst ht
        exact parserRun_fusedModel_agreement_ok (S := S) (A := A) (E := E)
          hA hL hU hinv0 hcacheContent hsize hpos hnoBOM h
      · intro _ hEq
        cases hEq
      · intro _ hEq
        cases hEq
  | error t e =>
      by_cases he : e = .refused
      · subst he
        refine ⟨?_, ?_, ?_⟩
        · intro _ hEq
          cases hEq
        · intro t' hEq
          injection hEq with htEq
          subst htEq
          by_cases hutf : ModelFused.strictUtf8 s0.doc = true
          · have hbase := parserRun_fusedModel_agreement (S := S) (A := A)
              (E := E) hA hL hU hinv0 hcacheContent hsize hpos hnoBOM hutf
              (.error t .refused) h
            simp only at hbase
            obtain ⟨out, hf, hm⟩ := hbase
            exact ⟨out, hf, Or.inl ⟨hutf, hm⟩⟩
          · have hfalse : ModelFused.strictUtf8 s0.doc = false := by
              cases hst : ModelFused.strictUtf8 s0.doc with
              | false => rfl
              | true => exact absurd hst hutf
            have hf := parserRun_refused_nonUtf8 (S := S) (A := A) (E := E)
              hA hL hU hinv0 hcacheContent hsize hpos hnoBOM hfalse h
            exact ⟨.invalid ⟨.badUtf8, s0.doc.length⟩, hf,
              Or.inr ⟨hfalse, rfl⟩⟩
        · intro _ hEq
          cases hEq
      · refine ⟨?_, ?_, ?_⟩
        · intro _ hEq
          cases hEq
        · intro _ hEq
          injection hEq with _ heq
          exact absurd heq he
        · intro _ hEq
          cases hEq
  | outOfFuel t =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ hEq
        cases hEq
      · intro _ hEq
        cases hEq
      · intro _ _
        exfalso
        have hno := (parserRunSourceInv_contract (S := S) H hA hinv0).2.2.2
        unfold ParserOutcomeNotOutOfFuel at hno
        rw [h] at hno
        exact hno

/-! ## C18: concrete non-vacuity witnesses -/

private theorem witness_array_struct :
    let doc := ByteString.literal
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
       0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (s1 s2 s_post : ParserState),
      s0.doc[s0.i]? = some 0x5B ∧
      s1 = openState s0 ∧
      ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) ∧
      sinkBeginCall false s1 = (s2, .ok ()) ∧
      ParserLiteralRunReachableCall sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)
        (2 * (s0.n - s0.i + 1)) 0 s2 s_post ∧
      s2.snk.base.frames ≠ [] := by
  dsimp only
  let doc := ByteString.literal
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
     0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  let s1 := openState s0
  have hshape : s0.n = s0.doc.size := rfl
  have hpos : s0.i + 1 < s0.n := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((s0.doc[s0.i + 1]?).getD 0).toNat = false := by decide
  have hs1eq : s1 = { s0 with i := s0.i + 1 } :=
    openState_nonws_of_sample hshape hpos hnw
  have hopenByte : s0.doc[s0.i]? = some 0x5B := by decide
  have hstart : s0.i < s0.n := by decide
  have hframes1 : s1.snk.base.frames = [] := by
    rw [hs1eq]
    rfl
  have hneMax : ([] : List FusedFrame).length ≠ maxFrames := by
    simp [maxFrames]
  have hFusedBegin : FusedBeginDenotes s1.snk.base false =
      .ok { s1.snk.base with
        frames := ([] : List FusedFrame) ++
          [({ isObject := false,
              start := s1.snk.base.refs.stack.length,
              failed := false } : FusedFrame)] } := by
    unfold FusedBeginDenotes
    rw [hframes1]
    rw [if_neg (by simpa using hneMax)]
  let s2 := (sinkBeginCall false s1).1
  have hbegin : sinkBeginCall false s1 = (s2, .ok ()) := by
    dsimp only [s2]
    unfold sinkBeginCall
    rw [hFusedBegin]
  have hs2eq : s2 = { s1 with snk := { s1.snk with base :=
      { s1.snk.base with
        frames := ([] : List FusedFrame) ++
          [({ isObject := false,
              start := s1.snk.base.refs.stack.length,
              failed := false } : FusedFrame)] } } } := by
    dsimp only [s2]
    unfold sinkBeginCall
    rw [hFusedBegin]
  have hs2frames : s2.snk.base.frames ≠ [] := by
    rw [hs2eq]
    simp
  have hnonempty : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) := by
    rw [hs1eq]
    decide
  have hreach : ParserArrayLoopReachable sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
      (2 * (s0.n - s0.i + 1) + 1) 0 s0 s2 := by
    refine ParserArrayLoopReachable.beginArray
      (fuel := 2 * (s0.n - s0.i + 1)) (depth := 0)
      (s := s0) (s1 := s1) (s2 := s2) rfl hstart hopenByte rfl
      hnonempty hbegin
  let r := (sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseLiteralRun s2
  let s_post := r.state
  have hdispatch : ParserArrayLoopLiteralDispatch
      sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) s2 s_post := by
    refine ⟨?_, 0x74, ?_, Or.inl rfl, r, rfl, rfl⟩
    · rw [hs2eq]
      rw [hs1eq]
      decide
    · rw [hs2eq]
      rw [hs1eq]
      decide
  refine ⟨s1, s2, s_post, hopenByte, rfl, hnonempty, hbegin, ?_,
    hs2frames⟩
  exact ⟨⟨s0, hreach⟩, hdispatch⟩

/-- Source execution on `[true, false]` enters `parseLiteralRun` inside an
open array frame and constructs the two-element boolean array. -/
theorem witness_array_parseLiteralRun_frames :
    let doc := ByteString.literal
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
       0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    ∃ (s1 s2 s_post : ParserState),
      s0.doc[s0.i]? = some 0x5B ∧
      s1 = openState s0 ∧
      ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) ∧
      sinkBeginCall false s1 = (s2, .ok ()) ∧
      ParserLiteralRunReachableCall sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)
        (2 * (s0.n - s0.i + 1)) 0 s2 s_post ∧
      s2.snk.base.frames ≠ [] ∧
      ∃ (t : ParserState) (slot : Option ObjId),
        parseArraySourceInv H 0 s0 = .ok t ∧
        ParserInv sampleSingletons t ∧
        ParserRootSlot t.snk slot ∧
        ParserValueDenotes sampleSingletons t.mem t.snk slot
          (.array [.bool true, .bool false]) := by
  dsimp only
  have hw := witness_array_struct
  dsimp only at hw
  obtain ⟨s1, s2, s_post, hdoc, hs1, hnonempty, hbegin, hcall, hframes⟩ := hw
  have harr := witness_c18_parseArraySourceInv_true_false
  dsimp only at harr
  obtain ⟨t, slot, hparsed, hinv, hroot, hval⟩ := harr
  exact ⟨s1, s2, s_post, hdoc, hs1, hnonempty, hbegin, hcall, hframes,
    t, slot, hparsed, hinv, hroot, hval⟩

/-- The entry run on a framed array-literal document never reaches an
empty-frame `parseLiteralRun` dispatch. -/
theorem witness_parserRun_empty_frames_unreachable :
    let doc := ByteString.literal
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
       0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ParserRunLiteralRunCallsFramesNonempty sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) s0 ∧
    ∃ (s1 s2 s_post : ParserState),
      s0.doc[s0.i]? = some 0x5B ∧
      s1 = openState s0 ∧
      ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) ∧
      sinkBeginCall false s1 = (s2, .ok ()) ∧
      ParserLiteralRunReachableCall sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)
        (2 * (s0.n - s0.i + 1)) 0 s2 s_post ∧
      s2.snk.base.frames ≠ [] := by
  dsimp only
  let doc := ByteString.literal
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
     0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  refine ⟨?_, ?_⟩
  · exact parseLiteralRun_empty_frames_unreachable_from_run
      (S := sampleSingletons) (A := m1Alloc) (E := dictEnv)
      m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions) hinv0
  · let s1 := openState s0
    have hshape : s0.n = s0.doc.size := rfl
    have hpos : s0.i + 1 < s0.n := by decide
    have hnw : Zjson.ParserProof.Core.isWsSpace
        ((s0.doc[s0.i + 1]?).getD 0).toNat = false := by decide
    have hs1eq : s1 = { s0 with i := s0.i + 1 } :=
      openState_nonws_of_sample hshape hpos hnw
    have hopenByte : s0.doc[s0.i]? = some 0x5B := by decide
    have hstart : s0.i < s0.n := by decide
    have hframes1 : s1.snk.base.frames = [] := by
      rw [hs1eq]
      rfl
    have hneMax : ([] : List FusedFrame).length ≠ maxFrames := by
      simp [maxFrames]
    have hFusedBegin : FusedBeginDenotes s1.snk.base false =
        .ok { s1.snk.base with
          frames := ([] : List FusedFrame) ++
            [({ isObject := false,
                start := s1.snk.base.refs.stack.length,
                failed := false } : FusedFrame)] } := by
      unfold FusedBeginDenotes
      rw [hframes1]
      rw [if_neg (by simpa using hneMax)]
    let s2 := (sinkBeginCall false s1).1
    have hbegin : sinkBeginCall false s1 = (s2, .ok ()) := by
      dsimp only [s2]
      unfold sinkBeginCall
      rw [hFusedBegin]
    have hs2eq : s2 = { s1 with snk := { s1.snk with base :=
        { s1.snk.base with
          frames := ([] : List FusedFrame) ++
            [({ isObject := false,
                start := s1.snk.base.refs.stack.length,
                failed := false } : FusedFrame)] } } } := by
      dsimp only [s2]
      unfold sinkBeginCall
      rw [hFusedBegin]
    have hs2frames : s2.snk.base.frames ≠ [] := by
      rw [hs2eq]
      simp
    have hnonempty : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) := by
      rw [hs1eq]
      decide
    have hreach : ParserArrayLoopReachable sampleSingletons m1Alloc dictEnv
        m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions)
        (2 * (s0.n - s0.i + 1) + 1) 0 s0 s2 := by
      refine ParserArrayLoopReachable.beginArray
        (fuel := 2 * (s0.n - s0.i + 1)) (depth := 0)
        (s := s0) (s1 := s1) (s2 := s2) rfl hstart hopenByte rfl
        hnonempty hbegin
    let r := (sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)).ops.parseLiteralRun s2
    let s_post := r.state
    have hdispatch : ParserArrayLoopLiteralDispatch
        sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions) s2 s_post := by
      refine ⟨?_, 0x74, ?_, Or.inl rfl, r, rfl, rfl⟩
      · rw [hs2eq]
        rw [hs1eq]
        decide
      · rw [hs2eq]
        rw [hs1eq]
        decide
    refine ⟨s1, s2, s_post, hopenByte, rfl, hnonempty, hbegin, ?_,
      hs2frames⟩
    exact ⟨⟨s0, hreach⟩, hdispatch⟩

/-- Concrete run witnesses over accepted JSON documents (arrays, objects,
nesting, strings and numbers), the listed refusal paths, the three entry
contract instances and the in-frame literal-run witness. -/
theorem parserRunSource_witnesses :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    -- accepted `[]`
    (let doc := ByteString.literal [0x5B, 0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot (.array [])) ∧
    -- accepted `[1]`
    (let doc := ByteString.literal [0x5B, 0x31, 0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.array [.number (ByteString.literal [0x31])])) ∧
    -- accepted `{"a":true}`
    (let doc := ByteString.literal
       [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.object [([0x61], .bool true)])) ∧
    -- accepted `[[{}]]`
    (let doc := ByteString.literal
       [0x5B, 0x5B, 0x7B, 0x7D, 0x5D, 0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.array [.array [.object []]])) ∧
    -- accepted escaped string `"\u0041"`
    (let doc := ByteString.literal
       [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.string [0x41])) ∧
    -- accepted raw high-byte string `"é"`
    (let doc := ByteString.literal [0x22, 0xC3, 0xA9, 0x22]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.string [0xE9])) ∧
    -- accepted integer `123`
    (let doc := ByteString.literal [0x31, 0x32, 0x33]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.number (ByteString.literal [0x31, 0x32, 0x33]))) ∧
    -- accepted float `1.5`
    (let doc := ByteString.literal [0x31, 0x2E, 0x35]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parserRunSourceInv H s0 = .ok t ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.number (ByteString.literal [0x31, 0x2E, 0x35]))) ∧
    -- refusal: empty input (`unexpectedByte`)
    (let doc := ByteString.literal []
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.reason = sinkReasonUnexpectedByte ∧
       ParserInv sampleSingletons t) ∧
    -- refusal: unexpected byte
    (let doc := ByteString.literal [0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.reason = sinkReasonUnexpectedByte ∧
       ParserInv sampleSingletons t) ∧
    -- refusal: depth exceeded
    (let doc := ModelFused.nestedDoc 1025
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.depth = true ∧
       t.refusal.reason = sinkReasonDepthExceeded ∧
       ParserInv sampleSingletons t) ∧
    -- refusal: expected colon
    (let doc := ByteString.literal
       [0x7B, 0x22, 0x61, 0x22, 0x20, 0x74, 0x72, 0x75, 0x65, 0x7D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.reason = sinkReasonExpectedColon ∧
       ParserInv sampleSingletons t) ∧
    -- refusal: expected comma
    (let doc := ByteString.literal [0x5B, 0x31, 0x20, 0x32, 0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.reason = sinkReasonExpectedComma ∧
       ParserInv sampleSingletons t) ∧
    -- refusal: trailing data
    (let doc := ByteString.literal [0x5B, 0x5D, 0x78]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ t : ParserState,
       parserRunSourceInv H s0 = .error t .refused ∧
       t.refusal.reason = sinkReasonTrailingData ∧
       ParserInv sampleSingletons t) ∧
    -- entry and container contract instances
    (let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseValueHereSourceInv H 0 s0)) ∧
    (let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseArraySourceInv H 0 s0)) ∧
    (let s0 := witnessState (ByteString.literal [0x7B, 0x7D]) 0
        witnessRootSink
     ParserComposedMethodOutcome sampleSingletons s0
       (parseObjectSourceInv H 0 s0)) ∧
    -- in-frame `parseLiteralRun` witness
    (let doc := ByteString.literal
       [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65,
        0x5D]
     let s0 := witnessState doc 0 witnessRootSink
     ∃ (s1 s2 s_post : ParserState),
       s0.doc[s0.i]? = some 0x5B ∧
       s1 = openState s0 ∧
       ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) ∧
       sinkBeginCall false s1 = (s2, .ok ()) ∧
       ParserLiteralRunReachableCall sampleSingletons m1Alloc dictEnv
         m1Alloc_admissible
         (by decide : dictEnv.layout.sequence.Assumptions)
         (by decide : dictEnv.layout.unicode.Assumptions)
         (2 * (s0.n - s0.i + 1)) 0 s2 s_post ∧
       s2.snk.base.frames ≠ [] ∧
       ∃ (t : ParserState) (slot : Option ObjId),
         parseArraySourceInv H 0 s0 = .ok t ∧
         ParserInv sampleSingletons t ∧
         ParserRootSlot t.snk slot ∧
         ParserValueDenotes sampleSingletons t.mem t.snk slot
           (.array [.bool true, .bool false])) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := witness_c18_run_accept_empty
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_one
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_object_true
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_nested
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_string_escaped
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_string_high
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_number_123
    dsimp only at h
    exact h
  · have h := witness_c18_run_accept_float_1_5
    dsimp only at h
    exact h
  · have h := witness_c18_parserRun_refuse_empty
    dsimp only at h
    exact h
  · have h := witness_c18_parserRun_refuse_bracket
    dsimp only at h
    exact h
  · have h := witness_c18_run_refuse_depth
    dsimp only at h
    exact h
  · have h := witness_c18_run_refuse_expected_colon
    dsimp only at h
    exact h
  · have h := witness_c18_run_refuse_expected_comma
    dsimp only at h
    exact h
  · have h := witness_c18_run_refuse_trailing
    dsimp only at h
    exact h
  · have h := parseEntrySource_witnesses
    dsimp only at h
    rcases h with ⟨hv, _, _⟩
    exact hv
  · have h := parseEntrySource_witnesses
    dsimp only at h
    rcases h with ⟨_, ha, _⟩
    exact ha
  · have h := parseEntrySource_witnesses
    dsimp only at h
    rcases h with ⟨_, _, ho⟩
    exact ho
  · have h := witness_array_parseLiteralRun_frames
    dsimp only at h
    exact h

end Zjson.ParserProof.FusedRefinement
