/-
Concrete full source `ParserInvOps` instance.

`sourceFullInvOps` wires the complete source helper models into a single
`ParserInvOps` instance:

* `parseString` is the full source model `parseStringSourceAdapter` over the
  concrete `sourceStringEffects` realization;
* `parseNumber` is the full source model `parseNumberSourceAdapter` over the
  concrete `sourceNumberEffects` realization;
* `parseLiteral` is the closed source `parseLiteralAdapter`;
* `parseLiteralRun` is `parseLiteralRunTotalAdapter`, the total adapter that
  runs the closed source `parseLiteralRunSource` slice on a nonempty frame
  stack and falls back to the closed `parseLiteral` slice on the unreachable
  empty-frame stack.  It agrees definitionally with `parseLiteralRunSourceFull`
  on every nonempty frame stack (`parseLiteralRunTotalAdapter_eq_source_of_frames_nonempty`),
  and its public call contract has no frames premise;
* `newEmptyList` / `newEmptyDict` reuse the source-denoted DOM constructors
  from `ParserInvOpsWiring`;
* `endArray` / `endObject` reuse the closed source end adapters;
* `rememberKey` is `parserRememberKeyInv`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringSource
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberSource
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringEffectsRealization
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberEffectsRealization
import Zjson.ParserProof.FusedRefinement.ParserInvOpsWiring
import Zjson.ParserProof.FusedRefinement.ParserEndAdapters
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserSourceCursorAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Classical

/-! ## Total source literal-run adapter -/

/-- Total source `Parser.parseLiteralRun` adapter over any frame stack.  This
is exactly the closed source `parseLiteralRunSource` body adapted to
`ScanOutcome`; no empty-frame substitution is introduced. -/
def parseLiteralRunSourceFull (A : AllocOp) (objTrue objFalse objNull : ObjId)
    (s : ParserState) : ScanOutcome ParserState :=
  adaptParseMethodOutcome s
    (parseLiteralRunSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull)

/-- The closed source adapter agrees with the total source adapter. -/
theorem parseLiteralRunSourceFull_eq_adapter (A : AllocOp)
    (objTrue objFalse objNull : ObjId) (s : ParserState) :
    parseLiteralRunSourceFull A objTrue objFalse objNull s =
      parseLiteralRunAdapter A objTrue objFalse objNull s := by
  rfl

/-- On a nonempty frame stack, the total adapter agrees with the closed source
`parseLiteralRunSource` adapter. -/
theorem parseLiteralRunTotalAdapter_eq_source_of_frames_nonempty
    (A : AllocOp) (objTrue objFalse objNull : ObjId) {s : ParserState}
    (hframes : s.snk.base.frames ≠ []) :
    parseLiteralRunTotalAdapter A objTrue objFalse objNull s =
      parseLiteralRunSourceFull A objTrue objFalse objNull s := by
  unfold parseLiteralRunTotalAdapter parseLiteralRunSourceFull
  rw [if_neg hframes]
  rfl

/-- On a nonempty frame stack, the closed source adapter satisfies the closed
`LiteralCallSpec` contract. -/
theorem parseLiteralRunSourceFull_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (hframes : s.snk.base.frames ≠ [])
    (objTrue objFalse objNull : ObjId)
    (hlive : CachedLiteralsLive s.snk objTrue objFalse objNull) :
    LiteralCallSpec S s
      (parseLiteralRunSourceFull A objTrue objFalse objNull s) := by
  simpa [parseLiteralRunSourceFull, parseLiteralRunAdapter] using
    parseLiteralRunAdapter_spec (S := S) (A := A) hA hinv hstart hframes
      objTrue objFalse objNull hlive

/-! ## Success-prioritized source container close -/

/-- A container-close result that actually pushed a built value (not a
deferred-failure null placeholder). -/
def FusedEndSuccessResult : FusedEndResult → Prop
  | .ok st' _ =>
      st'.base.pending = none ∧
        (∃ o : ObjId,
          st'.base.refs.root = some o ∨
          ∃ pre : List (Option ObjId),
            st'.base.refs.stack = pre ++ [some o])
  | .error _ _ _ => False

/-- Source success-prioritized container close: prefer a denoting result that
pushed a real value, then any denoting result, then `BadTape`. -/
noncomputable def sourceEndAdapter (S : Singletons) (A : AllocOp) (E : Env)
    (isObject : Bool) (s : ParserState) : FusedEndResult :=
  if hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out then
    Classical.choose hsucc
  else if hden : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out then
    Classical.choose hden
  else
    .error .badTape s.snk s.mem

noncomputable def sourceEndArrayAdapter (S : Singletons) (A : AllocOp)
    (E : Env) (s : ParserState) : FusedEndResult :=
  sourceEndAdapter S A E false s

noncomputable def sourceEndObjectAdapter (S : Singletons) (A : AllocOp)
    (E : Env) (s : ParserState) : FusedEndResult :=
  sourceEndAdapter S A E true s

theorem sourceEndAdapter_success_priority {S : Singletons} {A : AllocOp}
    {E : Env} (isObject : Bool) (s : ParserState)
    (hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out) :
    FusedEndDenotes S A E s.mem s.snk isObject
        (sourceEndAdapter S A E isObject s) ∧
      FusedEndSuccessResult (sourceEndAdapter S A E isObject s) := by
  unfold sourceEndAdapter
  rw [dif_pos hsucc]
  exact Classical.choose_spec hsucc

theorem sourceEndAdapter_denotes {S : Singletons} {A : AllocOp} {E : Env}
    (isObject : Bool) (s : ParserState)
    (hden : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out) :
    FusedEndDenotes S A E s.mem s.snk isObject
      (sourceEndAdapter S A E isObject s) := by
  unfold sourceEndAdapter
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc]
    exact (Classical.choose_spec hsucc).1
  · rw [dif_neg hsucc]
    rw [dif_pos hden]
    exact Classical.choose_spec hden

theorem sourceEndArrayAdapter_spec {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (s : ParserState) (out : FusedEndResult) (hinv : ParserInv S s)
    (hcall : sourceEndArrayAdapter S A E s = out) :
    EndOutcomeSpec S s out := by
  subst out
  show EndOutcomeSpec S s (sourceEndArrayAdapter S A E s)
  unfold sourceEndArrayAdapter sourceEndAdapter
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk false out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc]
    have hden : FusedEndDenotes S A E s.mem s.snk false
        (Classical.choose hsucc) := (Classical.choose_spec hsucc).1
    have hpost := endPostData_of_denotes hA hL hinv false _ hden
    obtain ⟨-, hcomp, hkey⟩ :=
      endArrayInv hA hL hinv (Classical.choose hsucc) hden hpost
    exact ⟨hcomp, hkey⟩
  · rw [dif_neg hsucc]
    by_cases hden : ∃ out : FusedEndResult,
        FusedEndDenotes S A E s.mem s.snk false out
    · rw [dif_pos hden]
      have hch := Classical.choose_spec hden
      have hpost := endPostData_of_denotes hA hL hinv false _ hch
      obtain ⟨-, hcomp, hkey⟩ :=
        endArrayInv hA hL hinv (Classical.choose hden) hch hpost
      exact ⟨hcomp, hkey⟩
    · rw [dif_neg hden]
      exact endOutcomeSpec_badTape_self hinv

theorem sourceEndObjectAdapter_spec {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (s : ParserState) (out : FusedEndResult) (hinv : ParserInv S s)
    (hcall : sourceEndObjectAdapter S A E s = out) :
    EndOutcomeSpec S s out := by
  subst out
  show EndOutcomeSpec S s (sourceEndObjectAdapter S A E s)
  unfold sourceEndObjectAdapter sourceEndAdapter
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk true out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc]
    have hden : FusedEndDenotes S A E s.mem s.snk true
        (Classical.choose hsucc) := (Classical.choose_spec hsucc).1
    have hpost := endPostData_of_denotes hA hL hinv true _ hden
    obtain ⟨-, hcomp, hkey⟩ :=
      endObjectInv hA hL hinv (Classical.choose hsucc) hden hpost
    exact ⟨hcomp, hkey⟩
  · rw [dif_neg hsucc]
    by_cases hden : ∃ out : FusedEndResult,
        FusedEndDenotes S A E s.mem s.snk true out
    · rw [dif_pos hden]
      have hch := Classical.choose_spec hden
      have hpost := endPostData_of_denotes hA hL hinv true _ hch
      obtain ⟨-, hcomp, hkey⟩ :=
        endObjectInv hA hL hinv (Classical.choose hden) hch hpost
      exact ⟨hcomp, hkey⟩
    · rw [dif_neg hden]
      exact endOutcomeSpec_badTape_self hinv

/-! ## Concrete full source operations -/

/-- The concrete full source parser operation bundle. -/
noncomputable def sourceFullOps (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) : ParserOps where
  parseString :=
    parseStringSourceAdapter (sourceStringEffects S A E)
      (show (sourceStringEffects S A E).A.Admissible from hA)
  parseNumber := parseNumberSourceAdapter (sourceNumberEffects S A E)
  parseLiteral := parseLiteralAdapter A S.true S.false S.none
  parseLiteralRun := parseLiteralRunTotalAdapter A S.true S.false S.none
  newEmptyList := sourceEmptyListAdapter E
  newEmptyDict := sourceEmptyDictAdapter E
  endArray := sourceEndArrayAdapter S A E
  endObject := sourceEndObjectAdapter S A E

/-- Concrete full source `ParserInvOps` instance over an admissible allocator
and sequence-layout environment. -/
noncomputable def sourceFullInvOps (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    ParserInvOps S where
  A := A
  E := E
  ops := sourceFullOps S A E hA hL
  rememberKey := parserRememberKeyInv A
  parseString_spec := by
    intro s b r hinv h
    have h' : parseStringSource (sourceStringEffects S A E) s b = r := by
      simpa [sourceFullOps, parseStringSourceAdapter] using h
    exact parseStringSource_contract (S := S) (A := A) (E := E) hA hL
      (parseStringEffects_realization hA hL hU) hinv b r h'
  parseNumber_spec := by
    intro s r hinv h
    have h' : parseNumberSource (sourceNumberEffects S A E) s = r := by
      simpa [sourceFullOps, parseNumberSourceAdapter] using h
    exact parseNumberSource_contract (S := S) (A := A) (E := E) hA hL
      (parseNumberEffects_realization hA hL hU) hinv h'
  parseLiteral_spec := by
    intro s r hinv hstart h
    have h' : parseLiteralAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullOps] using h
    rw [← h']
    exact parseLiteralAdapter_singletons (S := S) (A := A) hA hinv hstart
  parseLiteralRun_spec := by
    intro s r hinv hstart h
    have h' : parseLiteralRunTotalAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullOps] using h
    rw [← h']
    exact parseLiteralRunTotalAdapter_singletons (S := S) (A := A) hA
      hinv hstart
  newEmptyList_spec := by
    intro s s' built hinv h
    have h' : sourceEmptyListAdapter E s = (s', built) := by
      simpa [sourceFullOps] using h
    have hcall := sourceEmptyListAdapter_call E s
    rw [h'] at hcall
    exact hcall
  newEmptyDict_spec := by
    intro s s' built hinv h
    have h' : sourceEmptyDictAdapter E s = (s', built) := by
      simpa [sourceFullOps] using h
    have hcall := sourceEmptyDictAdapter_call E s
    rw [h'] at hcall
    exact hcall
  endArray_spec := by
    intro s out hinv h
    have h' : sourceEndArrayAdapter S A E s = out := by
      simpa [sourceFullOps] using h
    exact sourceEndArrayAdapter_spec (S := S) (A := A) (E := E) hA hL s out
      hinv h'
  endObject_spec := by
    intro s out hinv h
    have h' : sourceEndObjectAdapter S A E s = out := by
      simpa [sourceFullOps] using h
    exact sourceEndObjectAdapter_spec (S := S) (A := A) (E := E) hA hL s out
      hinv h'
  rememberKey_spec := by
    intro s bytes len obj hinv hlive
    exact sourceRememberKey_spec (S := S) (A := A) hA hinv bytes len obj hlive

/-- On a nonempty frame stack, the `parseLiteralRun` field of `sourceFullOps`
is exactly the closed source adapter. -/
theorem sourceFullOps_parseLiteralRun_eq_source_of_frames_nonempty
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hframes : s.snk.base.frames ≠ []) :
    (sourceFullOps S A E hA hL).parseLiteralRun s =
      parseLiteralRunSourceFull A S.true S.false S.none s := by
  simpa [sourceFullOps] using
    parseLiteralRunTotalAdapter_eq_source_of_frames_nonempty
      (A := A) (objTrue := S.true) (objFalse := S.false)
      (objNull := S.none) hframes

/-! ## Field contract statement -/

/-- Every `ParserInvOps` field of `sourceFullInvOps` holds with the concrete
source adapters pinned. -/
theorem sourceFullInvOps_fields {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    let H := sourceFullInvOps S A E hA hL hU
    H.A = A ∧ H.E = E ∧
    H.ops = sourceFullOps S A E hA hL ∧
    H.rememberKey = parserRememberKeyInv A ∧
    H.ops.parseString =
      parseStringSourceAdapter (sourceStringEffects S A E)
        (show (sourceStringEffects S A E).A.Admissible from hA) ∧
    H.ops.parseNumber =
      parseNumberSourceAdapter (sourceNumberEffects S A E) ∧
    H.ops.parseLiteral =
      parseLiteralAdapter A S.true S.false S.none ∧
    H.ops.parseLiteralRun =
      parseLiteralRunTotalAdapter A S.true S.false S.none ∧
    (∀ s b r, ParserInv S s → H.ops.parseString s b = r →
      ParseStringCallSpec S s b r) ∧
    (∀ s r, ParserInv S s → H.ops.parseNumber s = r →
      ParseNumberCallSpec S s r) ∧
    (∀ s r, ParserInv S s → s.i < s.n → H.ops.parseLiteral s = r →
      LiteralCallSpec S s r) ∧
    (∀ s r, ParserInv S s → s.i < s.n → H.ops.parseLiteralRun s = r →
      LiteralCallSpec S s r) ∧
    (∀ s s' built, ParserInv S s → H.ops.newEmptyList s = (s', built) →
      NewEmptyListCall E s s' built) ∧
    (∀ s s' built, ParserInv S s → H.ops.newEmptyDict s = (s', built) →
      NewEmptyDictCall E s s' built) ∧
    (∀ s out, ParserInv S s → H.ops.endArray s = out →
      EndOutcomeSpec S s out) ∧
    (∀ s out, ParserInv S s → H.ops.endObject s = out →
      EndOutcomeSpec S s out) ∧
    (∀ s bytes len obj, ParserInv S s →
      s.snk.base.refs.inv.heap.live obj = true →
      ParserInv S (H.rememberKey s bytes len obj) ∧
        (H.rememberKey s bytes len obj).doc = s.doc ∧
        (H.rememberKey s bytes len obj).n = s.n ∧
        (H.rememberKey s bytes len obj).i = s.i ∧
        (H.rememberKey s bytes len obj).refusal = s.refusal ∧
        (H.rememberKey s bytes len obj).sawHigh = s.sawHigh ∧
        (H.rememberKey s bytes len obj).cacheOn = s.cacheOn ∧
        (H.rememberKey s bytes len obj).keyCache = s.keyCache) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sourceFullInvOps S A E hA hL hU).parseString_spec
  · exact (sourceFullInvOps S A E hA hL hU).parseNumber_spec
  · exact (sourceFullInvOps S A E hA hL hU).parseLiteral_spec
  · exact (sourceFullInvOps S A E hA hL hU).parseLiteralRun_spec
  · exact (sourceFullInvOps S A E hA hL hU).newEmptyList_spec
  · exact (sourceFullInvOps S A E hA hL hU).newEmptyDict_spec
  · exact (sourceFullInvOps S A E hA hL hU).endArray_spec
  · exact (sourceFullInvOps S A E hA hL hU).endObject_spec
  · exact (sourceFullInvOps S A E hA hL hU).rememberKey_spec

/-! ## Non-vacuity witness statements -/

/-- Concrete full source `parseString` witness on `"a"`: the call accepts,
constructs a DOM string slot for `[0x61]`, and satisfies `ParseStringCallSpec`. -/
theorem witness_sourceFullInvOps_parseString :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
      witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      H.ops.parseString s0 false = .ok t ∧
      ParseStringCallSpec sampleSingletons s0 false (.ok t) ∧
      ParserInv sampleSingletons t ∧
      t.i = 3 ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x61]) := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
    witnessRootSink
  have hw := parseStringSource_witnesses
  dsimp only at hw
  obtain ⟨t, slot, hok, hi, -, -, -, -, -, -, hinv, hroot, hden⟩ := hw.1
  refine ⟨t, slot, ?_, ?_, hinv, hi, hroot, hden⟩
  · simpa [sourceFullOps, sourceFullInvOps, parseStringSourceAdapter] using hok
  · have hinv0 : ParserInv sampleSingletons s0 :=
      witnessRootSink_parserInv (ByteString.literal [0x22, 0x61, 0x22]) 0
        (Nat.zero_le _)
    exact parseStringSource_contract (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (parseStringEffects_realization m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions))
      hinv0 false (.ok t) hok

private theorem witness_emptySink_domInv (inv : Invocation)
    (hmulti : Invocation.MultiSafe sampleSingletons inv) :
    FusedDomInv sampleSingletons Mem.empty
      { witnessRootSink with
        base := { witnessRootSink.base with
          refs := { witnessRootSink.base.refs with inv := inv } } } := by
  let sink : FusedDomState :=
    { witnessRootSink with
      base := { witnessRootSink.base with
        refs := { witnessRootSink.base.refs with inv := inv } } }
  have hvalid : FusedBuilderValid sampleSingletons Mem.empty sink.base := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simpa [sink] using hmulti
      · intro o
        simpa [FusedRefs.OwnedBound, FusedRefs.stackIds, rootOccurs,
          Option.toList_none, List.occurs, sink, witnessRootSink,
          witnessSink] using Nat.zero_le (inv.owned.occurs o)
    · simpa [sink, witnessRootSink, witnessSink] using
        Nat.zero_le fusedInlineNodes
    · simpa [sink, witnessRootSink, witnessSink] using
        (by decide : fusedInlineNodes ≤ maxUsize)
    · simpa [sink, witnessRootSink, witnessSink] using
        Nat.zero_le maxFrames
    · intro f hf
      simp [sink, witnessRootSink, witnessSink] at hf
    · simp [sink, witnessRootSink, witnessSink, ScratchState.WF,
        ScratchState.empty]
    · intro kc hkc
      simp [sink, witnessRootSink, witnessSink] at hkc
  refine ⟨Mem.empty_WF, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sink, witnessRootSink, witnessSink, List.Pairwise]
  · intro hon
    simp [sink, witnessRootSink, witnessSink] at hon
  · intro _
    exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [sink, witnessRootSink, witnessSink]
    · intro kc hkc
      simp [sink, witnessRootSink, witnessSink] at hkc
  · rfl
  · intro o
    simpa [FusedDomState.trackedOccurs, FusedDomState.trackedIds, sink,
      witnessRootSink, witnessSink, FusedRefs.stackIds, rootOccurs,
      Option.toList_none, List.occurs]
      using Nat.zero_le (inv.owned.occurs o)
  · intro sp cp hsp
    simp [sink, witnessRootSink, witnessSink] at hsp
  · intro sp q hsp
    simp [sink, witnessRootSink, witnessSink] at hsp
  · intro cp q hcp
    simp [sink, witnessRootSink, witnessSink] at hcp

private theorem witness_parserNewSignedOk_123 :
    ParserNewSignedOk sampleSingletons dictEnv
      (witnessState (ByteString.literal [0x31, 0x32, 0x33]) 3
        witnessRootSink)
      (witnessState (ByteString.literal [0x31, 0x32, 0x33]) 3
        { witnessRootSink with
          base := { witnessRootSink.base with
            refs := { witnessRootSink.base.refs with
              inv := sampleInvocation.alloc 9 (.int (PyLong.ofInt 123)) } } })
      9 123 := by
  let doc := ByteString.literal [0x31, 0x32, 0x33]
  let s1 := witnessState doc 3 witnessRootSink
  let inv' := sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))
  let sink' : FusedDomState :=
    { witnessRootSink with
      base := { witnessRootSink.base with
        refs := { witnessRootSink.base.refs with inv := inv' } } }
  let s' := { s1 with snk := sink' }
  have hden : newSignedDenotes dictEnv s1.snk.base.refs.inv 123 (.newRef 9)
      s'.snk.base.refs.inv := by
    left
    refine ⟨[], ?_⟩
    unfold longFromLongLong
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  have hm := newSigned_denotation_multiSafe (S := sampleSingletons)
    witness_sampleInvocation_multiSafe hden
  have hmulti : Invocation.MultiSafe sampleSingletons inv' := hm.1
  have hcell : CellIs inv' 9 (.int (PyLong.ofInt 123)) := by
    rcases hm.2 with hok | hfail
    · rcases hok with ⟨o, hr, hcell, -⟩
      injection hr with hEq
      simpa [hEq] using hcell
    · rcases hfail with ⟨hr, -⟩
      cases hr
  have howned : inv'.owned = 9 :: s1.snk.base.refs.inv.owned := rfl
  have herr : 9 ∉ inv'.errRefs := by
    simp [inv', Invocation.alloc, Invocation.errRefs, sampleInvocation]
  have hslack : s1.snk.trackedOccurs 9 + 1 ≤ inv'.owned.occurs 9 := by
    simp [s1, inv', Invocation.alloc, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, witnessState, witnessRootSink, witnessSink,
      FusedRefs.stackIds, rootOccurs, List.occurs]
  have hids : initialKeyCache.ids = [] :=
    witness_keyCache_initial.2.2.2.2.2.1
  have hkc : 9 ∉ s1.keyCache.ids := by
    simp [s1, witnessState, hids]
  have hdom : FusedDomInv sampleSingletons Mem.empty sink' :=
    witness_emptySink_domInv inv' hmulti
  have hinv' : ParserInv sampleSingletons s' := by
    have h := witnessState_parserInv doc 3 sink' hdom (by decide)
    have hs' : s' = witnessState doc 3 sink' := rfl
    rw [hs']
    exact h
  have hfreshHeap : 9 ∉ s1.snk.base.refs.inv.heap.objects := by
    simpa [s1, witnessState, witnessRootSink, witnessSink]
      using (by decide : (9 : ObjId) ∉ sampleInvocation.heap.objects)
  have hheapPres : ParserHeapPreserved s1.snk.base.refs.inv
      s'.snk.base.refs.inv := by
    intro x c hx
    refine ⟨c, ?_, rfl⟩
    change (Invocation.alloc s1.snk.base.refs.inv 9
      (.int (PyLong.ofInt 123))).heap.lookup x = some c
    unfold Invocation.alloc
    exact Heap.lookup_append_of_some hx
      (9, { obj := .int (PyLong.ofInt 123), refcnt := 1, immortal := false })
  refine ⟨hden, hmulti, hcell, howned, herr, hslack, hkc, hinv',
    ?_, hfreshHeap, hheapPres⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete full source `parseNumber` witness on `123`: the call accepts,
constructs a DOM number slot for the `123` lexeme, and satisfies
`ParseNumberCallSpec`. -/
theorem witness_sourceFullInvOps_parseNumber :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0
      witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      H.ops.parseNumber s0 = .ok t ∧
      ParseNumberCallSpec sampleSingletons s0 (.ok t) ∧
      ParserInv sampleSingletons t ∧
      t.i = 3 ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.number (ByteString.literal [0x31, 0x32, 0x33])) := by
  dsimp only
  let doc := ByteString.literal [0x31, 0x32, 0x33]
  let s0 := witnessState doc 0 witnessRootSink
  let s1 := witnessState doc 3 witnessRootSink
  let sink' : FusedDomState :=
    { witnessRootSink with
      base := { witnessRootSink.base with
        refs := { witnessRootSink.base.refs with
          inv := sampleInvocation.alloc 9 (.int (PyLong.ofInt 123)) } } }
  let p0 : ParserState × ObjId :=
    (witnessState doc 3 sink', 9)
  have hokP : ParserNewSignedOk sampleSingletons dictEnv s1 p0.1 p0.2 123 :=
    witness_parserNewSignedOk_123
  have hex : ∃ p : ParserState × ObjId,
      ParserNewSignedOk sampleSingletons dictEnv s1 p.1 p.2 123 :=
    ⟨p0, hokP⟩
  classical
  let p := Classical.choose hex
  have hp : ParserNewSignedOk sampleSingletons dictEnv s1 p.1 p.2 123 :=
    Classical.choose_spec hex
  obtain ⟨hdenP, hmultiP, hcellP, hownedP, herrP, hslackP, hkcP, hinvP,
    hframeP, hfreshP, hheapP⟩ := hp
  have hnew0 : selectNewSigned sampleSingletons dictEnv s1 123 = .ok (p.1, p.2) := by
    unfold selectNewSigned
    rw [dif_pos hex]
  have hnew : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
      s1 123 = .ok (p.1, p.2) := by
    simpa [sourceNumberEffects] using hnew0
  have hfast := witness_fastNumberAt_123
  dsimp only at hfast
  obtain ⟨hkind, hend, hival⟩ := hfast
  have hkind' : (fastNumberAtSource s0.doc s0.n s0.i).kind = .integer := by
    simpa [s0, doc, witnessState] using hkind
  have hend' : (fastNumberAtSource s0.doc s0.n s0.i).end = 3 := by
    simpa [s0, doc, witnessState] using hend
  have hival' : (fastNumberAtSource s0.doc s0.n s0.i).ival = 123 := by
    simpa [s0, doc, witnessState] using hival
  have hsrc :
      parseNumberSource (sourceNumberEffects sampleSingletons m1Alloc dictEnv)
        s0 =
        parserNumberFinishConstruction
          (sourceNumberEffects sampleSingletons m1Alloc dictEnv) s1
          (.ok (p.1, p.2)) := by
    unfold parseNumberSource
    dsimp only
    rw [hkind']
    dsimp only
    rw [hend', hival']
    change parserNumberFinishConstruction
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv) s1
      ((sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned s1 123) =
      parserNumberFinishConstruction
        (sourceNumberEffects sampleSingletons m1Alloc dictEnv) s1
        (.ok (p.1, p.2))
    rw [hnew]
  have hframesP : p.1.snk.base.frames = [] := by
    have hs1frames : s1.snk.base.frames = [] := rfl
    rw [← hs1frames]
    exact hframeP.frames_eq
  let t' : ParserState :=
    { p.1 with snk := p.1.snk.setRoot (some p.2) }
  have hpush : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) =
      (t', .ok ()) := by
    simp [t', sinkPushBuiltCall, FusedPushBuiltDenotes, FusedPushDenotes,
      hframesP]
  have hparse : parseNumberSource
      (sourceNumberEffects sampleSingletons m1Alloc dictEnv) s0 = .ok t' := by
    rw [hsrc]
    unfold parserNumberFinishConstruction parserNumberPushBuiltOutcome
    dsimp only
    simp only [sourceNumberEffects, hpush]
  have hinv' : ParserInv sampleSingletons t' := by
    have hpushInv := sinkPushBuiltCallInv (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvP (.ok p.2)
      (fun o ho => by
        injection ho with hEq
        subst o
        exact herrP)
      (fun o ho => by
        injection ho with hEq
        subst o
        exact hslackP)
      (fun o ho => by
        injection ho with hEq
        subst o
        exact hkcP)
    have hEq : sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) = (t', .ok ()) :=
      hpush
    rw [hEq] at hpushInv
    exact hpushInv.1
  have hti : t'.i = 3 := by
    change p.1.i = 3
    rw [hframeP.i_eq]
    rfl
  have hroot : ParserRootSlot t'.snk (some p.2) := by
    have hf : t'.snk.base.frames = [] := by
      simpa [t', FusedDomState.setRoot] using hframesP
    rw [ParserRootSlot.root hf]
    simp [t', FusedDomState.setRoot]
  have hcellT : CellIs t'.snk.base.refs.inv p.2
      (.int (PyLong.ofInt 123)) := by
    simpa [t', FusedDomState.setRoot] using hcellP
  have hnum : ParserNumberObjectDenotes
      (.number (ByteString.literal [0x31, 0x32, 0x33]))
      (.int (PyLong.ofInt 123)) := by
    refine ParserNumberObjectDenotes.signed
      (lex := ByteString.literal [0x31, 0x32, 0x33]) (v := 123) ?_ ?_ ?_
    · intro hEq
      have hlen : (ByteString.literal [0x31, 0x32, 0x33]).length = 3 := by
        decide
      rw [hEq] at hlen
      have hzero : (ByteString.empty : Bytes).length = 0 := rfl
      rw [hzero] at hlen
      omega
    · have hparse : parseDecimalLong ([0x31, 0x32, 0x33] ++ [0]) = .ok 123 := by
        decide
      simpa [ByteString.literal_toList] using hparse
    · decide
  have hval : ParserValueDenotes sampleSingletons t'.mem t'.snk (some p.2)
      (.number (ByteString.literal [0x31, 0x32, 0x33])) :=
    ParserValueDenotes.number p.2
      (ByteString.literal [0x31, 0x32, 0x33])
      (.int (PyLong.ofInt 123)) hcellT hnum
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hcallSpec : ParseNumberCallSpec sampleSingletons s0 (.ok t') :=
    parseNumberSource_contract (S := sampleSingletons) (A := m1Alloc)
      (E := dictEnv) m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (parseNumberEffects_realization m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions))
      hinv0 hparse
  refine ⟨t', some p.2, ?_, hcallSpec, hinv', hti, hroot, hval⟩
  simpa [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter] using hparse

end Zjson.ParserProof.FusedRefinement
