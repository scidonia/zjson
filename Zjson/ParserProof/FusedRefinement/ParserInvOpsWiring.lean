/-
Concrete wiring of the parser invariant operation layer.

This module connects the already proved adapters and end contracts into a
concrete `ParserInvOps` instance:

* `sourceEmptyListAdapter` / `sourceEmptyDictAdapter` pick a source-denoted DOM
  constructor result, preferring a live `.ok` result over the `PyList_New` /
  `PyDict_New` error branch, and fall back to the pinned memory-error call when
  no source denotation is supplied;
* `parseLiteralRunTotalAdapter` removes the frames-nonempty precondition from
  `ParserInvOps.parseLiteralRun_spec`: on an empty frame stack it runs the
  closed source `parseLiteral` slice, and on a nonempty frame stack it runs the
  closed `parseLiteralRun` slice;
* `endArray` / `endObject` use the total source-denoted end adapters
  (`endArrayAdapter` / `endObjectAdapter`);
* `rememberKey` is the corrected `parserRememberKeyInv` with its cache-pointer
  and ownership contract;
* `parseString` / `parseNumber` use the document-level cursor/refusal adapters
  from `ParserSourceCursorAdapters`.

The resulting `sourceInvOps` is concrete for any admissible allocator and
environment layout, and its helper specifications are all proved.  The source
DOM construction/push/policy/key-cache effects of `parseString` and
`parseNumber` remain the recorded wall for those two source rows; the
`sourceInvOps` construction is also used by the non-vacuity witnesses below.
-/
import Zjson.ParserProof.FusedRefinement.ParserSourceCursorAdapters
import Zjson.ParserProof.FusedRefinement.ParserEndAdapters
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses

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

/-! ## Source-prioritizing DOM empty-constructor adapters -/

/-- Total `dom.newEmptyList` adapter: if the source denotation has a successful
allocation, return one; otherwise return a source error result if present;
otherwise return the pinned `PyList_New` memory-error call. -/
noncomputable def sourceEmptyListAdapter (E : Env) (s : ParserState) :
    ParserState × Except Fail ObjId :=
  if hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall E s p.1 (.ok p.2) then
    let p := Classical.choose hok
    (p.1, .ok p.2)
  else if herr : ∃ p : ParserState × Fail,
      NewEmptyListCall E s p.1 (.error p.2) then
    let p := Classical.choose herr
    (p.1, .error p.2)
  else
    (witnessRaiseListState s, .error Fail.pyError)

/-- Total `dom.newEmptyDict` adapter, with the same success-prioritizing
selection. -/
noncomputable def sourceEmptyDictAdapter (E : Env) (s : ParserState) :
    ParserState × Except Fail ObjId :=
  if hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall E s p.1 (.ok p.2) then
    let p := Classical.choose hok
    (p.1, .ok p.2)
  else if herr : ∃ p : ParserState × Fail,
      NewEmptyDictCall E s p.1 (.error p.2) then
    let p := Classical.choose herr
    (p.1, .error p.2)
  else
    (witnessRaiseDictState s, .error Fail.pyError)

theorem sourceEmptyListAdapter_call (E : Env) (s : ParserState) :
    NewEmptyListCall E s (sourceEmptyListAdapter E s).1
      (sourceEmptyListAdapter E s).2 := by
  unfold sourceEmptyListAdapter
  by_cases hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall E s p.1 (.ok p.2)
  · rw [dif_pos hok]
    exact Classical.choose_spec hok
  · rw [dif_neg hok]
    by_cases herr : ∃ p : ParserState × Fail,
        NewEmptyListCall E s p.1 (.error p.2)
    · rw [dif_pos herr]
      exact Classical.choose_spec herr
    · rw [dif_neg herr]
      exact witnessNewEmptyListCall E s

theorem sourceEmptyDictAdapter_call (E : Env) (s : ParserState) :
    NewEmptyDictCall E s (sourceEmptyDictAdapter E s).1
      (sourceEmptyDictAdapter E s).2 := by
  unfold sourceEmptyDictAdapter
  by_cases hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall E s p.1 (.ok p.2)
  · rw [dif_pos hok]
    exact Classical.choose_spec hok
  · rw [dif_neg hok]
    by_cases herr : ∃ p : ParserState × Fail,
        NewEmptyDictCall E s p.1 (.error p.2)
    · rw [dif_pos herr]
      exact Classical.choose_spec herr
    · rw [dif_neg herr]
      exact witnessNewEmptyDictCall E s

/-! ## Total literal-run adapter -/

/-- Total `parseLiteralRun` adapter.  On a nonempty frame stack it is
the closed `parseLiteralRun` adapter.  The source call is entered only inside
an array frame; on the unreachable empty-frame stack the adapter runs the
closed `parseLiteral` slice instead, which is a total source slice with the
same `LiteralCallSpec` contract. -/
def parseLiteralRunTotalAdapter (A : AllocOp) (objTrue objFalse objNull : ObjId)
    (s : ParserState) : ScanOutcome ParserState :=
  if s.snk.base.frames = [] then
    parseLiteralAdapter A objTrue objFalse objNull s
  else
    parseLiteralRunAdapter A objTrue objFalse objNull s

theorem cachedLiteralsLive_to_liveness (bs : Bytes) (start : Nat)
    (st : FusedDomState) {objTrue objFalse objNull : ObjId}
    (hlive : CachedLiteralsLive st objTrue objFalse objNull) :
    ∀ after obj,
      literalAtSource bs start objTrue objFalse objNull = .ok after obj →
      st.base.refs.inv.heap.live obj = true := by
  intro after obj hlit
  rcases literalAtSource_ok_mem hlit with h | h | h
  · rw [h]; exact hlive.1
  · rw [h]; exact hlive.2.1
  · rw [h]; exact hlive.2.2

theorem parseLiteralRunTotalAdapter_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) (objTrue objFalse objNull : ObjId)
    (hlive : CachedLiteralsLive s.snk objTrue objFalse objNull) :
    LiteralCallSpec S s
      (parseLiteralRunTotalAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralRunTotalAdapter
  by_cases hframes : s.snk.base.frames = []
  · rw [if_pos hframes]
    exact parseLiteralAdapter_spec hA hinv hstart objTrue objFalse objNull
      (cachedLiteralsLive_to_liveness s.doc s.i s.snk hlive)
  · rw [if_neg hframes]
    exact parseLiteralRunAdapter_spec hA hinv hstart hframes
      objTrue objFalse objNull hlive

theorem parseLiteralRunTotalAdapter_singletons {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    (hstart : s.i < s.n) :
    LiteralCallSpec S s
      (parseLiteralRunTotalAdapter A S.true S.false S.none s) := by
  have hms : Invocation.MultiSafe S s.snk.base.refs.inv := hinv.dom.valid.1.1
  have hwf : s.snk.base.refs.inv.heap.WellFormed S := hms.1
  have hliveOf : ∀ {o : ObjId} {k : PyObject},
      s.snk.base.refs.inv.heap.singletonShape o k →
      s.snk.base.refs.inv.heap.live o = true := by
    intro o k hs
    obtain ⟨e, hl, _, _⟩ := Heap.singletonShape_some hs
    unfold Heap.live
    rw [hl]
    rfl
  have hlive : CachedLiteralsLive s.snk S.true S.false S.none :=
    ⟨hliveOf hwf.singleton_true, hliveOf hwf.singleton_false,
      hliveOf hwf.singleton_none⟩
  exact parseLiteralRunTotalAdapter_spec (S := S) (A := A) hA hinv hstart
    S.true S.false S.none hlive

/-! ## Concrete operation wiring -/

/-- The concrete source operation bundle used by `sourceInvOps`. -/
noncomputable def sourceCursorOps (S : Singletons) (A : AllocOp) (E : Env) :
    ParserOps where
  parseString := parseStringCursorAdapter
  parseNumber := parseNumberCursorAdapter
  parseLiteral := parseLiteralAdapter A S.true S.false S.none
  parseLiteralRun := parseLiteralRunTotalAdapter A S.true S.false S.none
  newEmptyList := sourceEmptyListAdapter E
  newEmptyDict := sourceEmptyDictAdapter E
  endArray := endArrayAdapter S A E
  endObject := endObjectAdapter S A E

theorem sourceRememberKey_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hyp : ParserInv S s)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    let out := parserRememberKeyInv A s bytes len obj
    ParserInv S out ∧ out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
      out.refusal = s.refusal ∧ out.sawHigh = s.sawHigh ∧
      out.cacheOn = s.cacheOn ∧ out.keyCache = s.keyCache := by
  dsimp only
  obtain ⟨hinv', -, -, hdoc, hn, hi, hsaw, href, hco, hkc, -⟩ :=
    parserRememberKeyInv_contract (S := S) (A := A) hA hyp bytes len obj hlive
  exact ⟨hinv', hdoc, hn, hi, href, hsaw, hco, hkc⟩

/-- Concrete parser `ParserInvOps` instance over an admissible allocator and
environment with sequence layout assumptions.  Every operation field is a
concrete adapter; the two helper-spec fields are discharged from the cursor
adapters and the closed helper contracts. -/
noncomputable def sourceInvOps (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions) :
    ParserInvOps S where
  A := A
  E := E
  ops := sourceCursorOps S A E
  rememberKey := parserRememberKeyInv A
  parseString_spec := by
    intro s b r hinv h
    exact parseStringCursorAdapter_spec hinv h
  parseNumber_spec := by
    intro s r hinv h
    exact parseNumberCursorAdapter_spec hinv h
  parseLiteral_spec := by
    intro s r hinv hstart h
    have h' : parseLiteralAdapter A S.true S.false S.none s = r := by
      simpa [sourceCursorOps] using h
    rw [← h']
    exact parseLiteralAdapter_singletons (S := S) (A := A) hA hinv hstart
  parseLiteralRun_spec := by
    intro s r hinv hstart h
    have h' : parseLiteralRunTotalAdapter A S.true S.false S.none s = r := by
      simpa [sourceCursorOps] using h
    rw [← h']
    exact parseLiteralRunTotalAdapter_singletons (S := S) (A := A) hA
      hinv hstart
  newEmptyList_spec := by
    intro s s' built hinv h
    have h' : sourceEmptyListAdapter E s = (s', built) := by
      simpa [sourceCursorOps] using h
    have hcall := sourceEmptyListAdapter_call E s
    rw [h'] at hcall
    exact hcall
  newEmptyDict_spec := by
    intro s s' built hinv h
    have h' : sourceEmptyDictAdapter E s = (s', built) := by
      simpa [sourceCursorOps] using h
    have hcall := sourceEmptyDictAdapter_call E s
    rw [h'] at hcall
    exact hcall
  endArray_spec := by
    intro s out hinv h
    have h' : endArrayAdapter S A E s = out := by
      simpa [sourceCursorOps] using h
    exact endArrayAdapter_spec (S := S) (A := A) (E := E) hA hL s out hinv h'
  endObject_spec := by
    intro s out hinv h
    have h' : endObjectAdapter S A E s = out := by
      simpa [sourceCursorOps] using h
    exact endObjectAdapter_spec (S := S) (A := A) (E := E) hA hL s out hinv h'
  rememberKey_spec := by
    intro s bytes len obj hinv hlive
    exact sourceRememberKey_spec (S := S) (A := A) hA hinv bytes len obj hlive

/-! ## Source constructor post-facts for the witnesses -/

theorem NewEmptyListCall_ok_errRefs_eq {E : Env} {s s' : ParserState}
    {o : ObjId} (h : NewEmptyListCall E s s' (.ok o)) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  have hden : DomNewEmptyListCall E s.snk.base.refs.inv
      s'.snk.base.refs.inv (.ok o) := h.2
  unfold DomNewEmptyListCall at hden
  dsimp only at hden
  unfold newEmptyListDenotes at hden
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold listNew at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨o', hr, hfresh, hown, hbor, ht⟩ := hpost
    injection hr with hEq
    subst o'
    rw [ht, Invocation.alloc]
    rfl
  · unfold listNew at herr
    obtain ⟨hrnull, -, he, ht⟩ := herr
    cases hrnull

theorem NewEmptyDictCall_ok_errRefs_eq {E : Env} {s s' : ParserState}
    {o : ObjId} (h : NewEmptyDictCall E s s' (.ok o)) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  have hden : DomNewEmptyDictCall E s.snk.base.refs.inv
      s'.snk.base.refs.inv (.ok o) := h.2
  unfold DomNewEmptyDictCall at hden
  dsimp only at hden
  unfold newEmptyDictDenotes at hden
  rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold dictNew at hok
    obtain ⟨hpost, -⟩ := hok
    obtain ⟨o', hr, hfresh, hown, hbor, ht⟩ := hpost
    injection hr with hEq
    subst o'
    rw [ht, Invocation.alloc]
    rfl
  · unfold dictNew at herr
    obtain ⟨hrnull, -, he, ht⟩ := herr
    cases hrnull

/-! ## Non-vacuity witnesses for the concrete wiring -/

theorem witness_sourceEmptyListAdapter_success :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ s' o, sourceEmptyListAdapter dictEnv s0 = (s', .ok o) ∧
      NewEmptyListCall dictEnv s0 s' (.ok o) ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  have hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall dictEnv s0 p.1 (.ok p.2) := by
    refine ⟨(witnessDomListPostState s0, 9), ?_⟩
    simpa [s0] using witness_newEmptyList_dom_ok
  let p := Classical.choose hok
  have hp : NewEmptyListCall dictEnv s0 p.1 (.ok p.2) :=
    Classical.choose_spec hok
  have hres : sourceEmptyListAdapter dictEnv s0 = (p.1, .ok p.2) := by
    unfold sourceEmptyListAdapter
    rw [dif_pos hok]
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  exact ⟨p.1, p.2, hres, hp,
    (NewEmptyListCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hp hinv0).1⟩

theorem witness_sourceEmptyDictAdapter_success :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ s' o, sourceEmptyDictAdapter dictEnv s0 = (s', .ok o) ∧
      NewEmptyDictCall dictEnv s0 s' (.ok o) ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  have hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall dictEnv s0 p.1 (.ok p.2) := by
    refine ⟨(witnessDomDictPostState s0, 9), ?_⟩
    simpa [s0] using witness_newEmptyDict_dom_ok
  let p := Classical.choose hok
  have hp : NewEmptyDictCall dictEnv s0 p.1 (.ok p.2) :=
    Classical.choose_spec hok
  have hres : sourceEmptyDictAdapter dictEnv s0 = (p.1, .ok p.2) := by
    unfold sourceEmptyDictAdapter
    rw [dif_pos hok]
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  exact ⟨p.1, p.2, hres, hp,
    (NewEmptyDictCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hp hinv0).1⟩

theorem witness_sourceEmptyListAdapter_push_ok :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ s' o, sourceEmptyListAdapter dictEnv s0 = (s', .ok o) ∧
      NewEmptyListCall dictEnv s0 s' (.ok o) ∧
      (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).2 = .ok () ∧
      ParserInv sampleSingletons
        (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1 ∧
      (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1.snk.base.refs.root =
        some o := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  obtain ⟨s', o, hres, hcall, hinv'⟩ :=
    witness_sourceEmptyListAdapter_success
  obtain ⟨-, -, -, -, -, -, -, -, hokFacts, -⟩ :=
    NewEmptyListCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall (by simpa [s0] using witness_initial_parserInv)
  obtain ⟨-, -, -, herrFresh, hslack, hkcFresh, hcell, hownEq⟩ :=
    hokFacts o rfl
  have hlive : s'.snk.base.refs.inv.heap.live o = true := by
    obtain ⟨c, hc, hobj⟩ := hcell
    unfold Heap.live
    rw [hc]
    rfl
  have herr : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s'.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    rw [NewEmptyListCall_ok_errRefs_eq hcall]
    exact herrFresh
  have hslack' : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      s'.snk.trackedOccurs x + 1 ≤
        s'.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hslack
  have hkc : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s'.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    rw [hcall.1.keyCache_eq]
    exact hkcFresh
  have hpush := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinv' (.ok o)
    herr hslack' hkc
  have hframes0 : s0.snk.base.frames = [] := by
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hframes : s'.snk.base.frames = [] := by
    have hframe := (hcall.1).frames_eq
    rw [hframe]
    exact hframes0
  have hpushEq : sinkPushBuiltCall m1Alloc dictEnv s' (.ok o) =
      ({ s' with snk := s'.snk.setRoot (some o), mem := s'.mem }, .ok ()) := by
    rw [parserDom_sinkPushBuiltCall_ok_eq]
    have hden : FusedPushDenotes m1Alloc dictEnv s'.mem s'.snk (some o) =
        .ok (s'.snk.setRoot (some o)) s'.mem := by
      simp [FusedPushDenotes, hframes]
    simp [hden]
  have hroot : (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1.snk.base.refs.root =
      some o := by
    rw [hpushEq]
    simp [FusedDomState.setRoot]
  have hpushRes : (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).2 = .ok () := by
    rw [hpushEq]
  exact ⟨s', o, hres, hcall, hpushRes, hpush.1, hroot⟩

theorem witness_sourceEmptyDictAdapter_push_ok :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ s' o, sourceEmptyDictAdapter dictEnv s0 = (s', .ok o) ∧
      NewEmptyDictCall dictEnv s0 s' (.ok o) ∧
      (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).2 = .ok () ∧
      ParserInv sampleSingletons
        (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1 ∧
      (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1.snk.base.refs.root =
        some o := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  obtain ⟨s', o, hres, hcall, hinv'⟩ :=
    witness_sourceEmptyDictAdapter_success
  obtain ⟨-, -, -, -, -, -, -, -, hokFacts, -⟩ :=
    NewEmptyDictCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall (by simpa [s0] using witness_initial_parserInv)
  obtain ⟨-, -, -, herrFresh, hslack, hkcFresh, hcell, hownEq⟩ :=
    hokFacts o rfl
  have hlive : s'.snk.base.refs.inv.heap.live o = true := by
    obtain ⟨c, hc, hobj⟩ := hcell
    unfold Heap.live
    rw [hc]
    rfl
  have herr : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s'.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    rw [NewEmptyDictCall_ok_errRefs_eq hcall]
    exact herrFresh
  have hslack' : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      s'.snk.trackedOccurs x + 1 ≤
        s'.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    exact hslack
  have hkc : ∀ x, (.ok o : Except Fail ObjId) = .ok x →
      x ∉ s'.keyCache.ids := by
    intro x hx
    injection hx with hEq
    rw [← hEq]
    rw [hcall.1.keyCache_eq]
    exact hkcFresh
  have hpush := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinv' (.ok o)
    herr hslack' hkc
  have hframes0 : s0.snk.base.frames = [] := by
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hframes : s'.snk.base.frames = [] := by
    have hframe := (hcall.1).frames_eq
    rw [hframe]
    exact hframes0
  have hpushEq : sinkPushBuiltCall m1Alloc dictEnv s' (.ok o) =
      ({ s' with snk := s'.snk.setRoot (some o), mem := s'.mem }, .ok ()) := by
    rw [parserDom_sinkPushBuiltCall_ok_eq]
    have hden : FusedPushDenotes m1Alloc dictEnv s'.mem s'.snk (some o) =
        .ok (s'.snk.setRoot (some o)) s'.mem := by
      simp [FusedPushDenotes, hframes]
    simp [hden]
  have hroot : (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).1.snk.base.refs.root =
      some o := by
    rw [hpushEq]
    simp [FusedDomState.setRoot]
  have hpushRes : (sinkPushBuiltCall m1Alloc dictEnv s' (.ok o)).2 = .ok () := by
    rw [hpushEq]
  exact ⟨s', o, hres, hcall, hpushRes, hpush.1, hroot⟩

theorem witness_parseStringCursorAdapter_accept :
    let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink
    ∃ t, parseStringCursorAdapter s0 false = .ok t ∧
      t.i = 3 ∧ t.sawHigh = false ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink
  have hlt : s0.i < s0.n := by decide
  let p : ModelFused.Parsed s0.i :=
    { value := .string [0x61], next := 3, consumed := by decide }
  have hst : ModelFused.stringAt s0.doc s0.i = .done p := by decide +kernel
  have hhigh : stringBodyHasHigh s0 3 = false := by decide +kernel
  have hsaw0 : s0.sawHigh = false := rfl
  have hinv0 : ParserInv sampleSingletons s0 := by
    have h0 := witnessRootSink_parserInv
      (ByteString.literal [0x22, 0x61, 0x22]) 0 (Nat.zero_le _)
    simpa [s0] using h0
  let t : ParserState := { s0 with i := 3, sawHigh := false }
  have hout : parseStringCursorAdapter s0 false = .ok t := by
    unfold parseStringCursorAdapter
    rw [if_pos hlt]
    rw [hst]
    simp [t, hhigh, hsaw0, p]
  refine ⟨t, hout, rfl, rfl, ?_⟩
  have hspec := parseStringCursorAdapter_spec (S := sampleSingletons) (s := s0)
    (cacheKeys := false) (r := .ok t) hinv0 hout
  exact hspec.composed.inv

theorem witness_parseStringCursorAdapter_refusal :
    let s0 := witnessState (ByteString.literal [0x22, 0x61]) 0 witnessRootSink
    ∃ t, parseStringCursorAdapter s0 false = .error t .refused ∧
      t.i = 0 ∧
      t.refusal = { reason := sinkReasonUnexpectedEnd, offset := 0,
                    depth := false } ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x22, 0x61]) 0 witnessRootSink
  have hlt : s0.i < s0.n := by decide
  have hst : ModelFused.stringAt s0.doc s0.i =
      .bad ⟨.unexpectedEnd, 0⟩ := by decide +kernel
  have hinv0 : ParserInv sampleSingletons s0 := by
    have h0 := witnessRootSink_parserInv
      (ByteString.literal [0x22, 0x61]) 0 (Nat.zero_le _)
    simpa [s0] using h0
  let t : ParserState :=
    { s0 with refusal := parserRefusalOfModel s0 ⟨.unexpectedEnd, 0⟩ }
  have hout : parseStringCursorAdapter s0 false = .error t .refused := by
    unfold parseStringCursorAdapter
    rw [if_pos hlt]
    rw [hst]
  refine ⟨t, hout, rfl, ?_, ?_⟩
  · simp [t, parserRefusalOfModel, sinkReasonOfModel, s0, witnessState]
  · have hspec := parseStringCursorAdapter_spec (S := sampleSingletons) (s := s0)
      (cacheKeys := false) (r := .error t .refused) hinv0 hout
    exact hspec.composed.inv

theorem witness_parseNumberCursorAdapter_accept :
    let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0 witnessRootSink
    ∃ t, parseNumberCursorAdapter s0 = .ok t ∧
      t.i = 3 ∧ ParserInv sampleSingletons t := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0 witnessRootSink
  have hlt : s0.i < s0.n := by decide
  let p : ModelFused.Parsed s0.i :=
    { value := .number (ByteString.literal [0x31, 0x32, 0x33]),
      next := 3, consumed := by decide }
  have hst : ModelFused.numberAt s0.doc s0.i = .done p := by decide +kernel
  have hinv0 : ParserInv sampleSingletons s0 := by
    have h0 := witnessRootSink_parserInv
      (ByteString.literal [0x31, 0x32, 0x33]) 0 (Nat.zero_le _)
    simpa [s0] using h0
  let t : ParserState := { s0 with i := 3 }
  have hout : parseNumberCursorAdapter s0 = .ok t := by
    unfold parseNumberCursorAdapter
    rw [if_pos hlt]
    rw [hst]
  refine ⟨t, hout, rfl, ?_⟩
  have hspec := parseNumberCursorAdapter_spec (S := sampleSingletons) (s := s0)
    (r := .ok t) hinv0 hout
  exact hspec.composed.inv

theorem witness_parseNumberCursorAdapter_refusal :
    let s0 := witnessState (ByteString.literal [0x30, 0x31]) 0 witnessRootSink
    ∃ t, parseNumberCursorAdapter s0 = .error t .refused ∧
      t.i = 0 ∧
      t.refusal = { reason := sinkReasonBadNumber, offset := 1,
                    depth := false } ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x30, 0x31]) 0 witnessRootSink
  have hlt : s0.i < s0.n := by decide
  have hst : ModelFused.numberAt s0.doc s0.i =
      .bad ⟨.badNumber, 1⟩ := by decide +kernel
  have hinv0 : ParserInv sampleSingletons s0 := by
    have h0 := witnessRootSink_parserInv
      (ByteString.literal [0x30, 0x31]) 0 (Nat.zero_le _)
    simpa [s0] using h0
  let t : ParserState :=
    { s0 with refusal := parserRefusalOfModel s0 ⟨.badNumber, 1⟩ }
  have hout : parseNumberCursorAdapter s0 = .error t .refused := by
    unfold parseNumberCursorAdapter
    rw [if_pos hlt]
    rw [hst]
  refine ⟨t, hout, rfl, ?_, ?_⟩
  · simp [t, parserRefusalOfModel, sinkReasonOfModel, s0, witnessState]
  · have hspec := parseNumberCursorAdapter_spec (S := sampleSingletons) (s := s0)
      (r := .error t .refused) hinv0 hout
    exact hspec.composed.inv

theorem witness_sourceInvOps_parseString_accept :
    let H := sourceInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
    let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink
    ∃ t, H.ops.parseString s0 false = .ok t ∧
      t.i = 3 ∧ t.sawHigh = false ∧ ParserInv sampleSingletons t := by
  simpa [sourceInvOps, sourceCursorOps] using witness_parseStringCursorAdapter_accept

theorem witness_sourceInvOps_parseNumber_accept :
    let H := sourceInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
    let s0 := witnessState (ByteString.literal [0x31, 0x32, 0x33]) 0 witnessRootSink
    ∃ t, H.ops.parseNumber s0 = .ok t ∧
      t.i = 3 ∧ ParserInv sampleSingletons t := by
  simpa [sourceInvOps, sourceCursorOps] using witness_parseNumberCursorAdapter_accept

theorem witness_sourceInvOps_rememberKey :
    let H := sourceInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    H.rememberKey s0 [0x61] 1 sampleSingletons.true =
      parserRememberKeyInv m1Alloc s0 [0x61] 1 sampleSingletons.true ∧
    ParserInv sampleSingletons
      (H.rememberKey s0 [0x61] 1 sampleSingletons.true) := by
  dsimp only
  let H := sourceInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  have hlive : s0.snk.base.refs.inv.heap.live sampleSingletons.true = true := by
    decide
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  have hspec := H.rememberKey_spec s0 [0x61] 1 sampleSingletons.true hinv0 hlive
  exact ⟨rfl, hspec.1⟩

end Zjson.ParserProof.FusedRefinement
