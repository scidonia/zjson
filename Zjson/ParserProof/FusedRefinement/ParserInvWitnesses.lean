/-
Concrete non-vacuity witnesses for the composed parser invariant and the
total `ParserInvOps` instance over the sample singletons, the `m1Alloc`
allocator, and `dictEnv`.

The module includes:

* concrete `FusedDomInv` instances for the inline root/array/object sinks;
* `ParserInv` witnesses for `witnessState` and the initial empty document;
* successful DOM construction plus push witnesses for `NewEmptyListCall` and
  `NewEmptyDictCall`;
* a total `ParserInvOps` instance whose helper steps advance one byte inside
  the document and refuse at the end, whose DOM constructors raise the
  `PyList_New`/`PyDict_New` memory errors, whose container-close calls return
  `BadTape`, and whose key-cache insertion is the identity;
* concrete composed parser run outcomes for empty-array acceptance, an
  unexpected byte, trailing data, a depth refusal, and literal-adapter
  acceptance and refusal.
-/
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserPrereqWitnesses

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Concrete fused-DOM receiver witnesses -/

theorem witness_sampleInvocation_multiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

/-- An inline fused-builder receiver with the given stack and frame list is a
concrete `FusedDomInv` whenever its active stack occurrences are bounded by the
sample invocation's owned list, the stack fits the inline capacity, the frames
fit the frame capacity with starts inside the stack and ordered starts. -/
theorem witnessSink_domInv (stack : List (Option ObjId))
    (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o)
    (hlen : stack.length ≤ fusedInlineNodes)
    (hflen : frames.length ≤ maxFrames)
    (hstart : ∀ f ∈ frames, f.start ≤ stack.length)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·)) :
    FusedDomInv sampleSingletons Mem.empty (witnessSink stack frames) := by
  have hvalid : FusedBuilderValid sampleSingletons Mem.empty
      (witnessSink stack frames).base := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨witness_sampleInvocation_multiSafe, ?_⟩
      intro o
      simpa [witnessSink, FusedRefs.stackIds, rootOccurs, Option.toList_none,
        List.occurs] using hbound o
    · simpa [witnessSink] using hlen
    · simpa [witnessSink] using
        (by decide : fusedInlineNodes ≤ maxUsize)
    · simpa [witnessSink] using hflen
    · intro f hf
      simpa [witnessSink] using hstart f hf
    · simp [witnessSink, ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      simp [witnessSink] at hkc
  refine ⟨Mem.empty_WF, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [witnessSink] using hord
  · intro hon
    simp [witnessSink] at hon
  · intro _
    exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [witnessSink]
    · intro kc hkc
      simp [witnessSink] at hkc
  · rfl
  · intro o
    rw [parserDom_trackedOccurs_eq_components]
    simpa [witnessSink, FusedRefs.stackIds, Option.toList_none, List.occurs]
      using hbound o
  · intro sp cp hsp
    simp [witnessSink] at hsp
  · intro sp q hsp
    simp [witnessSink] at hsp
  · intro cp q hcp
    simp [witnessSink] at hcp

theorem witnessRootSink_domInv :
    FusedDomInv sampleSingletons Mem.empty witnessRootSink := by
  unfold witnessRootSink
  apply witnessSink_domInv (stack := []) (frames := [])
  · intro o
    simp [List.filterMap, List.occurs]
  · decide
  · decide
  · intro f hf
    cases hf
  · simp [List.Pairwise]

theorem witnessArraySink_domInv :
    FusedDomInv sampleSingletons Mem.empty witnessArraySink := by
  unfold witnessArraySink
  apply witnessSink_domInv (stack := [])
    (frames := [{ isObject := false, start := 0, failed := false }])
  · intro o
    simp [List.filterMap, List.occurs]
  · decide
  · decide
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    simp
  · simp [List.Pairwise]

theorem witnessObjectSink_domInv :
    FusedDomInv sampleSingletons Mem.empty witnessObjectSink := by
  unfold witnessObjectSink
  apply witnessSink_domInv (stack := [])
    (frames := [{ isObject := true, start := 0, failed := false }])
  · intro o
    simp [List.filterMap, List.occurs]
  · decide
  · decide
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    simp
  · simp [List.Pairwise]

/-! ## `ParserInv` for the witness receiver states -/

/-- Any inline witness state whose sink satisfies `FusedDomInv` and whose cursor
lies inside the document satisfies `ParserInv`. -/
theorem witnessState_parserInv (doc : Bytes) (i : Nat) (sink : FusedDomState)
    (hdom : FusedDomInv sampleSingletons Mem.empty sink)
    (hi : i ≤ doc.size) :
    ParserInv sampleSingletons (witnessState doc i sink) := by
  have hids : initialKeyCache.ids = [] := by
    obtain ⟨_, _, _, _, _, hids, _⟩ := witness_keyCache_initial
    exact hids
  refine ⟨rfl, hi, ?_, ?_, ?_, ?_⟩
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · simpa [witnessState] using Nat.zero_le doc.size
    · intro hd
      cases hd
  · simpa [witnessState] using hdom
  · show KeyCacheValid sampleSingletons initialKeyCache sink.base.refs.inv
    exact initialKeyCache_valid (S := sampleSingletons)
      (inv := sink.base.refs.inv) hdom.valid.1.1
  · intro o
    have htr := hdom.trackedBound o
    show sink.trackedOccurs o + initialKeyCache.ids.occurs o ≤
      sink.base.refs.inv.owned.occurs o
    rw [hids]
    simpa [List.occurs] using htr

theorem witnessRootSink_parserInv (doc : Bytes) (i : Nat)
    (hi : i ≤ doc.size) :
    ParserInv sampleSingletons (witnessState doc i witnessRootSink) :=
  witnessState_parserInv doc i witnessRootSink witnessRootSink_domInv hi

theorem witnessArraySink_parserInv (doc : Bytes) (i : Nat)
    (hi : i ≤ doc.size) :
    ParserInv sampleSingletons (witnessState doc i witnessArraySink) :=
  witnessState_parserInv doc i witnessArraySink witnessArraySink_domInv hi

theorem witnessObjectSink_parserInv (doc : Bytes) (i : Nat)
    (hi : i ≤ doc.size) :
    ParserInv sampleSingletons (witnessState doc i witnessObjectSink) :=
  witnessState_parserInv doc i witnessObjectSink witnessObjectSink_domInv hi

theorem witness_initial_parserInv :
    ParserInv sampleSingletons
      (witnessState (ByteString.literal []) 0 witnessRootSink) :=
  witnessRootSink_parserInv (ByteString.literal []) 0 (Nat.zero_le _)

/-! ## Successful DOM construction and push witnesses -/

/-- Post-DOM-construction state for a successful `newEmptyList` returning the
fresh object `9` allocated in `sampleInvocation`. -/
def witnessDomListPostState (s0 : ParserState) : ParserState :=
  { s0 with snk := { s0.snk with base := { s0.snk.base with refs :=
      { s0.snk.base.refs with
        inv := sampleInvocation.alloc 9 (.list []) } } } }

/-- Post-DOM-construction state for a successful `newEmptyDict` returning the
fresh object `9` allocated in `sampleInvocation`. -/
def witnessDomDictPostState (s0 : ParserState) : ParserState :=
  { s0 with snk := { s0.snk with base := { s0.snk.base with refs :=
      { s0.snk.base.refs with
        inv := sampleInvocation.alloc 9 (.dict []) } } } }

theorem witness_newEmptyList_dom_ok :
    NewEmptyListCall dictEnv
      (witnessState (ByteString.literal []) 0 witnessRootSink)
      (witnessDomListPostState
        (witnessState (ByteString.literal []) 0 witnessRootSink))
      (.ok 9) := by
  refine ⟨?_, witness_newEmptyList_post dictEnv⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_newEmptyDict_dom_ok :
    NewEmptyDictCall dictEnv
      (witnessState (ByteString.literal []) 0 witnessRootSink)
      (witnessDomDictPostState
        (witnessState (ByteString.literal []) 0 witnessRootSink))
      (.ok 9) := by
  refine ⟨?_, witness_newEmptyDict_post dictEnv⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sinkPushBuiltCall_ok_root (s : ParserState)
    (o : ObjId) (hframes : s.snk.base.frames = []) :
    sinkPushBuiltCall m1Alloc dictEnv s (.ok o) =
      ({ s with snk := s.snk.setRoot (some o), mem := s.mem }, .ok ()) := by
  rw [parserDom_sinkPushBuiltCall_ok_eq]
  have h : FusedPushDenotes m1Alloc dictEnv s.mem s.snk (some o) =
      .ok (s.snk.setRoot (some o)) s.mem := by
    simp [FusedPushDenotes, hframes]
  simp [h]

theorem witness_newEmptyList_push_ok :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let s' := witnessDomListPostState s0
    let s'' := (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).1
    NewEmptyListCall dictEnv s0 s' (.ok 9) ∧
    (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).2 = .ok () ∧
    ParserInv sampleSingletons s'' ∧
    FusedDomInv sampleSingletons s''.mem s''.snk ∧
    KeyCacheValid sampleSingletons s''.keyCache s''.snk.base.refs.inv ∧
    Invocation.MultiSafe sampleSingletons s''.snk.base.refs.inv ∧
    s''.snk.base.refs.root = some 9 ∧
    s''.snk.base.pending = none ∧
    s''.i = s0.i ∧
    s''.mem.WF := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  let s' := witnessDomListPostState s0
  let s'' := (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).1
  have hcall : NewEmptyListCall dictEnv s0 s' (.ok 9) := by
    simpa [s0, s'] using witness_newEmptyList_dom_ok
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  obtain ⟨hinv', -, -, -, -, -, -, hkey', hokFacts, -⟩ :=
    NewEmptyListCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall hinv0
  obtain ⟨-, -, -, hfreshErr, hslack, hkcFresh, -, -⟩ := hokFacts 9 rfl
  have herrPost : ∀ o, (.ok 9 : Except Fail ObjId) = .ok o →
      o ∉ s'.snk.base.refs.inv.errRefs := by
    intro o ho
    injection ho with hEq
    rw [← hEq]
    simp [s', witnessDomListPostState, s0, witnessState, witnessRootSink,
      witnessSink, Invocation.errRefs, Invocation.alloc]
  have hkcPost : ∀ o, (.ok 9 : Except Fail ObjId) = .ok o →
      o ∉ s'.keyCache.ids := by
    intro o ho
    injection ho with hEq
    rw [← hEq, hkey']
    exact hkcFresh
  have hpush := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinv' (.ok 9)
    herrPost
    (by intro o ho; injection ho with hEq; rw [← hEq]; exact hslack)
    hkcPost
  have hinv'' : ParserInv sampleSingletons s'' := by
    dsimp [s'']
    exact hpush.1
  have hframes' : s'.snk.base.frames = [] := by
    simp [s', witnessDomListPostState, s0, witnessState, witnessRootSink,
      witnessSink]
  have hsink := witness_sinkPushBuiltCall_ok_root s' 9 hframes'
  have hs'' : s'' =
      { s' with snk := s'.snk.setRoot (some 9), mem := s'.mem } := by
    dsimp [s'']
    simp [hsink]
  have hroot : s''.snk.base.refs.root = some 9 := by
    rw [hs'']
    simp [FusedDomState.setRoot]
  have hpend : s''.snk.base.pending = none := by
    rw [hs'']
    simp [FusedDomState.setRoot, s', witnessDomListPostState, s0,
      witnessState, witnessRootSink, witnessSink]
  have hi'' : s''.i = s0.i := by
    rw [hs'']
    simp [s', witnessDomListPostState, s0, witnessState, witnessRootSink,
      witnessSink]
  refine ⟨hcall, ?_, hinv'', hinv''.dom, hinv''.keyCacheValid,
    hinv''.dom.valid.1.1, hroot, hpend, hi'', hinv''.dom.wf⟩
  · change (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).2 = .ok ()
    simp [hsink]

theorem witness_newEmptyDict_push_ok :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let s' := witnessDomDictPostState s0
    let s'' := (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).1
    NewEmptyDictCall dictEnv s0 s' (.ok 9) ∧
    (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).2 = .ok () ∧
    ParserInv sampleSingletons s'' ∧
    FusedDomInv sampleSingletons s''.mem s''.snk ∧
    KeyCacheValid sampleSingletons s''.keyCache s''.snk.base.refs.inv ∧
    Invocation.MultiSafe sampleSingletons s''.snk.base.refs.inv ∧
    s''.snk.base.refs.root = some 9 ∧
    s''.snk.base.pending = none ∧
    s''.i = s0.i ∧
    s''.mem.WF := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  let s' := witnessDomDictPostState s0
  let s'' := (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).1
  have hcall : NewEmptyDictCall dictEnv s0 s' (.ok 9) := by
    simpa [s0, s'] using witness_newEmptyDict_dom_ok
  have hinv0 : ParserInv sampleSingletons s0 := by
    simpa [s0] using witness_initial_parserInv
  obtain ⟨hinv', -, -, -, -, -, -, hkey', hokFacts, -⟩ :=
    NewEmptyDictCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall hinv0
  obtain ⟨-, -, -, hfreshErr, hslack, hkcFresh, -, -⟩ := hokFacts 9 rfl
  have herrPost : ∀ o, (.ok 9 : Except Fail ObjId) = .ok o →
      o ∉ s'.snk.base.refs.inv.errRefs := by
    intro o ho
    injection ho with hEq
    rw [← hEq]
    simp [s', witnessDomDictPostState, s0, witnessState, witnessRootSink,
      witnessSink, Invocation.errRefs, Invocation.alloc]
  have hkcPost : ∀ o, (.ok 9 : Except Fail ObjId) = .ok o →
      o ∉ s'.keyCache.ids := by
    intro o ho
    injection ho with hEq
    rw [← hEq, hkey']
    exact hkcFresh
  have hpush := sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinv' (.ok 9)
    herrPost
    (by intro o ho; injection ho with hEq; rw [← hEq]; exact hslack)
    hkcPost
  have hinv'' : ParserInv sampleSingletons s'' := by
    dsimp [s'']
    exact hpush.1
  have hframes' : s'.snk.base.frames = [] := by
    simp [s', witnessDomDictPostState, s0, witnessState, witnessRootSink,
      witnessSink]
  have hsink := witness_sinkPushBuiltCall_ok_root s' 9 hframes'
  have hs'' : s'' =
      { s' with snk := s'.snk.setRoot (some 9), mem := s'.mem } := by
    dsimp [s'']
    simp [hsink]
  have hroot : s''.snk.base.refs.root = some 9 := by
    rw [hs'']
    simp [FusedDomState.setRoot]
  have hpend : s''.snk.base.pending = none := by
    rw [hs'']
    simp [FusedDomState.setRoot, s', witnessDomDictPostState, s0,
      witnessState, witnessRootSink, witnessSink]
  have hi'' : s''.i = s0.i := by
    rw [hs'']
    simp [s', witnessDomDictPostState, s0, witnessState, witnessRootSink,
      witnessSink]
  refine ⟨hcall, ?_, hinv'', hinv''.dom, hinv''.keyCacheValid,
    hinv''.dom.valid.1.1, hroot, hpend, hi'', hinv''.dom.wf⟩
  · change (sinkPushBuiltCall m1Alloc dictEnv s' (.ok 9)).2 = .ok ()
    simp [hsink]

/-! ## Total concrete `ParserInvOps` instance -/

/-- Error-path receiver update for the witness DOM constructors: raise the
named `MemoryError` in the receiver's invocation, leaving all other fields
alone. -/
def witnessRaiseState (name : String) (s : ParserState) : ParserState :=
  { s with snk := { s.snk with base := { s.snk.base with refs :=
      { s.snk.base.refs with
        inv := s.snk.base.refs.inv.raise ⟨.memory, name, none, none⟩ } } } }

def witnessRaiseListState (s : ParserState) : ParserState :=
  witnessRaiseState "PyList_New" s

def witnessRaiseDictState (s : ParserState) : ParserState :=
  witnessRaiseState "PyDict_New" s

def witnessNewEmptyListImpl (s : ParserState) :
    ParserState × Except Fail ObjId :=
  (witnessRaiseListState s, .error Fail.pyError)

def witnessNewEmptyDictImpl (s : ParserState) :
    ParserState × Except Fail ObjId :=
  (witnessRaiseDictState s, .error Fail.pyError)

theorem witnessNewEmptyListCall (E : Env) (s : ParserState) :
    NewEmptyListCall E s (witnessRaiseListState s) (.error Fail.pyError) := by
  unfold NewEmptyListCall
  refine ⟨?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp [DomNewEmptyListCall]
    refine ⟨rfl, ?_⟩
    right
    refine ⟨[], ⟨.memory, "PyList_New", none, none⟩, ?_⟩
    dsimp [listNew, witnessRaiseListState, witnessRaiseState]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem witnessNewEmptyDictCall (E : Env) (s : ParserState) :
    NewEmptyDictCall E s (witnessRaiseDictState s) (.error Fail.pyError) := by
  unfold NewEmptyDictCall
  refine ⟨?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp [DomNewEmptyDictCall]
    refine ⟨rfl, ?_⟩
    right
    refine ⟨[], ⟨.memory, "PyDict_New", none, none⟩, ?_⟩
    dsimp [dictNew, witnessRaiseDictState, witnessRaiseState]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- One-byte helper step: advance inside the document, otherwise write an
`unexpectedByte` refusal at the terminal cursor. -/
def witnessStepRefusalState (s : ParserState) : ParserState :=
  { s with refusal :=
      { reason := sinkReasonUnexpectedByte, offset := s.i, depth := false } }

def witnessStep (s : ParserState) : ScanOutcome ParserState :=
  if s.i < s.n then .ok { s with i := s.i + 1 }
  else .error (witnessStepRefusalState s) ScanError.refused

private theorem witnessStep_facts {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) {r : ScanOutcome ParserState}
    (h : witnessStep s = r) :
    ParserComposedOutcome S s r ∧
    (∀ t, r = .ok t → s.i < t.i ∧ t.i ≤ s.n) ∧
    (∀ t e, r = .error t e → t.i = s.i) ∧
    (∀ t e, r = .error t e → t.i ≤ s.n) ∧
    (∀ t, r = .ok t → t.refusal = s.refusal) ∧
    ParserSawHighMonotone s r.state ∧
    r.state.sawHigh = s.sawHigh ∧
    r.state.keyCache = s.keyCache ∧
    ParserKeyCacheFrameOrUpdate true s r.state ∧
    ParserKeyCacheFrameOrUpdate false s r.state ∧
    FusedDomInv S r.state.mem r.state.snk ∧
    Invocation.MultiSafe S r.state.snk.base.refs.inv := by
  unfold witnessStep at h
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt] at h
    rw [← h]
    dsimp [ScanOutcome.state]
    have hinvT : ParserInv S { s with i := s.i + 1 } := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hinv.docShape
      · exact Nat.succ_le_of_lt hlt
      · simpa [ParserRefusalWellFormed] using hinv.refusalWellFormed
      · simpa using hinv.dom
      · simpa using hinv.keyCacheValid
      · simpa using hinv.combinedOwned
    have hcomp : ParserComposedOutcome S s (.ok { s with i := s.i + 1 }) :=
      ParserComposedOutcome.of_ok (S := S) (s := s)
        (t := { s with i := s.i + 1 })
        rfl rfl rfl (Nat.le_succ s.i) (Nat.succ_le_of_lt hlt) hinvT rfl
        (fun hs => hs)
    refine ⟨hcomp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      injection ht with hEq
      have hEq' : t = { s with i := s.i + 1 } := hEq.symm
      exact ⟨by simpa [hEq'] using Nat.lt_succ_self s.i,
        by simpa [hEq'] using Nat.succ_le_of_lt hlt⟩
    · intro t e ht
      cases ht
    · intro t e ht
      cases ht
    · intro t ht
      injection ht with hEq
      have hEq' : t = { s with i := s.i + 1 } := hEq.symm
      calc
        t.refusal = ({ s with i := s.i + 1 } : ParserState).refusal :=
          congrArg ParserState.refusal hEq'
        _ = s.refusal := rfl
    · intro hs
      exact hs
    · rfl
    · rfl
    · dsimp [ParserKeyCacheFrameOrUpdate]
      refine ⟨rfl, fun h => h, ?_, ?_⟩
      · simpa using hinv.keyCacheValid.single_len
      · simpa using hinv.keyCacheValid.table_len
    · simp [ParserKeyCacheFrameOrUpdate]
    · simpa using hinv.dom
    · simpa using hinv.dom.valid.1.1
  · rw [if_neg hlt] at h
    rw [← h]
    dsimp [ScanOutcome.state]
    have hwmT : ParserRefusalWellFormed (witnessStepRefusalState s) := by
      unfold ParserRefusalWellFormed witnessStepRefusalState
      refine ⟨?_, ?_⟩
      · simpa using hinv.cursorBound
      · intro hd
        cases hd
    have hinvT : ParserInv S (witnessStepRefusalState s) := by
      refine ⟨?_, ?_, hwmT, ?_, ?_, ?_⟩
      · simpa [witnessStepRefusalState] using hinv.docShape
      · simpa [witnessStepRefusalState] using hinv.cursorBound
      · simpa [witnessStepRefusalState] using hinv.dom
      · simpa [witnessStepRefusalState] using hinv.keyCacheValid
      · intro o
        simpa [witnessStepRefusalState] using hinv.combinedOwned o
    have hcomp : ParserComposedOutcome S s
        (.error (witnessStepRefusalState s) .refused) :=
      ParserComposedOutcome.of_error_refused (S := S) (s := s)
        (t := witnessStepRefusalState s)
        rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT hwmT
        (fun hs => hs)
    refine ⟨hcomp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      cases ht
    · intro t e ht
      injection ht with hT _
      simpa [witnessStepRefusalState] using (congrArg ParserState.i hT).symm
    · intro t e ht
      injection ht with hT _
      have hti : t.i = s.i := by
        simpa [witnessStepRefusalState] using (congrArg ParserState.i hT).symm
      rw [hti]
      exact hinv.cursorBound
    · intro t ht
      cases ht
    · intro hs
      exact hs
    · rfl
    · rfl
    · dsimp [ParserKeyCacheFrameOrUpdate]
      refine ⟨rfl, fun h => h, ?_, ?_⟩
      · simpa [witnessStepRefusalState] using
          hinv.keyCacheValid.single_len
      · simpa [witnessStepRefusalState] using
          hinv.keyCacheValid.table_len
    · rfl
    · simpa [witnessStepRefusalState] using hinv.dom
    · simpa [witnessStepRefusalState] using hinv.dom.valid.1.1

def witnessOps : ParserOps where
  parseString := fun s _ => witnessStep s
  parseNumber := fun s => witnessStep s
  parseLiteral := fun s => witnessStep s
  parseLiteralRun := fun s => witnessStep s
  newEmptyList := witnessNewEmptyListImpl
  newEmptyDict := witnessNewEmptyDictImpl
  endArray := fun s => .error Fail.badTape s.snk s.mem
  endObject := fun s => .error Fail.badTape s.snk s.mem

theorem witness_parseString_spec (s : ParserState) (b : Bool)
    (r : ScanOutcome ParserState) (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.parseString s b = r) :
    ParseStringCallSpec sampleSingletons s b r := by
  dsimp [witnessOps] at h
  have hf := witnessStep_facts (S := sampleSingletons) hinv h
  obtain ⟨hcomp, hcok, hcerr, _, hrefok, hsawMon, _, _, hkcTrue,
    hkcFalse, hdom, hmulti⟩ := hf
  refine ⟨hcomp, hcok, hcerr, hrefok, hsawMon, ?_, ?_⟩
  · cases b
    · exact hkcFalse
    · exact hkcTrue
  · exact ⟨hdom, hmulti⟩

theorem witness_parseNumber_spec (s : ParserState)
    (r : ScanOutcome ParserState) (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.parseNumber s = r) :
    ParseNumberCallSpec sampleSingletons s r := by
  dsimp [witnessOps] at h
  have hf := witnessStep_facts (S := sampleSingletons) hinv h
  obtain ⟨hcomp, hcok, hcerr, hcerrLe, hrefok, _, hsawEq, hkeyEq, _,
    _, hdom, hmulti⟩ := hf
  refine ⟨hcomp, hcok, ?_, hrefok, hsawEq, hkeyEq, ⟨hdom, hmulti⟩⟩
  intro t e ht
  have hti := hcerr t e ht
  exact ⟨Nat.le_of_eq hti.symm, hcerrLe t e ht⟩

theorem witness_parseLiteral_spec (s : ParserState)
    (r : ScanOutcome ParserState) (hinv : ParserInv sampleSingletons s)
    (_hstart : s.i < s.n) (h : witnessOps.parseLiteral s = r) :
    LiteralCallSpec sampleSingletons s r := by
  dsimp [witnessOps] at h
  have hf := witnessStep_facts (S := sampleSingletons) hinv h
  obtain ⟨hcomp, hcok, _, _, _, _, hsawEq, hkeyEq, _, _, _, _⟩ := hf
  exact ⟨hcomp, fun t ht => (hcok t ht).1, hsawEq, hkeyEq⟩

theorem witness_parseLiteralRun_spec (s : ParserState)
    (r : ScanOutcome ParserState) (hinv : ParserInv sampleSingletons s)
    (_hstart : s.i < s.n) (h : witnessOps.parseLiteralRun s = r) :
    LiteralCallSpec sampleSingletons s r := by
  dsimp [witnessOps] at h
  have hf := witnessStep_facts (S := sampleSingletons) hinv h
  obtain ⟨hcomp, hcok, _, _, _, _, hsawEq, hkeyEq, _, _, _, _⟩ := hf
  exact ⟨hcomp, fun t ht => (hcok t ht).1, hsawEq, hkeyEq⟩

theorem witness_endOutcomeSpec {s : ParserState}
    (hinv : ParserInv sampleSingletons s) :
    EndOutcomeSpec sampleSingletons s
      (.error Fail.badTape s.snk s.mem) := by
  unfold EndOutcomeSpec
  have hcomp : ParserComposedOutcome sampleSingletons s
      (applyEndResult s (.error Fail.badTape s.snk s.mem)) := by
    dsimp only [applyEndResult]
    have hinvT : ParserInv sampleSingletons
        { s with snk := s.snk, mem := s.mem } := by
      simpa using hinv
    exact ParserComposedOutcome.of_error (ScanError.ofFail_ne_refused Fail.badTape)
      (s := s) (t := { s with snk := s.snk, mem := s.mem })
      rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT rfl
      (fun hs => hs)
  refine ⟨hcomp, ?_⟩
  rfl

theorem witness_newEmptyList_spec (s s' : ParserState)
    (built : Except Fail ObjId) (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.newEmptyList s = (s', built)) :
    NewEmptyListCall dictEnv s s' built := by
  dsimp [witnessOps, witnessNewEmptyListImpl] at h
  injection h with hs' hbuilt
  rw [← hs', ← hbuilt]
  exact witnessNewEmptyListCall dictEnv s

theorem witness_newEmptyDict_spec (s s' : ParserState)
    (built : Except Fail ObjId) (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.newEmptyDict s = (s', built)) :
    NewEmptyDictCall dictEnv s s' built := by
  dsimp [witnessOps, witnessNewEmptyDictImpl] at h
  injection h with hs' hbuilt
  rw [← hs', ← hbuilt]
  exact witnessNewEmptyDictCall dictEnv s

theorem witness_endArray_spec (s : ParserState) (out : FusedEndResult)
    (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.endArray s = out) :
    EndOutcomeSpec sampleSingletons s out := by
  dsimp [witnessOps] at h
  rw [← h]
  exact witness_endOutcomeSpec hinv

theorem witness_endObject_spec (s : ParserState) (out : FusedEndResult)
    (hinv : ParserInv sampleSingletons s)
    (h : witnessOps.endObject s = out) :
    EndOutcomeSpec sampleSingletons s out := by
  dsimp [witnessOps] at h
  rw [← h]
  exact witness_endOutcomeSpec hinv

def witnessRememberKey (s : ParserState) (_bytes : List UInt8)
    (_len : Nat) (_obj : ObjId) : ParserState :=
  s

theorem witness_rememberKey_spec (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) (hinv : ParserInv sampleSingletons s)
    (_hlive : s.snk.base.refs.inv.heap.live obj = true) :
    ParserInv sampleSingletons (witnessRememberKey s bytes len obj) ∧
      (witnessRememberKey s bytes len obj).doc = s.doc ∧
      (witnessRememberKey s bytes len obj).n = s.n ∧
      (witnessRememberKey s bytes len obj).i = s.i ∧
      (witnessRememberKey s bytes len obj).refusal = s.refusal ∧
      (witnessRememberKey s bytes len obj).sawHigh = s.sawHigh ∧
      (witnessRememberKey s bytes len obj).cacheOn = s.cacheOn ∧
      (witnessRememberKey s bytes len obj).keyCache = s.keyCache :=
  ⟨hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The total witness `ParserInvOps` instance over `sampleSingletons`: the
one-byte helper step, the `PyList_New`/`PyDict_New` memory-error DOM
constructors, `BadTape` container closes, and identity key-cache insertion. -/
def witnessInvOps : ParserInvOps sampleSingletons where
  A := m1Alloc
  E := dictEnv
  ops := witnessOps
  rememberKey := witnessRememberKey
  parseString_spec := witness_parseString_spec
  parseNumber_spec := witness_parseNumber_spec
  parseLiteral_spec := witness_parseLiteral_spec
  parseLiteralRun_spec := witness_parseLiteralRun_spec
  newEmptyList_spec := witness_newEmptyList_spec
  newEmptyDict_spec := witness_newEmptyDict_spec
  endArray_spec := witness_endArray_spec
  endObject_spec := witness_endObject_spec
  rememberKey_spec := witness_rememberKey_spec

/-! ## Invariant helpers for the composed run witnesses -/

private theorem witness_set_i_inv {S : Singletons} {s : ParserState}
    {i' : Nat} (h : ParserInv S s) (hi : i' ≤ s.n) :
    ParserInv S { s with i := i' } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · exact hi
  · simpa [ParserRefusalWellFormed] using h.refusalWellFormed
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

private theorem witness_parserInv_refusal {S : Singletons} {s : ParserState}
    (h : ParserInv S s) {reason offset : Nat} {hdepth : Bool}
    (hwell : offset ≤ s.n)
    (hdepthReason : hdepth = true → reason = sinkReasonDepthExceeded) :
    ParserInv S
      { s with refusal :=
        { reason := reason, offset := offset, depth := hdepth } } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.docShape
  · simpa using h.cursorBound
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · simpa using hwell
    · intro hd
      exact hdepthReason hd
  · simpa using h.dom
  · simpa using h.keyCacheValid
  · intro o
    simpa using h.combinedOwned o

private theorem witness_parserRunInitInv_inv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    ParserInv S (parserRunInitInv s) := by
  unfold parserRunInitInv
  dsimp only
  have hinv1 : ParserInv S { s with cacheOn := parserCacheUsable s } := by
    refine ⟨hinv.docShape, hinv.cursorBound, hinv.refusalWellFormed,
      hinv.dom, hinv.keyCacheValid, hinv.combinedOwned⟩
  change ParserInv S (parserSkipWs (keyCacheBeginInv
    { s with cacheOn := parserCacheUsable s }))
  exact (parserSkipWsInv (keyCacheBeginInv_preserves_ParserInv hinv1)).1

private theorem witness_parserRunInitInv_doc_n_cacheOn (s : ParserState) :
    (parserRunInitInv s).doc = s.doc ∧
    (parserRunInitInv s).n = s.n ∧
    (parserRunInitInv s).cacheOn = parserCacheUsable s ∧
    (parserRunInitInv s).snk = s.snk := by
  unfold parserRunInitInv
  dsimp only
  have hf := parserSkipWs_frame
    ({ { s with cacheOn := parserCacheUsable s } with
        keyCache := keyCacheBegin s.keyCache s.n })
  obtain ⟨hd, hn, hsnk, _, _, _, hco, _⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hd
  · simpa using hn
  · simpa using hco
  · simpa using hsnk

private theorem witness_parserSkipWs_cacheOn (s : ParserState) :
    (parserSkipWs s).cacheOn = s.cacheOn := by
  obtain ⟨_, _, _, _, _, _, hco, _⟩ := parserSkipWs_frame s
  exact hco

private theorem witness_parserSkipWs_snk (s : ParserState) :
    (parserSkipWs s).snk = s.snk := by
  obtain ⟨_, _, hsnk, _, _, _, _, _⟩ := parserSkipWs_frame s
  exact hsnk

/-! ## Error-path DOM push helpers for the witness ops -/

private theorem witness_fusedNoteState_frames (st : FusedBuilderState)
    (e : Fail) :
    (FusedNoteState st e).frames = st.frames := by
  unfold FusedNoteState
  split <;> rfl

private theorem witness_pushBuiltDom_list_inv {s : ParserState}
    (hinv : ParserInv sampleSingletons s) :
    ParserInv sampleSingletons
      (pushBuiltDom witnessOps m1Alloc dictEnv false s).1 := by
  have hcall := witnessNewEmptyListCall dictEnv s
  have hinvDom : ParserInv sampleSingletons (witnessRaiseListState s) :=
    (NewEmptyListCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall hinv).1
  have hpush := (sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvDom
    (.error Fail.pyError)
    (by intro o ho; cases ho)
    (by intro o ho; cases ho)
    (by intro o ho; cases ho)).1
  have hpb : pushBuiltDom witnessOps m1Alloc dictEnv false s =
      sinkPushBuiltCall m1Alloc dictEnv (witnessRaiseListState s)
        (.error Fail.pyError) := by
    simp [pushBuiltDom, witnessOps, witnessNewEmptyListImpl]
  rw [hpb]
  exact hpush

private theorem witness_pushBuiltDom_dict_inv {s : ParserState}
    (hinv : ParserInv sampleSingletons s) :
    ParserInv sampleSingletons
      (pushBuiltDom witnessOps m1Alloc dictEnv true s).1 := by
  have hcall := witnessNewEmptyDictCall dictEnv s
  have hinvDom : ParserInv sampleSingletons (witnessRaiseDictState s) :=
    (NewEmptyDictCall.inv_and_facts (S := sampleSingletons) (E := dictEnv)
      hcall hinv).1
  have hpush := (sinkPushBuiltCallInv (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible hinvDom
    (.error Fail.pyError)
    (by intro o ho; cases ho)
    (by intro o ho; cases ho)
    (by intro o ho; cases ho)).1
  have hpb : pushBuiltDom witnessOps m1Alloc dictEnv true s =
      sinkPushBuiltCall m1Alloc dictEnv (witnessRaiseDictState s)
        (.error Fail.pyError) := by
    simp [pushBuiltDom, witnessOps, witnessNewEmptyDictImpl]
  rw [hpb]
  exact hpush

private theorem witness_pushBuiltDom_list_ok (s : ParserState)
    (hframes : s.snk.base.frames = []) :
    pushBuiltDom witnessOps m1Alloc dictEnv false s =
      ({ (witnessRaiseListState s) with
          snk := ({ (witnessRaiseListState s).snk with
              base := FusedNoteState (witnessRaiseListState s).snk.base
                Fail.pyError }).setRoot none,
          mem := (witnessRaiseListState s).mem }, .ok ()) := by
  have hpb : pushBuiltDom witnessOps m1Alloc dictEnv false s =
      sinkPushBuiltCall m1Alloc dictEnv (witnessRaiseListState s)
        (.error Fail.pyError) := by
    simp [pushBuiltDom, witnessOps, witnessNewEmptyListImpl]
  rw [hpb, parserDom_sinkPushBuiltCall_errorBuilt_eq]
  have hfr : (FusedNoteState (witnessRaiseListState s).snk.base
      Fail.pyError).frames = [] := by
    rw [witness_fusedNoteState_frames]
    simp [witnessRaiseListState, witnessRaiseState, hframes]
  have hpush : FusedPushDenotes m1Alloc dictEnv
      (witnessRaiseListState s).mem
      ({ (witnessRaiseListState s).snk with
         base := FusedNoteState (witnessRaiseListState s).snk.base
           Fail.pyError })
      none =
      .ok (({ (witnessRaiseListState s).snk with
         base := FusedNoteState (witnessRaiseListState s).snk.base
           Fail.pyError }).setRoot none) (witnessRaiseListState s).mem := by
    simp [FusedPushDenotes, hfr]
  simp [hpush]

private theorem witness_pushBuiltDom_dict_ok (s : ParserState)
    (hframes : s.snk.base.frames = []) :
    pushBuiltDom witnessOps m1Alloc dictEnv true s =
      ({ (witnessRaiseDictState s) with
          snk := ({ (witnessRaiseDictState s).snk with
              base := FusedNoteState (witnessRaiseDictState s).snk.base
                Fail.pyError }).setRoot none,
          mem := (witnessRaiseDictState s).mem }, .ok ()) := by
  have hpb : pushBuiltDom witnessOps m1Alloc dictEnv true s =
      sinkPushBuiltCall m1Alloc dictEnv (witnessRaiseDictState s)
        (.error Fail.pyError) := by
    simp [pushBuiltDom, witnessOps, witnessNewEmptyDictImpl]
  rw [hpb, parserDom_sinkPushBuiltCall_errorBuilt_eq]
  have hfr : (FusedNoteState (witnessRaiseDictState s).snk.base
      Fail.pyError).frames = [] := by
    rw [witness_fusedNoteState_frames]
    simp [witnessRaiseDictState, witnessRaiseState, hframes]
  have hpush : FusedPushDenotes m1Alloc dictEnv
      (witnessRaiseDictState s).mem
      ({ (witnessRaiseDictState s).snk with
         base := FusedNoteState (witnessRaiseDictState s).snk.base
           Fail.pyError })
      none =
      .ok (({ (witnessRaiseDictState s).snk with
         base := FusedNoteState (witnessRaiseDictState s).snk.base
           Fail.pyError }).setRoot none) (witnessRaiseDictState s).mem := by
    simp [FusedPushDenotes, hfr]
  simp [hpush]

def witnessPushBuiltListState (s : ParserState) : ParserState :=
  (pushBuiltDom witnessOps m1Alloc dictEnv false s).1

private theorem witness_pushBuiltListState_inv {s : ParserState}
    (hinv : ParserInv sampleSingletons s) :
    ParserInv sampleSingletons (witnessPushBuiltListState s) := by
  unfold witnessPushBuiltListState
  exact witness_pushBuiltDom_list_inv hinv

private theorem witness_pushBuiltListState_facts (s : ParserState)
    (hframes : s.snk.base.frames = [])
    (hpending : s.snk.base.pending = none) :
    (witnessPushBuiltListState s).i = s.i ∧
    (witnessPushBuiltListState s).doc = s.doc ∧
    (witnessPushBuiltListState s).n = s.n ∧
    (witnessPushBuiltListState s).cacheOn = s.cacheOn ∧
    (witnessPushBuiltListState s).snk.base.refs.root = none ∧
    (witnessPushBuiltListState s).snk.base.pending = some Fail.pyError := by
  have hs4 := witness_pushBuiltDom_list_ok s hframes
  unfold witnessPushBuiltListState
  have heq : (pushBuiltDom witnessOps m1Alloc dictEnv false s).1 =
      ({ (witnessRaiseListState s) with
          snk := ({ (witnessRaiseListState s).snk with
              base := FusedNoteState (witnessRaiseListState s).snk.base
                Fail.pyError }).setRoot none,
          mem := (witnessRaiseListState s).mem }) := by
    simp [hs4]
  rw [heq]
  simp [witnessRaiseListState, witnessRaiseState, FusedDomState.setRoot,
    FusedNoteState, hpending]

/-! ## Composed run and adapter witnesses -/

theorem witness_parseValueHere_depth_refuse :
    let doc := ByteString.literal [0x5B]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parseValueHereSourceInv witnessInvOps sinkMaxDepth s0 =
        .error s' .refused ∧
      s'.refusal = { reason := sinkReasonDepthExceeded, offset := 0,
                     depth := true } ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let doc := ByteString.literal [0x5B]
  let s0 := witnessState doc 0 witnessRootSink
  let s' : ParserState :=
    { s0 with refusal :=
        { reason := sinkReasonDepthExceeded, offset := 0, depth := true } }
  refine ⟨s', ?_, ?_, ?_⟩
  · rfl
  · rfl
  · have h0 : ParserInv sampleSingletons s0 :=
      witnessRootSink_parserInv doc 0 (Nat.zero_le _)
    have hinv' : ParserInv sampleSingletons s' := by
      have h := witness_parserInv_refusal (S := sampleSingletons) (s := s0)
        h0 (reason := sinkReasonDepthExceeded) (offset := 0)
        (hdepth := true) (Nat.zero_le s0.n) (by intro _; rfl)
      simpa [s'] using h
    exact hinv'

theorem witness_parserRun_unexpected_byte_refuse :
    let doc := ByteString.literal [0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parserRunSourceInv witnessInvOps s0 = .error s' .refused ∧
      s'.refusal = { reason := sinkReasonUnexpectedByte, offset := 0,
                     depth := false } ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let doc := ByteString.literal [0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  let s' : ParserState :=
    { s3 with refusal :=
        { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } }
  refine ⟨s', ?_, ?_, ?_⟩
  · rfl
  · rfl
  · have h0 : ParserInv sampleSingletons s0 :=
      witnessRootSink_parserInv doc 0 (Nat.zero_le _)
    have h3 : ParserInv sampleSingletons s3 :=
      witness_parserRunInitInv_inv h0
    have hinv' : ParserInv sampleSingletons s' := by
      have h := witness_parserInv_refusal (S := sampleSingletons) (s := s3)
        h3 (reason := sinkReasonUnexpectedByte) (offset := 0)
        (hdepth := false) (Nat.zero_le s3.n) (by intro hd; cases hd)
      simpa [s'] using h
    exact hinv'

theorem witness_parserRun_empty_array_accept :
    let doc := ByteString.literal [0x5B, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parserRunSourceInv witnessInvOps s0 = .ok s' ∧
      s'.i = 2 ∧
      ParserInv sampleSingletons s' ∧
      s'.cacheOn = parserCacheUsable s0 ∧
      s'.snk.base.pending = some Fail.pyError ∧
      s'.snk.base.refs.root = none := by
  dsimp only
  let doc := ByteString.literal [0x5B, 0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  let s1 := { s3 with i := 2 }
  let s4 := witnessPushBuiltListState s1
  let s5 := parserSkipWs s4
  have h0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have h3 : ParserInv sampleSingletons s3 :=
    witness_parserRunInitInv_inv h0
  obtain ⟨h3doc, h3n, h3co, h3snk⟩ :=
    witness_parserRunInitInv_doc_n_cacheOn s0
  have hs1_doc : s1.doc = doc := by
    change (parserRunInitInv s0).doc = s0.doc
    exact h3doc
  have hs1_n : s1.n = doc.size := by
    change (parserRunInitInv s0).n = s0.n
    exact h3n
  have hs1_co : s1.cacheOn = parserCacheUsable s0 := by
    change (parserRunInitInv s0).cacheOn = parserCacheUsable s0
    exact h3co
  have hs1_snk : s1.snk = s0.snk := by
    change (parserRunInitInv s0).snk = s0.snk
    exact h3snk
  have hs1_frames : s1.snk.base.frames = [] := by
    rw [hs1_snk]
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hs1_pend : s1.snk.base.pending = none := by
    rw [hs1_snk]
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hs1_i : (2 : Nat) ≤ s3.n := by
    change (2 : Nat) ≤ (parserRunInitInv s0).n
    rw [h3n]
    change (2 : Nat) ≤ (ByteString.literal [0x5B, 0x5D]).size
    decide
  have h1 : ParserInv sampleSingletons s1 :=
    witness_set_i_inv h3 hs1_i
  have h4 : ParserInv sampleSingletons s4 :=
    witness_pushBuiltListState_inv h1
  obtain ⟨h4i1, h4doc1, h4n1, h4co1, h4root1, h4pend1⟩ :=
    witness_pushBuiltListState_facts s1 hs1_frames hs1_pend
  have h4i : s4.i = 2 := by
    simpa [s4, s1] using h4i1
  have h4doc : s4.doc = doc := by
    change (witnessPushBuiltListState s1).doc = doc
    rw [h4doc1]
    exact hs1_doc
  have h4n : s4.n = doc.size := by
    change (witnessPushBuiltListState s1).n = doc.size
    rw [h4n1]
    exact hs1_n
  have h4co : s4.cacheOn = parserCacheUsable s0 := by
    change (witnessPushBuiltListState s1).cacheOn = parserCacheUsable s0
    rw [h4co1]
    exact hs1_co
  have h4root : s4.snk.base.refs.root = none := by
    change (witnessPushBuiltListState s1).snk.base.refs.root = none
    exact h4root1
  have h4pend : s4.snk.base.pending = some Fail.pyError := by
    change (witnessPushBuiltListState s1).snk.base.pending = some Fail.pyError
    exact h4pend1
  have hs5eq : s5 = s4 := by
    dsimp [s5]
    have hnot : ¬ s4.i < s4.n := by
      rw [h4i, h4n]
      decide
    simp [parserSkipWs, hnot]
  have h5i : s5.i = 2 := by
    rw [hs5eq, h4i]
  have h5 : ParserInv sampleSingletons s5 := by
    dsimp [s5]
    exact (parserSkipWsInv h4).1
  have h5co : s5.cacheOn = parserCacheUsable s0 := by
    calc
      s5.cacheOn = (parserSkipWs s4).cacheOn := rfl
      _ = s4.cacheOn := witness_parserSkipWs_cacheOn s4
      _ = parserCacheUsable s0 := h4co
  have h5pend : s5.snk.base.pending = some Fail.pyError := by
    have hsnk : s5.snk = s4.snk := by
      dsimp [s5]
      exact witness_parserSkipWs_snk s4
    rw [hsnk]
    exact h4pend
  have h5root : s5.snk.base.refs.root = none := by
    have hsnk : s5.snk = s4.snk := by
      dsimp [s5]
      exact witness_parserSkipWs_snk s4
    rw [hsnk]
    exact h4root
  refine ⟨s5, ?_, h5i, h5, h5co, h5pend, h5root⟩
  rfl

theorem witness_parserRun_trailing_data_refuse :
    let doc := ByteString.literal [0x5B, 0x5D, 0x78]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parserRunSourceInv witnessInvOps s0 = .error s' .refused ∧
      s'.refusal = { reason := sinkReasonTrailingData, offset := 2,
                     depth := false } ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let doc := ByteString.literal [0x5B, 0x5D, 0x78]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  let s1 := { s3 with i := 2 }
  let s4 := witnessPushBuiltListState s1
  let s5 := parserSkipWs s4
  let s' : ParserState :=
    { s5 with refusal :=
        { reason := sinkReasonTrailingData, offset := s5.i, depth := false } }
  have h0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have h3 : ParserInv sampleSingletons s3 :=
    witness_parserRunInitInv_inv h0
  obtain ⟨h3doc, h3n, _, h3snk⟩ :=
    witness_parserRunInitInv_doc_n_cacheOn s0
  have hs1_doc : s1.doc = doc := by
    change (parserRunInitInv s0).doc = s0.doc
    exact h3doc
  have hs1_n : s1.n = doc.size := by
    change (parserRunInitInv s0).n = s0.n
    exact h3n
  have hs1_snk : s1.snk = s0.snk := by
    change (parserRunInitInv s0).snk = s0.snk
    exact h3snk
  have hs1_frames : s1.snk.base.frames = [] := by
    rw [hs1_snk]
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hs1_pend : s1.snk.base.pending = none := by
    rw [hs1_snk]
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hs1_i : (2 : Nat) ≤ s3.n := by
    change (2 : Nat) ≤ (parserRunInitInv s0).n
    rw [h3n]
    change (2 : Nat) ≤ (ByteString.literal [0x5B, 0x5D, 0x78]).size
    decide
  have h1 : ParserInv sampleSingletons s1 :=
    witness_set_i_inv h3 hs1_i
  have h4 : ParserInv sampleSingletons s4 :=
    witness_pushBuiltListState_inv h1
  obtain ⟨h4i1, h4doc1, h4n1, _, _, _⟩ :=
    witness_pushBuiltListState_facts s1 hs1_frames hs1_pend
  have h4i : s4.i = 2 := by
    simpa [s4, s1] using h4i1
  have h4doc : s4.doc = doc := by
    change (witnessPushBuiltListState s1).doc = doc
    rw [h4doc1]
    exact hs1_doc
  have h4n : s4.n = doc.size := by
    change (witnessPushBuiltListState s1).n = doc.size
    rw [h4n1]
    exact hs1_n
  have h4_nsize : s4.n = s4.doc.size := by
    rw [h4doc]
    exact h4n
  have h4lt : s4.i < s4.n := by
    rw [h4i, h4n]
    decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((s4.doc[s4.i]?).getD 0).toNat = false := by
    rw [h4doc, h4i]
    decide
  have hskip : parserSkipWs s4 = s4 :=
    parserSkipWs_eq_of_nonws_state h4lt h4_nsize hnw
  have hs5eq : s5 = s4 := by
    dsimp [s5]
    exact hskip
  have h5i : s5.i = 2 := by
    rw [hs5eq, h4i]
  have h5 : ParserInv sampleSingletons s5 := by
    dsimp [s5]
    exact (parserSkipWsInv h4).1
  have hinv' : ParserInv sampleSingletons s' := by
    have h := witness_parserInv_refusal (S := sampleSingletons) (s := s5)
      h5 (reason := sinkReasonTrailingData) (offset := s5.i)
      (hdepth := false) h5.cursorBound (by intro hd; cases hd)
    simpa [s'] using h
  refine ⟨s', ?_, ?_, hinv'⟩
  · rfl
  · simp [s', h5i]

theorem witness_parseLiteralAdapter_accept :
    let doc := ByteString.literal [0x74, 0x72, 0x75, 0x65]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parseLiteralAdapter m1Alloc sampleSingletons.true
        sampleSingletons.false sampleSingletons.none s0 = .ok s' ∧
      s'.i = 4 ∧
      s'.snk.base.refs.root = some sampleSingletons.true ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let doc := ByteString.literal [0x74, 0x72, 0x75, 0x65]
  let s0 := witnessState doc 0 witnessRootSink
  let s' : ParserState :=
    { s0 with i := 4,
              snk := retainRootState witnessRootSink sampleSingletons.true,
              mem := Mem.empty,
              refusal := s0.refusal }
  have hlit : literalAtSource doc 0 sampleSingletons.true
      sampleSingletons.false sampleSingletons.none =
        .ok 4 sampleSingletons.true := by decide
  have hpush : FusedPushCachedDenotes m1Alloc Mem.empty witnessRootSink
      sampleSingletons.true =
      .ok (retainRootState witnessRootSink sampleSingletons.true)
        Mem.empty := by
    simp [FusedPushCachedDenotes, witnessRootSink, witnessSink]
  have hout : parseLiteralAdapter m1Alloc sampleSingletons.true
      sampleSingletons.false sampleSingletons.none s0 = .ok s' := by
    simp [s', s0, doc, witnessState, parseLiteralAdapter, adaptParseMethodOutcome,
      parseLiteralSource, hlit, hpush]
  have h0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hspec := parseLiteralAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible h0 (by decide : s0.i < s0.n)
  have hinv' : ParserInv sampleSingletons s' := by
    have h := hspec.composed.inv
    rw [hout] at h
    change ParserInv sampleSingletons s' at h
    exact h
  have hroot : s'.snk.base.refs.root = some sampleSingletons.true := by
    simp [s', retainRootState, witnessRootSink, witnessSink]
  refine ⟨s', hout, ?_, hroot, hinv'⟩
  rfl

theorem witness_parseLiteralAdapter_refusal :
    let doc := ByteString.literal [0x74, 0x72, 0x75, 0x58]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ s', parseLiteralAdapter m1Alloc sampleSingletons.true
        sampleSingletons.false sampleSingletons.none s0 =
          .error s' .refused ∧
      s'.refusal = { reason := sinkReasonBadLiteral, offset := 3,
                     depth := false } ∧
      ParserInv sampleSingletons s' := by
  dsimp only
  let doc := ByteString.literal [0x74, 0x72, 0x75, 0x58]
  let s0 := witnessState doc 0 witnessRootSink
  let s' : ParserState := { s0 with refusal := badLiteralRefusal 3 }
  have hlit : literalAtSource doc 0 sampleSingletons.true
      sampleSingletons.false sampleSingletons.none =
        .badLiteral 3 := by decide
  have hout : parseLiteralAdapter m1Alloc sampleSingletons.true
      sampleSingletons.false sampleSingletons.none s0 =
        .error s' .refused := by
    simp [s', s0, doc, witnessState, parseLiteralAdapter, adaptParseMethodOutcome,
      parseLiteralSource, hlit, badLiteralRefusal]
  have h0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hspec := parseLiteralAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible h0 (by decide : s0.i < s0.n)
  have hinv' : ParserInv sampleSingletons s' := by
    have h := hspec.composed.inv
    rw [hout] at h
    change ParserInv sampleSingletons s' at h
    exact h
  have href : s'.refusal =
      { reason := sinkReasonBadLiteral, offset := 3, depth := false } := by
    simp [s', badLiteralRefusal, sinkReasonBadLiteral]
  exact ⟨s', hout, href, hinv'⟩

/-- Conditional wake of `parseLiteralRunAdapter_singletons` for the concrete
singleton/allocator pair.  The run post-state key-cache and combined-ownership
obligation `hkey` is the caller obligation recorded in
`ParserHelperAdapters`; the source run contract does not expose those two
`ParserInv` components, so a fully concrete `hkey` witness is blocked on that
strengthened source contract. -/
theorem witness_parseLiteralRunAdapter_spec {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hstart : s.i < s.n)
    (hframes : s.snk.base.frames ≠ [])
    (hkey : LiteralRunMethodKeyCachePost sampleSingletons s
      (parseLiteralRunSource m1Alloc s.doc s.i s.snk s.mem s.refusal
        sampleSingletons.true sampleSingletons.false sampleSingletons.none)) :
    LiteralCallSpec sampleSingletons s
      (parseLiteralRunAdapter m1Alloc sampleSingletons.true
        sampleSingletons.false sampleSingletons.none s) :=
  parseLiteralRunAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible hinv hstart hframes hkey

/-- The generic composed entry contracts instantiated with the total witness
adapter: these are the concrete kernel-checked instances of the method-level
contracts, in addition to the direct evaluation witnesses above. -/
theorem witness_parseValueHere_contract_instance :
    let doc := ByteString.literal [0x5B, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ParserComposedMethodOutcome sampleSingletons s0
      (parseValueHereSourceInv witnessInvOps 0 s0) := by
  dsimp only
  let doc := ByteString.literal [0x5B, 0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  exact parseValueHereSourceInv_contract (S := sampleSingletons)
    witnessInvOps m1Alloc_admissible 0
    (witnessRootSink_parserInv doc 0 (Nat.zero_le _))

theorem witness_parseArray_contract_instance :
    let doc := ByteString.literal [0x5B, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ParserComposedMethodOutcome sampleSingletons s0
      (parseArraySourceInv witnessInvOps 0 s0) := by
  dsimp only
  let doc := ByteString.literal [0x5B, 0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  exact parseArraySourceInv_contract (S := sampleSingletons)
    witnessInvOps m1Alloc_admissible 0
    (witnessRootSink_parserInv doc 0 (Nat.zero_le _))
    (by decide : s0.i < s0.n)

theorem witness_parseObject_contract_instance :
    let doc := ByteString.literal [0x7B, 0x7D]
    let s0 := witnessState doc 0 witnessRootSink
    ParserComposedMethodOutcome sampleSingletons s0
      (parseObjectSourceInv witnessInvOps 0 s0) := by
  dsimp only
  let doc := ByteString.literal [0x7B, 0x7D]
  let s0 := witnessState doc 0 witnessRootSink
  exact parseObjectSourceInv_contract (S := sampleSingletons)
    witnessInvOps m1Alloc_admissible 0
    (witnessRootSink_parserInv doc 0 (Nat.zero_le _))
    (by decide : s0.i < s0.n)

theorem witness_parserRun_contract_instance :
    let doc := ByteString.literal [0x5B, 0x5D]
    let s0 := witnessState doc 0 witnessRootSink
    ParserRunComposedOutcome sampleSingletons s0
      (parserRunSourceInv witnessInvOps s0) := by
  dsimp only
  let doc := ByteString.literal [0x5B, 0x5D]
  let s0 := witnessState doc 0 witnessRootSink
  exact (parserRunSourceInv_contract (S := sampleSingletons)
    witnessInvOps m1Alloc_admissible
    (witnessRootSink_parserInv doc 0 (Nat.zero_le _))).1

end Zjson.ParserProof.FusedRefinement
