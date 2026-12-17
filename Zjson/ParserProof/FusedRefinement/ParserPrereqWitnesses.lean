/-
Concrete non-vacuity witnesses for the parser prerequisite model: a total
`ParserOps` instance satisfying `ParserOpsWellBehaved`, concrete receiver and
`FusedDomState` fixtures, and closed instances of the error-union, refusal,
`skipWs`, sink/DOM composition, and public method contracts.
-/
import Zjson.ParserProof.FusedRefinement.ParserMethodsContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-- One-step sample helper outcome: advance the cursor by one inside the
document, otherwise return a refusal without moving. -/
def sampleAdvance (s : ParserState) : ScanOutcome ParserState :=
  if s.i < s.n then .ok { s with i := s.i + 1 } else .error s ScanError.refused

theorem sampleAdvance_spec {s : ParserState} (hi : s.i ≤ s.n) :
    HelperOutcomeSpec s (sampleAdvance s) := by
  unfold sampleAdvance
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only
    exact ⟨Nat.lt_succ_self s.i, Nat.succ_le_of_lt hlt, rfl⟩
  · rw [if_neg hlt]
    unfold HelperOutcomeSpec
    dsimp only
    exact ⟨rfl, rfl, rfl, hi⟩

def sampleOps : ParserOps where
  parseString := fun s _ => sampleAdvance s
  parseNumber := fun s => sampleAdvance s
  parseLiteral := fun s => sampleAdvance s
  parseLiteralRun := fun s => sampleAdvance s
  newEmptyList := fun s => (s, .error Fail.pyError)
  newEmptyDict := fun s => (s, .error Fail.pyError)
  endArray := fun s => .error Fail.badTape s.snk s.mem
  endObject := fun s => .error Fail.badTape s.snk s.mem

theorem sampleOps_wellBehaved : ParserOpsWellBehaved sampleOps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s b r hi h
    dsimp [sampleOps] at h
    rw [← h]
    exact sampleAdvance_spec hi
  · intro s r hi h
    dsimp [sampleOps] at h
    rw [← h]
    exact sampleAdvance_spec hi
  · intro s r hi h
    dsimp [sampleOps] at h
    rw [← h]
    exact sampleAdvance_spec hi
  · intro s r hi h
    dsimp [sampleOps] at h
    rw [← h]
    exact sampleAdvance_spec hi
  · intro s s' built h
    dsimp [sampleOps] at h
    injection h with hEq _
    subst hEq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro s s' built h
    dsimp [sampleOps] at h
    injection h with hEq _
    subst hEq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A concrete inline fused-builder receiver over `sampleInvocation`. -/
def witnessSink (stack : List (Option ObjId)) (frames : List FusedFrame) :
    FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := stack,
                  root := none }
        stackCap := fusedInlineNodes
        onHeap := false
        frames := frames
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := true }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

def witnessState (doc : Bytes) (i : Nat) (snk : FusedDomState) : ParserState :=
  { doc := doc
    n := doc.size
    i := i
    snk := snk
    mem := Mem.empty
    sawHigh := false
    refusal := { reason := 0, offset := 0, depth := false }
    cacheOn := false
    keyCache := initialKeyCache }

theorem wsScanFrom_nonws {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i < s.n)
    (hnw : Zjson.ParserProof.Core.isWsSpace
      ((s.doc[s.i]?).getD 0).toNat = false) :
    wsScanFrom s.doc s.i = s.i := by
  have hlt : s.i < s.doc.size := by omega
  rw [wsScanFrom_step s.doc s.i hlt]
  simp [hnw]

theorem parserSkipWs_eq_of_nonws_state {s : ParserState}
    (hi : s.i < s.n) (hshape : s.n = s.doc.size)
    (hnw : Zjson.ParserProof.Core.isWsSpace
      ((s.doc[s.i]?).getD 0).toNat = false) :
    parserSkipWs s = s := by
  unfold parserSkipWs
  rw [if_pos hi]
  have hnon := wsScanFrom_nonws hshape hi hnw
  rw [hnon]

theorem openState_nonws_of_sample {s : ParserState}
    (hshape : s.n = s.doc.size) (hpos : s.i + 1 < s.n)
    (hnw : Zjson.ParserProof.Core.isWsSpace
      ((s.doc[s.i + 1]?).getD 0).toNat = false) :
    openState s = { s with i := s.i + 1 } := by
  unfold openState
  let t : ParserState := { s with i := s.i + 1 }
  have hi : t.i < t.n := by change s.i + 1 < s.n; exact hpos
  have hshapeT : t.n = t.doc.size := by change s.n = s.doc.size; exact hshape
  have hnwT : Zjson.ParserProof.Core.isWsSpace
      ((t.doc[t.i]?).getD 0).toNat = false := by
    change Zjson.ParserProof.Core.isWsSpace
      ((s.doc[s.i + 1]?).getD 0).toNat = false
    exact hnw
  change parserSkipWs t = { s with i := s.i + 1 }
  rw [parserSkipWs_eq_of_nonws_state hi hshapeT hnwT]

def witnessRootSink : FusedDomState :=
  witnessSink [] []

def witnessArraySink : FusedDomState :=
  witnessSink [] [{ isObject := false, start := 0, failed := false }]

def witnessObjectSink : FusedDomState :=
  witnessSink [] [{ isObject := true, start := 0, failed := false }]

/-! ## Error-union and refusal witnesses -/

theorem witness_trySeq_error_propagation :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    trySeq (fun s => .error { s with i := s.i + 1 } ScanError.noMemory)
      (fun s => .ok { s with i := s.i + 10 }) s0 =
      .error { s0 with i := s0.i + 1 } ScanError.noMemory := by
  rfl

theorem witness_trySeq_success_composition :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    trySeq (fun s => .ok { s with i := s.i + 1 })
      (fun s => .ok { s with i := s.i + 2 }) s0 =
      .ok { s0 with i := s0.i + 3 } := by
  rfl

theorem witness_fail_refusal_record :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    (parserFailSource s0 sinkReasonExpectedComma 7).1.refusal =
      { reason := sinkReasonExpectedComma, offset := 7, depth := false } ∧
    (parserFailSource s0 sinkReasonExpectedComma 7).2 = ScanError.refused ∧
    (parserFailSource s0 sinkReasonExpectedComma 7).1.i = s0.i := by
  exact ⟨rfl, rfl, rfl⟩

theorem witness_failDepth_refusal_record :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    (parserFailDepthSource s0 5).1.refusal =
      { reason := sinkReasonDepthExceeded, offset := 5, depth := true } ∧
    (parserFailDepthSource s0 5).2 = ScanError.refused ∧
    (parserFailDepthSource s0 5).1.i = s0.i := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## `skipWs` witnesses -/

theorem witness_skipWs_advances :
    let doc := ByteString.literal [0x20, 0x09, 0x0A, 0x5B]
    let s0 := witnessState doc 0 witnessRootSink
    (parserSkipWs s0).i = 3 ∧ (parserSkipWs s0).refusal = s0.refusal ∧
      (parserSkipWs s0).doc = doc := by
  decide

theorem witness_skipWs_at_end :
    let doc := ByteString.literal [0x5D]
    let s0 := witnessState doc 1 witnessRootSink
    parserSkipWs s0 = s0 := by
  dsimp only
  unfold parserSkipWs
  rw [if_neg (by decide)]

/-! ## Sink and DOM composition witnesses -/

theorem witness_sink_begin_array :
    let s0 := witnessState (ByteString.literal [0x5B]) 0 witnessRootSink
    (sinkBeginCall false s0).2 = .ok () ∧
    (sinkBeginCall false s0).1.snk.base.frames =
      [{ isObject := false, start := 0, failed := false }] := by
  dsimp only
  refine ⟨rfl, rfl⟩

theorem witness_sink_pushBuilt_ok_root :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    (sinkPushBuiltCall m1Alloc dictEnv s0 (.ok 3)).2 = .ok () ∧
    (sinkPushBuiltCall m1Alloc dictEnv s0 (.ok 3)).1.snk.base.refs.root =
      some 3 ∧
    (sinkPushBuiltCall m1Alloc dictEnv s0 (.ok 3)).1.snk.base.pending =
      none := by
  dsimp only
  refine ⟨rfl, rfl, rfl⟩

theorem witness_sink_pushBuilt_error_defers :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    (sinkPushBuiltCall m1Alloc dictEnv s0 (.error Fail.pyError)).2 = .ok () ∧
    (sinkPushBuiltCall m1Alloc dictEnv s0
      (.error Fail.pyError)).1.snk.base.pending =
      some Fail.pyError ∧
    (sinkPushBuiltCall m1Alloc dictEnv s0
      (.error Fail.pyError)).1.snk.base.refs.root = none := by
  dsimp only
  refine ⟨rfl, rfl, rfl⟩

theorem witness_sink_pushBuilt_newEmpty_composition :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let r := pushBuiltDom sampleOps m1Alloc dictEnv false s0
    r.2 = .ok () ∧ r.1.snk.base.pending = some Fail.pyError ∧
      r.1.snk.base.refs.root = none ∧ r.1.i = s0.i := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem witness_newEmptyList_dom_call :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let t := sampleInvocation.alloc 9 (.list [])
    let s' := { s0 with snk :=
      { s0.snk with base :=
        { s0.snk.base with refs :=
          { s0.snk.base.refs with inv := t } } } }
    NewEmptyListCall dictEnv s0 s' (.ok 9) ∧
    Invocation.MultiSafe sampleSingletons sampleInvocation := by
  constructor
  · refine ⟨?_, witness_newEmptyList_post dictEnv⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (by decide : Invocation.Safe sampleSingletons
      sampleInvocation).toMultiSafe

/-! ## Public method contracts and concrete outcomes -/

def pushErrorRootState (s : ParserState) : ParserState :=
  (sinkPushBuiltCall m1Alloc dictEnv s (.error Fail.pyError)).1

theorem witness_parseValueHere_depth_refusal :
    let s0 := witnessState (ByteString.literal [0x7B]) 0 witnessRootSink
    (parseValueHereSource sampleOps m1Alloc dictEnv sinkMaxDepth s0).state.i =
      s0.i ∧
    ∃ s' e, parseValueHereSource sampleOps m1Alloc dictEnv sinkMaxDepth s0 =
        .error s' e ∧
      s'.refusal =
        { reason := sinkReasonDepthExceeded, offset := 0, depth := true } ∧
      e = ScanError.refused := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x7B]) 0 witnessRootSink
  let ref : ParserRefusal :=
    { reason := sinkReasonDepthExceeded, offset := 0, depth := true }
  let s' : ParserState := { s0 with refusal := ref }
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨s', ScanError.refused, ?_, ?_, ?_⟩ <;> rfl

theorem witness_parseValueHere_empty_array :
    let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
      witnessRootSink
    ∃ s', parseValueHereSource sampleOps m1Alloc dictEnv 0 s0 = .ok s' ∧
      s'.i = 2 ∧ s'.snk.base.pending = some Fail.pyError ∧
      s'.snk.base.refs.root = none := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0 witnessRootSink
  refine ⟨pushErrorRootState { s0 with i := 2 }, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem witness_parseArray_empty :
    let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
      witnessRootSink
    ∃ s', parseArraySource sampleOps m1Alloc dictEnv 0 s0 = .ok s' ∧
      s'.i = 2 ∧ s'.snk.base.pending = some Fail.pyError := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0 witnessRootSink
  have hopen : openState s0 = { s0 with i := 1 } :=
    openState_nonws_of_sample rfl (by decide) (by decide)
  refine ⟨pushErrorRootState { s0 with i := 2 }, ?_, ?_, ?_⟩
  · change parseArrayAux sampleOps m1Alloc dictEnv 6 0 s0 =
      .ok (pushErrorRootState { s0 with i := 2 })
    simp only [parseArrayAux, hopen]
    rfl
  · rfl
  · dsimp only [pushErrorRootState]
    rfl

theorem witness_parseObject_empty :
    let s0 := witnessState (ByteString.literal [0x7B, 0x7D]) 0
      witnessRootSink
    ∃ s', parseObjectSource sampleOps m1Alloc dictEnv 0 s0 = .ok s' ∧
      s'.i = 2 ∧ s'.snk.base.pending = some Fail.pyError := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x7B, 0x7D]) 0 witnessRootSink
  have hopen : openState s0 = { s0 with i := 1 } :=
    openState_nonws_of_sample rfl (by decide) (by decide)
  refine ⟨pushErrorRootState { s0 with i := 2 }, ?_, ?_, ?_⟩
  · change parseObjectAux sampleOps m1Alloc dictEnv 6 0 s0 =
      .ok (pushErrorRootState { s0 with i := 2 })
    simp only [parseObjectAux, hopen]
    rfl
  · rfl
  · dsimp only [pushErrorRootState]
    rfl

theorem witness_parseArray_bad_lead_refusal :
    let s0 := witnessState (ByteString.literal [0x5B, 0x78, 0x5D]) 0
      witnessRootSink
    ∃ s' e, parseArraySource sampleOps m1Alloc dictEnv 0 s0 = .error s' e ∧
      s'.refusal = { reason := sinkReasonUnexpectedByte, offset := 1,
                     depth := false } ∧ e = ScanError.refused := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x5B, 0x78, 0x5D]) 0
    witnessRootSink
  let ref : ParserRefusal :=
    { reason := sinkReasonUnexpectedByte, offset := 1, depth := false }
  let s' : ParserState := { s0 with i := 1, snk := witnessArraySink, refusal := ref }
  have hopen : openState s0 = { s0 with i := 1 } :=
    openState_nonws_of_sample rfl (by decide) (by decide)
  refine ⟨s', ScanError.refused, ?_, ?_, ?_⟩
  · change parseArrayAux sampleOps m1Alloc dictEnv 8 0 s0 =
      .error s' ScanError.refused
    simp only [parseArrayAux, hopen]
    with_unfolding_all rfl
  · rfl
  · rfl

theorem witness_run_empty_document_refusal :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    ∃ s' e, parserRunSource sampleOps m1Alloc dictEnv s0 = .error s' e ∧
      s'.refusal = { reason := sinkReasonUnexpectedByte, offset := 0,
                     depth := false } ∧
      s'.cacheOn = parserCacheUsable s0 ∧ e = ScanError.refused := by
  dsimp only
  let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
  refine ⟨{ parserRunInit s0 with refusal :=
      { reason := sinkReasonUnexpectedByte, offset := 0, depth := false } },
    ScanError.refused, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl

theorem witness_run_empty_array_accepts :
    let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0
      witnessRootSink
    ∃ s', parserRunSource sampleOps m1Alloc dictEnv s0 = .ok s' ∧
      s'.i = 2 ∧ s'.cacheOn = parserCacheUsable s0 ∧
      s'.snk.base.pending = some Fail.pyError := by
  dsimp only
  let s0 := witnessState (ByteString.literal [0x5B, 0x5D]) 0 witnessRootSink
  refine ⟨pushErrorRootState { parserRunInit s0 with i := 2 },
    ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl

end Zjson.ParserProof.FusedRefinement
