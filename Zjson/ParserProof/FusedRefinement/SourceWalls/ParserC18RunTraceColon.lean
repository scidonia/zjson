/-
Concrete source run refusal for the C18 expected-colon witness.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

private theorem chooseEffectCall_ok_spec {P : ParserState -> ObjId -> Prop}
    {s s' : ParserState} {o : ObjId}
    (h : chooseEffectCall P s = .ok (s', o)) : P s' o := by
  classical
  unfold chooseEffectCall at h
  split at h
  · rename_i hex
    have hspec := Classical.choose_spec hex
    have hp := Classical.choose_spec hspec
    injection h with hpair
    injection hpair with hs ho
    rw [← hs, ← ho]
    exact hp
  · cases h

private theorem keyCacheLookup_initial_a :
    keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := by
  apply keyCacheLookup_single_miss (kc := initialKeyCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · rfl
  · rfl
  · decide
  · unfold initialKeyCache
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [keyCacheSingleLen]

private theorem recordKeyCacheMiss_initial_enabled :
    (recordKeyCacheMiss initialKeyCache).enabled = true := by
  unfold recordKeyCacheMiss initialKeyCache keyCacheMissBudget
  decide

private theorem keyCacheLookup_miss_a :
    keyCacheLookup (recordKeyCacheMiss initialKeyCache) [0x61] 1 =
      (none, recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache)) := by
  apply keyCacheLookup_single_miss (kc := recordKeyCacheMiss initialKeyCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
  · exact recordKeyCacheMiss_initial_enabled
  · rfl
  · decide
  · show (recordKeyCacheMiss initialKeyCache).single.getD 0x61 none = none
    unfold recordKeyCacheMiss initialKeyCache
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [keyCacheSingleLen]

private theorem parseStringSource_key_a_ok
    {doc : Bytes} {s : ParserState}
    (hsdoc : s.doc = doc) (hsn : s.n = 10) (hsi : s.i = 1)
    (hdocSize : doc.size = 10)
    (hd1 : doc[1]? = some 0x22) (hd2 : doc[2]? = some 0x61)
    (hd3 : doc[3]? = some 0x22)
    (hbody : parserBodyBytes s 2 3 = [0x61])
    (hframes : s.snk.base.frames = [{ isObject := true, start := 0, failed := false }])
    (hstack : s.snk.base.refs.stack = [])
    (hcap : s.snk.base.stackCap = fusedInlineNodes)
    (hcacheEn : s.snk.base.cacheEnabled = true)
    (hkeyNone : s.snk.base.keyCache = none)
    (hkc : s.keyCache = recordKeyCacheMiss initialKeyCache) :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        s true = .ok t := by
  let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
  have hshape : s.n = s.doc.size := by rw [hsn, hsdoc, hdocSize]
  have hb2 : parserDocByte s 2 = 0x61 := by
    unfold parserDocByte
    rw [hsdoc, hd2]
    rfl
  have hb3 : parserDocByte s 3 = 0x22 := by
    unfold parserDocByte
    rw [hsdoc, hd3]
    rfl
  have hblockStep : parserBlockScan eff 1 (s.n + 1) s 2 false false =
      parserTailScan eff 1 (s.n + 1) s 2 false false := by
    unfold parserBlockScan
    dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (2 + 32 ≤ 10))]
  have htail1 : parserTailScan eff 1 (s.n + 1) s 2 false false =
      parserTailScan eff 1 10 s 3 false false := by
    conv => lhs; unfold parserTailScan; dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (2 ≥ 10))]
    rw [show parserDocByte s 2 = 0x61 from hb2]
    rw [if_neg (by decide : (0x61 : UInt8) ≠ 0x22)]
    rw [if_neg (by decide : (0x61 : UInt8) ≠ 0x5C)]
    have hsp : decide ((0x61 : UInt8) < 0x20) = false := by decide
    have hhi : decide (0x80 ≤ (0x61 : UInt8).toNat) = false := by decide
    simp only [hsp, hhi, Bool.false_or]
  have htail2 : parserTailScan eff 1 10 s 3 false false =
      .done s 3 false false := by
    unfold parserTailScan
    dsimp only
    rw [hsn]
    rw [if_neg (by decide : ¬ (3 ≥ 10))]
    rw [show parserDocByte s 3 = 0x22 from hb3]
    rw [if_pos rfl]
  have hscan : parserStringScanSource eff s 1 =
      .done s 3 false false := by
    unfold parserStringScanSource
    change parserBlockScan eff 1 (s.n + 1) s 2 false false =
      .done s 3 false false
    rw [hblockStep, htail1, htail2]
  have hsource_plain : parseStringSource eff s true =
      parseStringPlainSource eff s true false 3 2 1 [0x61] := by
    unfold parseStringSource
    dsimp only
    rw [hsi, hscan]
    simp only [Bool.not_false, if_true, Nat.reduceAdd, Nat.reduceSub]
    rw [hbody]
    rfl
  have hcacheable :
      (if true then
        decide (1 ≤ keyCacheMaxKey) && parserCacheUsable s else false) = true := by
    simp only [if_true]
    unfold parserCacheUsable FusedCacheUsableDenote
    rw [hcacheEn, hkeyNone]
    decide
  have hfind : FusedFindKeyDenotes s.snk.base [0x61] 1 =
      (none, s.snk.base) := by
    unfold FusedFindKeyDenotes
    rw [hkeyNone]
    split <;> rfl
  have hgate : (true && !false && decide (1 ≤ keyCacheMaxLen)) = true := by
    decide
  let s2 : ParserState :=
    { s with keyCache := recordKeyCacheMiss (recordKeyCacheMiss initialKeyCache) }
  have hlookup : (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheLookup
      s [0x61] 1 = (none, s2) := by
    unfold sourceStringEffects keyCacheLookupInv
    dsimp only
    rw [hkc, keyCacheLookup_miss_a]
  have hplain : parseStringPlainSource eff s true false 3 2 1 [0x61] =
      parseStringPlainConstruct eff s2 true true false 3 2 1 [0x61] := by
    unfold parseStringPlainSource
    dsimp only
    rw [if_pos hcacheable]
    rw [hfind]
    dsimp only
    unfold parseStringPlainAfterFind
    dsimp only
    rw [if_pos hgate]
    rw [hlookup]
    dsimp only
    rw [hcacheable]
  rw [hsource_plain, hplain]
  have hs2frames : s2.snk.base.frames = [{ isObject := true, start := 0, failed := false }] := hframes
  have hs2stack : s2.snk.base.refs.stack = [] := hstack
  have hs2cap : s2.snk.base.stackCap = fusedInlineNodes := hcap
  -- split on the concrete ascii constructor
  have hnew'' : ∃ r, (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      s2 [0x61] = r := ⟨_, rfl⟩
  rcases hnew'' with ⟨r, hr⟩
  cases r with
  | error f =>
      have hstatus :
          (sinkPushBuiltCall m1Alloc dictEnv s2 (.error f)).2 = .ok () := by
        unfold sinkPushBuiltCall FusedPushBuiltDenotes
        dsimp only
        have hfr : s2.snk.base.frames ≠ [] := by
          rw [hs2frames]; decide
        have hlt : s2.snk.base.refs.stack.length < s2.snk.base.stackCap := by
          rw [hs2stack, hs2cap]; decide
        unfold FusedPushDenotes
        dsimp only
        have hfrN : (FusedNoteState s2.snk.base f).frames =
            s2.snk.base.frames := by
          unfold FusedNoteState
          split <;> rfl
        have hltN : (FusedNoteState s2.snk.base f).refs.stack.length <
            (FusedNoteState s2.snk.base f).stackCap := by
          unfold FusedNoteState
          split <;> simpa using hlt
        rw [if_neg (by rw [hfrN]; exact hfr)]
        rw [if_pos hltN]
      let tErr : ParserState :=
        { (sinkPushBuiltCall m1Alloc dictEnv s2 (.error f)).1 with i := 4 }
      refine ⟨tErr, ?_⟩
      unfold parseStringPlainConstruct
      dsimp only
      rw [if_neg (by decide : ¬ false = true)]
      rw [hr]
      dsimp only
      rw [show (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
          s2 (.error f) = sinkPushBuiltCall m1Alloc dictEnv s2 (.error f) from rfl]
      rw [hstatus]
  | ok p =>
      have hp : ParserNewAsciiStringOk sampleSingletons dictEnv s2 p.1 [0x61] p.2 :=
        chooseEffectCall_ok_spec
          (P := fun s' o =>
            ParserNewAsciiStringOk sampleSingletons dictEnv s2 s' [0x61] o)
          (s := s2) (s' := p.1) (o := p.2) hr
      obtain ⟨r', out, st, hsucc, hr', hkind, hlen, hcps, hbound, hcell,
        hms, hwrite, hinvS', hi', href', hsaw', hkey', hco', hframes',
        hrecv⟩ := hp
      rcases hrecv with ⟨hsp, hcp, hce, hscr, hoh, hcapP, hcenP, hrootP,
        hstackP, hcacheP, hpendP, hkeyP⟩
      have hpfr : p.1.snk.base.frames ≠ [] := by
        rw [hframes', hs2frames]; decide
      have hpstk : p.1.snk.base.refs.stack.length = 0 := by
        rw [hstackP, hs2stack]; rfl
      have hpcap : p.1.snk.base.stackCap = fusedInlineNodes := by
        rw [hcapP, hs2cap]
      have hstatus :
          (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).2 = .ok () := by
        unfold sinkPushBuiltCall FusedPushBuiltDenotes
        dsimp only
        have hlt : p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
          rw [hpstk, hpcap]; decide
        unfold FusedPushDenotes
        dsimp only
        rw [if_neg hpfr, if_pos hlt]
      let sPush := (sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2)).1
      let sRemember :=
        (sourceStringEffects sampleSingletons m1Alloc dictEnv).rememberKey
          sPush [0x61] 1 p.2
      let sStore :=
        (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheStore
          sRemember [0x61] 1 p.2
      refine ⟨{ sStore with i := 4 }, ?_⟩
      unfold parseStringPlainConstruct
      dsimp only
      rw [if_neg (by decide : ¬ false = true)]
      rw [hr]
      dsimp only
      rw [show (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
          p.1 (.ok p.2) = sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) from rfl]
      rw [hstatus]
      dsimp only
      simp only [if_true, decide_true, Bool.true_and, Bool.and_true]
      rfl

private theorem parserRunSourceInv_error_of_valueHere_error
    {H : ParserInvOps sampleSingletons} {s s3 s4 : ParserState}
    {e : ScanError}
    (hinit : parserRunInitInv s = s3)
    (hval : parseValueHereSourceInv H 0 s3 = .error s4 e) :
    parserRunSourceInv H s = .error s4 e := by
  unfold parserRunSourceInv
  change ((match parseValueHereSourceInv H 0 (parserRunInitInv s) with
    | .error s5 e5 => .error s5 e5
    | .outOfFuel s5 => .outOfFuel s5
    | .ok s5 =>
        let s6 := parserSkipWs s5
        if s6.i < s6.n then
          returnErrorOutcome
            (parserFailSource s6 sinkReasonTrailingData s6.i)
        else .ok s6 : ScanOutcome ParserState)) = .error s4 e
  rw [hinit, hval]

private theorem parserValueHereAuxInv_object_step
    {H : ParserInvOps sampleSingletons} {f depth : Nat} {s : ParserState}
    {out : ScanOutcome ParserState}
    (hi : s.i < s.n) (hb : s.doc[s.i]? = some 0x7B)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D))
    (hdepth : ¬ depth ≥ sinkMaxDepth)
    (hobj : parseObjectAuxInv H f depth s = out) :
    parseValueHereAuxInv H (f + 1) depth s = out := by
  unfold parseValueHereAuxInv
  dsimp only
  rw [if_neg (by omega)]
  rw [hb]
  dsimp only
  rw [if_pos rfl]
  rw [if_neg hdepth, if_neg hnotempty]
  exact hobj

private theorem parseObjectAuxInv_step
    {H : ParserInvOps sampleSingletons} {f depth : Nat}
    {s s1 s2 : ParserState}
    (hopen : openState s = s1)
    (hnotempty : ¬ (s1.i ≥ s1.n))
    (hnotclose : s1.doc[s1.i]? ≠ some 0x7D)
    (hquote : s1.doc[s1.i]? = some 0x22)
    (hbegin : sinkBeginCall true s1 = (s2, .ok ())) :
    parseObjectAuxInv H (f + 1) depth s = parseObjectLoopInv H f depth s2 := by
  unfold parseObjectAuxInv
  dsimp only
  rw [hopen]
  rw [if_neg hnotempty]
  rw [if_neg hnotclose]
  rw [if_pos hquote]
  simp only [tryFailCall]
  rw [hbegin]

/-- Concrete run refusal on `{"a" true}` with expected-colon reason. -/
theorem witness_c18_run_refuse_expected_colon :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal
      [0x7B, 0x22, 0x61, 0x22, 0x20, 0x74, 0x72, 0x75, 0x65, 0x7D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ t : ParserState,
      parserRunSourceInv H s0 = .error t .refused ∧
      t.refusal.reason = sinkReasonExpectedColon ∧
      ParserInv sampleSingletons t := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal
    [0x7B, 0x22, 0x61, 0x22, 0x20, 0x74, 0x72, 0x75, 0x65, 0x7D]
  let s0 := witnessState doc 0 witnessRootSink
  let s3 := parserRunInitInv s0
  have hinv0 : ParserInv sampleSingletons s0 :=
    witnessRootSink_parserInv doc 0 (Nat.zero_le _)
  have hle : doc.size ≤ keyCacheDocLimit := by decide
  have hnw : Zjson.ParserProof.Core.isWsSpace
      ((doc[0]?).getD 0).toNat = false := by decide
  have hs3eq : s3 = { s0 with cacheOn := true, keyCache := initialKeyCache } :=
    parserRunInitInv_witnessState_eq doc hle hnw
  have hinv3 : ParserInv sampleSingletons s3 :=
    (parserRunInitInv_parserInv (S := sampleSingletons) hinv0).1
  let sH : ParserState := { s0 with cacheOn := true }
  have hs3H : s3 = sH := by
    rw [hs3eq]
    simp [sH, s0, witnessState]
  have hinvH : ParserInv sampleSingletons sH := by
    simpa [hs3H] using hinv3
  have hsHdoc : sH.doc = doc := rfl
  have hdocSize : doc.size = 10 := by
    simp [doc, ByteString.size_literal]
  have hsHn : sH.n = 10 := by
    simp [sH, s0, doc, witnessState, ByteString.size_literal]
  have hsHi : sH.i = 0 := rfl
  have hsHsnk : sH.snk = witnessRootSink := by
    simp [sH, s0, witnessState]
  have hsHmem : sH.mem = Mem.empty := by
    simp [sH, s0, witnessState]
  have hsHkc : sH.keyCache = initialKeyCache := rfl
  let s_open : ParserState := { sH with i := 1 }
  have hsopen_i : s_open.i = 1 := rfl
  have hsopen_doc : s_open.doc = doc := hsHdoc
  have hsopen_n : s_open.n = 10 := hsHn
  have hopen : openState sH = s_open := by
    have hshape : sH.n = sH.doc.size := by rw [hsHn, hsHdoc, hdocSize]
    have hpos : sH.i + 1 < sH.n := by rw [hsHi, hsHn]; omega
    have hnw1 : Zjson.ParserProof.Core.isWsSpace
        ((sH.doc[sH.i + 1]?).getD 0).toNat = false := by
      rw [hsHdoc, hsHi]; decide
    rw [openState_nonws_of_sample hshape hpos hnw1]
    rfl
  have hinv_open : ParserInv sampleSingletons s_open := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := sH) (i := 1)
      hinvH (by rw [hsHn]; omega)
    simpa [s_open] using h
  let s_loop : ParserState := { s_open with snk := witnessObjectSink }
  have hbegin : sinkBeginCall true s_open = (s_loop, .ok ()) := by
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : s_open.snk.base.frames.length ≠ maxFrames := by
      simp [s_open, sH, s0, witnessState, witnessRootSink, witnessSink, maxFrames]
    rw [if_neg hlen]
    dsimp only
    simp [s_loop, witnessObjectSink, s_open, sH, s0, witnessState,
      witnessRootSink, witnessSink]
  have hinv_loop : ParserInv sampleSingletons s_loop := by
    have h := (sinkBeginCallInv (S := sampleSingletons) hinv_open true).1
    rw [hbegin] at h
    exact h
  have hsloop_doc : s_loop.doc = doc := hsHdoc
  have hsloop_n : s_loop.n = 10 := hsHn
  have hsloop_i : s_loop.i = 1 := rfl
  have hsloop_kc : s_loop.keyCache = initialKeyCache := hsHkc
  have hsloop_frames : s_loop.snk.base.frames =
      [{ isObject := true, start := 0, failed := false }] := rfl
  have hsloop_stack : s_loop.snk.base.refs.stack = [] := rfl
  have hsloop_cap : s_loop.snk.base.stackCap = fusedInlineNodes := rfl
  have hsloop_cacheEn : s_loop.snk.base.cacheEnabled = true := rfl
  have hsloop_keyNone : s_loop.snk.base.keyCache = none := rfl
  have hsloop_snk : s_loop.snk = witnessObjectSink := rfl
  have hsloop_ref : s_loop.refusal = s0.refusal := by
    simp [s_loop, s_open, sH, s0, witnessState, witnessObjectSink, witnessSink]
  have hsloop_root : s_loop.snk.base.refs.root = none := rfl
  have hsloop_pending : s_loop.snk.base.pending = none := rfl
  -- key cache miss on initial cache
  have hlk0 : keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := keyCacheLookup_initial_a
  let s_lookup : ParserState :=
    { s_loop with keyCache := recordKeyCacheMiss initialKeyCache }
  have hsl_doc : s_lookup.doc = doc := hsloop_doc
  have hsl_n : s_lookup.n = 10 := hsloop_n
  have hsl_i : s_lookup.i = 1 := hsloop_i
  have hsl_kc : s_lookup.keyCache = recordKeyCacheMiss initialKeyCache := rfl
  have hsl_frames : s_lookup.snk.base.frames =
      [{ isObject := true, start := 0, failed := false }] := hsloop_frames
  have hsl_stack : s_lookup.snk.base.refs.stack = [] := hsloop_stack
  have hsl_cap : s_lookup.snk.base.stackCap = fusedInlineNodes := hsloop_cap
  have hsl_cacheEn : s_lookup.snk.base.cacheEnabled = true := hsloop_cacheEn
  have hsl_keyNone : s_lookup.snk.base.keyCache = none := hsloop_keyNone
  have hlk1 : keyCacheLookupInv s_loop [0x61] 1 = (none, s_lookup) := by
    unfold keyCacheLookupInv
    dsimp only
    rw [hsloop_kc]
    rw [keyCacheLookup_initial_a]
  have hinv_slookup : ParserInv sampleSingletons s_lookup := by
    have hc := keyCacheLookupInv_contract (S := sampleSingletons)
      (s := s_loop) (bytes := [0x61]) (len := 1) hinv_loop (by decide)
    rw [hlk1] at hc
    exact hc.1
  have hs_lookup_docBytes :
      doc[1]? = some 0x22 ∧ doc[2]? = some 0x61 ∧ doc[3]? = some 0x22 := by
    dsimp only [doc]
    decide
  rcases hs_lookup_docBytes with ⟨hd1, hd2, hd3⟩
  have hbodyLookup : parserBodyBytes s_lookup 2 3 = [0x61] := by
    unfold parserBodyBytes
    rw [hsl_doc, ByteString.toList_eq_data_toList,
      ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.data_toList_literal]
    rfl
  obtain ⟨t_key, hsource_key⟩ :=
    parseStringSource_key_a_ok (doc := doc) (s := s_lookup)
      hsl_doc hsl_n hsl_i hdocSize hd1 hd2 hd3 hbodyLookup
      hsl_frames hsl_stack hsl_cap hsl_cacheEn hsl_keyNone hsl_kc
  have heff := parseStringEffects_realization (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  have hcacheContent : ParserKeyCacheContent s_lookup :=
    parserKeyCacheContent_miss hsl_kc hsl_keyNone
  have hcacheHit : ParserCacheStringHitAgreement sampleSingletons
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s_lookup :=
    sourceStringEffects_cacheLookup_hit_agreement (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) hinv_slookup hcacheContent
  have hspecKey := parseStringSource_denotation (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions) heff hinv_slookup true
    hcacheContent hcacheHit (.ok t_key) hsource_key
  have hdenKey := hspecKey.2
  have hmodel : ModelFused.stringAt doc 1 =
      .done ⟨.string [0x61], 4, by omega⟩ := by decide +kernel
  have hmodel' : ModelFused.stringAt s_lookup.doc s_lookup.i =
      .done ⟨.string [0x61], 4, by omega⟩ := by
    change ModelFused.stringAt doc 1 = .done ⟨.string [0x61], 4, by omega⟩
    exact hmodel
  rw [hmodel'] at hdenKey
  simp only [ParseStringOutcomeDenotes] at hdenKey
  rcases hdenKey with ⟨hcsK, htiK, hsawK, hdocK, hnK, hrefK, hcoK, hkcK,
    hinvK, slotK, hrootK, hvalK⟩
  have hti4 : t_key.i = 4 := by simpa using htiK
  have hdocT : t_key.doc = doc := hdocK.trans hsl_doc
  have hnT : t_key.n = 10 := hnK.trans hsl_n
  -- key cache lookup condition in parseObjectKeyInv
  have hcondKey : s_loop.keyCache.enabled = true ∧ s_loop.i + 2 < s_loop.n ∧
      s_loop.doc[s_loop.i]? = some 0x22 ∧
      s_loop.doc[s_loop.i + 2]? = some 0x22 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsloop_kc]; rfl
    · rw [hsloop_i, hsloop_n]; omega
    · rw [hsloop_i, hsloop_doc]; decide
    · rw [hsloop_i, hsloop_doc]; decide
  have hkcByte : s_loop.doc[s_loop.i + 1]? = some 0x61 := by
    rw [hsloop_i, hsloop_doc]; decide
  have hkeyeq : parseObjectKeyInv H s_loop = .ok t_key := by
    unfold parseObjectKeyInv
    dsimp only
    rw [if_pos hcondKey]
    rw [hkcByte]
    dsimp only
    rw [if_pos (by decide : 0x20 ≤ (0x61 : UInt8).toNat ∧
      (0x61 : UInt8).toNat < 0x80 ∧ (0x61 : UInt8) ≠ 0x22 ∧
      (0x61 : UInt8) ≠ 0x5C)]
    rw [show keyCacheLookup s_loop.keyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) by
        rw [hsloop_kc]; exact hlk0]
    rw [show { s_loop with keyCache := recordKeyCacheMiss initialKeyCache } =
      s_lookup from rfl]
    simpa [H, sourceFullInvOps, sourceFullOps, parseStringSourceAdapter]
      using hsource_key
  -- skip whitespace and fail on expected colon
  have hskip : parserSkipWs t_key = { t_key with i := 5 } := by
    unfold parserSkipWs
    rw [if_pos (by rw [hti4]; omega)]
    have hws : wsScanFrom t_key.doc t_key.i = 5 := by
      rw [hdocT, hti4]
      decide
    rw [hws]
  let t_ws : ParserState := { t_key with i := 5 }
  have htw_i : t_ws.i = 5 := rfl
  have htw_doc : t_ws.doc = doc := hdocT
  have htw_n : t_ws.n = 10 := hnT
  have htw_ref : t_ws.refusal = t_key.refusal := rfl
  have hcolon : parseObjectColon t_key =
      .error { t_ws with refusal :=
        { reason := sinkReasonExpectedColon, offset := 5, depth := false } }
        .refused := by
    unfold parseObjectColon
    dsimp only
    rw [hti4, hdocT, hnT]
    have hnotcolon1 : ¬ (4 < (10 : Nat) ∧ doc[4]? = some 0x3A) := by decide
    rw [if_neg hnotcolon1]
    rw [show parserSkipWs t_key = t_ws from hskip]
    rw [htw_i, htw_n, htw_doc]
    have hnotcolon2 : ¬ (5 < (10 : Nat) ∧ doc[5]? = some 0x3A) := by decide
    rw [if_neg hnotcolon2]
    unfold returnErrorOutcome parserFailSource
    dsimp only
    rw [htw_i, htw_doc, htw_n]
  let t_err : ParserState :=
    { t_ws with refusal :=
      { reason := sinkReasonExpectedColon, offset := 5, depth := false } }
  have hcolon' : parseObjectColon t_key = .error t_err .refused := hcolon
  have hloopObj : parseObjectLoopInv H 21 0 s_loop =
      .error t_err .refused := by
    unfold parseObjectLoopInv
    dsimp only
    rw [hkeyeq]
    dsimp only
    rw [hcolon']
  have hobjAux : parseObjectAuxInv H 22 0 s3 =
      .error t_err .refused := by
    have hstep := parseObjectAuxInv_step (H := H) (f := 21) (depth := 0)
      (s := s3) (s1 := s_open) (s2 := s_loop)
      (by rw [hs3H]; exact hopen)
      (by rw [hsopen_i, hsopen_n]; omega)
      (by rw [hsopen_i, hsopen_doc]; decide)
      (by rw [hsopen_i, hsopen_doc]; decide)
      hbegin
    rw [hstep]
    exact hloopObj
  have hvalueHere : parseValueHereSourceInv H 0 s3 =
      .error t_err .refused := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 22 + 1 by
      rw [hs3H]; simp [hsHn, hsHi]]
    refine parserValueHereAuxInv_object_step (H := H) (f := 22) (depth := 0)
      (s := s3) (out := .error t_err .refused) ?_ ?_ ?_ ?_ ?_
    · rw [hs3H]; show 0 < 10; omega
    · rw [hs3H, hsHdoc, hsHi]; decide
    · rw [hs3H]; intro h
      rw [hsHdoc, hsHi, hsHn] at h
      exact absurd h (by decide)
    · decide
    · simpa [hs3H] using hobjAux
  have hrun : parserRunSourceInv H s0 = .error t_err .refused := by
    refine parserRunSourceInv_error_of_valueHere_error
      (H := H) (s := s0) (s3 := s3) (s4 := t_err)
      (e := ScanError.refused) ?_ ?_
    · rfl
    · exact hvalueHere
  have hinvErr : ParserInv sampleSingletons t_err := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    rw [hrun] at h
    simpa only [ScanOutcome.state] using h
  refine ⟨t_err, hrun, ?_, hinvErr⟩
  rfl

end Zjson.ParserProof.FusedRefinement
