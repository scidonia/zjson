/-
Concrete `Parser.run` trace witness for the C18 object document `{"a":true}`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase
import Zjson.ParserProof.FusedRefinement.SourceWalls.DictContentDenotation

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

/-! ## Generic cell, ownership and key-cache helpers -/

private theorem ParserValueDenotes.cell_of_pending_none {S : Singletons}
    {m : Mem} {st : FusedDomState} {slot : Option ObjId}
    {v : LeanLLVM.JSON.Value}
    (h : ParserValueDenotes S m st slot v)
    (hpend : st.base.pending = none) :
    ∃ o py, slot = some o ∧ CellIs st.base.refs.inv o py := by
  cases h with
  | null hp => exact absurd hpend hp.pending_ne_none
  | nullObject o _ hcell => exact ⟨o, .none, rfl, hcell⟩
  | string o ps cs hcell _ => exact ⟨o, .str ps, rfl, hcell⟩
  | number o lex py hcell _ => exact ⟨o, py, rfl, hcell⟩
  | bool o b _ hcell => exact ⟨o, .bool b, rfl, hcell⟩
  | array o ids vs hcell _ => exact ⟨o, .list ids, rfl, hcell⟩
  | object o entries ms hcell _ => exact ⟨o, .dict entries, rfl, hcell⟩

private theorem mem_heap_objects_of_cell {inv : Invocation} {o : ObjId}
    {py : PyObject} (h : CellIs inv o py) : o ∈ inv.heap.objects := by
  rcases h with ⟨c, hl, -⟩
  exact List.mem_map_of_mem (f := fun p : ObjId × HeapObject => p.1)
    (Heap.mem_of_lookup hl)

private theorem mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · rw [List.occurs_eq_zero_of_not_mem hm] at h
    omega

private theorem mem_owned_of_stack_mem {S : Singletons} {st : ParserState}
    (hinv : ParserInv S st) {o : ObjId}
    (h : some o ∈ st.snk.base.refs.stack) :
    o ∈ st.snk.base.refs.inv.owned := by
  have hbound : st.snk.base.refs.OwnedBound := hinv.dom.valid.1.2
  have hoccpos : 0 < st.snk.base.refs.stackIds.occurs o := by
    apply List.occurs_pos_of_mem
    unfold FusedRefs.stackIds
    exact List.mem_filterMap.mpr ⟨some o, h, rfl⟩
  have hle := hbound o
  apply mem_of_occurs_pos
  omega

private theorem retainCachedModel_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  split
  · rfl
  · split <;> rfl

private theorem releaseOne_err (s : Invocation) (o : ObjId) :
    (s.releaseOne o).err = s.err := by
  unfold Invocation.releaseOne
  rfl

private theorem keyCacheStore_err_eq (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (keyCacheStore kc inv bytes len obj).2.err = inv.err := by
  unfold keyCacheStore keyCacheStoreTable
  repeat (first | split | rfl |
    simp [retainCachedModel_err, releaseOne_err])

private theorem retainCachedModel_cell_of_ne {s : Invocation} {o x : ObjId}
    {k : PyObject} (hcell : CellIs s x k) (hne : x ≠ o) :
    CellIs (s.retainCachedModel o) x k := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => simpa [hl] using hcell
  | some e =>
      by_cases himm : e.immortal = true
      · unfold CellIs at hcell ⊢
        simpa [hl, himm] using hcell
      · simp only [hl, himm, if_false]
        change CellIs (s.acquire o) x k
        rcases hcell with ⟨c, hxc, hobj⟩
        refine ⟨c, ?_, hobj⟩
        show (s.acquire o).heap.lookup x = some c
        unfold Invocation.acquire
        dsimp only
        rw [Heap.lookup_incRef_map, hxc]
        simp [hne]

private theorem FusedKeyCacheDenotes_frame_all {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st', m')) :
    st'.frames = st.frames ∧
      st'.refs.stack = st.refs.stack ∧
      st'.refs.root = st.refs.root ∧
      st'.pending = st.pending ∧
      st'.stackCap = st.stackCap ∧
      st'.refs.inv.err = st.refs.inv.err := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some k =>
      simp only [hk] at h
      injection h with htri
      injection htri with hkc hrest
      injection hrest with hst hm
      rw [← hst]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | fail mf => simp [hs] at h
      | ok p len m1 =>
          cases p with
          | none => simp [hs] at h
          | some ptr =>
              cases len with
              | zero => simp [hs] at h
              | succ n =>
                  cases n with
                  | zero =>
                      simp only [hs] at h
                      injection h with htri
                      injection htri with hkc hrest
                      injection hrest with hst hm
                      rw [← hst]
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                        simp [FusedSetKeyCache]
                  | succ n' => simp [hs] at h

private theorem FusedRememberKeyDenotes_frame_all {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (h : FusedRememberKeyDenotes A m st elemSize bytes len obj = (st', m')) :
    st'.frames = st.frames ∧
      st'.refs.stack = st.refs.stack ∧
      st'.refs.root = st.refs.root ∧
      st'.pending = st.pending ∧
      st'.stackCap = st.stackCap ∧
      st'.refs.inv.err = st.refs.inv.err := by
  unfold FusedRememberKeyDenotes at h
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hgate] at h
    cases hkc : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hkc] at h
        cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
        obtain ⟨kc, st1, m1⟩ := p
        simp only [hkc] at h
        have hfr := FusedKeyCacheDenotes_frame_all hkc
        by_cases hskip : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hskip] at h
          cases h
          exact hfr
        · rw [if_neg hskip] at h
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind] at h
              cases h
              exact hfr
          | some slot =>
              simp only [hfind] at h
              try dsimp only at h
              cases h
              rcases hfr with ⟨hf, hs, hr, hp, hc, he⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp [fusedRememberInsertState, FusedSetKeyCache, hf]
              · simp [fusedRememberInsertState, FusedSetKeyCache, hs]
              · simp [fusedRememberInsertState, FusedSetKeyCache, hr]
              · simp [fusedRememberInsertState, FusedSetKeyCache, hp]
              · simp [fusedRememberInsertState, FusedSetKeyCache, hc]
              · simp [fusedRememberInsertState, FusedSetKeyCache, he,
                  retainCachedModel_err]

private theorem parserRememberKeyInv_base_fields (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    let t := parserRememberKeyInv A s bytes len obj
    t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧
    t.sawHigh = s.sawHigh ∧ t.refusal = s.refusal ∧
    t.cacheOn = s.cacheOn ∧ t.snk.stackPtr = s.snk.stackPtr ∧
    t.snk.cacheElemSize = s.snk.cacheElemSize ∧
    t.snk.base.frames = s.snk.base.frames ∧
    t.snk.base.refs.stack = s.snk.base.refs.stack ∧
    t.snk.base.refs.root = s.snk.base.refs.root ∧
    t.snk.base.pending = s.snk.base.pending ∧
    t.snk.base.stackCap = s.snk.base.stackCap ∧
    t.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
  have hfields := FusedRememberKeyDenotes_frame_all
    (A := A) (m := s.mem) (st := s.snk.base)
    (st' := (FusedRememberKeyDenotes A s.mem s.snk.base
      s.snk.cacheElemSize bytes len obj).1)
    (m' := (FusedRememberKeyDenotes A s.mem s.snk.base
      s.snk.cacheElemSize bytes len obj).2)
    (elemSize := s.snk.cacheElemSize) (bytes := bytes) (len := len)
    (obj := obj) rfl
  unfold parserRememberKeyInv
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfields.1
  · exact hfields.2.1
  · exact hfields.2.2.1
  · exact hfields.2.2.2.1
  · exact hfields.2.2.2.2.1
  · exact hfields.2.2.2.2.2

private theorem sourceStringEffects_cacheStore_fields (S : Singletons)
    (A : AllocOp) (E : Env) (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) :
    let t := (sourceStringEffects S A E).cacheStore s bytes len obj
    t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.sawHigh = s.sawHigh ∧
    t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
    t.snk.stackPtr = s.snk.stackPtr ∧
    t.snk.base.frames = s.snk.base.frames ∧
    t.snk.base.refs.stack = s.snk.base.refs.stack ∧
    t.snk.base.refs.root = s.snk.base.refs.root ∧
    t.snk.base.pending = s.snk.base.pending ∧
    t.snk.base.stackCap = s.snk.base.stackCap := by
  unfold sourceStringEffects
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sourceStringEffects_cacheStore_err {S : Singletons}
    (A : AllocOp) (E : Env) (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) :
    ((sourceStringEffects S A E).cacheStore s bytes len obj).snk.base.refs.inv.err =
      s.snk.base.refs.inv.err := by
  unfold sourceStringEffects
  dsimp only
  exact keyCacheStore_err_eq s.keyCache s.snk.base.refs.inv bytes len obj

private theorem FusedPushCachedDenotes_simple_stack {A : AllocOp} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap)
    (hptr : st.stackPtr = none) :
    FusedPushCachedDenotes A m st o =
      .ok (retainPushStackState st o) m := by
  unfold FusedPushCachedDenotes
  rw [if_neg hfr, if_pos hlt]
  simp [retainPushStackState, writeStackSlotMem, hptr]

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

/-- Source `parseString` of the short key `"a"` on the cache-miss path, with
the full post-state receiver shape and key identity exposed. -/
private theorem parseStringSource_key_a_state
    {doc : Bytes} {s : ParserState}
    (hsdoc : s.doc = doc) (hsn : s.n = 10) (hsi : s.i = 1)
    (hdocSize : doc.size = 10)
    (hd1 : doc[1]? = some 0x22) (hd2 : doc[2]? = some 0x61)
    (hd3 : doc[3]? = some 0x22)
    (hbody : parserBodyBytes s 2 3 = [0x61])
    (hframes : s.snk.base.frames = [c18ObjectFrame])
    (hstack : s.snk.base.refs.stack = [])
    (hroot : s.snk.base.refs.root = none)
    (hpend : s.snk.base.pending = none)
    (hcap : s.snk.base.stackCap = fusedInlineNodes)
    (hstackPtr : s.snk.stackPtr = none)
    (hcacheEn : s.snk.base.cacheEnabled = true)
    (hkeyNone : s.snk.base.keyCache = none)
    (hkc : s.keyCache = recordKeyCacheMiss initialKeyCache)
    (hinv : ParserInv sampleSingletons s)
    (hsimple : C18SimpleState s) :
    ∃ (t : ParserState) (k : ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        s true = .ok t ∧
      t.i = 4 ∧ t.doc = doc ∧ t.n = 10 ∧
      t.snk.base.refs.stack = [some k] ∧
      t.snk.base.frames = s.snk.base.frames ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.pending = s.snk.base.pending ∧
      t.snk.base.stackCap = s.snk.base.stackCap ∧
      t.snk.stackPtr = s.snk.stackPtr ∧
      t.snk.base.refs.inv.err = s.snk.base.refs.inv.err ∧
      k ∉ s.snk.base.refs.inv.heap.objects := by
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
  have hlookupKey : keyCacheLookupInv s [0x61] 1 = (none, s2) := by
    unfold keyCacheLookupInv
    dsimp only
    rw [hkc, keyCacheLookup_miss_a]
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
  have hlookContract := keyCacheLookupInv_contract (S := sampleSingletons)
    (s := s) (bytes := [0x61]) (len := 1) hinv (by decide)
  dsimp only at hlookContract
  rw [hlookupKey] at hlookContract
  have hinv_s2 : ParserInv sampleSingletons s2 := hlookContract.1
  have hsimple_s2 : C18SimpleState s2 := by
    refine ⟨hsimple.1, hsimple.2⟩
  obtain ⟨sW, oW, hOkW⟩ :=
    parserNewAsciiStringOk_exists_simple (s := s2) hinv_s2 hsimple_s2
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewAsciiStringOk sampleSingletons dictEnv s2 s' [0x61] o :=
    ⟨sW, oW, hOkW⟩
  let p : ParserState × ObjId :=
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hp : ParserNewAsciiStringOk sampleSingletons dictEnv s2 p.1 [0x61] p.2 := by
    dsimp only [p]
    exact Classical.choose_spec (Classical.choose_spec hex)
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      s2 [0x61] = .ok (p.1, p.2) := by
    unfold sourceStringEffects
    dsimp only
    change chooseEffectCall
      (fun s' o => ParserNewAsciiStringOk sampleSingletons dictEnv s2 s' [0x61] o)
      s2 = .ok (p.1, p.2)
    unfold chooseEffectCall
    rw [dif_pos hex]
  obtain ⟨r', out, st, hsucc, hr', hkind, hlen, hcps, hbound, hcell,
    hms, hwrite, hinvS', hi', href', hsaw', hkey', hco', hframes',
    hrecv⟩ := hp
  rcases hrecv with ⟨hsp, hcp, hce, hscr, hoh, hcapP, hcenP, hrootP,
    hstackP, hcacheP, hpendP, hkeyP⟩
  rcases hwrite with ⟨cellW, hmemNone, hmemEq, hmemWF, hotherMem, hdocW,
    hnW, hstorageW, hcontentW⟩
  have hp_fresh : p.2 ∉ s.snk.base.refs.inv.heap.objects := by
    simpa [s2] using hsucc.freshHeap
  have hp_doc : p.1.doc = doc := by
    have h1 : p.1.doc = s2.doc := hdocW
    have h2 : s2.doc = doc := by
      simp [s2, hsdoc]
    exact h1.trans h2
  have hp_n : p.1.n = 10 := by
    have h1 : p.1.n = s2.n := hnW
    have h2 : s2.n = 10 := by
      simp [s2, hsn]
    exact h1.trans h2
  have hp_frames : p.1.snk.base.frames = s.snk.base.frames := by
    have h1 : p.1.snk.base.frames = s2.snk.base.frames := hframes'
    simpa [s2] using h1
  have hp_frames_ne : p.1.snk.base.frames ≠ [] := by
    rw [hp_frames, hframes]
    decide
  have hp_stack : p.1.snk.base.refs.stack = s.snk.base.refs.stack := by
    have h1 : p.1.snk.base.refs.stack = s2.snk.base.refs.stack := hstackP
    simpa [s2] using h1
  have hp_stack_len : p.1.snk.base.refs.stack.length = 0 := by
    rw [hp_stack, hstack]
    rfl
  have hp_root : p.1.snk.base.refs.root = s.snk.base.refs.root := by
    have h1 : p.1.snk.base.refs.root = s2.snk.base.refs.root := hrootP
    simpa [s2] using h1
  have hp_pending : p.1.snk.base.pending = s.snk.base.pending := by
    have h1 : p.1.snk.base.pending = s2.snk.base.pending := hpendP
    simpa [s2] using h1
  have hp_cap : p.1.snk.base.stackCap = fusedInlineNodes := by
    have h1 : p.1.snk.base.stackCap = s2.snk.base.stackCap := hcapP
    have h2 : s2.snk.base.stackCap = fusedInlineNodes := hcap
    exact h1.trans h2
  have hp_stackPtr : p.1.snk.stackPtr = none := by
    have h1 : p.1.snk.stackPtr = s2.snk.stackPtr := hsp
    have h2 : s2.snk.stackPtr = none := hstackPtr
    exact h1.trans h2
  have hp_inv_err : p.1.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    have h1 : p.1.snk.base.refs.inv.err = s2.snk.base.refs.inv.err := by
      rw [hsucc.state]
      unfold Invocation.alloc
      rfl
    simpa [s2] using h1
  have hltP : p.1.snk.base.refs.stack.length < p.1.snk.base.stackCap := by
    rw [hp_stack_len, hp_cap]
    decide
  let sPush : ParserState :=
    { p.1 with snk := p.1.snk.pushStack (some p.2) }
  have hpush_result :
      sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) = (sPush, .ok ()) := by
    unfold sinkPushBuiltCall FusedPushBuiltDenotes
    dsimp only
    unfold FusedPushDenotes
    dsimp only
    rw [if_neg hp_frames_ne, if_pos hltP]
    simp [sPush, writeStackSlotMem, hp_stackPtr]
  have hsPush_doc : sPush.doc = doc := by
    simp [sPush, hp_doc]
  have hsPush_n : sPush.n = 10 := by
    simp [sPush, hp_n]
  have hsPush_frames : sPush.snk.base.frames = s.snk.base.frames := by
    simp [sPush, FusedDomState.pushStack, hp_frames]
  have hsPush_stack : sPush.snk.base.refs.stack = [some p.2] := by
    simp [sPush, FusedDomState.pushStack, hp_stack, hstack]
  have hsPush_root : sPush.snk.base.refs.root = s.snk.base.refs.root := by
    simp [sPush, FusedDomState.pushStack, hp_root]
  have hsPush_pending : sPush.snk.base.pending = s.snk.base.pending := by
    simp [sPush, FusedDomState.pushStack, hp_pending]
  have hsPush_cap : sPush.snk.base.stackCap = fusedInlineNodes := by
    simp [sPush, FusedDomState.pushStack, hp_cap]
  have hsPush_stackPtr : sPush.snk.stackPtr = none := by
    simp [sPush, FusedDomState.pushStack, hp_stackPtr]
  have hsPush_inv_err : sPush.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    simp [sPush, FusedDomState.pushStack, hp_inv_err]
  let sRemember : ParserState :=
    (sourceStringEffects sampleSingletons m1Alloc dictEnv).rememberKey
      sPush [0x61] 1 p.2
  have hRememberEq : sRemember =
      parserRememberKeyInv m1Alloc sPush [0x61] 1 p.2 := by
    simp [sRemember, sourceStringEffects]
  have hremFields := parserRememberKeyInv_base_fields m1Alloc sPush [0x61] 1 p.2
  dsimp only at hremFields
  obtain ⟨hrem_doc, hrem_n, hrem_i, hrem_saw, hrem_ref, hrem_co, hrem_sptr,
    hrem_ces, hrem_frames, hrem_stack, hrem_root, hrem_pend, hrem_cap,
    hrem_err⟩ := hremFields
  have hsRem_doc : sRemember.doc = doc := by
    rw [hRememberEq, hrem_doc]; exact hsPush_doc
  have hsRem_n : sRemember.n = 10 := by
    rw [hRememberEq, hrem_n]; exact hsPush_n
  have hsRem_frames : sRemember.snk.base.frames = s.snk.base.frames := by
    rw [hRememberEq, hrem_frames]; exact hsPush_frames
  have hsRem_stack : sRemember.snk.base.refs.stack = [some p.2] := by
    rw [hRememberEq, hrem_stack]; exact hsPush_stack
  have hsRem_root : sRemember.snk.base.refs.root = s.snk.base.refs.root := by
    rw [hRememberEq, hrem_root]; exact hsPush_root
  have hsRem_pending : sRemember.snk.base.pending = s.snk.base.pending := by
    rw [hRememberEq, hrem_pend]; exact hsPush_pending
  have hsRem_cap : sRemember.snk.base.stackCap = fusedInlineNodes := by
    rw [hRememberEq, hrem_cap]; exact hsPush_cap
  have hsRem_stackPtr : sRemember.snk.stackPtr = none := by
    rw [hRememberEq, hrem_sptr]; exact hsPush_stackPtr
  have hsRem_err : sRemember.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    rw [hRememberEq, hrem_err]; exact hsPush_inv_err
  let sStore : ParserState :=
    (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheStore
      sRemember [0x61] 1 p.2
  have hStoreFields := sourceStringEffects_cacheStore_fields sampleSingletons
    m1Alloc dictEnv sRemember [0x61] 1 p.2
  dsimp only at hStoreFields
  obtain ⟨hstore_doc, hstore_n, hstore_i, hstore_saw, hstore_ref, hstore_co,
    hstore_sptr, hstore_frames, hstore_stack, hstore_root, hstore_pend,
    hstore_cap⟩ := hStoreFields
  have hsStore_doc : sStore.doc = doc := by
    simpa [sStore] using hstore_doc.trans hsRem_doc
  have hsStore_n : sStore.n = 10 := by
    simpa [sStore] using hstore_n.trans hsRem_n
  have hsStore_frames : sStore.snk.base.frames = s.snk.base.frames := by
    simpa [sStore] using hstore_frames.trans hsRem_frames
  have hsStore_stack : sStore.snk.base.refs.stack = [some p.2] := by
    simpa [sStore] using hstore_stack.trans hsRem_stack
  have hsStore_root : sStore.snk.base.refs.root = s.snk.base.refs.root := by
    simpa [sStore] using hstore_root.trans hsRem_root
  have hsStore_pending : sStore.snk.base.pending = s.snk.base.pending := by
    simpa [sStore] using hstore_pend.trans hsRem_pending
  have hsStore_cap : sStore.snk.base.stackCap = fusedInlineNodes := by
    simpa [sStore] using hstore_cap.trans hsRem_cap
  have hsStore_stackPtr : sStore.snk.stackPtr = none := by
    simpa [sStore] using hstore_sptr.trans hsRem_stackPtr
  have hsStore_err : sStore.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    have h := sourceStringEffects_cacheStore_err (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) sRemember [0x61] 1 p.2
    have h' : sStore.snk.base.refs.inv.err = sRemember.snk.base.refs.inv.err := by
      simpa [sStore] using h
    exact h'.trans hsRem_err
  let t_key : ParserState := { sStore with i := 4 }
  have ht_key_i : t_key.i = 4 := rfl
  have ht_key_doc : t_key.doc = doc := by simpa [t_key] using hsStore_doc
  have ht_key_n : t_key.n = 10 := by simpa [t_key] using hsStore_n
  have ht_key_stack : t_key.snk.base.refs.stack = [some p.2] := by
    simpa [t_key] using hsStore_stack
  have ht_key_frames : t_key.snk.base.frames = s.snk.base.frames := by
    simpa [t_key] using hsStore_frames
  have ht_key_root : t_key.snk.base.refs.root = s.snk.base.refs.root := by
    simpa [t_key] using hsStore_root
  have ht_key_pending : t_key.snk.base.pending = s.snk.base.pending := by
    simpa [t_key] using hsStore_pending
  have ht_key_cap : t_key.snk.base.stackCap = fusedInlineNodes := by
    simpa [t_key] using hsStore_cap
  have ht_key_stackPtr : t_key.snk.stackPtr = none := by
    simpa [t_key] using hsStore_stackPtr
  have ht_key_err : t_key.snk.base.refs.inv.err = s.snk.base.refs.inv.err := by
    simpa [t_key] using hsStore_err
  have hnewEff : eff.newAscii s2 [0x61] = .ok (p.1, p.2) := by
    simpa [eff] using hnew
  have hconstruct :
      parseStringPlainConstruct eff s2 true true false 3 2 1 [0x61] =
        .ok t_key := by
    unfold parseStringPlainConstruct
    dsimp only
    rw [if_neg (by decide : ¬ false = true)]
    rw [hnewEff]
    dsimp only
    rw [show eff.pushBuilt p.1 (.ok p.2) =
        sinkPushBuiltCall m1Alloc dictEnv p.1 (.ok p.2) from rfl]
    rw [hpush_result]
    dsimp only
    simp only [if_true, decide_true, Bool.true_and, Bool.and_true]
    rfl
  have hsource : parseStringSource eff s true = .ok t_key := by
    rw [hsource_plain, hplain]
    exact hconstruct
  refine ⟨t_key, p.2, hsource, ht_key_i, ht_key_doc, ht_key_n,
    ht_key_stack, ht_key_frames, ht_key_root, ht_key_pending,
    ht_key_cap.trans hcap.symm, ht_key_stackPtr.trans hstackPtr.symm,
    ht_key_err, hp_fresh⟩

private theorem livePairSlots_length (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      change (([some a, some b] ++ livePairSlots ps).length) =
        2 * (ps.length + 1)
      rw [List.length_append, ih]
      simp
      omega

private theorem DictSlotSplit_pair_single_slots {k : ObjId}
    (sp : DictSlotSplit [some k, some (1 : ObjId)]) :
    sp.pairs = [(k, 1)] ∧ sp.tail = [] := by
  rcases sp with ⟨pairs, tail, hsplit, htailLen⟩
  dsimp only
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  rw [livePairSlots_length] at hlen
  have hpairsLen : pairs.length = 1 := by omega
  have htail0 : tail.length = 0 := by omega
  have htailEq : tail = [] := List.length_eq_zero_iff.mp htail0
  have hpairsExist : ∃ p : ObjId × ObjId, pairs = [p] := by
    cases pairs with
    | nil =>
        have hlen0 : ([] : List (ObjId × ObjId)).length = 1 := by
          simpa using hpairsLen
        simp only [List.length_nil] at hlen0
        exact absurd hlen0 (by decide)
    | cons p ps =>
        cases ps with
        | nil => exact ⟨p, rfl⟩
        | cons q qs =>
            have hlen2 : (p :: q :: qs).length ≥ 2 := by simp
            have hne : (p :: q :: qs).length ≠ 1 := by omega
            exact absurd hpairsLen hne
  obtain ⟨p, hpairs⟩ := hpairsExist
  obtain ⟨pk, pv⟩ := p
  have hsplit' : ([some k, some (1 : ObjId)] : List (Option ObjId)) =
      [some pk, some pv] := by
    simpa [livePairSlots, hpairs, htailEq] using hsplit
  injection hsplit' with hhead htailList
  injection htailList with hvv _
  injection hhead with hpk
  injection hvv with hpv
  exact ⟨by simp [hpairs, hpk, hpv], htailEq⟩

private theorem FusedEndDenotes_dictOk_object_true {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {out : FusedEndResult}
    {f : FusedFrame} {k : ObjId} {key : List Nat}
    (hden : FusedEndDenotes sampleSingletons A E m st true out)
    (hsucc : FusedEndSuccessResult out)
    (hf : st.base.frames = [f]) (hobj : f.isObject = true)
    (hfailed : f.failed = false) (hstart : f.start = 0)
    (hstack : st.base.refs.stack = [some k, some 1])
    (hroot : st.base.refs.root = none)
    (hpending : st.base.pending = none)
    (hcap : st.base.stackCap = fusedInlineNodes)
    (hms : Invocation.MultiSafe sampleSingletons st.base.refs.inv)
    (howned : st.base.refs.OwnedBound)
    (hkey : ∃ kps : PyStr,
      CellIs st.base.refs.inv k (.str kps) ∧ kps.codePoints = key) :
    ∃ st' m' d, out = .ok st' m' ∧
      ParserRootSlot st' (some d) ∧
      ParserValueDenotes sampleSingletons m' st' (some d)
        (.object [(key, .bool true)]) := by
  classical
  cases hden with
  | depthBad hf0 =>
      have hlen := congrArg List.length (hf0.symm.trans hf)
      simp only [List.length_nil, List.length_singleton] at hlen
      exact absurd hlen (by decide)
  | frameMismatch rest' f' hf' hne =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      exact (hne hobj).elim
  | oddObject rest' f' hf' hmatch hisObj hfailed' hodd =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hcontra : False := by
        simpa [FusedEndSuccessResult] using hsucc
      exact hcontra.elim
  | frameFailed rest' f' hf' hmatch hfailed' hready =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      rw [hfailed] at hfailed'
      cases hfailed'
  | listOk rest' f' l t hf' hobj' hisObj' hfailed' hbuild =>
      cases hisObj'
  | listFail rest' f' t hf' hobj' hisObj' hfailed' hbuild hready =>
      cases hisObj'
  | dictOk rest' f' d t outSlots hf' hobj' hisObj' hfailed' heven hbuild
      houtlen =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hbuild' : FusedBuildDictDenotes sampleSingletons E
          (popLastFrame st).base 0 1 (.newRef d) t outSlots := by
        unfold FusedBuildDictDenotes at hbuild ⊢
        obtain ⟨hbnd, hndRaw⟩ := hbuild
        refine ⟨?_, ?_⟩
        · rw [hstart] at hbnd
          rw [hstack] at hbnd
          simpa [popLastFrame, hstack] using hbnd
        · have hsl : (((popLastFrame st).base.refs.stack.drop 0).take (2 * 1)) =
              [some k, some (1 : ObjId)] := by
            simp [popLastFrame, hstack]
          rw [hsl]
          simpa [popLastFrame, hstack, hstart] using hndRaw
      unfold FusedBuildDictDenotes at hbuild'
      obtain ⟨-, hnd⟩ := hbuild'
      have hnd' : newDictFromRefsDenotes sampleSingletons E
          st.base.refs.inv [some k, some 1] (.newRef d) t outSlots := by
        have hsl : (((popLastFrame st).base.refs.stack.drop 0).take (2 * 1)) =
            [some k, some (1 : ObjId)] := by
          simp [popLastFrame, hstack]
        have hinv : (popLastFrame st).base.refs.inv = st.base.refs.inv := by
          simp [popLastFrame]
        rw [hsl, hinv] at hnd
        exact hnd
      have hcount : ∀ x,
          (dictSlotIds ([some k, some (1 : ObjId)] : List (Option ObjId))).occurs x ≤
            st.base.refs.inv.owned.occurs x := by
        intro x
        have hb := howned x
        have hstackEq : st.base.refs.stackIds.occurs x =
            (dictSlotIds ([some k, some (1 : ObjId)] : List (Option ObjId))).occurs x := by
          unfold FusedRefs.stackIds dictSlotIds
          rw [hstack]
        rw [hstackEq] at hb
        omega
      obtain ⟨sp, t0, tf, cf, htMulti, htEq, houtSlotsEq, hlookD, hobjD,
        hneD, hback, hstrings⟩ :=
        newDictFromRefs_success_content (S := sampleSingletons) (E := E)
          (s := st.base.refs.inv) (t := t) (slots := [some k, some 1])
          (outSlots := outSlots) (d := d) hms hcount hnd'
      obtain ⟨hpairsEq, htailEq⟩ := DictSlotSplit_pair_single_slots sp
      have htf : tf = t := htEq.symm
      subst tf
      have hobjD' : cf.obj = .dict [(k, 1)] := by
        rw [hpairsEq] at hobjD
        simpa [dictEntriesUpsert, upsertDictEntry, List.foldl_cons,
          List.foldl_nil] using hobjD
      have hpIn : (k, (1 : ObjId)) ∈
          dictEntriesUpsert (fun o => heapKeyCodePoints st.base.refs.inv.heap o) sp.pairs := by
        rw [hpairsEq]
        simp [dictEntriesUpsert, upsertDictEntry, List.foldl_cons,
          List.foldl_nil]
      obtain ⟨sk, hcpEq, ck, hlookK, hobjK⟩ := hstrings (k, 1) hpIn
      obtain ⟨kps, hkeyCell, hkeyCps⟩ := hkey
      have hcpInput : heapKeyCodePoints st.base.refs.inv.heap k = key := by
        rcases hkeyCell with ⟨cK, hlookK0, hobjK0⟩
        unfold heapKeyCodePoints
        rw [hlookK0]
        dsimp only
        rw [hobjK0]
        dsimp only
        exact hkeyCps
      have hskCps : sk.codePoints = key := hcpEq.symm.trans hcpInput
      cases hpush : FusedPushDenotes A E m
          (fusedBuildPre (popLastFrame st) t f.start) (some d) with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hpreFrames :
              (fusedBuildPre (popLastFrame st) t f.start).base.frames = [] := by
            simp [fusedBuildPre, popLastFrame_of_split hf0]
          obtain ⟨hst0, hm0⟩ :=
            FusedPushDenotes_some_of_frames_nil hpush hpreFrames
          have hframes0 : st0.base.frames = [] := by
            rw [hst0]
            simp [FusedDomState.setRoot, hpreFrames]
          have hroot0 : st0.base.refs.root = some d := by
            rw [hst0]
            simp [FusedDomState.setRoot]
          have hinv0 : st0.base.refs.inv = t := by
            rw [hst0]
            simp [FusedDomState.setRoot, fusedBuildPre]
          have hrootSlot : ParserRootSlot st0 (some d) :=
            (ParserRootSlot.root hframes0).mpr hroot0
          have hcellD : CellIs st0.base.refs.inv d (.dict [(k, 1)]) := by
            rw [hinv0]
            exact ⟨cf, hlookD, hobjD'⟩
          have hcellTrueOut : CellIs st0.base.refs.inv 1 (.bool true) := by
            obtain ⟨e, hl, hk, -⟩ :=
              Heap.singletonShape_some htMulti.1.singleton_true
            refine ⟨e, ?_, hk⟩
            rw [hinv0]
            exact hl
          have hkeyT : ∃ kps : PyStr,
              CellIs st0.base.refs.inv k (.str kps) ∧ kps.codePoints = key := by
            refine ⟨sk, ?_, hskCps⟩
            refine ⟨ck, ?_, hobjK⟩
            rw [hinv0]
            exact hlookK
          have hdedup :
              dedupObjectMembers [(key, .bool true)] = [(key, .bool true)] := by
            apply dedupObjectMembers_unique
            simp
          have hvalT : ParserValueDenotes sampleSingletons m0 st0
              (some 1) (.bool true) :=
            ParserValueDenotes.bool (S := sampleSingletons) (m := m0)
              (st := st0) (o := 1) (b := true) rfl hcellTrueOut
          have hent : ParserObjectEntriesDenote sampleSingletons m0 st0
              [(k, 1)] (dedupObjectMembers [(key, .bool true)]) := by
            rw [hdedup]
            exact ParserObjectEntriesDenote.cons hkeyT hvalT
              ParserObjectEntriesDenote.nil
          have hvalObj : ParserValueDenotes sampleSingletons m0 st0
              (some d) (.object [(key, .bool true)]) :=
            ParserValueDenotes.object (S := sampleSingletons) (m := m0)
              (st := st0) (o := d) (entries := [(k, 1)])
              (ms := [(key, .bool true)]) hcellD hent
          refine ⟨st0, m0, d, ?_, hrootSlot, hvalObj⟩
          simp [FusedEndResult.ofPush, hpush]
  | dictFail rest' f' t outSlots hf' hobj' hisObj' hfailed' heven hbuild
      houtlen hready =>
      have hf0 : st.base.frames = ([] : List FusedFrame) ++ [f] := by
        simpa using hf
      obtain ⟨hrestEq, hfEq⟩ := append_single_inj (hf'.symm.trans hf0)
      subst rest'
      subst f'
      have hrel_stack :
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.refs.stack = [] := by
        rw [hstart]
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom]
      have hrel_root :
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.refs.root = none := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote,
          FusedDomState.noteInvDom, fusedSliceReplace,
          FusedDomState.setInvDom, FusedDomState.setStackDom,
          popLastFrame, popLast, hroot]
      have hrel_cap :
          0 < (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)).base.stackCap := by
        simp [fusedReleaseTruncate, FusedDomState.truncateStackDom,
          FusedDomState.releaseRangeDom, fusedDictFailNote,
          FusedDomState.noteInvDom, fusedSliceReplace,
          FusedDomState.setInvDom, FusedDomState.setStackDom,
          popLastFrame, popLast, hcap]
        decide
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
            f.start (st.base.refs.stack.length - f.start)) none with
      | error e st0 m0 =>
          rw [hpush] at hsucc
          have hcontra : False := by
            simpa [FusedEndResult.ofPush, FusedEndSuccessResult] using hsucc
          exact hcontra.elim
      | ok st0 m0 =>
          rw [hpush] at hsucc
          have hs : FusedEndSuccessResult (.ok st0 m0) := by
            simpa [FusedEndResult.ofPush] using hsucc
          have hnot := FusedPushDenotes_none_ok_not_success'
            (st := fusedReleaseTruncate
              (fusedDictFailNote st t f.start outSlots)
              f.start (st.base.refs.stack.length - f.start))
            hpush hrel_stack hrel_root hrel_cap
          exact (hnot hs).elim

private theorem sourceEndObjectAdapter_ok_object_true {pre : ParserState}
    {f : FusedFrame} {k : ObjId}
    (hinv : ParserInv sampleSingletons pre)
    (hf : pre.snk.base.frames = [] ++ [f])
    (hobj : f.isObject = true) (hfailed : f.failed = false)
    (hstart : f.start = 0)
    (hstack : pre.snk.base.refs.stack = [some k, some 1])
    (hroot : pre.snk.base.refs.root = none)
    (hpend : pre.snk.base.pending = none)
    (hcap : pre.snk.base.stackCap = fusedInlineNodes)
    (hkey : ∃ kps : PyStr,
      CellIs pre.snk.base.refs.inv k (.str kps) ∧ kps.codePoints = [0x61])
    (hkne : k ≠ (1 : ObjId))
    (hkErr : k ∉ pre.snk.base.refs.inv.errRefs)
    (hvErr : (1 : ObjId) ∉ pre.snk.base.refs.inv.errRefs)
    (hspace : (popLastFrame pre.snk).base.frames = [] ∨
      ((popLastFrame pre.snk).base.refs.stack.take f.start).length <
        (popLastFrame pre.snk).base.stackCap) :
    ∃ st' m' d,
      sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre = .ok st' m' ∧
      ParserRootSlot st' (some d) ∧
      ParserValueDenotes sampleSingletons m' st' (some d)
        (.object [([0x61], .bool true)]) := by
  have hms : Invocation.MultiSafe sampleSingletons pre.snk.base.refs.inv :=
    hinv.dom.valid.1.1
  have howned : pre.snk.base.refs.OwnedBound := hinv.dom.valid.1.2
  have hkOwn : k ∈ pre.snk.base.refs.inv.owned := by
    apply mem_owned_of_stack_mem hinv
    rw [hstack]
    simp
  have hvOwn : (1 : ObjId) ∈ pre.snk.base.refs.inv.owned := by
    apply mem_owned_of_stack_mem hinv
    rw [hstack]
    simp
  obtain ⟨kps, hkcell, hkcps⟩ := hkey
  have hcell1 : CellIs pre.snk.base.refs.inv 1 (.bool true) := by
    obtain ⟨e, hl, hk, -⟩ :=
      Heap.singletonShape_some hms.1.singleton_true
    exact ⟨e, hl, hk⟩
  have hvalLive : pre.snk.base.refs.inv.heap.live 1 = true := by
    unfold Heap.live
    rcases hcell1 with ⟨c, hl, -⟩
    rw [hl]
    rfl
  obtain ⟨d, hfresh, hown, hbor⟩ :=
    exists_fresh_objId pre.snk.base.refs.inv
  obtain ⟨t, hnd⟩ := newDictFromRefsDenotes_one_pair_of_fresh
    (S := sampleSingletons) (E := dictEnv)
    (by decide : dictEnv.layout.unicode.Assumptions) hms hfresh hown hbor
    ⟨kps, hkcell⟩ hvalLive hkOwn hvOwn hkErr hvErr hkne
  have hbuild : FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame pre.snk).base f.start
      ((pre.snk.base.refs.stack.length - f.start) / 2) (.newRef d) t
      [none, none] := by
    unfold FusedBuildDictDenotes
    refine ⟨?_, ?_⟩
    · change f.start + 2 *
          ((pre.snk.base.refs.stack.length - f.start) / 2) ≤
        pre.snk.base.refs.stack.length
      rw [hstack, hstart]
      simp only [List.length_cons, List.length_nil]
      decide
    · have hslice : (pre.snk.base.refs.stack.drop f.start).take
          (2 * ((pre.snk.base.refs.stack.length - f.start) / 2)) =
          [some k, some 1] := by
        simp [hstack, hstart]
      simpa [popLastFrame, hslice] using hnd
  have heven : (pre.snk.base.refs.stack.length - f.start) % 2 = 0 := by
    rw [hstack, hstart]
    simp only [List.length_cons, List.length_nil]
  have houtlen : ([none, none] : List (Option ObjId)).length =
      pre.snk.base.refs.stack.length - f.start := by
    rw [hstack, hstart]
    simp only [List.length_cons, List.length_nil]
  have hsucc_exist : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem pre.snk true out ∧
        FusedEndSuccessResult out :=
    FusedEndDenotes_dictOk_exists_of_build (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) (m := pre.mem) (st := pre.snk)
      (rest := []) (f := f) (d := d) (t := t) (outSlots := [none, none])
      hf hobj hfailed heven hpend houtlen hbuild hspace
  have hprio := sourceEndAdapter_success_priority (S := sampleSingletons)
    (A := m1Alloc) (E := dictEnv) true pre hsucc_exist
  have hdenEnd : FusedEndDenotes sampleSingletons m1Alloc dictEnv pre.mem
      pre.snk true (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndObjectAdapter] using hprio.1
  have hsuccEnd : FusedEndSuccessResult
      (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre) := by
    simpa [sourceEndObjectAdapter] using hprio.2
  have hf1 : pre.snk.base.frames = [f] := by simpa using hf
  exact FusedEndDenotes_dictOk_object_true (A := m1Alloc) (E := dictEnv)
    (m := pre.mem) (st := pre.snk)
    (out := sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv pre)
    (f := f) (k := k) (key := [0x61])
    hdenEnd hsuccEnd hf1 hobj hfailed hstart hstack hroot hpend hcap hms howned
    ⟨kps, hkcell, hkcps⟩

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

private theorem parseValueHereAuxInv_object_step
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

/-- Concrete run acceptance of the object document `{"a":true}`. -/
theorem witness_c18_run_accept_object_true :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    let doc := ByteString.literal
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
    let s0 := witnessState doc 0 witnessRootSink
    ∃ (t : ParserState) (slot : Option ObjId),
      parserRunSourceInv H s0 = .ok t ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.object [([0x61], .bool true)]) := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let doc := ByteString.literal
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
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
  have hsloop_frames : s_loop.snk.base.frames = [c18ObjectFrame] := rfl
  have hsloop_stack : s_loop.snk.base.refs.stack = [] := rfl
  have hsloop_cap : s_loop.snk.base.stackCap = fusedInlineNodes := rfl
  have hsloop_cacheEn : s_loop.snk.base.cacheEnabled = true := rfl
  have hsloop_keyNone : s_loop.snk.base.keyCache = none := rfl
  have hsloop_snk : s_loop.snk = witnessObjectSink := rfl
  have hsloop_ref : s_loop.refusal = s0.refusal := by
    simp [s_loop, s_open, sH, s0, witnessState, witnessObjectSink, witnessSink]
  have hsloop_root : s_loop.snk.base.refs.root = none := rfl
  have hsloop_pending : s_loop.snk.base.pending = none := rfl
  have hsloop_stackPtr : s_loop.snk.stackPtr = none := rfl
  have hlk0 : keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := keyCacheLookup_initial_a
  let s_lookup : ParserState :=
    { s_loop with keyCache := recordKeyCacheMiss initialKeyCache }
  have hsl_doc : s_lookup.doc = doc := hsloop_doc
  have hsl_n : s_lookup.n = 10 := hsloop_n
  have hsl_i : s_lookup.i = 1 := hsloop_i
  have hsl_kc : s_lookup.keyCache = recordKeyCacheMiss initialKeyCache := rfl
  have hsl_frames : s_lookup.snk.base.frames = [c18ObjectFrame] := hsloop_frames
  have hsl_stack : s_lookup.snk.base.refs.stack = [] := hsloop_stack
  have hsl_root : s_lookup.snk.base.refs.root = none := hsloop_root
  have hsl_pending : s_lookup.snk.base.pending = none := hsloop_pending
  have hsl_cap : s_lookup.snk.base.stackCap = fusedInlineNodes := hsloop_cap
  have hsl_stackPtr : s_lookup.snk.stackPtr = none := hsloop_stackPtr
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
  have hsl_inv_eq : s_lookup.snk.base.refs.inv = sampleInvocation := by
    simp [s_lookup, s_loop, s_open, sH, s0, witnessState,
      witnessRootSink, witnessObjectSink, witnessSink]
  have hsl_simple : C18SimpleState s_lookup := by
    refine ⟨?_, ?_⟩
    · simp [s_lookup, s_loop, s_open, sH, s0, witnessState]
    · simp [C18SimpleSink, s_lookup, s_loop, s_open, sH, s0, witnessState,
        witnessRootSink, witnessObjectSink, witnessSink]
  obtain ⟨t_key, k, hsourceKey, ht_key_i, ht_key_doc, ht_key_n,
    ht_key_stack, ht_key_frames, ht_key_root, ht_key_pending, ht_key_cap,
    ht_key_stackPtr, ht_key_err, hk_fresh⟩ :=
    parseStringSource_key_a_state (doc := doc) (s := s_lookup)
      hsl_doc hsl_n hsl_i hdocSize hd1 hd2 hd3 hbodyLookup hsl_frames
      hsl_stack hsl_root hsl_pending hsl_cap hsl_stackPtr hsl_cacheEn
      hsl_keyNone hsl_kc hinv_slookup hsl_simple
  have ht_key_frames_ne : t_key.snk.base.frames ≠ [] := by
    rw [ht_key_frames, hsl_frames]
    decide
  have ht_key_root_none : t_key.snk.base.refs.root = none := by
    rw [ht_key_root, hsl_root]
  have ht_key_pending_none : t_key.snk.base.pending = none := by
    rw [ht_key_pending, hsl_pending]
  have ht_key_cap_inline : t_key.snk.base.stackCap = fusedInlineNodes := by
    rw [ht_key_cap, hsl_cap]
  have ht_key_stackPtr_none : t_key.snk.stackPtr = none := by
    rw [ht_key_stackPtr, hsl_stackPtr]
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
    hcacheContent hcacheHit (.ok t_key) hsourceKey
  have hdenKey := hspecKey.2
  have hmodel : ModelFused.stringAt doc 1 =
      .done ⟨.string [0x61], 4, by decide⟩ := by
    change ModelFused.stringAt
      (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72,
        0x75, 0x65, 0x7D]) 1 =
      .done ⟨.string [0x61], 4, by decide⟩
    decide +kernel
  have hmodel' : ModelFused.stringAt s_lookup.doc s_lookup.i =
      .done ⟨.string [0x61], 4, by decide⟩ := by
    change ModelFused.stringAt doc 1 =
      .done ⟨.string [0x61], 4, by decide⟩
    exact hmodel
  rw [hmodel'] at hdenKey
  simp only [ParseStringOutcomeDenotes] at hdenKey
  rcases hdenKey with ⟨hcsK, htiK, hsawK, hdocK, hnK, hrefK, hcoK, hkcK,
    hinvK, slotK, hrootK, hvalOrNullK⟩
  have hvalK : ParserValueDenotes sampleSingletons t_key.mem t_key.snk
      slotK (.string [0x61]) := by
    rcases hvalOrNullK with hv | hn
    · simpa using hv
    · exact absurd ht_key_pending_none hn.pending_ne_none
  have hlastK : some (some k) = some slotK := by
    have h := (ParserRootSlot.stack (st := t_key.snk) (slot := slotK)
      ht_key_frames_ne).mp hrootK
    rw [ht_key_stack] at h
    exact h
  have hslotK : slotK = some k := by
    injection hlastK with hsome
    exact hsome.symm
  have hvalKslot : ParserValueDenotes sampleSingletons t_key.mem t_key.snk
      (some k) (.string [0x61]) := by
    simpa [hslotK] using hvalK
  obtain ⟨oK, psK, hslotOK, hcell_key, hcps_key⟩ :=
    ParserValueDenotes.string_cell hvalKslot
  have hoK : k = oK := Option.some.inj hslotOK
  have hcell_key_k : CellIs t_key.snk.base.refs.inv k (.str psK) := by
    simpa [hoK] using hcell_key
  let t_colon : ParserState := { t_key with i := 5 }
  have ht_colon_doc : t_colon.doc = doc := ht_key_doc
  have ht_colon_n : t_colon.n = 10 := ht_key_n
  have ht_colon_i : t_colon.i = 5 := rfl
  have ht_colon_frames : t_colon.snk.base.frames = [c18ObjectFrame] := by
    simpa [t_colon] using ht_key_frames.trans hsl_frames
  have ht_colon_stack : t_colon.snk.base.refs.stack = [some k] := by
    simpa [t_colon] using ht_key_stack
  have ht_colon_root : t_colon.snk.base.refs.root = none := by
    simpa [t_colon] using ht_key_root_none
  have ht_colon_pending : t_colon.snk.base.pending = none := by
    simpa [t_colon] using ht_key_pending_none
  have ht_colon_cap : t_colon.snk.base.stackCap = fusedInlineNodes := by
    simpa [t_colon] using ht_key_cap_inline
  have ht_colon_stackPtr : t_colon.snk.stackPtr = none := by
    simpa [t_colon] using ht_key_stackPtr_none
  have hinv_t_colon : ParserInv sampleSingletons t_colon := by
    have h := parserInv_of_set_i (S := sampleSingletons) (s := t_key) (i := 5)
      hinvK (by rw [ht_key_n]; decide)
    simpa [t_colon] using h
  have hcolon_eq : parseObjectColon t_key = .ok t_colon := by
    unfold parseObjectColon
    dsimp only
    have hcond : t_key.i < t_key.n ∧ t_key.doc[t_key.i]? = some 0x3A := by
      rw [ht_key_i, ht_key_n, ht_key_doc]
      decide
    rw [if_pos hcond]
    simp [t_colon, ht_key_i]
  have hskip_colon : parserSkipWs t_colon = t_colon := by
    apply parserSkipWs_eq_of_nonws_state
    · rw [ht_colon_i, ht_colon_n]
      omega
    · rw [ht_colon_n, ht_colon_doc]
      exact hdocSize.symm
    · rw [ht_colon_doc, ht_colon_i]
      decide
  let st_val_snk : FusedDomState :=
    retainPushStackState t_colon.snk sampleSingletons.true
  let t_val : ParserState :=
    { t_colon with i := 9, snk := st_val_snk }
  have hlit0 : literalAtSource t_colon.doc t_colon.i
      sampleSingletons.true sampleSingletons.false sampleSingletons.none =
      .ok 9 sampleSingletons.true := by
    rw [ht_colon_doc, ht_colon_i]
    simpa [sampleSingletons] using
      (by decide : literalAtSource doc 5 1 2 0 = .ok 9 1)
  have hlit_source : parseLiteralSource m1Alloc t_colon.doc t_colon.i
      t_colon.snk t_colon.mem t_colon.refusal sampleSingletons.true
      sampleSingletons.false sampleSingletons.none =
      .ok 9 st_val_snk t_colon.mem t_colon.refusal := by
    unfold parseLiteralSource
    rw [hlit0]
    dsimp only
    have hfr : t_colon.snk.base.frames ≠ [] := by
      rw [ht_colon_frames]
      decide
    have hlt : t_colon.snk.base.refs.stack.length <
        t_colon.snk.base.stackCap := by
      rw [ht_colon_stack, ht_colon_cap]
      simp only [List.length_cons, List.length_nil, fusedInlineNodes]
      decide
    rw [FusedPushCachedDenotes_simple_stack (A := m1Alloc)
      (m := t_colon.mem) (st := t_colon.snk) (o := sampleSingletons.true)
      hfr hlt ht_colon_stackPtr]
  have hparseLit : parseLiteralAdapter m1Alloc sampleSingletons.true
      sampleSingletons.false sampleSingletons.none t_colon = .ok t_val := by
    unfold parseLiteralAdapter adaptParseMethodOutcome
    dsimp only
    rw [hlit_source]
  have hspecLit := parseLiteralAdapter_singletons (S := sampleSingletons)
    (A := m1Alloc) m1Alloc_admissible (s := t_colon) hinv_t_colon
    (by rw [ht_colon_i, ht_colon_n]; omega)
  have hinv_t_val : ParserInv sampleSingletons t_val := by
    have h := hspecLit.composed.inv
    simpa [hparseLit, ScanOutcome.state, t_val] using h
  have hparseLitH : H.ops.parseLiteral t_colon = .ok t_val := by
    simpa [H, sourceFullInvOps, sourceFullOps] using hparseLit
  have ht_val_i : t_val.i = 9 := rfl
  have ht_val_doc : t_val.doc = doc := by
    simpa [t_val] using ht_colon_doc
  have ht_val_n : t_val.n = 10 := by
    simpa [t_val] using ht_colon_n
  have ht_val_frames : t_val.snk.base.frames = [c18ObjectFrame] := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_frames]
  have ht_val_stack : t_val.snk.base.refs.stack =
      [some k, some sampleSingletons.true] := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_stack]
  have ht_val_root : t_val.snk.base.refs.root = none := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_root]
  have ht_val_pending : t_val.snk.base.pending = none := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_pending]
  have ht_val_cap : t_val.snk.base.stackCap = fusedInlineNodes := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_cap]
  have ht_val_stackPtr : t_val.snk.stackPtr = none := by
    simp [t_val, st_val_snk, retainPushStackState, ht_colon_stackPtr]
  have ht_val_inv_err : t_val.snk.base.refs.inv.err =
      s_lookup.snk.base.refs.inv.err := by
    have hret := retainCachedModel_err t_colon.snk.base.refs.inv
      sampleSingletons.true
    simp [t_val, st_val_snk, retainPushStackState, hret, t_colon,
      ht_key_err]
  have htruemem : sampleSingletons.true ∈
      s_lookup.snk.base.refs.inv.heap.objects := by
    rw [hsl_inv_eq]
    decide
  have hk_ne_true : k ≠ sampleSingletons.true := by
    intro hEq
    apply hk_fresh
    rw [hEq]
    exact htruemem
  have hcell_key_tval : CellIs t_val.snk.base.refs.inv k (.str psK) := by
    have hc := retainCachedModel_cell_of_ne
      (s := t_key.snk.base.refs.inv) (o := sampleSingletons.true) (x := k)
      (k := .str psK) hcell_key_k hk_ne_true
    simpa [t_val, st_val_snk, retainPushStackState, t_colon] using hc
  let preEnd : ParserState := { t_val with i := 10 }
  have htail_obj : objectTailChoiceInv H t_val =
      .finish (applyEndResult preEnd
        (sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv preEnd)) := by
    unfold objectTailChoiceInv
    dsimp only
    have hcond : t_val.i < t_val.n ∧ t_val.doc[t_val.i]? = some 0x7D := by
      rw [ht_val_i, ht_val_n, ht_val_doc]
      decide
    rw [if_pos hcond]
    have hs2 : ({ t_val with i := t_val.i + 1 } : ParserState) = preEnd := by
      rw [ht_val_i]
    rw [hs2]
    have hHend : H.ops.endObject =
        sourceEndObjectAdapter sampleSingletons m1Alloc dictEnv := by
      simp [H, sourceFullInvOps, sourceFullOps]
    rw [hHend]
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
      using hsourceKey
  have hinv_preEnd : ParserInv sampleSingletons preEnd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hinv_t_val.docShape
    · have hi : preEnd.i = 10 := rfl
      have hn : preEnd.n = 10 := by
        change t_val.n = 10
        exact ht_val_n
      rw [hi, hn]
      exact Nat.le_refl 10
    · simpa [ParserRefusalWellFormed, preEnd] using
        hinv_t_val.refusalWellFormed
    · simpa [preEnd] using hinv_t_val.dom
    · simpa [preEnd] using hinv_t_val.keyCacheValid
    · intro x
      simpa [preEnd] using hinv_t_val.combinedOwned x
  have hf_preEnd : preEnd.snk.base.frames = [] ++ [c18ObjectFrame] := by
    simp [preEnd, ht_val_frames]
  have hstack_preEnd : preEnd.snk.base.refs.stack = [some k, some 1] := by
    have h := ht_val_stack
    simpa [preEnd, sampleSingletons] using h
  have hroot_preEnd : preEnd.snk.base.refs.root = none := by
    simpa [preEnd, ht_val_root] using ht_val_root
  have hpend_preEnd : preEnd.snk.base.pending = none := by
    simpa [preEnd, ht_val_pending] using ht_val_pending
  have hcap_preEnd : preEnd.snk.base.stackCap = fusedInlineNodes := by
    simpa [preEnd, ht_val_cap] using ht_val_cap
  have hcell_key_pre : CellIs preEnd.snk.base.refs.inv k (.str psK) := by
    simpa [preEnd] using hcell_key_tval
  have hkey_pre : ∃ kps : PyStr,
      CellIs preEnd.snk.base.refs.inv k (.str kps) ∧
        kps.codePoints = [0x61] :=
    ⟨psK, hcell_key_pre, hcps_key⟩
  have hkv : k ≠ 1 := by
    intro hEq
    apply hk_ne_true
    simpa [sampleSingletons] using hEq
  have hpre_err_sample : preEnd.snk.base.refs.inv.err = sampleInvocation.err := by
    have h := ht_val_inv_err
    have h' : t_val.snk.base.refs.inv.err = sampleInvocation.err := by
      rw [h, hsl_inv_eq]
    simpa [preEnd] using h'
  have hpre_errRefs : preEnd.snk.base.refs.inv.errRefs = [6] := by
    unfold Invocation.errRefs
    rw [hpre_err_sample]
    rfl
  have hk_ne6 : k ≠ 6 := by
    have h6mem : (6 : ObjId) ∈ s_lookup.snk.base.refs.inv.heap.objects := by
      rw [hsl_inv_eq]
      decide
    intro hEq
    apply hk_fresh
    rw [hEq]
    exact h6mem
  have hkErr : k ∉ preEnd.snk.base.refs.inv.errRefs := by
    rw [hpre_errRefs]
    simp [hk_ne6]
  have hvErr : (1 : ObjId) ∉ preEnd.snk.base.refs.inv.errRefs := by
    rw [hpre_errRefs]
    decide
  have hspace : (popLastFrame preEnd.snk).base.frames = [] ∨
      ((popLastFrame preEnd.snk).base.refs.stack.take c18ObjectFrame.start).length <
        (popLastFrame preEnd.snk).base.stackCap := by
    left
    rw [popLastFrame_of_split (f := c18ObjectFrame) (rest := []) hf_preEnd]
  obtain ⟨stObj, mObj, dObj, houtObj, hrootObj, hvalObj⟩ :=
    sourceEndObjectAdapter_ok_object_true (pre := preEnd)
      (f := c18ObjectFrame) (k := k)
      hinv_preEnd hf_preEnd rfl rfl rfl hstack_preEnd hroot_preEnd
      hpend_preEnd hcap_preEnd hkey_pre hkv hkErr hvErr hspace
  let final : ParserState := { preEnd with snk := stObj, mem := mObj }
  have hloopObj : parseObjectLoopInv H 21 0 s_loop = .ok final := by
    unfold parseObjectLoopInv
    dsimp only
    rw [hkeyeq]
    dsimp only
    rw [hcolon_eq]
    dsimp only
    rw [hskip_colon]
    rw [ht_colon_i, ht_colon_n, ht_colon_doc]
    rw [if_neg (by decide : ¬ (5 ≥ 10))]
    rw [show doc[5]? = some 0x74 by decide]
    dsimp only
    rw [if_neg (by decide : ¬ ((0x74 : UInt8) = 0x22))]
    rw [if_neg (by decide : ¬ ((0x74 : UInt8) = 0x2D))]
    rw [if_neg (by decide : ¬ (0x30 ≤ (0x74 : UInt8) ∧
      (0x74 : UInt8) ≤ 0x39))]
    rw [if_pos (by decide : (0x74 : UInt8) = 0x74 ∨
      (0x74 : UInt8) = 0x66 ∨ (0x74 : UInt8) = 0x6E)]
    rw [hparseLitH]
    dsimp only
    rw [htail_obj]
    dsimp only
    rw [houtObj]
    simp [applyEndResult, final]
  have hobjAux : parseObjectAuxInv H 22 0 s3 = .ok final := by
    have hstep := parseObjectAuxInv_step (H := H) (f := 21) (depth := 0)
      (s := s3) (s1 := s_open) (s2 := s_loop)
      (by rw [hs3H]; exact hopen)
      (by rw [hsopen_i, hsopen_n]; omega)
      (by rw [hsopen_i, hsopen_doc]; decide)
      (by rw [hsopen_i, hsopen_doc]; decide)
      hbegin
    rw [show (22 : Nat) = 21 + 1 from rfl, hstep]
    exact hloopObj
  have hvalueHere : parseValueHereSourceInv H 0 s3 = .ok final := by
    unfold parseValueHereSourceInv
    rw [show 2 * (s3.n - s3.i + 1) + 1 = 22 + 1 by
      rw [hs3H]; simp [hsHn, hsHi]]
    refine parseValueHereAuxInv_object_step (H := H) (f := 22) (depth := 0)
      (s := s3) (out := .ok final) ?_ ?_ ?_ ?_ ?_
    · rw [hs3H]; show 0 < 10; omega
    · rw [hs3H, hsHdoc, hsHi]; decide
    · rw [hs3H]; intro h
      rw [hsHdoc, hsHi, hsHn] at h
      exact absurd h (by decide)
    · decide
    · simpa [hs3H] using hobjAux
  have hfinal_doc : final.doc = doc := by
    simp [final, preEnd, ht_val_doc]
  have hfinal_n : final.n = 10 := by
    simp [final, preEnd, ht_val_n]
  have hfinal_i : final.i = 10 := rfl
  have hnot : ¬ final.i < final.n := by
    rw [hfinal_i, hfinal_n]
    omega
  have hskip : parserSkipWs final = final := by
    unfold parserSkipWs
    simp [hnot]
  have hrun : parserRunSourceInv H s0 = .ok final := by
    unfold parserRunSourceInv
    dsimp only
    rw [show parserRunInitInv s0 = s3 from rfl, hvalueHere]
    dsimp only
    rw [hskip]
    simp [hnot]
  have hinvFinal : ParserInv sampleSingletons final := by
    have hcontract := parserRunSourceInv_contract (S := sampleSingletons) H
      m1Alloc_admissible hinv0
    have h := hcontract.1.inv
    simpa [hrun, ScanOutcome.state, final] using h
  refine ⟨final, some dObj, hrun, hinvFinal, ?_, ?_⟩
  · change ParserRootSlot final.snk (some dObj)
    change ParserRootSlot stObj (some dObj)
    exact hrootObj
  · change ParserValueDenotes sampleSingletons final.mem final.snk
      (some dObj) (.object [([0x61], .bool true)])
    change ParserValueDenotes sampleSingletons mObj stObj
      (some dObj) (.object [([0x61], .bool true)])
    exact hvalObj

end Zjson.ParserProof.FusedRefinement
