/-
Source-to-model agreement for the object loop key and colon phases.

The fused source object loop first parses a key through `parseObjectKeyInv`
(a one-byte key-cache fast path or the full `cacheKeys=true` string path),
then requires a colon through `parseObjectColon` and skips whitespace to the
value start.  This module proves the key push simulation (real key push and
deferred-failure placeholder), the colon transition and refusal agreement, and
exports the invariant shape consumed by `ObjectLoopSimAtFull`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserLoopSimDefs
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserContainerSimulation
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringSource
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.ModelFused.FuelLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Object key push shapes -/

/-- A real object key push: the key parse pushed `some keyObj` onto the active
object frame, the key cell is a `.str` whose code points are the model key,
and the frame/stack/root/pending fields are unchanged. -/
def ObjectKeyPushedInv (S : Singletons) (s sKey : ParserState) (keyObj : ObjId)
    (cs : List Nat) : Prop :=
  ParserInv S sKey ∧
    ParserKeyCacheContent sKey ∧
    sKey.doc = s.doc ∧
    sKey.n = s.n ∧
    sKey.snk.base.frames = s.snk.base.frames ∧
    sKey.snk.base.refs.stack = s.snk.base.refs.stack ++ [some keyObj] ∧
    sKey.snk.base.refs.root = s.snk.base.refs.root ∧
    (s.snk.base.pending ≠ none → sKey.snk.base.pending ≠ none) ∧
    ParserValueDenotes S sKey.mem sKey.snk (some keyObj) (.string cs) ∧
    (∃ ps : PyStr, CellIs sKey.snk.base.refs.inv keyObj (.str ps) ∧
      ps.codePoints = cs) ∧
    HeapStackPres s sKey

/-- A deferred-failure object key push: the string parser pushed the `none`
placeholder, marked the active frame failed, and set a pending failure. -/
def ObjectKeyPlaceholderInv (S : Singletons) (s sKey : ParserState) : Prop :=
  ParserInv S sKey ∧
    ParserKeyCacheContent sKey ∧
    sKey.doc = s.doc ∧
    sKey.n = s.n ∧
    sKey.snk.base.frames =
      (if s.snk.base.frames = [] then [] else markLastFailed s.snk.base.frames) ∧
    sKey.snk.base.refs.stack =
      (if s.snk.base.frames = [] then s.snk.base.refs.stack
       else s.snk.base.refs.stack ++ [none]) ∧
    sKey.snk.base.refs.root =
      (if s.snk.base.frames = [] then none else s.snk.base.refs.root) ∧
    sKey.snk.base.pending ≠ none ∧
    HeapStackPres s sKey

/-! ## Local parser-state and whitespace helpers -/

private theorem parsed_ext' {src : Nat} {a b : ModelFused.Parsed src}
    (hv : a.value = b.value) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨av, an, ap⟩
  rcases b with ⟨bv, bn, bp⟩
  simp only at hv hn
  subst hv
  subst hn
  have hp : ap = bp := Subsingleton.elim ap bp
  subst hp
  rfl

private theorem parserState_eq_of {s t : ParserState}
    (hd : s.doc = t.doc) (hn : s.n = t.n) (hi : s.i = t.i)
    (hsnk : s.snk = t.snk) (hmem : s.mem = t.mem)
    (hsaw : s.sawHigh = t.sawHigh) (href : s.refusal = t.refusal)
    (hcache : s.cacheOn = t.cacheOn) (hkc : s.keyCache = t.keyCache) :
    s = t := by
  cases s
  cases t
  simp_all

private theorem parserRootSlot_unique {st : FusedDomState}
    {a b : Option ObjId}
    (ha : ParserRootSlot st a) (hb : ParserRootSlot st b) : a = b := by
  unfold ParserRootSlot at ha hb
  cases hfr : st.base.frames with
  | nil =>
      rw [hfr] at ha hb
      exact ha.symm.trans hb
  | cons fr rest =>
      rw [hfr] at ha hb
      rw [ha] at hb
      exact Option.some.inj hb

private theorem uint8_toNat_beq_eq_decide (b c : UInt8) :
    (b.toNat == c.toNat) = decide (b = c) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  exact UInt8.toNat_inj

private theorem isWsSpace_eq_isSpaceB_uint8 (b : UInt8) :
    Zjson.ParserProof.Core.isWsSpace b.toNat = IsSpaceB b := by
  unfold Zjson.ParserProof.Core.isWsSpace IsSpaceB
  have h20 : (b.toNat == 32) = decide (b = 0x20) := by
    have h := uint8_toNat_beq_eq_decide b 0x20
    have h0 : (0x20 : UInt8).toNat = 32 := by decide
    simpa [h0] using h
  have h09 : (b.toNat == 9) = decide (b = 0x09) := by
    have h := uint8_toNat_beq_eq_decide b 0x09
    have h0 : (0x09 : UInt8).toNat = 9 := by decide
    simpa [h0] using h
  have h0A : (b.toNat == 10) = decide (b = 0x0A) := by
    have h := uint8_toNat_beq_eq_decide b 0x0A
    have h0 : (0x0A : UInt8).toNat = 10 := by decide
    simpa [h0] using h
  have h0D : (b.toNat == 13) = decide (b = 0x0D) := by
    have h := uint8_toNat_beq_eq_decide b 0x0D
    have h0 : (0x0D : UInt8).toNat = 13 := by decide
    simpa [h0] using h
  rw [h20, h0A, h0D, h09]
  simp [Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

private theorem skipFrom_step (bs : Bytes) (i : Nat) {b : UInt8}
    (hb : bs[i]? = some b) :
    skipFrom bs i =
      if IsSpaceB b then skipFrom bs (i + 1) else i := by
  have hdrop := ByteString.drop_eq_getElem_cons hb
  rw [skipFrom_def, hdrop]
  cases hsp : IsSpaceB b with
  | true =>
      simp only [spaceRun_cons, hsp, if_true]
      rw [skipFrom_def]
      omega
  | false =>
      simp [spaceRun_cons, hsp]

private theorem wsScanFrom_eq_skipFrom_aux (bs : Bytes) :
    ∀ (n i : Nat), bs.size - i = n → wsScanFrom bs i = skipFrom bs i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro i hn
      by_cases hi : i < bs.size
      · cases hb : bs[i]? with
        | none =>
            have hge := ge_of_getElem?_eq_none hb
            omega
        | some b =>
            have hwsstep := wsScanFrom_step bs i hi
            have hskstep := skipFrom_step bs i hb
            have hgetD : (bs[i]?).getD 0 = b := by rw [hb]; rfl
            rw [hgetD] at hwsstep
            rw [hwsstep, hskstep]
            have hconv := isWsSpace_eq_isSpaceB_uint8 b
            rw [hconv]
            cases hsp : IsSpaceB b with
            | false => simp [hsp]
            | true =>
                change wsScanFrom bs (i + 1) = skipFrom bs (i + 1)
                exact ih (bs.size - (i + 1)) (by omega) (i + 1) rfl
      · have hz : bs.size - i = 0 := by omega
        have hws : wsScanFrom bs i = i := by
          unfold wsScanFrom
          rw [hz]
          rfl
        have hsp0 : spaceRun (bs.drop i) = 0 := by
          have hle := spaceRun_le_length (bs.drop i)
          have hlen : (bs.drop i).length = 0 := by
            rw [ByteString.length_drop, ByteString.length_eq_size]
            omega
          omega
        have hsk : skipFrom bs i = i := by
          rw [skipFrom_def, hsp0]
          omega
        rw [hws, hsk]

private theorem wsScanFrom_eq_skipFrom (bs : Bytes) (i : Nat) :
    wsScanFrom bs i = skipFrom bs i :=
  wsScanFrom_eq_skipFrom_aux bs (bs.size - i) i rfl

private theorem skipFrom_nonspace (bs : Bytes) {i : Nat} {b : UInt8}
    (hb : bs[i]? = some b) (hsp : IsSpaceB b = false) :
    skipFrom bs i = i := by
  simpa [hsp] using skipFrom_step bs i hb

private theorem parserSkipWs_i_eq_skipFrom {s : ParserState}
    (hle : s.i ≤ s.n) (hsize : s.n = s.doc.size) :
    (parserSkipWs s).i = skipFrom s.doc s.i := by
  unfold parserSkipWs
  by_cases hlt : s.i < s.n
  · rw [if_pos hlt, wsScanFrom_eq_skipFrom]
  · rw [if_neg hlt]
    have hi : s.i = s.n := by omega
    rw [hi]
    have hdoclen : s.doc.length = s.doc.size := ByteString.length_eq_size s.doc
    rw [hsize, ← hdoclen]
    exact (ModelFused.skipFrom_length s.doc).symm

private theorem parserSkipWs_eq_set_i_skipFrom {S : Singletons}
    {s : ParserState} (hinv : ParserInv S s) :
    parserSkipWs s = { s with i := skipFrom s.doc s.i } := by
  generalize hps : parserSkipWs s = t
  cases t with
  | mk tdoc tn ti tsnk tmem tsaw tref tco tkc =>
      have hf := parserSkipWs_frame s
      simp only [hps] at hf
      rcases hf with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hi := parserSkipWs_i_eq_skipFrom (s := s)
        hinv.cursorBound hinv.docShape
      simp only [hps] at hi
      subst ti
      rfl

private theorem parserKeyCacheContent_of_frame {s t : ParserState}
    (hsingle : t.keyCache.single = s.keyCache.single)
    (htable : t.keyCache.table = s.keyCache.table)
    (hsnk : t.snk = s.snk) (h : ParserKeyCacheContent s) :
    ParserKeyCacheContent t := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hs
    rw [hsingle] at hs
    rw [hsnk]
    exact h1 i o hs
  · intro slot hmem o hobj
    rw [htable] at hmem
    rw [hsnk]
    exact h2 slot hmem o hobj
  · rw [hsnk]
    exact h3

private theorem parserSkipWs_keyCacheContent {s : ParserState}
    (h : ParserKeyCacheContent s) :
    ParserKeyCacheContent (parserSkipWs s) := by
  have hf := parserSkipWs_frame s
  have hkc : (parserSkipWs s).keyCache = s.keyCache := hf.2.2.2.2.2.2.2
  exact parserKeyCacheContent_of_frame
    (s := s) (t := parserSkipWs s)
    (congrArg GlobalKeyCache.single hkc)
    (congrArg GlobalKeyCache.table hkc)
    hf.2.2.1 h

private theorem parserKeyCacheContent_set_i {s : ParserState} {i : Nat}
    (h : ParserKeyCacheContent s) : ParserKeyCacheContent { s with i := i } :=
  h

/-! ## One-byte ASCII string model step -/

private theorem cs_parserKeyBytesCodePoints_single {b : UInt8}
    (hb : b.toNat < 128) :
    parserKeyBytesCodePoints? [b] = some [b.toNat] := by
  have hb80 : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]
    simpa using hb
  have hidx : (ByteString.literal [b])[0]? = some b := by
    rw [ByteString.getElem?_literal]
    rfl
  have h0 : (ByteString.literal [b])[0] = b :=
    (ByteString.getElem?_eq_some_iff.mp hidx).2
  have hstep : ModelFused.utf8Step (ByteString.literal [b]) 0 1 =
      some (b.toNat, 1) := by
    unfold ModelFused.utf8Step
    rw [dif_pos (show (0 : Nat) < 1 by omega)]
    simp [hidx, hb80]
    constructor
    · rw [h0]
      exact hb80
    · rw [h0]
  unfold parserKeyBytesCodePoints? ModelFused.decodeBody
  change ModelFused.decodeBodyFrom (ByteString.literal [b]) 1 1 0 =
    some [b.toNat]
  unfold ModelFused.decodeBodyFrom
  simp [hstep, ModelFused.decodeBodyFrom]

private theorem decodeBody_single_ascii {bs : Bytes} {i : Nat} {b : UInt8}
    (hb : bs[i]? = some b) (hlt : b.toNat < 0x80) :
    ModelFused.decodeBody bs i (i + 1) = some [b.toNat] := by
  unfold ModelFused.decodeBody
  rw [show i + 1 - i = 1 by omega]
  unfold ModelFused.decodeBodyFrom
  have hlti : ¬ i ≥ i + 1 := by omega
  rw [if_neg hlti]
  have hb80 : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]
    exact hlt
  have hstep : ModelFused.utf8Step bs i (i + 1) = some (b.toNat, 1) := by
    unfold ModelFused.utf8Step
    have hi : i < i + 1 := by omega
    rw [dif_pos hi]
    simp [hb, hb80]
  rw [hstep]
  simp [ModelFused.decodeBodyFrom]

private theorem hasSpecial_single_ordinary {bs : Bytes} {i : Nat} {b : UInt8}
    (hb : bs[i]? = some b) (hge : 0x20 ≤ b.toNat) (hne5c : b ≠ 0x5C) :
    ModelFused.hasSpecial bs i (i + 1) = false := by
  unfold ModelFused.hasSpecial
  rw [show i + 1 - i = 1 by omega]
  have hdrop := ByteString.drop_eq_getElem_cons hb
  rw [hdrop, ByteString.take_succ_cons, ByteString.take_zero]
  simp only [ByteString.toList_cons, ByteString.toList_empty, ModelFused.hasSpecialFrom]
  have hne : ¬ b < 0x20 := by
    intro h
    rw [UInt8.lt_iff_toNat_lt] at h
    change b.toNat < 32 at h
    omega
  have hb5 : (b == 0x5C) = false := by
    simp [hne5c]
  have hltb : decide (b < 0x20) = false := by
    simp [hne]
  simp [hb5, hltb, ModelFused.hasSpecialFrom]

private theorem bodyNonchar_single_ascii {bs : Bytes} {i : Nat} {b : UInt8}
    (hb : bs[i]? = some b) (hlt : b.toNat < 0x80) :
    ModelFused.bodyNonchar bs i (i + 1) = none := by
  rw [ModelFused.bodyNonchar_eq_none_iff]
  have hdrop := ByteString.drop_eq_getElem_cons hb
  have hslice :
      ((bs.drop i).take (i + 1 - i)).toList.map UInt8.toNat = [b.toNat] := by
    rw [show i + 1 - i = 1 by omega, hdrop, ByteString.take_succ_cons,
      ByteString.take_zero]
    simp [ByteString.toList_cons, ByteString.toList_empty]
  rw [hslice]
  change (Zjson.ParserProof.StringBytes.twScanFrom [b.toNat] 0 false 0).nonchar =
    false
  have hltEd : b.toNat < 0xED := by omega
  rw [Zjson.ParserProof.StringBytes.twScanFrom_skip (b := b.toNat) (t := [])
    (base := 0) (found := false) (nc := 0) hltEd]
  rw [Zjson.ParserProof.StringBytes.twScanFrom_nil]

private theorem stringAt_some_eq_local {bs : Bytes} {q close : Nat}
    (hfind : ModelFused.findClose bs q = some close) :
    ModelFused.stringAt bs q =
      (if ModelFused.hasSpecial bs (q + 1) close then
        (match ModelFused.decodeEscaped bs q (q + 1) close with
         | .done cs => ModelFused.Step.done ⟨.string cs, close + 1, by
             have hge := ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList
               (q + 1) close (by simpa [ModelFused.findClose] using hfind)
             omega⟩
         | .bad r => .bad r
         | .depth o => .depth o
         | .exhausted => .exhausted)
       else
        (match ModelFused.decodeBody bs (q + 1) close with
         | none => ModelFused.Step.bad
             { reason := ModelFused.RefusalReason.badUtf8, offset := bs.length }
         | some cs =>
             match ModelFused.bodyNonchar bs (q + 1) close with
             | some k => ModelFused.Step.bad
                 { reason := ModelFused.RefusalReason.noncharacter, offset := k }
             | none => ModelFused.Step.done ⟨.string cs, close + 1, by
                 have hge := ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList
                   (q + 1) close (by simpa [ModelFused.findClose] using hfind)
                 omega⟩)) := by
  unfold ModelFused.stringAt
  split
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone
  · rename_i close' hclose'
    rw [hfind] at hclose'
    have hc : close' = close := (Option.some.inj hclose').symm
    subst hc
    rfl

private theorem stringAt_single_ascii {bs : Bytes} {q : Nat} {kc : UInt8}
    (h0 : bs[q]? = some 0x22) (h1 : bs[q + 1]? = some kc)
    (h2 : bs[q + 2]? = some 0x22)
    (hge : 0x20 ≤ kc.toNat) (hlt : kc.toNat < 0x80)
    (hne22 : kc ≠ 0x22) (hne5c : kc ≠ 0x5C) :
    ∃ kp : ModelFused.Parsed q,
      ModelFused.stringAt bs q = .done kp ∧ kp.value = .string [kc.toNat] ∧
        kp.next = q + 3 := by
  have hfind : ModelFused.findClose bs q = some (q + 2) := by
    unfold ModelFused.findClose
    have hd1 := ByteString.drop_eq_getElem_cons h1
    have hd2 := ByteString.drop_eq_getElem_cons h2
    rw [hd1]
    have hd2' : bs.drop (q + 1 + 1) = 0x22 +: bs.drop (q + 1 + 1 + 1) := by
      have ha : q + 1 + 1 = q + 2 := by omega
      have hb2 : q + 1 + 1 + 1 = q + 2 + 1 := by omega
      rw [ha, hb2]
      exact hd2
    rw [hd2']
    simp only [ByteString.toList_cons]
    rw [ModelFused.findCloseFrom_ordinary hne22 hne5c]
    rw [show q + 1 + 1 = q + 2 by omega]
    rw [ModelFused.findCloseFrom_quote]
  have hspecial := hasSpecial_single_ordinary (bs := bs) (i := q + 1)
    (b := kc) h1 hge hne5c
  have hdec := decodeBody_single_ascii (bs := bs) (i := q + 1)
    (b := kc) h1 hlt
  have hbn := bodyNonchar_single_ascii (bs := bs) (i := q + 1)
    (b := kc) h1 hlt
  let kp : ModelFused.Parsed q :=
    ⟨.string [kc.toNat], q + 3, by omega⟩
  refine ⟨kp, ?_, rfl, ?_⟩
  · rw [stringAt_some_eq_local (bs := bs) (q := q) (close := q + 2) hfind]
    simp only [hspecial, if_false, hdec, hbn]
    apply congrArg ModelFused.Step.done
    exact parsed_ext' rfl (by simp [kp])
  · simp [kp]

/-! ## Key-cache lookup hit and heap-payload helpers -/

private theorem keyCacheLookup_single_eq {kc : GlobalKeyCache} {b : UInt8}
    (hen : kc.enabled = true) (hb : b.toNat < 128) :
    keyCacheLookup kc [b] 1 =
      (match kc.single.getD b.toNat none with
       | some obj => (some obj, { kc with misses := 0 })
       | none => (none, recordKeyCacheMiss kc)) := by
  unfold keyCacheLookup
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [hen, keyCacheMaxLen]
  rw [if_neg hgate]
  simp [hb]
  rfl

private theorem retainCachedModel_heapObj_local (s : Invocation) (o : ObjId)
    (x : ObjId) (c : HeapObject) (hx : s.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (s.retainCachedModel o).heap.lookup x = some c' ∧ c'.obj = c.obj := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simp only [hl]
      exact ⟨c, hx, rfl⟩
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        exact ⟨c, hx, rfl⟩
      · rw [if_neg himm]
        unfold Invocation.acquire
        refine ⟨if x = o then { c with refcnt := c.refcnt + 1 } else c, ?_, ?_⟩
        · exact Heap.lookup_incRef_map_some (h := s.heap) (o := o) (x := x) hx
        · by_cases hxo : x = o <;> simp [hxo]

private theorem FusedKeyCacheDenotes_some_shape {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.refs = st.refs ∧ st1.frames = st.frames ∧
      st1.pending = st.pending ∧ st1.keyCache = some kc := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at h
      injection h with hpair
      injection hpair with hkc hrest
      injection hrest with hst1 hm1
      subst st1
      subst kc
      exact ⟨rfl, rfl, rfl, hk⟩
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr n m' =>
          cases ptr with
          | none => simp only [hs] at h; cases h
          | some p =>
              cases n with
              | zero => simp only [hs] at h; cases h
              | succ n' =>
                  cases n' with
                  | zero =>
                      simp only [hs] at h
                      injection h with hpair
                      injection hpair with hkc hrest
                      injection hrest with hst1 hm1
                      subst st1
                      subst kc
                      simp [FusedSetKeyCache]
                  | succ k => simp only [hs] at h; cases h
      | fail m' => simp only [hs] at h; cases h

private theorem FusedRememberKeyDenotes_shape (A : AllocOp) (m : Mem)
    (st : FusedBuilderState) (elemSize : Nat) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) :
    let out := FusedRememberKeyDenotes A m st elemSize bytes len obj
    out.1.frames = st.frames ∧
      out.1.refs.stack = st.refs.stack ∧
      out.1.refs.root = st.refs.root ∧
      out.1.pending = st.pending := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp [hden]
    | some triple =>
        rcases triple with ⟨kc, st1, m1⟩
        simp only [hden]
        obtain ⟨hrefs, hframes, hpending, _⟩ :=
          FusedKeyCacheDenotes_some_shape hden
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact ⟨hframes, by rw [hrefs], by rw [hrefs], hpending⟩
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact ⟨hframes, by rw [hrefs], by rw [hrefs], hpending⟩
          | some slot =>
              simp only [hfind]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simpa [fusedRememberInsertState, FusedSetKeyCache] using hframes
              · simpa [fusedRememberInsertState, FusedSetKeyCache] using
                  (congrArg FusedRefs.stack hrefs)
              · simpa [fusedRememberInsertState, FusedSetKeyCache] using
                  (congrArg FusedRefs.root hrefs)
              · simpa [fusedRememberInsertState, FusedSetKeyCache] using hpending

private theorem parserRememberKeyInv_shape {A : AllocOp} (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    let t := parserRememberKeyInv A s bytes len obj
    t.snk.base.frames = s.snk.base.frames ∧
      t.snk.base.refs.stack = s.snk.base.refs.stack ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.pending = s.snk.base.pending := by
  unfold parserRememberKeyInv
  dsimp only
  exact FusedRememberKeyDenotes_shape A s.mem s.snk.base s.snk.cacheElemSize
    bytes len obj

private theorem FusedPushCachedDenotes_ok_inv {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) {obj : ObjId}
    (hlive : st.base.refs.inv.heap.live obj = true)
    {st' : FusedDomState} {m' : Mem}
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
      st'.base.frames = st.base.frames ∧
      st'.base.refs.root =
        (if st.base.frames = [] then some obj else st.base.refs.root) ∧
      st'.base.refs.stack =
        (if st.base.frames = [] then st.base.refs.stack
         else st.base.refs.stack ++ [some obj]) ∧
      st'.base.pending = st.base.pending ∧
      st'.base.keyCache = st.base.keyCache := by
  unfold FusedPushCachedDenotes at h
  by_cases hfr : st.base.frames = []
  · rw [if_pos hfr] at h
    injection h with hst' hm'
    have hst'' : st' = retainRootState st obj := hst'.symm
    subst st'
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
    · simp [retainRootState, hfr]
    · simp [retainRootState, hfr]
  · rw [if_neg hfr] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      injection h with hst' hm'
      have hst'' : st' = retainPushStackState st obj := hst'.symm
      subst st'
      refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
      · simp [retainPushStackState, hfr]
      · simp [retainPushStackState, hfr]
    · rw [if_neg hlt] at h
      cases he : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf =>
          rw [he] at h
          simp at h
      | ok es me =>
          rw [he] at h
          injection h with hst' hm'
          have hst'' : st' = retainPushStackState es obj := hst'.symm
          subst st'
          have hc := Fused_ensure_contract (S := S) hA hst.wf hst
            (st.base.refs.stack.length + 1)
          rw [he] at hc
          obtain ⟨-, -, hrefs, hfrE, hpendE, -, hkcE, -, -, -, -⟩ := hc
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [retainPushStackState]
            rw [hrefs]
          · simp only [retainPushStackState]
            rw [hfrE]
          · simp only [retainPushStackState]
            rw [hrefs, if_neg hfr]
          · simp only [retainPushStackState]
            rw [hrefs, if_neg hfr]
          · simp only [retainPushStackState]
            rw [hpendE]
          · simp only [retainPushStackState]
            rw [hkcE]

private theorem FusedPushCachedDenotes_ok_heapObj {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) {obj : ObjId}
    (hlive : st.base.refs.inv.heap.live obj = true)
    {st' : FusedDomState} {m' : Mem}
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    ∀ x c, st.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  intro x c hx
  have hinvEq := (FusedPushCachedDenotes_ok_inv hA hst hlive h).1
  rw [hinvEq]
  exact retainCachedModel_heapObj_local st.base.refs.inv obj x c hx

private theorem sinkPushCachedCall_ok_facts {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    {obj : ObjId} (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : (sinkPushCachedCall A s obj).2 = .ok ()) :
    let pushed := (sinkPushCachedCall A s obj).1
    ParserInv S pushed ∧
      pushed.doc = s.doc ∧ pushed.n = s.n ∧ pushed.i = s.i ∧
      pushed.sawHigh = s.sawHigh ∧ pushed.refusal = s.refusal ∧
      pushed.cacheOn = s.cacheOn ∧ pushed.keyCache = s.keyCache ∧
      pushed.snk.base.refs.inv = s.snk.base.refs.inv.retainCachedModel obj ∧
      pushed.snk.base.frames = s.snk.base.frames ∧
      pushed.snk.base.refs.root =
        (if s.snk.base.frames = [] then some obj else s.snk.base.refs.root) ∧
      pushed.snk.base.refs.stack =
        (if s.snk.base.frames = [] then s.snk.base.refs.stack
         else s.snk.base.refs.stack ++ [some obj]) ∧
      pushed.snk.base.pending = s.snk.base.pending ∧
      pushed.snk.base.keyCache = s.snk.base.keyCache ∧
      (∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          pushed.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) := by
  obtain ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkcP, -⟩ :=
    sinkPushCachedCallInv (S := S) (A := A) hA hinv obj hlive
  unfold sinkPushCachedCall at h
  cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
  | error e st' m' =>
      simp [hden] at h
  | ok st' m' =>
      simp only [hden] at h
      have hP : (sinkPushCachedCall A s obj).1 =
          { s with snk := st', mem := m' } := by
        unfold sinkPushCachedCall
        simp only [hden]
      have hshape := FusedPushCachedDenotes_ok_inv (S := S) (A := A) hA
        hinv.dom hlive hden
      obtain ⟨hInvEq, hFrEq, hRtEq, hStkEq, hPendEq, hKcEq⟩ := hshape
      have hheap : ∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            ({ s with snk := st', mem := m' } : ParserState).snk.base.refs.inv.heap.lookup x =
              some c' ∧ c'.obj = c.obj := by
        intro x c hx
        rw [hInvEq]
        exact retainCachedModel_heapObj_local s.snk.base.refs.inv obj x c hx
      rw [hP] at hinvP hdocP hnP hiP hrefP hsawP hcoP hkcP
      dsimp only
      rw [hP]
      refine ⟨hinvP, hdocP, hnP, hiP, hsawP, hrefP, hcoP, hkcP,
        ?_, ?_, ?_, ?_, ?_, ?_, hheap⟩
      · simpa using hInvEq
      · simpa using hFrEq
      · simpa using hRtEq
      · simpa using hStkEq
      · simpa using hPendEq
      · simpa using hKcEq

private theorem heapStackPres_of_heapFinalPres {s t : ParserState}
    (h : HeapFinalPres s t) : HeapStackPres s t := by
  intro x c hl hx
  rcases h x c hl with hkeep | ⟨-, -, hnot, -⟩
  · exact hkeep
  · exact absurd hx hnot

private theorem heapOldLive_of_parserInv_stack_subset {S : Singletons}
    {s : ParserState} {old : List ObjId} (hinv : ParserInv S s)
    (hsub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) :
    ∀ x ∈ old, s.snk.base.refs.inv.heap.lookup x ≠ none := by
  intro x hx
  have hmem := hsub x hx
  have hpos := List.occurs_pos_of_mem hmem
  have hbd :
      s.snk.base.refs.cache.occurs x +
        (s.snk.base.refs.stack.filterMap id).occurs x +
        rootOccurs s.snk.base.refs.root x ≤
      s.snk.base.refs.inv.owned.occurs x := by
    simpa [FusedRefs.OwnedBound, FusedRefs.stackIds] using
      hinv.dom.valid.1.2 x
  have hownPos : 0 < s.snk.base.refs.inv.owned.occurs x := by
    omega
  have hmemOwn := parserDom_occurs_pos_mem hownPos
  have hlive := List.all_eq_true.mp (hinv.dom.valid.1.1.2.2.1) x hmemOwn
  have hsome : (s.snk.base.refs.inv.heap.lookup x).isSome = true := by
    simpa [Heap.live] using hlive
  exact Option.isSome_iff_ne_none.mp hsome

private theorem heapStackPres_old_facts {S : Singletons} {s t : ParserState}
    (hinv : ParserInv S s) {old : List ObjId}
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hstack : HeapStackPres s t) :
    HeapIdsPres s t old ∧ HeapNoResurrectionOn s t old ∧
      HeapPayloadPreservedOn s t old := by
  have hlive := heapOldLive_of_parserInv_stack_subset (S := S) hinv hOldSub
  refine ⟨?_, ?_, ?_⟩
  · intro x c hl hx
    exact hstack x c hl (hOldSub x hx)
  · intro x hx _
    exact hlive x hx
  · intro x hx c c' hl hl'
    rcases hstack x c hl (hOldSub x hx) with ⟨c'', hl'', hobj⟩
    have heq : c' = c'' := by
      have h1 : (t.snk.base.refs.inv.heap.lookup x) = some c' := hl'
      rw [hl''] at h1
      injection h1 with hEq
      exact hEq.symm
    rw [heq]
    exact hobj

private theorem parserValueDenotes_string_slot {S : Singletons} {m : Mem}
    {st : FusedDomState} {slot : Option ObjId} {cs : List Nat}
    (h : ParserValueDenotes S m st slot (.string cs)) :
    ∃ o ps, slot = some o ∧ CellIs st.base.refs.inv o (.str ps) ∧
      ps.codePoints = cs := by
  cases h with
  | string o ps cs' hcell hcp =>
      exact ⟨o, ps, rfl, hcell, hcp⟩

private theorem parseStringSource_adapter_denotation {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (cacheKeys : Bool)
    (hcacheContent : ParserKeyCacheContent s)
    (r : ScanOutcome ParserState)
    (h : (sourceFullInvOps S A E hA hL hU).ops.parseString s cacheKeys = r) :
    ParseStringCallSpec S s cacheKeys r ∧
      ParseStringOutcomeDenotes S s cacheKeys r
        (ModelFused.stringAt s.doc s.i) := by
  have h' : parseStringSource (sourceStringEffects S A E) s cacheKeys = r := by
    simpa [sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using h
  have hcacheHit : ParserCacheStringHitAgreement S
      (sourceStringEffects S A E) s :=
    sourceStringEffects_cacheLookup_hit_agreement (S := S) (A := A) (E := E)
      hinv hcacheContent
  exact parseStringSource_denotation (S := S) (A := A) (E := E) hA hL
    (parseStringEffects_realization hA hL hU) hinv cacheKeys hcacheContent
    hcacheHit r h'

/-! ## Colon agreement -/

/-- Successful `parseObjectColon`: the colon sits at the model skip position and
the whitespace skip after the colon is the model value start. -/
theorem parseObjectColon_ok_ready {S : Singletons} {sKey sColon : ParserState}
    (hinv : ParserInv S sKey) (hcontent : ParserKeyCacheContent sKey)
    (h : parseObjectColon sKey = .ok sColon) :
    sKey.doc[skipFrom sKey.doc sKey.i]? = some 0x3A ∧
      (parserSkipWs sColon).i =
        skipFrom sKey.doc (skipFrom sKey.doc sKey.i + 1) ∧
      (parserSkipWs sColon).doc = sKey.doc ∧
      (parserSkipWs sColon).n = sKey.n ∧
      (parserSkipWs sColon).snk = sKey.snk ∧
      ParserInv S (parserSkipWs sColon) ∧
      ParserKeyCacheContent (parserSkipWs sColon) := by
  unfold parseObjectColon at h
  dsimp only at h
  by_cases hcond : sKey.i < sKey.n ∧ sKey.doc[sKey.i]? = some 0x3A
  · rw [if_pos hcond] at h
    injection h with hEq
    have hsColon : sColon = { sKey with i := sKey.i + 1 } := hEq.symm
    subst sColon
    have hsp : IsSpaceB 0x3A = false := by decide
    have hskip : skipFrom sKey.doc sKey.i = sKey.i :=
      skipFrom_nonspace sKey.doc hcond.2 hsp
    have hpi : (parserSkipWs { sKey with i := sKey.i + 1 }).i =
        skipFrom sKey.doc (skipFrom sKey.doc sKey.i + 1) := by
      have h1 := parserSkipWs_i_eq_skipFrom
        (s := { sKey with i := sKey.i + 1 })
        (by simpa using Nat.succ_le_of_lt hcond.1) (by simpa using hinv.docShape)
      simpa [hskip] using h1
    have hfr := parserSkipWs_frame { sKey with i := sKey.i + 1 }
    have hpre := parserSkipWs_prefixFacts (S := S)
      (s := { sKey with i := sKey.i + 1 })
      (ParserInv.set_i hinv (by exact Nat.succ_le_of_lt hcond.1))
    refine ⟨by rw [hskip]; exact hcond.2, hpi,
      by simpa using hfr.1, by simpa using hfr.2.1, by simpa using hfr.2.2.1,
      hpre.inv, ?_⟩
    exact parserSkipWs_keyCacheContent hcontent
  · rw [if_neg hcond] at h
    have hpi : (parserSkipWs sKey).i = skipFrom sKey.doc sKey.i :=
      parserSkipWs_i_eq_skipFrom hinv.cursorBound hinv.docShape
    have hpre := parserSkipWs_prefixFacts (S := S) hinv
    have hcontentWS : ParserKeyCacheContent (parserSkipWs sKey) :=
      parserSkipWs_keyCacheContent hcontent
    by_cases hslow : (parserSkipWs sKey).i < (parserSkipWs sKey).n ∧
        (parserSkipWs sKey).doc[(parserSkipWs sKey).i]? = some 0x3A
    · rw [if_pos hslow] at h
      injection h with hEq
      have hsColon : sColon =
          { parserSkipWs sKey with i := (parserSkipWs sKey).i + 1 } := hEq.symm
      subst sColon
      have hpi2 : (parserSkipWs
            { parserSkipWs sKey with i := (parserSkipWs sKey).i + 1 }).i =
          skipFrom sKey.doc (skipFrom sKey.doc sKey.i + 1) := by
        have h1 := parserSkipWs_i_eq_skipFrom
          (s := { parserSkipWs sKey with i := (parserSkipWs sKey).i + 1 })
          (by simpa using Nat.succ_le_of_lt hslow.1)
          (by simpa using hpre.inv.docShape)
        simpa [hpi, hpre.doc_frame] using h1
      have hfr := parserSkipWs_frame
        { parserSkipWs sKey with i := (parserSkipWs sKey).i + 1 }
      have hpre2 := parserSkipWs_prefixFacts (S := S)
        (s := { parserSkipWs sKey with i := (parserSkipWs sKey).i + 1 })
        (ParserInv.set_i hpre.inv (by simpa using Nat.succ_le_of_lt hslow.1))
      have hsnkWs : (parserSkipWs sKey).snk = sKey.snk :=
        (parserSkipWs_frame sKey).2.2.1
      refine ⟨by simpa [hpi, hpre.doc_frame] using hslow.2, hpi2,
        by simpa [hpre.doc_frame] using hfr.1,
        by simpa [hpre.n_frame] using hfr.2.1,
        by simpa [hsnkWs] using hfr.2.2.1,
        hpre2.inv, ?_⟩
      exact parserSkipWs_keyCacheContent hcontentWS
    · rw [if_neg hslow] at h
      cases h

/-- Refused `parseObjectColon`: the colon is absent at the model skip position
and the refusal record maps to the model `expectedColon` refusal. -/
theorem parseObjectColon_refused_agreement {S : Singletons}
    {sKey t : ParserState} (hinv : ParserInv S sKey)
    (hcontent : ParserKeyCacheContent sKey)
    (h : parseObjectColon sKey = .error t .refused) :
    sKey.doc[skipFrom sKey.doc sKey.i]? ≠ some 0x3A ∧
      ∃ rr : ModelFused.Refusal,
        rr = ⟨ModelFused.RefusalReason.expectedColon,
          skipFrom sKey.doc sKey.i⟩ ∧
        t.refusal = parserRefusalOfModel sKey rr ∧
        t.doc = sKey.doc ∧ t.n = sKey.n ∧ ParserInv S t := by
  unfold parseObjectColon at h
  dsimp only at h
  by_cases hcond : sKey.i < sKey.n ∧ sKey.doc[sKey.i]? = some 0x3A
  · rw [if_pos hcond] at h
    cases h
  · rw [if_neg hcond] at h
    have hpi : (parserSkipWs sKey).i = skipFrom sKey.doc sKey.i :=
      parserSkipWs_i_eq_skipFrom hinv.cursorBound hinv.docShape
    have hpre := parserSkipWs_prefixFacts (S := S) hinv
    by_cases hslow : (parserSkipWs sKey).i < (parserSkipWs sKey).n ∧
        (parserSkipWs sKey).doc[(parserSkipWs sKey).i]? = some 0x3A
    · rw [if_pos hslow] at h
      cases h
    · rw [if_neg hslow] at h
      injection h with hEq _
      have ht : ({ parserSkipWs sKey with refusal :=
          { reason := sinkReasonExpectedColon,
            offset := (parserSkipWs sKey).i,
            depth := false } } : ParserState) = t := hEq
      subst t
      have hnotcolon : sKey.doc[skipFrom sKey.doc sKey.i]? ≠ some 0x3A := by
        intro hc
        apply hslow
        refine ⟨?_, ?_⟩
        · simpa [hpi, hpre.n_frame, hinv.docShape] using
            (ByteString.getElem?_eq_some_iff.mp hc).1
        · rw [hpi, hpre.doc_frame]
          exact hc
      let rr : ModelFused.Refusal :=
        ⟨ModelFused.RefusalReason.expectedColon, skipFrom sKey.doc sKey.i⟩
      have hoff : skipFrom sKey.doc sKey.i ≤ sKey.n := by
        simpa [hpi, hinv.docShape] using
          skipFrom_le_length sKey.doc sKey.i hinv.cursor_le_doc_size
      have hmin : Nat.min (skipFrom sKey.doc sKey.i) sKey.n =
          skipFrom sKey.doc sKey.i := Nat.min_eq_left hoff
      have href : ({ parserSkipWs sKey with refusal :=
          { reason := sinkReasonExpectedColon,
            offset := (parserSkipWs sKey).i,
            depth := false } } : ParserState).refusal =
          parserRefusalOfModel sKey rr := by
        simp [rr, parserRefusalOfModel, sinkReasonOfModel,
          sinkReasonExpectedColon, hpi, hmin]
      have hinvT : ParserInv S ({ parserSkipWs sKey with refusal :=
          { reason := sinkReasonExpectedColon,
            offset := (parserSkipWs sKey).i,
            depth := false } } : ParserState) := by
        refine ParserInv.set_refusal hpre.inv ?_
        constructor
        · simpa [hpi, hpre.n_frame] using hoff
        · intro hd
          simp at hd
      refine ⟨hnotcolon, rr, rfl, href, ?_, ?_, hinvT⟩
      · simpa [parserFailSource] using hpre.doc_frame
      · simpa [parserFailSource] using hpre.n_frame

/-! ## Remember-key content and shape helpers -/

private theorem slotUpdate_filterMap_mem_local (slots : List (Option KeyEntry))
    (idx : Nat) (v : Option KeyEntry) (e : KeyEntry)
    (h : e ∈ (slotUpdate slots idx v).filterMap id) :
    e ∈ slots.filterMap id ∨ v = some e := by
  induction slots generalizing idx with
  | nil => simp [slotUpdate] at h
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp only [slotUpdate, List.mem_filterMap] at h
          rcases h with ⟨a, ha, hfa⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · right
            simpa using hfa
          · left
            rw [List.mem_filterMap]
            exact ⟨a, List.mem_cons_of_mem x hmem, hfa⟩
      | succ n =>
          simp only [slotUpdate, List.mem_filterMap] at h
          rcases h with ⟨a, ha, hfa⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · left
            rw [List.mem_filterMap]
            exact ⟨a, by simp, hfa⟩
          · have hrec : e ∈ (slotUpdate xs n v).filterMap id := by
              rw [List.mem_filterMap]
              exact ⟨a, hmem, hfa⟩
            rcases ih n hrec with hmem' | hv
            · left
              rw [List.mem_filterMap]
              rcases List.mem_filterMap.mp hmem' with ⟨b, hb, hfb⟩
              exact ⟨b, List.mem_cons_of_mem x hb, hfb⟩
            · right
              exact hv

private theorem keyCacheInsert_filterMap_mem_local {kc : KeyCacheState}
    {slot : Nat} {entry e : KeyEntry}
    (h : e ∈ (keyCacheInsert kc slot entry).slots.filterMap id) :
    e ∈ kc.slots.filterMap id ∨ e = entry := by
  unfold keyCacheInsert at h
  dsimp only at h
  rcases slotUpdate_filterMap_mem_local kc.slots slot (some entry) e h with hmem | hv
  · exact Or.inl hmem
  · right
    injection hv with hEq
    exact hEq.symm

private def FusedKeyCacheLocalContent (st : FusedBuilderState) : Prop :=
  match st.keyCache with
  | none => True
  | some kc =>
      ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
        ∃ (c : HeapObject) (ps : PyStr),
          st.refs.inv.heap.lookup e.obj = some c ∧
          c.obj = .str ps ∧
          parserKeyBytesCodePoints? (e.bytes.take e.len) = some ps.codePoints ∧
          ModelFused.bodyNonchar (ByteString.literal (e.bytes.take e.len))
            0 e.len = none

private theorem replicate_none_filterMap_local (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, List.filterMap, ih]

private theorem FusedKeyCacheDenotes_some_facts {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1))
    (hlocal : FusedKeyCacheLocalContent st) :
    FusedKeyCacheLocalContent st1 ∧ st1.keyCache = some kc := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at h
      injection h with hpair
      injection hpair with hkc hrest
      injection hrest with hst1 hm1
      subst st1
      subst kc
      exact ⟨hlocal, hk⟩
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr n m' =>
          cases ptr with
          | none => simp only [hs] at h; cases h
          | some p =>
              cases n with
              | zero => simp only [hs] at h; cases h
              | succ n' =>
                  cases n' with
                  | zero =>
                      simp only [hs] at h
                      injection h with hpair
                      injection hpair with hkc hrest
                      injection hrest with hst1 hm1
                      subst st1
                      subst kc
                      refine ⟨?_, ?_⟩
                      · unfold FusedKeyCacheLocalContent FusedSetKeyCache
                        simp only [emptyKeyCacheState]
                        have hrep : List.filterMap id
                            (List.replicate Zjson.MemoryBridge.keyCacheSlots
                              (none : Option KeyEntry)) = [] :=
                          replicate_none_filterMap_local Zjson.MemoryBridge.keyCacheSlots
                        rw [hrep]
                        simp
                      · unfold FusedSetKeyCache
                        rfl
                  | succ k => simp only [hs] at h; cases h
      | fail m' => simp only [hs] at h; cases h

private theorem FusedKeyCacheDenotes_refs_eq {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.refs = st.refs :=
  (FusedKeyCacheDenotes_some_shape h).1

private theorem FusedRememberKeyDenotes_heapObj_local {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (x : ObjId) (c : HeapObject)
    (hx : st.refs.inv.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.inv.heap.lookup x =
        some c' ∧ c'.obj = c.obj := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact ⟨c, hx, rfl⟩
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hden]
        exact ⟨c, hx, rfl⟩
    | some triple =>
        rcases triple with ⟨kc, st1, m1⟩
        simp only [hden]
        have hrefs := FusedKeyCacheDenotes_refs_eq hden
        have hx1 : st1.refs.inv.heap.lookup x = some c := by
          rw [hrefs]
          exact hx
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact ⟨c, hx1, rfl⟩
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact ⟨c, hx1, rfl⟩
          | some slot =>
              simp only [hfind]
              rcases retainCachedModel_heapObj_local st1.refs.inv obj x c hx1 with
                ⟨c', hc', hobj⟩
              exact ⟨c', by
                simpa [fusedRememberInsertState, FusedSetKeyCache] using hc', hobj⟩

private theorem FusedRememberKeyDenotes_localContent {S : Singletons}
    {A : AllocOp} {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hA : A.Admissible) (hwf : m.WF) (hvalid : FusedBuilderValid S m st)
    (hlocal : FusedKeyCacheLocalContent st)
    (hobj : ∃ c ps, st.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len =
        none) :
    FusedKeyCacheLocalContent
      (FusedRememberKeyDenotes A m st elemSize bytes len obj).1 := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact hlocal
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hden]
        exact hlocal
    | some triple =>
        rcases triple with ⟨kc, st1, m1⟩
        simp only [hden]
        obtain ⟨hlocal1, hkey1⟩ :=
          FusedKeyCacheDenotes_some_facts hden hlocal
        have hrefs := FusedKeyCacheDenotes_refs_eq hden
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact hlocal1
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact hlocal1
          | some slot =>
              simp only [hfind]
              have hlocalKc : ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
                  ∃ (c : HeapObject) (ps : PyStr),
                    st1.refs.inv.heap.lookup e.obj = some c ∧
                    c.obj = .str ps ∧
                    parserKeyBytesCodePoints? (e.bytes.take e.len) =
                      some ps.codePoints ∧
                    ModelFused.bodyNonchar
                      (ByteString.literal (e.bytes.take e.len)) 0 e.len =
                      none := by
                simpa [FusedKeyCacheLocalContent, hkey1] using hlocal1
              have hobj1 : ∃ c ps, st1.refs.inv.heap.lookup obj = some c ∧
                  c.obj = .str ps ∧
                  parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
                  ModelFused.bodyNonchar (ByteString.literal (bytes.take len))
                    0 len = none := by
                rcases hobj with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                exact ⟨c, ps, by rw [hrefs]; exact hlook, hobjc, hpts, hbn⟩
              unfold FusedKeyCacheLocalContent
              simp only [fusedRememberInsertState, FusedSetKeyCache]
              intro e he
              have heMem := keyCacheInsert_filterMap_mem_local
                (kc := kc) (slot := slot)
                (entry := rememberKeyEntry bytes len obj) (e := e) he
              rcases heMem with hmem | rfl
              · rcases hlocalKc e hmem with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                rcases retainCachedModel_heapObj_local st1.refs.inv obj e.obj c hlook with
                  ⟨c', hlook', hobj'⟩
                exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
              · rcases hobj1 with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                rcases retainCachedModel_heapObj_local st1.refs.inv obj obj c hlook with
                  ⟨c', hlook', hobj'⟩
                have htake : (bytes.take len).take len = bytes.take len := by
                  rw [List.take_take, Nat.min_self]
                refine ⟨c', ps, hlook', ?_, ?_, ?_⟩
                · rw [hobj']; exact hobjc
                · simpa [rememberKeyEntry, htake] using hpts
                · simpa [rememberKeyEntry, htake] using hbn

private theorem parserRememberKeyInv_heapObj {A : AllocOp}
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId} :
    ∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        (parserRememberKeyInv A s bytes len obj).snk.base.refs.inv.heap.lookup x =
          some c' ∧ c'.obj = c.obj := by
  intro x c hx
  unfold parserRememberKeyInv
  exact FusedRememberKeyDenotes_heapObj_local x c hx

private theorem parserRememberKeyInv_keyCacheContent_local {S : Singletons} {A : AllocOp}
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hA : A.Admissible) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s)
    (hdec : ∃ c ps, s.snk.base.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len =
        none) :
    ParserKeyCacheContent (parserRememberKeyInv A s bytes len obj) := by
  unfold ParserKeyCacheContent at hcontent ⊢
  rcases hcontent with ⟨hsingle, htable, hlocal⟩
  let out := FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
    bytes len obj
  have hlocalF : FusedKeyCacheLocalContent s.snk.base := by
    unfold FusedKeyCacheLocalContent
    cases hk : s.snk.base.keyCache with
    | none => simp [hk]
    | some kc =>
        simp only [hk] at hlocal ⊢
        exact hlocal
  have hlocalOut : FusedKeyCacheLocalContent out.1 :=
    FusedRememberKeyDenotes_localContent (S := S) hA hinv.dom.wf hinv.dom.valid
      hlocalF hdec
  have hheapObj : ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject, out.1.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    intro x c hx
    exact FusedRememberKeyDenotes_heapObj_local x c hx
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    have hget' : s.keyCache.single.getD i none = some o := by
      simpa [parserRememberKeyInv] using hget
    rcases hsingle i o hget' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hheapObj o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, by simpa [parserRememberKeyInv, out] using hlook',
      by rw [hobj']; exact hobjc, hpts, hbn⟩
  · intro slot hmem o hobj
    have hmem' : slot ∈ s.keyCache.table := by
      simpa [parserRememberKeyInv] using hmem
    have hobj' : slot.obj = some o := by
      simpa [parserRememberKeyInv] using hobj
    rcases htable slot hmem' o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hheapObj o c hlook with ⟨c', hlook', hobj''⟩
    exact ⟨c', ps, by simpa [parserRememberKeyInv, out] using hlook',
      by rw [hobj'']; exact hobjc, hpts, hbn⟩
  ·
    have hbaseEq : (parserRememberKeyInv A s bytes len obj).snk.base = out.1 := rfl
    rw [hbaseEq]
    unfold FusedKeyCacheLocalContent at hlocalOut
    cases hk : out.1.keyCache with
    | none =>
        simp only [hk] at hlocalOut ⊢
    | some kc =>
        simp only [hk] at hlocalOut ⊢
        exact hlocalOut

/-! ## Fast key-cache hit path -/

/-- A cache-hit key parse pushes the cached `.str` key, advances three bytes,
and carries the pre-key heap/old-id facts. -/
theorem parseObjectKeyInv_fast_hit_pushed {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s sKey : ParserState} {old : List ObjId} {kc : UInt8} {key : ObjId}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hframes : s.snk.base.frames ≠ [])
    (hen : s.keyCache.enabled = true)
    (hlen3 : s.i + 2 < s.n)
    (hq0 : s.doc[s.i]? = some 0x22)
    (hq1 : s.doc[s.i + 1]? = some kc)
    (hq2 : s.doc[s.i + 2]? = some 0x22)
    (hkc20 : 0x20 ≤ kc.toNat) (hkc80 : kc.toNat < 0x80)
    (hkc22 : kc ≠ 0x22) (hkc5c : kc ≠ 0x5C)
    (hsingle : s.keyCache.single.getD kc.toNat none = some key)
    (h : parseObjectKeyInv (sourceFullInvOps S A E hA hL hU) s = .ok sKey) :
    ∃ kp : ModelFused.Parsed s.i, ∃ keyObj : ObjId, ∃ cs : List Nat,
      ModelFused.stringAt s.doc s.i = .done kp ∧
        kp.value = .string cs ∧ kp.next = sKey.i ∧
        ObjectKeyPushedInv S s sKey keyObj cs ∧
        HeapIdsPres s sKey old ∧
        HeapNoResurrectionOn s sKey old ∧
        HeapPayloadPreservedOn s sKey old ∧
        (s.snk.base.pending ≠ none → sKey.snk.base.pending ≠ none) := by
  have hkeylt : kc.toNat < 128 := by omega
  have hlkEq := keyCacheLookup_single_eq (kc := s.keyCache) (b := kc)
    hen hkeylt
  have hlookEq : keyCacheLookup s.keyCache [kc] 1 =
      (some key, { s.keyCache with misses := 0 }) := by
    rw [hlkEq, hsingle]
  let s_lookup : ParserState :=
    { s with keyCache := { s.keyCache with misses := 0 } }
  have hkl := keyCacheLookupInv_contract (S := S) (s := s) hinv [kc] 1
    (by simp)
  dsimp only [keyCacheLookupInv] at hkl
  obtain ⟨hinv_lk, hsingle_lk, htable_lk, -, -, -, -⟩ := hkl
  have hs_lookup_eq : s_lookup =
      { s with keyCache := (keyCacheLookup s.keyCache [kc] 1).2 } := by
    simp [s_lookup, hlookEq]
  have hinv_lookup : ParserInv S s_lookup := by
    rw [hs_lookup_eq]
    exact hinv_lk
  have hsingleSL : s_lookup.keyCache.single = s.keyCache.single := by
    rw [hs_lookup_eq]
    exact hsingle_lk
  have htableSL : s_lookup.keyCache.table = s.keyCache.table := by
    rw [hs_lookup_eq]
    exact htable_lk
  have hcontent_lookup : ParserKeyCacheContent s_lookup :=
    parserKeyCacheContent_of_frame (s := s) (t := s_lookup)
      hsingleSL htableSL (by rfl) hcontent
  -- key membership and live object
  have hlenSingle : kc.toNat < s.keyCache.single.length := by
    rw [hinv.keyCacheValid.single_len]
    change kc.toNat < 128
    omega
  have hmemsingle : some key ∈ s.keyCache.single := by
    have hmem := list_getD_mem (xs := s.keyCache.single)
      (i := kc.toNat) (d := (none : Option ObjId)) hlenSingle
    rwa [hsingle] at hmem
  have hmemIds : key ∈ s.keyCache.ids := by
    unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
    apply List.mem_append.mpr
    apply Or.inr
    rw [List.mem_filterMap]
    exact ⟨some key, hmemsingle, rfl⟩
  have hlive0 : s.snk.base.refs.inv.heap.live key = true :=
    hinv.keyCacheValid.live key hmemIds
  have hlive_lookup : s_lookup.snk.base.refs.inv.heap.live key = true := by
    simpa [s_lookup] using hlive0
  obtain ⟨c0, ps, hlookCell, hcellObj, hcp, hbn⟩ :=
    hcontent.1 kc.toNat key hsingle
  -- reduce parseObjectKeyInv through the fast branch
  unfold parseObjectKeyInv at h
  dsimp only at h
  rw [if_pos ⟨hen, hlen3, hq0, hq2⟩] at h
  rw [hq1] at h
  dsimp only at h
  rw [if_pos ⟨hkc20, hkc80, hkc22, hkc5c⟩] at h
  rw [hlookEq] at h
  dsimp only at h
  have hHA : (sourceFullInvOps S A E hA hL hU).A = A := by
    simp [sourceFullInvOps]
  rw [hHA] at h
  have hpushExists : ∃ pushed1 : ParserState,
      sinkPushCachedCall A
        { s with keyCache := { s.keyCache with misses := 0 } } key =
        (pushed1, .ok ()) := by
    cases hpush : sinkPushCachedCall A
        { s with keyCache := { s.keyCache with misses := 0 } } key with
    | mk pst pres =>
        cases pres with
        | error e =>
            rw [hpush] at h
            simp at h
        | ok u =>
            cases u
            exact ⟨pst, by simpa using hpush⟩
  rcases hpushExists with ⟨pushed1, hpushLit⟩
  rw [hpushLit] at h
  dsimp only at h
  have hpushSL : sinkPushCachedCall A s_lookup key = (pushed1, .ok ()) := by
    simpa [s_lookup] using hpushLit
  have hpushOk2 : (sinkPushCachedCall A s_lookup key).2 = .ok () := by
    rw [hpushSL]
  have hpFacts := sinkPushCachedCall_ok_facts (S := S) (A := A) hA
    hinv_lookup hlive_lookup hpushOk2
  dsimp only at hpFacts
  obtain ⟨hinv1, hdoc1, hn1, hi1, hsaw1, href1, hco1, hkc1,
    hInvEqP, hFrEqP, hRtEqP, hStkEqP, hPendEqP, hKcEqP, hHeapP⟩ := hpFacts
  have hP1 : (sinkPushCachedCall A s_lookup key).1 = pushed1 := by
    rw [hpushSL]
  rw [hP1] at hinv1 hdoc1 hn1 hi1 hsaw1 href1 hco1 hkc1 hInvEqP hFrEqP hRtEqP hStkEqP hPendEqP hKcEqP hHeapP
  have hs1doc : pushed1.doc = s.doc := by
    rw [hdoc1]
  have hs1n : pushed1.n = s.n := by
    rw [hn1]
  have hs1i : pushed1.i = s.i := by
    rw [hi1]
  have hs1saw : pushed1.sawHigh = s.sawHigh := by
    rw [hsaw1]
  have hs1ref : pushed1.refusal = s.refusal := by
    rw [href1]
  have hs1co : pushed1.cacheOn = s.cacheOn := by
    rw [hco1]
  have hs1frames : pushed1.snk.base.frames = s.snk.base.frames := by
    rw [hFrEqP]
  have hs1stack : pushed1.snk.base.refs.stack =
      s.snk.base.refs.stack ++ [some key] := by
    have hfrSL : s_lookup.snk.base.frames ≠ [] := by
      simpa [s_lookup] using hframes
    rw [hStkEqP, if_neg hfrSL]
  have hs1root : pushed1.snk.base.refs.root = s.snk.base.refs.root := by
    have hfrSL : s_lookup.snk.base.frames ≠ [] := by
      simpa [s_lookup] using hframes
    rw [hRtEqP, if_neg hfrSL]
  have hs1pend : pushed1.snk.base.pending = s.snk.base.pending := by
    rw [hPendEqP]
  have hs1baseKc : pushed1.snk.base.keyCache = s.snk.base.keyCache := by
    rw [hKcEqP]
  have hs1heap : ∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c', pushed1.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    intro x c hx
    exact hHeapP x c (by simpa [s_lookup] using hx)
  -- content after pushCached
  have hheapObjSL : HeapObjPres s_lookup pushed1 := by
    intro x c hx
    exact hHeapP x c hx
  have hcontent1 : ParserKeyCacheContent pushed1 :=
    ParserKeyCacheContent.preserve_of_frames hcontent_lookup hheapObjSL
      hkc1 hKcEqP
  have hlookCellSL : s_lookup.snk.base.refs.inv.heap.lookup key = some c0 := by
    simpa [s_lookup] using hlookCell
  rcases hHeapP key c0 hlookCellSL with ⟨c1, hlook1, hobj1⟩
  have hcell1 : CellIs pushed1.snk.base.refs.inv key (.str ps) := by
    refine ⟨c1, hlook1, ?_⟩
    rw [hobj1, hcellObj]
  have hvalue1 : ParserValueDenotes S pushed1.mem pushed1.snk (some key)
      (.string [kc.toNat]) :=
    ParserValueDenotes.string key ps [kc.toNat] hcell1 hcp
  have hlive1 : pushed1.snk.base.refs.inv.heap.live key = true := by
    unfold Heap.live
    rw [hlook1]
    rfl
  -- rememberKey step
  have hHrem : (sourceFullInvOps S A E hA hL hU).rememberKey =
      parserRememberKeyInv A := by
    simp [sourceFullInvOps]
  rw [hHrem] at h
  let s_rem : ParserState :=
    if parserCacheUsable pushed1 then
      parserRememberKeyInv A pushed1 [kc] 1 key
    else pushed1
  let sKey' : ParserState := { s_rem with i := s.i + 3 }
  have hsKeyEq : sKey = sKey' := by
    by_cases husable : parserCacheUsable pushed1
    · rw [if_pos husable] at h
      injection h with hEq
      simpa [sKey', s_rem, if_pos husable] using hEq.symm
    · rw [if_neg husable] at h
      injection h with hEq
      simpa [sKey', s_rem, if_neg husable] using hEq.symm
  rw [hsKeyEq]
  -- facts for s_rem
  have hdec : ∃ c ps, pushed1.snk.base.refs.inv.heap.lookup key = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? ([kc].take 1) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal ([kc].take 1)) 0 1 = none := by
    refine ⟨c1, ps, hlook1, ?_, ?_, ?_⟩
    · rw [hobj1, hcellObj]
    · have hb := cs_parserKeyBytesCodePoints_single (b := kc) hkeylt
      simpa [List.take, hcp] using hb
    · simpa [List.take, UInt8.ofNat_toNat] using hbn
  have hremInv : ParserInv S s_rem := by
    by_cases husable : parserCacheUsable pushed1
    · have hinvRem := parserRememberKeyInv_preserves_ParserInv (S := S)
        (A := A) hA hinv1 [kc] 1 key hlive1
      simpa [s_rem, if_pos husable] using hinvRem
    · simpa [s_rem, if_neg husable] using hinv1
  have hremShape : s_rem.snk.base.frames = s.snk.base.frames ∧
      s_rem.snk.base.refs.stack = s.snk.base.refs.stack ++ [some key] ∧
      s_rem.snk.base.refs.root = s.snk.base.refs.root ∧
      s_rem.snk.base.pending = s.snk.base.pending := by
    by_cases husable : parserCacheUsable pushed1
    · have hsh := parserRememberKeyInv_shape (A := A) pushed1 [kc] 1 key
      dsimp only at hsh
      rcases hsh with ⟨hf, hs, hr, hp⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [s_rem, if_pos husable, hs1frames] using hf
      · simpa [s_rem, if_pos husable, hs1stack] using hs
      · simpa [s_rem, if_pos husable, hs1root] using hr
      · simpa [s_rem, if_pos husable, hs1pend] using hp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [s_rem, if_neg husable] using hs1frames
      · simpa [s_rem, if_neg husable] using hs1stack
      · simpa [s_rem, if_neg husable] using hs1root
      · simpa [s_rem, if_neg husable] using hs1pend
  have hremDoc : s_rem.doc = s.doc := by
    by_cases husable : parserCacheUsable pushed1
    · have hEq : s_rem = parserRememberKeyInv A pushed1 [kc] 1 key := by
        simp [s_rem, if_pos husable]
      have hf := parserRememberKeyInv_frame A pushed1 [kc] 1 key
      rw [hEq, hf.1, hs1doc]
    · have hEq : s_rem = pushed1 := by simp [s_rem, if_neg husable]
      rw [hEq, hs1doc]
  have hremN : s_rem.n = s.n := by
    by_cases husable : parserCacheUsable pushed1
    · have hEq : s_rem = parserRememberKeyInv A pushed1 [kc] 1 key := by
        simp [s_rem, if_pos husable]
      have hf := parserRememberKeyInv_frame A pushed1 [kc] 1 key
      rw [hEq, hf.2.1, hs1n]
    · have hEq : s_rem = pushed1 := by simp [s_rem, if_neg husable]
      rw [hEq, hs1n]
  have hremHeap : ∀ x c, pushed1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c', s_rem.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    intro x c hx
    by_cases husable : parserCacheUsable pushed1
    · have hEq : s_rem = parserRememberKeyInv A pushed1 [kc] 1 key := by
        simp [s_rem, if_pos husable]
      rw [hEq]
      exact parserRememberKeyInv_heapObj (A := A) (s := pushed1)
        (bytes := [kc]) (len := 1) (obj := key) x c hx
    · have hEq : s_rem = pushed1 := by simp [s_rem, if_neg husable]
      rw [hEq]
      exact ⟨c, hx, rfl⟩
  have hremContent : ParserKeyCacheContent s_rem := by
    by_cases husable : parserCacheUsable pushed1
    · have hEq : s_rem = parserRememberKeyInv A pushed1 [kc] 1 key := by
        simp [s_rem, if_pos husable]
      rw [hEq]
      exact parserRememberKeyInv_keyCacheContent_local (S := S) (A := A)
        (s := pushed1) (bytes := [kc]) (len := 1) (obj := key)
        hA hinv1 hcontent1 hdec
    · have hEq : s_rem = pushed1 := by simp [s_rem, if_neg husable]
      rw [hEq]
      exact hcontent1
  have hle : s.i + 3 ≤ s_rem.n := by
    rw [hremN]
    omega
  have hsKeyInv : ParserInv S sKey' :=
    ParserInv.set_i hremInv hle
  have hsKeyContent : ParserKeyCacheContent sKey' :=
    parserKeyCacheContent_set_i hremContent
  have hcellRem : CellIs s_rem.snk.base.refs.inv key (.str ps) :=
    cellIs_of_heap_obj_pres (inv := pushed1.snk.base.refs.inv)
      (inv' := s_rem.snk.base.refs.inv) hremHeap hcell1
  have hcellKey : CellIs sKey'.snk.base.refs.inv key (.str ps) := by
    simpa [sKey'] using hcellRem
  have hvalueKey : ParserValueDenotes S sKey'.mem sKey'.snk (some key)
      (.string [kc.toNat]) :=
    ParserValueDenotes.string key ps [kc.toNat] hcellKey hcp
  have hheapFinal : ∀ x c, s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c', sKey'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    intro x c hx
    rcases hs1heap x c hx with ⟨cA, hlA, hoA⟩
    rcases hremHeap x cA hlA with ⟨cB, hlB, hoB⟩
    refine ⟨cB, ?_, hoB.trans hoA⟩
    simpa [sKey'] using hlB
  have hstackKey : HeapStackPres s sKey' := by
    intro x c hl _
    exact hheapFinal x c hl
  rcases heapStackPres_old_facts (S := S) hinv hOldSub hstackKey with
    ⟨holdIds, holdNoRes, holdPay⟩
  obtain ⟨kp, hstep, hval, hnext⟩ :=
    stringAt_single_ascii (bs := s.doc) (q := s.i) (kc := kc)
      hq0 hq1 hq2 hkc20 hkc80 hkc22 hkc5c
  refine ⟨kp, key, [kc.toNat], hstep, hval, ?_, ?_, holdIds, holdNoRes,
    holdPay, ?_⟩
  · show kp.next = sKey'.i
    rw [hnext]
  · refine ⟨hsKeyInv, hsKeyContent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hstackKey⟩
    · simpa [sKey'] using hremDoc
    · simpa [sKey'] using hremN
    · simpa [sKey'] using hremShape.1
    · simpa [sKey'] using hremShape.2.1
    · simpa [sKey'] using hremShape.2.2.1
    · intro hp
      have hpendEq : sKey'.snk.base.pending = s.snk.base.pending := by
        simpa [sKey'] using hremShape.2.2.2
      rw [hpendEq]
      exact hp
    · exact hvalueKey
    · exact ⟨ps, hcellKey, hcp⟩
  · intro hp
    have hpendEq : sKey'.snk.base.pending = s.snk.base.pending := by
      simpa [sKey'] using hremShape.2.2.2
    rw [hpendEq]
    exact hp

private theorem parserValueDenotes_string_cell {S : Singletons} {m : Mem}
    {st : FusedDomState} {o : ObjId} {cs : List Nat}
    (h : ParserValueDenotes S m st (some o) (.string cs)) :
    ∃ ps : PyStr, CellIs st.base.refs.inv o (.str ps) ∧ ps.codePoints = cs := by
  rcases parserValueDenotes_string_slot h with ⟨o', ps, hslot, hcell, hcp⟩
  injection hslot with hEq
  refine ⟨ps, ?_, hcp⟩
  rw [hEq]
  exact hcell

private theorem list_append_some_ne_append_none {l : List (Option ObjId)}
    {x : ObjId} : l ++ [some x] ≠ l ++ [none] := by
  intro h
  have hlast := congrArg (fun z : List (Option ObjId) => z.getLast?) h
  have h' : (some x : Option (Option ObjId)) = some none := by
    simpa [List.getLast?_append] using hlast
  cases h'

/-- Successful string fallback of the object key phase, split into a real key
push and a deferred-failure placeholder push. -/
private def StringFallbackOk (S : Singletons) (s t : ParserState) : Prop :=
  ∃ kp : ModelFused.Parsed s.i,
    ModelFused.stringAt s.doc s.i = .done kp ∧
      kp.next = t.i ∧
      ( (∃ keyObj cs, kp.value = .string cs ∧
          ParserValueDenotes S t.mem t.snk (some keyObj) (.string cs) ∧
          ParserRootSlot t.snk (some keyObj) ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none) ∧
          t.snk.base.frames = s.snk.base.frames ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [some keyObj]) ∧
          t.snk.base.refs.root =
            (if s.snk.base.frames = [] then some keyObj
             else s.snk.base.refs.root)) ∨
        (∃ cs, kp.value = .string cs ∧
          t.snk.base.pending ≠ none ∧
          t.snk.base.frames = markLastFailed s.snk.base.frames ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [none]) ∧
          t.snk.base.refs.root =
            (if s.snk.base.frames = [] then none else s.snk.base.refs.root) ∧
          ∃ slot, ParserRootSlot t.snk slot ∧ slot = none) ) ∧
      ParserInv S t ∧ ParserKeyCacheContent t ∧
      t.doc = s.doc ∧ t.n = s.n ∧ HeapStackPres s t

private theorem parseString_fallback_ok {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s t : ParserState} (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s)
    (hstrKC : StringKeyCachePres S A E)
    (h : (sourceFullInvOps S A E hA hL hU).ops.parseString s true = .ok t) :
    StringFallbackOk S s t := by
  have hd := parseStringSource_adapter_denotation (S := S) (A := A) (E := E)
    hA hL hU hinv true hcontent (.ok t) h
  rcases hd with ⟨hspec, hden⟩
  have hsrc : parseStringSource (sourceStringEffects S A E) s true = .ok t := by
    simpa [sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using h
  have hcontentT : ParserKeyCacheContent t := by
    have hm := hstrKC (s := s) (cacheKeys := true) (r := .ok t)
      hinv hcontent hsrc
    simpa using hm
  have hshape := parseStringSource_stack_shape (S := S) (A := A) (E := E)
    hA hL (parseStringEffects_realization hA hL hU)
    (effects := sourceStringEffects S A E) hinv true
  rw [hsrc] at hshape
  rcases hshape with ⟨slotS, hrootS, hstackS, hrootEqS, hframeS, hfinalS⟩
  have hstackPres : HeapStackPres s t := heapStackPres_of_heapFinalPres hfinalS
  cases hstep : ModelFused.stringAt s.doc s.i with
  | done p =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
      rcases hden with ⟨hstrVal, hti, -, htdoc, htn, -, -, -, hinvT,
        slot, hrootSlot, hvalslot⟩
      obtain ⟨cs0, hpval⟩ := hstrVal
      have hslotEq : slot = slotS := parserRootSlot_unique hrootSlot hrootS
      refine ⟨p, hstep, hti.symm, ?_, hinvT, hcontentT, htdoc, htn, hstackPres⟩
      cases hvalslot with
      | inl hval =>
          have hvalStr : ParserValueDenotes S t.mem t.snk slot (.string cs0) := by
            rwa [hpval] at hval
          rcases parserValueDenotes_string_slot hvalStr with
            ⟨keyObj, ps, hslotSome, hcell, hcp⟩
          have hvalSome : ParserValueDenotes S t.mem t.snk (some keyObj)
              (.string cs0) := by
            rwa [hslotSome] at hvalStr
          have hslotS : slotS = some keyObj := hslotEq.symm.trans hslotSome
          have hrootSome : ParserRootSlot t.snk (some keyObj) := by
            simpa [hslotS] using hrootS
          have hpendingImp : s.snk.base.pending ≠ none →
              t.snk.base.pending ≠ none :=
            parseStringSource_ok_pending (sourceStringEffects S A E)
              (parseStringEffects_realization hA hL hU) s hinv hsrc
          left
          refine ⟨keyObj, cs0, hpval, hvalSome, hrootSome, hpendingImp, ?_, ?_, ?_⟩
          · simpa [hslotS] using hframeS
          · simpa [hslotS] using hstackS
          · simpa [hslotS] using hrootEqS
      | inr hnull =>
          rcases hnull with ⟨hslotNone, hpending⟩
          have hslotS : slotS = none := hslotEq.symm.trans hslotNone
          right
          have hrootNone : ∃ slot, ParserRootSlot t.snk slot ∧ slot = none :=
            ⟨slot, hrootSlot, hslotNone⟩
          refine ⟨cs0, hpval, hpending, ?_, ?_, ?_, hrootNone⟩
          · simpa [hslotS] using hframeS
          · simpa [hslotS] using hstackS
          · simpa [hslotS] using hrootEqS
  | bad rr =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
  | depth o =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
  | exhausted =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden

/-- Disjunctive key-phase agreement over the carried old-id carrier: the model
string step is `.done`, and the source pushed either a real cached/parsed key
(`ObjectKeyPushedInv`) or the deferred-failure placeholder
(`ObjectKeyPlaceholderInv`). -/
def ObjectKeyOkAgreement (S : Singletons) (s sKey : ParserState)
    (old : List ObjId) : Prop :=
  ∃ kp : ModelFused.Parsed s.i,
    ModelFused.stringAt s.doc s.i = .done kp ∧
      kp.next = sKey.i ∧
      ( (∃ keyObj cs, kp.value = .string cs ∧
          ObjectKeyPushedInv S s sKey keyObj cs) ∨
        (∃ cs, kp.value = .string cs ∧
          ObjectKeyPlaceholderInv S s sKey) ) ∧
      HeapIdsPres s sKey old ∧
      HeapNoResurrectionOn s sKey old ∧
      HeapPayloadPreservedOn s sKey old

private theorem StringFallbackOk.agreement {S : Singletons} {s sKey : ParserState}
    {old : List ObjId}
    (hinv : ParserInv S s)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hframes : s.snk.base.frames ≠ [])
    (hres : StringFallbackOk S s sKey) :
    ObjectKeyOkAgreement S s sKey old := by
  rcases hres with ⟨kp, hstep, hnext, hdisj, hinvT, hcontentT, htdoc, htn, hstack⟩
  rcases heapStackPres_old_facts (S := S) hinv hOldSub hstack with
    ⟨holdIds, holdNoRes, holdPay⟩
  refine ⟨kp, hstep, hnext, ?_, holdIds, holdNoRes, holdPay⟩
  rcases hdisj with hreal | hph
  · left
    rcases hreal with ⟨keyObj, cs, hpval, hval, hroot, hpend, hfr, hstk, hrt⟩
    have hfn := hframes
    have hstackEq : sKey.snk.base.refs.stack =
        s.snk.base.refs.stack ++ [some keyObj] := by
      rw [hstk, if_neg hfn]
    have hrootEq : sKey.snk.base.refs.root = s.snk.base.refs.root := by
      rw [hrt, if_neg hfn]
    rcases parserValueDenotes_string_cell hval with ⟨ps, hcell, hcp⟩
    refine ⟨keyObj, cs, hpval, ?_⟩
    exact ⟨hinvT, hcontentT, htdoc, htn, hfr, hstackEq, hrootEq, hpend,
      hval, ⟨ps, hcell, hcp⟩, hstack⟩
  · right
    rcases hph with ⟨cs, hpval, hpend, hfr, hstk, hrt, hrootNone⟩
    have hfn := hframes
    have hfrEq : sKey.snk.base.frames =
        (if s.snk.base.frames = [] then [] else markLastFailed s.snk.base.frames) := by
      rw [hfr, if_neg hfn]
    exact ⟨cs, hpval,
      ⟨hinvT, hcontentT, htdoc, htn, hfrEq, hstk, hrt, hpend, hstack⟩⟩

/-- Disjunctive key-phase agreement for `parseObjectKeyInv`: fast cache hits,
cache misses and non-fast keys all land in the two source push shapes. -/
theorem parseObjectKeyInv_ok_agreement {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s sKey : ParserState} {old : List ObjId}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hframes : s.snk.base.frames ≠ [])
    (hstrKC : StringKeyCachePres S A E)
    (h : parseObjectKeyInv (sourceFullInvOps S A E hA hL hU) s = .ok sKey) :
    ObjectKeyOkAgreement S s sKey old := by
  have hraw := h
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · cases hb : s.doc[s.i + 1]? with
    | none =>
        have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
            .ok sKey := by
          have hh := hraw
          unfold parseObjectKeyInv at hh
          dsimp only at hh
          rw [if_pos hcond] at hh
          rw [hb] at hh
          dsimp only at hh
          exact hh
        have hres := parseString_fallback_ok (S := S) (A := A) (E := E)
          hA hL hU hinv hcontent hstrKC h'
        exact StringFallbackOk.agreement hinv hOldSub hframes hres
    | some kc =>
        by_cases hkcCond : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · cases hlook : keyCacheLookup s.keyCache [kc] 1 with
          | mk opt kc' =>
              cases opt with
              | none =>
                  let s_lookup : ParserState := { s with keyCache := kc' }
                  have hparseSL :
                      (sourceFullInvOps S A E hA hL hU).ops.parseString
                        s_lookup true = .ok sKey := by
                    have hh := hraw
                    unfold parseObjectKeyInv at hh
                    dsimp only at hh
                    rw [if_pos hcond] at hh
                    rw [hb] at hh
                    dsimp only at hh
                    rw [if_pos hkcCond] at hh
                    rw [hlook] at hh
                    dsimp only at hh
                    simpa [s_lookup] using hh
                  have hkl := keyCacheLookupInv_contract (S := S) (s := s)
                    hinv [kc] 1 (by simp)
                  dsimp only [keyCacheLookupInv] at hkl
                  obtain ⟨hinv_lk, hsingle_lk, htable_lk, -, -, -, -⟩ := hkl
                  have hsLookupEq : s_lookup =
                      { s with keyCache :=
                        (keyCacheLookup s.keyCache [kc] 1).2 } := by
                    simp [s_lookup, hlook]
                  have hinvSL : ParserInv S s_lookup := by
                    rw [hsLookupEq]
                    exact hinv_lk
                  have hsingleSL : s_lookup.keyCache.single =
                      s.keyCache.single := by
                    rw [hsLookupEq]
                    exact hsingle_lk
                  have htableSL : s_lookup.keyCache.table =
                      s.keyCache.table := by
                    rw [hsLookupEq]
                    exact htable_lk
                  have hcontentSL : ParserKeyCacheContent s_lookup :=
                    parserKeyCacheContent_of_frame (s := s) (t := s_lookup)
                      hsingleSL htableSL (by rfl) hcontent
                  have hresSL := parseString_fallback_ok (S := S) (A := A)
                    (E := E) hA hL hU hinvSL hcontentSL hstrKC hparseSL
                  have hresS : StringFallbackOk S s sKey := by
                    unfold StringFallbackOk HeapStackPres at hresSL ⊢
                    simpa [s_lookup] using hresSL
                  exact StringFallbackOk.agreement hinv hOldSub hframes hresS
              | some key =>
                  have hlkEq := keyCacheLookup_single_eq (kc := s.keyCache)
                    (b := kc) hcond.1 (by omega)
                  have hsingle : s.keyCache.single.getD kc.toNat none = some key := by
                    rw [hlkEq] at hlook
                    cases hs : s.keyCache.single.getD kc.toNat none with
                    | none =>
                        rw [hs] at hlook
                        simp at hlook
                    | some obj =>
                        rw [hs] at hlook
                        simp only [Prod.mk.injEq, Option.some.injEq] at hlook
                        rw [hlook.1]
                  rcases parseObjectKeyInv_fast_hit_pushed (S := S) (A := A)
                    (E := E) hA hL hU hinv hcontent hOldSub hframes
                    hcond.1 hcond.2.1 hcond.2.2.1 hb hcond.2.2.2
                    hkcCond.1 hkcCond.2.1 hkcCond.2.2.1 hkcCond.2.2.2
                    hsingle hraw with
                    ⟨kp, keyObj, cs, hstep, hpval, hnext, hpushed,
                      holdIds, holdNoRes, holdPay, -⟩
                  refine ⟨kp, hstep, hnext, ?_, holdIds, holdNoRes, holdPay⟩
                  exact Or.inl ⟨keyObj, cs, hpval, hpushed⟩
        · have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
              .ok sKey := by
            have hh := hraw
            unfold parseObjectKeyInv at hh
            dsimp only at hh
            rw [if_pos hcond] at hh
            rw [hb] at hh
            dsimp only at hh
            rw [if_neg hkcCond] at hh
            exact hh
          have hres := parseString_fallback_ok (S := S) (A := A) (E := E)
            hA hL hU hinv hcontent hstrKC h'
          exact StringFallbackOk.agreement hinv hOldSub hframes hres
  · have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
        .ok sKey := by
      have hh := hraw
      unfold parseObjectKeyInv at hh
      dsimp only at hh
      rw [if_neg hcond] at hh
      exact hh
    have hres := parseString_fallback_ok (S := S) (A := A) (E := E)
      hA hL hU hinv hcontent hstrKC h'
    exact StringFallbackOk.agreement hinv hOldSub hframes hres

/-- Real key-push agreement: under a nonempty frame and the real-push stack
condition, the key phase pushes a real key object. -/
theorem parseObjectKeyInv_ok_real {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s sKey : ParserState} {old : List ObjId}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hframes : s.snk.base.frames ≠ [])
    (hstrKC : StringKeyCachePres S A E)
    (hstackSome : ∃ keyObj : ObjId,
      sKey.snk.base.refs.stack = s.snk.base.refs.stack ++ [some keyObj])
    (h : parseObjectKeyInv (sourceFullInvOps S A E hA hL hU) s = .ok sKey) :
    ∃ kp : ModelFused.Parsed s.i, ∃ keyObj : ObjId, ∃ cs : List Nat,
      ModelFused.stringAt s.doc s.i = .done kp ∧
        kp.value = .string cs ∧ kp.next = sKey.i ∧
        ObjectKeyPushedInv S s sKey keyObj cs ∧
        HeapIdsPres s sKey old ∧
        HeapNoResurrectionOn s sKey old ∧
        HeapPayloadPreservedOn s sKey old ∧
        (s.snk.base.pending ≠ none → sKey.snk.base.pending ≠ none) := by
  rcases parseObjectKeyInv_ok_agreement (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent hOldSub hframes hstrKC h with
    ⟨kp, hstep, hnext, hdisj, holdIds, holdNoRes, holdPay⟩
  rcases hdisj with hreal | hph
  · rcases hreal with ⟨keyObj, cs, hpval, hpushed⟩
    refine ⟨kp, keyObj, cs, hstep, hpval, hnext, hpushed,
      holdIds, holdNoRes, holdPay, ?_⟩
    rcases hpushed with ⟨-, -, -, -, -, -, -, hpendImp, -, -, -⟩
    intro hp
    exact hpendImp hp
  · exfalso
    rcases hph with ⟨cs, hpval, hphInv⟩
    rcases hphInv with ⟨-, -, -, -, -, hstk, -, -, -⟩
    rcases hstackSome with ⟨keyObj, hstkSome⟩
    have hfn := hframes
    have hstkNone : sKey.snk.base.refs.stack =
        s.snk.base.refs.stack ++ [none] := by
      rw [hstk, if_neg hfn]
    exact list_append_some_ne_append_none (l := s.snk.base.refs.stack)
      (x := keyObj) (hstkSome.symm.trans hstkNone)

/-- Deferred-failure placeholder agreement: under the placeholder stack
condition the key phase pushed the null placeholder and marked the frame failed. -/
theorem parseObjectKeyInv_ok_placeholder {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s sKey : ParserState} {old : List ObjId}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hframes : s.snk.base.frames ≠ [])
    (hstrKC : StringKeyCachePres S A E)
    (hstackNone : sKey.snk.base.refs.stack =
      s.snk.base.refs.stack ++ [none])
    (h : parseObjectKeyInv (sourceFullInvOps S A E hA hL hU) s = .ok sKey) :
    ∃ kp : ModelFused.Parsed s.i, ∃ cs : List Nat,
      ModelFused.stringAt s.doc s.i = .done kp ∧
        kp.value = .string cs ∧ kp.next = sKey.i ∧
        ObjectKeyPlaceholderInv S s sKey ∧
        HeapIdsPres s sKey old ∧
        HeapNoResurrectionOn s sKey old ∧
        HeapPayloadPreservedOn s sKey old := by
  rcases parseObjectKeyInv_ok_agreement (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent hOldSub hframes hstrKC h with
    ⟨kp, hstep, hnext, hdisj, holdIds, holdNoRes, holdPay⟩
  rcases hdisj with hreal | hph
  · exfalso
    rcases hreal with ⟨keyObj, cs, hpval, hpushed⟩
    rcases hpushed with ⟨-, -, -, -, -, hstk, -, -, -, -, -⟩
    have hfn := hframes
    have hstkSome : sKey.snk.base.refs.stack =
        s.snk.base.refs.stack ++ [some keyObj] := hstk
    exact list_append_some_ne_append_none (l := s.snk.base.refs.stack)
      (x := keyObj) (hstkSome.symm.trans hstackNone)
  · rcases hph with ⟨cs, hpval, hphInv⟩
    exact ⟨kp, cs, hstep, hpval, hnext, hphInv, holdIds, holdNoRes, holdPay⟩

/-! ## String leaf never returns a depth verdict -/

private theorem step_map_ne_depth {α β : Type} (f : α → β) {s : ModelFused.Step α}
    {o : Nat} (h : s ≠ .depth o) :
    ModelFused.Step.map f s ≠ .depth o := by
  intro hh
  cases s with
  | done a => simp [ModelFused.Step.map] at hh
  | bad r => simp [ModelFused.Step.map] at hh
  | depth o' => exact h (by simpa [ModelFused.Step.map] using hh)
  | exhausted => simp [ModelFused.Step.map] at hh

private theorem hex4At_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k cp idx : Nat), ModelFused.hex4At bs q qpos k cp idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro cp idx h
      unfold ModelFused.hex4At at h
      cases h
  | succ k ih =>
      intro cp idx h
      unfold ModelFused.hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

private theorem hex4LowAt_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k lo idx : Nat), ModelFused.hex4LowAt bs q qpos k lo idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro lo idx h
      unfold ModelFused.hex4LowAt at h
      cases h
  | succ k ih =>
      intro lo idx h
      unfold ModelFused.hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

private theorem escapeAt_ne_depth (bs : Bytes) (q qpos : Nat) (e : UInt8)
    (o : Nat) : ModelFused.escapeAt bs q qpos e ≠ .depth o := by
  intro h
  unfold ModelFused.escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · cases h
                    · exact absurd (by assumption)
                        (hex4LowAt_ne_depth bs q qpos _ 4 0 _)
                    · cases h
        · split at h
          · cases h
          · cases h
      · cases h
      · exact absurd (by assumption)
          (hex4At_ne_depth bs q qpos _ 4 0 (qpos + 2))
      · cases h
    · cases h

private theorem decodeEscapedFrom_ne_depth (bs : Bytes) (q close : Nat) (o : Nat) :
    ∀ (i fuel : Nat), ModelFused.decodeEscapedFrom bs q close i fuel ≠ .depth o := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold ModelFused.decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold ModelFused.decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact step_map_ne_depth _ (ih _) h
                · cases h
                · exact absurd (by assumption)
                    (escapeAt_ne_depth bs q i _ _)
                · cases h
            · split at h
              · exact step_map_ne_depth _ (ih (i + 1)) h
              · split at h
                · exact step_map_ne_depth _ (ih _) h
                · cases h

private theorem decodeEscaped_ne_depth (bs : Bytes) (q bodyStart close : Nat)
    (o : Nat) : ModelFused.decodeEscaped bs q bodyStart close ≠ .depth o := by
  intro h
  unfold ModelFused.decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h
  · rename_i _st o' hd
    exact absurd hd
      (decodeEscapedFrom_ne_depth bs q close o' bodyStart (close - bodyStart))
  · cases h

private theorem stringAt_ne_depth (bs : Bytes) (q : Nat) (o : Nat) :
    ModelFused.stringAt bs q ≠ .depth o := by
  intro h
  unfold ModelFused.stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
      · exact absurd (by assumption)
          (decodeEscaped_ne_depth bs q (q + 1) close _)
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h

/-! ## Refused key-phase agreement -/

private theorem parseString_fallback_refused {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s t : ParserState} (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s)
    (h : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
      .error t .refused) :
    ∃ rr : ModelFused.Refusal,
      ModelFused.stringAt s.doc s.i = .bad rr ∧
        t.refusal = parserRefusalOfModel s rr ∧
        t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t := by
  have hd := parseStringSource_adapter_denotation (S := S) (A := A) (E := E)
    hA hL hU hinv true hcontent (.error t .refused) h
  rcases hd with ⟨hspec, hden⟩
  have hinvT : ParserInv S t := hspec.composed.inv
  cases hstep : ModelFused.stringAt s.doc s.i with
  | bad rr =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
      rcases hden with ⟨-, href, hdoc, hn, -, -, -⟩
      exact ⟨rr, rfl, href, hdoc, hn, hinvT⟩
  | done p =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
  | depth o =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden
      exact absurd hstep (stringAt_ne_depth s.doc s.i o)
  | exhausted =>
      rw [hstep] at hden
      simp only [ParseStringOutcomeDenotes] at hden

/-- Refused `parseObjectKeyInv`: a model `stringAt` refusal with the mapped
source refusal record. -/
theorem parseObjectKeyInv_refused_agreement {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s t : ParserState} (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s)
    (h : parseObjectKeyInv (sourceFullInvOps S A E hA hL hU) s =
      .error t .refused) :
    ∃ rr : ModelFused.Refusal,
      ModelFused.stringAt s.doc s.i = .bad rr ∧
        t.refusal = parserRefusalOfModel s rr ∧
        t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t := by
  have hraw := h
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · cases hb : s.doc[s.i + 1]? with
    | none =>
        have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
            .error t .refused := by
          have hh := hraw
          unfold parseObjectKeyInv at hh
          dsimp only at hh
          rw [if_pos hcond] at hh
          rw [hb] at hh
          dsimp only at hh
          exact hh
        exact parseString_fallback_refused (S := S) (A := A) (E := E)
          hA hL hU hinv hcontent h'
    | some kc =>
        by_cases hkcCond : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · cases hlook : keyCacheLookup s.keyCache [kc] 1 with
          | mk opt kc' =>
              cases opt with
              | none =>
                  let s_lookup : ParserState := { s with keyCache := kc' }
                  have hparseSL :
                      (sourceFullInvOps S A E hA hL hU).ops.parseString
                        s_lookup true = .error t .refused := by
                    have hh := hraw
                    unfold parseObjectKeyInv at hh
                    dsimp only at hh
                    rw [if_pos hcond] at hh
                    rw [hb] at hh
                    dsimp only at hh
                    rw [if_pos hkcCond] at hh
                    rw [hlook] at hh
                    dsimp only at hh
                    simpa [s_lookup] using hh
                  have hkl := keyCacheLookupInv_contract (S := S) (s := s)
                    hinv [kc] 1 (by simp)
                  dsimp only [keyCacheLookupInv] at hkl
                  obtain ⟨hinv_lk, hsingle_lk, htable_lk, -, -, -, -⟩ := hkl
                  have hsLookupEq : s_lookup =
                      { s with keyCache :=
                        (keyCacheLookup s.keyCache [kc] 1).2 } := by
                    simp [s_lookup, hlook]
                  have hinvSL : ParserInv S s_lookup := by
                    rw [hsLookupEq]
                    exact hinv_lk
                  have hsingleSL : s_lookup.keyCache.single =
                      s.keyCache.single := by
                    rw [hsLookupEq]
                    exact hsingle_lk
                  have htableSL : s_lookup.keyCache.table =
                      s.keyCache.table := by
                    rw [hsLookupEq]
                    exact htable_lk
                  have hcontentSL : ParserKeyCacheContent s_lookup :=
                    parserKeyCacheContent_of_frame (s := s) (t := s_lookup)
                      hsingleSL htableSL (by rfl) hcontent
                  have hresSL := parseString_fallback_refused
                    (S := S) (A := A) (E := E) hA hL hU hinvSL hcontentSL
                    hparseSL
                  rcases hresSL with ⟨rr, hstep, href, hdoc, hn, hinvT⟩
                  refine ⟨rr, ?_, ?_, ?_, ?_, hinvT⟩
                  · simpa [s_lookup] using hstep
                  · simpa [s_lookup, parserRefusalOfModel] using href
                  · simpa [s_lookup] using hdoc
                  · simpa [s_lookup] using hn
              | some key =>
                  cases hp : sinkPushCachedCall
                      (sourceFullInvOps S A E hA hL hU).A
                      { s with keyCache := kc' } key with
                  | mk pushed1 pres =>
                      cases pres with
                      | error e =>
                          have hh := hraw
                          unfold parseObjectKeyInv at hh
                          dsimp only at hh
                          rw [if_pos hcond] at hh
                          rw [hb] at hh
                          dsimp only at hh
                          rw [if_pos hkcCond] at hh
                          rw [hlook] at hh
                          dsimp only at hh
                          rw [hp] at hh
                          dsimp only at hh
                          injection hh with _ herr
                          exact absurd herr (ScanError.ofFail_ne_refused e)
                      | ok u =>
                          cases u
                          have hh := hraw
                          unfold parseObjectKeyInv at hh
                          dsimp only at hh
                          rw [if_pos hcond] at hh
                          rw [hb] at hh
                          dsimp only at hh
                          rw [if_pos hkcCond] at hh
                          rw [hlook] at hh
                          dsimp only at hh
                          rw [hp] at hh
                          dsimp only at hh
                          by_cases husable : parserCacheUsable pushed1
                          · rw [if_pos husable] at hh
                            cases hh
                          · rw [if_neg husable] at hh
                            cases hh
        · have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
              .error t .refused := by
            have hh := hraw
            unfold parseObjectKeyInv at hh
            dsimp only at hh
            rw [if_pos hcond] at hh
            rw [hb] at hh
            dsimp only at hh
            rw [if_neg hkcCond] at hh
            exact hh
          exact parseString_fallback_refused (S := S) (A := A) (E := E)
            hA hL hU hinv hcontent h'
  · have h' : (sourceFullInvOps S A E hA hL hU).ops.parseString s true =
        .error t .refused := by
      have hh := hraw
      unfold parseObjectKeyInv at hh
      dsimp only at hh
      rw [if_neg hcond] at hh
      exact hh
    exact parseString_fallback_refused (S := S) (A := A) (E := E)
      hA hL hU hinv hcontent h'

end Zjson.ParserProof.FusedRefinement
