/-
Container `afterValue` simulation helpers for the fused parser agreement.

This module builds on `ParserLoopSimDefs`:

* the empty-array/empty-object value steps are promoted from the existing
  `ParseValueStepDenotes` relation to the full `ValueStepFull` step relation,
  including the frame/stack/root/heap/pending shape and key-cache-content
  preservation;
* the nested container branches carry full-shape loop/aux simulation
  predicates and prove the auxiliary-step and `afterValue` container
  transitions without an unproved container-agreement premise.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserLoopSimDefs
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
open Zjson.ParserProof.ModelFused

/-- Key-cache-content preservation for all successful value-step outcomes. -/
def ValueStepKeyCache (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t => ParserKeyCacheContent t
  | .error _ _ => True
  | .outOfFuel _ => True

/-- Full step agreement plus key-cache content on successful outcomes. -/
def ValueStepFullK (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  ValueStepFull S s r step ∧ ValueStepKeyCache r

/-! ## Local state and model-step extensionality helpers -/

private theorem parserState_eq_of {s t : ParserState}
    (hd : s.doc = t.doc) (hn : s.n = t.n) (hi : s.i = t.i)
    (hsnk : s.snk = t.snk) (hmem : s.mem = t.mem)
    (hsaw : s.sawHigh = t.sawHigh) (href : s.refusal = t.refusal)
    (hcache : s.cacheOn = t.cacheOn) (hkc : s.keyCache = t.keyCache) :
    s = t := by
  cases s
  cases t
  simp_all

private theorem parsed_ext' {src : Nat} {a b : ModelFused.Parsed src}
    (hv : a.value = b.value) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨av, an, ap⟩
  rcases b with ⟨bv, bn, bp⟩
  simp only at hv hn
  cases hv
  cases hn
  rfl

private theorem elemsTail_ext {src : Nat} {a b : ModelFused.ElemsTail src}
    (hv : a.values = b.values) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨av, an, am⟩
  rcases b with ⟨bv, bn, bm⟩
  simp only at hv hn
  cases hv
  cases hn
  rfl

private theorem membersTail_ext {src : Nat} {a b : ModelFused.MembersTail src}
    (hv : a.members = b.members) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨av, an, am⟩
  rcases b with ⟨bv, bn, bm⟩
  simp only at hv hn
  cases hv
  cases hn
  rfl

private theorem maxDepth_eq_sinkMaxDepth :
    ModelFused.maxDepth = sinkMaxDepth := rfl

/-! ## Whitespace scan agreement and key-cache content framing -/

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

private theorem openState_frame (s : ParserState) :
    (openState s).doc = s.doc ∧ (openState s).n = s.n ∧
      (openState s).snk = s.snk ∧ (openState s).mem = s.mem ∧
      (openState s).sawHigh = s.sawHigh ∧
      (openState s).refusal = s.refusal ∧
      (openState s).cacheOn = s.cacheOn ∧
      (openState s).keyCache = s.keyCache := by
  unfold openState
  simpa using parserSkipWs_frame { s with i := s.i + 1 }

private theorem openState_i_eq_skipFrom {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    (openState s).i = skipFrom s.doc (s.i + 1) := by
  unfold openState
  have hle : s.i + 1 ≤ s.n := by omega
  have hsize : s.n = s.doc.size := hinv.docShape
  have hskip := parserSkipWs_i_eq_skipFrom (s := { s with i := s.i + 1 })
    (by simpa using hle) (by simpa using hsize)
  simpa using hskip

private theorem openState_eq_set_i {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (hlt : s.i < s.n) :
    openState s = { s with i := skipFrom s.doc (s.i + 1) } := by
  let t : ParserState := { s with i := skipFrom s.doc (s.i + 1) }
  have hfr := openState_frame s
  have hi := openState_i_eq_skipFrom hinv hlt
  exact parserState_eq_of
    (by simpa [t] using hfr.1)
    (by simpa [t] using hfr.2.1)
    (by simpa [t] using hi)
    (by simpa [t] using hfr.2.2.1)
    (by simpa [t] using hfr.2.2.2.1)
    (by simpa [t] using hfr.2.2.2.2.1)
    (by simpa [t] using hfr.2.2.2.2.2.1)
    (by simpa [t] using hfr.2.2.2.2.2.2.1)
    (by simpa [t] using hfr.2.2.2.2.2.2.2)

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

/-! ## Fused push framing facts -/

private theorem FusedEnsureDenotes_ok_refs {A : AllocOp} {m me : Mem}
    {st es : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .ok es me) :
    es.base.refs = st.base.refs := by
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    rfl
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      rfl
    · rw [if_neg hinl] at h
      try dsimp only at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          simp only [hg] at h
          cases h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              simp only [hs] at h
              cases h
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  simp only [hs] at h
                  cases h
              | some p =>
                  simp only [hs] at h
                  cases h
                  rfl

private theorem FusedEnsureDenotes_ok_pending_pre {A : AllocOp} {m me : Mem}
    {st es : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .ok es me) :
    es.base.pending = st.base.pending := by
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    rfl
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      rfl
    · rw [if_neg hinl] at h
      try dsimp only at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          simp only [hg] at h
          cases h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              simp only [hs] at h
              cases h
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  simp only [hs] at h
                  cases h
              | some p =>
                  simp only [hs] at h
                  cases h
                  rfl

private theorem FusedEnsureDenotes_ok_keyCache_pre {A : AllocOp} {m me : Mem}
    {st es : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .ok es me) :
    es.base.keyCache = st.base.keyCache := by
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    rfl
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      simp [ensureInlineState]
    · rw [if_neg hinl] at h
      try dsimp only at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          simp only [hg] at h
          cases h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              simp only [hs] at h
              cases h
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  simp only [hs] at h
                  cases h
              | some p =>
                  simp only [hs] at h
                  cases h
                  simp [ensureGrowState]

private theorem FusedPushDenotes_ok_stack_shape {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.frames =
        (match value with
         | some _ => st.base.frames
         | none =>
             if st.base.frames = [] then []
             else markLastFailed st.base.frames) ∧
      st'.base.refs.stack =
        (if st.base.frames = [] then st.base.refs.stack
         else st.base.refs.stack ++ [value]) ∧
      st'.base.refs.root =
        (if st.base.frames = [] then value else st.base.refs.root) ∧
      st'.base.refs.inv = st.base.refs.inv := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    refine ⟨?_, ?_, ?_, rfl⟩
    · cases value <;> simp [FusedDomState.setRoot, hf]
    · simp [FusedDomState.setRoot, hf]
    · simp [FusedDomState.setRoot, hf]
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      refine ⟨?_, ?_, ?_, rfl⟩
      · cases value <;> simp [FusedDomState.pushStack, hf]
      · simp [FusedDomState.pushStack, hf]
      · simp [FusedDomState.pushStack, hf]
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases value <;> simp at h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hrefs := FusedEnsureDenotes_ok_refs hE
          have hframes := FusedEnsureDenotes_ok_frames hE
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases value <;> simp [FusedDomState.pushStack, hf, hframes]
          · simp [FusedDomState.pushStack, hf, hrefs]
          · simp [FusedDomState.pushStack, hf, hrefs]
          · simp [FusedDomState.pushStack, hrefs]

private theorem FusedPushDenotes_ok_keyCache_eq {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.keyCache = st.base.keyCache := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    rfl
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      rfl
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases value <;> simp at h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hkc := FusedEnsureDenotes_ok_keyCache_pre hE
          simpa [FusedDomState.pushStack] using hkc

private theorem FusedPushDenotes_ok_pending_pre {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.pending = st.base.pending := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    rfl
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      rfl
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases value <;> cases h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hpend := FusedEnsureDenotes_ok_pending_pre hE
          simpa [FusedDomState.pushStack] using hpend

private theorem markLastFailed_ne_nil_local {frames : List FusedFrame}
    (h : frames ≠ []) : markLastFailed frames ≠ [] := by
  intro heq
  have hlen := markLastFailed_length frames
  rw [heq] at hlen
  have hlen0 : frames.length = 0 := by simpa using hlen.symm
  exact h (List.eq_nil_of_length_eq_zero hlen0)

private theorem FusedPushDenotes_some_ok_rootSlot {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {l : ObjId}
    (h : FusedPushDenotes A E m st (some l) = .ok st' m') :
    ParserRootSlot st' (some l) := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    simp [ParserRootSlot, FusedDomState.setRoot, hf]
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      have hfr : (st.pushStack (some l)).base.frames ≠ [] := by
        simp [FusedDomState.pushStack, pushFrames, hf]
      rw [ParserRootSlot.stack hfr]
      simp [FusedDomState.pushStack]
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hfrE : es.base.frames = st.base.frames :=
            FusedEnsureDenotes_ok_frames hE
          have hfrNe : es.base.frames ≠ [] := by
            simpa [hfrE] using hf
          have hfr : (es.pushStack (some l)).base.frames ≠ [] := by
            simp [FusedDomState.pushStack, pushFrames, hfrNe]
          rw [ParserRootSlot.stack hfr]
          simp [FusedDomState.pushStack]

private theorem FusedPushDenotes_none_ok_rootSlot {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState}
    (h : FusedPushDenotes A E m st none = .ok st' m') :
    ParserRootSlot st' none := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    simp [ParserRootSlot, FusedDomState.setRoot, hf]
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      have hfr : (st.pushStack none).base.frames ≠ [] := by
        unfold FusedDomState.pushStack
        simp only [hf, if_false]
        exact markLastFailed_ne_nil_local hf
      rw [ParserRootSlot.stack hfr]
      simp [FusedDomState.pushStack]
    · rw [if_neg hlt] at h
      cases hE : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [hE] at h
          cases h
      | ok es me =>
          simp only [hE] at h
          cases h
          have hfrE : es.base.frames = st.base.frames :=
            FusedEnsureDenotes_ok_frames hE
          have hfrNe : es.base.frames ≠ [] := by
            simpa [hfrE] using hf
          have hfr : (es.pushStack none).base.frames ≠ [] := by
            unfold FusedDomState.pushStack
            simp only [hfrNe, if_false]
            exact markLastFailed_ne_nil_local hfrNe
          rw [ParserRootSlot.stack hfr]
          simp [FusedDomState.pushStack]

private theorem FusedNoteState_frames (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).frames = st.frames := by
  unfold FusedNoteState
  split <;> rfl

private theorem FusedNoteState_refs_stack (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).refs.stack = st.refs.stack := by
  unfold FusedNoteState
  split <;> rfl

private theorem FusedNoteState_refs_root (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).refs.root = st.refs.root := by
  unfold FusedNoteState
  split <;> rfl

private theorem FusedNoteState_refs_inv (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).refs.inv = st.refs.inv := by
  unfold FusedNoteState
  split <;> rfl

private theorem FusedNoteState_keyCache (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).keyCache = st.keyCache := by
  unfold FusedNoteState
  split <;> rfl

/-- Pushing a built container into a nonempty-DOM receiver preserves the
receiver's heap and key-cache slots when it succeeds. -/
private theorem sinkPushBuiltCall_ok_inv_key {A : AllocOp} {E : Env}
    {s t : ParserState} {built : Except Fail ObjId}
    (h : sinkPushBuiltCall A E s built = (t, .ok ())) :
    t.snk.base.refs.inv = s.snk.base.refs.inv ∧
      t.snk.base.keyCache = s.snk.base.keyCache ∧
      t.keyCache = s.keyCache := by
  cases built with
  | ok o =>
      cases hpush : FusedPushDenotes A E s.mem s.snk (some o) with
      | ok st' m' =>
          have hcall : sinkPushBuiltCall A E s (.ok o) =
              ({ s with snk := st', mem := m' },
                (Except.ok () : Except Fail Unit)) := by
            rw [parserDom_sinkPushBuiltCall_ok_eq A E s o, hpush]
          rw [hcall] at h
          cases h
          have hshape := FusedPushDenotes_ok_stack_shape hpush
          have hkc := FusedPushDenotes_ok_keyCache_eq hpush
          exact ⟨hshape.2.2.2, hkc, rfl⟩
          | error e st' m' =>
              have hcall : sinkPushBuiltCall A E s (.ok o) =
                  ({ s with snk := st', mem := m' },
                   (Except.error e : Except Fail Unit)) := by
                rw [parserDom_sinkPushBuiltCall_ok_eq A E s o, hpush]
              rw [hcall] at h
              cases h
  | error e0 =>
      cases hpush : FusedPushDenotes A E s.mem
          ({ s.snk with base := FusedNoteState s.snk.base e0 }) none with
      | ok st' m' =>
          have hcall := parserDom_sinkPushBuiltCall_errorBuilt_ok
            A E s e0 st' m' hpush
          rw [hcall] at h
          cases h
          have hshape := FusedPushDenotes_ok_stack_shape hpush
          have hkc := FusedPushDenotes_ok_keyCache_eq hpush
          refine ⟨?_, ?_, rfl⟩
          · simpa [FusedNoteState_refs_inv] using hshape.2.2.2
          · simpa [FusedNoteState_keyCache] using hkc
      | error e2 st' m' =>
          have hcall := parserDom_sinkPushBuiltCall_errorBuilt_error
            A E s e0 e2 st' m' hpush
          rw [hcall] at h
          cases h

/-- Full post-state shape of a successful `sinkPushBuiltCall`. -/
private theorem sinkPushBuiltCall_ok_shape {A : AllocOp} {E : Env}
    {s t : ParserState} {built : Except Fail ObjId}
    (h : sinkPushBuiltCall A E s built = (t, .ok ())) :
    ∃ slot : Option ObjId,
      (match built with
       | .ok o => slot = some o
       | .error _ => slot = none) ∧
      ParserRootSlot t.snk slot ∧
      t.snk.base.frames = pushFrames s.snk.base.frames slot ∧
      t.snk.base.refs.stack =
        (if s.snk.base.frames = [] then s.snk.base.refs.stack
         else s.snk.base.refs.stack ++ [slot]) ∧
      t.snk.base.refs.root =
        (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
      t.snk.base.refs.inv = s.snk.base.refs.inv ∧
      t.snk.base.keyCache = s.snk.base.keyCache ∧
      (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none) ∧
      (match built with
       | .ok _ => True
       | .error _ => t.snk.base.pending ≠ none) ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i := by
  cases built with
  | ok o =>
      cases hpush : FusedPushDenotes A E s.mem s.snk (some o) with
      | ok st' m' =>
          have hcall : sinkPushBuiltCall A E s (.ok o) =
              ({ s with snk := st', mem := m' },
                (Except.ok () : Except Fail Unit)) := by
            rw [parserDom_sinkPushBuiltCall_ok_eq A E s o, hpush]
          rw [hcall] at h
          cases h
          have hshape := FusedPushDenotes_ok_stack_shape hpush
          rcases hshape with ⟨hfr, hstk, hroot, hinv⟩
          have hkc := FusedPushDenotes_ok_keyCache_eq hpush
          have hpend := FusedPushDenotes_ok_pending_pre hpush
          have hrootSlot := FusedPushDenotes_some_ok_rootSlot hpush
          refine ⟨some o, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa using hrootSlot
          · simpa [pushFrames] using hfr
          · simpa using hstk
          · simpa using hroot
          · simpa using hinv
          · simpa using hkc
          · intro hp
            have hp' : st'.base.pending ≠ none := by
              rw [hpend]; exact hp
            simpa using hp'
          · trivial
          · rfl
          · rfl
          · rfl
          | error e st' m' =>
              have hcall : sinkPushBuiltCall A E s (.ok o) =
                  ({ s with snk := st', mem := m' },
                   (Except.error e : Except Fail Unit)) := by
                rw [parserDom_sinkPushBuiltCall_ok_eq A E s o, hpush]
              rw [hcall] at h
              cases h
  | error e0 =>
      cases hpush : FusedPushDenotes A E s.mem
          ({ s.snk with base := FusedNoteState s.snk.base e0 }) none with
      | ok st' m' =>
          have hcall := parserDom_sinkPushBuiltCall_errorBuilt_ok
            A E s e0 st' m' hpush
          rw [hcall] at h
          cases h
          have hshape := FusedPushDenotes_ok_stack_shape hpush
          rcases hshape with ⟨hfr, hstk, hroot, hinv⟩
          have hkc := FusedPushDenotes_ok_keyCache_eq hpush
          have hpend := FusedPushDenotes_ok_pending_pre hpush
          have hrootSlot := FusedPushDenotes_none_ok_rootSlot hpush
          have hpendN : (FusedNoteState s.snk.base e0).pending ≠ none := by
            by_cases hs : s.snk.base.pending = none
            · simp [FusedNoteState, hs]
            · simpa [FusedNoteState, hs] using hs
          refine ⟨none, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa using hrootSlot
          · simpa [FusedNoteState_frames, pushFrames] using hfr
          · simpa [FusedNoteState_frames, FusedNoteState_refs_stack] using hstk
          · simpa [FusedNoteState_frames, FusedNoteState_refs_root] using hroot
          · simpa [FusedNoteState_refs_inv] using hinv
          · simpa [FusedNoteState_keyCache] using hkc
          · intro hp
            have hpN : (FusedNoteState s.snk.base e0).pending ≠ none := by
              by_cases hs : s.snk.base.pending = none
              · simp [FusedNoteState, hs]
              · simpa [FusedNoteState, hs] using hp
            have hpT : st'.base.pending ≠ none := by
              rw [hpend]; exact hpN
            simpa using hpT
          · have hpT : st'.base.pending ≠ none := by
              rw [hpend]; exact hpendN
            simpa using hpT
          · rfl
          · rfl
          · rfl
      | error e2 st' m' =>
          have hcall := parserDom_sinkPushBuiltCall_errorBuilt_error
            A E s e0 e2 st' m' hpush
          rw [hcall] at h
          cases h

private theorem sinkPushBuiltCall_ok_keyCacheContent {A : AllocOp} {E : Env}
    {s t : ParserState} {built : Except Fail ObjId}
    (h : sinkPushBuiltCall A E s built = (t, .ok ()))
    (hkc : ParserKeyCacheContent s) :
    ParserKeyCacheContent t := by
  have hinvkey := sinkPushBuiltCall_ok_inv_key h
  rcases hinvkey with ⟨hinv, hkeySlot, htkc⟩
  rcases hkc with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hs
    have hs' : s.keyCache.single.getD i none = some o := by
      rwa [htkc] at hs
    rcases h1 i o hs' with ⟨c, ps, hl, ho, hcp⟩
    rw [hinv]
    exact ⟨c, ps, hl, ho, hcp⟩
  · intro slot0 hmem o hobj
    have hmem' : slot0 ∈ s.keyCache.table := by
      rwa [htkc] at hmem
    rcases h2 slot0 hmem' o hobj with ⟨c, ps, hl, ho, hcp⟩
    rw [hinv]
    exact ⟨c, ps, hl, ho, hcp⟩
  · rw [hkeySlot]
    cases hk : s.snk.base.keyCache with
    | none => simp [hk] at h3 ⊢
    | some kc0 =>
        simp only [hk] at h3 ⊢
        intro e he
        rcases h3 e he with ⟨c, ps, hl, ho, hcp⟩
        rw [hinv]
        exact ⟨c, ps, hl, ho, hcp⟩

/-! ## New empty container call framing -/

private theorem newEmptyListDenotes_heap_lookup {E : Env}
    {s t : Invocation} {r : ApiResult}
    (h : newEmptyListDenotes E s r t) :
    ∀ (x : ObjId) (c : HeapObject),
      s.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  intro x c hl
  unfold newEmptyListDenotes at h
  rcases h with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold listNew at hok
    obtain ⟨hpost, -⟩ := hok
    rcases hpost with ⟨o, hr, hfresh, hown, hbor, ht⟩
    rw [ht]
    unfold Invocation.alloc
    exact ⟨c, Heap.lookup_append_of_some hl
      (o, { obj := (.list [] : PyObject), refcnt := 1, immortal := false }), rfl⟩
  · unfold listNew at herr
    obtain ⟨-, -, -, ht⟩ := herr
    rw [ht]
    unfold Invocation.raise
    exact ⟨c, hl, rfl⟩

private theorem newEmptyDictDenotes_heap_lookup {E : Env}
    {s t : Invocation} {r : ApiResult}
    (h : newEmptyDictDenotes E s r t) :
    ∀ (x : ObjId) (c : HeapObject),
      s.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  intro x c hl
  unfold newEmptyDictDenotes at h
  rcases h with ⟨out, hok⟩ | ⟨out, e, herr⟩
  · unfold dictNew at hok
    obtain ⟨hpost, -⟩ := hok
    rcases hpost with ⟨o, hr, hfresh, hown, hbor, ht⟩
    rw [ht]
    unfold Invocation.alloc
    exact ⟨c, Heap.lookup_append_of_some hl
      (o, { obj := (.dict [] : PyObject), refcnt := 1, immortal := false }), rfl⟩
  · unfold dictNew at herr
    obtain ⟨-, -, -, ht⟩ := herr
    rw [ht]
    unfold Invocation.raise
    exact ⟨c, hl, rfl⟩

private theorem newEmptyListCall_heap_lookup {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built) :
    ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      unfold DomNewEmptyListCall at hden
      try dsimp only at hden
      exact newEmptyListDenotes_heap_lookup hden
  | error e0 =>
      unfold DomNewEmptyListCall at hden
      try dsimp only at hden
      exact newEmptyListDenotes_heap_lookup hden.2

private theorem newEmptyDictCall_heap_lookup {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built) :
    ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      unfold DomNewEmptyDictCall at hden
      try dsimp only at hden
      exact newEmptyDictDenotes_heap_lookup hden
  | error e0 =>
      unfold DomNewEmptyDictCall at hden
      try dsimp only at hden
      exact newEmptyDictDenotes_heap_lookup hden.2

private theorem newEmptyListCall_errRefs_eq {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built) {o : ObjId}
    (ho : built = .ok o) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | error e => cases ho
  | ok o' =>
      unfold DomNewEmptyListCall at hden
      try dsimp only at hden
      unfold newEmptyListDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
      · unfold listNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfresh, hown, hbor, ht⟩ := hpost
        rw [ht]
        rfl
      · unfold listNew at herr
        obtain ⟨hrnull, -, -, -⟩ := herr
        cases hrnull

private theorem newEmptyDictCall_errRefs_eq {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built) {o : ObjId}
    (ho : built = .ok o) :
    s'.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | error e => cases ho
  | ok o' =>
      unfold DomNewEmptyDictCall at hden
      try dsimp only at hden
      unfold newEmptyDictDenotes at hden
      rcases hden with ⟨out, hok⟩ | ⟨out, e, herr⟩
      · unfold dictNew at hok
        obtain ⟨hpost, -⟩ := hok
        obtain ⟨o0, hr, hfresh, hown, hbor, ht⟩ := hpost
        rw [ht]
        rfl
      · unfold dictNew at herr
        obtain ⟨hrnull, -, -, -⟩ := herr
        cases hrnull

private theorem parserKeyCacheContent_of_heap_lookup {s t : ParserState}
    (hsingle : t.keyCache.single = s.keyCache.single)
    (htable : t.keyCache.table = s.keyCache.table)
    (hslot : t.snk.base.keyCache = s.snk.base.keyCache)
    (hheap : ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (h : ParserKeyCacheContent s) : ParserKeyCacheContent t := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hs
    have hs' : s.keyCache.single.getD i none = some o := by
      rw [hsingle] at hs
      exact hs
    rcases h1 i o hs' with ⟨c, ps, hl, ho, hcp⟩
    rcases hheap _ c hl with ⟨c', hl', hobj⟩
    exact ⟨c', ps, hl', by rw [hobj]; exact ho, hcp⟩
  · intro slot hmem o hobj
    have hmem' : slot ∈ s.keyCache.table := by
      rw [htable] at hmem
      exact hmem
    rcases h2 slot hmem' o hobj with ⟨c, ps, hl, ho, hcp⟩
    rcases hheap _ c hl with ⟨c', hl', hobj'⟩
    exact ⟨c', ps, hl', by rw [hobj']; exact ho, hcp⟩
  · rw [hslot]
    cases hk : s.snk.base.keyCache with
    | none => simp [hk] at h3 ⊢
    | some kc0 =>
        simp only [hk] at h3 ⊢
        intro e he
        rcases h3 e he with ⟨c, ps, hl, ho, hcp⟩
        rcases hheap _ c hl with ⟨c', hl', hobj⟩
        exact ⟨c', ps, hl', by rw [hobj]; exact ho, hcp⟩

private theorem newEmptyListCall_keyCacheContent {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built) (hc : ParserKeyCacheContent s) :
    ParserKeyCacheContent s' := by
  rcases h with ⟨hframe, hden⟩
  exact parserKeyCacheContent_of_heap_lookup
    (congrArg GlobalKeyCache.single hframe.keyCache_eq)
    (congrArg GlobalKeyCache.table hframe.keyCache_eq)
    hframe.keyCacheSlot_eq (by exact newEmptyListCall_heap_lookup ⟨hframe, hden⟩) hc

private theorem newEmptyDictCall_keyCacheContent {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built) (hc : ParserKeyCacheContent s) :
    ParserKeyCacheContent s' := by
  rcases h with ⟨hframe, hden⟩
  exact parserKeyCacheContent_of_heap_lookup
    (congrArg GlobalKeyCache.single hframe.keyCache_eq)
    (congrArg GlobalKeyCache.table hframe.keyCache_eq)
    hframe.keyCacheSlot_eq (by exact newEmptyDictCall_heap_lookup ⟨hframe, hden⟩) hc

/-! ## Empty container value steps -/

private theorem emptyContainerValueDenotes {S : Singletons} {m : Mem}
    {st : FusedDomState} {o : ObjId} (isDict : Bool)
    (hcell : if isDict then CellIs st.base.refs.inv o (.dict []) else
      CellIs st.base.refs.inv o (.list [])) :
    ParserValueDenotes S m st (some o)
      (if isDict then (LeanLLVM.JSON.Value.object [] : LeanLLVM.JSON.Value)
       else (LeanLLVM.JSON.Value.array [] : LeanLLVM.JSON.Value)) := by
  cases isDict with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hcell ⊢
      exact ParserValueDenotes.array (S := S) (m := m) (st := st)
        (o := o) (ids := []) (vs := []) hcell ParserValuesDenote.nil
  | true =>
      simp only [if_true] at hcell ⊢
      exact ParserValueDenotes.object (S := S) (m := m) (st := st)
        (o := o) (entries := []) (ms := []) hcell
        ParserObjectEntriesDenote.nil

private theorem parseValueStepFullK_sink_error {S : Singletons}
    {s t : ParserState} {e : Fail} {p : ModelFused.Parsed s.i} :
    ValueStepFullK S s (.error t (ScanError.ofFail e))
      (ModelFused.Step.done p) := by
  refine ⟨⟨?_, trivial⟩, trivial⟩
  cases e <;> simp [ScanError.ofFail, ParseValueStepDenotes]


private theorem sinkPushBuiltCall_empty_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible)
    {s u : ParserState} (huInv : ParserInv S u)
    (hdoc : u.doc = s.doc) (hn : u.n = s.n) {next : Nat}
    (hui : u.i = next) (hnext : s.i < next)
    (huframes : u.snk.base.frames = s.snk.base.frames)
    (hustack : u.snk.base.refs.stack = s.snk.base.refs.stack)
    (huroot : u.snk.base.refs.root = s.snk.base.refs.root)
    (hupending : u.snk.base.pending = s.snk.base.pending)
    (hu_heap : ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          u.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hukc : ParserKeyCacheContent u)
    (built : Except Fail ObjId) (isDict : Bool)
    (hcell : ∀ o, built = .ok o →
      if isDict then CellIs u.snk.base.refs.inv o (.dict [])
      else CellIs u.snk.base.refs.inv o (.list []))
    (herr : ∀ o, built = .ok o → o ∉ u.snk.base.refs.inv.errRefs)
    (hslack : ∀ o, built = .ok o →
      u.snk.trackedOccurs o + 1 ≤ u.snk.base.refs.inv.owned.occurs o)
    (hkc : ∀ o, built = .ok o → o ∉ u.keyCache.ids)
    (r : ScanOutcome ParserState)
    (hcallout : r = failCallOutcome (sinkPushBuiltCall A E u built)) :
    ValueStepFullK S s r
      (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
        next, hnext⟩) := by
  have hp := sinkPushBuiltCallInv (S := S) (A := A) (E := E) hA huInv built
    herr hslack hkc
  cases built with
  | ok o =>
      cases hres : sinkPushBuiltCall A E u (.ok o) with
      | mk u' res =>
          cases res with
          | error e =>
              have hR : r = .error u' (ScanError.ofFail e) := by
                rw [hcallout]
                simp [failCallOutcome, hres]
              rw [hR]
              exact parseValueStepFullK_sink_error (S := S) (s := s) (t := u')
                (e := e) (p := ⟨(if isDict then .object [] else .array []),
                  next, hnext⟩)
          | ok u0 =>
              cases u0
              have hR : r = .ok u' := by
                rw [hcallout]
                simp [failCallOutcome, hres]
              rw [hR]
              obtain ⟨hinvT, hdocC, hnC, hiC, -, -, -, -, -⟩ := hp
              have hinvT' : ParserInv S u' := by
                simpa [hres] using hinvT
              have hshape := sinkPushBuiltCall_ok_shape hres
              rcases hshape with ⟨slot, hslot, hroot, hfr, hstk, hrootval,
                hinv, hkey, hpend, hpendErr, hdocT, hnT, hiT⟩
              have hslotEq : slot = some o := hslot
              subst slot
              have hrootT : ParserRootSlot u'.snk (some o) := hroot
              have hval : ParserValueDenotes S u'.mem u'.snk (some o)
                    (if isDict then (.object [] : LeanLLVM.JSON.Value)
                     else (.array [] : LeanLLVM.JSON.Value)) ∨
                  ParserNullPlaceholder u'.snk (some o) := by
                left
                refine emptyContainerValueDenotes (S := S) isDict ?_
                rw [hinv]
                exact hcell o rfl
              have hden : ParseValueStepDenotes S s (.ok u')
                  (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
                    next, hnext⟩) := by
                unfold ParseValueStepDenotes
                try dsimp only
                refine ⟨?_, ?_, ?_, hinvT', some o, hrootT, hval⟩
                · exact hiT.trans hui
                · exact hdocT.trans hdoc
                · exact hnT.trans hn
              have hshapeVal : ValueStepShape S s (.ok u')
                  (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
                    next, hnext⟩) := by
                unfold ValueStepShape
                try dsimp only
                refine ⟨some o, hrootT, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hfr]
                  simp [pushFrames, huframes]
                · rw [hstk]
                  simp [huframes, hustack]
                · intro x c hl hx
                  rcases hu_heap x c hl with ⟨c', hl', hobj⟩
                  refine ⟨c', ?_, hobj⟩
                  rw [hinv]
                  exact hl'
                · intro x c c' hl hl'
                  rcases hu_heap x c hl with ⟨c1, hl1, hobj1⟩
                  rw [hinv] at hl'
                  rw [hl1] at hl'
                  have hc : c' = c1 := (Option.some.inj hl').symm
                  rw [hc]
                  exact hobj1
                · intro hp
                  have hpU : u.snk.base.pending ≠ none := by
                    rw [hupending]
                    exact hp
                  have hpT : u'.snk.base.pending ≠ none := hpend hpU
                  exact hpT
              refine ⟨⟨hden, hshapeVal⟩, ?_⟩
              exact sinkPushBuiltCall_ok_keyCacheContent hres hukc
  | error e0 =>
      cases hres : sinkPushBuiltCall A E u (.error e0) with
      | mk u' res =>
          cases res with
          | error e =>
              have hR : r = .error u' (ScanError.ofFail e) := by
                rw [hcallout]
                simp [failCallOutcome, hres]
              rw [hR]
              exact parseValueStepFullK_sink_error (S := S) (s := s) (t := u')
                (e := e) (p := ⟨(if isDict then .object [] else .array []),
                  next, hnext⟩)
          | ok u0 =>
              cases u0
              have hR : r = .ok u' := by
                rw [hcallout]
                simp [failCallOutcome, hres]
              rw [hR]
              obtain ⟨hinvT, hdocC, hnC, hiC, -, -, -, -, -⟩ := hp
              have hinvT' : ParserInv S u' := by
                simpa [hres] using hinvT
              have hshape := sinkPushBuiltCall_ok_shape hres
              rcases hshape with ⟨slot, hslot, hroot, hfr, hstk, hrootval,
                hinv, hkey, hpend, hpendErr, hdocT, hnT, hiT⟩
              have hslotEq : slot = none := hslot
              subst slot
              have hrootT : ParserRootSlot u'.snk none := hroot
              have hpendT : u'.snk.base.pending ≠ none := by
                simpa using hpendErr
              have hval : ParserValueDenotes S u'.mem u'.snk none
                    (if isDict then (.object [] : LeanLLVM.JSON.Value)
                     else (.array [] : LeanLLVM.JSON.Value)) ∨
                  ParserNullPlaceholder u'.snk none :=
                Or.inr ⟨rfl, hpendT⟩
              have hden : ParseValueStepDenotes S s (.ok u')
                  (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
                    next, hnext⟩) := by
                unfold ParseValueStepDenotes
                try dsimp only
                refine ⟨?_, ?_, ?_, hinvT', none, hrootT, hval⟩
                · exact hiT.trans hui
                · exact hdocT.trans hdoc
                · exact hnT.trans hn
              have hshapeVal : ValueStepShape S s (.ok u')
                  (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
                    next, hnext⟩) := by
                unfold ValueStepShape
                try dsimp only
                refine ⟨none, hrootT, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hfr]
                  simp only [pushFrames, huframes]
                  by_cases hf : s.snk.base.frames = []
                  · simp [hf, markLastFailed]
                  · simp [hf]
                · rw [hstk]
                  simp [huframes, hustack]
                · intro x c hl hx
                  rcases hu_heap x c hl with ⟨c', hl', hobj⟩
                  refine ⟨c', ?_, hobj⟩
                  rw [hinv]
                  exact hl'
                · intro x c c' hl hl'
                  rcases hu_heap x c hl with ⟨c1, hl1, hobj1⟩
                  rw [hinv] at hl'
                  rw [hl1] at hl'
                  have hc : c' = c1 := (Option.some.inj hl').symm
                  rw [hc]
                  exact hobj1
                · intro hp
                  have hpU : u.snk.base.pending ≠ none := by
                    rw [hupending]
                    exact hp
                  have hpT : u'.snk.base.pending ≠ none := hpend hpU
                  exact hpT
              refine ⟨⟨hden, hshapeVal⟩, ?_⟩
              exact sinkPushBuiltCall_ok_keyCacheContent hres hukc

/-- Full agreement for an empty array/object value step produced by
`pushBuiltDom` over the concrete full source operations. -/
theorem pushBuiltDom_empty_full {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) {next : Nat}
    (hnext : s.i < next) (hnextLe : next ≤ s.n) (isDict : Bool)
    (r : ScanOutcome ParserState)
    (h : r = failCallOutcome (pushBuiltDom
      ((sourceFullInvOps S A E hA hL hU).ops) A E isDict
      { s with i := next })) :
    ValueStepFullK S s r
      (ModelFused.Step.done ⟨(if isDict then .object [] else .array []),
        next, hnext⟩) := by
  let H := sourceFullInvOps S A E hA hL hU
  let u : ParserState := { s with i := next }
  have hinvU : ParserInv S u := by
    have hle : next ≤ s.n := hnextLe
    simpa [u] using ParserInv.set_i hinv hle
  have hcontentU : ParserKeyCacheContent u := by
    unfold ParserKeyCacheContent at hcontent ⊢
    simpa [u] using hcontent
  cases isDict with
  | false =>
      have h' : r = failCallOutcome (pushBuiltDom H.ops A E false u) := by
        simpa [H, u] using h
      unfold pushBuiltDom at h'
      try dsimp only at h'
      cases hnew : H.ops.newEmptyList u with
      | mk u1 built =>
          have hcallout : r = failCallOutcome (sinkPushBuiltCall A E u1 built) := by
            simpa [hnew] using h'
          have hcallNew := H.newEmptyList_spec u u1 built hinvU hnew
          have hframe := hcallNew.1
          obtain ⟨hinv1, hdoc1, hn1, hi1, -, -, -, hkc1, hok, herrE⟩ :=
            NewEmptyListCall.inv_and_facts (S := S) hcallNew hinvU
          have hcell : ∀ o, built = .ok o →
              if false then CellIs u1.snk.base.refs.inv o (.dict [])
              else CellIs u1.snk.base.refs.inv o (.list []) := by
            intro o ho
            simp only [Bool.false_eq_true, if_false]
            exact (hok o ho).2.2.2.2.2.2.1
          have herr : ∀ o, built = .ok o →
              o ∉ u1.snk.base.refs.inv.errRefs := by
            intro o ho
            rw [newEmptyListCall_errRefs_eq hcallNew ho]
            exact (hok o ho).2.2.2.1
          have hslack : ∀ o, built = .ok o →
              u1.snk.trackedOccurs o + 1 ≤
                u1.snk.base.refs.inv.owned.occurs o := by
            intro o ho
            exact (hok o ho).2.2.2.2.1
          have hkc : ∀ o, built = .ok o → o ∉ u1.keyCache.ids := by
            intro o ho
            rw [hkc1]
            exact (hok o ho).2.2.2.2.2.1
          have hu_heap : ∀ (x : ObjId) (c : HeapObject),
              s.snk.base.refs.inv.heap.lookup x = some c →
                ∃ c' : HeapObject,
                  u1.snk.base.refs.inv.heap.lookup x = some c' ∧
                    c'.obj = c.obj := by
            intro x c hl
            have hl' : u.snk.base.refs.inv.heap.lookup x = some c := by
              simpa [u] using hl
            exact newEmptyListCall_heap_lookup hcallNew x c hl'
          have huframes : u1.snk.base.frames = s.snk.base.frames := by
            have := hframe.frames_eq
            simpa [u] using this
          have hustack : u1.snk.base.refs.stack = s.snk.base.refs.stack := by
            have := hframe.refsStack_eq
            simpa [u] using this
          have huroot : u1.snk.base.refs.root = s.snk.base.refs.root := by
            have := hframe.refsRoot_eq
            simpa [u] using this
          have hupending : u1.snk.base.pending = s.snk.base.pending := by
            have := hframe.pending_eq
            simpa [u] using this
          have hdoc : u1.doc = s.doc := by simpa [u] using hdoc1
          have hn : u1.n = s.n := by simpa [u] using hn1
          have hui : u1.i = next := by simpa [u] using hi1
          have hukc : ParserKeyCacheContent u1 :=
            newEmptyListCall_keyCacheContent hcallNew hcontentU
          simpa [H, u, Bool.false_eq_true, if_false] using
            sinkPushBuiltCall_empty_full (S := S) (A := A) (E := E) hA
              (s := s) (u := u1) hinv1 hdoc hn hui hnext
              huframes hustack huroot hupending hu_heap hukc
              built false hcell herr hslack hkc r hcallout
  | true =>
      have h' : r = failCallOutcome (pushBuiltDom H.ops A E true u) := by
        simpa [H, u] using h
      unfold pushBuiltDom at h'
      try dsimp only at h'
      cases hnew : H.ops.newEmptyDict u with
      | mk u1 built =>
          have hcallout : r = failCallOutcome (sinkPushBuiltCall A E u1 built) := by
            simpa [hnew] using h'
          have hcallNew := H.newEmptyDict_spec u u1 built hinvU hnew
          have hframe := hcallNew.1
          obtain ⟨hinv1, hdoc1, hn1, hi1, -, -, -, hkc1, hok, herrE⟩ :=
            NewEmptyDictCall.inv_and_facts (S := S) hcallNew hinvU
          have hcell : ∀ o, built = .ok o →
              if true then CellIs u1.snk.base.refs.inv o (.dict [])
              else CellIs u1.snk.base.refs.inv o (.list []) := by
            intro o ho
            simp only [if_true]
            exact (hok o ho).2.2.2.2.2.2.1
          have herr : ∀ o, built = .ok o →
              o ∉ u1.snk.base.refs.inv.errRefs := by
            intro o ho
            rw [newEmptyDictCall_errRefs_eq hcallNew ho]
            exact (hok o ho).2.2.2.1
          have hslack : ∀ o, built = .ok o →
              u1.snk.trackedOccurs o + 1 ≤
                u1.snk.base.refs.inv.owned.occurs o := by
            intro o ho
            exact (hok o ho).2.2.2.2.1
          have hkc : ∀ o, built = .ok o → o ∉ u1.keyCache.ids := by
            intro o ho
            rw [hkc1]
            exact (hok o ho).2.2.2.2.2.1
          have hu_heap : ∀ (x : ObjId) (c : HeapObject),
              s.snk.base.refs.inv.heap.lookup x = some c →
                ∃ c' : HeapObject,
                  u1.snk.base.refs.inv.heap.lookup x = some c' ∧
                    c'.obj = c.obj := by
            intro x c hl
            have hl' : u.snk.base.refs.inv.heap.lookup x = some c := by
              simpa [u] using hl
            exact newEmptyDictCall_heap_lookup hcallNew x c hl'
          have huframes : u1.snk.base.frames = s.snk.base.frames := by
            have := hframe.frames_eq
            simpa [u] using this
          have hustack : u1.snk.base.refs.stack = s.snk.base.refs.stack := by
            have := hframe.refsStack_eq
            simpa [u] using this
          have huroot : u1.snk.base.refs.root = s.snk.base.refs.root := by
            have := hframe.refsRoot_eq
            simpa [u] using this
          have hupending : u1.snk.base.pending = s.snk.base.pending := by
            have := hframe.pending_eq
            simpa [u] using this
          have hdoc : u1.doc = s.doc := by simpa [u] using hdoc1
          have hn : u1.n = s.n := by simpa [u] using hn1
          have hui : u1.i = next := by simpa [u] using hi1
          have hukc : ParserKeyCacheContent u1 :=
            newEmptyDictCall_keyCacheContent hcallNew hcontentU
          simpa [H, u, if_true] using
            sinkPushBuiltCall_empty_full (S := S) (A := A) (E := E) hA
              (s := s) (u := u1) hinv1 hdoc hn hui hnext
              huframes hustack huroot hupending hu_heap hukc
              built true hcell herr hslack hkc r hcallout

/-! ## Full loop simulation relations -/

/-- Preservation of heap-cell existence and payload for a list of tracked ids. -/
def HeapIdsPres (s t : ParserState) (ids : List ObjId) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    s.snk.base.refs.inv.heap.lookup x = some c →
      x ∈ ids →
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj

/-- No-resurrection on a carried old-id set: every old id live again in `t`
must already be live in `s`. Fresh ids outside `old` are unconstrained. -/
def HeapNoResurrectionOn (s t : ParserState) (old : List ObjId) : Prop :=
  ∀ x ∈ old, t.snk.base.refs.inv.heap.lookup x ≠ none →
    s.snk.base.refs.inv.heap.lookup x ≠ none

/-- Surviving-cell payload equality over a carried old-id set. -/
def HeapPayloadPreservedOn (s t : ParserState) (old : List ObjId) : Prop :=
  ∀ x ∈ old, ∀ c c' : HeapObject,
    s.snk.base.refs.inv.heap.lookup x = some c →
      t.snk.base.refs.inv.heap.lookup x = some c' → c'.obj = c.obj

theorem HeapNoResurrectionOn.trans {s t u : ParserState} {old : List ObjId}
    (hst : HeapNoResurrectionOn s t old)
    (htu : HeapNoResurrectionOn t u old) :
    HeapNoResurrectionOn s u old := by
  intro x hx hu
  exact hst x hx (htu x hx hu)

theorem HeapPayloadPreservedOn.trans {s t u : ParserState} {old : List ObjId}
    (hst : HeapPayloadPreservedOn s t old)
    (hno : HeapNoResurrectionOn t u old)
    (htu : HeapPayloadPreservedOn t u old) :
    HeapPayloadPreservedOn s u old := by
  intro x hx c c' hsc huc'
  have htne : t.snk.base.refs.inv.heap.lookup x ≠ none :=
    hno x hx (by simp [huc'])
  cases htl : t.snk.base.refs.inv.heap.lookup x with
  | none => exact absurd htl htne
  | some c1 =>
      have h1 := hst x hx c c1 hsc htl
      have h2 := htu x hx c1 c' htl huc'
      exact h2.trans h1

theorem HeapPayloadSame.toOn {s t : ParserState} {old : List ObjId}
    (h : HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap) :
    HeapPayloadPreservedOn s t old := by
  intro x _ c c' hl hl'
  exact h x c c' hl hl'

/-- Surviving cells keep their heap payload between `s` and `t`; cells
introduced fresh in `t` impose no condition. -/
def HeapPayloadExtends (s t : ParserState) : Prop :=
  HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap

private theorem HeapPayloadSame.refl (h : Heap) : HeapPayloadSame h h := by
  intro x c c' hl hl'
  rw [hl] at hl'
  injection hl' with hc
  rw [hc]

private theorem HeapPayloadExtends.refl (s : ParserState) :
    HeapPayloadExtends s s :=
  HeapPayloadSame.refl _

private theorem HeapPayloadExtends.payload {s t : ParserState}
    (h : HeapPayloadExtends s t) :
    HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap :=
  h

private theorem HeapIdsPres.trans {s t u : ParserState} {ids : List ObjId}
    (hst : HeapIdsPres s t ids) (htu : HeapIdsPres t u ids) :
    HeapIdsPres s u ids := by
  intro x c hl hx
  rcases hst x c hl hx with ⟨c1, hl1, hobj1⟩
  rcases htu x c1 hl1 hx with ⟨c2, hl2, hobj2⟩
  exact ⟨c2, hl2, hobj2.trans hobj1⟩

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

/-- Old loop-start ids are live in the source state. -/
def HeapOldLive (s : ParserState) (old : List ObjId) : Prop :=
  ∀ x ∈ old, s.snk.base.refs.inv.heap.lookup x ≠ none

private theorem HeapOldLive.of_parserInv_stack_subset {S : Singletons}
    {s : ParserState} {old : List ObjId} (hinv : ParserInv S s)
    (hsub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) :
    HeapOldLive s old := by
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

theorem HeapNoResurrectionOn.mono {s t : ParserState} {old' old : List ObjId}
    (hsub : ∀ x ∈ old', x ∈ old)
    (h : HeapNoResurrectionOn s t old) : HeapNoResurrectionOn s t old' := by
  intro x hx
  exact h x (hsub x hx)

theorem HeapPayloadPreservedOn.mono {s t : ParserState} {old' old : List ObjId}
    (hsub : ∀ x ∈ old', x ∈ old)
    (h : HeapPayloadPreservedOn s t old) : HeapPayloadPreservedOn s t old' := by
  intro x hx c c' hl hl'
  exact h x (hsub x hx) c c' hl hl'

/-- Scalar value-step shape together with carried old-id heap facts. -/
def ValueStepShapeOld (S : Singletons) (s : ParserState) (old : List ObjId)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  ValueStepShape S s r step ∧
    match r with
    | .ok t => HeapNoResurrectionOn s t old ∧ HeapPayloadPreservedOn s t old
    | _ => True

/-- Heap reachability through object children from a fixed root-id list. -/
inductive SlotHeapReachable (h : Heap) (roots : List ObjId) : ObjId -> Prop where
  | root {o : ObjId} (hm : o ∈ roots) : SlotHeapReachable h roots o
  | child {p c : ObjId} {cell : HeapObject}
      (hp : SlotHeapReachable h roots p)
      (hl : h.lookup p = some cell)
      (hm : c ∈ cell.obj.children) : SlotHeapReachable h roots c

/-- Every source cell reachable from the fixed old roots survives the step with
the same payload object. Fresh/unrelated cells are unconstrained. -/
def HeapPayloadPreservedOnReachable (s t : ParserState) (old : List ObjId) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    SlotHeapReachable s.snk.base.refs.inv.heap old x ->
    s.snk.base.refs.inv.heap.lookup x = some c ->
    ∃ c' : HeapObject,
      t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj

theorem SlotHeapReachable.mono_roots {h : Heap} {r1 r2 : List ObjId}
    (hsub : ∀ x, x ∈ r1 -> x ∈ r2) {x : ObjId}
    (hr : SlotHeapReachable h r1 x) : SlotHeapReachable h r2 x := by
  induction hr with
  | root hm => exact SlotHeapReachable.root (hsub _ hm)
  | child hp hl hm ih => exact SlotHeapReachable.child ih hl hm

theorem HeapPayloadPreservedOnReachable.mono_roots {s t : ParserState}
    {r1 r2 : List ObjId} (hsub : ∀ x, x ∈ r1 -> x ∈ r2)
    (h : HeapPayloadPreservedOnReachable s t r2) :
    HeapPayloadPreservedOnReachable s t r1 := by
  intro x c hr hl
  exact h x c (hr.mono_roots hsub) hl

private theorem heap_children_live_of_lookup {S : Singletons} {h : Heap}
    (hwf : h.WellFormed S) {p : ObjId} {cell : HeapObject}
    (hl : h.lookup p = some cell) {y : ObjId} (hy : y ∈ cell.obj.children) :
    ∃ cy : HeapObject, h.lookup y = some cy := by
  have hmem : (p, cell) ∈ h := Heap.mem_of_lookup hl
  have hall := List.all_eq_true.mp (hwf.children_live) (p, cell) hmem
  have hlive : h.live y = true := List.all_eq_true.mp hall y hy
  unfold Heap.live at hlive
  cases hyl : h.lookup y with
  | none => simp [hyl] at hlive
  | some cy => exact ⟨cy, rfl⟩

private theorem SlotHeapReachable.survives_of_root_survives {S : Singletons}
    {s t : ParserState} {old : List ObjId}
    (hpay : HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap)
    (hroots : ∀ x ∈ old, ∀ c : HeapObject,
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hwfT : t.snk.base.refs.inv.heap.WellFormed S) :
    ∀ {x : ObjId}, SlotHeapReachable s.snk.base.refs.inv.heap old x →
      ∀ c : HeapObject,
        s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  intro x hr
  induction hr with
  | root hm =>
      intro cx hl
      exact hroots _ hm cx hl
  | child hp hlp hm ih =>
      intro cx hl
      rcases ih _ hlp with ⟨cp', hlp', hobjp⟩
      rw [← hobjp] at hm
      rcases heap_children_live_of_lookup hwfT hlp' hm with ⟨cx', hlx'⟩
      exact ⟨cx', hlx', hpay _ cx cx' hl hlx'⟩

theorem HeapPayloadPreservedOnReachable.of_root_survives {S : Singletons}
    {s t : ParserState} {old : List ObjId}
    (hpay : HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap)
    (hroots : ∀ x ∈ old, ∀ c : HeapObject,
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (hwfT : t.snk.base.refs.inv.heap.WellFormed S) :
    HeapPayloadPreservedOnReachable s t old := by
  intro x c hr hl
  exact SlotHeapReachable.survives_of_root_survives hpay hroots hwfT hr c hl

theorem SlotHeapReachable.map_of_preserved {s t : ParserState}
    {old : List ObjId} {x : ObjId}
    (hst : HeapPayloadPreservedOnReachable s t old)
    (hr : SlotHeapReachable s.snk.base.refs.inv.heap old x) :
    (∀ c : HeapObject,
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
    SlotHeapReachable t.snk.base.refs.inv.heap old x := by
  induction hr with
  | root hm =>
      constructor
      · intro cx hl
        exact hst _ cx (SlotHeapReachable.root hm) hl
      · exact SlotHeapReachable.root hm
  | child hp hlp hm ih =>
      constructor
      · intro cx hl
        exact hst _ cx (SlotHeapReachable.child hp hlp hm) hl
      · rcases ih.1 _ hlp with ⟨cp', hlp', hobjp⟩
        rw [← hobjp] at hm
        exact SlotHeapReachable.child ih.2 hlp' hm

theorem HeapPayloadPreservedOnReachable.trans {s t u : ParserState}
    {old : List ObjId}
    (hst : HeapPayloadPreservedOnReachable s t old)
    (htu : HeapPayloadPreservedOnReachable t u old) :
    HeapPayloadPreservedOnReachable s u old := by
  intro x cx hr hl
  rcases (SlotHeapReachable.map_of_preserved hst hr).1 cx hl with
    ⟨ct, hlt, hobjt⟩
  have hrt := (SlotHeapReachable.map_of_preserved hst hr).2
  rcases htu x ct hrt hlt with ⟨cu, hlu, hobjcu⟩
  exact ⟨cu, hlu, hobjcu.trans hobjt⟩

/-- Scalar value-step shape supplies targeted reachable-graph payload
preservation once the old roots are stack-carried and the target heap is
well-formed. -/
theorem ValueStepShapeOld.reachPayload {S : Singletons} {s t : ParserState}
    {old : List ObjId} {p : ModelFused.Parsed s.i}
    (h : ValueStepShapeOld S s old (.ok t) (.done p))
    (hsub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hwfT : t.snk.base.refs.inv.heap.WellFormed S) :
    HeapPayloadPreservedOnReachable s t old := by
  rcases h with ⟨hshape, -, -⟩
  simp only [ValueStepShape] at hshape
  rcases hshape with ⟨slot, hroot, hfr, hstk, hpres, hpay, hpend⟩
  exact HeapPayloadPreservedOnReachable.of_root_survives (S := S) hpay
    (fun x hx c hl => hpres x c hl (hsub x hx)) hwfT

/-- Old-carried value-step shape: reachable-graph payload preservation plus
old-carrier payload/no-resurrection replace the all-id heap payload agreement,
so nested container steps can compose with old-only loop IHs. -/
def ValueStepShapeCarried (S : Singletons) (s : ParserState) (old : List ObjId)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  match r, step with
  | .ok t, .done _ =>
      ∃ slot : Option ObjId,
        ParserRootSlot t.snk slot ∧
          t.snk.base.frames =
            (match slot with
             | some _ => s.snk.base.frames
             | none => markLastFailed s.snk.base.frames) ∧
          t.snk.base.refs.stack =
            (if s.snk.base.frames = [] then s.snk.base.refs.stack
             else s.snk.base.refs.stack ++ [slot]) ∧
          HeapStackPres s t ∧
          HeapPayloadPreservedOnReachable s t old ∧
          HeapPayloadPreservedOn s t old ∧
          HeapNoResurrectionOn s t old ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none)
  | _, _ => True

/-- Full value-step agreement over the carried old-id carrier plus key-cache
content on successful outcomes. -/
def ValueStepFullCarriedK (S : Singletons) (s : ParserState)
    (old : List ObjId) (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  ParseValueStepDenotes S s r step ∧
    ValueStepShapeCarried S s old r step ∧ ValueStepKeyCache r

/-- Direct single-step all-heap payload companion for a carried value step. -/
def ValueStepFullCarriedKPayload (S : Singletons) (s : ParserState)
    (old : List ObjId) (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  ValueStepFullCarriedK S s old r step ∧
    match r with
    | .ok t => HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap
    | _ => True

theorem ValueStepShapeCarried.slotReachPayload {S : Singletons}
    {s t : ParserState} {old : List ObjId} {p : ModelFused.Parsed s.i}
    (h : ValueStepShapeCarried S s old (.ok t) (.done p)) :
    HeapPayloadPreservedOnReachable s t old := by
  unfold ValueStepShapeCarried at h
  rcases h with ⟨slot, hroot, hframe, hstack, hpres, hreach, hpay, hnores, hpend⟩
  exact hreach

theorem ValueStepFullCarriedK.heapPayloadReach_done {S : Singletons}
    {s t : ParserState} {old : List ObjId} {p : ModelFused.Parsed s.i}
    (h : ValueStepFullCarriedK S s old (.ok t) (.done p)) :
    HeapPayloadPreservedOnReachable s t old :=
  h.2.1.slotReachPayload

theorem ValueStepFullCarriedK.slotReachPayload_done {S : Singletons}
    {s t : ParserState} {old : List ObjId} {p : ModelFused.Parsed s.i}
    (h : ValueStepFullCarriedK S s old (.ok t) (.done p)) :
    HeapPayloadPreservedOnReachable s t old :=
  h.2.1.slotReachPayload

theorem ValueStepFullCarriedKPayload.toFullCarried {S : Singletons}
    {s : ParserState} {old : List ObjId} {r : ScanOutcome ParserState}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (h : ValueStepFullCarriedKPayload S s old r step) :
    ValueStepFullCarriedK S s old r step := h.1

theorem ValueStepFullCarriedKPayload.heapPayloadSame {S : Singletons}
    {s t : ParserState} {old : List ObjId}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (h : ValueStepFullCarriedKPayload S s old (.ok t) step) :
    HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap := h.2

/-- Any denoted container-end outcome preserves surviving payloads and cannot
resurrect an old live source id. -/
theorem FusedEndDenotes_old_preservation {S : Singletons} {A : AllocOp} {E : Env}
    {s : ParserState} {isObject : Bool} {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) {old : List ObjId} (hold : HeapOldLive s old)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out) :
    (∀ st' m', out = .ok st' m' →
      HeapNoResurrectionOn s { s with snk := st', mem := m' } old ∧
      HeapPayloadPreservedOn s { s with snk := st', mem := m' } old) ∧
    (∀ e st' m', out = .error e st' m' →
      HeapNoResurrectionOn s { s with snk := st', mem := m' } old ∧
      HeapPayloadPreservedOn s { s with snk := st', mem := m' } old) := by
  have hp := FusedEndDenotes_payload_preserved (S := S) (A := A) (E := E)
    (m := s.mem) (st := s.snk) (isObject := isObject) hA hL hinv.dom hden
  constructor
  · intro st' m' hEq
    constructor
    · intro x hx _
      exact hold x hx
    · intro x hx c c' hl hl'
      exact hp.1 st' m' hEq x c c' hl hl'
  · intro e st' m' hEq
    constructor
    · intro x hx _
      exact hold x hx
    · intro x hx c c' hl hl'
      exact hp.2 e st' m' hEq x c c' hl hl'

/-- Loop close shape carrying old-id payload preservation instead of an
all-heap payload field, so recursive composition can use no-resurrection on
the fixed loop-start old-id list. -/
def ContainerLoopCloseShapeOld (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame) (old : List ObjId) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t =>
      ParserKeyCacheContent t ∧
        ∃ slot : Option ObjId,
          ParserRootSlot t.snk slot ∧
          t.snk.base.frames =
            (match slot with
             | some _ => rest
             | none => markLastFailed rest) ∧
          t.snk.base.refs.stack =
            (if rest = [] then s.snk.base.refs.stack.take f.start
             else (s.snk.base.refs.stack.take f.start) ++ [slot]) ∧
          HeapIdsPres s t
            ((s.snk.base.refs.stack.take f.start).filterMap id) ∧
          HeapPayloadPreservedOnReachable s t old ∧
          HeapPayloadPreservedOn s t old ∧
          HeapNoResurrectionOn s t old ∧
          (s.snk.base.pending ≠ none → t.snk.base.pending ≠ none)
  | _ => True

/-- Loop close shape relative to the carried old-id carrier. -/
def ContainerLoopCloseShape (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame) (old : List ObjId) (r : ScanOutcome ParserState) : Prop :=
  ContainerLoopCloseShapeOld s rest f old r

theorem ContainerLoopCloseShapeOld.slotReachPayload {s t : ParserState}
    {rest : List FusedFrame} {f : FusedFrame} {old : List ObjId}
    (h : ContainerLoopCloseShapeOld s rest f old (.ok t)) :
    HeapPayloadPreservedOnReachable s t old := by
  unfold ContainerLoopCloseShapeOld at h
  rcases h with ⟨hkc, slot, hroot, hframe, hstack, hids, hreach, hpay, hnores, hpend⟩
  exact hreach

def ArrayLoopRelFull (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) (old : List ObjId)
    (vsAcc : List LeanLLVM.JSON.Value) (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.ElemsTail s.i)) : Prop :=
  ArrayLoopRel S s vsAcc r step ∧
    ContainerLoopCloseShapeOld s rest f old r

def ArrayLoopRelFailedFull (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) (old : List ObjId)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.ElemsTail s.i)) : Prop :=
  ArrayLoopRelFailed S s r step ∧
    ContainerLoopCloseShapeOld s rest f old r

def ObjectLoopRelFull (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) (old : List ObjId)
    (msAcc : List (List Nat × LeanLLVM.JSON.Value))
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.MembersTail s.i)) : Prop :=
  ObjectLoopRel S s msAcc r step ∧
    ContainerLoopCloseShapeOld s rest f old r

def ObjectLoopRelFailedFull (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) (old : List ObjId)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.MembersTail s.i)) : Prop :=
  ObjectLoopRelFailed S s r step ∧
    ContainerLoopCloseShapeOld s rest f old r

/-- Full-shape array loop simulation at the given fuels and depth. -/
def ArrayLoopSimAtFull (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame) (vsAcc : List LeanLLVM.JSON.Value)
    (pref : List (Option ObjId)),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ArrayFrameInv S s rest f vsAcc ->
    s.snk.base.refs.stack.take f.start = pref ->
    old = pref.filterMap id ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ArrayLoopRelFull S s rest f old vsAcc
      (parseArrayLoopInv H sourceFuel depth s)
      (ModelFused.parseElemsTail s.doc s.i (depth + 1) modelFuel)

/-- Full-shape object loop simulation at the given fuels and depth. -/
def ObjectLoopSimAtFull (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame)
    (msAcc : List (List Nat × LeanLLVM.JSON.Value))
    (pref : List (Option ObjId)),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ObjectFrameInv S s rest f msAcc ->
    s.doc[s.i]? = some 0x22 ->
    s.snk.base.refs.stack.take f.start = pref ->
    old = pref.filterMap id ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ObjectLoopRelFull S s rest f old msAcc
      (parseObjectLoopInv H sourceFuel depth s)
      (ModelFused.parseMembersTail s.doc s.i (depth + 1) modelFuel)

/-- Full-shape failed-frame array loop simulation. -/
def ArrayLoopSimAtFailedFull (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ArrayFrameFailedInv S s rest f ->
    old = (s.snk.base.refs.stack.take f.start).filterMap id ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ArrayLoopRelFailedFull S s rest f old
      (parseArrayLoopInv H sourceFuel depth s)
      (ModelFused.parseElemsTail s.doc s.i (depth + 1) modelFuel)

/-- Full-shape failed-frame object loop simulation. -/
def ObjectLoopSimAtFailedFull (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState) (rest : List FusedFrame)
    (f : FusedFrame),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ObjectFrameFailedInv S s rest f ->
    s.doc[s.i]? = some 0x22 ->
    old = (s.snk.base.refs.stack.take f.start).filterMap id ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ObjectLoopRelFailedFull S s rest f old
      (parseObjectLoopInv H sourceFuel depth s)
      (ModelFused.parseMembersTail s.doc s.i (depth + 1) modelFuel)

theorem ArrayLoopSimAtFull.toSimAt {S : Singletons}
    {A : AllocOp} {E : Env} {H : ParserInvOps S}
    {hA : A.Admissible} {hL : E.layout.sequence.Assumptions}
    {hU : E.layout.unicode.Assumptions} {ass : LoopSimAssumptions S A E}
    {sourceFuel modelFuel depth : Nat}
    (h : ArrayLoopSimAtFull S A E H hA hL hU ass sourceFuel modelFuel depth) :
    ArrayLoopSimAt S A E H hA hL hU ass sourceFuel modelFuel depth := by
  intro s rest f vsAcc pref hinv hcontent hframe hpref hs hm hH
  exact (h (pref.filterMap id) s rest f vsAcc pref hinv hcontent hframe hpref
    rfl hs hm hH).1

theorem ObjectLoopSimAtFull.toSimAt {S : Singletons}
    {A : AllocOp} {E : Env} {H : ParserInvOps S}
    {hA : A.Admissible} {hL : E.layout.sequence.Assumptions}
    {hU : E.layout.unicode.Assumptions} {ass : LoopSimAssumptions S A E}
    {sourceFuel modelFuel depth : Nat}
    (h : ObjectLoopSimAtFull S A E H hA hL hU ass sourceFuel modelFuel depth) :
    ObjectLoopSimAt S A E H hA hL hU ass sourceFuel modelFuel depth := by
  intro s rest f msAcc pref hinv hcontent hframe hquote hpref hs hm hH
  exact (h (pref.filterMap id) s rest f msAcc pref hinv hcontent hframe hquote
    hpref rfl hs hm hH).1

theorem ArrayLoopSimAtFailedFull.toSimAtFailed {S : Singletons}
    {A : AllocOp} {E : Env} {H : ParserInvOps S}
    {hA : A.Admissible} {hL : E.layout.sequence.Assumptions}
    {hU : E.layout.unicode.Assumptions} {ass : LoopSimAssumptions S A E}
    {sourceFuel modelFuel depth : Nat}
    (h : ArrayLoopSimAtFailedFull S A E H hA hL hU ass sourceFuel modelFuel depth) :
    ArrayLoopSimAtFailed S A E H hA hL hU ass sourceFuel modelFuel depth := by
  intro s rest f hinv hcontent hframe hs hm hH
  exact (h ((s.snk.base.refs.stack.take f.start).filterMap id) s rest f
    hinv hcontent hframe rfl hs hm hH).1

theorem ObjectLoopSimAtFailedFull.toSimAtFailed {S : Singletons}
    {A : AllocOp} {E : Env} {H : ParserInvOps S}
    {hA : A.Admissible} {hL : E.layout.sequence.Assumptions}
    {hU : E.layout.unicode.Assumptions} {ass : LoopSimAssumptions S A E}
    {sourceFuel modelFuel depth : Nat}
    (h : ObjectLoopSimAtFailedFull S A E H hA hL hU ass sourceFuel modelFuel depth) :
    ObjectLoopSimAtFailed S A E H hA hL hU ass sourceFuel modelFuel depth := by
  intro s rest f hinv hcontent hframe hquote hs hm hH
  exact (h ((s.snk.base.refs.stack.take f.start).filterMap id) s rest f
    hinv hcontent hframe hquote rfl hs hm hH).1

theorem ValueStepFullK.valueStep {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (h : ValueStepFullK S s r step) : ValueStepFull S s r step := h.1

theorem ValueStepFullK.keyCache {S : Singletons}
    {s : ParserState} {r : ScanOutcome ParserState}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (h : ValueStepFullK S s r step) : ValueStepKeyCache r := h.2

/-- Full-shape array-aux simulation: a nested array entry agrees with the
corresponding model value step, carrying key-cache content on success. -/
def ArrayAuxSimAtFull (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    (∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) ->
    s.i < s.n ->
    s.doc[s.i]? = some 0x5B ->
    depth < sinkMaxDepth ->
    2 * (s.n - s.i) ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 1 ≤ modelFuel ->
    ValueStepFullCarriedK S s old
      (parseArrayAuxInv (sourceFullInvOps S A E hA hL hU)
        sourceFuel depth s)
      (ModelFused.parseValue s.doc s.i depth modelFuel)

/-- Full-shape object-aux simulation: a nested object entry agrees with the
corresponding model value step, carrying key-cache content on success. -/
def ObjectAuxSimAtFull (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (old : List ObjId) (s : ParserState),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    (∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) ->
    s.i < s.n ->
    s.doc[s.i]? = some 0x7B ->
    depth < sinkMaxDepth ->
    2 * (s.n - s.i) ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 1 ≤ modelFuel ->
    ValueStepFullCarriedK S s old
      (parseObjectAuxInv (sourceFullInvOps S A E hA hL hU)
        sourceFuel depth s)
      (ModelFused.parseValue s.doc s.i depth modelFuel)

/-! ## Step-lifting helpers -/

private theorem parseValueStepFullK_error_nonrefused {S : Singletons}
    {s t : ParserState} {err : ScanError}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (hne : err ≠ .refused) :
    ValueStepFullK S s (.error t err) step := by
  refine ⟨⟨?_, trivial⟩, trivial⟩
  cases err with
  | refused => exact absurd rfl hne
  | pyError => cases step <;> simp [ParseValueStepDenotes]
  | noMemory => cases step <;> simp [ParseValueStepDenotes]
  | badTape => cases step <;> simp [ParseValueStepDenotes]
  | other e => cases step <;> simp [ParseValueStepDenotes]

private theorem valueStepFullK_of_ok_facts {S : Singletons}
    {s t : ParserState} {p : ModelFused.Parsed s.i}
    {slot : Option ObjId} {model : ModelFused.Step (ModelFused.Parsed s.i)}
    (hModel : model = .done p)
    (hti : t.i = p.next)     (htdoc : t.doc = s.doc) (htn : t.n = s.n)
    (hinv : ParserInv S t)
    (hframes : t.snk.base.frames =
      (match slot with
       | some _ => s.snk.base.frames
       | none => markLastFailed s.snk.base.frames))
    (hroot : ParserRootSlot t.snk slot)
    (hval : ParserValueDenotes S t.mem t.snk slot p.value ∨
      ParserNullPlaceholder t.snk slot)
    (hkc : ParserKeyCacheContent t)
    (hstack : t.snk.base.refs.stack =
      (if s.snk.base.frames = [] then s.snk.base.refs.stack
       else s.snk.base.refs.stack ++ [slot]))
    (hpres : HeapStackPres s t)
    (hpay : HeapPayloadSame s.snk.base.refs.inv.heap
      t.snk.base.refs.inv.heap)
    (hpend : s.snk.base.pending ≠ none → t.snk.base.pending ≠ none) :
    ValueStepFullK S s (.ok t) model := by
  rw [hModel]
  refine ⟨⟨?_, ?_⟩, hkc⟩
  · unfold ParseValueStepDenotes
    try dsimp only
    exact ⟨hti, htdoc, htn, hinv, slot, hroot, hval⟩
  · unfold ValueStepShape
    try dsimp only
    exact ⟨slot, hroot, hframes, hstack, hpres, hpay, hpend⟩

private theorem parseValueStepFullCarriedK_error_nonrefused
    {S : Singletons} {s t : ParserState} {err : ScanError}
    {old : List ObjId}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (hne : err ≠ .refused) :
    ValueStepFullCarriedK S s old (.error t err) step := by
  refine ⟨?_, trivial, trivial⟩
  cases err with
  | refused => exact absurd rfl hne
  | pyError => cases step <;> simp [ParseValueStepDenotes]
  | noMemory => cases step <;> simp [ParseValueStepDenotes]
  | badTape => cases step <;> simp [ParseValueStepDenotes]
  | other e => cases step <;> simp [ParseValueStepDenotes]

private theorem valueStepFullCarriedK_of_ok_facts {S : Singletons}
    {s t : ParserState} {p : ModelFused.Parsed s.i} {old : List ObjId}
    {slot : Option ObjId} {model : ModelFused.Step (ModelFused.Parsed s.i)}
    (hModel : model = .done p)
    (hti : t.i = p.next)     (htdoc : t.doc = s.doc) (htn : t.n = s.n)
    (hinv : ParserInv S t)
    (hframes : t.snk.base.frames =
      (match slot with
       | some _ => s.snk.base.frames
       | none => markLastFailed s.snk.base.frames))
    (hroot : ParserRootSlot t.snk slot)
    (hval : ParserValueDenotes S t.mem t.snk slot p.value ∨
      ParserNullPlaceholder t.snk slot)
    (hkc : ParserKeyCacheContent t)
    (hstack : t.snk.base.refs.stack =
      (if s.snk.base.frames = [] then s.snk.base.refs.stack
       else s.snk.base.refs.stack ++ [slot]))
    (hpres : HeapStackPres s t)
    (hreach : HeapPayloadPreservedOnReachable s t old)
    (hpay : HeapPayloadPreservedOn s t old)
    (hnores : HeapNoResurrectionOn s t old)
    (hpend : s.snk.base.pending ≠ none → t.snk.base.pending ≠ none) :
    ValueStepFullCarriedK S s old (.ok t) model := by
  rw [hModel]
  refine ⟨?_, ?_, hkc⟩
  · unfold ParseValueStepDenotes
    try dsimp only
    exact ⟨hti, htdoc, htn, hinv, slot, hroot, hval⟩
  · unfold ValueStepShapeCarried
    try dsimp only
    exact ⟨slot, hroot, hframes, hstack, hpres, hreach, hpay, hnores, hpend⟩

private theorem valueStepFullCarriedK_of_full {S : Singletons}
    {s : ParserState} {old : List ObjId} {r : ScanOutcome ParserState}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (hfull : ValueStepFullK S s r step)
    (hold : HeapOldLive s old)
    (hsub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) :
    ValueStepFullCarriedK S s old r step := by
  refine ⟨hfull.1.1, ?_, hfull.2⟩
  cases r with
  | ok t =>
      cases step with
      | done p =>
          have hden := hfull.1.1
          simp only [ParseValueStepDenotes] at hden
          rcases hden with ⟨_, _, _, hinvT, _, _, _⟩
          have hs := hfull.1.2
          simp only [ValueStepShape] at hs
          rcases hs with ⟨slot, hroot, hfr, hstk, hpres, hpay, hpend⟩
          have hroots : ∀ x ∈ old, ∀ c : HeapObject,
              s.snk.base.refs.inv.heap.lookup x = some c →
                ∃ c' : HeapObject,
                  t.snk.base.refs.inv.heap.lookup x = some c' ∧
                    c'.obj = c.obj := by
            intro x hx c hl
            exact hpres x c hl (hsub x hx)
          have hreach : HeapPayloadPreservedOnReachable s t old :=
            HeapPayloadPreservedOnReachable.of_root_survives (S := S)
              hpay hroots hinvT.dom.valid.1.1.1
          unfold ValueStepShapeCarried
          exact ⟨slot, hroot, hfr, hstk, hpres, hreach,
            HeapPayloadSame.toOn hpay, (by intro x hx _; exact hold x hx),
            hpend⟩
      | bad rr => trivial
      | depth o => trivial
      | exhausted => trivial
  | error t e => trivial
  | outOfFuel t => trivial

/-- Promote a full value step with all-heap payload preservation into the
carried form plus its source-true all-heap payload companion. -/
theorem ValueStepFullK.toCarriedPayload {S : Singletons}
    {s : ParserState} {old : List ObjId} {r : ScanOutcome ParserState}
    {step : ModelFused.Step (ModelFused.Parsed s.i)}
    (hfull : ValueStepFullK S s r step) (hold : HeapOldLive s old)
    (hsub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id) :
    ValueStepFullCarriedKPayload S s old r step := by
  refine ⟨valueStepFullCarriedK_of_full (S := S) (old := old) hfull hold hsub, ?_⟩
  cases r with
  | ok t =>
      cases step with
      | done p =>
          have hs := hfull.1.2
          simp only [ValueStepShape] at hs
          rcases hs with ⟨slot, hroot, hfr, hstk, hpres, hpay, hpend⟩
          exact hpay
      | bad rr => exact absurd hfull.1.1 (by simp [ParseValueStepDenotes])
      | depth o => exact absurd hfull.1.1 (by simp [ParseValueStepDenotes])
      | exhausted => exact absurd hfull.1.1 (by simp [ParseValueStepDenotes])
  | error t e => trivial
  | outOfFuel t => trivial

private theorem openState_parserInv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (hi : s.i < s.n) :
    ParserInv S (openState s) := by
  unfold openState
  have hbase : ParserInv S { s with i := s.i + 1 } :=
    ParserInv.set_i hinv (by omega)
  exact (parserSkipWsInv (S := S) hbase).1

private theorem openState_keyCacheContent {s : ParserState}
    (h : ParserKeyCacheContent s) :
    ParserKeyCacheContent (openState s) := by
  unfold openState
  have hbase : ParserKeyCacheContent { s with i := s.i + 1 } := by
    unfold ParserKeyCacheContent at h ⊢
    simpa using h
  exact parserSkipWs_keyCacheContent hbase

/-- Nested array simulation step: an inner array loop simulation at fuels
`(f, mf)` and depth `depth` yields the outer array-entry simulation at
`(f + 1, mf + 1)`. -/
theorem arrayAuxSimAt_succ {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E) {f mf depth : Nat}
    (hloop : ArrayLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f mf depth) :
    ArrayAuxSimAtFull S A E hA hL hU ass (f + 1) (mf + 1) depth := by
  intro old s hinv hcontent hOldSub hi hopen hdepth hsbound hmbound
  let H := sourceFullInvOps S A E hA hL hU
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hnotdepth : ¬ depth ≥ ModelFused.maxDepth := by
    intro hge
    rw [maxDepth_eq_sinkMaxDepth] at hge
    omega
  have hmodelEq : ModelFused.parseValue s.doc s.i depth (mf + 1) =
      (match s.doc[skipFrom s.doc (s.i + 1)]? with
       | some 0x5D =>
           ModelFused.Step.done
             ⟨.array [], skipFrom s.doc (s.i + 1) + 1,
               ModelFused.lt_skipFrom_succ s.doc s.i⟩
       | _ =>
           match ModelFused.parseElemsTail s.doc
               (skipFrom s.doc (s.i + 1)) (depth + 1) mf with
           | .done t =>
               ModelFused.Step.done
                 ⟨.array t.values, t.next,
                   ModelFused.lt_of_skipFrom_lt s.doc t.moved⟩
           | .bad r => .bad r
           | .depth o => .depth o
           | .exhausted => .exhausted) := by
    simp [ModelFused.parseValue_succ, hopen, hnotdepth]
    cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
    | none =>
        simp [hbyte]
        cases htail : ModelFused.parseElemsTail s.doc
            (skipFrom s.doc (s.i + 1)) (depth + 1) mf with
        | done t =>
            apply congrArg ModelFused.Step.done
            exact parsed_ext' rfl rfl
        | bad r => rfl
        | depth o => rfl
        | exhausted => rfl
    | some b =>
        by_cases hb : b = 0x5D
        · subst b
          simp [hbyte]
        · simp [hbyte, hb]
          cases htail : ModelFused.parseElemsTail s.doc
              (skipFrom s.doc (s.i + 1)) (depth + 1) mf with
          | done t =>
              apply congrArg ModelFused.Step.done
              exact parsed_ext' rfl rfl
          | bad r => rfl
          | depth o => rfl
          | exhausted => rfl
  let s1 := openState s
  have hs1doc : s1.doc = s.doc := (openState_frame s).1
  have hs1n : s1.n = s.n := (openState_frame s).2.1
  have hs1snk : s1.snk = s.snk := (openState_frame s).2.2.1
  have hs1mem : s1.mem = s.mem := (openState_frame s).2.2.2.1
  have hs1i : s1.i = skipFrom s.doc (s.i + 1) :=
    openState_i_eq_skipFrom hinv hi
  have hguard_eq : (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) ↔
      (s.doc[skipFrom s.doc (s.i + 1)]? = some 0x5D) := by
    constructor
    · intro hg
      rw [hs1doc, hs1i] at hg
      exact hg.2
    · intro hc
      have hltDoc := (ByteString.getElem?_eq_some_iff.mp hc).1
      refine ⟨?_, ?_⟩
      · rw [hs1i, hs1n, hinv.docShape]
        have hltDoc' : skipFrom s.doc (s.i + 1) < s.doc.size := by
          simpa [ByteString.length_eq_size] using hltDoc
        exact hltDoc'
      · rw [hs1doc, hs1i]
        exact hc
  have hsrc : parseArrayAuxInv H (f + 1) depth s =
      if s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D then
        failCallOutcome (pushBuiltDom H.ops H.A H.E false
          { s1 with i := s1.i + 1 })
      else
        tryFailCall (sinkBeginCall false)
          (fun s2 => parseArrayLoopInv H f depth s2) s1 := by
    unfold parseArrayAuxInv
    try dsimp only
  by_cases hclose : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x5D
  · have hguard : s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D :=
      hguard_eq.mpr hclose
    have hnext : s.i < skipFrom s.doc (s.i + 1) + 1 := by
      have hge := ModelFused.skipFrom_ge s.doc (s.i + 1)
      omega
    have hnextLe : skipFrom s.doc (s.i + 1) + 1 ≤ s.n := by
      have hltDoc := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have hltDoc' : skipFrom s.doc (s.i + 1) < s.doc.size := by
        simpa [ByteString.length_eq_size] using hltDoc
      rw [hinv.docShape]
      omega
    have hs1eq : s1 = { s with i := skipFrom s.doc (s.i + 1) } :=
      openState_eq_set_i hinv hi
    have hstateEq : ({ s1 with i := s1.i + 1 } : ParserState) =
        { s with i := skipFrom s.doc (s.i + 1) + 1 } := by
      simp [hs1eq, hs1i]
    have hsrcBranch : parseArrayAuxInv H (f + 1) depth s =
        failCallOutcome (pushBuiltDom H.ops H.A H.E false
          { s with i := skipFrom s.doc (s.i + 1) + 1 }) := by
      rw [hsrc, if_pos hguard, hstateEq]
    have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
      hA hL hU hinv hcontent hnext hnextLe false
      (parseArrayAuxInv H (f + 1) depth s) hsrcBranch
    have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
      hfull holdOld hOldSub
    have hmodelBranch : ModelFused.parseValue s.doc s.i depth (mf + 1) =
        ModelFused.Step.done
          ⟨(if false then
              (LeanLLVM.JSON.Value.object [] : LeanLLVM.JSON.Value)
            else (.array [] : LeanLLVM.JSON.Value)),
            skipFrom s.doc (s.i + 1) + 1, hnext⟩ := by
      rw [hmodelEq]
      simp only [hclose]
      apply congrArg ModelFused.Step.done
      exact parsed_ext' rfl rfl
    rw [hmodelBranch]
    simpa [H] using hcarried
  · have hguardFalse : ¬ (s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D) := by
      intro hg
      exact hclose (hguard_eq.mp hg)
    have hsourceNon : parseArrayAuxInv H (f + 1) depth s =
        tryFailCall (sinkBeginCall false)
          (fun s2 => parseArrayLoopInv H f depth s2) s1 := by
      rw [hsrc, if_neg hguardFalse]
    have hinv1 : ParserInv S s1 := openState_parserInv hinv hi
    have hcontent1 : ParserKeyCacheContent s1 :=
      openState_keyCacheContent hcontent
    cases hbegin : sinkBeginCall false s1 with
    | mk s2 res =>
        cases res with
        | error e =>
            have hb := sinkBeginCallInv (S := S) hinv1 false
            simp only [hbegin] at hb
            try dsimp only at hb
            rcases hb with ⟨-, -, -, -, -, -, -, -, hmatch⟩
            try dsimp only at hmatch
            rcases hmatch with ⟨heBad, hs2eq⟩
            have hsourceOut : parseArrayAuxInv H (f + 1) depth s =
                .error s2 (ScanError.ofFail e) := by
              rw [hsourceNon]
              exact tryFailCall_error _ _ hbegin
            subst e
            subst s2
            rw [hsourceOut]
            exact parseValueStepFullCarriedK_error_nonrefused
              (step := ModelFused.parseValue s.doc s.i depth (mf + 1))
              (ScanError.ofFail_ne_refused _)
        | ok u =>
            cases u
            have hsourceOut : parseArrayAuxInv H (f + 1) depth s =
                parseArrayLoopInv H f depth s2 := by
              rw [hsourceNon]
              exact tryFailCall_ok _ _ hbegin
            rw [hsourceOut]
            have hb := sinkBeginCallInv (S := S) hinv1 false
            simp only [hbegin] at hb
            try dsimp only at hb
            rcases hb with ⟨hinv2, hdoc2, hn2, hi2, href2, hsh2, hco2,
              hkc2, hbmatch⟩
            try dsimp only at hbmatch
            rcases hbmatch with ⟨hb_frames, hb_flen, hb_refs, hb_cap, hb_on,
              hb_pend, hb_scratch, hb_key, hb_cacheEn, hb_sp, hb_cp, hb_ce,
              hb_mem⟩
            have hcontent2 : ParserKeyCacheContent s2 := by
              have hinvEq : s2.snk.base.refs.inv = s1.snk.base.refs.inv :=
                congrArg (fun rf : FusedRefs => rf.inv) hb_refs
              have hheap : ∀ (x : ObjId) (c : HeapObject),
                  s1.snk.base.refs.inv.heap.lookup x = some c →
                    ∃ c' : HeapObject,
                      s2.snk.base.refs.inv.heap.lookup x = some c' ∧
                        c'.obj = c.obj := by
                intro x c hl
                exact ⟨c, by rw [hinvEq]; exact hl, rfl⟩
              exact parserKeyCacheContent_of_heap_lookup
                (congrArg GlobalKeyCache.single hkc2)
                (congrArg GlobalKeyCache.table hkc2)
                hb_key hheap hcontent1
            let rest := s.snk.base.frames
            let frame : FusedFrame :=
              { isObject := false, start := s.snk.base.refs.stack.length,
                failed := false }
            have hs2doc : s2.doc = s.doc := by rw [hdoc2, hs1doc]
            have hs2n : s2.n = s.n := by rw [hn2, hs1n]
            have hs2i : s2.i = skipFrom s.doc (s.i + 1) := by
              rw [hi2, hs1i]
            have hs1frames : s1.snk.base.frames = s.snk.base.frames := by
              rw [hs1snk]
            have hs1stack : s1.snk.base.refs.stack =
                s.snk.base.refs.stack := by
              rw [hs1snk]
            have hs2refs : s2.snk.base.refs = s.snk.base.refs := by
              simpa [hs1snk] using hb_refs
            have hs2stack : s2.snk.base.refs.stack =
                s.snk.base.refs.stack := by
              rw [hs2refs]
            have hs2inv : s2.snk.base.refs.inv = s.snk.base.refs.inv := by
              rw [hs2refs]
            have hspending : s2.snk.base.pending = s.snk.base.pending := by
              simpa [hs1snk] using hb_pend
            have hframes2 : s2.snk.base.frames = rest ++ [frame] := by
              rw [hb_frames, hs1frames, hs1stack]
            have hframe2 : ArrayFrameInv S s2 rest frame [] := by
              refine ⟨hframes2, rfl, rfl, ?_, ?_, ?_⟩
              · simp [frame, hs2stack]
              · have hslice : ((s2.snk.base.refs.stack.drop frame.start).take
                    (s2.snk.base.refs.stack.length - frame.start)) = [] := by
                  have hlen : frame.start = s2.snk.base.refs.stack.length := by
                    simp [frame, hs2stack]
                  rw [hlen]
                  simp
                rw [hslice]
                exact ParserSlotValuesDenote.nil
              · intro slot hm
                have hslice : ((s2.snk.base.refs.stack.drop frame.start).take
                    (s2.snk.base.refs.stack.length - frame.start)) = [] := by
                  have hlen : frame.start = s2.snk.base.refs.stack.length := by
                    simp [frame, hs2stack]
                  rw [hlen]
                  simp
                rw [hslice] at hm
                cases hm
            have hi2ge : s.i + 1 ≤ s2.i := by
              have hge := ModelFused.skipFrom_ge s.doc (s.i + 1)
              omega
            have hsbound2 : 2 * (s2.n - s2.i) + 1 ≤ f := by
              rw [hs2n]
              omega
            have hL : s.i + 1 ≤ ByteString.length s.doc := by
              rw [ByteString.length_eq_size, ← hinv.docShape]
              omega
            have hs2ile : s2.i ≤ ByteString.length s.doc := by
              rw [hs2i]
              exact skipFrom_le_length s.doc (s.i + 1) hL
            have hsub : ByteString.length s.doc - s2.i ≤
                ByteString.length s.doc - (s.i + 1) :=
              Nat.sub_le_sub_left (by omega : s.i + 1 ≤ s2.i) _
            have hmbound2 : 2 * (s2.doc.length - s2.i) + 2 ≤ mf := by
              rw [hs2doc]
              have hbound := hmbound
              have hle2 : ByteString.length s.doc - s2.i ≤ s.doc.length - s.i := by
                have hside : s.i + 1 ≤ ByteString.length s.doc := hL
                omega
              omega
            let s3 : ParserState := { s2 with i := skipFrom s.doc (s.i + 1) }
            have hs3eq : s3 = s2 :=
              parserState_eq_of (s := s3) (t := s2)
                rfl rfl (by show skipFrom s.doc (s.i + 1) = s2.i; exact hs2i.symm)
                rfl rfl rfl rfl rfl rfl
            rw [← hs3eq]
            have hsbound3 : 2 * (s3.n - s3.i) + 1 ≤ f := by
              simpa [hs3eq] using hsbound2
            have hmbound3 : 2 * (s3.doc.length - s3.i) + 2 ≤ mf := by
              simpa [hs3eq] using hmbound2
            let innerOld : List ObjId :=
              (s3.snk.base.refs.stack.take frame.start).filterMap id
            have hloopRel : ArrayLoopRelFull S s3 rest frame innerOld []
                (parseArrayLoopInv H f depth s3)
                (ModelFused.parseElemsTail s.doc
                  (skipFrom s.doc (s.i + 1)) (depth + 1) mf) := by
              have hraw :=
                hloop innerOld s3 rest frame []
                  (s3.snk.base.refs.stack.take frame.start)
                  (by simpa [hs3eq] using hinv2)
                  (by simpa [hs3eq] using hcontent2)
                  (by simpa [hs3eq] using hframe2)
                  rfl rfl hsbound3 hmbound3 rfl
              have hraw' : ArrayLoopRelFull S s3 rest frame innerOld []
                  (parseArrayLoopInv H f depth s3)
                  (ModelFused.parseElemsTail s2.doc
                    (skipFrom s.doc (s.i + 1)) (depth + 1) mf) := hraw
              rw [hs2doc] at hraw'
              exact hraw'
            have htailBound : 2 * (s.doc.length -
                skipFrom s.doc (s.i + 1)) + 2 ≤ mf := by
              simpa [hs2doc, hs2i] using hmbound2
            cases htail : ModelFused.parseElemsTail s.doc
                (skipFrom s.doc (s.i + 1)) (depth + 1) mf with
            | done tail =>
                rw [htail] at hloopRel
                have hmoved : s.i < tail.next := by
                  have hge := ModelFused.skipFrom_ge s.doc (s.i + 1)
                  have hm := tail.moved
                  omega
                let pAux : ModelFused.Parsed s.i :=
                  ⟨.array tail.values, tail.next, hmoved⟩
                have hmodelDone : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                    ModelFused.Step.done pAux := by
                  rw [hmodelEq]
                  cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                  | none =>
                      simp only [hbyte]
                      rw [htail]
                  | some b =>
                      by_cases hb5 : b = 0x5D
                      · subst b
                        exact absurd hbyte hclose
                      · simp [hbyte, hb5]
                        rw [htail]
                cases hsrcLoop : parseArrayLoopInv H f depth s3 with
                | ok t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, hshape⟩
                    simp only [ArrayLoopRel] at hbase
                    simp only [ContainerLoopCloseShapeOld] at hshape
                    rcases hbase with ⟨hti, htdocT, htnT, hinvT, slot1,
                      hroot1, hval1⟩
                    rcases hshape with ⟨hkcT, slot2, hroot2, hfrS, hstkS,
                      hHeapIds, hReachInner, hPayInner, hNoResInner, hpendS⟩
                    have hslot : slot1 = slot2 :=
                      parserRootSlot_unique hroot1 hroot2
                    rw [← hslot] at hfrS hstkS
                    rw [show rest = s.snk.base.frames from rfl] at hfrS hstkS
                    rw [hs3eq, hs2stack] at hstkS
                    have hfstart : frame.start = s.snk.base.refs.stack.length := rfl
                    rw [hfstart, List.take_length] at hstkS
                    have hs3stack : s3.snk.base.refs.stack =
                        s.snk.base.refs.stack := by
                      rw [hs3eq, hs2stack]
                    have hfstart3 : frame.start = s3.snk.base.refs.stack.length := by
                      simp [frame, hs3stack]
                    have hinnerEq :
                        (s3.snk.base.refs.stack.take frame.start).filterMap id =
                          s.snk.base.refs.stack.filterMap id := by
                      rw [hfstart3, List.take_length, hs3stack]
                    have hval : ParserValueDenotes S t.mem t.snk slot1 pAux.value ∨
                        ParserNullPlaceholder t.snk slot1 := by
                      rcases hval1 with hv | hp
                      · left
                        simpa [pAux] using hv
                      · right
                        exact hp
                    have hpres : HeapStackPres s t := by
                      intro x c hl hx
                      have hl2 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                        simpa [hs3eq, hs2inv] using hl
                      have hx2 : x ∈ ((s3.snk.base.refs.stack.take frame.start).filterMap id) := by
                        rw [hinnerEq]
                        exact hx
                      exact hHeapIds x c hl2 hx2
                    have hsubInner : ∀ x ∈ old,
                        x ∈ (s3.snk.base.refs.stack.take frame.start).filterMap id := by
                      intro x hx
                      rw [hinnerEq]
                      exact hOldSub x hx
                    have hs3heap : s3.snk.base.refs.inv.heap =
                        s.snk.base.refs.inv.heap := by
                      rw [hs3eq, hs2inv]
                    have hReachInnerS : HeapPayloadPreservedOnReachable s t innerOld := by
                      intro x c hr hl
                      have hr3 : SlotHeapReachable s3.snk.base.refs.inv.heap
                          innerOld x := by
                        rw [hs3heap]
                        exact hr
                      have hl3 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                        rw [hs3heap]
                        exact hl
                      exact hReachInner x c hr3 hl3
                    have hReach : HeapPayloadPreservedOnReachable s t old :=
                      HeapPayloadPreservedOnReachable.mono_roots (s := s) (t := t)
                        hsubInner hReachInnerS
                    have hpay : HeapPayloadPreservedOn s t old := by
                      intro x hx c c' hl hl'
                      have hl3 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                        simpa [hs3eq, hs2inv] using hl
                      exact hPayInner x (hsubInner x hx) c c' hl3 hl'
                    have hnores : HeapNoResurrectionOn s t old := by
                      intro x hx htne
                      have hinner := hNoResInner x (hsubInner x hx) htne
                      simpa [hs3eq, hs2inv] using hinner
                    have hpend : s.snk.base.pending ≠ none →
                        t.snk.base.pending ≠ none := by
                      intro hp
                      have hp2 : s2.snk.base.pending ≠ none := by
                        rw [hspending]
                        exact hp
                      exact hpendS hp2
                    exact valueStepFullCarriedK_of_ok_facts (S := S) (s := s)
                      (t := t) (old := old) (p := pAux) (slot := slot1)
                      (model := ModelFused.parseValue s.doc s.i depth (mf + 1))
                      hmodelDone (by simpa [pAux] using hti)
                      (htdocT.trans hs2doc) (htnT.trans hs2n) hinvT
                      hfrS hroot1 hval hkcT hstkS hpres hReach hpay hnores hpend
                | error t err =>
                    rw [hsrcLoop] at hloopRel
                    by_cases hne : err = .refused
                    · subst err
                      rcases hloopRel with ⟨hbase, _⟩
                      simp only [ArrayLoopRel] at hbase
                      try exact False.elim hbase
                    · rw [hmodelDone]
                      exact parseValueStepFullCarriedK_error_nonrefused hne
                | outOfFuel t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, _⟩
                    simp only [ArrayLoopRel] at hbase
                    try exact False.elim hbase
            | bad rr =>
                rw [htail] at hloopRel
                have hmodelBad : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                    .bad rr := by
                  rw [hmodelEq]
                  cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                  | none =>
                      simp only [hbyte]
                      rw [htail]
                  | some b =>
                      by_cases hb5 : b = 0x5D
                      · subst b
                        exact absurd hbyte hclose
                      · simp [hbyte, hb5]
                        rw [htail]
                cases hsrcLoop : parseArrayLoopInv H f depth s3 with
                | ok t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, _⟩
                    simp only [ArrayLoopRel] at hbase
                    try exact False.elim hbase
                | error t err =>
                    rw [hsrcLoop] at hloopRel
                    by_cases hne : err = .refused
                    · subst err
                      rcases hloopRel with ⟨hbase, _⟩
                      simp only [ArrayLoopRel] at hbase
                      rcases hbase with ⟨hrefT, htdocT, htnT, hinvT⟩
                      have hrefS : t.refusal =
                          parserRefusalOfModel s rr := by
                        rw [hrefT]
                        unfold parserRefusalOfModel
                        rw [hs2n]
                      have hdocT' : t.doc = s.doc := htdocT.trans hs2doc
                      have hnT' : t.n = s.n := htnT.trans hs2n
                      rw [hmodelBad]
                      refine ⟨⟨hrefS, hdocT', hnT', hinvT⟩, trivial, trivial⟩
                    · rw [hmodelBad]
                      exact parseValueStepFullCarriedK_error_nonrefused hne
                | outOfFuel t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, _⟩
                    simp only [ArrayLoopRel] at hbase
                    try exact False.elim hbase
            | depth o =>
                rw [htail] at hloopRel
                have hmodelDepth : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                    .depth o := by
                  rw [hmodelEq]
                  cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                  | none =>
                      simp only [hbyte]
                      rw [htail]
                  | some b =>
                      by_cases hb5 : b = 0x5D
                      · subst b
                        exact absurd hbyte hclose
                      · simp [hbyte, hb5]
                        rw [htail]
                cases hsrcLoop : parseArrayLoopInv H f depth s3 with
                | ok t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, _⟩
                    simp only [ArrayLoopRel] at hbase
                    try exact False.elim hbase
                | error t err =>
                    rw [hsrcLoop] at hloopRel
                    by_cases hne : err = .refused
                    · subst err
                      rcases hloopRel with ⟨hbase, _⟩
                      simp only [ArrayLoopRel] at hbase
                      rcases hbase with ⟨hrefT, htdocT, htnT, hinvT⟩
                      have hrefS : t.refusal =
                          parserDepthRefusalOfModel s o := by
                        rw [hrefT]
                        unfold parserDepthRefusalOfModel
                        rw [hs2n]
                      have hdocT' : t.doc = s.doc := htdocT.trans hs2doc
                      have hnT' : t.n = s.n := htnT.trans hs2n
                      rw [hmodelDepth]
                      refine ⟨⟨hrefS, hdocT', hnT', hinvT⟩, trivial, trivial⟩
                    · rw [hmodelDepth]
                      exact parseValueStepFullCarriedK_error_nonrefused hne
                | outOfFuel t =>
                    rw [hsrcLoop] at hloopRel
                    rcases hloopRel with ⟨hbase, _⟩
                    simp only [ArrayLoopRel] at hbase
                    try exact False.elim hbase
            | exhausted =>
                exact absurd htail
                  (ModelFused.parseElemsTail_ne_exhausted s.doc
                    (skipFrom s.doc (s.i + 1)) (depth + 1) mf htailBound)

private theorem parseMembersTail_not_quote_local {bs : Bytes}
    {i childDepth fuel : Nat}
    (hfuel : 0 < fuel)
    (hnotquote : ¬ (i < bs.size ∧ bs[i]? = some 0x22)) :
    ModelFused.parseMembersTail bs i childDepth fuel =
      .bad { reason := ModelFused.RefusalReason.unexpectedByte, offset := i } := by
  cases fuel with
  | zero => omega
  | succ f =>
      unfold ModelFused.parseMembersTail
      cases hb : bs[i]? with
      | none => rfl
      | some b =>
          by_cases hb22 : b = 0x22
          · subst b
            exact absurd ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, hb⟩
              hnotquote
          · split
            · rename_i h
              have hEq : b = 0x22 := by injection h
              exact absurd hEq hb22
            · rfl

private theorem objectAux_invalid_full {S : Singletons}
    {s s1 : ParserState} (old : List ObjId) (hold : HeapOldLive s old)
    (hs1doc : s1.doc = s.doc) (hs1n : s1.n = s.n)
    (hinv1 : ParserInv S s1) (hoff : s1.i ≤ s1.n) :
    ValueStepFullCarriedK S s old
      (returnErrorOutcome
        (parserFailSource s1 sinkReasonUnexpectedByte s1.i))
      (.bad { reason := ModelFused.RefusalReason.unexpectedByte,
              offset := s1.i }) := by
  have hsrcEq : returnErrorOutcome
        (parserFailSource s1 sinkReasonUnexpectedByte s1.i) =
      .error { s1 with refusal :=
        { reason := sinkReasonUnexpectedByte, offset := s1.i,
          depth := false } } .refused := rfl
  rw [hsrcEq]
  refine ⟨?_, trivial, trivial⟩
  unfold ParseValueStepDenotes
  try dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmin : s1.i ≤ s.n := by rw [← hs1n]; exact hoff
    show ({ reason := sinkReasonUnexpectedByte, offset := s1.i,
            depth := false } : ParserRefusal) =
      parserRefusalOfModel s
        { reason := ModelFused.RefusalReason.unexpectedByte, offset := s1.i }
    unfold parserRefusalOfModel
    simp [Nat.min_eq_left hmin, sinkReasonOfModel, sinkReasonUnexpectedByte]
  · simp [hs1doc]
  · simp [hs1n]
  · refine ParserInv.set_refusal hinv1 ?_
    constructor
    · simpa using hoff
    · intro h
      simp at h

/-- Model value-step equality for the object container branch. -/
private theorem objectParseValue_succ_eq (bs : Bytes) (i depth mf : Nat)
    (hopen : bs[i]? = some 0x7B) (hnotdepth : ¬ depth ≥ ModelFused.maxDepth) :
    ModelFused.parseValue bs i depth (mf + 1) =
      (match bs[skipFrom bs (i + 1)]? with
       | some 0x7D =>
           ModelFused.Step.done
             ⟨.object [], skipFrom bs (i + 1) + 1,
               ModelFused.lt_skipFrom_succ bs i⟩
       | _ =>
           match ModelFused.parseMembersTail bs
               (skipFrom bs (i + 1)) (depth + 1) mf with
           | .done t =>
               ModelFused.Step.done
                 ⟨.object t.members, t.next,
                   ModelFused.lt_of_skipFrom_lt bs t.moved⟩
           | .bad r => .bad r
           | .depth o => .depth o
           | .exhausted => .exhausted) := by
  simp [ModelFused.parseValue_succ, hopen, hnotdepth]
  cases hbyte : bs[skipFrom bs (i + 1)]? with
  | none =>
      simp [hbyte]
      cases htail : ModelFused.parseMembersTail bs
          (skipFrom bs (i + 1)) (depth + 1) mf with
      | done t =>
          apply congrArg ModelFused.Step.done
          exact parsed_ext' rfl rfl
      | bad r => rfl
      | depth o => rfl
      | exhausted => rfl
  | some b =>
      by_cases hb : b = 0x7D
      · subst b
        simp [hbyte]
      · simp [hbyte, hb]
        cases htail : ModelFused.parseMembersTail bs
            (skipFrom bs (i + 1)) (depth + 1) mf with
        | done t =>
            apply congrArg ModelFused.Step.done
            exact parsed_ext' rfl rfl
        | bad r => rfl
        | depth o => rfl
        | exhausted => rfl

/-- Nested object simulation step: an inner object loop simulation at fuels
`(f, mf)` and depth `depth` yields the outer object-entry simulation at
`(f + 1, mf + 1)`. -/
theorem objectAuxSimAt_succ {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E) {f mf depth : Nat}
    (hloop : ObjectLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f mf depth) :
    ObjectAuxSimAtFull S A E hA hL hU ass (f + 1) (mf + 1) depth := by
  intro old s hinv hcontent hOldSub hi hopen hdepth hsbound hmbound
  let H := sourceFullInvOps S A E hA hL hU
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hnotdepth : ¬ depth ≥ ModelFused.maxDepth := by
    intro hge
    rw [maxDepth_eq_sinkMaxDepth] at hge
    omega
  have hmodelEq := objectParseValue_succ_eq s.doc s.i depth mf hopen hnotdepth
  let s1 := openState s
  have hs1doc : s1.doc = s.doc := (openState_frame s).1
  have hs1n : s1.n = s.n := (openState_frame s).2.1
  have hs1snk : s1.snk = s.snk := (openState_frame s).2.2.1
  have hs1i : s1.i = skipFrom s.doc (s.i + 1) :=
    openState_i_eq_skipFrom hinv hi
  have hs1eq : s1 = { s with i := skipFrom s.doc (s.i + 1) } :=
    openState_eq_set_i hinv hi
  have hinv1 : ParserInv S s1 := openState_parserInv hinv hi
  have hcontent1 : ParserKeyCacheContent s1 := openState_keyCacheContent hcontent
  have hsrc : parseObjectAuxInv H (f + 1) depth s =
      (if s1.i ≥ s1.n then
         returnErrorOutcome
           (parserFailSource s1 sinkReasonUnexpectedByte s1.i)
       else if s1.doc[s1.i]? = some 0x7D then
         failCallOutcome
           (pushBuiltDom H.ops H.A H.E true { s1 with i := s1.i + 1 })
       else if s1.doc[s1.i]? = some 0x22 then
         tryFailCall (sinkBeginCall true)
           (fun s2 => parseObjectLoopInv H f depth s2) s1
       else
         returnErrorOutcome
           (parserFailSource s1 sinkReasonUnexpectedByte s1.i)) := by
    unfold parseObjectAuxInv
    try dsimp only
  have hnext : s.i < skipFrom s.doc (s.i + 1) + 1 := by
    have hge := ModelFused.skipFrom_ge s.doc (s.i + 1)
    omega
  have hfuelPos : 0 < mf := by
    have hlen : s.i < s.doc.length := by
      rw [ByteString.length_eq_size, ← hinv.docShape]
      exact hi
    omega
  by_cases hclose : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x7D
  · have hbyteS1 : s1.doc[s1.i]? = some 0x7D := by
      rw [hs1doc, hs1i]
      exact hclose
    have hnextLe : skipFrom s.doc (s.i + 1) + 1 ≤ s.n := by
      have hltDoc := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have hltDoc' : skipFrom s.doc (s.i + 1) < s.doc.size := by
        simpa [ByteString.length_eq_size] using hltDoc
      rw [hinv.docShape]
      omega
    have hgeFalse : ¬ s1.i ≥ s1.n := by
      have hltDoc := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have hsize : s1.n = s.doc.size := by rw [hs1n, hinv.docShape]
      rw [hs1i, hsize]
      omega
    have hsourceEq : parseObjectAuxInv H (f + 1) depth s =
        failCallOutcome (pushBuiltDom H.ops H.A H.E true
          { s1 with i := s1.i + 1 }) := by
      rw [hsrc, if_neg hgeFalse, if_pos hbyteS1]
    have hstateEq : ({ s1 with i := s1.i + 1 } : ParserState) =
        { s with i := skipFrom s.doc (s.i + 1) + 1 } := by
      simp [hs1eq, hs1i]
    have hsourceBranch : parseObjectAuxInv H (f + 1) depth s =
        failCallOutcome (pushBuiltDom H.ops H.A H.E true
          { s with i := skipFrom s.doc (s.i + 1) + 1 }) := by
      rw [hsourceEq, hstateEq]
    have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
      hA hL hU hinv hcontent hnext hnextLe true
      (parseObjectAuxInv H (f + 1) depth s) hsourceBranch
    have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
      hfull holdOld hOldSub
    have hmodelBranch : ModelFused.parseValue s.doc s.i depth (mf + 1) =
        ModelFused.Step.done
          ⟨(if true then
              (LeanLLVM.JSON.Value.object [] : LeanLLVM.JSON.Value)
            else (.array [] : LeanLLVM.JSON.Value)),
            skipFrom s.doc (s.i + 1) + 1, hnext⟩ := by
      rw [hmodelEq]
      simp only [hclose]
      apply congrArg ModelFused.Step.done
      exact parsed_ext' rfl rfl
    rw [hmodelBranch]
    simpa [H] using hcarried
  · by_cases hge : s1.i ≥ s1.n
    · have hsourceEq : parseObjectAuxInv H (f + 1) depth s =
          returnErrorOutcome
            (parserFailSource s1 sinkReasonUnexpectedByte s1.i) := by
        rw [hsrc, if_pos hge]
      have hnotquote : ¬ (skipFrom s.doc (s.i + 1) < s.doc.size ∧
          s.doc[skipFrom s.doc (s.i + 1)]? = some 0x22) := by
        intro hq
        have hsize : s1.n = s.doc.size := by rw [hs1n, hinv.docShape]
        have hlt : skipFrom s.doc (s.i + 1) < s1.n := by
          rw [hsize]
          exact hq.1
        have hlt' : s1.i < s1.n := by simpa [hs1i] using hlt
        omega
      have hmodelBad : ModelFused.parseValue s.doc s.i depth (mf + 1) =
          .bad { reason := ModelFused.RefusalReason.unexpectedByte,
                 offset := skipFrom s.doc (s.i + 1) } := by
        rw [hmodelEq]
        cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
        | none =>
            simp only [hbyte]
            rw [parseMembersTail_not_quote_local hfuelPos hnotquote]
        | some b =>
            by_cases hb7 : b = 0x7D
            · subst b
              exact absurd hbyte hclose
            · simp [hbyte, hb7]
              rw [parseMembersTail_not_quote_local hfuelPos hnotquote]
      have hbadEq : skipFrom s.doc (s.i + 1) = s1.i := hs1i.symm
      rw [hbadEq] at hmodelBad
      rw [hsourceEq, hmodelBad]
      exact objectAux_invalid_full (S := S) (s := s) (s1 := s1) old holdOld
        hs1doc hs1n hinv1 hinv1.cursorBound
    · have hgeFalse : ¬ s1.i ≥ s1.n := hge
      cases hbyte : s1.doc[s1.i]? with
      | none =>
          have hsourceEq : parseObjectAuxInv H (f + 1) depth s =
              returnErrorOutcome
                (parserFailSource s1 sinkReasonUnexpectedByte s1.i) := by
            rw [hsrc, if_neg hgeFalse]
            rw [if_neg (by rw [hbyte]; simp)]
            rw [if_neg (by rw [hbyte]; simp)]
          have hbNone : s.doc[skipFrom s.doc (s.i + 1)]? = none := by
            simpa [hs1doc, hs1i] using hbyte
          have hnotquote : ¬ (skipFrom s.doc (s.i + 1) < s.doc.size ∧
              s.doc[skipFrom s.doc (s.i + 1)]? = some 0x22) := by
            intro hq
            rw [hbNone] at hq
            cases hq.2
          have hmodelBad : ModelFused.parseValue s.doc s.i depth (mf + 1) =
              .bad { reason := ModelFused.RefusalReason.unexpectedByte,
                     offset := skipFrom s.doc (s.i + 1) } := by
            rw [hmodelEq]
            simp only [hbNone]
            rw [parseMembersTail_not_quote_local hfuelPos hnotquote]
          have hbadEq : skipFrom s.doc (s.i + 1) = s1.i := hs1i.symm
          rw [hbadEq] at hmodelBad
          rw [hsourceEq, hmodelBad]
          exact objectAux_invalid_full (S := S) (s := s) (s1 := s1) old holdOld
            hs1doc hs1n hinv1 hinv1.cursorBound
      | some b =>
          by_cases hb7 : b = 0x7D
          · subst b
            exfalso
            exact hclose (by simpa [hs1doc, hs1i] using hbyte)
          · by_cases hb22 : b = 0x22
            · subst b
              have hsourceNon : parseObjectAuxInv H (f + 1) depth s =
                  tryFailCall (sinkBeginCall true)
                    (fun s2 => parseObjectLoopInv H f depth s2) s1 := by
                rw [hsrc, if_neg hgeFalse]
                rw [if_neg (by rw [hbyte]; simp)]
                rw [if_pos hbyte]
              cases hbegin : sinkBeginCall true s1 with
              | mk s2 res =>
                  cases res with
                  | error e =>
                      have hb := sinkBeginCallInv (S := S) hinv1 true
                      simp only [hbegin] at hb
                      try dsimp only at hb
                      rcases hb with ⟨-, -, -, -, -, -, -, -, hmatch⟩
                      try dsimp only at hmatch
                      rcases hmatch with ⟨heBad, hs2eq⟩
                      have hsourceOut : parseObjectAuxInv H (f + 1) depth s =
                          .error s2 (ScanError.ofFail e) := by
                        rw [hsourceNon]
                        exact tryFailCall_error _ _ hbegin
                      subst e
                      subst s2
                      rw [hsourceOut]
                      exact parseValueStepFullCarriedK_error_nonrefused
                        (step := ModelFused.parseValue s.doc s.i depth (mf + 1))
                        (ScanError.ofFail_ne_refused _)
                  | ok u =>
                      cases u
                      have hsourceOut : parseObjectAuxInv H (f + 1) depth s =
                          parseObjectLoopInv H f depth s2 := by
                        rw [hsourceNon]
                        exact tryFailCall_ok _ _ hbegin
                      rw [hsourceOut]
                      have hb := sinkBeginCallInv (S := S) hinv1 true
                      simp only [hbegin] at hb
                      try dsimp only at hb
                      rcases hb with ⟨hinv2, hdoc2, hn2, hi2, href2, hsh2,
                        hco2, hkc2, hbmatch⟩
                      try dsimp only at hbmatch
                      rcases hbmatch with ⟨hb_frames, hb_flen, hb_refs, hb_cap,
                        hb_on, hb_pend, hb_scratch, hb_key, hb_cacheEn, hb_sp,
                        hb_cp, hb_ce, hb_mem⟩
                      have hcontent2 : ParserKeyCacheContent s2 := by
                        have hinvEq : s2.snk.base.refs.inv = s1.snk.base.refs.inv :=
                          congrArg (fun rf : FusedRefs => rf.inv) hb_refs
                        have hheap : ∀ (x : ObjId) (c : HeapObject),
                            s1.snk.base.refs.inv.heap.lookup x = some c →
                              ∃ c' : HeapObject,
                                s2.snk.base.refs.inv.heap.lookup x = some c' ∧
                                  c'.obj = c.obj := by
                          intro x c hl
                          exact ⟨c, by rw [hinvEq]; exact hl, rfl⟩
                        exact parserKeyCacheContent_of_heap_lookup
                          (congrArg GlobalKeyCache.single hkc2)
                          (congrArg GlobalKeyCache.table hkc2)
                          hb_key hheap hcontent1
                      let rest := s.snk.base.frames
                      let frame : FusedFrame :=
                        { isObject := true,
                          start := s.snk.base.refs.stack.length,
                          failed := false }
                      have hs2doc : s2.doc = s.doc := by rw [hdoc2, hs1doc]
                      have hs2n : s2.n = s.n := by rw [hn2, hs1n]
                      have hs2i : s2.i = skipFrom s.doc (s.i + 1) := by
                        rw [hi2, hs1i]
                      have hs1frames : s1.snk.base.frames = s.snk.base.frames := by
                        rw [hs1snk]
                      have hs1stack : s1.snk.base.refs.stack =
                          s.snk.base.refs.stack := by
                        rw [hs1snk]
                      have hs2refs : s2.snk.base.refs = s.snk.base.refs := by
                        simpa [hs1snk] using hb_refs
                      have hs2stack : s2.snk.base.refs.stack =
                          s.snk.base.refs.stack := by
                        rw [hs2refs]
                      have hs2inv : s2.snk.base.refs.inv =
                          s.snk.base.refs.inv := by
                        rw [hs2refs]
                      have hspending : s2.snk.base.pending =
                          s.snk.base.pending := by
                        simpa [hs1snk] using hb_pend
                      have hframes2 : s2.snk.base.frames = rest ++ [frame] := by
                        rw [hb_frames, hs1frames, hs1stack]
                      have hslice2 : ((s2.snk.base.refs.stack.drop frame.start).take
                          (s2.snk.base.refs.stack.length - frame.start)) = [] := by
                        have hlen : frame.start = s2.snk.base.refs.stack.length := by
                          simp [frame, hs2stack]
                        rw [hlen]
                        simp
                      have hframe2 : ObjectFrameInv S s2 rest frame [] := by
                        refine ⟨hframes2, rfl, rfl, ?_, ?_, ?_⟩
                        · simp [frame, hs2stack]
                        · have hlen : s2.snk.base.refs.stack.length - frame.start = 0 := by
                            simp [frame, hs2stack]
                          simp [hlen]
                        · rw [hslice2]
                          exact ParserDictSlotValuesDenote.nil
                      have hi2ge : s.i + 1 ≤ s2.i := by
                        have hgeS := ModelFused.skipFrom_ge s.doc (s.i + 1)
                        omega
                      have hsbound2 : 2 * (s2.n - s2.i) + 1 ≤ f := by
                        rw [hs2n]
                        omega
                      have hL : s.i + 1 ≤ ByteString.length s.doc := by
                        rw [ByteString.length_eq_size, ← hinv.docShape]
                        omega
                      have hs2ile : s2.i ≤ ByteString.length s.doc := by
                        rw [hs2i]
                        exact skipFrom_le_length s.doc (s.i + 1) hL
                      have hsub : ByteString.length s.doc - s2.i ≤
                          ByteString.length s.doc - (s.i + 1) :=
                        Nat.sub_le_sub_left (by omega : s.i + 1 ≤ s2.i) _
                      have hmbound2 : 2 * (s2.doc.length - s2.i) + 2 ≤ mf := by
                        rw [hs2doc]
                        have hbound := hmbound
                        have hle2 : ByteString.length s.doc - s2.i ≤ s.doc.length - s.i := by
                          have hside : s.i + 1 ≤ ByteString.length s.doc := hL
                          omega
                        omega
                      let s3 : ParserState := { s2 with i := skipFrom s.doc (s.i + 1) }
                      have hs3eq : s3 = s2 :=
                        parserState_eq_of (s := s3) (t := s2)
                          rfl rfl (by show skipFrom s.doc (s.i + 1) = s2.i; exact hs2i.symm)
                          rfl rfl rfl rfl rfl rfl
                      rw [← hs3eq]
                      have hsbound3 : 2 * (s3.n - s3.i) + 1 ≤ f := by
                        simpa [hs3eq] using hsbound2
                      have hmbound3 : 2 * (s3.doc.length - s3.i) + 2 ≤ mf := by
                        simpa [hs3eq] using hmbound2
                      let innerOld : List ObjId :=
                        (s3.snk.base.refs.stack.take frame.start).filterMap id
                      have hloopRel : ObjectLoopRelFull S s3 rest frame innerOld []
                          (parseObjectLoopInv H f depth s3)
                          (ModelFused.parseMembersTail s.doc
                            (skipFrom s.doc (s.i + 1)) (depth + 1) mf) := by
                        have hraw :=
                          hloop innerOld s3 rest frame []
                            (s3.snk.base.refs.stack.take frame.start)
                            (by simpa [hs3eq] using hinv2)
                            (by simpa [hs3eq] using hcontent2)
                            (by simpa [hs3eq] using hframe2)
                            (by
                              have hq : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x22 := by
                                simpa [hs1doc, hs1i] using hbyte
                              simpa [s3, hs2doc] using hq)
                            rfl rfl hsbound3 hmbound3 rfl
                        have hraw' : ObjectLoopRelFull S s3 rest frame innerOld []
                            (parseObjectLoopInv H f depth s3)
                            (ModelFused.parseMembersTail s2.doc
                              (skipFrom s.doc (s.i + 1)) (depth + 1) mf) := hraw
                        rw [hs2doc] at hraw'
                        exact hraw'
                      have htailBound : 2 * (s.doc.length -
                          skipFrom s.doc (s.i + 1)) + 2 ≤ mf := by
                        simpa [hs2doc, hs2i] using hmbound2
                      cases htail : ModelFused.parseMembersTail s.doc
                          (skipFrom s.doc (s.i + 1)) (depth + 1) mf with
                      | done tail =>
                          rw [htail] at hloopRel
                          have hmoved : s.i < tail.next := by
                            have hgeS := ModelFused.skipFrom_ge s.doc (s.i + 1)
                            have hm := tail.moved
                            omega
                          let pAux : ModelFused.Parsed s.i :=
                            ⟨.object tail.members, tail.next, hmoved⟩
                          have hmodelDone : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                              ModelFused.Step.done pAux := by
                            rw [hmodelEq]
                            cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                            | none =>
                                simp only [hbyte]
                                rw [htail]
                            | some b =>
                                by_cases hb7 : b = 0x7D
                                · subst b
                                  exact absurd hbyte hclose
                                · simp [hbyte, hb7]
                                  rw [htail]
                          cases hsrcLoop : parseObjectLoopInv H f depth s3 with
                          | ok t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, hshape⟩
                              simp only [ObjectLoopRel] at hbase
                              simp only [ContainerLoopCloseShapeOld] at hshape
                              rcases hbase with ⟨hti, htdocT, htnT, hinvT, slot1,
                                hroot1, hval1⟩
                              rcases hshape with ⟨hkcT, slot2, hroot2, hfrS, hstkS,
                                hHeapIds, hReachInner, hPayInner, hNoResInner, hpendS⟩
                              have hslot : slot1 = slot2 :=
                                parserRootSlot_unique hroot1 hroot2
                              rw [← hslot] at hfrS hstkS
                              rw [show rest = s.snk.base.frames from rfl] at hfrS hstkS
                              rw [hs3eq, hs2stack] at hstkS
                              have hfstart : frame.start = s.snk.base.refs.stack.length := rfl
                              rw [hfstart, List.take_length] at hstkS
                              have hs3stack : s3.snk.base.refs.stack =
                                  s.snk.base.refs.stack := by
                                rw [hs3eq, hs2stack]
                              have hfstart3 : frame.start = s3.snk.base.refs.stack.length := by
                                simp [frame, hs3stack]
                              have hinnerEq :
                                  (s3.snk.base.refs.stack.take frame.start).filterMap id =
                                    s.snk.base.refs.stack.filterMap id := by
                                rw [hfstart3, List.take_length, hs3stack]
                              have hval : ParserValueDenotes S t.mem t.snk slot1 pAux.value ∨
                                  ParserNullPlaceholder t.snk slot1 := by
                                rcases hval1 with hv | hp
                                · left
                                  simpa [pAux] using hv
                                · right
                                  exact hp
                              have hpres : HeapStackPres s t := by
                                intro x c hl hx
                                have hl2 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                                  simpa [hs3eq, hs2inv] using hl
                                have hx2 : x ∈ ((s3.snk.base.refs.stack.take frame.start).filterMap id) := by
                                  rw [hinnerEq]
                                  exact hx
                                exact hHeapIds x c hl2 hx2
                              have hsubInner : ∀ x ∈ old,
                                  x ∈ (s3.snk.base.refs.stack.take frame.start).filterMap id := by
                                intro x hx
                                rw [hinnerEq]
                                exact hOldSub x hx
                              have hs3heap : s3.snk.base.refs.inv.heap =
                                  s.snk.base.refs.inv.heap := by
                                rw [hs3eq, hs2inv]
                              have hReachInnerS : HeapPayloadPreservedOnReachable s t innerOld := by
                                intro x c hr hl
                                have hr3 : SlotHeapReachable s3.snk.base.refs.inv.heap
                                    innerOld x := by
                                  rw [hs3heap]
                                  exact hr
                                have hl3 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                                  rw [hs3heap]
                                  exact hl
                                exact hReachInner x c hr3 hl3
                              have hReach : HeapPayloadPreservedOnReachable s t old :=
                                HeapPayloadPreservedOnReachable.mono_roots (s := s) (t := t)
                                  hsubInner hReachInnerS
                              have hpay : HeapPayloadPreservedOn s t old := by
                                intro x hx c c' hl hl'
                                have hl3 : s3.snk.base.refs.inv.heap.lookup x = some c := by
                                  simpa [hs3eq, hs2inv] using hl
                                exact hPayInner x (hsubInner x hx) c c' hl3 hl'
                              have hnores : HeapNoResurrectionOn s t old := by
                                intro x hx htne
                                have hinner := hNoResInner x (hsubInner x hx) htne
                                simpa [hs3eq, hs2inv] using hinner
                              have hpend : s.snk.base.pending ≠ none →
                                  t.snk.base.pending ≠ none := by
                                intro hp
                                have hp2 : s2.snk.base.pending ≠ none := by
                                  rw [hspending]
                                  exact hp
                                exact hpendS hp2
                              exact valueStepFullCarriedK_of_ok_facts (S := S) (s := s)
                                (t := t) (old := old) (p := pAux) (slot := slot1)
                                (model := ModelFused.parseValue s.doc s.i depth (mf + 1))
                                hmodelDone (by simpa [pAux] using hti)
                                (htdocT.trans hs2doc) (htnT.trans hs2n) hinvT
                                hfrS hroot1 hval hkcT hstkS hpres hReach hpay hnores hpend
                          | error t err =>
                              rw [hsrcLoop] at hloopRel
                              by_cases hne : err = .refused
                              · subst err
                                rcases hloopRel with ⟨hbase, _⟩
                                simp only [ObjectLoopRel] at hbase
                                try exact False.elim hbase
                              · rw [hmodelDone]
                                exact parseValueStepFullCarriedK_error_nonrefused hne
                          | outOfFuel t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, _⟩
                              simp only [ObjectLoopRel] at hbase
                              try exact False.elim hbase
                      | bad rr =>
                          rw [htail] at hloopRel
                          have hmodelBad : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                              .bad rr := by
                            rw [hmodelEq]
                            cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                            | none =>
                                simp only [hbyte]
                                rw [htail]
                            | some b =>
                                by_cases hb7 : b = 0x7D
                                · subst b
                                  exact absurd hbyte hclose
                                · simp [hbyte, hb7]
                                  rw [htail]
                          cases hsrcLoop : parseObjectLoopInv H f depth s3 with
                          | ok t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, _⟩
                              simp only [ObjectLoopRel] at hbase
                              try exact False.elim hbase
                          | error t err =>
                              rw [hsrcLoop] at hloopRel
                              by_cases hne : err = .refused
                              · subst err
                                rcases hloopRel with ⟨hbase, _⟩
                                simp only [ObjectLoopRel] at hbase
                                rcases hbase with ⟨hrefT, htdocT, htnT, hinvT⟩
                                have hrefS : t.refusal = parserRefusalOfModel s rr := by
                                  rw [hrefT]
                                  unfold parserRefusalOfModel
                                  rw [hs2n]
                                have hdocT' : t.doc = s.doc := htdocT.trans hs2doc
                                have hnT' : t.n = s.n := htnT.trans hs2n
                                rw [hmodelBad]
                                refine ⟨⟨hrefS, hdocT', hnT', hinvT⟩, trivial, trivial⟩
                              · rw [hmodelBad]
                                exact parseValueStepFullCarriedK_error_nonrefused hne
                          | outOfFuel t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, _⟩
                              simp only [ObjectLoopRel] at hbase
                              try exact False.elim hbase
                      | depth o =>
                          rw [htail] at hloopRel
                          have hmodelDepth : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                              .depth o := by
                            rw [hmodelEq]
                            cases hbyte : s.doc[skipFrom s.doc (s.i + 1)]? with
                            | none =>
                                simp only [hbyte]
                                rw [htail]
                            | some b =>
                                by_cases hb7 : b = 0x7D
                                · subst b
                                  exact absurd hbyte hclose
                                · simp [hbyte, hb7]
                                  rw [htail]
                          cases hsrcLoop : parseObjectLoopInv H f depth s3 with
                          | ok t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, _⟩
                              simp only [ObjectLoopRel] at hbase
                              try exact False.elim hbase
                          | error t err =>
                              rw [hsrcLoop] at hloopRel
                              by_cases hne : err = .refused
                              · subst err
                                rcases hloopRel with ⟨hbase, _⟩
                                simp only [ObjectLoopRel] at hbase
                                rcases hbase with ⟨hrefT, htdocT, htnT, hinvT⟩
                                have hrefS : t.refusal = parserDepthRefusalOfModel s o := by
                                  rw [hrefT]
                                  unfold parserDepthRefusalOfModel
                                  rw [hs2n]
                                have hdocT' : t.doc = s.doc := htdocT.trans hs2doc
                                have hnT' : t.n = s.n := htnT.trans hs2n
                                rw [hmodelDepth]
                                refine ⟨⟨hrefS, hdocT', hnT', hinvT⟩, trivial, trivial⟩
                              · rw [hmodelDepth]
                                exact parseValueStepFullCarriedK_error_nonrefused hne
                          | outOfFuel t =>
                              rw [hsrcLoop] at hloopRel
                              rcases hloopRel with ⟨hbase, _⟩
                              simp only [ObjectLoopRel] at hbase
                              try exact False.elim hbase
                      | exhausted =>
                          exact absurd htail
                            (ModelFused.parseMembersTail_ne_exhausted s.doc
                              (skipFrom s.doc (s.i + 1)) (depth + 1) mf htailBound)
            · have hsourceEq : parseObjectAuxInv H (f + 1) depth s =
                  returnErrorOutcome
                    (parserFailSource s1 sinkReasonUnexpectedByte s1.i) := by
                rw [hsrc, if_neg hgeFalse]
                rw [if_neg (by
                  intro h
                  rw [hbyte] at h
                  exact hb7 (Option.some.inj h))]
                rw [if_neg (by
                  intro h
                  rw [hbyte] at h
                  exact hb22 (Option.some.inj h))]
              have hbSome : s.doc[skipFrom s.doc (s.i + 1)]? = some b := by
                simpa [hs1doc, hs1i] using hbyte
              have hnotquote : ¬ (skipFrom s.doc (s.i + 1) < s.doc.size ∧
                  s.doc[skipFrom s.doc (s.i + 1)]? = some 0x22) := by
                intro hq
                rw [hbSome] at hq
                exact hb22 (Option.some.inj hq.2)
              have hmodelBad : ModelFused.parseValue s.doc s.i depth (mf + 1) =
                  .bad { reason := ModelFused.RefusalReason.unexpectedByte,
                         offset := skipFrom s.doc (s.i + 1) } := by
                rw [hmodelEq]
                simp [hbSome, hb7]
                rw [parseMembersTail_not_quote_local hfuelPos hnotquote]
              have hbadEq : skipFrom s.doc (s.i + 1) = s1.i := hs1i.symm
              rw [hbadEq] at hmodelBad
              rw [hsourceEq, hmodelBad]
              exact objectAux_invalid_full (S := S) (s := s) (s1 := s1) old holdOld
                hs1doc hs1n hinv1 hinv1.cursorBound

/-! ## Container branches of `arrayAfterValueInv` / `objectAfterValueInv` -/

private theorem arrayAfterValueInv_object_empty_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D) :
    arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x7B =
      failCallOutcome
        (pushBuiltDom (sourceFullInvOps S A E hA hL hU).ops A E true
          { s with i := s.i + 2 }) := by
  unfold arrayAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x74 ∨
    (0x7B : UInt8) = 0x66 ∨ (0x7B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x7B : UInt8) ∧
    (0x7B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x22))]
  rw [if_pos (by decide : (0x7B : UInt8) = 0x7B)]
  rw [if_neg hdepth]
  rw [if_pos hempty]
  rfl

private theorem arrayAfterValueInv_array_empty_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D) :
    arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x5B =
      failCallOutcome
        (pushBuiltDom (sourceFullInvOps S A E hA hL hU).ops A E false
          { s with i := s.i + 2 }) := by
  unfold arrayAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
    (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x5B : UInt8) ∧
    (0x5B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
  rw [if_pos (by decide : (0x5B : UInt8) = 0x5B)]
  rw [if_neg hdepth]
  rw [if_pos hempty]
  rfl

private theorem arrayAfterValueInv_object_aux_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D)) :
    arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x7B =
      parseObjectAuxInv (sourceFullInvOps S A E hA hL hU) f (depth + 1) s := by
  unfold arrayAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x74 ∨
    (0x7B : UInt8) = 0x66 ∨ (0x7B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x7B : UInt8) ∧
    (0x7B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x22))]
  rw [if_pos (by decide : (0x7B : UInt8) = 0x7B)]
  rw [if_neg hdepth]
  rw [if_neg hnotempty]

private theorem arrayAfterValueInv_array_aux_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D)) :
    arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x5B =
      parseArrayAuxInv (sourceFullInvOps S A E hA hL hU) f (depth + 1) s := by
  unfold arrayAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
    (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x5B : UInt8) ∧
    (0x5B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
  rw [if_pos (by decide : (0x5B : UInt8) = 0x5B)]
  rw [if_neg hdepth]
  rw [if_neg hnotempty]

private theorem objectAfterValueInv_object_empty_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D) :
    objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x7B =
      failCallOutcome
        (pushBuiltDom (sourceFullInvOps S A E hA hL hU).ops A E true
          { s with i := s.i + 2 }) := by
  unfold objectAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x7B : UInt8) ∧
    (0x7B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x74 ∨
    (0x7B : UInt8) = 0x66 ∨ (0x7B : UInt8) = 0x6E))]
  rw [if_pos (by decide : (0x7B : UInt8) = 0x7B)]
  rw [if_neg hdepth]
  rw [if_pos hempty]
  rfl

private theorem objectAfterValueInv_array_empty_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D) :
    objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x5B =
      failCallOutcome
        (pushBuiltDom (sourceFullInvOps S A E hA hL hU).ops A E false
          { s with i := s.i + 2 }) := by
  unfold objectAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x5B : UInt8) ∧
    (0x5B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
    (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
  rw [if_pos (by decide : (0x5B : UInt8) = 0x5B)]
  rw [if_neg hdepth]
  rw [if_pos hempty]
  rfl

private theorem objectAfterValueInv_object_aux_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D)) :
    objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x7B =
      parseObjectAuxInv (sourceFullInvOps S A E hA hL hU) f (depth + 1) s := by
  unfold objectAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x7B : UInt8) ∧
    (0x7B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x7B : UInt8) = 0x74 ∨
    (0x7B : UInt8) = 0x66 ∨ (0x7B : UInt8) = 0x6E))]
  rw [if_pos (by decide : (0x7B : UInt8) = 0x7B)]
  rw [if_neg hdepth]
  rw [if_neg hnotempty]

private theorem objectAfterValueInv_array_aux_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat}
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D)) :
    objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s 0x5B =
      parseArrayAuxInv (sourceFullInvOps S A E hA hL hU) f (depth + 1) s := by
  unfold objectAfterValueInv
  try dsimp only
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
  rw [if_neg (by decide : ¬ (0x30 ≤ (0x5B : UInt8) ∧
    (0x5B : UInt8) ≤ 0x39))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
    (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
  rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
  rw [if_pos (by decide : (0x5B : UInt8) = 0x5B)]
  rw [if_neg hdepth]
  rw [if_neg hnotempty]

/-- Full step agreement for the empty-object branch of the array loop value
dispatch. -/
theorem arrayAfterValueInv_empty_object_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat} {lead : UInt8} {mf : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hbyte : s.doc[s.i]? = some lead) (hlead : lead = 0x7B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D) :
    ValueStepFullCarriedK S s old
      (arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1)) := by
  subst lead
  let H := sourceFullInvOps S A E hA hL hU
  let next := s.i + 2
  have hnext : s.i < next := by omega
  have hnextLe : next ≤ s.n := by omega
  have hbranch := arrayAfterValueInv_object_empty_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f) (depth := depth) hdepth hempty
  have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent (next := next) hnext hnextLe true
    (arrayAfterValueInv H f depth s 0x7B) (by simpa [H, next] using hbranch)
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
    hfull holdOld hOldSub
  have hnotdepth : ¬ depth + 1 ≥ ModelFused.maxDepth := by
    rw [maxDepth_eq_sinkMaxDepth]
    exact hdepth
  have hskip : skipFrom s.doc (s.i + 1) = s.i + 1 :=
    skipFrom_nonspace s.doc hempty.2
      (by decide : IsSpaceB (0x7D : UInt8) = false)
  have hnextEq : skipFrom s.doc (s.i + 1) + 1 = next := by
    dsimp [next]
    rw [hskip]
  have hmodelEq : ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1) =
      ModelFused.Step.done
        ⟨(.object [] : LeanLLVM.JSON.Value), next, hnext⟩ := by
    have hsome : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x7D := by
      rw [hskip]
      exact hempty.2
    rw [ModelFused.parseValue_succ]
    simp only [hbyte]
    rw [if_neg hnotdepth]
    simp only [hsome]
    apply congrArg ModelFused.Step.done
    exact parsed_ext' rfl hnextEq
  rw [hmodelEq]
  simpa [H, next, if_true] using hcarried

/-- Full step agreement for the empty-array branch of the array loop value
dispatch. -/
theorem arrayAfterValueInv_empty_array_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat} {lead : UInt8} {mf : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hbyte : s.doc[s.i]? = some lead) (hlead : lead = 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D) :
    ValueStepFullCarriedK S s old
      (arrayAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1)) := by
  subst lead
  let H := sourceFullInvOps S A E hA hL hU
  let next := s.i + 2
  have hnext : s.i < next := by omega
  have hnextLe : next ≤ s.n := by omega
  have hbranch := arrayAfterValueInv_array_empty_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f) (depth := depth) hdepth hempty
  have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent (next := next) hnext hnextLe false
    (arrayAfterValueInv H f depth s 0x5B) (by simpa [H, next] using hbranch)
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
    hfull holdOld hOldSub
  have hnotdepth : ¬ depth + 1 ≥ ModelFused.maxDepth := by
    rw [maxDepth_eq_sinkMaxDepth]
    exact hdepth
  have hskip : skipFrom s.doc (s.i + 1) = s.i + 1 :=
    skipFrom_nonspace s.doc hempty.2
      (by decide : IsSpaceB (0x5D : UInt8) = false)
  have hnextEq : skipFrom s.doc (s.i + 1) + 1 = next := by
    dsimp [next]
    rw [hskip]
  have hmodelEq : ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1) =
      ModelFused.Step.done
        ⟨(.array [] : LeanLLVM.JSON.Value), next, hnext⟩ := by
    have hsome : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x5D := by
      rw [hskip]
      exact hempty.2
    rw [ModelFused.parseValue_succ]
    simp only [hbyte]
    rw [if_neg hnotdepth]
    simp only [hsome]
    apply congrArg ModelFused.Step.done
    exact parsed_ext' rfl hnextEq
  rw [hmodelEq]
  simpa [H, next, Bool.false_eq_true, if_false] using hcarried

/-- Full step agreement for the empty-object branch of the object loop value
dispatch. -/
theorem objectAfterValueInv_empty_object_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat} {lead : UInt8} {mf : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hbyte : s.doc[s.i]? = some lead) (hlead : lead = 0x7B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D) :
    ValueStepFullCarriedK S s old
      (objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1)) := by
  subst lead
  let H := sourceFullInvOps S A E hA hL hU
  let next := s.i + 2
  have hnext : s.i < next := by omega
  have hnextLe : next ≤ s.n := by omega
  have hbranch := objectAfterValueInv_object_empty_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f) (depth := depth) hdepth hempty
  have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent (next := next) hnext hnextLe true
    (objectAfterValueInv H f depth s 0x7B) (by simpa [H, next] using hbranch)
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
    hfull holdOld hOldSub
  have hnotdepth : ¬ depth + 1 ≥ ModelFused.maxDepth := by
    rw [maxDepth_eq_sinkMaxDepth]
    exact hdepth
  have hskip : skipFrom s.doc (s.i + 1) = s.i + 1 :=
    skipFrom_nonspace s.doc hempty.2
      (by decide : IsSpaceB (0x7D : UInt8) = false)
  have hnextEq : skipFrom s.doc (s.i + 1) + 1 = next := by
    dsimp [next]
    rw [hskip]
  have hmodelEq : ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1) =
      ModelFused.Step.done
        ⟨(.object [] : LeanLLVM.JSON.Value), next, hnext⟩ := by
    have hsome : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x7D := by
      rw [hskip]
      exact hempty.2
    rw [ModelFused.parseValue_succ]
    simp only [hbyte]
    rw [if_neg hnotdepth]
    simp only [hsome]
    apply congrArg ModelFused.Step.done
    exact parsed_ext' rfl hnextEq
  rw [hmodelEq]
  simpa [H, next, if_true] using hcarried

/-- Full step agreement for the empty-array branch of the object loop value
dispatch. -/
theorem objectAfterValueInv_empty_array_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} {f depth : Nat} {lead : UInt8} {mf : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hbyte : s.doc[s.i]? = some lead) (hlead : lead = 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D) :
    ValueStepFullCarriedK S s old
      (objectAfterValueInv (sourceFullInvOps S A E hA hL hU) f depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1)) := by
  subst lead
  let H := sourceFullInvOps S A E hA hL hU
  let next := s.i + 2
  have hnext : s.i < next := by omega
  have hnextLe : next ≤ s.n := by omega
  have hbranch := objectAfterValueInv_array_empty_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f) (depth := depth) hdepth hempty
  have hfull := pushBuiltDom_empty_full (S := S) (A := A) (E := E)
    hA hL hU hinv hcontent (next := next) hnext hnextLe false
    (objectAfterValueInv H f depth s 0x5B) (by simpa [H, next] using hbranch)
  have holdOld : HeapOldLive s old :=
    HeapOldLive.of_parserInv_stack_subset (S := S) hinv hOldSub
  have hcarried := valueStepFullCarriedK_of_full (S := S) (old := old)
    hfull holdOld hOldSub
  have hnotdepth : ¬ depth + 1 ≥ ModelFused.maxDepth := by
    rw [maxDepth_eq_sinkMaxDepth]
    exact hdepth
  have hskip : skipFrom s.doc (s.i + 1) = s.i + 1 :=
    skipFrom_nonspace s.doc hempty.2
      (by decide : IsSpaceB (0x5D : UInt8) = false)
  have hnextEq : skipFrom s.doc (s.i + 1) + 1 = next := by
    dsimp [next]
    rw [hskip]
  have hmodelEq : ModelFused.parseValue s.doc s.i (depth + 1) (mf + 1) =
      ModelFused.Step.done
        ⟨(.array [] : LeanLLVM.JSON.Value), next, hnext⟩ := by
    have hsome : s.doc[skipFrom s.doc (s.i + 1)]? = some 0x5D := by
      rw [hskip]
      exact hempty.2
    rw [ModelFused.parseValue_succ]
    simp only [hbyte]
    rw [if_neg hnotdepth]
    simp only [hsome]
    apply congrArg ModelFused.Step.done
    exact parsed_ext' rfl hnextEq
  rw [hmodelEq]
  simpa [H, next, Bool.false_eq_true, if_false] using hcarried

/-- Full container-branch agreement for `arrayAfterValueInv`: given terminal
object/array entry and inner loop simulations at `(f', mf')` for depth
`depth + 1`, every container branch of the array loop value dispatch produces
the `ValueStepFullK` relation for the model value step at `(f' + 1,
mf' + 1)`. -/
theorem arrayAfterValueInv_container_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {lead : UInt8} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some lead)
    (hlead : lead = 0x7B ∨ lead = 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hloopObj : ObjectLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hloopArr : ArrayLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (arrayAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  rcases hlead with hlead | hlead
  · subst lead
    by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
    · exact arrayAfterValueInv_empty_object_full (S := S) (A := A) (E := E)
        hA hL hU (mf := mf') (old := old) (hOldSub := hOldSub)
        hinv hcontent hbyte rfl hdepth hempty
    · have hbranch := arrayAfterValueInv_object_aux_eq (S := S) (A := A) (E := E)
        hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hempty
      have hobjAux := objectAuxSimAt_succ (S := S) (A := A) (E := E)
        hA hL hU ass hloopObj
      have hopenObj : s.doc[s.i]? = some 0x7B := by simpa using hbyte
      have haux := hobjAux old s hinv hcontent hOldSub hi hopenObj hdepthLt
        hsbound hmbound
      rw [hbranch]
      exact haux
  · subst lead
    by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
    · exact arrayAfterValueInv_empty_array_full (S := S) (A := A) (E := E)
        hA hL hU (mf := mf') (old := old) (hOldSub := hOldSub)
        hinv hcontent hbyte rfl hdepth hempty
    · have hbranch := arrayAfterValueInv_array_aux_eq (S := S) (A := A) (E := E)
        hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hempty
      have harrAux := arrayAuxSimAt_succ (S := S) (A := A) (E := E)
        hA hL hU ass hloopArr
      have hopenArr : s.doc[s.i]? = some 0x5B := by simpa using hbyte
      have haux := harrAux old s hinv hcontent hOldSub hi hopenArr hdepthLt
        hsbound hmbound
      rw [hbranch]
      exact haux

/-- Full container-branch agreement for `objectAfterValueInv`. -/
theorem objectAfterValueInv_container_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {lead : UInt8} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some lead)
    (hlead : lead = 0x7B ∨ lead = 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hloopObj : ObjectLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hloopArr : ArrayLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (objectAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s lead)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  rcases hlead with hlead | hlead
  · subst lead
    by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
    · exact objectAfterValueInv_empty_object_full (S := S) (A := A) (E := E)
        hA hL hU (mf := mf') (old := old) (hOldSub := hOldSub)
        hinv hcontent hbyte rfl hdepth hempty
    · have hbranch := objectAfterValueInv_object_aux_eq (S := S) (A := A) (E := E)
        hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hempty
      have hobjAux := objectAuxSimAt_succ (S := S) (A := A) (E := E)
        hA hL hU ass hloopObj
      have hopenObj : s.doc[s.i]? = some 0x7B := by simpa using hbyte
      have haux := hobjAux old s hinv hcontent hOldSub hi hopenObj hdepthLt
        hsbound hmbound
      rw [hbranch]
      exact haux
  · subst lead
    by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
    · exact objectAfterValueInv_empty_array_full (S := S) (A := A) (E := E)
        hA hL hU (mf := mf') (old := old) (hOldSub := hOldSub)
        hinv hcontent hbyte rfl hdepth hempty
    · have hbranch := objectAfterValueInv_array_aux_eq (S := S) (A := A) (E := E)
        hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hempty
      have harrAux := arrayAuxSimAt_succ (S := S) (A := A) (E := E)
        hA hL hU ass hloopArr
      have hopenArr : s.doc[s.i]? = some 0x5B := by simpa using hbyte
      have haux := harrAux old s hinv hcontent hOldSub hi hopenArr hdepthLt
        hsbound hmbound
      rw [hbranch]
      exact haux

/-- Object-entry branch of `arrayAfterValueInv` at the concrete operations. -/
theorem arrayAfterValueInv_object_aux_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some 0x7B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D))
    (hloopObj : ObjectLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (arrayAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s 0x7B)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  have hbranch := arrayAfterValueInv_object_aux_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hnotempty
  have hobjAux := objectAuxSimAt_succ (S := S) (A := A) (E := E)
    hA hL hU ass hloopObj
  have haux := hobjAux old s hinv hcontent hOldSub hi hbyte hdepthLt
    hsbound hmbound
  rw [hbranch]
  exact haux

/-- Array-entry branch of `arrayAfterValueInv` at the concrete operations. -/
theorem arrayAfterValueInv_array_aux_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D))
    (hloopArr : ArrayLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (arrayAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s 0x5B)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  have hbranch := arrayAfterValueInv_array_aux_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hnotempty
  have harrAux := arrayAuxSimAt_succ (S := S) (A := A) (E := E)
    hA hL hU ass hloopArr
  have haux := harrAux old s hinv hcontent hOldSub hi hbyte hdepthLt
    hsbound hmbound
  rw [hbranch]
  exact haux

/-- Object-entry branch of `objectAfterValueInv` at the concrete operations. -/
theorem objectAfterValueInv_object_aux_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some 0x7B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D))
    (hloopObj : ObjectLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (objectAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s 0x7B)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  have hbranch := objectAfterValueInv_object_aux_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hnotempty
  have hobjAux := objectAuxSimAt_succ (S := S) (A := A) (E := E)
    hA hL hU ass hloopObj
  have haux := hobjAux old s hinv hcontent hOldSub hi hbyte hdepthLt
    hsbound hmbound
  rw [hbranch]
  exact haux

/-- Array-entry branch of `objectAfterValueInv` at the concrete operations. -/
theorem objectAfterValueInv_array_aux_full
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    {s : ParserState} {depth : Nat} {f' mf' : Nat}
    (old : List ObjId)
    (hOldSub : ∀ x ∈ old, x ∈ s.snk.base.refs.stack.filterMap id)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hi : s.i < s.n)
    (hbyte : s.doc[s.i]? = some 0x5B)
    (hdepth : ¬ depth + 1 ≥ sinkMaxDepth)
    (hnotempty : ¬ (s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D))
    (hloopArr : ArrayLoopSimAtFull S A E
      (sourceFullInvOps S A E hA hL hU) hA hL hU ass f' mf'
      (depth + 1))
    (hsbound : 2 * (s.n - s.i) ≤ f' + 1)
    (hmbound : 2 * (s.doc.length - s.i) + 1 ≤ mf' + 1) :
    ValueStepFullCarriedK S s old
      (objectAfterValueInv (sourceFullInvOps S A E hA hL hU)
        (f' + 1) depth s 0x5B)
      (ModelFused.parseValue s.doc s.i (depth + 1) (mf' + 1)) := by
  let H := sourceFullInvOps S A E hA hL hU
  have hdepthLt : depth + 1 < sinkMaxDepth := Nat.lt_of_not_le hdepth
  have hbranch := objectAfterValueInv_array_aux_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) (f := f' + 1) (depth := depth) hdepth hnotempty
  have harrAux := arrayAuxSimAt_succ (S := S) (A := A) (E := E)
    hA hL hU ass hloopArr
  have haux := harrAux old s hinv hcontent hOldSub hi hbyte hdepthLt
    hsbound hmbound
  rw [hbranch]
  exact haux

/-! ## End close-shape helpers for successful loop outcomes -/

private theorem close_occurs_append (l1 l2 : List ObjId) (o : ObjId) :
    (l1 ++ l2).occurs o = l1.occurs o + l2.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem close_trackedOccurs_pos_of_stack_mem {st : FusedDomState}
    {x : ObjId}
    (hx : x ∈ st.base.refs.stack.filterMap id) :
    0 < st.trackedOccurs x := by
  have hpos : 0 < st.base.refs.stackIds.occurs x := by
    simpa [FusedRefs.stackIds] using List.occurs_pos_of_mem hx
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  rw [close_occurs_append, close_occurs_append]
  omega

private theorem close_trackedOccurs_pos_of_baseKeyCache_mem {st : FusedDomState}
    {kc : KeyCacheState} {x : ObjId}
    (hkc : st.base.keyCache = some kc) (hx : x ∈ kc.ids) :
    0 < st.trackedOccurs x := by
  have hpos : 0 < kc.ids.occurs x := List.occurs_pos_of_mem hx
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  rw [hkc]
  change 0 < ((st.base.refs.stackIds ++ st.base.refs.root.toList) ++ kc.ids).occurs x
  rw [close_occurs_append, close_occurs_append]
  omega

private theorem close_live_of_multisafe_owned_pos {S : Singletons}
    {inv : Invocation} (hms : Invocation.MultiSafe S inv) {x : ObjId}
    (hpos : 0 < inv.owned.occurs x) :
    ∃ c : HeapObject, inv.heap.lookup x = some c := by
  have hmem : x ∈ inv.owned := parserDom_occurs_pos_mem hpos
  have hall : inv.owned.all (fun o => inv.heap.live o) = true := hms.2.2.1
  have hlive : inv.heap.live x = true := List.all_eq_true.mp hall x hmem
  unfold Heap.live at hlive
  cases hl : inv.heap.lookup x with
  | none => simp [hl] at hlive
  | some c => exact ⟨c, rfl⟩

private theorem close_clearRange_take_start (slots : List (Option ObjId))
    (start len : Nat) :
    (clearRange slots start len).take start = slots.take start := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < start
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    unfold clearRange
    rw [List.getElem?_map]
    by_cases hs : i < slots.length
    · rw [List.getElem?_range hs]
      have hnot : ¬ (start ≤ i ∧ i < start + len) := by omega
      simp only [Option.map_some, hnot, if_false]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      rfl
    · have hnoneRange : (List.range slots.length)[i]? = none :=
        List.getElem?_eq_none (by simp; omega)
      have hnoneSlots : slots[i]? = none := List.getElem?_eq_none (by omega)
      rw [hnoneRange, hnoneSlots]
      rfl
  · rw [List.getElem?_take, if_neg hi, List.getElem?_take, if_neg hi]

private theorem close_fusedReleaseTruncate_stack (st : FusedDomState)
    (start len : Nat) :
    (fusedReleaseTruncate st start len).base.refs.stack =
      st.base.refs.stack.take start := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  exact close_clearRange_take_start st.base.refs.stack start len

private theorem close_fusedReleaseTruncate_frames (st : FusedDomState)
    (start len : Nat) :
    (fusedReleaseTruncate st start len).base.frames = st.base.frames := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  rfl

private theorem close_fusedReleaseTruncate_pending (st : FusedDomState)
    (start len : Nat) :
    (fusedReleaseTruncate st start len).base.pending = st.base.pending := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  rfl

private theorem close_fusedReleaseTruncate_keyCache (st : FusedDomState)
    (start len : Nat) :
    (fusedReleaseTruncate st start len).base.keyCache = st.base.keyCache := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  rfl

private theorem close_popLastFrame_frames_of_split {st : FusedDomState}
    {rest : List FusedFrame} {f : FusedFrame}
    (hf : st.base.frames = rest ++ [f]) :
    (popLastFrame st).base.frames = rest := by
  rw [popLastFrame_of_split hf]

private theorem close_append_singleton_right_inj {α : Type} {l1 l2 : List α}
    {a b : α} (h : l1 ++ [a] = l2 ++ [b]) : a = b := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at hlen
  have hlenEq : l1.length = l2.length := by omega
  have hdrop := congrArg (fun l => l.drop l1.length) h
  have h1 : (l1 ++ [a]).drop l1.length = [a] := by simp
  have h2 : (l2 ++ [b]).drop l1.length = [b] := by
    rw [hlenEq]
    simp
  rw [h1, h2] at hdrop
  injection hdrop

private theorem close_append_singleton_cancel_right {α : Type}
    {l1 l2 : List α} {a : α}
    (h : l1 ++ [a] = l2 ++ [a]) : l1 = l2 := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at hlen
  have hlenEq : l1.length = l2.length := by omega
  have htake := congrArg (fun l => l.take l1.length) h
  have h1 : (l1 ++ [a]).take l1.length = l1 := by
    rw [List.take_append_of_le_length (Nat.le_refl l1.length), List.take_length]
  have h2 : (l2 ++ [a]).take l1.length = l2 := by
    rw [hlenEq, List.take_append_of_le_length (Nat.le_refl l2.length), List.take_length]
  rw [h1, h2] at htake
  exact htake

private theorem close_align_split {st : FusedDomState}
    {rest rest' : List FusedFrame} {f f' : FusedFrame}
    (hf : st.base.frames = rest ++ [f])
    (hf' : st.base.frames = rest' ++ [f']) :
    rest' = rest ∧ f' = f := by
  have hEq : rest' ++ [f'] = rest ++ [f] := hf'.symm.trans hf
  have hfEq : f' = f := close_append_singleton_right_inj hEq
  have hrest : rest' = rest := by
    have hrest' : rest' ++ [f] = rest ++ [f] := by
      have h := hEq
      rw [hfEq] at h
      exact h
    exact close_append_singleton_cancel_right hrest'
  exact ⟨hrest, hfEq⟩

private theorem close_filterMap_id_getD_mem (xs : List (Option ObjId)) :
    ∀ (i : Nat) (o : ObjId), xs.getD i none = some o →
      o ∈ xs.filterMap id := by
  induction xs with
  | nil =>
      intro i o h
      simp [List.getD] at h
  | cons x rest ih =>
      intro i o h
      cases i with
      | zero =>
          simp [List.getD] at h
          have hx : x = some o := h
          rw [hx]
          simp [List.filterMap]
      | succ n =>
          have h' : rest.getD n none = some o := by
            simpa [List.getD] using h
          have hmem := ih n o h'
          cases x with
          | none =>
              have hf : List.filterMap id (none :: rest) = rest.filterMap id := rfl
              rw [hf]
              exact hmem
          | some y =>
              have hf : List.filterMap id (some y :: rest) =
                  y :: rest.filterMap id := rfl
              rw [hf]
              exact List.mem_cons_of_mem y hmem

private theorem close_global_single_getD_mem_ids {kc : GlobalKeyCache}
    {i : Nat} {o : ObjId}
    (h : kc.single.getD i none = some o) : o ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
  exact List.mem_append.mpr
    (Or.inr (close_filterMap_id_getD_mem kc.single i o h))

private theorem close_global_table_slot_mem_ids {kc : GlobalKeyCache}
    {slot : KeyCacheSlot} {o : ObjId}
    (hslot : slot ∈ kc.table) (hobj : slot.obj = some o) :
    o ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  apply List.mem_append.mpr
  apply Or.inl
  rw [List.mem_filterMap]
  refine ⟨slot, hslot, ?_⟩
  simp only [KeyCacheSlot.objId, hobj]

private theorem close_keyCacheState_mem_ids {kc : KeyCacheState} {e : KeyEntry}
    (he : e ∈ kc.slots.filterMap id) : e.obj ∈ kc.ids := by
  unfold KeyCacheState.ids
  rcases List.mem_filterMap.mp he with ⟨slot, hslot, hslotEq⟩
  have hslotSome : slot = some e := by simpa using hslotEq
  refine List.mem_filterMap.mpr ⟨some e, ?_, ?_⟩
  · rw [hslotSome] at hslot
    exact hslot
  · simp

private theorem close_end_lookup_of_global_ids {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {isObject : Bool}
    {out : FusedEndResult} {st' : FusedDomState} {m' : Mem}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hout : out = .ok st' m') {o : ObjId}
    (ho : o ∈ s.keyCache.ids) {c : HeapObject}
    (hl : s.snk.base.refs.inv.heap.lookup o = some c) :
    ∃ c' : HeapObject,
      st'.base.refs.inv.heap.lookup o = some c' ∧ c'.obj = c.obj := by
  have hcc := Fused_end_contract_kc (S := S) (A := A) (E := E)
    (m := s.mem) (st := s.snk) isObject hA hL hinv.dom
    s.keyCache.ids hinv.combinedOwned hinv.keyCacheValid.err_disjoint
    out hden
  simp only [hout] at hcc
  rcases hcc with ⟨_, _, hms, hbound, _⟩
  have hoccpos : 0 < s.keyCache.ids.occurs o := List.occurs_pos_of_mem ho
  have hb := hbound o
  change st'.trackedOccurs o + s.keyCache.ids.occurs o ≤
    st'.base.refs.inv.owned.occurs o at hb
  have hownPos : 0 < st'.base.refs.inv.owned.occurs o := by omega
  rcases close_live_of_multisafe_owned_pos hms hownPos with ⟨c', hl'⟩
  have hpay := FusedEndDenotes_payload_preserved (S := S) (A := A) (E := E)
    (m := s.mem) (st := s.snk) (isObject := isObject) (out := out)
    hA hL hinv.dom hden
  exact ⟨c', hl', hpay.1 st' m' hout o c c' hl hl'⟩

private theorem close_end_lookup_of_local_ids {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {isObject : Bool}
    {out : FusedEndResult} {st' : FusedDomState} {m' : Mem}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hout : out = .ok st' m')
    (hbaseKc : st'.base.keyCache = s.snk.base.keyCache)
    {kc : KeyCacheState} (hbase : s.snk.base.keyCache = some kc)
    {o : ObjId} (ho : o ∈ kc.ids) {c : HeapObject}
    (hl : s.snk.base.refs.inv.heap.lookup o = some c) :
    ∃ c' : HeapObject,
      st'.base.refs.inv.heap.lookup o = some c' ∧ c'.obj = c.obj := by
  have hbaseSome : st'.base.keyCache = some kc := by
    rw [hbaseKc, hbase]
  have htr : 0 < st'.trackedOccurs o :=
    close_trackedOccurs_pos_of_baseKeyCache_mem hbaseSome ho
  have hlive := FusedEndDenotes_tracked_live_payload (S := S) (A := A)
    (E := E) (m := s.mem) (st := s.snk) (isObject := isObject) (out := out)
    hA hL hinv.dom hden
  exact hlive.1 st' m' hout o c hl htr

private theorem close_parserKeyCacheContent_of_end_ok {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {isObject : Bool}
    {out : FusedEndResult} {st' : FusedDomState} {m' : Mem}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hkc : ParserKeyCacheContent s)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hout : out = .ok st' m')
    (hbaseKc : st'.base.keyCache = s.snk.base.keyCache) :
    ParserKeyCacheContent { s with snk := st', mem := m' } := by
  rcases hkc with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hs
    rcases h1 i o hs with ⟨c, ps, hl, hobj, hcp⟩
    have hoMem : o ∈ s.keyCache.ids :=
      close_global_single_getD_mem_ids hs
    rcases close_end_lookup_of_global_ids (S := S) (A := A) (E := E)
        hA hL hinv hden hout hoMem hl with ⟨c', hl', hobj'⟩
    exact ⟨c', ps, hl', by rw [hobj']; exact hobj, hcp⟩
  · intro slot hmem o hobj
    rcases h2 slot hmem o hobj with ⟨c, ps, hl, hcobj, hcp⟩
    have hoMem : o ∈ s.keyCache.ids :=
      close_global_table_slot_mem_ids hmem hobj
    rcases close_end_lookup_of_global_ids (S := S) (A := A) (E := E)
        hA hL hinv hden hout hoMem hl with ⟨c', hl', hobj'⟩
    exact ⟨c', ps, hl', by rw [hobj']; exact hcobj, hcp⟩
  · rw [hbaseKc]
    cases hbase : s.snk.base.keyCache with
    | none => simp [hbase] at h3 ⊢
    | some kc =>
        simp only [hbase] at h3 ⊢
        intro e he
        rcases h3 e he with ⟨c, ps, hl, hcobj, hcp⟩
        have hoMem : e.obj ∈ kc.ids := close_keyCacheState_mem_ids he
        rcases close_end_lookup_of_local_ids (S := S) (A := A) (E := E)
            hA hL hinv hden hout hbaseKc hbase hoMem hl with
          ⟨c', hl', hobj'⟩
        exact ⟨c', ps, hl', by rw [hobj']; exact hcobj, hcp⟩

private theorem FusedEndDenotes_ok_heapWellFormed {S : Singletons}
    {A : AllocOp} {E : Env} {m : Mem} {st : FusedDomState}
    {isObject : Bool} {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st)
    (hden : FusedEndDenotes S A E m st isObject out)
    {st' : FusedDomState} {m' : Mem} (hout : out = .ok st' m') :
    st'.base.refs.inv.heap.WellFormed S := by
  have hcc := Fused_end_contract_kc (S := S) (A := A) (E := E)
    (m := m) (st := st) isObject hA hL hst [] (by
      intro o
      change st.trackedOccurs o + 0 ≤ st.base.refs.inv.owned.occurs o
      exact hst.trackedBound o) (by
      intro o ho
      simp at ho) out hden
  simp only [hout] at hcc
  exact hcc.2.1.valid.1.1.1

private theorem close_end_push_shape {S : Singletons} {A : AllocOp} {E : Env}
    {s : ParserState} {rest : List FusedFrame} {f : FusedFrame}
    {old : List ObjId} {isObject : Bool} {out : FusedEndResult}
    {st' : FusedDomState} {m' : Mem} {pre : FusedDomState}
    {value : Option ObjId}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out)
    (hout : out = .ok st' m')
    (hframePre : pre.base.frames = rest)
    (hstackPre : pre.base.refs.stack = s.snk.base.refs.stack.take f.start)
    (hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none)
    (hkcPre : pre.base.keyCache = s.snk.base.keyCache)
    (hpush : FusedPushDenotes A E s.mem pre value = .ok st' m') :
    ContainerLoopCloseShapeOld s rest f old
      (.ok { s with snk := st', mem := m' }) := by
  refine ⟨?_, ?_⟩
  · exact close_parserKeyCacheContent_of_end_ok (S := S) (A := A) (E := E)
      hA hL hinv hcontent hden hout
      (by rw [FusedPushDenotes_ok_keyCache_eq hpush, hkcPre])
  refine ⟨value, ?_⟩
  have hshape := FusedPushDenotes_ok_stack_shape hpush
  rcases hshape with ⟨hfrP, hstkP, hrootP, _⟩
  have hpayAll : HeapPayloadSame s.snk.base.refs.inv.heap
      ({ s with snk := st', mem := m' } : ParserState).snk.base.refs.inv.heap := by
    intro x c c' hl hl'
    have hpay := FusedEndDenotes_payload_preserved (S := S) (A := A)
      (E := E) (m := s.mem) (st := s.snk) (isObject := isObject)
      (out := out) hA hL hinv.dom hden
    exact hpay.1 st' m' hout x c c' hl hl'
  have hwfT : ({ s with snk := st', mem := m' } : ParserState).snk.base.refs.inv.heap.WellFormed S :=
    FusedEndDenotes_ok_heapWellFormed (S := S) (A := A) (E := E)
      hA hL hinv.dom hden hout
  have hIds : HeapIdsPres s { s with snk := st', mem := m' }
      ((s.snk.base.refs.stack.take f.start).filterMap id) := by
    intro x c hl hx
    have hxPost : x ∈ st'.base.refs.stack.filterMap id := by
      have hxq : x ∈ (s.snk.base.refs.stack.take f.start).filterMap id := hx
      rw [hstkP, hframePre, hstackPre]
      by_cases hr : rest = []
      · rw [if_pos hr]
        exact hxq
      · rw [if_neg hr, List.filterMap_append, List.mem_append]
        exact Or.inl hxq
    have htrPos : 0 < st'.trackedOccurs x :=
      close_trackedOccurs_pos_of_stack_mem hxPost
    have hlive := FusedEndDenotes_tracked_live_payload (S := S) (A := A)
      (E := E) (m := s.mem) (st := s.snk) (isObject := isObject) (out := out)
      hA hL hinv.dom hden
    exact hlive.1 st' m' hout x c hl htrPos
  have hRoots : ∀ x ∈ old, ∀ c : HeapObject,
      s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          ({ s with snk := st', mem := m' } : ParserState).snk.base.refs.inv.heap.lookup x = some c' ∧
            c'.obj = c.obj := by
    intro x hx c hl
    exact hIds x c hl (hOldSub x hx)
  have hReach : HeapPayloadPreservedOnReachable s
      { s with snk := st', mem := m' } old :=
    HeapPayloadPreservedOnReachable.of_root_survives (S := S) hpayAll hRoots hwfT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hv : value with
    | none =>
        exact FusedPushDenotes_none_ok_rootSlot (by simpa [hv] using hpush)
    | some o =>
        exact FusedPushDenotes_some_ok_rootSlot (by simpa [hv] using hpush)
  · rw [hfrP]
    cases value with
    | none =>
        simp only [hframePre]
        by_cases hr : rest = []
        · simp [hr, markLastFailed]
        · simp [hr]
    | some o =>
        simp [hframePre]
  · rw [hstkP]
    simp only [hframePre, hstackPre]
  · exact hIds
  · exact hReach
  · intro x _ c c' hl hl'
    exact hpayAll x c c' hl hl'
  · intro x hx _
    exact hold x hx
  · intro hp
    change st'.base.pending ≠ none
    rw [FusedPushDenotes_ok_pending_pre hpush]
    exact hpendPre hp

private theorem FusedEndDenotes_ok_closeShape {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {rest : List FusedFrame}
    {f : FusedFrame} {old : List ObjId} {isObject : Bool}
    {out : FusedEndResult}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id)
    (hf : s.snk.base.frames = rest ++ [f])
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out) :
    ∀ st' m', out = .ok st' m' →
      ContainerLoopCloseShapeOld s rest f old
        (.ok { s with snk := st', mem := m' }) := by
  cases hden with
  | depthBad hf0 =>
      intro st' m' hout
      rw [hf] at hf0
      simp at hf0
  | frameMismatch rest' f' hf' hne =>
      intro st' m' hout
      cases hout
  | oddObject rest' f' hf' hmatch hisObj hfailed hodd =>
      intro st' m' hout
      cases hout
  | frameFailed rest' f' hf' hmatch hfailed hready =>
      intro st' m' hout
      obtain ⟨hrest, hfEq⟩ := close_align_split hf hf'
      subst rest'
      subst f'
      let pre : FusedDomState :=
        fusedReleaseTruncate (popLastFrame s.snk) f.start
          (s.snk.base.refs.stack.length - f.start)
      have houtBase : FusedEndResult.ofPush
          (FusedPushDenotes A E s.mem pre none) = .ok st' m' := by
        simpa only [pre] using hout
      have hframePre : pre.base.frames = rest := by
        unfold pre
        rw [close_fusedReleaseTruncate_frames]
        exact close_popLastFrame_frames_of_split hf
      have hstackPre : pre.base.refs.stack =
          s.snk.base.refs.stack.take f.start := by
        unfold pre
        rw [close_fusedReleaseTruncate_stack]
        simp [popLastFrame]
      have hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none := by
        intro hp
        unfold pre
        rw [close_fusedReleaseTruncate_pending]
        simpa [popLastFrame] using hp
      have hkcPre : pre.base.keyCache = s.snk.base.keyCache := by
        unfold pre
        rw [close_fusedReleaseTruncate_keyCache]
        simp [popLastFrame]
      cases hpush : FusedPushDenotes A E s.mem pre none with
      | ok st0 m0 =>
          have houtOk : (.ok st0 m0 : FusedEndResult) = .ok st' m' := by
            simpa [hpush, FusedEndResult.ofPush] using houtBase
          injection houtOk with hst hm
          subst st'
          subst m'
          have hout' : FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none) = .ok st0 m0 := by
            simp [hpush, FusedEndResult.ofPush]
          have hden' : FusedEndDenotes S A E s.mem s.snk isObject
              (FusedEndResult.ofPush
                (FusedPushDenotes A E s.mem pre none)) := by
            simpa only [pre] using
              FusedEndDenotes.frameFailed rest f hf hmatch hfailed hready
          exact close_end_push_shape (S := S) (A := A) (E := E)
            (out := FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none))
            (st' := st0) (m' := m0) (pre := pre) (value := none)
            hA hL hinv hcontent hold hOldSub hden' hout'
            hframePre hstackPre hpendPre hkcPre hpush
      | error e st0 m0 =>
          have houtErr : FusedEndResult.ofPush (.error e st0 m0) =
              .ok st' m' := by
            simpa [hpush] using houtBase
          cases houtErr
  | listOk rest' f' l t hf' hobj hisObj hfailed hdenBuild =>
      intro st' m' hout
      obtain ⟨hrest, hfEq⟩ := close_align_split hf hf'
      subst rest'
      subst f'
      let pre : FusedDomState := fusedBuildPre (popLastFrame s.snk) t f.start
      have houtBase : FusedEndResult.ofPush
          (FusedPushDenotes A E s.mem pre (some l)) = .ok st' m' := by
        simpa only [pre] using hout
      have hframePre : pre.base.frames = rest := by
        simp [pre, fusedBuildPre, popLastFrame_of_split hf]
      have hstackPre : pre.base.refs.stack =
          s.snk.base.refs.stack.take f.start := by
        simp [pre, fusedBuildPre, popLastFrame]
      have hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none := by
        intro hp
        simpa [pre, fusedBuildPre, popLastFrame] using hp
      have hkcPre : pre.base.keyCache = s.snk.base.keyCache := by
        simp [pre, fusedBuildPre, popLastFrame]
      cases hpush : FusedPushDenotes A E s.mem pre (some l) with
      | ok st0 m0 =>
          have houtOk : (.ok st0 m0 : FusedEndResult) = .ok st' m' := by
            simpa [hpush, FusedEndResult.ofPush] using houtBase
          injection houtOk with hst hm
          subst st'
          subst m'
          have hout' : FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre (some l)) = .ok st0 m0 := by
            simp [hpush, FusedEndResult.ofPush]
          have hden' : FusedEndDenotes S A E s.mem s.snk isObject
              (FusedEndResult.ofPush
                (FusedPushDenotes A E s.mem pre (some l))) := by
            simpa only [pre] using
              FusedEndDenotes.listOk rest f l t hf hobj hisObj hfailed
                hdenBuild
          exact close_end_push_shape (S := S) (A := A) (E := E)
            (out := FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre (some l)))
            (st' := st0) (m' := m0) (pre := pre) (value := some l)
            hA hL hinv hcontent hold hOldSub hden' hout'
            hframePre hstackPre hpendPre hkcPre hpush
      | error e st0 m0 =>
          have houtErr : FusedEndResult.ofPush (.error e st0 m0) =
              .ok st' m' := by
            simpa [hpush] using houtBase
          cases houtErr
  | listFail rest' f' t hf' hobj hisObj hfailed hdenBuild hready =>
      intro st' m' hout
      obtain ⟨hrest, hfEq⟩ := close_align_split hf hf'
      subst rest'
      subst f'
      let pre : FusedDomState :=
        fusedReleaseTruncate (fusedListFailNote s.snk t) f.start
          (s.snk.base.refs.stack.length - f.start)
      have houtBase : FusedEndResult.ofPush
          (FusedPushDenotes A E s.mem pre none) = .ok st' m' := by
        simpa only [pre] using hout
      have hframePre : pre.base.frames = rest := by
        unfold pre
        rw [close_fusedReleaseTruncate_frames]
        simp [fusedListFailNote, FusedDomState.noteInvDom,
          popLastFrame_of_split hf]
      have hstackPre : pre.base.refs.stack =
          s.snk.base.refs.stack.take f.start := by
        unfold pre
        rw [close_fusedReleaseTruncate_stack]
        simp [fusedListFailNote, FusedDomState.noteInvDom, popLastFrame]
      have hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none := by
        intro hp
        have hpPop : (popLastFrame s.snk).base.pending ≠ none := by
          simpa [popLastFrame] using hp
        have hnote : (fusedListFailNote s.snk t).base.pending ≠ none := by
          unfold fusedListFailNote FusedDomState.noteInvDom
          by_cases hk : (popLastFrame s.snk).base.pending = none
          · simp [hk]
          · simpa [hk] using hpPop
        unfold pre
        rw [close_fusedReleaseTruncate_pending]
        exact hnote
      have hkcPre : pre.base.keyCache = s.snk.base.keyCache := by
        unfold pre
        rw [close_fusedReleaseTruncate_keyCache]
        simp [fusedListFailNote, FusedDomState.noteInvDom, popLastFrame]
      cases hpush : FusedPushDenotes A E s.mem pre none with
      | ok st0 m0 =>
          have houtOk : (.ok st0 m0 : FusedEndResult) = .ok st' m' := by
            simpa [hpush, FusedEndResult.ofPush] using houtBase
          injection houtOk with hst hm
          subst st'
          subst m'
          have hout' : FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none) = .ok st0 m0 := by
            simp [hpush, FusedEndResult.ofPush]
          have hden' : FusedEndDenotes S A E s.mem s.snk isObject
              (FusedEndResult.ofPush
                (FusedPushDenotes A E s.mem pre none)) := by
            simpa only [pre] using
              FusedEndDenotes.listFail rest f t hf hobj hisObj hfailed
                hdenBuild hready
          exact close_end_push_shape (S := S) (A := A) (E := E)
            (out := FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none))
            (st' := st0) (m' := m0) (pre := pre) (value := none)
            hA hL hinv hcontent hold hOldSub hden' hout'
            hframePre hstackPre hpendPre hkcPre hpush
      | error e st0 m0 =>
          have houtErr : FusedEndResult.ofPush (.error e st0 m0) =
              .ok st' m' := by
            simpa [hpush] using houtBase
          cases houtErr
  | dictOk rest' f' d t outSlots hf' hobj hisObj hfailed heven
      hdenBuild houtlen =>
      intro st' m' hout
      obtain ⟨hrest, hfEq⟩ := close_align_split hf hf'
      subst rest'
      subst f'
      let pre : FusedDomState := fusedBuildPre (popLastFrame s.snk) t f.start
      have houtBase : FusedEndResult.ofPush
          (FusedPushDenotes A E s.mem pre (some d)) = .ok st' m' := by
        simpa only [pre] using hout
      have hframePre : pre.base.frames = rest := by
        simp [pre, fusedBuildPre, popLastFrame_of_split hf]
      have hstackPre : pre.base.refs.stack =
          s.snk.base.refs.stack.take f.start := by
        simp [pre, fusedBuildPre, popLastFrame]
      have hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none := by
        intro hp
        simpa [pre, fusedBuildPre, popLastFrame] using hp
      have hkcPre : pre.base.keyCache = s.snk.base.keyCache := by
        simp [pre, fusedBuildPre, popLastFrame]
      cases hpush : FusedPushDenotes A E s.mem pre (some d) with
      | ok st0 m0 =>
          have houtOk : (.ok st0 m0 : FusedEndResult) = .ok st' m' := by
            simpa [hpush, FusedEndResult.ofPush] using houtBase
          injection houtOk with hst hm
          subst st'
          subst m'
          have hout' : FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre (some d)) = .ok st0 m0 := by
            simp [hpush, FusedEndResult.ofPush]
          have hden' : FusedEndDenotes S A E s.mem s.snk isObject
              (FusedEndResult.ofPush
                (FusedPushDenotes A E s.mem pre (some d))) := by
            simpa only [pre] using
              FusedEndDenotes.dictOk rest f d t outSlots hf hobj hisObj
                hfailed heven hdenBuild houtlen
          exact close_end_push_shape (S := S) (A := A) (E := E)
            (out := FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre (some d)))
            (st' := st0) (m' := m0) (pre := pre) (value := some d)
            hA hL hinv hcontent hold hOldSub hden' hout'
            hframePre hstackPre hpendPre hkcPre hpush
      | error e st0 m0 =>
          have houtErr : FusedEndResult.ofPush (.error e st0 m0) =
              .ok st' m' := by
            simpa [hpush] using houtBase
          cases houtErr
  | dictFail rest' f' t outSlots hf' hobj hisObj hfailed heven
      hdenBuild houtlen hready =>
      intro st' m' hout
      obtain ⟨hrest, hfEq⟩ := close_align_split hf hf'
      subst rest'
      subst f'
      let pre : FusedDomState :=
        fusedReleaseTruncate (fusedDictFailNote s.snk t f.start outSlots)
          f.start (s.snk.base.refs.stack.length - f.start)
      have houtBase : FusedEndResult.ofPush
          (FusedPushDenotes A E s.mem pre none) = .ok st' m' := by
        simpa only [pre] using hout
      have hstartLe : f.start ≤ s.snk.base.refs.stack.length :=
        hinv.dom.valid.2.2.2.2.1 f (by rw [hf]; simp)
      have htakeLen : (s.snk.base.refs.stack.take f.start).length =
          f.start := by
        rw [List.length_take, Nat.min_eq_left hstartLe]
      have hframePre : pre.base.frames = rest := by
        unfold pre
        rw [close_fusedReleaseTruncate_frames]
        simp [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
          FusedDomState.setInvDom, FusedDomState.setStackDom,
          popLastFrame_of_split hf]
      have hstackPre : pre.base.refs.stack =
          s.snk.base.refs.stack.take f.start := by
        unfold pre
        rw [close_fusedReleaseTruncate_stack]
        have hqstack : (fusedDictFailNote s.snk t f.start outSlots).base.refs.stack =
            s.snk.base.refs.stack.take f.start ++ outSlots := by
          simp [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
            FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame]
        rw [hqstack, List.take_append_of_le_length (Nat.le_of_eq htakeLen.symm)]
        exact List.take_of_length_le (Nat.le_of_eq htakeLen)
      have hpendPre : s.snk.base.pending ≠ none → pre.base.pending ≠ none := by
        intro hp
        have hpSlice : (fusedSliceReplace s.snk t f.start outSlots).base.pending ≠ none := by
          simpa [fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, popLastFrame] using hp
        have hnote : (fusedDictFailNote s.snk t f.start outSlots).base.pending ≠ none := by
          unfold fusedDictFailNote FusedDomState.noteInvDom
          by_cases hk : (fusedSliceReplace s.snk t f.start outSlots).base.pending = none
          · simp [hk]
          · simpa [hk] using hpSlice
        unfold pre
        rw [close_fusedReleaseTruncate_pending]
        exact hnote
      have hkcPre : pre.base.keyCache = s.snk.base.keyCache := by
        unfold pre
        rw [close_fusedReleaseTruncate_keyCache]
        simp [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
          FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame]
      cases hpush : FusedPushDenotes A E s.mem pre none with
      | ok st0 m0 =>
          have houtOk : (.ok st0 m0 : FusedEndResult) = .ok st' m' := by
            simpa [hpush, FusedEndResult.ofPush] using houtBase
          injection houtOk with hst hm
          subst st'
          subst m'
          have hout' : FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none) = .ok st0 m0 := by
            simp [hpush, FusedEndResult.ofPush]
          have hden' : FusedEndDenotes S A E s.mem s.snk isObject
              (FusedEndResult.ofPush
                (FusedPushDenotes A E s.mem pre none)) := by
            simpa only [pre] using
              FusedEndDenotes.dictFail rest f t outSlots hf hobj hisObj
                hfailed heven hdenBuild houtlen hready
          exact close_end_push_shape (S := S) (A := A) (E := E)
            (out := FusedEndResult.ofPush
              (FusedPushDenotes A E s.mem pre none))
            (st' := st0) (m' := m0) (pre := pre) (value := none)
            hA hL hinv hcontent hold hOldSub hden' hout'
            hframePre hstackPre hpendPre hkcPre hpush
      | error e st0 m0 =>
          have houtErr : FusedEndResult.ofPush (.error e st0 m0) =
              .ok st' m' := by
            simpa [hpush] using houtBase
          cases houtErr

/-- Successful array-end outcomes derived by the source end adapter satisfy the
full loop close shape on the carried old-id carrier. -/
theorem sourceEndArrayAdapter_closeShape {S : Singletons} {A : AllocOp}
    {E : Env} {s : ParserState} {rest : List FusedFrame}
    {f : FusedFrame} {vs : List LeanLLVM.JSON.Value} {old : List ObjId}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hframe : ArrayFrameInv S s rest f vs)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id) :
    ContainerLoopCloseShapeOld s rest f old
      (applyEndResult s (sourceEndArrayAdapter S A E s)) := by
  by_cases hex : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk false out
  · have hden := sourceEndArrayAdapter_denotes (S := S) (A := A) (E := E) hex
    cases hres : sourceEndArrayAdapter S A E s with
    | ok st' m' =>
        simpa [applyEndResult] using
          FusedEndDenotes_ok_closeShape (S := S) (A := A) (E := E)
            (isObject := false) hA hL hinv hcontent hold hOldSub hframe.1 hden st' m' hres
    | error e st' m' =>
        simp [applyEndResult, ContainerLoopCloseShapeOld]
  · have hres : sourceEndArrayAdapter S A E s =
        .error .badTape s.snk s.mem := by
      unfold sourceEndArrayAdapter sourceEndAdapter
      have hsuccFalse : ¬ ∃ out : FusedEndResult,
          FusedEndDenotes S A E s.mem s.snk false out ∧
            FusedEndSuccessResult out := by
        intro hs
        exact hex ⟨hs.choose, hs.choose_spec.1⟩
      rw [dif_neg hsuccFalse, dif_neg hex]
    rw [hres]
    simp [applyEndResult, ContainerLoopCloseShapeOld]

/-- Failed-frame array-end close shape on the carried old-id carrier. -/
theorem sourceEndArrayAdapter_failed_closeShape {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {rest : List FusedFrame}
    {f : FusedFrame} {old : List ObjId}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hframe : ArrayFrameFailedInv S s rest f)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id) :
    ContainerLoopCloseShapeOld s rest f old
      (applyEndResult s (sourceEndArrayAdapter S A E s)) := by
  by_cases hex : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk false out
  · have hden := sourceEndArrayAdapter_denotes (S := S) (A := A) (E := E) hex
    cases hres : sourceEndArrayAdapter S A E s with
    | ok st' m' =>
        simpa [applyEndResult] using
          FusedEndDenotes_ok_closeShape (S := S) (A := A) (E := E)
            (isObject := false) hA hL hinv hcontent hold hOldSub hframe.1 hden st' m' hres
    | error e st' m' =>
        simp [applyEndResult, ContainerLoopCloseShapeOld]
  · have hres : sourceEndArrayAdapter S A E s =
        .error .badTape s.snk s.mem := by
      unfold sourceEndArrayAdapter sourceEndAdapter
      have hsuccFalse : ¬ ∃ out : FusedEndResult,
          FusedEndDenotes S A E s.mem s.snk false out ∧
            FusedEndSuccessResult out := by
        intro hs
        exact hex ⟨hs.choose, hs.choose_spec.1⟩
      rw [dif_neg hsuccFalse, dif_neg hex]
    rw [hres]
    simp [applyEndResult, ContainerLoopCloseShapeOld]

/-- Successful object-end outcomes derived by the source end adapter satisfy
the full loop close shape on the carried old-id carrier. -/
theorem sourceEndObjectAdapter_closeShape {S : Singletons} {A : AllocOp}
    {E : Env} {s : ParserState} {rest : List FusedFrame}
    {f : FusedFrame} {members : List (List Nat × LeanLLVM.JSON.Value)}
    {old : List ObjId}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hframe : ObjectFrameInv S s rest f members)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id) :
    ContainerLoopCloseShapeOld s rest f old
      (applyEndResult s (sourceEndObjectAdapter S A E s)) := by
  by_cases hex : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk true out
  · have hden := sourceEndObjectAdapter_denotes (S := S) (A := A) (E := E) hex
    cases hres : sourceEndObjectAdapter S A E s with
    | ok st' m' =>
        simpa [applyEndResult] using
          FusedEndDenotes_ok_closeShape (S := S) (A := A) (E := E)
            (isObject := true) hA hL hinv hcontent hold hOldSub hframe.1 hden st' m' hres
    | error e st' m' =>
        simp [applyEndResult, ContainerLoopCloseShapeOld]
  · have hres : sourceEndObjectAdapter S A E s =
        .error .badTape s.snk s.mem := by
      unfold sourceEndObjectAdapter sourceEndAdapter
      have hsuccFalse : ¬ ∃ out : FusedEndResult,
          FusedEndDenotes S A E s.mem s.snk true out ∧
            FusedEndSuccessResult out := by
        intro hs
        exact hex ⟨hs.choose, hs.choose_spec.1⟩
      rw [dif_neg hsuccFalse, dif_neg hex]
    rw [hres]
    simp [applyEndResult, ContainerLoopCloseShapeOld]

/-- Failed-frame object-end close shape on the carried old-id carrier. -/
theorem sourceEndObjectAdapter_failed_closeShape {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {rest : List FusedFrame}
    {f : FusedFrame} {old : List ObjId}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hframe : ObjectFrameFailedInv S s rest f)
    (hold : HeapOldLive s old)
    (hOldSub : ∀ x ∈ old,
      x ∈ (s.snk.base.refs.stack.take f.start).filterMap id) :
    ContainerLoopCloseShapeOld s rest f old
      (applyEndResult s (sourceEndObjectAdapter S A E s)) := by
  by_cases hex : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk true out
  · have hden := sourceEndObjectAdapter_denotes (S := S) (A := A) (E := E) hex
    cases hres : sourceEndObjectAdapter S A E s with
    | ok st' m' =>
        simpa [applyEndResult] using
          FusedEndDenotes_ok_closeShape (S := S) (A := A) (E := E)
            (isObject := true) hA hL hinv hcontent hold hOldSub hframe.1 hden st' m' hres
    | error e st' m' =>
        simp [applyEndResult, ContainerLoopCloseShapeOld]
  · have hres : sourceEndObjectAdapter S A E s =
        .error .badTape s.snk s.mem := by
      unfold sourceEndObjectAdapter sourceEndAdapter
      have hsuccFalse : ¬ ∃ out : FusedEndResult,
          FusedEndDenotes S A E s.mem s.snk true out ∧
            FusedEndSuccessResult out := by
        intro hs
        exact hex ⟨hs.choose, hs.choose_spec.1⟩
      rw [dif_neg hsuccFalse, dif_neg hex]
    rw [hres]
    simp [applyEndResult, ContainerLoopCloseShapeOld]

end Zjson.ParserProof.FusedRefinement
