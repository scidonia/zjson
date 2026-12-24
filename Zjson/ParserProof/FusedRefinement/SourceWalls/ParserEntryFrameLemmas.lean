/-
Frame-length lemmas for the concrete source parser operations, the source
composed array/object entry points, and the C16 loop reachability predicate,
together with selector and end-adapter existence helpers for the entry
witnesses.

All statements here are proof-only helper lemmas for `ParserEntrySource`;
no public wall-row theorem statement is changed here.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringEffectsRealization
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberEffectsRealization
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserEndAdapters

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Low-level frame-length lemmas -/

theorem markLastFailed_ne_nil {frames : List FusedFrame} (h : frames ≠ []) :
    markLastFailed frames ≠ [] := by
  cases frames with
  | nil => exact (h rfl).elim
  | cons f rest =>
      cases rest <;> simp [markLastFailed]

theorem pushFramesNe_length (frames : List FusedFrame) (value : Option ObjId) :
    (pushFramesNe frames value).length = frames.length := by
  cases value with
  | none => simp [pushFramesNe, markLastFailed_length]
  | some _ => simp [pushFramesNe]

theorem pushFrames_length (frames : List FusedFrame) (value : Option ObjId) :
    (pushFrames frames value).length = frames.length := by
  cases value with
  | some _ => simp [pushFrames]
  | none =>
      by_cases h : frames = []
      · simp [pushFrames, h]
      · simp [pushFrames, h, markLastFailed_length]

theorem pushStack_frames_eq (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).base.frames = pushFrames st.base.frames value := by
  cases value <;> rfl

theorem FusedEnsureDenotes_ok_frames {A : AllocOp} {m me : Mem}
    {st es : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .ok es me) :
    es.base.frames = st.base.frames := by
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
          | ok p len m1 =>
              cases p with
              | none =>
                  simp only [hs] at h
                  cases h
              | some ptr =>
                  simp only [hs] at h
                  cases h
                  simp [ensureGrowState]

theorem FusedPushDenotes_ok_frames_eq {A : AllocOp} {E : Env} {m m' : Mem}
    {st st' : FusedDomState} {value : Option ObjId}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.frames = pushFrames st.base.frames value := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    cases value <;> simp [FusedDomState.setRoot, pushFrames, hf]
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      exact pushStack_frames_eq st value
    · rw [if_neg hlt] at h
      cases he : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [he] at h
          cases value with
          | none => cases h
          | some o => cases h
      | ok es me =>
          simp only [he] at h
          try dsimp only at h
          cases h
          have hfes := FusedEnsureDenotes_ok_frames he
          rw [pushStack_frames_eq, hfes]

theorem FusedPushDenotes_error_frames_eq {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId} {e : Fail}
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    st'.base.frames = st.base.frames := by
  unfold FusedPushDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases he : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | ok es me =>
          simp only [he] at h
          try dsimp only at h
          cases h
      | fail mf =>
          simp only [he] at h
          cases value with
          | none =>
              simp only at h
              cases h
              rfl
          | some o =>
              simp only at h
              cases h
              rfl

theorem FusedPushDenotes_ok_frames_length {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.frames.length = st.base.frames.length := by
  rw [FusedPushDenotes_ok_frames_eq h, pushFrames_length]

theorem FusedPushDenotes_error_frames_length {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId} {e : Fail}
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    st'.base.frames.length = st.base.frames.length := by
  rw [FusedPushDenotes_error_frames_eq h]

theorem FusedPushDenotes_ok_frames_nonempty {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    (hne : st.base.frames ≠ [])
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.frames ≠ [] := by
  rw [FusedPushDenotes_ok_frames_eq h]
  cases value with
  | some _ => exact hne
  | none =>
      by_cases hf : st.base.frames = []
      · exact (hne hf).elim
      · simp [pushFrames, hf, markLastFailed_ne_nil hne]

theorem FusedPushDenotes_error_frames_nonempty {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId} {e : Fail}
    (hne : st.base.frames ≠ [])
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    st'.base.frames ≠ [] := by
  rw [FusedPushDenotes_error_frames_eq h]
  exact hne

theorem FusedPushCachedDenotes_ok_frames_length {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {obj : ObjId}
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    st'.base.frames.length = st.base.frames.length := by
  unfold FusedPushCachedDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
    simp [retainRootState, hf]
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      try dsimp only at h
      cases h
      simp [retainPushStackState]
    · rw [if_neg hlt] at h
      cases he : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          simp only [he] at h
          cases h
      | ok es me =>
          simp only [he] at h
          try dsimp only at h
          cases h
          have hfes := FusedEnsureDenotes_ok_frames he
          simp [retainPushStackState, hfes]

theorem FusedPushCachedDenotes_error_frames_eq {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {obj : ObjId} {e : Fail}
    (h : FusedPushCachedDenotes A m st obj = .error e st' m') :
    st'.base.frames = st.base.frames := by
  unfold FusedPushCachedDenotes at h
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at h
    cases h
  · rw [if_neg hf] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      try dsimp only at h
      cases h
    · rw [if_neg hlt] at h
      cases he : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | ok es me =>
          simp only [he] at h
          try dsimp only at h
          cases h
      | fail mf =>
          simp only [he] at h
          cases h
          rfl

theorem FusedPushCachedDenotes_frames_length {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {obj : ObjId}
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    st'.base.frames.length = st.base.frames.length := by
  exact FusedPushCachedDenotes_ok_frames_length h

theorem FusedPushBuiltDenotes_ok_frames_length {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    (h : FusedPushBuiltDenotes A E m st built = .ok st' m') :
    st'.base.frames.length = st.base.frames.length := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o =>
      have h' : FusedPushDenotes A E m st (some o) = .ok st' m' := h
      exact FusedPushDenotes_ok_frames_length h'
  | error e =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base e }
      have h' : FusedPushDenotes A E m stN none = .ok st' m' := h
      have hlen := FusedPushDenotes_ok_frames_length h'
      rw [hlen]
      by_cases hp : st.base.pending = none <;> simp [stN, FusedNoteState, hp]

theorem FusedPushBuiltDenotes_error_frames_length {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {e : Fail}
    (h : FusedPushBuiltDenotes A E m st built = .error e st' m') :
    st'.base.frames.length = st.base.frames.length := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o =>
      have h' : FusedPushDenotes A E m st (some o) = .error e st' m' := h
      exact FusedPushDenotes_error_frames_length h'
  | error f =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base f }
      have h' : FusedPushDenotes A E m stN none = .error e st' m' := h
      have hlen := FusedPushDenotes_error_frames_length h'
      rw [hlen]
      by_cases hp : st.base.pending = none <;> simp [stN, FusedNoteState, hp]

theorem sinkPushBuiltCall_frames_length (A : AllocOp) (E : Env)
    (s : ParserState) (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.snk.base.frames.length =
      s.snk.base.frames.length := by
  unfold sinkPushBuiltCall
  cases h : FusedPushBuiltDenotes A E s.mem s.snk built with
  | ok st m =>
      simp only [h]
      exact FusedPushBuiltDenotes_ok_frames_length h
  | error e st m =>
      simp only [h]
      exact FusedPushBuiltDenotes_error_frames_length h

theorem sinkPushCachedCall_frames_length (A : AllocOp) (s : ParserState)
    (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.snk.base.frames.length =
      s.snk.base.frames.length := by
  unfold sinkPushCachedCall
  cases h : FusedPushCachedDenotes A s.mem s.snk obj with
  | ok st m =>
      simp only [h]
      exact FusedPushCachedDenotes_ok_frames_length h
  | error e st m =>
      simp only [h]
      have hf := FusedPushCachedDenotes_error_frames_eq h
      rw [hf]

theorem sinkPushBuiltCall_frames_nonempty (A : AllocOp) (E : Env)
    (s : ParserState) (built : Except Fail ObjId)
    (hne : s.snk.base.frames ≠ []) :
    (sinkPushBuiltCall A E s built).1.snk.base.frames ≠ [] := by
  intro hemp
  have hlen := sinkPushBuiltCall_frames_length A E s built
  rw [hemp, List.length_nil] at hlen
  exact hne (List.length_eq_zero_iff.mp hlen.symm)

theorem sinkPushCachedCall_frames_nonempty (A : AllocOp) (s : ParserState)
    (obj : ObjId) (hne : s.snk.base.frames ≠ []) :
    (sinkPushCachedCall A s obj).1.snk.base.frames ≠ [] := by
  intro hemp
  have hlen := sinkPushCachedCall_frames_length A s obj
  rw [hemp, List.length_nil] at hlen
  exact hne (List.length_eq_zero_iff.mp hlen.symm)

theorem sinkBeginCall_ok_frames_length {isObject : Bool} {s s' : ParserState}
    (h : sinkBeginCall isObject s = (s', .ok ())) :
    s'.snk.base.frames.length = s.snk.base.frames.length + 1 := by
  unfold sinkBeginCall FusedBeginDenotes at h
  by_cases hcap : s.snk.base.frames.length = maxFrames
  · rw [if_pos hcap] at h
    simp at h
  · rw [if_neg hcap] at h
    cases h
    simp

theorem parserSkipWs_frames_eq (s : ParserState) :
    (parserSkipWs s).snk.base.frames = s.snk.base.frames := by
  unfold parserSkipWs
  split <;> rfl

theorem parserSkipWs_inc_frames_eq (s : ParserState) (k : Nat) :
    (parserSkipWs { s with i := k }).snk.base.frames =
      s.snk.base.frames := by
  rw [parserSkipWs_frames_eq]

/-! ## Key-cache frame lemmas -/

theorem FusedKeyCacheDenotes_frames_eq {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st', m')) :
    st'.frames = st.frames := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some k =>
      simp only [hk] at h
      injection h with htri
      injection htri with hkc hrest
      injection hrest with hst hm
      rw [← hst]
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
                      simp [FusedSetKeyCache]
                  | succ n' => simp [hs] at h

theorem FusedRememberKeyDenotes_frames_eq {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (h : FusedRememberKeyDenotes A m st elemSize bytes len obj = (st', m')) :
    st'.frames = st.frames := by
  unfold FusedRememberKeyDenotes at h
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate] at h
    cases h
    rfl
  · rw [if_neg hgate] at h
    cases hkc : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hkc] at h
        cases h
        rfl
    | some p =>
        obtain ⟨kc, st1, m1⟩ := p
        simp only [hkc] at h
        have hfr := FusedKeyCacheDenotes_frames_eq hkc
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
              simp [fusedRememberInsertState, FusedSetKeyCache, hfr]

theorem parserRememberKeyInv_frames_eq (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).snk.base.frames =
      s.snk.base.frames := by
  unfold parserRememberKeyInv
  exact FusedRememberKeyDenotes_frames_eq rfl

theorem keyCacheLookupInv_frames_eq (s : ParserState)
    (bytes : List UInt8) (len : Nat) :
    (keyCacheLookupInv s bytes len).2.snk.base.frames =
      s.snk.base.frames := by
  unfold keyCacheLookupInv
  rfl

theorem FusedFindKeyDenotes_frames_eq (st : FusedBuilderState)
    (bytes : List UInt8) (len : Nat) :
    (FusedFindKeyDenotes st bytes len).2.frames = st.frames := by
  unfold FusedFindKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hkc : st.keyCache with
    | none => rfl
    | some kc =>
        by_cases hd : kc.disabled
        · simp [hd]
        · simp [hd, FusedSetKeyCache]

/-! ## Effect frame-length interfaces -/

structure ParserStringEffectsFrames {S : Singletons}
    (e : ParserStringEffects S) : Prop where
  newAscii_ok_frames : ∀ {s s' o bytes},
    e.newAscii s bytes = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newUnicodeKnown_ok_frames : ∀ {s s' o bytes nchars maxchar},
    e.newUnicodeKnown s bytes nchars maxchar = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newUnicodeFromCodes_ok_frames : ∀ {s s' o codes nchars maxchar},
    e.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  pushBuilt_frames : ∀ {s s' r built},
    e.pushBuilt s built = (s', r) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  pushCached_frames : ∀ {s s' res obj},
    e.pushCached s obj = (s', res) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  rememberKey_frames : ∀ s bytes len obj,
    (e.rememberKey s bytes len obj).snk.base.frames.length =
      s.snk.base.frames.length
  cacheLookup_frames : ∀ s bytes len,
    (e.cacheLookup s bytes len).2.snk.base.frames.length =
      s.snk.base.frames.length
  cacheStore_frames : ∀ s bytes len obj,
    (e.cacheStore s bytes len obj).snk.base.frames.length =
      s.snk.base.frames.length

structure ParserNumberEffectsFrames {S : Singletons}
    (e : ParserNumberEffects S) : Prop where
  newSigned_ok_frames : ∀ {s s' o v},
    e.newSigned s v = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newUnsigned_ok_frames : ∀ {s s' o v},
    e.newUnsigned s v = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newFloat_ok_frames : ∀ {s s' o bits},
    e.newFloat s bits = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newBigInt_ok_frames : ∀ {s s' o bytes},
    e.newBigInt s bytes = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newFloatLexeme_ok_frames : ∀ {s s' o bytes},
    e.newFloatLexeme s bytes = .ok (s', o) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  pushBuilt_frames : ∀ {s s' r built},
    e.pushBuilt s built = (s', r) →
      s'.snk.base.frames.length = s.snk.base.frames.length

/-! ## Constructor relation frame facts -/

theorem ParserNewAsciiStringOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (h : ParserNewAsciiStringOk S E s s' bytes o) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewAsciiStringOk at h
  rcases h with ⟨r, out, st, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17⟩
  exact h16

theorem ParserNewUnicodeKnownOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId}
    (h : ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewUnicodeKnownOk at h
  rcases h with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  exact h20

theorem ParserNewUnicodeFromCodesOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId}
    (h : ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewUnicodeFromCodesOk at h
  rcases h with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24⟩
  exact h23

theorem ParserNewSignedOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int}
    (h : ParserNewSignedOk S E s s' o v) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewSignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hf, _, _⟩
  exact hf.frames_eq

theorem ParserNewUnsignedOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat}
    (h : ParserNewUnsignedOk S E s s' o v) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewUnsignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hf, _, _⟩
  exact hf.frames_eq

theorem ParserNewFloatOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : ParserNewFloatOk S E s s' o bits) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewFloatOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hf, _, _⟩
  exact hf.frames_eq

theorem ParserNewBigIntOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (h : ParserNewBigIntOk S E s s' bytes o) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hf, _, _⟩
  exact hf.frames_eq

theorem ParserNewFloatLexemeOk_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (h : ParserNewFloatLexemeOk S E s s' bytes o) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hf, _, _⟩
  exact hf.frames_eq

/-! ## Selector existence and frame helper lemmas -/

theorem chooseEffectCall_ok_frames {P : ParserState → ObjId → Prop}
    {s s' : ParserState} {o : ObjId}
    (hframe : ∀ {t o'}, P t o' → t.snk.base.frames = s.snk.base.frames)
    (h : chooseEffectCall P s = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold chooseEffectCall at h
  by_cases hex : ∃ s' o, P s' o
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    rw [← hs]
    exact hframe hspec
  · rw [dif_neg hex] at h
    simp at h

theorem chooseEffectCall_ok_exists {P : ParserState → ObjId → Prop}
    {s s' : ParserState} {o : ObjId}
    (h : chooseEffectCall P s = .ok (s', o)) :
    P s' o := by
  unfold chooseEffectCall at h
  by_cases hex : ∃ s' o, P s' o
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewSigned_ok_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int}
    (h : selectNewSigned S E s v = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold selectNewSigned at h
  by_cases hex : ∃ p : ParserState × ObjId, ParserNewSignedOk S E s p.1 p.2 v
  · rw [dif_pos hex] at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs]
    exact ParserNewSignedOk_frames hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewSigned_ok_exists {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int}
    (h : selectNewSigned S E s v = .ok (s', o)) :
    ParserNewSignedOk S E s s' o v := by
  unfold selectNewSigned at h
  by_cases hex : ∃ p : ParserState × ObjId, ParserNewSignedOk S E s p.1 p.2 v
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewUnsigned_ok_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat}
    (h : selectNewUnsigned S E s v = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold selectNewUnsigned at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewUnsignedOk S E s p.1 p.2 v
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs]
    exact ParserNewUnsignedOk_frames hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewFloat_ok_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : selectNewFloat S E s bits = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold selectNewFloat at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewFloatOk S E s p.1 p.2 bits
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs]
    exact ParserNewFloatOk_frames hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewBigInt_ok_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : selectNewBigInt S E s bytes = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold selectNewBigInt at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewBigIntOk S E s p.1 bytes p.2
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs]
    exact ParserNewBigIntOk_frames hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewFloatLexeme_ok_frames {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : selectNewFloatLexeme S E s bytes = .ok (s', o)) :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold selectNewFloatLexeme at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewFloatLexemeOk S E s p.1 bytes p.2
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs]
    exact ParserNewFloatLexemeOk_frames hspec
  · rw [dif_neg hex] at h
    simp at h

/-! ## Concrete effect frame instances -/

theorem sourceStringEffects_frames (S : Singletons) (A : AllocOp) (E : Env) :
    ParserStringEffectsFrames (sourceStringEffects S A E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o bytes h
    have h' : chooseEffectCall
        (fun s' o => ParserNewAsciiStringOk S E s s' bytes o) s =
        .ok (s', o) := by
      simpa [sourceStringEffects] using h
    exact congrArg List.length
      (chooseEffectCall_ok_frames
        (fun {t o'} hrel => ParserNewAsciiStringOk_frames hrel) h')
  · intro s s' o bytes nchars maxchar h
    have h' : chooseEffectCall
        (fun s' o => ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o)
        s = .ok (s', o) := by
      simpa [sourceStringEffects] using h
    exact congrArg List.length
      (chooseEffectCall_ok_frames
        (fun {t o'} hrel => ParserNewUnicodeKnownOk_frames hrel) h')
  · intro s s' o codes nchars maxchar h
    have h' : chooseEffectCall
        (fun s' o => ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o)
        s = .ok (s', o) := by
      simpa [sourceStringEffects] using h
    exact congrArg List.length
      (chooseEffectCall_ok_frames
        (fun {t o'} hrel => ParserNewUnicodeFromCodesOk_frames hrel) h')
  · intro s s' r built h
    have hc : sinkPushBuiltCall A E s built = (s', r) := by
      simpa [sourceStringEffects] using h
    have hlen := sinkPushBuiltCall_frames_length A E s built
    simpa [hc] using hlen
  · intro s s' res obj h
    have hc : sinkPushCachedCall A s obj = (s', res) := by
      simpa [sourceStringEffects] using h
    have hlen := sinkPushCachedCall_frames_length A s obj
    simpa [hc] using hlen
  · intro s bytes len obj
    have h' : (sourceStringEffects S A E).rememberKey s bytes len obj =
        parserRememberKeyInv A s bytes len obj := by
      simp [sourceStringEffects]
    rw [h', parserRememberKeyInv_frames_eq]
  · intro s bytes len
    have h' : (sourceStringEffects S A E).cacheLookup s bytes len =
        keyCacheLookupInv s bytes len := by
      simp [sourceStringEffects]
    rw [h', keyCacheLookupInv_frames_eq]
  · intro s bytes len obj
    simp [sourceStringEffects]

theorem sourceNumberEffects_frames (S : Singletons) (A : AllocOp) (E : Env) :
    ParserNumberEffectsFrames (sourceNumberEffects S A E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o v h
    have h' : selectNewSigned S E s v = .ok (s', o) := by
      simpa [sourceNumberEffects] using h
    rw [selectNewSigned_ok_frames h']
  · intro s s' o v h
    have h' : selectNewUnsigned S E s v = .ok (s', o) := by
      simpa [sourceNumberEffects] using h
    rw [selectNewUnsigned_ok_frames h']
  · intro s s' o bits h
    have h' : selectNewFloat S E s bits = .ok (s', o) := by
      simpa [sourceNumberEffects] using h
    rw [selectNewFloat_ok_frames h']
  · intro s s' o bytes h
    have h' : selectNewBigInt S E s bytes = .ok (s', o) := by
      simpa [sourceNumberEffects] using h
    rw [selectNewBigInt_ok_frames h']
  · intro s s' o bytes h
    have h' : selectNewFloatLexeme S E s bytes = .ok (s', o) := by
      simpa [sourceNumberEffects] using h
    rw [selectNewFloatLexeme_ok_frames h']
  · intro s s' r built h
    have hc : sinkPushBuiltCall A E s built = (s', r) := by
      simpa [sourceNumberEffects] using h
    have hlen := sinkPushBuiltCall_frames_length A E s built
    simpa [hc] using hlen

/-! ## String source scan frame-length lemmas -/

def FastEscapedFramesLength (s : ParserState) : FastEscapedResult → Prop
  | .accepted t => t.snk.base.frames.length = s.snk.base.frames.length
  | .declined _ => True
  | .failed _ _ => True

def ParserStringScanFramesLength (s : ParserState) : ParserStringScan → Prop
  | .done t _ _ _ => t.snk.base.frames.length = s.snk.base.frames.length
  | .accepted t => t.snk.base.frames.length = s.snk.base.frames.length
  | .error _ _ => True

theorem fastEscapedAux_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      FastEscapedFramesLength s
        (fastEscapedAux e q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh
      simp [fastEscapedAux, FastEscapedFramesLength]
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh
      simp only [fastEscapedAux]
      try dsimp only
      by_cases hi : i ≥ s.n
      · rw [if_pos hi]
        simp only [FastEscapedFramesLength]
      · rw [if_neg hi]
        try dsimp only
        by_cases hquote : parserDocByte s i = 0x22
        · rw [if_pos hquote]
          cases hnew : e.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnew]
              cases hpb : e.pushBuilt s (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 =>
                      simp only [hpb, FastEscapedFramesLength]
                  | ok u =>
                      simp only [hpb]
                      simpa [FastEscapedFramesLength] using
                        hf.pushBuilt_frames hpb
          | ok p =>
              obtain ⟨s1, obj⟩ := p
              have hlen1 := hf.newUnicodeFromCodes_ok_frames hnew
              simp only [hnew]
              cases hpb : e.pushBuilt s1 (.ok obj) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f =>
                      simp only [hpb, FastEscapedFramesLength]
                  | ok u =>
                      simp only [hpb]
                      have hlen2 := hf.pushBuilt_frames hpb
                      have htot : s2.snk.base.frames.length =
                          s.snk.base.frames.length :=
                        hlen2.trans hlen1
                      simpa [FastEscapedFramesLength] using htot
        · rw [if_neg hquote]
          try dsimp only
          by_cases hctl : parserDocByte s i < 0x20
          · rw [if_pos hctl]
            simp only [FastEscapedFramesLength]
          · rw [if_neg hctl]
            by_cases hbs : parserDocByte s i ≠ 0x5C
            · rw [if_pos hbs]
              by_cases hlt80 : parserDocByte s i < 0x80
              · rw [if_pos hlt80]
                by_cases ho : o ≥ 64
                · rw [if_pos ho]
                  simp only [FastEscapedFramesLength]
                · rw [if_neg ho]
                  exact ih _ _ _ _ _ _
              · rw [if_neg hlt80]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp [hu, FastEscapedFramesLength]
                | some p =>
                    obtain ⟨cp, k⟩ := p
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp
                    · rw [if_pos hnc]
                      simp only [FastEscapedFramesLength]
                    · rw [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · rw [if_pos ho]
                        simp only [FastEscapedFramesLength]
                      · rw [if_neg ho]
                        exact ih _ _ _ _ _ _
            · rw [if_neg hbs]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · rw [if_pos hi1]
                simp only [FastEscapedFramesLength]
              · rw [if_neg hi1]
                try dsimp only
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · rw [if_pos hue]
                  by_cases hi4 : i + 1 + 4 ≥ s.n
                  · rw [if_pos hi4]
                    simp only [FastEscapedFramesLength]
                  · rw [if_neg hi4]
                    cases hx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hx, FastEscapedFramesLength]
                    | some hi =>
                        simp only [hx]
                        cases hres : (if 55296 ≤ hi ∧ hi ≤ 57343 then
                            if 56320 ≤ hi then (none : Option (Nat × Nat))
                            else if i + 1 + 5 + 1 ≥ s.n then none
                            else if parserDocByte s (i + 1 + 5) ≠ 92 ∨
                                    parserDocByte s (i + 1 + 5 + 1) ≠ 117 then none
                            else if i + 1 + 5 + 5 ≥ s.n then none
                            else match parserHex4At s (i + 1 + 5 + 2) with
                              | none => none
                              | some lo =>
                                  if lo < 56320 ∨ lo > 57343 then none
                                  else some (65536 + ((hi - 55296) * 1024 +
                                    (lo - 56320)), i + 1 + 5 + 6)
                          else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres, FastEscapedFramesLength]
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres]
                            by_cases hnc : IsNoncharacter cp
                            · rw [if_pos hnc]
                              simp only [FastEscapedFramesLength]
                            · rw [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · rw [if_pos ho]
                                simp only [FastEscapedFramesLength]
                              · rw [if_neg ho]
                                exact ih _ _ _ _ _ _
                · rw [if_neg hue]
                  try dsimp only
                  cases hcp : (if parserDocByte s (i + 1) = 34 then
                      (some 34 : Option Nat)
                      else if parserDocByte s (i + 1) = 92 then some 92
                      else if parserDocByte s (i + 1) = 47 then some 47
                      else if parserDocByte s (i + 1) = 98 then some 8
                      else if parserDocByte s (i + 1) = 102 then some 12
                      else if parserDocByte s (i + 1) = 110 then some 10
                      else if parserDocByte s (i + 1) = 114 then some 13
                      else if parserDocByte s (i + 1) = 116 then some 9
                      else none) with
                  | none =>
                      simp only [hcp, FastEscapedFramesLength]
                  | some cp =>
                      simp only [hcp]
                      by_cases ho : o ≥ 64
                      · rw [if_pos ho]
                        simp only [FastEscapedFramesLength]
                      · rw [if_neg ho]
                        exact ih _ _ _ _ _ _

theorem fastEscapedSource_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    (s : ParserState) (q : Nat) :
    FastEscapedFramesLength s (fastEscapedSource e s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_frames_length hf q (s.n + 1) s (q + 1) 0 0 [] false

theorem parserTailScan_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      ParserStringScanFramesLength s
        (parserTailScan e q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high
      simp only [parserTailScan]
      simp [ParserStringScanFramesLength]
  | succ fuel ih =>
      intro s j special high
      simp only [parserTailScan]
      try dsimp only
      split
      · simp [ParserStringScanFramesLength]
      · split
        · simp [ParserStringScanFramesLength]
        · split
          · cases hres : fastEscapedSource e s q with
            | accepted s' =>
                simp only [hres]
                have hfres := fastEscapedSource_frames_length hf s q
                rw [hres] at hfres
                exact hfres
            | declined s' =>
                simp only [hres]
                exact ih s (j + 2) _ _
            | failed s' err =>
                simp only [hres, ParserStringScanFramesLength]
          · exact ih s (j + 1) _ _

theorem parserBlockScan_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      ParserStringScanFramesLength s
        (parserBlockScan e q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh
      simp only [parserBlockScan]
      exact parserTailScan_frames_length hf q (s.n + 1) s i special hvHigh
  | succ fuel ih =>
      intro s i special hvHigh
      simp only [parserBlockScan]
      try dsimp only
      split
      · cases hsp : parserFirstSpecial?
            ((List.range 32).map (fun k => parserDocByte s (i + k))) with
        | none =>
            simp only [hsp]
            exact ih s (i + 32) _ _
        | some k =>
            simp only [hsp]
            try dsimp only
            split
            · simp [ParserStringScanFramesLength]
            · split
              · cases hres : fastEscapedSource e s q with
                | accepted s' =>
                    simp only [hres]
                    have hfres := fastEscapedSource_frames_length hf s q
                    rw [hres] at hfres
                    exact hfres
                | declined s' =>
                    simp only [hres]
                    cases hfc : ModelFused.findClose s.doc q with
                    | some close => simp [ParserStringScanFramesLength]
                    | none => simp [ParserStringScanFramesLength]
                | failed s' err =>
                    simp only [hres, ParserStringScanFramesLength]
              · cases hfc : ModelFused.findClose s.doc q with
                | some close => simp [ParserStringScanFramesLength]
                | none => simp [ParserStringScanFramesLength]
      · exact parserTailScan_frames_length hf q (s.n + 1) s i special hvHigh

theorem parserStringScanSource_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    (s : ParserState) (q : Nat) :
    ParserStringScanFramesLength s (parserStringScanSource e s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_frames_length hf q (s.n + 1) s (q + 1) false false

/-! ## End-adapter frames and success existence -/

theorem sourceEndAdapter_ok_denotes {S : Singletons} {A : AllocOp} {E : Env}
    {isObject : Bool} {s : ParserState} {st' : FusedDomState} {m' : Mem}
    (h : sourceEndAdapter S A E isObject s = .ok st' m') :
    FusedEndDenotes S A E s.mem s.snk isObject (.ok st' m') := by
  unfold sourceEndAdapter at h
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc] at h
    rw [← h]
    exact (Classical.choose_spec hsucc).1
  · rw [dif_neg hsucc] at h
    by_cases hden : ∃ out : FusedEndResult,
        FusedEndDenotes S A E s.mem s.snk isObject out
    · rw [dif_pos hden] at h
      rw [← h]
      exact Classical.choose_spec hden
    · rw [dif_neg hden] at h
      cases h

theorem popLast_length_le {α : Type} :
    ∀ l : List α, (popLast l).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp [popLast]
  | cons x xs ih =>
      cases xs with
      | nil => simp [popLast]
      | cons y ys =>
          have ih' : (popLast (y :: ys)).length ≤ (y :: ys).length := ih
          simp only [popLast, List.length_cons]
          exact Nat.succ_le_succ ih'

theorem fusedReleaseTruncate_frames (st : FusedDomState) (start len : Nat) :
    (fusedReleaseTruncate st start len).base.frames = st.base.frames := by
  unfold fusedReleaseTruncate FusedDomState.releaseRangeDom
    FusedDomState.truncateStackDom
  rfl

theorem fusedBuildPre_frames (st : FusedDomState) (inv : Invocation)
    (start : Nat) :
    (fusedBuildPre st inv start).base.frames = st.base.frames := by
  unfold fusedBuildPre
  rfl

theorem fusedListFailNote_frames (st : FusedDomState) (t : Invocation) :
    (fusedListFailNote st t).base.frames =
      (popLastFrame st).base.frames := by
  unfold fusedListFailNote FusedDomState.noteInvDom
  rfl

theorem fusedDictFailNote_frames (st : FusedDomState) (t : Invocation)
    (start : Nat) (outSlots : List (Option ObjId)) :
    (fusedDictFailNote st t start outSlots).base.frames =
      (popLastFrame st).base.frames := by
  unfold fusedDictFailNote fusedSliceReplace FusedDomState.noteInvDom
    FusedDomState.setStackDom FusedDomState.setInvDom
  rfl

def EndOutcomeFramesBound (st : FusedDomState) : FusedEndResult → Prop
  | .ok st' _ => st'.base.frames.length + 1 = st.base.frames.length
  | .error _ st' _ => st'.base.frames.length ≤ st.base.frames.length

theorem FusedPushResult_end_bound {A : AllocOp} {E : Env} {m : Mem}
    {st inputState : FusedDomState} {restLen : Nat}
    {value : Option ObjId}
    (hlenSt : st.base.frames.length = restLen + 1)
    (hinput : inputState.base.frames.length = restLen)
    (r : FusedPushResult)
    (hp : FusedPushDenotes A E m inputState value = r) :
    EndOutcomeFramesBound st (FusedEndResult.ofPush r) := by
  cases r with
  | ok st' m' =>
      simp only [FusedEndResult.ofPush, EndOutcomeFramesBound]
      have hlen := FusedPushDenotes_ok_frames_length hp
      omega
  | error e st' m' =>
      simp only [FusedEndResult.ofPush, EndOutcomeFramesBound]
      have hlen := FusedPushDenotes_error_frames_length hp
      omega

theorem FusedEndDenotes_frames_length {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st : FusedDomState} {isObject : Bool}
    {out : FusedEndResult}
    (h : FusedEndDenotes S A E m st isObject out) :
    EndOutcomeFramesBound st out := by
  induction h with
  | depthBad hf =>
      simp [EndOutcomeFramesBound]
  | frameMismatch rest f hf hne =>
      simp [EndOutcomeFramesBound]
  | oddObject rest f hf hmatch hisObj hfailed hodd =>
      simp only [EndOutcomeFramesBound]
      have hlen := popLast_length_le st.base.frames
      simpa [popLastFrame] using hlen
  | frameFailed rest f hf hmatch hfailed hready =>
      have hpop : (popLastFrame st).base.frames = rest := by
        rw [popLastFrame_of_split hf]
      have hlenSt : st.base.frames.length = rest.length + 1 := by
        rw [hf, List.length_append]
        simp
      have hinput : (fusedReleaseTruncate (popLastFrame st) f.start
          (st.base.refs.stack.length - f.start)).base.frames.length =
          rest.length := by
        rw [fusedReleaseTruncate_frames]
        have := congrArg List.length hpop
        simpa using this
      exact FusedPushResult_end_bound hlenSt hinput _ rfl
  | listOk rest f l t hf hobj hisObj hfailed hden =>
      have hpop : (popLastFrame st).base.frames = rest := by
        rw [popLastFrame_of_split hf]
      have hlenSt : st.base.frames.length = rest.length + 1 := by
        rw [hf, List.length_append]
        simp
      have hinput : (fusedBuildPre (popLastFrame st) t f.start).base.frames.length =
          rest.length := by
        rw [fusedBuildPre_frames]
        have := congrArg List.length hpop
        simpa using this
      exact FusedPushResult_end_bound hlenSt hinput _ rfl
  | listFail rest f t hf hobj hisObj hfailed hden hready =>
      have hpop : (popLastFrame st).base.frames = rest := by
        rw [popLastFrame_of_split hf]
      have hlenSt : st.base.frames.length = rest.length + 1 := by
        rw [hf, List.length_append]
        simp
      have hinput : (fusedReleaseTruncate (fusedListFailNote st t) f.start
          (st.base.refs.stack.length - f.start)).base.frames.length =
          rest.length := by
        rw [fusedReleaseTruncate_frames, fusedListFailNote_frames]
        have := congrArg List.length hpop
        simpa using this
      exact FusedPushResult_end_bound hlenSt hinput _ rfl
  | dictOk rest f d t outSlots hf hobj hisObj hfailed heven hden houtlen =>
      have hpop : (popLastFrame st).base.frames = rest := by
        rw [popLastFrame_of_split hf]
      have hlenSt : st.base.frames.length = rest.length + 1 := by
        rw [hf, List.length_append]
        simp
      have hinput : (fusedBuildPre (popLastFrame st) t f.start).base.frames.length =
          rest.length := by
        rw [fusedBuildPre_frames]
        have := congrArg List.length hpop
        simpa using this
      exact FusedPushResult_end_bound hlenSt hinput _ rfl
  | dictFail rest f t outSlots hf hobj hisObj hfailed heven hden houtlen hready =>
      have hpop : (popLastFrame st).base.frames = rest := by
        rw [popLastFrame_of_split hf]
      have hlenSt : st.base.frames.length = rest.length + 1 := by
        rw [hf, List.length_append]
        simp
      have hinput : (fusedReleaseTruncate (fusedDictFailNote st t f.start
          outSlots) f.start (st.base.refs.stack.length - f.start)).base.frames.length =
          rest.length := by
        rw [fusedReleaseTruncate_frames, fusedDictFailNote_frames]
        have := congrArg List.length hpop
        simpa using this
      exact FusedPushResult_end_bound hlenSt hinput _ rfl

theorem FusedEndDenotes_ok_frames_length {S : Singletons} {A : AllocOp}
    {E : Env} {m : Mem} {st st' : FusedDomState} {isObject : Bool}
    {m' : Mem}
    (h : FusedEndDenotes S A E m st isObject (.ok st' m')) :
    st'.base.frames.length + 1 = st.base.frames.length := by
  have hb := FusedEndDenotes_frames_length h
  simpa [EndOutcomeFramesBound] using hb

theorem sourceEndArrayAdapter_ok_frames_length {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {st' : FusedDomState}
    {m' : Mem}
    (h : sourceEndArrayAdapter S A E s = .ok st' m') :
    st'.base.frames.length + 1 = s.snk.base.frames.length := by
  exact FusedEndDenotes_ok_frames_length (sourceEndAdapter_ok_denotes h)

theorem sourceEndObjectAdapter_ok_frames_length {S : Singletons}
    {A : AllocOp} {E : Env} {s : ParserState} {st' : FusedDomState}
    {m' : Mem}
    (h : sourceEndObjectAdapter S A E s = .ok st' m') :
    st'.base.frames.length + 1 = s.snk.base.frames.length := by
  exact FusedEndDenotes_ok_frames_length (sourceEndAdapter_ok_denotes h)

/-! ## Literal and literal-run frame-length lemmas -/

theorem parseLiteralSource_ok_frames_length {A : AllocOp} {bs : Bytes}
    {start : Nat} {st st' : FusedDomState} {m m' : Mem}
    {refusal ref' : ParserRefusal} {objTrue objFalse objNull : ObjId}
    {cursor : Nat}
    (h : parseLiteralSource A bs start st m refusal objTrue objFalse objNull =
      .ok cursor st' m' ref') :
    st'.base.frames.length = st.base.frames.length := by
  unfold parseLiteralSource at h
  cases hlit : literalAtSource bs start objTrue objFalse objNull with
  | badLiteral off =>
      simp only [hlit] at h
      cases h
  | ok after obj =>
      simp only [hlit] at h
      cases hpush : FusedPushCachedDenotes A m st obj with
      | ok st1 m1 =>
          simp only [hpush] at h
          cases h
          exact FusedPushCachedDenotes_ok_frames_length hpush
      | error e st1 m1 =>
          simp only [hpush] at h
          cases h

theorem parseLiteralAdapter_ok_frames_length (A : AllocOp)
    (objTrue objFalse objNull : ObjId) {s t : ParserState}
    (h : parseLiteralAdapter A objTrue objFalse objNull s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseLiteralAdapter adaptParseMethodOutcome at h
  cases hs : parseLiteralSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull with
  | ok cursor st m refusal =>
      simp only [hs] at h
      cases h
      simpa using parseLiteralSource_ok_frames_length hs
  | refused cursor st m refusal => simp only [hs] at h; cases h
  | noMemory cursor st m refusal => simp only [hs] at h; cases h
  | outOfFuel cursor st m refusal => simp only [hs] at h; cases h

theorem literalRunPush_ok_frames_length {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {obj : ObjId}
    (h : literalRunPush A m st obj = .ok st' m') :
    st'.base.frames.length = st.base.frames.length := by
  unfold literalRunPush at h
  by_cases heq : st.base.refs.stack.length = st.base.stackCap
  · rw [if_pos heq] at h
    cases hr : FusedReserveDenotes A m st
        (st.base.refs.stack.length + 1) with
    | ok es me =>
        simp only [hr] at h
        try dsimp only at h
        cases h
        have hfes := FusedEnsureDenotes_ok_frames hr
        simp [retainPushStackState, hfes]
    | fail mf => simp only [hr] at h; cases h
  · rw [if_neg heq] at h
    try dsimp only at h
    cases h
    simp [retainPushStackState]

theorem parseLiteralRunAux_ok_frames_length {A : AllocOp} {bs : Bytes}
    {objTrue objFalse objNull : ObjId} {orig : Nat} :
    ∀ (fuel i : Nat) (st : FusedDomState) (m : Mem)
      (refusal : ParserRefusal) (cursor : Nat) (st' : FusedDomState)
      (m' : Mem) (ref' : ParserRefusal),
      parseLiteralRunAux A bs objTrue objFalse objNull orig fuel i st m
          refusal = .ok cursor st' m' ref' →
      st'.base.frames.length = st.base.frames.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st m refusal cursor st' m' ref' h
      simp [parseLiteralRunAux] at h
  | succ fuel ih =>
      intro i st m refusal cursor st' m' ref' h
      simp only [parseLiteralRunAux] at h
      try dsimp only at h
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off => simp only [hlit] at h; cases h
      | ok after obj =>
          simp only [hlit] at h
          cases hpush : literalRunPush A m st obj with
          | error e st1 m1 => simp only [hpush] at h; cases h
          | ok st1 m1 =>
              simp only [hpush] at h
              have hlen1 := literalRunPush_ok_frames_length hpush
              cases hnext : literalRunNext bs after with
              | stop cur =>
                  simp only [hnext] at h
                  cases h
                  exact hlen1
              | cont k =>
                  simp only [hnext] at h
                  have hrec := ih k st1 m1 refusal cursor st' m' ref' h
                  exact hrec.trans hlen1

theorem parseLiteralRunSource_ok_frames_length {A : AllocOp}
    {bs : Bytes} {start : Nat} {st st' : FusedDomState}
    {m m' : Mem} {refusal ref' : ParserRefusal}
    {objTrue objFalse objNull : ObjId} {cursor : Nat}
    (h : parseLiteralRunSource A bs start st m refusal
        objTrue objFalse objNull = .ok cursor st' m' ref') :
    st'.base.frames.length = st.base.frames.length := by
  unfold parseLiteralRunSource at h
  exact parseLiteralRunAux_ok_frames_length (bs.size + 1) start st m
    refusal cursor st' m' ref' h

theorem parseLiteralRunAdapter_ok_frames_length (A : AllocOp)
    (objTrue objFalse objNull : ObjId) {s t : ParserState}
    (h : parseLiteralRunAdapter A objTrue objFalse objNull s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseLiteralRunAdapter adaptParseMethodOutcome at h
  cases hs : parseLiteralRunSource A s.doc s.i s.snk s.mem s.refusal
      objTrue objFalse objNull with
  | ok cursor st m refusal =>
      simp only [hs] at h
      cases h
      simpa using parseLiteralRunSource_ok_frames_length hs
  | refused cursor st m refusal => simp only [hs] at h; cases h
  | noMemory cursor st m refusal => simp only [hs] at h; cases h
  | outOfFuel cursor st m refusal => simp only [hs] at h; cases h

theorem parseLiteralRunTotalAdapter_ok_frames_length
    (A : AllocOp) (objTrue objFalse objNull : ObjId)
    {s t : ParserState}
    (h : parseLiteralRunTotalAdapter A objTrue objFalse objNull s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseLiteralRunTotalAdapter at h
  by_cases hf : s.snk.base.frames = []
  · rw [if_pos hf] at h
    exact parseLiteralAdapter_ok_frames_length A objTrue objFalse objNull h
  · rw [if_neg hf] at h
    exact parseLiteralRunAdapter_ok_frames_length A objTrue objFalse objNull h

/-! ## Number source frame-length lemmas -/

theorem parserNumberPushBuiltOutcome_frames_length {S : Singletons}
    {A : AllocOp} {E : Env} {s t : ParserState}
    {built : Except Fail ObjId}
    (h : parserNumberPushBuiltOutcome (sourceNumberEffects S A E) s built =
      .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parserNumberPushBuiltOutcome at h
  simp only [sourceNumberEffects] at h
  cases hp : sinkPushBuiltCall A E s built with
  | mk st res =>
      cases res with
      | ok u =>
          simp only [hp] at h
          cases h
          have hlen := sinkPushBuiltCall_frames_length A E s built
          rw [hp] at hlen
          exact hlen
      | error e =>
          simp only [hp] at h
          cases h

theorem parserNumberFinishConstruction_ok_frames_length {S : Singletons}
    {A : AllocOp} {E : Env} {s0 t0 : ParserState}
    {built : Except Fail (ParserState × ObjId)}
    (h : parserNumberFinishConstruction (sourceNumberEffects S A E) s0 built =
      .ok t0)
    (hbuilt : ∀ p : ParserState × ObjId, built = .ok p →
      p.1.snk.base.frames.length = s0.snk.base.frames.length) :
    t0.snk.base.frames.length = s0.snk.base.frames.length := by
  unfold parserNumberFinishConstruction at h
  cases built with
  | ok p =>
      try dsimp only at h
      have hp := hbuilt p rfl
      have hcall := parserNumberPushBuiltOutcome_frames_length h
      exact hcall.trans hp
  | error f =>
      exact parserNumberPushBuiltOutcome_frames_length h

theorem parseNumberSource_ok_frames_length {S : Singletons}
    {A : AllocOp} {E : Env} {s t : ParserState}
    (h : parseNumberSource (sourceNumberEffects S A E) s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseNumberSource at h
  try dsimp only at h
  cases hkind : (fastNumberAtSource s.doc s.n s.i).kind with
  | integer =>
      simp only [hkind] at h
      try dsimp only at h
      have hres := parserNumberFinishConstruction_ok_frames_length
        (S := S) (A := A) (E := E) h (by
          intro p hp
          have hp' : selectNewSigned S E
              { s with i := (fastNumberAtSource s.doc s.n s.i).end }
              (fastNumberAtSource s.doc s.n s.i).ival = .ok p := by
            simpa [sourceNumberEffects] using hp
          simpa using congrArg List.length (selectNewSigned_ok_frames hp'))
      simpa using hres
  | floating =>
      simp only [hkind] at h
      try dsimp only at h
      have hres := parserNumberFinishConstruction_ok_frames_length
        (S := S) (A := A) (E := E) h (by
          intro p hp
          have hp' : selectNewFloat S E
              { s with i := (fastNumberAtSource s.doc s.n s.i).end }
              (Float.toBits (fastNumberAtSource s.doc s.n s.i).fval) = .ok p := by
            simpa [sourceNumberEffects] using hp
          simpa using congrArg List.length (selectNewFloat_ok_frames hp'))
      simpa using hres
  | none =>
      simp only [hkind] at h
      try dsimp only at h
      cases hgen : parseNumberGeneralSource s.doc s.n s.i with
      | refused reason off =>
          simp only [hgen] at h
          cases h
      | signed stop v =>
          simp only [hgen] at h
          try dsimp only at h
          have hres := parserNumberFinishConstruction_ok_frames_length
            (S := S) (A := A) (E := E) h (by
              intro p hp
              have hp' : selectNewSigned S E { s with i := stop } v = .ok p := by
                simpa [sourceNumberEffects] using hp
              simpa using congrArg List.length (selectNewSigned_ok_frames hp'))
          simpa using hres
      | unsigned stop v =>
          simp only [hgen] at h
          try dsimp only at h
          have hres := parserNumberFinishConstruction_ok_frames_length
            (S := S) (A := A) (E := E) h (by
              intro p hp
              have hp' : selectNewUnsigned S E { s with i := stop } v = .ok p := by
                simpa [sourceNumberEffects] using hp
              simpa using congrArg List.length
                (selectNewUnsigned_ok_frames hp'))
          simpa using hres
      | float stop f =>
          simp only [hgen] at h
          try dsimp only at h
          have hres := parserNumberFinishConstruction_ok_frames_length
            (S := S) (A := A) (E := E) h (by
              intro p hp
              have hp' : selectNewFloat S E { s with i := stop } (Float.toBits f) =
                  .ok p := by
                simpa [sourceNumberEffects] using hp
              simpa using congrArg List.length (selectNewFloat_ok_frames hp'))
          simpa using hres
      | bigint stop lex =>
          simp only [hgen] at h
          try dsimp only at h
          have hres := parserNumberFinishConstruction_ok_frames_length
            (S := S) (A := A) (E := E) h (by
              intro p hp
              have hp' : selectNewBigInt S E { s with i := stop } lex = .ok p := by
                simpa [sourceNumberEffects] using hp
              simpa using congrArg List.length
                (selectNewBigInt_ok_frames hp'))
          simpa using hres
      | floatLexeme stop lex =>
          simp only [hgen] at h
          try dsimp only at h
          have hres := parserNumberFinishConstruction_ok_frames_length
            (S := S) (A := A) (E := E) h (by
              intro p hp
              have hp' : selectNewFloatLexeme S E { s with i := stop } lex = .ok p := by
                simpa [sourceNumberEffects] using hp
              simpa using congrArg List.length
                (selectNewFloatLexeme_ok_frames hp'))
          simpa using hres

/-! ## String source frame-length lemmas -/

theorem parseStringHighSource_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s t : ParserState} {bodyStart close : Nat} {cacheKeys : Bool}
    (h : parseStringHighSource e s bodyStart close cacheKeys = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseStringHighSource at h
  try dsimp only at h
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none => simp only [hdec] at h; cases h
  | some cs =>
      simp only [hdec] at h
      cases hbc : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k => simp only [hbc] at h; cases h
      | none =>
          simp only [hbc] at h
          cases hnew : e.newUnicodeKnown
              ({ s with sawHigh := true } : ParserState)
              (parserBodyBytes { s with sawHigh := true } bodyStart close)
              cs.length (parserMaxCodePoint cs) with
          | error f =>
              simp only [hnew] at h
              cases hpb : e.pushBuilt ({ s with sawHigh := true } : ParserState)
                  (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 => simp only [hpb] at h; cases h
                  | ok u =>
                      simp only [hpb] at h
                      cases h
                      have hlen := hf.pushBuilt_frames hpb
                      simpa using hlen
          | ok p =>
              obtain ⟨s2, obj⟩ := p
              have hlen2 : s2.snk.base.frames.length =
                  s.snk.base.frames.length := by
                have h' := hf.newUnicodeKnown_ok_frames hnew
                simpa using h'
              simp only [hnew] at h
              cases hpb : e.pushBuilt s2 (.ok obj) with
              | mk s3 r3 =>
                  cases r3 with
                  | error f2 => simp only [hpb] at h; cases h
                  | ok u =>
                      simp only [hpb] at h
                      have hlen3 := hf.pushBuilt_frames hpb
                      have hlen3s : s3.snk.base.frames.length =
                          s.snk.base.frames.length := hlen3.trans hlen2
                      by_cases hck : cacheKeys
                      · rw [if_pos hck] at h
                        by_cases hgate : decide (close - bodyStart ≤ keyCacheMaxKey) &&
                            parserCacheUsable s3
                        · rw [if_pos hgate] at h
                          cases h
                          rw [hf.rememberKey_frames s3
                            (parserBodyBytes { s with sawHigh := true }
                              bodyStart close) (close - bodyStart) obj]
                          exact hlen3s
                        · rw [if_neg hgate] at h
                          cases h
                          exact hlen3s
                      · rw [if_neg hck] at h
                        cases h
                        exact hlen3s

theorem stagedFinish_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s t : ParserState} {codes : List Nat} {o maxchar close : Nat}
    (h : stagedFinish e s codes o maxchar close = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold stagedFinish at h
  try dsimp only at h
  cases hnew : e.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      simp only [hnew] at h
      cases hpb : e.pushBuilt s (.error f) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 => simp only [hpb] at h; cases h
          | ok u =>
              simp only [hpb] at h
              cases h
              have hlen := hf.pushBuilt_frames hpb
              simpa using hlen
  | ok p =>
      obtain ⟨s1, obj⟩ := p
      have hlen1 := hf.newUnicodeFromCodes_ok_frames hnew
      simp only [hnew] at h
      cases hpb : e.pushBuilt s1 (.ok obj) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 => simp only [hpb] at h; cases h
          | ok u =>
              simp only [hpb] at h
              cases h
              have hlen2 := hf.pushBuilt_frames hpb
              exact hlen2.trans hlen1

theorem parseStringPlainConstruct_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s t : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (h : parseStringPlainConstruct e s cacheable cacheKeys high close bodyStart
      len body = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseStringPlainConstruct at h
  by_cases hh : high
  · rw [if_pos hh] at h
    cases hsrc : parseStringHighSource e s bodyStart close cacheKeys with
    | ok t0 =>
        simp only [hsrc] at h
        cases h
        have hlen := parseStringHighSource_ok_frames_length hf hsrc
        simpa using hlen
    | error t0 e0 => simp only [hsrc] at h; cases h
    | outOfFuel t0 => simp only [hsrc] at h; cases h
  · rw [if_neg hh] at h
    cases hnew : e.newAscii s body with
    | error f =>
        simp only [hnew] at h
        cases hpb : e.pushBuilt s (.error f) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 => simp only [hpb] at h; cases h
            | ok u =>
                simp only [hpb] at h
                cases h
                have hlen := hf.pushBuilt_frames hpb
                simpa using hlen
    | ok p =>
        obtain ⟨s1, obj⟩ := p
        have hlen1 := hf.newAscii_ok_frames hnew
        simp only [hnew] at h
        cases hpb : e.pushBuilt s1 (.ok obj) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 => simp only [hpb] at h; cases h
            | ok u =>
                simp only [hpb] at h
                have hlen2 := hf.pushBuilt_frames hpb
                have hlen2s : s2.snk.base.frames.length =
                    s.snk.base.frames.length := hlen2.trans hlen1
                by_cases hck : cacheKeys
                · rw [if_pos hck] at h
                  by_cases hcache : cacheable
                  · rw [if_pos hcache] at h
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk] at h
                      cases h
                      rw [hf.cacheStore_frames (e.rememberKey s2 body len obj)
                        body len obj]
                      rw [hf.rememberKey_frames s2 body len obj]
                      exact hlen2s
                    · rw [if_neg hlenk] at h
                      cases h
                      rw [hf.rememberKey_frames s2 body len obj]
                      exact hlen2s
                  · rw [if_neg hcache] at h
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk] at h
                      cases h
                      rw [hf.cacheStore_frames s2 body len obj]
                      exact hlen2s
                    · rw [if_neg hlenk] at h
                      cases h
                      exact hlen2s
                · rw [if_neg hck] at h
                  cases h
                  exact hlen2s

theorem parseStringPlainAfterFind_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s1 t : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (h : parseStringPlainAfterFind e s1 cacheable cacheKeys high close
      bodyStart len body = .ok t) :
    t.snk.base.frames.length = s1.snk.base.frames.length := by
  unfold parseStringPlainAfterFind at h
  try dsimp only at h
  by_cases hgate : cacheKeys && !high && decide (len ≤ keyCacheMaxLen)
  · rw [if_pos hgate] at h
    cases hkl : e.cacheLookup s1 body len with
    | mk found s2 =>
        cases found with
        | none =>
            simp only [hkl] at h
            have hfr := hf.cacheLookup_frames s1 body len
            have hfr' : s2.snk.base.frames.length =
                s1.snk.base.frames.length := by
              simpa [hkl] using hfr
            have hrec := parseStringPlainConstruct_ok_frames_length hf h
            exact hrec.trans hfr'
        | some key =>
            simp only [hkl] at h
            cases hpc : e.pushCached s2 key with
            | mk s3 res =>
                cases res with
                | error f => simp only [hpc] at h; cases h
                | ok u =>
                    simp only [hpc] at h
                    have hfrc := hf.cacheLookup_frames s1 body len
                    have hfrc' : s2.snk.base.frames.length =
                        s1.snk.base.frames.length := by
                      simpa [hkl] using hfrc
                    have hfrp := hf.pushCached_frames hpc
                    have hfrp' : s3.snk.base.frames.length =
                        s2.snk.base.frames.length := hfrp
                    have htot : s3.snk.base.frames.length =
                        s1.snk.base.frames.length := hfrp'.trans hfrc'
                    by_cases hcache : cacheable
                    · rw [if_pos hcache] at h
                      cases h
                      rw [hf.rememberKey_frames s3 body len key]
                      exact htot
                    · rw [if_neg hcache] at h
                      cases h
                      exact htot
  · rw [if_neg hgate] at h
    exact parseStringPlainConstruct_ok_frames_length hf h

theorem parseStringPlainSource_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s0 t : ParserState} {cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (h : parseStringPlainSource e s0 cacheKeys high close bodyStart len body =
      .ok t) :
    t.snk.base.frames.length = s0.snk.base.frames.length := by
  unfold parseStringPlainSource at h
  try dsimp only at h
  by_cases hcache : (if cacheKeys then
      decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0 else false)
  · rw [if_pos hcache] at h
    let fk := FusedFindKeyDenotes s0.snk.base body len
    have hfkfr : fk.2.frames = s0.snk.base.frames := by
      unfold fk
      exact FusedFindKeyDenotes_frames_eq s0.snk.base body len
    let s1 : ParserState := { s0 with snk := { s0.snk with base := fk.2 } }
    have hs1fr : s1.snk.base.frames = s0.snk.base.frames := by
      simp [s1, hfkfr]
    cases hfk : fk.1 with
    | none =>
        have h' : parseStringPlainAfterFind e s1
            (if cacheKeys then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) cacheKeys high close bodyStart len body = .ok t := by
          simpa [fk, s1, hfk] using h
        have hrec := parseStringPlainAfterFind_ok_frames_length hf h'
        rw [hrec, hs1fr]
    | some key =>
        cases hpc : e.pushCached s1 key with
        | mk s2 res =>
            cases res with
            | error f =>
                simp only [fk, s1, hfk, hpc] at h
                try dsimp only at h
                cases h
            | ok u =>
                simp only [fk, s1, hfk, hpc] at h
                try dsimp only at h
                have hfrc := hf.pushCached_frames hpc
                have hs2fr : s2.snk.base.frames.length =
                    s0.snk.base.frames.length := by
                  have h1 : s2.snk.base.frames.length =
                      s1.snk.base.frames.length := hfrc
                  rw [h1, hs1fr]
                cases h
                simpa using hs2fr
  · have hc0 : (if cacheKeys = true then
        decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0 else false) = false := by
      cases hv : (if cacheKeys = true then
          decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0 else false) <;>
        simp_all
    simp [hc0] at h
    exact parseStringPlainAfterFind_ok_frames_length hf h

theorem stagedDecodeAux_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat) (t : ParserState),
      stagedDecodeAux e q bodyStart close fuel s i o maxchar rawHigh codes =
        .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes t h
      simp [stagedDecodeAux] at h
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes t h
      simp only [stagedDecodeAux] at h
      try dsimp only at h
      by_cases hge : i ≥ close
      · rw [if_pos hge] at h
        cases rawHigh with
        | false =>
            simp only [Bool.false_eq_true, if_false] at h
            have hfin := stagedFinish_ok_frames_length hf h
            exact hfin
        | true =>
            simp only [if_true] at h
            cases hbc : ModelFused.bodyNonchar
                ({ s with sawHigh := true } : ParserState).doc
                bodyStart close with
            | some k => simp only [hbc] at h; cases h
            | none =>
                simp only [hbc] at h
                have hfin := stagedFinish_ok_frames_length hf h
                simpa using hfin
      · rw [if_neg hge] at h
        by_cases hlt : parserDocByte s i < 0x20
        · rw [if_pos hlt] at h; cases h
        · rw [if_neg hlt] at h
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · rw [if_pos hbs] at h
            by_cases hlt80 : parserDocByte s i < 0x80
            · rw [if_pos hlt80] at h
              exact ih _ _ _ _ _ _ _ h
            · rw [if_neg hlt80] at h
              cases hu : ModelFused.utf8Step s.doc i close with
              | none => simp only [hu] at h; cases h
              | some p =>
                  obtain ⟨cp, k⟩ := p
                  simp only [hu] at h
                  exact ih _ _ _ _ _ _ _ h
          · rw [if_neg hbs] at h
            repeat (first
              | (cases h)
              | (exact ih _ _ _ _ _ _ _ h)
              | (split at h))

theorem parseEscapedStagedSource_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s t : ParserState} {q bodyStart close : Nat}
    (h : parseEscapedStagedSource e s q bodyStart close = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseEscapedStagedSource at h
  try dsimp only at h
  by_cases hle : close - bodyStart + 1 ≤ 64
  · rw [if_pos hle] at h
    exact stagedDecodeAux_ok_frames_length hf q bodyStart close
      (s.n + 1) s bodyStart 0 0 false [] t h
  · rw [if_neg hle] at h
    cases hcb : codeBufSource e.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len scratch' mem' =>
        simp only [hcb] at h
        let s1 : ParserState :=
          { s with
            mem := mem',
            snk := { s.snk with
              base := { s.snk.base with scratch := scratch' } } }
        have h' : stagedDecodeAux e q bodyStart close (s.n + 1) s1
            bodyStart 0 0 false [] = .ok t := by
          simpa [s1] using h
        have hrec := stagedDecodeAux_ok_frames_length hf q bodyStart close
          (s.n + 1) s1 bodyStart 0 0 false [] t h'
        have hs1 : s1.snk.base.frames.length = s.snk.base.frames.length := by
          simp [s1]
        exact hrec.trans hs1
    | fail mem' => simp only [hcb] at h; cases h
    | alignmentFault => simp only [hcb] at h; cases h
    | overflow => simp only [hcb] at h; cases h

theorem parseStringSource_ok_frames_length {S : Singletons}
    {e : ParserStringEffects S} (hf : ParserStringEffectsFrames e)
    {s t : ParserState} {cacheKeys : Bool}
    (h : parseStringSource e s cacheKeys = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseStringSource at h
  try dsimp only at h
  cases hscan : parserStringScanSource e s s.i with
  | accepted s' =>
      simp only [hscan] at h
      cases h
      have hfr := parserStringScanSource_frames_length hf s s.i
      rw [hscan] at hfr
      exact hfr
  | error s' e' => simp only [hscan] at h; cases h
  | done s0 close special high =>
      simp only [hscan] at h
      have hfr0 := parserStringScanSource_frames_length hf s s.i
      rw [hscan] at hfr0
      have h0 : s0.snk.base.frames.length = s.snk.base.frames.length := hfr0
      by_cases hsp : ¬ special
      · rw [if_pos hsp] at h
        have hrec := parseStringPlainSource_ok_frames_length hf h
        exact hrec.trans h0
      · rw [if_neg hsp] at h
        have hrec := parseEscapedStagedSource_ok_frames_length hf h
        exact hrec.trans h0

/-! ## Operation-frame interface and concrete source instance -/

structure ParserOpsFrames {S : Singletons} (H : ParserInvOps S) : Prop where
  parseString_ok : ∀ {s b t},
    H.ops.parseString s b = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length
  parseNumber_ok : ∀ {s t},
    H.ops.parseNumber s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length
  parseLiteral_ok : ∀ {s t},
    H.ops.parseLiteral s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length
  parseLiteralRun_ok : ∀ {s t},
    H.ops.parseLiteralRun s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length
  newEmptyList_frames : ∀ {s s' built},
    H.ops.newEmptyList s = (s', built) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  newEmptyDict_frames : ∀ {s s' built},
    H.ops.newEmptyDict s = (s', built) →
      s'.snk.base.frames.length = s.snk.base.frames.length
  endArray_ok : ∀ {s st' m'},
    H.ops.endArray s = .ok st' m' →
      st'.base.frames.length + 1 = s.snk.base.frames.length
  endObject_ok : ∀ {s st' m'},
    H.ops.endObject s = .ok st' m' →
      st'.base.frames.length + 1 = s.snk.base.frames.length
  rememberKey_frames : ∀ s bytes len obj,
    (H.rememberKey s bytes len obj).snk.base.frames.length =
      s.snk.base.frames.length

theorem sourceFullOps_frames_hU (S : Singletons) (A : AllocOp) (E : Env)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    ParserOpsFrames (sourceFullInvOps S A E hA hL hU) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s b t h
    have h' : parseStringSource (sourceStringEffects S A E) s b = .ok t := by
      simpa [sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using h
    exact parseStringSource_ok_frames_length (sourceStringEffects_frames S A E) h'
  · intro s t h
    have h' : parseNumberSource (sourceNumberEffects S A E) s = .ok t := by
      simpa [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter] using h
    exact parseNumberSource_ok_frames_length h'
  · intro s t h
    have h' : parseLiteralAdapter A S.true S.false S.none s = .ok t := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    exact parseLiteralAdapter_ok_frames_length A S.true S.false S.none h'
  · intro s t h
    have h' : parseLiteralRunTotalAdapter A S.true S.false S.none s = .ok t := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    exact parseLiteralRunTotalAdapter_ok_frames_length A S.true S.false S.none h'
  · intro s s' built h
    have h' : sourceEmptyListAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hcall := sourceEmptyListAdapter_call E s
    rw [h'] at hcall
    exact congrArg List.length hcall.1.frames_eq
  · intro s s' built h
    have h' : sourceEmptyDictAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hcall := sourceEmptyDictAdapter_call E s
    rw [h'] at hcall
    exact congrArg List.length hcall.1.frames_eq
  · intro s st' m' h
    have h' : sourceEndArrayAdapter S A E s = .ok st' m' := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    exact sourceEndArrayAdapter_ok_frames_length h'
  · intro s st' m' h
    have h' : sourceEndObjectAdapter S A E s = .ok st' m' := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    exact sourceEndObjectAdapter_ok_frames_length h'
  · intro s bytes len obj
    simpa [sourceFullInvOps] using
      congrArg List.length (parserRememberKeyInv_frames_eq A s bytes len obj)

theorem pushBuiltDom_frames_length {S : Singletons} {H : ParserInvOps S}
    (hf : ParserOpsFrames H) {isDict : Bool} {s s' : ParserState}
    {r : Except Fail Unit}
    (h : pushBuiltDom H.ops H.A H.E isDict s = (s', r)) :
    s'.snk.base.frames.length = s.snk.base.frames.length := by
  unfold pushBuiltDom at h
  try dsimp only at h
  cases isDict with
  | false =>
      have hcall : sinkPushBuiltCall H.A H.E
          (H.ops.newEmptyList s).1 (H.ops.newEmptyList s).2 = (s', r) := h
      have hnew := hf.newEmptyList_frames (s := s)
        (s' := (H.ops.newEmptyList s).1)
        (built := (H.ops.newEmptyList s).2) rfl
      have hlen := sinkPushBuiltCall_frames_length H.A H.E
        (H.ops.newEmptyList s).1 (H.ops.newEmptyList s).2
      rw [hcall] at hlen
      exact hlen.trans hnew
  | true =>
      have hcall : sinkPushBuiltCall H.A H.E
          (H.ops.newEmptyDict s).1 (H.ops.newEmptyDict s).2 = (s', r) := h
      have hnew := hf.newEmptyDict_frames (s := s)
        (s' := (H.ops.newEmptyDict s).1)
        (built := (H.ops.newEmptyDict s).2) rfl
      have hlen := sinkPushBuiltCall_frames_length H.A H.E
        (H.ops.newEmptyDict s).1 (H.ops.newEmptyDict s).2
      rw [hcall] at hlen
      exact hlen.trans hnew

def ContainerFramesAt {S : Singletons} (H : ParserInvOps S) (n : Nat) : Prop :=
  ∀ depth : Nat,
    (∀ s t, parseArrayAuxInv H n depth s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length) ∧
    (∀ s t, parseArrayLoopInv H n depth s = .ok t →
      s.snk.base.frames.length = t.snk.base.frames.length + 1) ∧
    (∀ s t, parseObjectAuxInv H n depth s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length) ∧
    (∀ s t, parseObjectLoopInv H n depth s = .ok t →
      s.snk.base.frames.length = t.snk.base.frames.length + 1)

theorem applyEndResult_endArray_ok_frames_length {S : Singletons}
    {H : ParserInvOps S} (hf : ParserOpsFrames H) {s t : ParserState}
    (h : applyEndResult s (H.ops.endArray s) = .ok t) :
    t.snk.base.frames.length + 1 = s.snk.base.frames.length := by
  unfold applyEndResult at h
  cases he : H.ops.endArray s with
  | ok st' m' =>
      simp only [he] at h
      cases h
      have hlen := hf.endArray_ok he
      simpa using hlen
  | error e st' m' =>
      simp only [he] at h
      cases h

theorem applyEndResult_endObject_ok_frames_length {S : Singletons}
    {H : ParserInvOps S} (hf : ParserOpsFrames H) {s t : ParserState}
    (h : applyEndResult s (H.ops.endObject s) = .ok t) :
    t.snk.base.frames.length + 1 = s.snk.base.frames.length := by
  unfold applyEndResult at h
  cases he : H.ops.endObject s with
  | ok st' m' =>
      simp only [he] at h
      cases h
      have hlen := hf.endObject_ok he
      simpa using hlen
  | error e st' m' =>
      simp only [he] at h
      cases h

theorem parseObjectColon_ok_frames_length {s t : ParserState}
    (h : parseObjectColon s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseObjectColon at h
  try dsimp only at h
  by_cases hcolon : s.i < s.n ∧ s.doc[s.i]? = some 0x3A
  · rw [if_pos hcolon] at h
    cases h
    rfl
  · rw [if_neg hcolon] at h
    try dsimp only at h
    by_cases hcolon2 : (parserSkipWs s).i < (parserSkipWs s).n ∧
        (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x3A
    · rw [if_pos hcolon2] at h
      cases h
      simpa using congrArg List.length (parserSkipWs_frames_eq s)
    · rw [if_neg hcolon2] at h
      cases h

theorem parseObjectKeyInv_ok_frames_length {S : Singletons}
    {H : ParserInvOps S} (hf : ParserOpsFrames H) {s t : ParserState}
    (h : parseObjectKeyInv H s = .ok t) :
    t.snk.base.frames.length = s.snk.base.frames.length := by
  unfold parseObjectKeyInv at h
  try dsimp only at h
  by_cases hgate : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · rw [if_pos hgate] at h
    cases hkc : s.doc[s.i + 1]? with
    | none =>
        simp only [hkc] at h
        exact hf.parseString_ok h
    | some kc =>
        simp only [hkc] at h
        by_cases hbyte : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · rw [if_pos hbyte] at h
          try dsimp only at h
          cases hlook : keyCacheLookup s.keyCache [kc] 1 with
          | mk found kc' =>
              cases found with
              | none =>
                  simp only [hlook] at h
                  try dsimp only at h
                  have hfr := hf.parseString_ok h
                  simpa using hfr
              | some key =>
                  simp only [hlook] at h
                  try dsimp only at h
                  cases hpc : sinkPushCachedCall H.A
                      { s with keyCache := kc' } key with
                  | mk s1 res =>
                      cases res with
                      | error e => simp only [hpc] at h; cases h
                      | ok u =>
                          simp only [hpc] at h
                          try dsimp only at h
                          have hpcLen := sinkPushCachedCall_frames_length
                            H.A { s with keyCache := kc' } key
                          rw [hpc] at hpcLen
                          have hs1 : s1.snk.base.frames.length =
                              s.snk.base.frames.length := by
                            simpa using hpcLen
                          by_cases husable : parserCacheUsable s1
                          · rw [if_pos husable] at h
                            cases h
                            simpa using
                              (hf.rememberKey_frames s1 [kc] 1 key).trans hs1
                          · rw [if_neg husable] at h
                            cases h
                            simpa using hs1
        · rw [if_neg hbyte] at h
          exact hf.parseString_ok h
  · rw [if_neg hgate] at h
    exact hf.parseString_ok h

theorem objectSlowTailInv_cont_frames {S : Singletons}
    (H : ParserInvOps S) {s s' : ParserState}
    (h : objectSlowTailInv H s = .cont s') :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold objectSlowTailInv at h
  try dsimp only at h
  by_cases hclose : (parserSkipWs s).i < (parserSkipWs s).n ∧
      (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x7D
  · rw [if_pos hclose] at h
    cases h
  · rw [if_neg hclose] at h
    by_cases hcomma : (parserSkipWs s).i < (parserSkipWs s).n ∧
        (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x2C
    · rw [if_pos hcomma] at h
      try dsimp only at h
      by_cases hnext : (parserSkipWs { parserSkipWs s with
            i := (parserSkipWs s).i + 1 }).i <
            (parserSkipWs { parserSkipWs s with
              i := (parserSkipWs s).i + 1 }).n ∧
          (parserSkipWs { parserSkipWs s with
            i := (parserSkipWs s).i + 1 }).doc[
              (parserSkipWs { parserSkipWs s with
                i := (parserSkipWs s).i + 1 }).i]? = some 0x22
      · rw [if_pos hnext] at h
        cases h
        rw [parserSkipWs_frames_eq]
        simpa using parserSkipWs_frames_eq s
      · rw [if_neg hnext] at h
        cases h
    · rw [if_neg hcomma] at h
      cases h

theorem objectTailChoiceInv_cont_frames {S : Singletons}
    (H : ParserInvOps S) {s s' : ParserState}
    (h : objectTailChoiceInv H s = .cont s') :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold objectTailChoiceInv at h
  try dsimp only at h
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x7D
  · rw [if_pos hclose] at h
    cases h
  · rw [if_neg hclose] at h
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma] at h
      try dsimp only at h
      by_cases hnext : (parserSkipWs { s with i := s.i + 1 }).i <
            (parserSkipWs { s with i := s.i + 1 }).n ∧
          (parserSkipWs { s with i := s.i + 1 }).doc[
            (parserSkipWs { s with i := s.i + 1 }).i]? = some 0x22
      · rw [if_pos hnext] at h
        cases h
        simpa using parserSkipWs_inc_frames_eq s (s.i + 1)
      · rw [if_neg hnext] at h
        cases h
    · rw [if_neg hcomma] at h
      exact objectSlowTailInv_cont_frames H h

theorem arrayTailChoiceInv_finish_ok_frames_length {S : Singletons}
    {H : ParserInvOps S} (hf : ParserOpsFrames H) {s t : ParserState}
    {out : ScanOutcome ParserState}
    (h : arrayTailChoiceInv H s = .finish out)
    (hok : out = ScanOutcome.ok t) :
    t.snk.base.frames.length + 1 = s.snk.base.frames.length := by
  unfold arrayTailChoiceInv at h
  try dsimp only at h
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x5D
  · rw [if_pos hclose] at h
    injection h with hout
    have hap : applyEndResult { s with i := s.i + 1 }
        (H.ops.endArray { s with i := s.i + 1 }) = .ok t := by
      rw [hout]
      exact hok
    have hlen := applyEndResult_endArray_ok_frames_length hf hap
    simpa using hlen
  · rw [if_neg hclose] at h
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma] at h
      cases h
    · rw [if_neg hcomma] at h
      unfold arraySlowTailInv at h
      try dsimp only at h
      by_cases hclose2 : (parserSkipWs s).i < (parserSkipWs s).n ∧
          (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x5D
      · rw [if_pos hclose2] at h
        injection h with hout
        have hap : applyEndResult
            { parserSkipWs s with i := (parserSkipWs s).i + 1 }
            (H.ops.endArray
              { parserSkipWs s with i := (parserSkipWs s).i + 1 }) = .ok t := by
          rw [hout]
          exact hok
        have hlen := applyEndResult_endArray_ok_frames_length hf hap
        have hs : ({ parserSkipWs s with i := (parserSkipWs s).i + 1 } :
            ParserState).snk.base.frames.length = s.snk.base.frames.length := by
          simpa using congrArg List.length (parserSkipWs_frames_eq s)
        rw [hlen, hs]
      · rw [if_neg hclose2] at h
        by_cases hcomma2 : (parserSkipWs s).i < (parserSkipWs s).n ∧
            (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x2C
        · rw [if_pos hcomma2] at h
          cases h
        · rw [if_neg hcomma2] at h
          cases h
          exfalso
          simpa [returnErrorOutcome] using hok

theorem objectTailChoiceInv_finish_ok_frames_length {S : Singletons}
    {H : ParserInvOps S} (hf : ParserOpsFrames H) {s t : ParserState}
    {out : ScanOutcome ParserState}
    (h : objectTailChoiceInv H s = .finish out)
    (hok : out = ScanOutcome.ok t) :
    t.snk.base.frames.length + 1 = s.snk.base.frames.length := by
  unfold objectTailChoiceInv at h
  try dsimp only at h
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x7D
  · rw [if_pos hclose] at h
    injection h with hout
    have hap : applyEndResult { s with i := s.i + 1 }
        (H.ops.endObject { s with i := s.i + 1 }) = .ok t := by
      rw [hout]
      exact hok
    have hlen := applyEndResult_endObject_ok_frames_length hf hap
    simpa using hlen
  · rw [if_neg hclose] at h
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma] at h
      try dsimp only at h
      by_cases hnext : (parserSkipWs { s with i := s.i + 1 }).i <
            (parserSkipWs { s with i := s.i + 1 }).n ∧
          (parserSkipWs { s with i := s.i + 1 }).doc[
            (parserSkipWs { s with i := s.i + 1 }).i]? = some 0x22
      · rw [if_pos hnext] at h
        cases h
      · rw [if_neg hnext] at h
        cases h
        exfalso
        simpa [returnErrorOutcome] using hok
    · rw [if_neg hcomma] at h
      unfold objectSlowTailInv at h
      try dsimp only at h
      by_cases hclose2 : (parserSkipWs s).i < (parserSkipWs s).n ∧
          (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x7D
      · rw [if_pos hclose2] at h
        injection h with hout
        have hap : applyEndResult
            { parserSkipWs s with i := (parserSkipWs s).i + 1 }
            (H.ops.endObject
              { parserSkipWs s with i := (parserSkipWs s).i + 1 }) = .ok t := by
          rw [hout]
          exact hok
        have hlen := applyEndResult_endObject_ok_frames_length hf hap
        have hs : ({ parserSkipWs s with i := (parserSkipWs s).i + 1 } :
            ParserState).snk.base.frames.length = s.snk.base.frames.length := by
          simpa using congrArg List.length (parserSkipWs_frames_eq s)
        rw [hlen, hs]
      · rw [if_neg hclose2] at h
        by_cases hcomma2 : (parserSkipWs s).i < (parserSkipWs s).n ∧
            (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x2C
        · rw [if_pos hcomma2] at h
          try dsimp only at h
          by_cases hnext : (parserSkipWs { parserSkipWs s with
                i := (parserSkipWs s).i + 1 }).i <
                (parserSkipWs { parserSkipWs s with
                  i := (parserSkipWs s).i + 1 }).n ∧
              (parserSkipWs { parserSkipWs s with
                i := (parserSkipWs s).i + 1 }).doc[
                  (parserSkipWs { parserSkipWs s with
                    i := (parserSkipWs s).i + 1 }).i]? = some 0x22
          · rw [if_pos hnext] at h
            cases h
          · rw [if_neg hnext] at h
            cases h
            exfalso
            simpa [returnErrorOutcome] using hok
        · rw [if_neg hcomma2] at h
          cases h
          exfalso
          simpa [returnErrorOutcome] using hok

theorem arraySlowTailInv_cont_frames {S : Singletons}
    (H : ParserInvOps S) {s s' : ParserState}
    (h : arraySlowTailInv H s = .cont s') :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold arraySlowTailInv at h
  try dsimp only at h
  by_cases hclose : (parserSkipWs s).i < (parserSkipWs s).n ∧
      (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x5D
  · rw [if_pos hclose] at h
    cases h
  · rw [if_neg hclose] at h
    by_cases hcomma : (parserSkipWs s).i < (parserSkipWs s).n ∧
        (parserSkipWs s).doc[(parserSkipWs s).i]? = some 0x2C
    · rw [if_pos hcomma] at h
      cases h
      rw [parserSkipWs_inc_frames_eq]
      exact parserSkipWs_frames_eq s
    · rw [if_neg hcomma] at h
      cases h

theorem arrayTailChoiceInv_cont_frames {S : Singletons}
    (H : ParserInvOps S) {s s' : ParserState}
    (h : arrayTailChoiceInv H s = .cont s') :
    s'.snk.base.frames = s.snk.base.frames := by
  unfold arrayTailChoiceInv at h
  try dsimp only at h
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x5D
  · rw [if_pos hclose] at h
    cases h
  · rw [if_neg hclose] at h
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma] at h
      cases h
      rw [parserSkipWs_inc_frames_eq]
    · rw [if_neg hcomma] at h
      exact arraySlowTailInv_cont_frames H h

theorem arrayAfterValueInv_ok_frames_length_of_nested {S : Singletons}
    (H : ParserInvOps S) (hf : ParserOpsFrames H)
    {fuel depth : Nat} {s s' : ParserState} {lead : UInt8}
    (hobj : ∀ s t, parseObjectAuxInv H fuel (depth + 1) s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length)
    (harr : ∀ s t, parseArrayAuxInv H fuel (depth + 1) s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length)
    (h : arrayAfterValueInv H fuel depth s lead = .ok s') :
    s'.snk.base.frames.length = s.snk.base.frames.length := by
  unfold arrayAfterValueInv at h
  try dsimp only at h
  by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
  · rw [if_pos hlit] at h
    exact hf.parseLiteralRun_ok h
  · rw [if_neg hlit] at h
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash] at h
      exact hf.parseNumber_ok h
    · rw [if_neg hdash] at h
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig] at h
        exact hf.parseNumber_ok h
      · rw [if_neg hdig] at h
        by_cases hquote : lead = 0x22
        · rw [if_pos hquote] at h
          exact hf.parseString_ok h
        · rw [if_neg hquote] at h
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace] at h
            by_cases hdepth : depth + 1 ≥ sinkMaxDepth
            · rw [if_pos hdepth] at h; cases h
            · rw [if_neg hdepth] at h
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty] at h
                unfold failCallOutcome at h
                cases hpb : pushBuiltDom H.ops H.A H.E true
                    { s with i := s.i + 2 } with
                | mk sp r =>
                    cases r with
                    | ok u =>
                        simp only [hpb] at h; cases h
                        have hlen := pushBuiltDom_frames_length hf hpb
                        simpa using hlen
                    | error e => simp only [hpb] at h; cases h
              · rw [if_neg hempty] at h
                exact hobj s s' h
          · rw [if_neg hbrace] at h
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack] at h
              by_cases hdepth : depth + 1 ≥ sinkMaxDepth
              · rw [if_pos hdepth] at h; cases h
              · rw [if_neg hdepth] at h
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty] at h
                  unfold failCallOutcome at h
                  cases hpb : pushBuiltDom H.ops H.A H.E false
                      { s with i := s.i + 2 } with
                  | mk sp r =>
                      cases r with
                      | ok u =>
                          simp only [hpb] at h; cases h
                          have hlen := pushBuiltDom_frames_length hf hpb
                          simpa using hlen
                      | error e => simp only [hpb] at h; cases h
                · rw [if_neg hempty] at h
                  exact harr s s' h
            · rw [if_neg hbrack] at h; cases h

def objectValueDispatchInv {S : Singletons} (H : ParserInvOps S)
    (fuel depth : Nat) (s : ParserState) (lead : UInt8) :
    ScanOutcome ParserState :=
  if lead = 0x22 then H.ops.parseString s false
  else if lead = 0x2D then H.ops.parseNumber s
  else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
  else if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then H.ops.parseLiteral s
  else if lead = 0x7B then
    if depth + 1 ≥ sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E true { s with i := s.i + 2 })
    else parseObjectAuxInv H fuel (depth + 1) s
  else if lead = 0x5B then
    if depth + 1 ≥ sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D then
      failCallOutcome (pushBuiltDom H.ops H.A H.E false { s with i := s.i + 2 })
    else parseArrayAuxInv H fuel (depth + 1) s
  else
    returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte s.i)

theorem objectValueDispatchInv_ok_frames_length_of_nested {S : Singletons}
    (H : ParserInvOps S) (hf : ParserOpsFrames H)
    {fuel depth : Nat} {s s' : ParserState} {lead : UInt8}
    (hobj : ∀ s t, parseObjectAuxInv H fuel (depth + 1) s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length)
    (harr : ∀ s t, parseArrayAuxInv H fuel (depth + 1) s = .ok t →
      t.snk.base.frames.length = s.snk.base.frames.length)
    (h : objectValueDispatchInv H fuel depth s lead = .ok s') :
    s'.snk.base.frames.length = s.snk.base.frames.length := by
  unfold objectValueDispatchInv at h
  try dsimp only at h
  by_cases hquote : lead = 0x22
  · rw [if_pos hquote] at h
    exact hf.parseString_ok h
  · rw [if_neg hquote] at h
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash] at h
      exact hf.parseNumber_ok h
    · rw [if_neg hdash] at h
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig] at h
        exact hf.parseNumber_ok h
      · rw [if_neg hdig] at h
        by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
        · rw [if_pos hlit] at h
          exact hf.parseLiteral_ok h
        · rw [if_neg hlit] at h
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace] at h
            by_cases hdepth : depth + 1 ≥ sinkMaxDepth
            · rw [if_pos hdepth] at h; cases h
            · rw [if_neg hdepth] at h
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty] at h
                unfold failCallOutcome at h
                cases hpb : pushBuiltDom H.ops H.A H.E true
                    { s with i := s.i + 2 } with
                | mk sp r =>
                    cases r with
                    | ok u =>
                        simp only [hpb] at h; cases h
                        have hlen := pushBuiltDom_frames_length hf hpb
                        simpa using hlen
                    | error e => simp only [hpb] at h; cases h
              · rw [if_neg hempty] at h
                exact hobj s s' h
          · rw [if_neg hbrace] at h
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack] at h
              by_cases hdepth : depth + 1 ≥ sinkMaxDepth
              · rw [if_pos hdepth] at h; cases h
              · rw [if_neg hdepth] at h
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty] at h
                  unfold failCallOutcome at h
                  cases hpb : pushBuiltDom H.ops H.A H.E false
                      { s with i := s.i + 2 } with
                  | mk sp r =>
                      cases r with
                      | ok u =>
                          simp only [hpb] at h; cases h
                          have hlen := pushBuiltDom_frames_length hf hpb
                          simpa using hlen
                      | error e => simp only [hpb] at h; cases h
                · rw [if_neg hempty] at h
                  exact harr s s' h
            · rw [if_neg hbrack] at h; cases h

theorem containerFrames_at {S : Singletons} (H : ParserInvOps S)
    (hf : ParserOpsFrames H) : ∀ n, ContainerFramesAt H n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro depth
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s t h
        cases n with
        | zero => simp [parseArrayAuxInv] at h
        | succ f =>
            simp only [parseArrayAuxInv] at h
            try dsimp only at h
            by_cases hempty : (openState s).i < (openState s).n ∧
                (openState s).doc[(openState s).i]? = some 0x5D
            · rw [if_pos hempty] at h
              unfold failCallOutcome at h
              cases hpb : pushBuiltDom H.ops H.A H.E false
                  { openState s with i := (openState s).i + 1 } with
              | mk sp r =>
                  cases r with
                  | ok u =>
                      simp only [hpb] at h
                      cases h
                      have hlen := pushBuiltDom_frames_length hf hpb
                      have hst : ({ openState s with
                          i := (openState s).i + 1 } : ParserState).snk.base.frames.length =
                          s.snk.base.frames.length := by
                        simpa [openState] using
                          congrArg List.length
                            (parserSkipWs_frames_eq { s with i := s.i + 1 })
                      exact hlen.trans hst
                  | error e => simp only [hpb] at h; cases h
            · rw [if_neg hempty] at h
              unfold tryFailCall at h
              cases hbegin : sinkBeginCall false (openState s) with
              | mk s2 res =>
                  cases res with
                  | error e => simp only [hbegin] at h; cases h
                  | ok u =>
                      simp only [hbegin] at h
                      have hlenBegin := sinkBeginCall_ok_frames_length hbegin
                      have hopen : (openState s).snk.base.frames.length =
                          s.snk.base.frames.length := by
                        simpa [openState] using
                          congrArg List.length
                            (parserSkipWs_frames_eq { s with i := s.i + 1 })
                      have hloop := (ih f (Nat.lt_succ_self f)) depth |>.2.1
                        s2 t h
                      have hsum : s2.snk.base.frames.length =
                          s.snk.base.frames.length + 1 := by
                        rw [hlenBegin, hopen]
                      omega
      · intro s t h
        cases n with
        | zero => simp [parseArrayLoopInv] at h
        | succ f =>
            simp only [parseArrayLoopInv] at h
            try dsimp only at h
            by_cases hge : s.i ≥ s.n
            · rw [if_pos hge] at h
              cases h
            · rw [if_neg hge] at h
              cases hb : s.doc[s.i]? with
              | none => simp only [hb] at h; cases h
              | some lead =>
                  simp only [hb] at h
                  try dsimp only at h
                  change (match arrayAfterValueInv H f depth s lead with
                    | .ok s1 =>
                        match arrayTailChoiceInv H s1 with
                        | .cont s2 => parseArrayLoopInv H f depth s2
                        | .finish out => out
                    | .error s1 e => .error s1 e
                    | .outOfFuel s1 => .outOfFuel s1) = .ok t at h
                  cases hafter : arrayAfterValueInv H f depth s lead with
                  | error s1 e => simp only [hafter] at h; cases h
                  | outOfFuel s1 => simp only [hafter] at h; cases h
                  | ok s1 =>
                      simp only [hafter] at h
                      have hcf := ih f (Nat.lt_succ_self f) (depth + 1)
                      have hvalLen := arrayAfterValueInv_ok_frames_length_of_nested
                        H hf (hcf.2.2.1) hcf.1 hafter
                      cases htail : arrayTailChoiceInv H s1 with
                      | finish out =>
                          simp only [htail] at h
                          have htailLen := arrayTailChoiceInv_finish_ok_frames_length
                            hf htail h
                          rw [← hvalLen]
                          exact htailLen.symm
                      | cont s2 =>
                          simp only [htail] at h
                          have hrec := (ih f (Nat.lt_succ_self f)) depth |>.2.1
                            s2 t h
                          have htailLen := congrArg List.length
                            (arrayTailChoiceInv_cont_frames H htail)
                          rw [← hvalLen, ← htailLen]
                          exact hrec
      · intro s t h
        cases n with
        | zero => simp [parseObjectAuxInv] at h
        | succ f =>
            simp only [parseObjectAuxInv] at h
            try dsimp only at h
            by_cases hge : (openState s).i ≥ (openState s).n
            · rw [if_pos hge] at h; cases h
            · rw [if_neg hge] at h
              by_cases hempty : (openState s).doc[(openState s).i]? = some 0x7D
              · rw [if_pos hempty] at h
                unfold failCallOutcome at h
                cases hpb : pushBuiltDom H.ops H.A H.E true
                    { openState s with i := (openState s).i + 1 } with
                | mk sp r =>
                    cases r with
                    | ok u =>
                        simp only [hpb] at h; cases h
                        have hlen := pushBuiltDom_frames_length hf hpb
                        have hst : ({ openState s with
                            i := (openState s).i + 1 } : ParserState).snk.base.frames.length =
                            s.snk.base.frames.length := by
                          simpa [openState] using
                            congrArg List.length
                              (parserSkipWs_frames_eq { s with i := s.i + 1 })
                        exact hlen.trans hst
                    | error e => simp only [hpb] at h; cases h
              · rw [if_neg hempty] at h
                by_cases hquote : (openState s).doc[(openState s).i]? = some 0x22
                · rw [if_pos hquote] at h
                  try dsimp only at h
                  unfold tryFailCall at h
                  cases hbegin : sinkBeginCall true (openState s) with
                  | mk s2 res =>
                      cases res with
                      | error e => simp only [hbegin] at h; cases h
                      | ok u =>
                          simp only [hbegin] at h
                          have hlenBegin := sinkBeginCall_ok_frames_length hbegin
                          have hopen : (openState s).snk.base.frames.length =
                              s.snk.base.frames.length := by
                            simpa [openState] using
                              congrArg List.length
                                (parserSkipWs_frames_eq { s with i := s.i + 1 })
                          have hloop := (ih f (Nat.lt_succ_self f)) depth
                            |>.2.2.2 s2 t h
                          have hsum : s2.snk.base.frames.length =
                              s.snk.base.frames.length + 1 := by
                            rw [hlenBegin, hopen]
                          omega
                · rw [if_neg hquote] at h; cases h
      · intro s t h
        cases n with
        | zero => simp [parseObjectLoopInv] at h
        | succ f =>
            simp only [parseObjectLoopInv] at h
            try dsimp only at h
            cases hkey : parseObjectKeyInv H s with
            | error s1 e => simp only [hkey] at h; cases h
            | outOfFuel s1 => simp only [hkey] at h; cases h
            | ok s_key =>
                simp only [hkey] at h
                try dsimp only at h
                have hkeyLen := parseObjectKeyInv_ok_frames_length hf hkey
                cases hcolon : parseObjectColon s_key with
                | error s1 e => simp only [hcolon] at h; cases h
                | outOfFuel s1 => simp only [hcolon] at h; cases h
                | ok s_colon =>
                    simp only [hcolon] at h
                    try dsimp only at h
                    have hcolonLen := parseObjectColon_ok_frames_length hcolon
                    have hwsLen : (parserSkipWs s_colon).snk.base.frames.length =
                        s_colon.snk.base.frames.length :=
                      congrArg List.length (parserSkipWs_frames_eq s_colon)
                    by_cases hge : (parserSkipWs s_colon).i ≥
                        (parserSkipWs s_colon).n
                    · rw [if_pos hge] at h; cases h
                    · rw [if_neg hge] at h
                      cases hb : (parserSkipWs s_colon).doc[
                          (parserSkipWs s_colon).i]? with
                      | none => simp only [hb] at h; cases h
                      | some lead =>
                          simp only [hb] at h
                          try dsimp only at h
                          change (match objectValueDispatchInv H f depth
                              (parserSkipWs s_colon) lead with
                            | .ok s1 =>
                                match objectTailChoiceInv H s1 with
                                | .cont s2 => parseObjectLoopInv H f depth s2
                                | .finish out => out
                            | .error s1 e => .error s1 e
                            | .outOfFuel s1 => .outOfFuel s1) = .ok t at h
                          cases hafter : objectValueDispatchInv H f depth
                              (parserSkipWs s_colon) lead with
                          | error s1 e => simp only [hafter] at h; cases h
                          | outOfFuel s1 => simp only [hafter] at h; cases h
                          | ok s1 =>
                              simp only [hafter] at h
                              have hcf := ih f (Nat.lt_succ_self f) (depth + 1)
                              have hvalLen :=
                                objectValueDispatchInv_ok_frames_length_of_nested
                                  H hf hcf.2.2.1 hcf.1 hafter
                              cases htail : objectTailChoiceInv H s1 with
                              | finish out =>
                                  simp only [htail] at h
                                  have htailLen :=
                                    objectTailChoiceInv_finish_ok_frames_length
                                      hf htail h
                                  have h1 : t.snk.base.frames.length + 1 =
                                      (parserSkipWs s_colon).snk.base.frames.length :=
                                    htailLen.trans hvalLen
                                  have h2 : t.snk.base.frames.length + 1 =
                                      s.snk.base.frames.length :=
                                    h1.trans (hwsLen.trans (hcolonLen.trans hkeyLen))
                                  exact h2.symm
                              | cont s2 =>
                                  simp only [htail] at h
                                  have hrec := (ih f (Nat.lt_succ_self f)) depth
                                    |>.2.2.2 s2 t h
                                  have htailLen := congrArg List.length
                                    (objectTailChoiceInv_cont_frames H htail)
                                  rw [← hkeyLen, ← hcolonLen, ← hwsLen,
                                    ← hvalLen, ← htailLen]
                                  exact hrec

theorem arrayAfterValueInv_ok_frames_length {S : Singletons}
    (H : ParserInvOps S) (hf : ParserOpsFrames H)
    {fuel depth : Nat} {s s' : ParserState} {lead : UInt8}
    (h : arrayAfterValueInv H fuel depth s lead = .ok s') :
    s'.snk.base.frames.length = s.snk.base.frames.length := by
  unfold arrayAfterValueInv at h
  try dsimp only at h
  by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
  · rw [if_pos hlit] at h
    exact hf.parseLiteralRun_ok h
  · rw [if_neg hlit] at h
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash] at h
      exact hf.parseNumber_ok h
    · rw [if_neg hdash] at h
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig] at h
        exact hf.parseNumber_ok h
      · rw [if_neg hdig] at h
        by_cases hquote : lead = 0x22
        · rw [if_pos hquote] at h
          exact hf.parseString_ok h
        · rw [if_neg hquote] at h
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace] at h
            by_cases hdepth : depth + 1 ≥ sinkMaxDepth
            · rw [if_pos hdepth] at h
              cases h
            · rw [if_neg hdepth] at h
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty] at h
                unfold failCallOutcome at h
                cases hpb : pushBuiltDom H.ops H.A H.E true
                    { s with i := s.i + 2 } with
                | mk sp r =>
                    cases r with
                    | ok u =>
                        simp only [hpb] at h
                        cases h
                        have hlen := pushBuiltDom_frames_length hf hpb
                        simpa using hlen
                    | error e => simp only [hpb] at h; cases h
              · rw [if_neg hempty] at h
                have hcf := (containerFrames_at H hf fuel) (depth + 1)
                exact hcf.2.2.1 s s' h
          · rw [if_neg hbrace] at h
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack] at h
              by_cases hdepth : depth + 1 ≥ sinkMaxDepth
              · rw [if_pos hdepth] at h; cases h
              · rw [if_neg hdepth] at h
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty] at h
                  unfold failCallOutcome at h
                  cases hpb : pushBuiltDom H.ops H.A H.E false
                      { s with i := s.i + 2 } with
                  | mk sp r =>
                      cases r with
                      | ok u =>
                          simp only [hpb] at h; cases h
                          have hlen := pushBuiltDom_frames_length hf hpb
                          simpa using hlen
                      | error e => simp only [hpb] at h; cases h
                · rw [if_neg hempty] at h
                  have hcf := (containerFrames_at H hf fuel) (depth + 1)
                  exact hcf.1 s s' h
            · rw [if_neg hbrack] at h
              cases h

/-! ## C18 selector and end-adapter existence helpers -/

theorem selectNewUnsigned_ok_exists {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat}
    (h : selectNewUnsigned S E s v = .ok (s', o)) :
    ParserNewUnsignedOk S E s s' o v := by
  unfold selectNewUnsigned at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewUnsignedOk S E s p.1 p.2 v
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewFloat_ok_exists {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (h : selectNewFloat S E s bits = .ok (s', o)) :
    ParserNewFloatOk S E s s' o bits := by
  unfold selectNewFloat at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewFloatOk S E s p.1 p.2 bits
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewBigInt_ok_exists {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : selectNewBigInt S E s bytes = .ok (s', o)) :
    ParserNewBigIntOk S E s s' bytes o := by
  unfold selectNewBigInt at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewBigIntOk S E s p.1 bytes p.2
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem selectNewFloatLexeme_ok_exists {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (h : selectNewFloatLexeme S E s bytes = .ok (s', o)) :
    ParserNewFloatLexemeOk S E s s' bytes o := by
  unfold selectNewFloatLexeme at h
  by_cases hex : ∃ p : ParserState × ObjId,
      ParserNewFloatLexemeOk S E s p.1 bytes p.2
  · rw [dif_pos hex] at h
    try dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    simp at h

theorem sourceEmptyListAdapter_ok_exists (E : Env) (s : ParserState)
    (h : ∃ p : ParserState × ObjId, NewEmptyListCall E s p.1 (.ok p.2)) :
    ∃ p : ParserState × ObjId,
      sourceEmptyListAdapter E s = (p.1, .ok p.2) ∧
      NewEmptyListCall E s p.1 (.ok p.2) := by
  unfold sourceEmptyListAdapter
  rw [dif_pos h]
  exact ⟨Classical.choose h, rfl, Classical.choose_spec h⟩

theorem sourceEmptyDictAdapter_ok_exists (E : Env) (s : ParserState)
    (h : ∃ p : ParserState × ObjId, NewEmptyDictCall E s p.1 (.ok p.2)) :
    ∃ p : ParserState × ObjId,
      sourceEmptyDictAdapter E s = (p.1, .ok p.2) ∧
      NewEmptyDictCall E s p.1 (.ok p.2) := by
  unfold sourceEmptyDictAdapter
  rw [dif_pos h]
  exact ⟨Classical.choose h, rfl, Classical.choose_spec h⟩

theorem sourceEndArrayAdapter_denotes {S : Singletons} {A : AllocOp}
    {E : Env} {s : ParserState}
    (hden : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk false out) :
    FusedEndDenotes S A E s.mem s.snk false
      (sourceEndArrayAdapter S A E s) := by
  simpa [sourceEndArrayAdapter] using sourceEndAdapter_denotes false s hden

theorem sourceEndObjectAdapter_denotes {S : Singletons} {A : AllocOp}
    {E : Env} {s : ParserState}
    (hden : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk true out) :
    FusedEndDenotes S A E s.mem s.snk true
      (sourceEndObjectAdapter S A E s) := by
  simpa [sourceEndObjectAdapter] using sourceEndAdapter_denotes true s hden

theorem sourceEndAdapter_ok_success {S : Singletons} {A : AllocOp}
    {E : Env} {isObject : Bool} {s : ParserState}
    (hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out) :
    FusedEndDenotes S A E s.mem s.snk isObject
        (sourceEndAdapter S A E isObject s) ∧
      FusedEndSuccessResult (sourceEndAdapter S A E isObject s) :=
  sourceEndAdapter_success_priority isObject s hsucc

/-! ## ParserValueDenotes composition helpers -/

theorem ParserValueDenotes.array_nil {S : Singletons} {m : Mem}
    {st : FusedDomState} {o : ObjId}
    (hcell : CellIs st.base.refs.inv o (.list [])) :
    ParserValueDenotes S m st (some o) (.array []) :=
  ParserValueDenotes.array o [] [] hcell ParserValuesDenote.nil

theorem ParserValueDenotes.array_single {S : Singletons} {m : Mem}
    {st : FusedDomState} {o id : ObjId} {v : LeanLLVM.JSON.Value}
    (hcell : CellIs st.base.refs.inv o (.list [id]))
    (hv : ParserValueDenotes S m st (some id) v) :
    ParserValueDenotes S m st (some o) (.array [v]) :=
  ParserValueDenotes.array o [id] [v] hcell
    (ParserValuesDenote.cons hv ParserValuesDenote.nil)

theorem ParserValueDenotes.array_pair {S : Singletons} {m : Mem}
    {st : FusedDomState} {o id1 id2 : ObjId}
    {v1 v2 : LeanLLVM.JSON.Value}
    (hcell : CellIs st.base.refs.inv o (.list [id1, id2]))
    (hv1 : ParserValueDenotes S m st (some id1) v1)
    (hv2 : ParserValueDenotes S m st (some id2) v2) :
    ParserValueDenotes S m st (some o) (.array [v1, v2]) :=
  ParserValueDenotes.array o [id1, id2] [v1, v2] hcell
    (ParserValuesDenote.cons hv1
      (ParserValuesDenote.cons hv2 ParserValuesDenote.nil))

theorem ParserValueDenotes.object_nil {S : Singletons} {m : Mem}
    {st : FusedDomState} {o : ObjId}
    (hcell : CellIs st.base.refs.inv o (.dict [])) :
    ParserValueDenotes S m st (some o) (.object []) :=
  ParserValueDenotes.object o [] [] hcell ParserObjectEntriesDenote.nil

theorem ParserValueDenotes.object_single {S : Singletons} {m : Mem}
    {st : FusedDomState} {o k v : ObjId} {key : List Nat}
    {val : LeanLLVM.JSON.Value}
    (hcell : CellIs st.base.refs.inv o (.dict [(k, v)]))
    (hk : ∃ kps : PyStr, CellIs st.base.refs.inv k (.str kps) ∧
      kps.codePoints = key)
    (hv : ParserValueDenotes S m st (some v) val) :
    ParserValueDenotes S m st (some o) (.object [(key, val)]) :=
  ParserValueDenotes.object o [(k, v)] [(key, val)] hcell
    (ParserObjectEntriesDenote.cons hk hv ParserObjectEntriesDenote.nil)

end Zjson.ParserProof.FusedRefinement
