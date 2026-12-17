/-
Contracts for the fused parser's refusal writers, whitespace scan, and
sink/DOM call composition.

Each theorem below either exposes the exact source transition or connects a
parser-state sink call to the existing `Zjson.MemoryBridge` denotation and
contract (`Fused_begin_contract`, `end`/`Fused_end_contract`,
`Fused_pushBuilt_contract`, `Fused_pushCached_contract`,
`Fused_rememberKey_contract`, `newEmptyList_denotation_multiSafe`,
`newEmptyDict_denotation_multiSafe`, and `Fused_cacheUsable_contract`).
-/
import Zjson.ParserProof.FusedRefinement.ParserPrereqDefs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## `Parser.fail` and `Parser.failDepth` -/

theorem parserFailSource_contract (s : ParserState) (reason offset : Nat) :
    let out := parserFailSource s reason offset
    out.1 = { s with refusal :=
      { reason := reason, offset := offset, depth := false } } ∧
    out.2 = ScanError.refused ∧
    out.1.doc = s.doc ∧ out.1.n = s.n ∧ out.1.i = s.i ∧
    out.1.snk = s.snk ∧ out.1.mem = s.mem ∧ out.1.sawHigh = s.sawHigh ∧
    out.1.cacheOn = s.cacheOn ∧ out.1.keyCache = s.keyCache := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parserFailSource_outcome (s : ParserState) (reason offset : Nat) :
    returnErrorOutcome (parserFailSource s reason offset) =
      .error { s with refusal :=
          { reason := reason, offset := offset, depth := false } }
        ScanError.refused := rfl

theorem parserFailDepthSource_contract (s : ParserState) (offset : Nat) :
    let out := parserFailDepthSource s offset
    out.1 = { s with refusal :=
      { reason := sinkReasonDepthExceeded, offset := offset, depth := true } } ∧
    out.2 = ScanError.refused ∧
    out.1.doc = s.doc ∧ out.1.n = s.n ∧ out.1.i = s.i ∧
    out.1.snk = s.snk ∧ out.1.mem = s.mem ∧ out.1.sawHigh = s.sawHigh ∧
    out.1.cacheOn = s.cacheOn ∧ out.1.keyCache = s.keyCache := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parserFailDepthSource_outcome (s : ParserState) (offset : Nat) :
    returnErrorOutcome (parserFailDepthSource s offset) =
      .error { s with refusal :=
          { reason := sinkReasonDepthExceeded, offset := offset, depth := true } }
        ScanError.refused := rfl

/-! ## `Parser.skipWs` -/

theorem parserSkipWs_contract (s : ParserState) :
    let s' := parserSkipWs s
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.snk = s.snk ∧ s'.mem = s.mem ∧
    s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    s.i ≤ s'.i ∧
    (s.n ≤ s.i → s' = s) := by
  refine ⟨parserSkipWs_frame s |>.1, parserSkipWs_frame s |>.2.1,
    parserSkipWs_frame s |>.2.2.1, parserSkipWs_frame s |>.2.2.2.1,
    parserSkipWs_frame s |>.2.2.2.2.1, parserSkipWs_frame s |>.2.2.2.2.2.1,
    parserSkipWs_frame s |>.2.2.2.2.2.2.1,
    parserSkipWs_frame s |>.2.2.2.2.2.2.2,
    parserSkipWs_i_ge s, ?_⟩
  intro hge
  unfold parserSkipWs
  rw [if_neg (by omega)]

theorem parserSkipWs_contract_shape {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    let s' := parserSkipWs s
    s.i ≤ s'.i ∧ s'.i ≤ s.n ∧ s'.doc = s.doc ∧ s'.n = s.n ∧
    s'.refusal = s.refusal := by
  exact ⟨parserSkipWs_i_ge s, parserSkipWs_i_le_n hshape hi,
    (parserSkipWs_frame s).1, (parserSkipWs_frame s).2.1,
    (parserSkipWs_frame s).2.2.2.2.2.1⟩

theorem parserSkipWs_noop_of_not_lt {s : ParserState} (h : ¬ s.i < s.n) :
    parserSkipWs s = s := by
  unfold parserSkipWs
  rw [if_neg h]

/-! ## `dom.newEmptyList` / `dom.newEmptyDict` composition -/

theorem NewEmptyListCall.facts {S : Singletons} {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyListCall E s s' built)
    (hs : Invocation.MultiSafe S s.snk.base.refs.inv) :
    Invocation.MultiSafe S s'.snk.base.refs.inv ∧
      (∀ o, built = .ok o →
        CellIs s'.snk.base.refs.inv o (.list []) ∧
        s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
      (∀ e, built = .error e →
        e = .pyError ∧
        ∃ err, err = ⟨.memory, "PyList_New", none, none⟩ ∧
          s'.snk.base.refs.inv = s.snk.base.refs.inv.raise err) := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      have hm := newEmptyList_denotation_multiSafe hs hden
      refine ⟨hm.1, ?_, ?_⟩
      · intro o' ho
        injection ho with hEq
        subst o'
        rcases hm.2 with hok | hfail
        · rcases hok with ⟨o2, hr, hcell, hown⟩
          injection hr with hEq2
          subst o2
          exact ⟨hcell, hown⟩
        · exact absurd hfail.1 (by simp)
      · intro e he
        cases he
  | error e =>
      rcases hden with ⟨he, hd⟩
      have hm := newEmptyList_denotation_multiSafe hs hd
      refine ⟨hm.1, ?_, ?_⟩
      · intro o ho
        cases ho
      · intro e' he'
        injection he' with hEq
        subst e'
        rcases hm.2 with hok | hfail
        · rcases hok with ⟨o2, hr, _⟩
          cases hr
        · rcases hfail with ⟨hr, err, herr, ht⟩
          exact ⟨he, err, herr, ht⟩

theorem NewEmptyDictCall.facts {S : Singletons} {E : Env}
    {s s' : ParserState} {built : Except Fail ObjId}
    (h : NewEmptyDictCall E s s' built)
    (hs : Invocation.MultiSafe S s.snk.base.refs.inv) :
    Invocation.MultiSafe S s'.snk.base.refs.inv ∧
      (∀ o, built = .ok o →
        CellIs s'.snk.base.refs.inv o (.dict []) ∧
        s'.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
      (∀ e, built = .error e →
        e = .pyError ∧
        ∃ err, err = ⟨.memory, "PyDict_New", none, none⟩ ∧
          s'.snk.base.refs.inv = s.snk.base.refs.inv.raise err) := by
  rcases h with ⟨hframe, hden⟩
  cases built with
  | ok o =>
      have hm := newEmptyDict_denotation_multiSafe hs hden
      refine ⟨hm.1, ?_, ?_⟩
      · intro o' ho
        injection ho with hEq
        subst o'
        rcases hm.2 with hok | hfail
        · rcases hok with ⟨o2, hr, hcell, hown⟩
          injection hr with hEq2
          subst o2
          exact ⟨hcell, hown⟩
        · exact absurd hfail.1 (by simp)
      · intro e he
        cases he
  | error e =>
      rcases hden with ⟨he, hd⟩
      have hm := newEmptyDict_denotation_multiSafe hs hd
      refine ⟨hm.1, ?_, ?_⟩
      · intro o ho
        cases ho
      · intro e' he'
        injection he' with hEq
        subst e'
        rcases hm.2 with hok | hfail
        · rcases hok with ⟨o2, hr, _⟩
          cases hr
        · rcases hfail with ⟨hr, err, herr, ht⟩
          exact ⟨he, err, herr, ht⟩

/-! ## `Fused.pushBuilt` and DOM-constructor composition -/

theorem FusedPushBuiltDenotes_ok_eq (A : AllocOp) (E : Env) (m : Mem)
    (st : FusedDomState) (o : ObjId) :
    FusedPushBuiltDenotes A E m st (.ok o) =
      FusedPushDenotes A E m st (some o) := rfl

theorem FusedPushBuiltDenotes_error_eq (A : AllocOp) (E : Env) (m : Mem)
    (st : FusedDomState) (e : Fail) :
    FusedPushBuiltDenotes A E m st (.error e) =
      FusedPushDenotes A E m
        { st with base := FusedNoteState st.base e } none := rfl

theorem FusedNoteState_pending (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).pending =
      if st.pending = none then some e else st.pending := by
  unfold FusedNoteState
  split <;> simp

theorem FusedNoteState_refs (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).refs = st.refs := by
  unfold FusedNoteState
  split <;> rfl

theorem FusedNoteState_frame (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).stackCap = st.stackCap ∧
    (FusedNoteState st e).onHeap = st.onHeap ∧
    (FusedNoteState st e).frames = st.frames ∧
    (FusedNoteState st e).scratch = st.scratch ∧
    (FusedNoteState st e).keyCache = st.keyCache ∧
    (FusedNoteState st e).cacheEnabled = st.cacheEnabled := by
  unfold FusedNoteState
  split <;> simp

/-- `self.snk.pushBuilt(built)` contract over the existing `FusedDomInv`
invariant and the pushed-object side conditions of `Fused_pushBuilt_contract`. -/
theorem sinkPushBuiltCall_contract {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (s : ParserState) (hsnk : s.snk = st)
    (hmem : s.mem = m) (built : Except Fail ObjId)
    (herrok : ∀ o, built = .ok o → o ∉ st.base.refs.inv.errRefs)
    (hslackok : ∀ o, built = .ok o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    (∀ st' m', FusedPushBuiltDenotes A E m st built = .ok st' m' →
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv) ∧
    (∀ e st' m', FusedPushBuiltDenotes A E m st built = .error e st' m' →
      e = .noMemory ∧ m' = m) ∧
    (match sinkPushBuiltCall A E s built with
     | (s', .ok ()) =>
         s'.mem.WF ∧ FusedDomInv S s'.mem s'.snk ∧
         Invocation.MultiSafe S s'.snk.base.refs.inv ∧
         s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
         s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
         s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache
     | (s', .error e) =>
         e = .noMemory ∧ s'.mem = s.mem ∧
         s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i) := by
  subst hsnk
  subst hmem
  have h := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
    hA hst built herrok hslackok
  rcases h with ⟨-, -, hokRes, herrRes⟩
  refine ⟨hokRes, herrRes, ?_⟩
  unfold sinkPushBuiltCall
  cases hden : FusedPushBuiltDenotes A E s.mem s.snk built with
  | ok st' m' =>
      obtain ⟨hwf, hinv, hmulti⟩ := hokRes st' m' hden
      exact ⟨hwf, hinv, hmulti, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | error e st' m' =>
      obtain ⟨he, hm⟩ := herrRes e st' m' hden
      exact ⟨he, hm, rfl, rfl, rfl⟩

/-- Definitional reduction of `Fused.pushBuilt` for an already-evaluated
`dom.newEmptyList()` error-union value over the post-DOM receiver state. -/
theorem pushBuilt_newEmptyList_composition {A : AllocOp} {E : Env}
    (s_new : ParserState) (built : Except Fail ObjId) :
    FusedPushBuiltDenotes A E s_new.mem s_new.snk built =
      match built with
      | .ok o => FusedPushDenotes A E s_new.mem s_new.snk (some o)
      | .error e =>
          FusedPushDenotes A E s_new.mem
            { s_new.snk with base := FusedNoteState s_new.snk.base e } none := by
  cases built with
  | ok o => rfl
  | error e => rfl

/-- Definitional reduction of `Fused.pushBuilt` for an already-evaluated
`dom.newEmptyDict()` error-union value over the post-DOM receiver state. -/
theorem pushBuilt_newEmptyDict_composition {A : AllocOp} {E : Env}
    (s_new : ParserState) (built : Except Fail ObjId) :
    FusedPushBuiltDenotes A E s_new.mem s_new.snk built =
      match built with
      | .ok o => FusedPushDenotes A E s_new.mem s_new.snk (some o)
      | .error e =>
          FusedPushDenotes A E s_new.mem
            { s_new.snk with base := FusedNoteState s_new.snk.base e } none := by
  cases built with
  | ok o => rfl
  | error e => rfl

/-- The case-reduced `FusedPushBuiltDenotes` expression used by the DOM-plus-
sink composition wrappers, kept outside a context depending on the DOM-call
witness. -/
def pushBuiltReduced (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) : FusedPushResult :=
  match built with
  | .ok o => FusedPushDenotes A E s.mem s.snk (some o)
  | .error e =>
      FusedPushDenotes A E s.mem
        { s.snk with base := FusedNoteState s.snk.base e } none

/-- DOM-plus-sink composition for an empty list: the DOM call facts from
`NewEmptyListCall.facts` and the subsequent `pushBuilt` reduction are stated
over the post-DOM parser state. -/
theorem pushBuilt_newEmptyList_dom_composition {S : Singletons}
    {A : AllocOp} {E : Env} {s s_new : ParserState}
    {built : Except Fail ObjId}
    (hnew : NewEmptyListCall E s s_new built)
    (hsafe : Invocation.MultiSafe S s.snk.base.refs.inv) :
    Invocation.MultiSafe S s_new.snk.base.refs.inv ∧
      (∀ o, built = .ok o ->
        CellIs s_new.snk.base.refs.inv o (.list []) ∧
          s_new.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
      (∀ e, built = .error e -> e = .pyError ∧
        ∃ err, err = ⟨.memory, "PyList_New", none, none⟩ ∧
          s_new.snk.base.refs.inv = s.snk.base.refs.inv.raise err) ∧
      FusedPushBuiltDenotes A E s_new.mem s_new.snk built =
        pushBuiltReduced A E s_new built := by
  have hf := NewEmptyListCall.facts hnew hsafe
  refine ⟨hf.1, hf.2.1, hf.2.2, ?_⟩
  simpa [pushBuiltReduced] using
    pushBuilt_newEmptyList_composition (A := A) (E := E) s_new built

/-- DOM-plus-sink composition for an empty dictionary. -/
theorem pushBuilt_newEmptyDict_dom_composition {S : Singletons}
    {A : AllocOp} {E : Env} {s s_new : ParserState}
    {built : Except Fail ObjId}
    (hnew : NewEmptyDictCall E s s_new built)
    (hsafe : Invocation.MultiSafe S s.snk.base.refs.inv) :
    Invocation.MultiSafe S s_new.snk.base.refs.inv ∧
      (∀ o, built = .ok o ->
        CellIs s_new.snk.base.refs.inv o (.dict []) ∧
          s_new.snk.base.refs.inv.owned = o :: s.snk.base.refs.inv.owned) ∧
      (∀ e, built = .error e -> e = .pyError ∧
        ∃ err, err = ⟨.memory, "PyDict_New", none, none⟩ ∧
          s_new.snk.base.refs.inv = s.snk.base.refs.inv.raise err) ∧
      FusedPushBuiltDenotes A E s_new.mem s_new.snk built =
        pushBuiltReduced A E s_new built := by
  have hf := NewEmptyDictCall.facts hnew hsafe
  refine ⟨hf.1, hf.2.1, hf.2.2, ?_⟩
  simpa [pushBuiltReduced] using
    pushBuilt_newEmptyDict_composition (A := A) (E := E) s_new built

/-! ## `Fused.begin` / `beginArray` / `beginObject` -/

theorem sinkBeginCall_contract {S : Singletons} {m : Mem}
    {st : FusedBuilderState} (hvalid : FusedBuilderValid S m st)
    (isObject : Bool) (s : ParserState) (hsnk : s.snk.base = st)
    (hmem : s.mem = m) :
    (st.frames.length = maxFrames →
      sinkBeginCall isObject s = (s, .error Fail.badTape)) ∧
    (st.frames.length < maxFrames →
      ∃ b, sinkBeginCall isObject s =
          ({ s with snk := { s.snk with base := b } }, .ok ()) ∧
        FusedBuilderValid S m b ∧
        b.refs = st.refs ∧ b.stackCap = st.stackCap ∧
        b.onHeap = st.onHeap ∧ b.pending = st.pending ∧
        b.scratch = st.scratch ∧ b.keyCache = st.keyCache ∧
        b.cacheEnabled = st.cacheEnabled ∧
        b.frames = st.frames ++
          [{ isObject := isObject, start := st.refs.stack.length,
             failed := false }] ∧
        b.frames.length = st.frames.length + 1) := by
  subst hsnk
  subst hmem
  have h := Fused_begin_contract hvalid isObject
  constructor
  · intro heq
    have hd := (h.1 heq).1
    unfold sinkBeginCall
    simp [hd]
  · intro hlt
    obtain ⟨st', hden, hv, hr, hsc, hon, hp, hs, hk, hc, hf, hfl, htake⟩ :=
      h.2 hlt
    refine ⟨st', ?_, hv, hr, hsc, hon, hp, hs, hk, hc, hf, hfl⟩
    unfold sinkBeginCall
    simp [hden]

/-! ## `Fused.end` / `endArray` / `endObject` -/

theorem endCall_contract {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (isObject : Bool)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st) (s : ParserState) (hsnk : s.snk = st)
    (hmem : s.mem = m) (out : FusedEndResult)
    (hcall : FusedEndDenotes S A E m st isObject out) :
    match applyEndResult s out with
    | .ok s' =>
        s'.mem.WF ∧ FusedDomInv S s'.mem s'.snk ∧
        Invocation.MultiSafe S s'.snk.base.refs.inv ∧
        (∀ o, s'.snk.trackedOccurs o ≤
          s'.snk.base.refs.inv.owned.occurs o) ∧
        s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
        s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
        s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache
    | .error s' e =>
        (∃ f : Fail, e = ScanError.ofFail f ∧
          (f = .badTape ∨ f = .noMemory)) ∧
        s'.mem = s.mem ∧
        s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
        s'.sawHigh = s.sawHigh ∧ s'.refusal = s.refusal ∧
        s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache
    | .outOfFuel s' => False := by
  subst hsnk
  subst hmem
  have h := Fused_end_contract isObject hA hL hst out hcall
  cases out with
  | ok st' m' =>
      dsimp [applyEndResult]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | error f st' m' =>
      dsimp [applyEndResult]
      exact ⟨⟨f, rfl, h.1⟩, h.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! The `endArray`/`endObject` methods are the two `isObject` instances of
`endCall_contract`; the method proofs apply it directly at `false`/`true`. -/

/-! ## `cacheUsable`, `pushCached`, and `rememberKey` -/

theorem parserCacheUsable_contract {S : Singletons} {s : ParserState}
    (hvalid : FusedBuilderValid S s.mem s.snk.base) :
    parserCacheUsable s =
      (if !s.snk.base.cacheEnabled then false
       else match s.snk.base.keyCache with
         | none => true
         | some c => !c.disabled) ∧
    (s.snk.base.cacheEnabled = false → parserCacheUsable s = false) ∧
    (s.snk.base.cacheEnabled = true → s.snk.base.keyCache = none →
      parserCacheUsable s = true) ∧
    (∀ c, s.snk.base.cacheEnabled = true → s.snk.base.keyCache = some c →
      parserCacheUsable s = !c.disabled) ∧
    FusedBuilderValid S s.mem s.snk.base := by
  have h := Fused_cacheUsable_contract hvalid
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  change FusedCacheUsableDenote s.snk.base = _
  exact h.1

theorem sinkPushCachedCall_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hst : FusedDomInv S s.mem s.snk)
    (obj : ObjId) (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    (∀ st' m', FusedPushCachedDenotes A s.mem s.snk obj = .ok st' m' →
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.inv.owned.occurs obj =
        s.snk.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, o ≠ obj → st'.base.refs.inv.owned.occurs o =
        s.snk.base.refs.inv.owned.occurs o)) ∧
    (∀ e st' m', FusedPushCachedDenotes A s.mem s.snk obj = .error e st' m' →
      e = .noMemory ∧ m' = s.mem ∧ st' = s.snk) := by
  have h := Fused_pushCached_contract hA hst obj hlive
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem parserRememberKey_gate {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState}
    (hwf : s.mem.WF) (hvalid : FusedBuilderValid S s.mem s.snk.base)
    (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hgate : ¬ s.snk.base.cacheEnabled ∨ keyCacheMaxKey < len) :
    parserRememberKey A s bytes len obj = s := by
  have h := Fused_rememberKey_contract hA hwf hvalid s.snk.cacheElemSize
    bytes len obj
  have hout : FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
      bytes len obj = (s.snk.base, s.mem) := h.1 hgate
  unfold parserRememberKey
  rw [hout]

end Zjson.ParserProof.FusedRefinement
