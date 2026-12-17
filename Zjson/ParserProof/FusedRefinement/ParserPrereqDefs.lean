/-
Source-semantics core for the fused parser's error-flow, receiver state and
sink/DOM call prerequisites.

This module defines:

* the `ScanError = Fail || error{Refused}` error union and the source `try`
  propagation operator over a receiver state;
* the `Parser` receiver state: document, cursor, `saw_high`, `Refusal`,
  `cache_on`, the fused sink receiver, memory model and process-global key
  cache;
* the source models of `Parser.fail`, `Parser.failDepth`, `Parser.skipWs` and
  the sink/DOM calls (`cacheUsable`, `beginArray`, `beginObject`, `endArray`,
  `endObject`, `pushBuilt`, `pushCached`) built on the existing `Fused`,
  `FusedDomState` and key-cache denotations;
* the `ParserOps` interface for the parser helper methods whose bodies are
  outside this model (`parseString`, `parseNumber`, `parseLiteral`,
  `parseLiteralRun`) and for the nondeterministic DOM constructor/close calls;
* the progress and frame assumptions used by the method contracts.

No source operation is axiomatized: helper calls are parameters to the method
semantics, and every concrete sink/DOM effect comes from an existing
`Zjson.MemoryBridge` denotation.
-/
import Zjson.ParserProof.FusedRefinement.ParserSourceSlices
import Zjson.ParserProof.FusedRefinement.KeyCacheSource
import Zjson.Theory.ZigSubset.SourceClosure.ParserMethodClosures
import Zjson.MemoryBridge.FusedDomEndContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Sink constants pinned in `python/src/zigolean_sink.zig` -/

def sinkMaxDepth : Nat := 1024
def sinkReasonNone : Nat := 0
def sinkReasonUnexpectedEnd : Nat := 1
def sinkReasonUnexpectedByte : Nat := 2
def sinkReasonBadLiteral : Nat := 3
def sinkReasonBadNumber : Nat := 4
def sinkReasonBadEscape : Nat := 6
def sinkReasonUnpairedSurrogate : Nat := 8
def sinkReasonExpectedColon : Nat := 10
def sinkReasonExpectedComma : Nat := 11
def sinkReasonTrailingData : Nat := 14
def sinkReasonNoncharacter : Nat := 16
def sinkReasonDepthExceeded : Nat := 18

theorem sinkReason_codes_match_loads_reason :
    sinkReasonNone = Zjson.ParserProof.Core.LoadsReason.none.toCInt ∧
    sinkReasonUnexpectedEnd = Zjson.ParserProof.Core.LoadsReason.unexpectedEnd.toCInt ∧
    sinkReasonUnexpectedByte = Zjson.ParserProof.Core.LoadsReason.unexpectedByte.toCInt ∧
    sinkReasonBadLiteral = Zjson.ParserProof.Core.LoadsReason.badLiteral.toCInt ∧
    sinkReasonBadNumber = Zjson.ParserProof.Core.LoadsReason.badNumber.toCInt ∧
    sinkReasonBadEscape = Zjson.ParserProof.Core.LoadsReason.badEscape.toCInt ∧
    sinkReasonUnpairedSurrogate =
      Zjson.ParserProof.Core.LoadsReason.unpairedSurrogate.toCInt ∧
    sinkReasonExpectedColon = Zjson.ParserProof.Core.LoadsReason.expectedColon.toCInt ∧
    sinkReasonExpectedComma = Zjson.ParserProof.Core.LoadsReason.expectedComma.toCInt ∧
    sinkReasonTrailingData = Zjson.ParserProof.Core.LoadsReason.trailingData.toCInt ∧
    sinkReasonNoncharacter = Zjson.ParserProof.Core.LoadsReason.noncharacter.toCInt ∧
    sinkReasonDepthExceeded = Zjson.ParserProof.Core.LoadsReason.depthExceeded.toCInt := by
  decide

theorem sinkMaxDepth_value : sinkMaxDepth = 1024 := by decide

/-! ## `ScanError = Fail || error{Refused}` and `try` propagation -/

/-- The four shipped `ScanError` members in declaration order, plus the
model's CPython exception payload used by the existing memory bridge. -/
inductive ScanError where
  | pyError
  | noMemory
  | badTape
  | refused
  | other (err : PyErr)
deriving Repr, DecidableEq

/-- Error-set membership codes of the shipped `ScanError` declaration. -/
def ScanError.sourceCode : ScanError → Nat
  | .pyError => 0
  | .noMemory => 1
  | .badTape => 2
  | .refused => 3
  | .other _ => 0

/-- The `dom.Fail -> ScanError` error-union coercion used when a `Fail!T`
call is returned or `try`ed in a `ScanError!T` function. -/
def ScanError.ofFail : Fail → ScanError
  | .badTape => .badTape
  | .noMemory => .noMemory
  | .pyError => .pyError
  | .other e => .other e

theorem ScanError.ofFail_injective {a b : Fail}
    (h : ScanError.ofFail a = ScanError.ofFail b) : a = b := by
  cases a <;> cases b <;> simp [ScanError.ofFail] at h ⊢
  all_goals try rfl
  all_goals rw [h]

theorem ScanError.ofFail_ne_refused (e : Fail) :
    ScanError.ofFail e ≠ .refused := by
  cases e <;> simp [ScanError.ofFail]

theorem ScanError.ofFail_sourceCode (e : Fail) :
    (ScanError.ofFail e).sourceCode < 4 := by
  cases e <;> simp [ScanError.ofFail, ScanError.sourceCode]

/-- The source method outcomes: success, an error carrying the post-call
receiver state, or the fuel sentinel used by the bounded loop model. -/
inductive ScanOutcome (σ : Type) where
  | ok (state : σ)
  | error (state : σ) (err : ScanError)
  | outOfFuel (state : σ)

def ScanOutcome.state {σ : Type} : ScanOutcome σ → σ
  | .ok s => s
  | .error s _ => s
  | .outOfFuel s => s

/-- Zig `try`: an `.ok` payload runs the continuation from the post-call
state; an error is returned unchanged, with the post-call state, and the
continuation is never run. -/
def ScanOutcome.bind {σ : Type} (r : ScanOutcome σ)
    (k : σ → ScanOutcome σ) : ScanOutcome σ :=
  match r with
  | .ok s => k s
  | .error s e => .error s e
  | .outOfFuel s => .outOfFuel s

/-- `try f(); k()` as a source-level sequence. -/
def trySeq {σ : Type} (f : σ → ScanOutcome σ)
    (k : σ → ScanOutcome σ) (s : σ) : ScanOutcome σ :=
  (f s).bind k

theorem trySeq_ok {σ : Type} (f k : σ → ScanOutcome σ) {s s' : σ}
    (h : f s = .ok s') : trySeq f k s = k s' := by
  simp [trySeq, ScanOutcome.bind, h]

theorem trySeq_error {σ : Type} (f k : σ → ScanOutcome σ) {s s' : σ}
    {e : ScanError} (h : f s = .error s' e) :
    trySeq f k s = .error s' e := by
  simp [trySeq, ScanOutcome.bind, h]

theorem trySeq_outOfFuel {σ : Type} (f k : σ → ScanOutcome σ) {s s' : σ}
    (h : f s = .outOfFuel s') :
    trySeq f k s = .outOfFuel s' := by
  simp [trySeq, ScanOutcome.bind, h]

theorem trySeq_error_continuation_irrelevant {σ : Type}
    (f k₁ k₂ : σ → ScanOutcome σ) {s s' : σ} {e : ScanError}
    (h : f s = .error s' e) :
    trySeq f k₁ s = trySeq f k₂ s := by
  simp [trySeq, ScanOutcome.bind, h]

theorem trySeq_assoc {σ : Type} (f g h : σ → ScanOutcome σ) (s : σ) :
    trySeq (trySeq f g) h s = trySeq f (trySeq g h) s := by
  unfold trySeq ScanOutcome.bind
  cases f s <;> rfl

/-- The fused parser receiver state.  `doc` has exactly `n` bytes (the source
`doc`/`n` pair); `snk` and `mem` are the existing fused-builder receiver and
memory model; `refusal` is the source `Refusal` record. -/
structure ParserState where
  doc : Bytes
  n : Nat
  i : Nat
  snk : FusedDomState
  mem : Mem
  sawHigh : Bool
  refusal : ParserRefusal
  cacheOn : Bool
  keyCache : GlobalKeyCache

/-- `return self.fail(...)`: write the refusal record and return
`error.Refused` at `ScanError`. -/
def parserFailSource (s : ParserState) (reason offset : Nat) :
    ParserState × ScanError :=
  let r : ParserRefusal :=
    { reason := reason, offset := offset, depth := false }
  ({ s with refusal := r }, .refused)

/-- `return self.failDepth(...)`: write the depth refusal record and return
`error.Refused`. -/
def parserFailDepthSource (s : ParserState) (offset : Nat) :
    ParserState × ScanError :=
  let r : ParserRefusal :=
    { reason := sinkReasonDepthExceeded, offset := offset, depth := true }
  ({ s with refusal := r }, .refused)

/-- `return error` in a `ScanError!void` method. -/
def returnErrorOutcome (r : ParserState × ScanError) : ScanOutcome ParserState :=
  .error r.1 r.2

/-- Coerce a `Fail!void` call result into a `ScanError!void` outcome for
`try` propagation. -/
def failCallOutcome (r : ParserState × Except Fail Unit) :
    ScanOutcome ParserState :=
  match r.2 with
  | .ok () => .ok r.1
  | .error e => .error r.1 (ScanError.ofFail e)

/-- `try call(); k()` where `call` returns `Fail!void`. -/
def tryFailCall (call : ParserState → ParserState × Except Fail Unit)
    (k : ParserState → ScanOutcome ParserState) (s : ParserState) :
    ScanOutcome ParserState :=
  let r := call s
  match r.2 with
  | .ok () => k r.1
  | .error e => .error r.1 (ScanError.ofFail e)

theorem tryFailCall_ok
    (call : ParserState → ParserState × Except Fail Unit)
    (k : ParserState → ScanOutcome ParserState) {s s' : ParserState}
    (h : call s = (s', .ok ())) : tryFailCall call k s = k s' := by
  simp [tryFailCall, h]

theorem tryFailCall_error
    (call : ParserState → ParserState × Except Fail Unit)
    (k : ParserState → ScanOutcome ParserState) {s s' : ParserState} {e : Fail}
    (h : call s = (s', .error e)) :
    tryFailCall call k s = .error s' (ScanError.ofFail e) := by
  simp [tryFailCall, h]

theorem tryFailCall_error_continuation_irrelevant
    (call : ParserState → ParserState × Except Fail Unit)
    (k₁ k₂ : ParserState → ScanOutcome ParserState) {s s' : ParserState} {e : Fail}
    (h : call s = (s', .error e)) :
    tryFailCall call k₁ s = tryFailCall call k₂ s := by
  simp [tryFailCall, h]

theorem returnFailOutcome_ok (s : ParserState) :
    failCallOutcome (s, .ok ()) = .ok s := rfl

theorem returnFailOutcome_error (s : ParserState) (e : Fail) :
    failCallOutcome (s, .error e) = .error s (ScanError.ofFail e) := rfl

/-! ## Receiver state, `Refusal` threading and `skipWs` -/

/-- The source's document/cursor shape invariant used by the contract
statements. -/
def ParserDocShape (s : ParserState) : Prop :=
  s.n = s.doc.size ∧ s.i ≤ s.n

/-- The byte at `idx`, or `0` outside the stored byte string.  Under
`ParserDocShape` and `idx < s.n` this is the source byte read. -/
def parserByte (s : ParserState) (idx : Nat) : UInt8 :=
  (s.doc[idx]?).getD 0

/-- `Parser.skipWs`: when the cursor is inside the document, advance it over
the leading whitespace bytes; otherwise leave the receiver unchanged. -/
def parserSkipWs (s : ParserState) : ParserState :=
  if s.i < s.n then { s with i := wsScanFrom s.doc s.i } else s

theorem parserSkipWs_frame (s : ParserState) :
    (parserSkipWs s).doc = s.doc ∧ (parserSkipWs s).n = s.n ∧
    (parserSkipWs s).snk = s.snk ∧ (parserSkipWs s).mem = s.mem ∧
    (parserSkipWs s).sawHigh = s.sawHigh ∧
    (parserSkipWs s).refusal = s.refusal ∧
    (parserSkipWs s).cacheOn = s.cacheOn ∧
    (parserSkipWs s).keyCache = s.keyCache := by
  unfold parserSkipWs
  split <;> simp

theorem parserSkipWs_i_ge (s : ParserState) :
    s.i ≤ (parserSkipWs s).i := by
  unfold parserSkipWs
  split
  · exact wsScanFrom_ge s.doc s.i
  · exact Nat.le_refl s.i

theorem parserSkipWs_i_le_n {s : ParserState} (hshape : s.n = s.doc.size)
    (hi : s.i ≤ s.n) : (parserSkipWs s).i ≤ s.n := by
  unfold parserSkipWs
  split
  · rename_i hlt
    have hile : s.i ≤ s.doc.size := by omega
    have hle := wsScanFrom_le s.doc s.i hile
    show wsScanFrom s.doc s.i ≤ s.n
    omega
  · exact hi

theorem parserSkipWs_i_gt {s : ParserState} (hshape : s.n = s.doc.size)
    (hlt : s.i < s.n) :
    s.i ≤ (parserSkipWs s).i ∧ (parserSkipWs s).i ≤ s.n := by
  have hile : s.i ≤ s.doc.size := by omega
  unfold parserSkipWs
  rw [if_pos hlt]
  have hle := wsScanFrom_le s.doc s.i hile
  show s.i ≤ wsScanFrom s.doc s.i ∧ wsScanFrom s.doc s.i ≤ s.n
  exact ⟨wsScanFrom_ge s.doc s.i, by omega⟩
/-! ## Sink and DOM call composition over the existing denotations -/

/-- `self.snk.cacheUsable()` (`Fused.cacheUsable`). -/
def parserCacheUsable (s : ParserState) : Bool :=
  FusedCacheUsableDenote s.snk.base

/-- `self.snk.beginArray()` / `beginObject()`: prepend a frame or return
`BadTape`; memory and parser fields are unchanged. -/
def sinkBeginCall (isObject : Bool) (s : ParserState) :
    ParserState × Except Fail Unit :=
  match FusedBeginDenotes s.snk.base isObject with
  | .ok b => ({ s with snk := { s.snk with base := b } }, .ok ())
  | .error e => (s, .error e)

/-- `self.snk.pushBuilt(built)`: `built` is the `Fail!*PyObject` value
returned by a DOM constructor; on error the builder notes the first pending
failure and pushes a null placeholder. -/
def sinkPushBuiltCall (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) : ParserState × Except Fail Unit :=
  match FusedPushBuiltDenotes A E s.mem s.snk built with
  | .ok st' m' => ({ s with snk := st', mem := m' }, .ok ())
  | .error e st' m' => ({ s with snk := st', mem := m' }, .error e)

/-- `self.snk.pushCached(obj)` in the object key-cache fast path. -/
def sinkPushCachedCall (A : AllocOp) (s : ParserState) (obj : ObjId) :
    ParserState × Except Fail Unit :=
  match FusedPushCachedDenotes A s.mem s.snk obj with
  | .ok st' m' => ({ s with snk := st', mem := m' }, .ok ())
  | .error e st' m' => ({ s with snk := st', mem := m' }, .error e)

/-- `self.snk.rememberKey(bytes, len, obj)`: `Fused.rememberKey` over the
receiver's existing cache state; the source call returns `void` and may allocate
the lazy key-cache cell through the supplied allocator. -/
def parserRememberKey (A : AllocOp) (s : ParserState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) : ParserState :=
  let out := FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
    bytes len obj
  { s with snk := { s.snk with base := out.1 }, mem := out.2 }

theorem parserRememberKey_frame (A : AllocOp) (s : ParserState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (parserRememberKey A s bytes len obj).doc = s.doc ∧
    (parserRememberKey A s bytes len obj).n = s.n ∧
    (parserRememberKey A s bytes len obj).i = s.i ∧
    (parserRememberKey A s bytes len obj).sawHigh = s.sawHigh ∧
    (parserRememberKey A s bytes len obj).refusal = s.refusal ∧
    (parserRememberKey A s bytes len obj).cacheOn = s.cacheOn ∧
    (parserRememberKey A s bytes len obj).keyCache = s.keyCache := by
  simp [parserRememberKey]

/-- Convert a `Fused.end` outcome into the parser method outcome. -/
def applyEndResult (s : ParserState) : FusedEndResult → ScanOutcome ParserState
  | .ok st' m' => .ok { s with snk := st', mem := m' }
  | .error e st' m' => .error { s with snk := st', mem := m' } (ScanError.ofFail e)

/-- The `endArray` call relation: the source `Fused.end(false)`. -/
def endArrayCall (S : Singletons) (A : AllocOp) (E : Env)
    (s : ParserState) (out : FusedEndResult) : Prop :=
  FusedEndDenotes S A E s.mem s.snk false out

/-- The `endObject` call relation: the source `Fused.end(true)`. -/
def endObjectCall (S : Singletons) (A : AllocOp) (E : Env)
    (s : ParserState) (out : FusedEndResult) : Prop :=
  FusedEndDenotes S A E s.mem s.snk true out

/-- `dom.newEmptyList()` as an error-union result over CPython invocations:
success carries the fresh `.list []` object, failure is `PyError` with the
raised `PyList_New` exception. -/
def DomNewEmptyListCall (E : Env) (s t : Invocation) (built : Except Fail ObjId) :
    Prop :=
  match built with
  | .ok o => newEmptyListDenotes E s (.newRef o) t
  | .error e => e = .pyError ∧ newEmptyListDenotes E s .null t

/-- `dom.newEmptyDict()` as an error-union result over CPython invocations. -/
def DomNewEmptyDictCall (E : Env) (s t : Invocation) (built : Except Fail ObjId) :
    Prop :=
  match built with
  | .ok o => newEmptyDictDenotes E s (.newRef o) t
  | .error e => e = .pyError ∧ newEmptyDictDenotes E s .null t

/-- Frame condition of a DOM constructor call on the parser state: only the
fused receiver's CPython invocation advances, to `t`. -/
structure DomNewCallFrame (s s' : ParserState) (t : Invocation) : Prop where
  doc_eq : s'.doc = s.doc
  n_eq : s'.n = s.n
  i_eq : s'.i = s.i
  stackPtr_eq : s'.snk.stackPtr = s.snk.stackPtr
  cachePtr_eq : s'.snk.cachePtr = s.snk.cachePtr
  cacheElemSize_eq : s'.snk.cacheElemSize = s.snk.cacheElemSize
  stackCap_eq : s'.snk.base.stackCap = s.snk.base.stackCap
  onHeap_eq : s'.snk.base.onHeap = s.snk.base.onHeap
  frames_eq : s'.snk.base.frames = s.snk.base.frames
  pending_eq : s'.snk.base.pending = s.snk.base.pending
  scratch_eq : s'.snk.base.scratch = s.snk.base.scratch
  keyCacheSlot_eq : s'.snk.base.keyCache = s.snk.base.keyCache
  cacheEnabled_eq : s'.snk.base.cacheEnabled = s.snk.base.cacheEnabled
  refsCache_eq : s'.snk.base.refs.cache = s.snk.base.refs.cache
  refsStack_eq : s'.snk.base.refs.stack = s.snk.base.refs.stack
  refsRoot_eq : s'.snk.base.refs.root = s.snk.base.refs.root
  inv_eq : s'.snk.base.refs.inv = t
  mem_eq : s'.mem = s.mem
  sawHigh_eq : s'.sawHigh = s.sawHigh
  refusal_eq : s'.refusal = s.refusal
  cacheOn_eq : s'.cacheOn = s.cacheOn
  keyCache_eq : s'.keyCache = s.keyCache

/-- `dom.newEmptyList()` call frame + denotation. -/
def NewEmptyListCall (E : Env) (s s' : ParserState)
    (built : Except Fail ObjId) : Prop :=
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
    DomNewEmptyListCall E s.snk.base.refs.inv s'.snk.base.refs.inv built

/-- `dom.newEmptyDict()` call frame + denotation. -/
def NewEmptyDictCall (E : Env) (s s' : ParserState)
    (built : Except Fail ObjId) : Prop :=
  DomNewCallFrame s s' s'.snk.base.refs.inv ∧
    DomNewEmptyDictCall E s.snk.base.refs.inv s'.snk.base.refs.inv built

/-! ## Helper and nondeterministic-call oracle -/

/-- The parser helper methods and the relational DOM/end calls abstracted by
the method semantics.  Their bodies are outside this prerequisite model; a
conforming instance supplies their post-states and outcomes. -/
structure ParserOps where
  parseString : ParserState → Bool → ScanOutcome ParserState
  parseNumber : ParserState → ScanOutcome ParserState
  parseLiteral : ParserState → ScanOutcome ParserState
  parseLiteralRun : ParserState → ScanOutcome ParserState
  newEmptyList : ParserState → ParserState × Except Fail ObjId
  newEmptyDict : ParserState → ParserState × Except Fail ObjId
  endArray : ParserState → FusedEndResult
  endObject : ParserState → FusedEndResult

/-- The outcome shape of a helper call that returns `ScanError!void`. -/
def HelperOutcomeSpec (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  r.state.doc = s.doc ∧ r.state.n = s.n ∧ r.state.cacheOn = s.cacheOn ∧
    match r with
    | .ok s' => s.i < s'.i ∧ s'.i ≤ s.n ∧ s'.refusal = s.refusal
    | .error s' _ => s'.i ≤ s.n
    | .outOfFuel _ => False

/-- Progress and frame obligations assumed of the helper methods. -/
def BoolHelperSpec (h : ParserState → Bool → ScanOutcome ParserState) : Prop :=
  ∀ s b r, s.i ≤ s.n → h s b = r → HelperOutcomeSpec s r

def VoidHelperSpec (h : ParserState → ScanOutcome ParserState) : Prop :=
  ∀ s r, s.i ≤ s.n → h s = r → HelperOutcomeSpec s r

/-- The well-behavedness of the oracle used by the loop termination and frame
proofs: helpers preserve the document/length, advance the cursor on success,
keep the cursor inside the document, preserve the refusal record on success,
and never exhaust fuel; DOM constructors, key remembering and container close
leave the parser control fields alone. -/
structure ParserOpsWellBehaved (ops : ParserOps) : Prop where
  parseString_spec : BoolHelperSpec ops.parseString
  parseNumber_spec : VoidHelperSpec ops.parseNumber
  parseLiteral_spec : VoidHelperSpec ops.parseLiteral
  parseLiteralRun_spec : VoidHelperSpec ops.parseLiteralRun
  newEmptyList_frame : ∀ s s' built, ops.newEmptyList s = (s', built) →
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧ s'.refusal = s.refusal ∧
    s'.sawHigh = s.sawHigh ∧ s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache
  newEmptyDict_frame : ∀ s s' built, ops.newEmptyDict s = (s', built) →
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧ s'.refusal = s.refusal ∧
    s'.sawHigh = s.sawHigh ∧ s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache

theorem HelperOutcomeSpec.ok_refusal {s s' : ParserState}
    {r : ScanOutcome ParserState} (h : HelperOutcomeSpec s r) :
    r = .ok s' → s'.refusal = s.refusal := by
  intro hr
  rw [hr] at h
  exact h.2.2.2.2.2

theorem HelperOutcomeSpec.cacheOn {s : ParserState} {r : ScanOutcome ParserState}
    (h : HelperOutcomeSpec s r) : r.state.cacheOn = s.cacheOn := h.2.2.1

theorem HelperOutcomeSpec.ok_progress {s s' : ParserState}
    {r : ScanOutcome ParserState} (h : HelperOutcomeSpec s r) (hr : r = .ok s') :
    s.i < s'.i ∧ s'.i ≤ s.n := by
  rw [hr] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

end Zjson.ParserProof.FusedRefinement
