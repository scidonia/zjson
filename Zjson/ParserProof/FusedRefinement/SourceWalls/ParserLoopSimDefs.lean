/-
Shared public definitions for the parser value-step and container-loop
simulation layer.

These declarations were extracted from the private definitions in
`ParserEntryFusedAgreement` so that the container-simulation helper module
and the entry agreement module can refer to the same relations without a
circular import.  Proofs and proof-only helper theorems remain in the entry
agreement module.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.EndHeapPreservation
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserEntryFrameLemmas
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserDomInvContracts
import Zjson.ParserProof.FusedRefinement.ParserEndPostData
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.FusedRefinement.SourceWalls.DictContentDenotation
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.DepthLaws
import Zjson.ParserProof.ModelFused.SoundLaws
import Zjson.ParserProof.ModelFused.SiteLaws
import Zjson.ParserProof.ModelFused.Exact
import Zjson.ParserProof.ModelFused.Entry

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Stack-slice value denotations -/

/-- Element-wise denotation of a parser stack slice against a model value
list; a `none` slot is the deferred-failure null placeholder. -/
inductive ParserSlotValuesDenote (S : Singletons) (m : Mem)
    (st : FusedDomState) :
    List (Option ObjId) → List LeanLLVM.JSON.Value → Prop where
  | nil : ParserSlotValuesDenote S m st [] []
  | some {o : ObjId} {v : LeanLLVM.JSON.Value}
      {slots : List (Option ObjId)} {vs : List LeanLLVM.JSON.Value} :
      ParserValueDenotes S m st (some o) v →
      ParserSlotValuesDenote S m st slots vs →
      ParserSlotValuesDenote S m st (some o :: slots) (v :: vs)
  | none {v : LeanLLVM.JSON.Value}
      {slots : List (Option ObjId)} {vs : List LeanLLVM.JSON.Value} :
      ParserNullPlaceholder st none →
      ParserSlotValuesDenote S m st slots vs →
      ParserSlotValuesDenote S m st (none :: slots) (v :: vs)

/-- Member-wise denotation of paired key/value slots against model object
members. -/
inductive ParserDictSlotValuesDenote (S : Singletons) (m : Mem)
    (st : FusedDomState) :
    List (Option ObjId) → List (List Nat × LeanLLVM.JSON.Value) → Prop where
  | nil : ParserDictSlotValuesDenote S m st [] []
  | cons (k : ObjId) (v : ObjId) (cs : List Nat)
      (val : LeanLLVM.JSON.Value)
      (slots : List (Option ObjId))
      (members : List (List Nat × LeanLLVM.JSON.Value)) :
      (∃ ps : PyStr, CellIs st.base.refs.inv k (.str ps) ∧
        ps.codePoints = cs) →
      ParserValueDenotes S m st (some v) val →
      ParserDictSlotValuesDenote S m st slots members →
      ParserDictSlotValuesDenote S m st
        (some k :: some v :: slots) ((cs, val) :: members)

/-! ## Loop simulation assumptions -/

/-- Key-cache content preservation across the concrete source string helper. -/
def StringKeyCachePres (S : Singletons) (A : AllocOp) (E : Env) : Prop :=
  ∀ {s : ParserState} {cacheKeys : Bool} {r : ScanOutcome ParserState},
    ParserInv S s -> ParserKeyCacheContent s ->
    parseStringSource (sourceStringEffects S A E) s cacheKeys = r ->
    match r with
    | .ok t => ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheContent t
    | .outOfFuel _ => False

/-- Key-cache content preservation across the concrete source number helper. -/
def NumberKeyCachePres (S : Singletons) (A : AllocOp) (E : Env) : Prop :=
  ∀ {s : ParserState} {r : ScanOutcome ParserState},
    ParserInv S s -> ParserKeyCacheContent s ->
    parseNumberSource (sourceNumberEffects S A E) s = r ->
    match r with
    | .ok t => ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheContent t
    | .outOfFuel _ => False

/-- Existing-heap preservation for container-close outcomes: surviving cells
keep their payload object, and tracked live ids remain present with the same
payload. -/
def EndHeapPres (S : Singletons) (A : AllocOp) (E : Env) : Prop :=
  ∀ (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {m : Mem} {st : FusedDomState} {isObject : Bool} {out : FusedEndResult},
    FusedDomInv S m st -> FusedEndDenotes S A E m st isObject out ->
    (∀ st' m', out = .ok st' m' ->
      (∀ (x : ObjId) (c c' : HeapObject),
        st.base.refs.inv.heap.lookup x = some c ->
        st'.base.refs.inv.heap.lookup x = some c' -> c'.obj = c.obj) ∧
      (∀ (x : ObjId) (c : HeapObject),
        st.base.refs.inv.heap.lookup x = some c ->
        st'.trackedOccurs x > 0 ->
        ∃ c' : HeapObject,
          st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)) ∧
    (∀ e st' m', out = .error e st' m' ->
      (∀ (x : ObjId) (c c' : HeapObject),
        st.base.refs.inv.heap.lookup x = some c ->
        st'.base.refs.inv.heap.lookup x = some c' -> c'.obj = c.obj) ∧
      (∀ (x : ObjId) (c : HeapObject),
        st.base.refs.inv.heap.lookup x = some c ->
        st'.trackedOccurs x > 0 ->
        ∃ c' : HeapObject,
          st'.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj))

/-- Simulation assumptions carried by the loop simulation predicates. -/
structure LoopSimAssumptions (S : Singletons) (A : AllocOp) (E : Env) : Prop where
  strKC : StringKeyCachePres S A E
  numKC : NumberKeyCachePres S A E
  endHeap : EndHeapPres S A E

/-! ## Frame and loop relations -/

/-- Heap payload preservation for every identifier present on the source stack. -/
def HeapStackPres (s t : ParserState) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    s.snk.base.refs.inv.heap.lookup x = some c ->
      x ∈ s.snk.base.refs.stack.filterMap id ->
        ∃ c' : HeapObject,
          t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj

/-- Active array frame invariant: one open array frame with a denoting element
accumulator on its stack slice. -/
def ArrayFrameInv (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame)
    (vs : List LeanLLVM.JSON.Value) : Prop :=
  s.snk.base.frames = rest ++ [f] ∧
    f.isObject = false ∧ f.failed = false ∧
    f.start ≤ s.snk.base.refs.stack.length ∧
    ParserSlotValuesDenote S s.mem s.snk
      ((s.snk.base.refs.stack.drop f.start).take
        (s.snk.base.refs.stack.length - f.start)) vs ∧
    ∀ slot ∈ ((s.snk.base.refs.stack.drop f.start).take
        (s.snk.base.refs.stack.length - f.start)), ∃ o, slot = some o

/-- Active array frame invariant after a failed construction: the frame is
marked failed and the receiver carries a pending failure. -/
def ArrayFrameFailedInv (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) : Prop :=
  s.snk.base.frames = rest ++ [f] ∧
    f.isObject = false ∧ f.failed = true ∧
    s.snk.base.pending ≠ none

/-- Active object frame invariant: one open object frame with a denoting
key/value accumulator on its stack slice. -/
def ObjectFrameInv (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame)
    (members : List (List Nat × LeanLLVM.JSON.Value)) : Prop :=
  s.snk.base.frames = rest ++ [f] ∧
    f.isObject = true ∧ f.failed = false ∧
    f.start ≤ s.snk.base.refs.stack.length ∧
    (s.snk.base.refs.stack.length - f.start) % 2 = 0 ∧
    ParserDictSlotValuesDenote S s.mem s.snk
      ((s.snk.base.refs.stack.drop f.start).take
        (s.snk.base.refs.stack.length - f.start)) members

/-- Active object frame invariant after a failed construction. -/
def ObjectFrameFailedInv (S : Singletons) (s : ParserState)
    (rest : List FusedFrame) (f : FusedFrame) : Prop :=
  s.snk.base.frames = rest ++ [f] ∧
    f.isObject = true ∧ f.failed = true ∧
    s.snk.base.pending ≠ none

/-- Array loop outcome relation: a successful close denotes the accumulated
element list at the pushed root/stack slot, refusals match the model refusal
at the source cursor, and fuel exhaustion matches the model exhausted step. -/
def ArrayLoopRel (S : Singletons) (s : ParserState)
    (vsAcc : List LeanLLVM.JSON.Value) (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.ElemsTail s.i)) : Prop :=
  match step, r with
  | .done tail, .ok t =>
      t.i = tail.next ∧ t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t ∧
        ∃ slot, ParserRootSlot t.snk slot ∧
          (ParserValueDenotes S t.mem t.snk slot
              (.array (vsAcc ++ tail.values)) ∨
            ParserNullPlaceholder t.snk slot)
  | .bad rr, .error t .refused =>
      t.refusal = parserRefusalOfModel s rr ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | .depth o, .error t .refused =>
      t.refusal = parserDepthRefusalOfModel s o ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | _, .error t .noMemory => True
  | _, .error t .pyError => True
  | _, .error t .badTape => True
  | _, .error t (.other _) => True
  | .exhausted, .outOfFuel t => t.doc = s.doc ∧ t.n = s.n
  | _, _ => False

/-- Array loop outcome relation under a failed frame: successful close yields
only the deferred null placeholder. -/
def ArrayLoopRelFailed (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.ElemsTail s.i)) : Prop :=
  match step, r with
  | .done tail, .ok t =>
      t.i = tail.next ∧ t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t ∧
        ∃ slot, ParserRootSlot t.snk slot ∧
          ParserNullPlaceholder t.snk slot
  | .bad rr, .error t .refused =>
      t.refusal = parserRefusalOfModel s rr ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | .depth o, .error t .refused =>
      t.refusal = parserDepthRefusalOfModel s o ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | _, .error t .noMemory => True
  | _, .error t .pyError => True
  | _, .error t .badTape => True
  | _, .error t (.other _) => True
  | .exhausted, .outOfFuel t => t.doc = s.doc ∧ t.n = s.n
  | _, _ => False

/-- Object loop outcome relation: a successful close denotes the accumulated
member object at the pushed root/stack slot. -/
def ObjectLoopRel (S : Singletons) (s : ParserState)
    (msAcc : List (List Nat × LeanLLVM.JSON.Value))
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.MembersTail s.i)) : Prop :=
  match step, r with
  | .done tail, .ok t =>
      t.i = tail.next ∧ t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t ∧
        ∃ slot, ParserRootSlot t.snk slot ∧
          (ParserValueDenotes S t.mem t.snk slot
              (.object (msAcc ++ tail.members)) ∨
            ParserNullPlaceholder t.snk slot)
  | .bad rr, .error t .refused =>
      t.refusal = parserRefusalOfModel s rr ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | .depth o, .error t .refused =>
      t.refusal = parserDepthRefusalOfModel s o ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | _, .error t .noMemory => True
  | _, .error t .pyError => True
  | _, .error t .badTape => True
  | _, .error t (.other _) => True
  | .exhausted, .outOfFuel t => t.doc = s.doc ∧ t.n = s.n
  | _, _ => False

/-- Object loop outcome relation under a failed frame. -/
def ObjectLoopRelFailed (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.MembersTail s.i)) : Prop :=
  match step, r with
  | .done tail, .ok t =>
      t.i = tail.next ∧ t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t ∧
        ∃ slot, ParserRootSlot t.snk slot ∧
          ParserNullPlaceholder t.snk slot
  | .bad rr, .error t .refused =>
      t.refusal = parserRefusalOfModel s rr ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | .depth o, .error t .refused =>
      t.refusal = parserDepthRefusalOfModel s o ∧ t.doc = s.doc ∧
        t.n = s.n ∧ ParserInv S t
  | _, .error t .noMemory => True
  | _, .error t .pyError => True
  | _, .error t .badTape => True
  | _, .error t (.other _) => True
  | .exhausted, .outOfFuel t => t.doc = s.doc ∧ t.n = s.n
  | _, _ => False

/-! ## Fuel-indexed loop simulations -/

/-- Source/model simulation of the array loop at a given source fuel, model
fuel and frame depth. -/
def ArrayLoopSimAt (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (s : ParserState) (rest : List FusedFrame) (f : FusedFrame)
    (vsAcc : List LeanLLVM.JSON.Value) (pref : List (Option ObjId)),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ArrayFrameInv S s rest f vsAcc ->
    s.snk.base.refs.stack.take f.start = pref ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ArrayLoopRel S s vsAcc
      (parseArrayLoopInv H sourceFuel depth s)
      (ModelFused.parseElemsTail s.doc s.i (depth + 1) modelFuel)

/-- Source/model simulation of the object loop at a given source fuel, model
fuel and frame depth. -/
def ObjectLoopSimAt (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (s : ParserState) (rest : List FusedFrame) (f : FusedFrame)
    (msAcc : List (List Nat × LeanLLVM.JSON.Value))
    (pref : List (Option ObjId)),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ObjectFrameInv S s rest f msAcc ->
    s.doc[s.i]? = some 0x22 ->
    s.snk.base.refs.stack.take f.start = pref ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ObjectLoopRel S s msAcc
      (parseObjectLoopInv H sourceFuel depth s)
      (ModelFused.parseMembersTail s.doc s.i (depth + 1) modelFuel)

/-- Source/model simulation of the array loop under a failed frame. -/
def ArrayLoopSimAtFailed (S : Singletons) (A : AllocOp) (E : Env)
    (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (s : ParserState) (rest : List FusedFrame) (f : FusedFrame),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ArrayFrameFailedInv S s rest f ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ArrayLoopRelFailed S s
      (parseArrayLoopInv H sourceFuel depth s)
      (ModelFused.parseElemsTail s.doc s.i (depth + 1) modelFuel)

/-- Source/model simulation of the object loop under a failed frame. -/
def ObjectLoopSimAtFailed (S : Singletons) (A : AllocOp)
    (E : Env) (H : ParserInvOps S)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (ass : LoopSimAssumptions S A E)
    (sourceFuel modelFuel depth : Nat) : Prop :=
  ∀ (s : ParserState) (rest : List FusedFrame) (f : FusedFrame),
    ParserInv S s ->
    ParserKeyCacheContent s ->
    ObjectFrameFailedInv S s rest f ->
    s.doc[s.i]? = some 0x22 ->
    2 * (s.n - s.i) + 1 ≤ sourceFuel ->
    2 * (s.doc.length - s.i) + 2 ≤ modelFuel ->
    H = sourceFullInvOps S A E hA hL hU ->
    ObjectLoopRelFailed S s
      (parseObjectLoopInv H sourceFuel depth s)
      (ModelFused.parseMembersTail s.doc s.i (depth + 1) modelFuel)

/-! ## Value-step relations -/

/-- Source value outcome versus model value step denotation: accepted values
record the pushed slot denotation or deferred placeholder, refusals match the
model refusal at the source cursor, and exhaustion matches `outOfFuel`. -/
def ParseValueStepDenotes (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  match r, step with
  | .ok t, .done p =>
      t.i = p.next ∧ t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t ∧
        ∃ slot, ParserRootSlot t.snk slot ∧
          (ParserValueDenotes S t.mem t.snk slot p.value ∨
            ParserNullPlaceholder t.snk slot)
  | .error t .noMemory, .done p => True
  | .error t .noMemory, _ => True
  | .error t .refused, .bad rr =>
      t.refusal = parserRefusalOfModel s rr ∧
        t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t
  | .error t .refused, .depth o =>
      t.refusal = parserDepthRefusalOfModel s o ∧
        t.doc = s.doc ∧ t.n = s.n ∧ ParserInv S t
  | .error t .refused, .exhausted => t = s
  | .error t e, _ => e ≠ .refused
  | .outOfFuel t, .exhausted => t.doc = s.doc ∧ t.n = s.n
  | _, _ => False

/-- Frame, stack, heap and pending-shape facts for an accepted value step. -/
def ValueStepShape (S : Singletons) (s : ParserState)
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
          HeapPayloadSame s.snk.base.refs.inv.heap t.snk.base.refs.inv.heap ∧
          (s.snk.base.pending ≠ none -> t.snk.base.pending ≠ none)
  | _, _ => True

/-- Full value-step agreement: denotation plus shape and preservation. -/
def ValueStepFull (S : Singletons) (s : ParserState)
    (r : ScanOutcome ParserState)
    (step : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  ParseValueStepDenotes S s r step ∧ ValueStepShape S s r step

end Zjson.ParserProof.FusedRefinement
