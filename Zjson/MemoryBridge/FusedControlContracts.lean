/-
Source-level control contracts for the fused builder receiver:

- `Fused.init` (`python/src/zigolean_dom.zig` lines 1528–1533),
- `Fused.cacheUsable` (lines 1626–1630),
- `Fused.begin` (lines 1738–1746),
- `Fused.beginArray` (lines 1748–1750),
- `Fused.buildList` (lines 1756–1758), and
- `Fused.buildDict` (lines 1760–1762).

`FusedBuilderState` carries the receiver fields used by those methods over the
existing `FusedRefs` ownership model.  The begin methods append a frame and
check the fixed frame capacity; the build methods delegate to the shipped
`newListFromRefs` and `newDictFromRefs` contracts over the active stack slice.
-/
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source capacities and receiver state -/

def maxFrames : Nat := 1024
def fusedInlineNodes : Nat := 64
def keyCacheMinDocument : Nat := 131072
def keyCacheSlots : Nat := 512
def keyCacheMaxLoad : Nat := 384

/-- The Fused receiver's aggregate field block in the pinned source. -/
private def fusedAggregateSourceText : String :=
  "pub const Fused = struct {\n    /// `stack` points at this array after the first push and at a heap slice\n    /// after growth, so a `Fused` must not be copied once it has been used.\n    inline_stack: [fused_inline_nodes]?*PyObject = undefined,\n    stack: []?*PyObject,\n    stack_len: usize = 0,\n    on_heap: bool = false,\n    frames: [max_frames]FusedFrame = undefined,\n    depth: usize = 0,\n    root: ?*PyObject = null,\n    pending: ?Fail = null,\n    scratch: Scratch = .{},\n    /// Built lazily, on the first cacheable member name, and only for a\n    /// document large enough to amortise it.\n    key_cache: ?*KeyCache = null,\n    cache_enabled: bool = true,"

private def fusedInlineNodesSourceText : String :=
  "const fused_inline_nodes = 64;"

private def joinFusedLines : List String -> String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ joinFusedLines xs

#eval do
  let src <- IO.FS.readFile "python/src/zigolean_dom.zig"
  let lines := src.splitOn "\n"
  let inline := joinFusedLines ((lines.drop (1457 - 1)).take 1)
  let aggregate := joinFusedLines ((lines.drop (1511 - 1)).take 16)
  if inline != fusedInlineNodesSourceText then
    throw (IO.userError "Fused inline-node capacity pin mismatch")
  if aggregate != fusedAggregateSourceText then
    throw (IO.userError "Fused aggregate field-block pin mismatch")
  IO.println "Fused aggregate field block and inline-node pins: exact"

/-- One open container frame on the fused builder stack. -/
structure FusedFrame where
  isObject : Bool
  start : Nat
  failed : Bool
deriving Repr, DecidableEq

/-- One cached member-name entry; its object is the cache's owned reference,
and its logical key is the stored byte slice and its length. -/
structure KeyEntry where
  obj : ObjId
  len : Nat := 0
  bytes : List UInt8 := []
deriving Repr, DecidableEq

/-- The open-addressed key cache state read by `cacheUsable` and `findKey`. -/
structure KeyCacheState where
  slots : List (Option KeyEntry)
  used : Nat
  missStreak : Nat
  disabled : Bool
deriving Repr, DecidableEq

/-- The occupied slot count of the table. -/
def KeyCacheState.occupied (kc : KeyCacheState) : Nat :=
  (kc.slots.filterMap id).length

/-- The cached object ids in slot order. -/
def KeyCacheState.ids (kc : KeyCacheState) : List ObjId :=
  kc.slots.filterMap (fun s => Option.map KeyEntry.obj s)

theorem KeyCacheState.ids_eq_map (kc : KeyCacheState) :
    kc.ids = (kc.slots.filterMap id).map KeyEntry.obj := by
  unfold KeyCacheState.ids
  induction kc.slots with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | none => simpa [List.filterMap] using ih
      | some e => simp [List.filterMap, ih]

/-- Every cached object id is backed by an owned occurrence in the invocation. -/
def KeyCacheState.OwnedBound (kc : KeyCacheState) (inv : Invocation) : Prop :=
  ∀ o, kc.ids.occurs o ≤ inv.owned.occurs o

/-- Key-cache coherence: at most the fixed table capacity, no more used slots
than stored slots, the used counter equals the occupied slot count, and every
cached object accounted for in ownership. -/
def KeyCacheState.Inv (inv : Invocation) (kc : KeyCacheState) : Prop :=
  kc.slots.length = keyCacheSlots ∧
  kc.used ≤ keyCacheMaxLoad ∧
  kc.used ≤ kc.slots.length ∧
  kc.used = kc.occupied ∧
  kc.OwnedBound inv

/-- The receiver fields of `Fused` relevant to the control methods. -/
structure FusedBuilderState where
  refs : FusedRefs
  stackCap : Nat
  onHeap : Bool
  frames : List FusedFrame
  pending : Option Fail
  scratch : ScratchState
  keyCache : Option KeyCacheState
  cacheEnabled : Bool

/-- The active stack slice read by `buildList` and `buildDict`. -/
def fusedStackSlice (st : FusedBuilderState) (start len : Nat) :
    List (Option ObjId) :=
  (st.refs.stack.drop start).take len

/-- Builder receiver invariant: ownership validity, stack capacity within the
source `usize` bound, frame capacity and frame marks inside the active stack,
scratch well-formedness, and key-cache coherence. -/
def FusedBuilderValid (S : Singletons) (m : Mem) (st : FusedBuilderState) : Prop :=
  st.refs.Valid S ∧
  st.refs.stack.length ≤ st.stackCap ∧
  st.stackCap ≤ maxUsize ∧
  st.frames.length ≤ maxFrames ∧
  (∀ f ∈ st.frames, f.start ≤ st.refs.stack.length) ∧
  st.scratch.WF m ∧
  (∀ kc, st.keyCache = some kc → KeyCacheState.Inv st.refs.inv kc)

private theorem occurs_nil_aux (o : ObjId) :
    ([] : List ObjId).occurs o = 0 := rfl

private theorem occurs_le_of_sublist_local {l₁ l₂ : List ObjId} {o : ObjId}
    (h : List.Sublist l₁ l₂) : l₁.occurs o ≤ l₂.occurs o := by
  have hf := h.filter (fun x => decide (x = o))
  exact hf.length_le

/-! ## `Fused.init` -/

/-- The source aggregate fields abstracted by `FusedBuilderState`. -/
structure FusedAggregate where
  inlineNodes : Nat
  frameCapacity : Nat
  stackCapacity : Nat
  stackLen : Nat
  onHeap : Bool
  frames : List FusedFrame
  depth : Nat
  root : Option ObjId
  pending : Option Fail
  scratch : ScratchState
  keyCache : Option KeyCacheState
  cacheEnabled : Bool

/-- Field correspondence from the receiver model to the source `Fused` aggregate. -/
def FusedBuilderState.toSourceAggregate (st : FusedBuilderState) : FusedAggregate :=
  { inlineNodes := fusedInlineNodes
    frameCapacity := maxFrames
    stackCapacity := st.stackCap
    stackLen := st.refs.stack.length
    onHeap := st.onHeap
    frames := st.frames
    depth := st.frames.length
    root := st.refs.root
    pending := st.pending
    scratch := st.scratch
    keyCache := st.keyCache
    cacheEnabled := st.cacheEnabled }

/-- Source `Fused.init`: empty stack slice with no capacity, inline storage,
empty frames, no pending failure, empty scratch, no key cache, and the cache
enabled exactly when the document reaches the minimum cache size. -/
def FusedInitDenotes (s : Invocation) (doc_len : Nat) : FusedBuilderState :=
  { refs := { inv := s, cache := [], stack := [], root := none }
    stackCap := 0
    onHeap := false
    frames := []
    pending := none
    scratch := ScratchState.empty
    keyCache := none
    cacheEnabled := decide (keyCacheMinDocument ≤ doc_len) }

theorem Fused_init_sourceAggregate {s : Invocation} {doc_len : Nat} :
    (FusedInitDenotes s doc_len).toSourceAggregate =
      { inlineNodes := fusedInlineNodes
        frameCapacity := maxFrames
        stackCapacity := 0
        stackLen := 0
        onHeap := false
        frames := []
        depth := 0
        root := none
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := decide (keyCacheMinDocument ≤ doc_len) } := by
  simp [FusedBuilderState.toSourceAggregate, FusedInitDenotes]

theorem Fused_init_contract {S : Singletons} {s : Invocation} {doc_len : Nat}
    (hs : Invocation.MultiSafe S s) :
    (FusedInitDenotes s doc_len).refs.inv = s ∧
    (FusedInitDenotes s doc_len).refs.cache = [] ∧
    (FusedInitDenotes s doc_len).refs.stack = [] ∧
    (FusedInitDenotes s doc_len).refs.root = none ∧
    (FusedInitDenotes s doc_len).stackCap = 0 ∧
    (FusedInitDenotes s doc_len).onHeap = false ∧
    (FusedInitDenotes s doc_len).frames = [] ∧
    (FusedInitDenotes s doc_len).pending = none ∧
    (FusedInitDenotes s doc_len).scratch = ScratchState.empty ∧
    (FusedInitDenotes s doc_len).keyCache = none ∧
    (FusedInitDenotes s doc_len).cacheEnabled =
      decide (keyCacheMinDocument ≤ doc_len) ∧
    FusedBuilderValid S Mem.empty (FusedInitDenotes s doc_len) := by
  let st := FusedInitDenotes s doc_len
  have hvalid : FusedBuilderValid S Mem.empty st := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hs, ?_⟩
      unfold FusedRefs.OwnedBound
      intro o
      change ([] : List ObjId).occurs o +
        ([] : List ObjId).occurs o + rootOccurs none o ≤ s.owned.occurs o
      have hroot : rootOccurs none o = 0 := rfl
      rw [hroot]
      change 0 + 0 + 0 ≤ s.owned.occurs o
      omega
    · show ([] : List (Option ObjId)).length ≤ 0
      decide
    · show 0 ≤ maxUsize
      exact Nat.zero_le maxUsize
    · show ([] : List FusedFrame).length ≤ maxFrames
      exact Nat.zero_le maxFrames
    · intro f hf
      cases hf
    · show ScratchState.empty.WF Mem.empty
      simp [ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      change none = some kc at hkc
      cases hkc
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvalid⟩

/-! ## `Fused.cacheUsable` -/

/-- Source `Fused.cacheUsable`: disabled when the document did not enable the
cache, enabled when no cache has been allocated yet, otherwise the inverse of
the cache's disabled flag. -/
def FusedCacheUsableDenote (st : FusedBuilderState) : Bool :=
  if !st.cacheEnabled then false
  else match st.keyCache with
    | none => true
    | some c => !c.disabled

theorem Fused_cacheUsable_contract {S : Singletons} {m : Mem}
    {st : FusedBuilderState} (hst : FusedBuilderValid S m st) :
    FusedCacheUsableDenote st =
      (if !st.cacheEnabled then false
       else match st.keyCache with
         | none => true
         | some c => !c.disabled) ∧
    (st.cacheEnabled = false → FusedCacheUsableDenote st = false) ∧
    (st.cacheEnabled = true → st.keyCache = none →
      FusedCacheUsableDenote st = true) ∧
    (∀ c, st.cacheEnabled = true → st.keyCache = some c →
      FusedCacheUsableDenote st = !c.disabled) ∧
    FusedBuilderValid S m st := by
  refine ⟨rfl, ?_, ?_, ?_, hst⟩
  · intro h
    simp [FusedCacheUsableDenote, h]
  · intro h hnone
    simp [FusedCacheUsableDenote, h, hnone]
  · intro c h hsome
    simp [FusedCacheUsableDenote, h, hsome]

/-! ## `Fused.begin` and `Fused.beginArray` -/

/-- Source `Fused.begin`: at frame capacity returns `BadTape`, otherwise
records the new frame at the current stack length and increments depth. -/
def FusedBeginDenotes (st : FusedBuilderState) (isObject : Bool) :
    Except Fail FusedBuilderState :=
  if st.frames.length = maxFrames then
    .error Fail.badTape
  else
    .ok { st with
      frames := st.frames ++
        [{ isObject := isObject, start := st.refs.stack.length, failed := false }] }

/-- Source `Fused.beginArray`: `begin(false)`. -/
def FusedBeginArrayDenotes (st : FusedBuilderState) :
    Except Fail FusedBuilderState :=
  FusedBeginDenotes st false

theorem Fused_begin_contract {S : Singletons} {m : Mem}
    {st : FusedBuilderState} (hst : FusedBuilderValid S m st) (isObject : Bool) :
    (st.frames.length = maxFrames →
      FusedBeginDenotes st isObject = .error Fail.badTape ∧
      FusedBuilderValid S m st) ∧
    (st.frames.length < maxFrames →
      ∃ st', FusedBeginDenotes st isObject = .ok st' ∧
        FusedBuilderValid S m st' ∧
        st'.refs = st.refs ∧
        st'.stackCap = st.stackCap ∧
        st'.onHeap = st.onHeap ∧
        st'.pending = st.pending ∧
        st'.scratch = st.scratch ∧
        st'.keyCache = st.keyCache ∧
        st'.cacheEnabled = st.cacheEnabled ∧
        st'.frames = st.frames ++
          [{ isObject := isObject, start := st.refs.stack.length, failed := false }] ∧
        st'.frames.length = st.frames.length + 1 ∧
        st'.frames.take st.frames.length = st.frames) := by
  have hle : st.frames.length ≤ maxFrames := hst.2.2.2.1
  constructor
  · intro heq
    have hden : FusedBeginDenotes st isObject = .error Fail.badTape := by
      unfold FusedBeginDenotes
      rw [if_pos heq]
    exact ⟨hden, hst⟩
  · intro hlt
    let newFrame : FusedFrame :=
      { isObject := isObject, start := st.refs.stack.length, failed := false }
    let st' : FusedBuilderState := { st with frames := st.frames ++ [newFrame] }
    have hden : FusedBeginDenotes st isObject = .ok st' := by
      unfold FusedBeginDenotes
      rw [if_neg (by omega)]
    have hframeLen : (st.frames ++ [newFrame]).length = st.frames.length + 1 := by
      simp
    have hv : FusedBuilderValid S m st' := by
      rcases hst with ⟨hrefs, hstackcap, hmax, hflen, hstart, hscratch, hkc⟩
      refine ⟨hrefs, hstackcap, hmax, ?_, ?_, hscratch, ?_⟩
      · show (st.frames ++ [newFrame]).length ≤ maxFrames
        rw [hframeLen]
        omega
      · intro f hf
        have hf' : f ∈ st.frames ++ [newFrame] := by simpa [st'] using hf
        rcases List.mem_append.mp hf' with hfold | hnew
        · exact hstart f hfold
        · rw [List.mem_singleton] at hnew
          rw [hnew]
          show newFrame.start ≤ st.refs.stack.length
          exact Nat.le_refl _
      · intro kc hkc'
        exact hkc kc (by simpa [st'] using hkc')
    have htake : st'.frames.take st.frames.length = st.frames := by
      show (st.frames ++ [newFrame]).take st.frames.length = st.frames
      exact List.take_left
    refine ⟨st', hden, hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hframeLen, htake⟩

theorem Fused_beginArray_contract {S : Singletons} {m : Mem}
    {st : FusedBuilderState} (hst : FusedBuilderValid S m st) :
    FusedBeginArrayDenotes st = FusedBeginDenotes st false ∧
    (st.frames.length = maxFrames →
      FusedBeginArrayDenotes st = .error Fail.badTape ∧
      FusedBuilderValid S m st) ∧
    (st.frames.length < maxFrames →
      ∃ st', FusedBeginArrayDenotes st = .ok st' ∧
        FusedBuilderValid S m st' ∧
        st'.refs = st.refs ∧
        st'.stackCap = st.stackCap ∧
        st'.onHeap = st.onHeap ∧
        st'.pending = st.pending ∧
        st'.scratch = st.scratch ∧
        st'.keyCache = st.keyCache ∧
        st'.cacheEnabled = st.cacheEnabled ∧
        st'.frames = st.frames ++
          [{ isObject := false, start := st.refs.stack.length, failed := false }] ∧
        st'.frames.length = st.frames.length + 1 ∧
        st'.frames.take st.frames.length = st.frames) := by
  have h := Fused_begin_contract (S := S) (m := m) (st := st) hst false
  refine ⟨rfl, ?_, ?_⟩
  · intro heq
    obtain ⟨hd, hv⟩ := h.1 heq
    exact ⟨hd, hv⟩
  · intro hlt
    obtain ⟨st', hden, hv, hr, hsc, hon, hp, hs, hk, hc, hf, hfl, htake⟩ :=
      h.2 hlt
    exact ⟨st', hden, hv, hr, hsc, hon, hp, hs, hk, hc, hf, hfl, htake⟩

/-! ## `Fused.buildList` and `Fused.buildDict` -/

/-- Source `Fused.buildList`: the active stack range `[start, start+len)`
denotes a `newListFromRefs` construction. -/
def FusedBuildListDenotes (E : Env) (st : FusedBuilderState)
    (start len : Nat) (r : ApiResult) (t : Invocation) : Prop :=
  start + len ≤ st.refs.stack.length ∧
    newListFromRefsDenotes E st.refs.inv
      ((st.refs.stack.drop start).take len) r t

theorem Fused_buildList_contract {S : Singletons} {E : Env} {m : Mem}
    {st : FusedBuilderState} {start len : Nat} {r : ApiResult} {t : Invocation}
    (hL : E.layout.sequence.Assumptions)
    (hst : FusedBuilderValid S m st)
    (hden : FusedBuildListDenotes E st start len r t) :
    start + len ≤ st.refs.stack.length ∧
    Invocation.MultiSafe S t ∧
      ((∃ out e, (listNew E).postErr st.refs.inv
          [.num (fusedStackSlice st start len).length] r out e t) ∨
       ∃ out : List Arg, ∃ l c,
         r = .newRef l ∧ t.heap.lookup l = some c ∧
           c.obj = .list (listSlotChildren (fusedStackSlice st start len)) ∧
           l ∈ t.owned ∧
           (∀ x, t.owned.occurs x =
             st.refs.inv.owned.occurs x -
               (listSlotChildren (fusedStackSlice st start len)).occurs x +
               (if x = l then 1 else 0)) ∧
           PyListSlotLayout E.layout.sequence t l
             (ListSlotImage.ofSlots (fusedStackSlice st start len))) := by
  rcases hden with ⟨hbound, hlistDen⟩
  have hsliceDen : newListFromRefsDenotes E st.refs.inv
      (fusedStackSlice st start len) r t := by
    simpa [fusedStackSlice] using hlistDen
  have hsub : List.Sublist
      (listSlotChildren (fusedStackSlice st start len)) st.refs.stackIds := by
    unfold listSlotChildren FusedRefs.stackIds fusedStackSlice
    exact List.Sublist.filterMap id
      ((List.take_sublist len (List.drop start st.refs.stack)).trans
        (List.drop_sublist start st.refs.stack))
  have hcount : ∀ x,
      (listSlotChildren (fusedStackSlice st start len)).occurs x ≤
        st.refs.inv.owned.occurs x := by
    intro x
    have hb := hst.1.2 x
    unfold FusedRefs.OwnedBound at hb
    have hle := occurs_le_of_sublist_local (o := x) hsub
    omega
  have hcontract := newListFromRefs_contract (S := S) (E := E)
    (s := st.refs.inv) (t := t) (slots := fusedStackSlice st start len)
    (r := r) hL hst.1.1 hcount hsliceDen
  exact ⟨hbound, hcontract.1, hcontract.2⟩

/-- Source `Fused.buildDict`: the active stack range `[start, start+2*pairs)`
denotes a `newDictFromRefs` construction with observable output slots. -/
def FusedBuildDictDenotes (S : Singletons) (E : Env) (st : FusedBuilderState)
    (start pairs : Nat) (r : ApiResult) (t : Invocation)
    (outSlots : List (Option ObjId)) : Prop :=
  start + 2 * pairs ≤ st.refs.stack.length ∧
    newDictFromRefsDenotes S E st.refs.inv
      ((st.refs.stack.drop start).take (2 * pairs)) r t outSlots

theorem Fused_buildDict_contract {S : Singletons} {E : Env} {m : Mem}
    {st : FusedBuilderState} {start pairs : Nat} {r : ApiResult}
    {t : Invocation} {outSlots : List (Option ObjId)}
    (hst : FusedBuilderValid S m st)
    (hden : FusedBuildDictDenotes S E st start pairs r t outSlots) :
    start + 2 * pairs ≤ st.refs.stack.length ∧
    Invocation.MultiSafe S t ∧
      (((∃ out e, (fusedStackSlice st start (2 * pairs)).length / 2 = 0 ∧
          (dictNew E).postErr st.refs.inv [] r out e t ∧
          t.owned = st.refs.inv.owned ∧
          outSlots = fusedStackSlice st start (2 * pairs)) ∨
        (∃ out e, (fusedStackSlice st start (2 * pairs)).length / 2 ≠ 0 ∧
          (dictNewPresized E).postErr st.refs.inv
            [.num (Int.ofNat
              ((fusedStackSlice st start (2 * pairs)).length / 2))] r out e t ∧
          t.owned = st.refs.inv.owned ∧
          outSlots = fusedStackSlice st start (2 * pairs))) ∨
       (∃ sp : DictSlotSplit (fusedStackSlice st start (2 * pairs)),
          ∃ d c es,
            r = .newRef d ∧ t.heap.lookup d = some c ∧ c.obj = .dict es ∧
            t.owned.occurs d = st.refs.inv.owned.occurs d + 1 ∧
            (∀ x, x ≠ d → t.owned.occurs x =
              st.refs.inv.owned.occurs x - (pairIds sp.pairs).occurs x) ∧
            outSlots = clearedSlots sp.pairs sp.tail) ∨
       (∃ sp : DictSlotSplit (fusedStackSlice st start (2 * pairs)),
          ∃ pref rest k v d,
            sp.pairs = pref ++ (k, v) :: rest ∧
            d ∉ st.refs.inv.owned ∧ d ∉ t.owned ∧
            (∀ x, x ≠ d → t.owned.occurs x =
              st.refs.inv.owned.occurs x - (pairIds pref).occurs x) ∧
            k ∈ t.owned ∧ v ∈ t.owned ∧
            (∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned) ∧
            outSlots = clearedPairsSlots pref ++ [some k, some v] ++
              livePairSlots rest ++ sp.tail ∧
            r = .null)) := by
  rcases hden with ⟨hbound, hdictDen⟩
  have hsliceDen : newDictFromRefsDenotes S E st.refs.inv
      (fusedStackSlice st start (2 * pairs)) r t outSlots := by
    simpa [fusedStackSlice] using hdictDen
  have hsub : List.Sublist
      (dictSlotIds (fusedStackSlice st start (2 * pairs))) st.refs.stackIds := by
    unfold dictSlotIds FusedRefs.stackIds fusedStackSlice
    exact List.Sublist.filterMap id
      ((List.take_sublist (2 * pairs) (List.drop start st.refs.stack)).trans
        (List.drop_sublist start st.refs.stack))
  have hcount : ∀ x,
      (dictSlotIds (fusedStackSlice st start (2 * pairs))).occurs x ≤
        st.refs.inv.owned.occurs x := by
    intro x
    have hb := hst.1.2 x
    unfold FusedRefs.OwnedBound at hb
    have hle := occurs_le_of_sublist_local (o := x) hsub
    omega
  have hcontract := newDictFromRefs_contract (S := S) (E := E)
    (s := st.refs.inv) (t := t)
    (slots := fusedStackSlice st start (2 * pairs))
    (outSlots := outSlots) (r := r) hst.1.1 hcount hsliceDen
  exact ⟨hbound, hcontract.1, hcontract.2⟩

/-! ## Non-vacuity witnesses -/

private theorem fusedSampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem fusedInitValid (doc_len : Nat) :
    FusedBuilderValid sampleSingletons Mem.empty
      (FusedInitDenotes sampleInvocation doc_len) := by
  have h := Fused_init_contract (S := sampleSingletons)
    (s := sampleInvocation) (doc_len := doc_len) fusedSampleMultiSafe
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hvalid⟩
  exact hvalid

/-- A concrete simple stack state: one owned stack slot `some 3`, capacity one,
inline storage, no frames, empty scratch and no key cache. -/
@[reducible] def fusedControlStackState : FusedBuilderState :=
  { refs := { inv := sampleInvocation, cache := [], stack := [some 3], root := none }
    stackCap := 1
    onHeap := false
    frames := []
    pending := none
    scratch := ScratchState.empty
    keyCache := none
    cacheEnabled := true }

private theorem fusedControlStackState_valid :
    FusedBuilderValid sampleSingletons Mem.empty fusedControlStackState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fusedSampleMultiSafe, ?_⟩
    unfold FusedRefs.OwnedBound
    intro o
    change ([] : List ObjId).occurs o +
        ([3] : List ObjId).occurs o + rootOccurs none o ≤
      ([3] : List ObjId).occurs o
    have hroot : rootOccurs none o = 0 := rfl
    rw [hroot]
    change 0 + ([3] : List ObjId).occurs o + 0 ≤
      ([3] : List ObjId).occurs o
    omega
  · show ([some 3] : List (Option ObjId)).length ≤ 1
    decide
  · show 1 ≤ maxUsize
    decide
  · show ([] : List FusedFrame).length ≤ maxFrames
    exact Nat.zero_le maxFrames
  · intro f hf
    cases hf
  · show ScratchState.empty.WF Mem.empty
    simp [ScratchState.WF, ScratchState.empty]
  · intro kc hkc
    change none = some kc at hkc
    cases hkc

@[reducible] def sampleDisabledKeyCache : KeyCacheState :=
  { slots := List.replicate keyCacheSlots none
    used := 0
    missStreak := 0
    disabled := true }

private theorem replicate_length_fused {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem replicate_none_filterMap_fused (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap
        (fun s => Option.map KeyEntry.obj s) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem replicate_none_id_filterMap_fused (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem sampleDisabledKeyCache_inv :
    KeyCacheState.Inv sampleInvocation sampleDisabledKeyCache := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (List.replicate keyCacheSlots (none : Option KeyEntry)).length =
      keyCacheSlots
    exact replicate_length_fused keyCacheSlots none
  · show (0 : Nat) ≤ keyCacheMaxLoad
    decide
  · show (0 : Nat) ≤ (List.replicate keyCacheSlots
      (none : Option KeyEntry)).length
    rw [replicate_length_fused]
    exact Nat.zero_le _
  · show (0 : Nat) = (sampleDisabledKeyCache.occupied)
    unfold KeyCacheState.occupied
    change 0 = ((List.replicate keyCacheSlots (none : Option KeyEntry)).filterMap id).length
    rw [replicate_none_id_filterMap_fused]
    rfl
  · unfold KeyCacheState.OwnedBound KeyCacheState.ids
    rw [replicate_none_filterMap_fused]
    intro o
    change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
    change 0 ≤ sampleInvocation.owned.occurs o
    omega

@[reducible] def fusedDisabledCacheState : FusedBuilderState :=
  { (FusedInitDenotes sampleInvocation keyCacheMinDocument) with
      keyCache := some sampleDisabledKeyCache }

private theorem fusedDisabledCacheState_valid :
    FusedBuilderValid sampleSingletons Mem.empty fusedDisabledCacheState := by
  have h := fusedInitValid keyCacheMinDocument
  rcases h with ⟨hrefs, hstack, hmax, hflen, hstart, hscratch, hkc⟩
  refine ⟨hrefs, hstack, hmax, hflen, hstart, hscratch, ?_⟩
  intro kc hkc'
  change some sampleDisabledKeyCache = some kc at hkc'
  injection hkc' with hk
  subst kc
  exact sampleDisabledKeyCache_inv

theorem witness_Fused_init :
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).refs.inv = sampleInvocation ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).refs.cache = [] ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).refs.stack = [] ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).refs.root = none ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).stackCap = 0 ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).onHeap = false ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).frames = [] ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).pending = none ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).scratch =
      ScratchState.empty ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).keyCache = none ∧
    (FusedInitDenotes sampleInvocation keyCacheMinDocument).cacheEnabled = true ∧
    FusedBuilderValid sampleSingletons Mem.empty
      (FusedInitDenotes sampleInvocation keyCacheMinDocument) := by
  have h := Fused_init_contract (S := sampleSingletons)
    (s := sampleInvocation) (doc_len := keyCacheMinDocument)
    fusedSampleMultiSafe
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, h12⟩
  have ht : decide (keyCacheMinDocument ≤ keyCacheMinDocument) = true := by
    decide
  rw [h11, ht]

theorem witness_Fused_cacheUsable :
    FusedCacheUsableDenote (FusedInitDenotes sampleInvocation 0) = false ∧
    FusedCacheUsableDenote
        (FusedInitDenotes sampleInvocation keyCacheMinDocument) = true ∧
    FusedCacheUsableDenote fusedDisabledCacheState = false ∧
    FusedBuilderValid sampleSingletons Mem.empty
      (FusedInitDenotes sampleInvocation 0) := by
  have hvalid0 := fusedInitValid 0
  have hfalse : (FusedInitDenotes sampleInvocation 0).cacheEnabled = false := by
    decide
  have hc0 := Fused_cacheUsable_contract (S := sampleSingletons)
    (m := Mem.empty) (st := FusedInitDenotes sampleInvocation 0) hvalid0
  rcases hc0 with ⟨_, hc0False, _, _, _⟩
  have hz : FusedCacheUsableDenote (FusedInitDenotes sampleInvocation 0) = false :=
    hc0False hfalse
  have hvalidBig := fusedInitValid keyCacheMinDocument
  have htrue : (FusedInitDenotes sampleInvocation keyCacheMinDocument).cacheEnabled =
      true := by
    decide
  have hcBig := Fused_cacheUsable_contract (S := sampleSingletons)
    (m := Mem.empty) (st := FusedInitDenotes sampleInvocation keyCacheMinDocument)
    hvalidBig
  rcases hcBig with ⟨_, _, hcBigTrue, _, _⟩
  have hone : FusedCacheUsableDenote
      (FusedInitDenotes sampleInvocation keyCacheMinDocument) = true :=
    hcBigTrue htrue rfl
  have hvalidDis := fusedDisabledCacheState_valid
  have htrueDis : fusedDisabledCacheState.cacheEnabled = true := by
    decide
  have hsomeDis : fusedDisabledCacheState.keyCache = some sampleDisabledKeyCache :=
    rfl
  have hcDis := Fused_cacheUsable_contract (S := sampleSingletons)
    (m := Mem.empty) (st := fusedDisabledCacheState) hvalidDis
  rcases hcDis with ⟨_, _, _, hcDisSome, _⟩
  have hzDis : FusedCacheUsableDenote fusedDisabledCacheState =
      !sampleDisabledKeyCache.disabled :=
    hcDisSome sampleDisabledKeyCache htrueDis hsomeDis
  have hzDisFalse : FusedCacheUsableDenote fusedDisabledCacheState = false := by
    simpa [sampleDisabledKeyCache] using hzDis
  exact ⟨hz, hone, hzDisFalse, hvalid0⟩

private def fusedBeginSample : FusedBuilderState :=
  FusedInitDenotes sampleInvocation 0

theorem witness_Fused_begin :
    ∃ st', FusedBeginDenotes fusedBeginSample true = .ok st' ∧
      FusedBuilderValid sampleSingletons Mem.empty st' ∧
      st'.frames = [{ isObject := true, start := 0, failed := false }] ∧
      st'.frames.length = 1 ∧
      st'.refs = fusedBeginSample.refs ∧
      st'.refs.stack = [] ∧
      st'.refs.root = none := by
  have hvalid : FusedBuilderValid sampleSingletons Mem.empty fusedBeginSample :=
    fusedInitValid 0
  have hlt : fusedBeginSample.frames.length < maxFrames := by
    simp [fusedBeginSample, FusedInitDenotes, maxFrames]
  have h := Fused_begin_contract (S := sampleSingletons) (m := Mem.empty)
    (st := fusedBeginSample) hvalid true
  rcases h with ⟨_, hsucc⟩
  obtain ⟨st', hden, hv, hrefs, _, _, _, _, _, _, hframes, hlen, _htake⟩ :=
    hsucc hlt
  refine ⟨st', hden, hv, ?_, ?_, hrefs, ?_, ?_⟩
  · rw [hframes]
    simp [fusedBeginSample, FusedInitDenotes]
  · rw [hlen]
    simp [fusedBeginSample, FusedInitDenotes]
  · rw [hrefs]
    simp [fusedBeginSample, FusedInitDenotes]
  · rw [hrefs]
    simp [fusedBeginSample, FusedInitDenotes]

theorem witness_Fused_beginArray :
    ∃ st', FusedBeginArrayDenotes fusedBeginSample = .ok st' ∧
      FusedBuilderValid sampleSingletons Mem.empty st' ∧
      st'.frames = [{ isObject := false, start := 0, failed := false }] ∧
      st'.frames.length = 1 ∧
      st'.refs = fusedBeginSample.refs ∧
      st'.refs.root = none := by
  have hvalid : FusedBuilderValid sampleSingletons Mem.empty fusedBeginSample :=
    fusedInitValid 0
  have hlt : fusedBeginSample.frames.length < maxFrames := by
    simp [fusedBeginSample, FusedInitDenotes, maxFrames]
  have h := Fused_beginArray_contract (S := sampleSingletons) (m := Mem.empty)
    (st := fusedBeginSample) hvalid
  rcases h with ⟨_, _, hsucc⟩
  obtain ⟨st', hden, hv, hrefs, _, _, _, _, _, _, hframes, hlen, _htake⟩ :=
    hsucc hlt
  refine ⟨st', hden, hv, ?_, ?_, hrefs, ?_⟩
  · rw [hframes]
    simp [fusedBeginSample, FusedInitDenotes]
  · rw [hlen]
    simp [fusedBeginSample, FusedInitDenotes]
  · rw [hrefs]
    simp [fusedBeginSample, FusedInitDenotes]

private theorem fusedListNew_postOk_empty :
    (listNew dictEnv).postOk sampleInvocation [.num 0] (.newRef 9) []
      (sampleInvocation.alloc 9 (.list [])) := by
  unfold listNew
  dsimp only
  refine ⟨⟨9, rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · decide
  · decide
  · decide

private theorem fusedNewListFromRefsDenotes_empty :
    newListFromRefsDenotes dictEnv sampleInvocation []
      (.newRef 9) (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) := by
  right
  refine ⟨[], 9, sampleInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · exact fusedListNew_postOk_empty
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl, ?_⟩
    · unfold Invocation.alloc
      have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
      rw [Heap.lookup_append_of_none
        (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
      simp
    · decide
  · simp [listSlotChildren]

private theorem sampleInvocation_alloc_owned_occurs_9 (obj : PyObject) :
    (sampleInvocation.alloc 9 obj).owned.occurs 9 = 1 := by
  change (9 :: sampleInvocation.owned).occurs 9 = 1
  rw [List.occurs_cons, if_pos rfl]
  have hz : sampleInvocation.owned.occurs 9 = 0 := by
    change ([3] : List ObjId).occurs 9 = 0
    decide
  rw [hz]

theorem witness_Fused_buildList_empty :
    FusedBuildListDenotes dictEnv fusedControlStackState 0 0 (.newRef 9)
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) ∧
      Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []).owned.occurs 9 = 1 := by
  have hden : FusedBuildListDenotes dictEnv fusedControlStackState 0 0
      (.newRef 9) (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) := by
    refine ⟨?_, ?_⟩
    · simp [fusedControlStackState]
    · simpa [fusedControlStackState] using fusedNewListFromRefsDenotes_empty
  have h := Fused_buildList_contract (S := sampleSingletons) (E := dictEnv)
    (m := Mem.empty) (st := fusedControlStackState) (start := 0) (len := 0)
    (r := .newRef 9)
    (t := listInstall (sampleInvocation.alloc 9 (.list [])) 9 [])
    (by decide : dictEnv.layout.sequence.Assumptions)
    fusedControlStackState_valid hden
  refine ⟨hden, h.2.1, ?_⟩
  change (sampleInvocation.alloc 9 (.list [])).owned.occurs 9 = 1
  exact sampleInvocation_alloc_owned_occurs_9 _

private theorem fusedDictNew_postOk_empty :
    (dictNew dictEnv).postOk sampleInvocation [] (.newRef 9) []
      (sampleInvocation.alloc 9 (.dict [])) := by
  unfold dictNew
  dsimp only
  refine ⟨⟨9, rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · decide
  · decide
  · decide

private theorem fusedNewDictFromRefsDenotes_empty :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation []
      (.newRef 9) (sampleInvocation.alloc 9 (.dict [])) [] := by
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9,
    sampleInvocation.alloc 9 (.dict []), sampleInvocation.alloc 9 (.dict []), [],
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], fusedDictNew_postOk_empty⟩, rfl, ?_, ?_⟩
    · decide
    · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
      simp [sampleInvocation, Invocation.alloc, Heap.lookup]
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil _
  · simp [clearedSlots, clearedPairsSlots]

theorem witness_Fused_buildDict_empty :
    FusedBuildDictDenotes sampleSingletons dictEnv fusedControlStackState
        0 0 (.newRef 9) (sampleInvocation.alloc 9 (.dict [])) [] ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.dict [])) ∧
      (sampleInvocation.alloc 9 (.dict [])).owned.occurs 9 = 1 := by
  have hden : FusedBuildDictDenotes sampleSingletons dictEnv
      fusedControlStackState 0 0 (.newRef 9)
      (sampleInvocation.alloc 9 (.dict [])) [] := by
    refine ⟨?_, ?_⟩
    · simp [fusedControlStackState]
    · simpa [fusedControlStackState] using fusedNewDictFromRefsDenotes_empty
  have h := Fused_buildDict_contract (S := sampleSingletons) (E := dictEnv)
    (m := Mem.empty) (st := fusedControlStackState) (start := 0) (pairs := 0)
    (r := .newRef 9) (t := sampleInvocation.alloc 9 (.dict []))
    (outSlots := []) fusedControlStackState_valid hden
  exact ⟨hden, h.2.1, sampleInvocation_alloc_owned_occurs_9 _⟩

/-! ## Axiom census -/

#print axioms maxFrames
#print axioms fusedInlineNodes
#print axioms keyCacheMinDocument
#print axioms keyCacheSlots
#print axioms keyCacheMaxLoad
#print axioms FusedFrame
#print axioms KeyEntry
#print axioms KeyCacheState
#print axioms KeyCacheState.ids
#print axioms KeyCacheState.OwnedBound
#print axioms KeyCacheState.Inv
#print axioms FusedBuilderState
#print axioms FusedAggregate
#print axioms FusedBuilderState.toSourceAggregate
#print axioms Fused_init_sourceAggregate
#print axioms fusedStackSlice
#print axioms FusedBuilderValid
#print axioms FusedInitDenotes
#print axioms Fused_init_contract
#print axioms FusedCacheUsableDenote
#print axioms Fused_cacheUsable_contract
#print axioms FusedBeginDenotes
#print axioms FusedBeginArrayDenotes
#print axioms Fused_begin_contract
#print axioms Fused_beginArray_contract
#print axioms FusedBuildListDenotes
#print axioms Fused_buildList_contract
#print axioms FusedBuildDictDenotes
#print axioms Fused_buildDict_contract
#print axioms fusedControlStackState
#print axioms sampleDisabledKeyCache
#print axioms fusedDisabledCacheState
#print axioms witness_Fused_init
#print axioms witness_Fused_cacheUsable
#print axioms witness_Fused_begin
#print axioms witness_Fused_beginArray
#print axioms witness_Fused_buildList_empty
#print axioms witness_Fused_buildDict_empty

end Zjson.MemoryBridge
