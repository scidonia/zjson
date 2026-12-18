/-
Non-vacuity witnesses for the key-cache-aware `Fused.end` post-state data and
the total container-close adapters.

Every witness runs on a concrete `ParserState` whose key cache holds the
nonempty id list `[3]`, and whose derived invocation owns object `3` twice.
The branch witnesses cover `depthBad`, `frameMismatch`, `oddObject`,
`frameFailed`, `listOk`, `listFail`, `dictOk`, `dictFail`, and the
`noMemory` push failure; the adapter witness instantiates the chosen
`endArrayAdapter` on a source-inhabited list-close state.
-/
import Zjson.ParserProof.FusedRefinement.ParserEndPostData
import Zjson.ParserProof.FusedRefinement.ParserEndAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserPrereqWitnesses
import Zjson.ParserProof.FusedRefinement.KeyCacheSource
import Zjson.MemoryBridge.FusedDomEndContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Nonempty key-cache fixtures -/

/-- The invocation obtained by retaining object `3` in the cached model. -/
@[reducible] def endWitnessInvocation : Invocation :=
  sampleInvocation.retainCachedModel 3

/-- The key cache holding a single entry at slot `0x61` for object `3`. -/
@[reducible] def endWitnessCache : GlobalKeyCache :=
  keyCacheSetSingle initialKeyCache 0x61 3

/-- Inline fused-builder sink over `endWitnessInvocation`. -/
def endWitnessSink (stack : List (Option ObjId)) (frames : List FusedFrame) :
    FusedDomState :=
  { base :=
      { refs := { inv := endWitnessInvocation, cache := [], stack := stack,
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

/-- Parser state fixture over an empty document and `endWitnessCache`. -/
def endWitnessParser (sink : FusedDomState) : ParserState :=
  { doc := ByteString.literal [], n := 0, i := 0, snk := sink, mem := Mem.empty,
    sawHigh := false, refusal := { reason := 0, offset := 0, depth := false },
    cacheOn := false, keyCache := endWitnessCache }

/-! ## Key-cache facts -/

private theorem endWitness_replicate_filterMap_of_none {α : Type}
    (f : α → Option ObjId) (d : α) (n : Nat) (hd : f d = none) :
    (List.replicate n d).filterMap f = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate, List.filterMap, hd, ih]

private theorem endWitness_filterMap_setAt_replicate {α : Type}
    (f : α → Option ObjId) (d v : α) (n i : Nat) (hd : f d = none) :
    (keyCacheSetAt (List.replicate n d) i v).filterMap f =
      if i < n then (f v).toList else [] := by
  induction n generalizing i with
  | zero =>
      cases i <;> simp [keyCacheSetAt, List.replicate]
  | succ n ih =>
      cases i with
      | zero =>
          cases hfv : f v with
          | none =>
              simp [keyCacheSetAt, List.replicate, List.filterMap, hd, hfv,
                endWitness_replicate_filterMap_of_none f d n hd]
          | some b =>
              simp [keyCacheSetAt, List.replicate, List.filterMap, hd, hfv,
                endWitness_replicate_filterMap_of_none f d n hd]
      | succ k =>
          simp only [keyCacheSetAt, List.replicate]
          rw [List.filterMap_cons]
          simp [hd, ih k, Nat.succ_lt_succ_iff]

private theorem endWitness_initial_single_getD :
    initialKeyCache.single.getD (0x61 : Nat) none = none := by
  unfold initialKeyCache
  rw [List.getD_eq_getElem?_getD]
  simp [keyCacheSingleLen, List.getElem?_replicate]

theorem endWitnessCache_ids : endWitnessCache.ids = [3] := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
    endWitnessCache keyCacheSetSingle initialKeyCache
  have htable :
      (List.replicate keyCacheSlots emptyKeyCacheSlot).filterMap
        KeyCacheSlot.objId = [] :=
    endWitness_replicate_filterMap_of_none KeyCacheSlot.objId
      emptyKeyCacheSlot keyCacheSlots rfl
  have hsingle :
      (keyCacheSetAt (List.replicate keyCacheSingleLen none) (0x61 : Nat)
        (some 3)).filterMap id = [3] := by
    rw [endWitness_filterMap_setAt_replicate (f := id)
      (d := (none : Option ObjId)) (v := some 3)
      (n := keyCacheSingleLen) (i := (0x61 : Nat)) rfl]
    simp [keyCacheSingleLen]
  simp [htable, hsingle]

private theorem endWitnessCache_store_eq :
    keyCacheStore initialKeyCache sampleInvocation [0x61] 1 3 =
      (endWitnessCache, endWitnessInvocation) := by
  unfold keyCacheStore endWitnessCache endWitnessInvocation
  have hgate : ¬ (initialKeyCache.enabled = false ∨ keyCacheMaxLen < 1) := by
    simp [initialKeyCache, keyCacheMaxLen]
  rw [if_neg hgate]
  have hb : (0x61 : UInt8).toNat < 128 := by decide
  have hb97 : (0x61 : UInt8).toNat = 97 := by decide
  have hold : initialKeyCache.single.getD 97 none = none := by
    rw [← hb97]
    exact endWitness_initial_single_getD
  have hold' : initialKeyCache.single[97]?.getD none = none := by
    rw [← List.getD_eq_getElem?_getD]
    exact hold
  dsimp only
  simp [hb, hb97, hold']

private theorem endWitnessCache_valid :
    KeyCacheValid sampleSingletons endWitnessCache endWitnessInvocation := by
  have hpost := keyCacheStore_contract (S := sampleSingletons)
    (kc := initialKeyCache) (inv := sampleInvocation)
    (bytes := [0x61]) (len := 1) (obj := 3)
    (initialKeyCache_valid sampleSingletons witness_sampleInvocation_multiSafe)
    (by decide)
    (by intro _ _; decide)
    (by intro _ _; decide)
  unfold KeyCacheStorePost at hpost
  rw [endWitnessCache_store_eq] at hpost
  exact hpost.1

private theorem endWitnessInvocation_multiSafe :
    Invocation.MultiSafe sampleSingletons endWitnessInvocation := by
  have h := (retainCachedModel_multiSafe (S := sampleSingletons)
    (s := sampleInvocation) (o := 3) witness_sampleInvocation_multiSafe
    (by decide)).1
  simpa [endWitnessInvocation] using h

private theorem endWitnessInvocation_owned_eq :
    endWitnessInvocation.owned = [3, 3] := by
  unfold endWitnessInvocation Invocation.retainCachedModel
  have hl : sampleInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 1, immortal := false } := rfl
  rw [hl]
  dsimp only
  simp [Invocation.acquire, sampleInvocation]

private theorem endWitnessInvocation_owned3 :
    endWitnessInvocation.owned.occurs 3 = 2 := by
  have h := (retainCachedModel_multiSafe (S := sampleSingletons)
    (s := sampleInvocation) (o := 3) witness_sampleInvocation_multiSafe
    (by decide)).2
  have h0 : sampleInvocation.owned.occurs 3 = 1 := by decide
  rw [h0] at h
  simpa [endWitnessInvocation] using h

theorem witnessEndCache_facts :
    endWitnessCache.ids = [3] ∧
      KeyCacheValid sampleSingletons endWitnessCache endWitnessInvocation ∧
      Invocation.MultiSafe sampleSingletons endWitnessInvocation ∧
      endWitnessInvocation.owned.occurs 3 = 2 :=
  ⟨endWitnessCache_ids, endWitnessCache_valid,
    endWitnessInvocation_multiSafe, endWitnessInvocation_owned3⟩

private theorem endWitnessInvocation_heap3 :
    endWitnessInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 2, immortal := false } := by
  unfold endWitnessInvocation Invocation.retainCachedModel
  have hl : sampleInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 1, immortal := false } := rfl
  rw [hl]
  dsimp only
  simp [Invocation.acquire, Heap.incRef, Heap.modify, sampleInvocation,
    sampleHeap, Heap.lookup]

private theorem endWitnessInvocation_err3 :
    (3 : ObjId) ∉ endWitnessInvocation.errRefs := by
  unfold endWitnessInvocation Invocation.retainCachedModel
  have hl : sampleInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 1, immortal := false } := rfl
  rw [hl]
  dsimp only
  simp [Invocation.acquire, sampleInvocation, Invocation.errRefs]

@[reducible] def endWitnessReleaseWord : RefcountWord :=
  { low := 2, high := 0 }

private theorem endWitnessReleaseWordMatches_3 :
    ReleaseWordMatches endWitnessReleaseWord
      { obj := .list [1, 7], refcnt := 2, immortal := false } := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show (2 : Nat) < refcountLaneModulus
      decide
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro h
      simp at h
    · intro _
      exact ⟨rfl, by decide, rfl⟩
  · intro _
    show (2 : Nat) < 2 ^ 31
    decide

private theorem endWitnessReleaseReady_3 :
    ReleaseReady endWitnessInvocation (rangeIds [some 3] 0 1) := by
  constructor
  · intro o ho
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    exact endWitnessInvocation_err3
  · intro o ho c hc
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    have hcEq : c = { obj := .list [1, 7], refcnt := 2, immortal := false } := by
      have hl := endWitnessInvocation_heap3
      rw [hl] at hc
      injection hc with h
      exact h.symm
    subst hcEq
    exact ⟨endWitnessReleaseWord, endWitnessReleaseWordMatches_3⟩

/-! ## Sink and parser invariants -/

private theorem endWitness_trackedOccurs_eq (stack : List (Option ObjId))
    (frames : List FusedFrame) (o : ObjId) :
    (endWitnessSink stack frames).trackedOccurs o =
      (stack.filterMap id).occurs o := by
  rw [parserDom_trackedOccurs_eq_components]
  simp [endWitnessSink, FusedRefs.stackIds, rootOccurs, Option.toList_none,
    List.occurs]

private theorem endWitnessSink_inv (stack : List (Option ObjId))
    (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      endWitnessInvocation.owned.occurs o)
    (hlen : stack.length ≤ fusedInlineNodes)
    (hflen : frames.length ≤ maxFrames)
    (hstarts : ∀ f ∈ frames, f.start ≤ stack.length)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·)) :
    FusedDomInv sampleSingletons Mem.empty (endWitnessSink stack frames) := by
  refine ⟨Mem.empty_WF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨endWitnessInvocation_multiSafe, ?_⟩, ?_, ?_, hflen, hstarts, ?_, ?_⟩
    · intro o
      have hb := hbound o
      change ([] : List ObjId).occurs o + (stack.filterMap id).occurs o +
        rootOccurs (none : Option ObjId) o ≤ endWitnessInvocation.owned.occurs o
      unfold rootOccurs
      rw [Option.toList_none]
      change ([] : List ObjId).occurs o + (stack.filterMap id).occurs o +
        ([] : List ObjId).occurs o ≤ endWitnessInvocation.owned.occurs o
      simpa [parserDom_occurs_nil] using hb
    · simpa [endWitnessSink] using hlen
    · show fusedInlineNodes ≤ maxUsize
      decide
    · show ScratchState.empty.WF Mem.empty
      simp [ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      simp [endWitnessSink] at hkc
  · simpa [endWitnessSink] using hord
  · intro hon
    simp [endWitnessSink] at hon
  · intro _
    exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [endWitnessSink]
    · intro kc hkc
      simp [endWitnessSink] at hkc
  · rfl
  · intro o
    rw [endWitness_trackedOccurs_eq]
    exact hbound o
  · intro sp cp hsp hcp
    simp [endWitnessSink] at hsp
  · intro sp q hsp hq
    simp [endWitnessSink] at hsp
  · intro cp q hcp hq
    simp [endWitnessSink] at hcp

private theorem endWitnessParser_inv (sink : FusedDomState)
    (hdom : FusedDomInv sampleSingletons Mem.empty sink)
    (hinvEq : sink.base.refs.inv = endWitnessInvocation)
    (hcomb : ∀ o, sink.trackedOccurs o +
      endWitnessCache.ids.occurs o ≤ sink.base.refs.inv.owned.occurs o) :
    ParserInv sampleSingletons (endWitnessParser sink) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) ≤ 0
    decide
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · show (0 : Nat) ≤ 0
      decide
    · intro hd
      cases hd
  · show FusedDomInv sampleSingletons Mem.empty sink
    exact hdom
  · show KeyCacheValid sampleSingletons endWitnessCache sink.base.refs.inv
    rw [hinvEq]
    exact endWitnessCache_valid
  · intro o
    show sink.trackedOccurs o + endWitnessCache.ids.occurs o ≤
      sink.base.refs.inv.owned.occurs o
    exact hcomb o

private theorem endWitnessSink_parserInv (stack : List (Option ObjId))
    (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      endWitnessInvocation.owned.occurs o)
    (hlen : stack.length ≤ fusedInlineNodes)
    (hflen : frames.length ≤ maxFrames)
    (hstarts : ∀ f ∈ frames, f.start ≤ stack.length)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·))
    (hcomb : ∀ o, (endWitnessSink stack frames).trackedOccurs o +
      endWitnessCache.ids.occurs o ≤
      (endWitnessSink stack frames).base.refs.inv.owned.occurs o) :
    ParserInv sampleSingletons (endWitnessParser (endWitnessSink stack frames)) :=
  endWitnessParser_inv (endWitnessSink stack frames)
    (endWitnessSink_inv stack frames hbound hlen hflen hstarts hord) rfl hcomb

private theorem endWitness_empty_bound (o : ObjId) :
    (([] : List (Option ObjId)).filterMap id).occurs o ≤
      endWitnessInvocation.owned.occurs o := by
  rw [endWitnessInvocation_owned_eq]
  change ([] : List ObjId).occurs o ≤ ([3, 3] : List ObjId).occurs o
  rw [parserDom_occurs_nil]
  exact Nat.zero_le _

private theorem endWitness_one_slot_bound (o : ObjId) :
    (([some 3] : List (Option ObjId)).filterMap id).occurs o ≤
      endWitnessInvocation.owned.occurs o := by
  rw [endWitnessInvocation_owned_eq]
  change ([3] : List ObjId).occurs o ≤ ([3, 3] : List ObjId).occurs o
  by_cases h : o = 3
  · subst h
    decide
  · have hnot : o ∉ ([3] : List ObjId) := by
      intro hm
      simp only [List.mem_singleton] at hm
      exact h hm
    rw [List.occurs_eq_zero_of_not_mem hnot]
    exact Nat.zero_le _

private theorem endWitness_cache_bound (o : ObjId) :
    endWitnessCache.ids.occurs o ≤ endWitnessInvocation.owned.occurs o := by
  rw [endWitnessCache_ids, endWitnessInvocation_owned_eq]
  change ([3] : List ObjId).occurs o ≤ ([3, 3] : List ObjId).occurs o
  by_cases h : o = 3
  · subst h
    decide
  · have hnot : o ∉ ([3] : List ObjId) := by
      intro hm
      simp only [List.mem_singleton] at hm
      exact h hm
    rw [List.occurs_eq_zero_of_not_mem hnot]
    exact Nat.zero_le _

private theorem endWitness_empty_combined (frames : List FusedFrame) (o : ObjId) :
    (endWitnessSink [] frames).trackedOccurs o +
      endWitnessCache.ids.occurs o ≤
      (endWitnessSink [] frames).base.refs.inv.owned.occurs o := by
  rw [endWitness_trackedOccurs_eq]
  change ([] : List ObjId).occurs o + endWitnessCache.ids.occurs o ≤
    endWitnessInvocation.owned.occurs o
  rw [parserDom_occurs_nil, Nat.zero_add]
  exact endWitness_cache_bound o

private theorem endWitness_one_combined (frames : List FusedFrame) (o : ObjId) :
    (endWitnessSink [some 3] frames).trackedOccurs o +
      endWitnessCache.ids.occurs o ≤
      (endWitnessSink [some 3] frames).base.refs.inv.owned.occurs o := by
  rw [endWitness_trackedOccurs_eq]
  change ([3] : List ObjId).occurs o + endWitnessCache.ids.occurs o ≤
    endWitnessInvocation.owned.occurs o
  rw [endWitnessCache_ids, endWitnessInvocation_owned_eq]
  change ([3] : List ObjId).occurs o + ([3] : List ObjId).occurs o ≤
    ([3, 3] : List ObjId).occurs o
  by_cases h : o = 3
  · subst h
    decide
  · have hnot : o ∉ ([3] : List ObjId) := by
      intro hm
      simp only [List.mem_singleton] at hm
      exact h hm
    rw [List.occurs_eq_zero_of_not_mem hnot, Nat.add_zero]
    exact Nat.zero_le _

private theorem endWitness_replicate_none_filterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, List.filterMap, ih]

private theorem endWitness_replicate_length (α : Type) (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

@[reducible] def endWitnessFullNoneStack : List (Option ObjId) :=
  List.replicate fusedInlineNodes none

private theorem endWitness_full_combined (frames : List FusedFrame) (o : ObjId) :
    (endWitnessSink endWitnessFullNoneStack frames).trackedOccurs o +
      endWitnessCache.ids.occurs o ≤
      (endWitnessSink endWitnessFullNoneStack frames).base.refs.inv.owned.occurs o := by
  rw [endWitness_trackedOccurs_eq]
  change (endWitnessFullNoneStack.filterMap id).occurs o +
    endWitnessCache.ids.occurs o ≤ endWitnessInvocation.owned.occurs o
  rw [endWitnessFullNoneStack, endWitness_replicate_none_filterMap,
    parserDom_occurs_nil, Nat.zero_add]
  exact endWitness_cache_bound o

/-! ## Frames and state fixtures -/

@[reducible] def endWitnessParent : FusedFrame :=
  { isObject := false, start := 0, failed := false }

@[reducible] def endWitnessArrayChild : FusedFrame :=
  { isObject := false, start := 0, failed := false }

@[reducible] def endWitnessObjectChild : FusedFrame :=
  { isObject := true, start := 0, failed := false }

@[reducible] def endWitnessFailedChild : FusedFrame :=
  { isObject := false, start := 0, failed := true }

@[reducible] def endWitnessDictChild : FusedFrame :=
  { isObject := true, start := 0, failed := false }

@[reducible] def endWitnessParentAt64 : FusedFrame :=
  { isObject := false, start := fusedInlineNodes, failed := false }

@[reducible] def endWitnessFailedChildAt64 : FusedFrame :=
  { isObject := false, start := fusedInlineNodes, failed := true }

@[reducible] def endWitnessDepthParser : ParserState :=
  endWitnessParser (endWitnessSink [] [])

@[reducible] def endWitnessMismatchParser : ParserState :=
  endWitnessParser (endWitnessSink [some 3]
    [endWitnessParent, endWitnessObjectChild])

@[reducible] def endWitnessOddParser : ParserState :=
  endWitnessParser (endWitnessSink [some 3]
    [endWitnessParent, endWitnessObjectChild])

@[reducible] def endWitnessFailedSink : FusedDomState :=
  endWitnessSink [some 3] [endWitnessParent, endWitnessFailedChild]

@[reducible] def endWitnessFailedParser : ParserState :=
  endWitnessParser endWitnessFailedSink

@[reducible] def endWitnessFailedFinal : FusedDomState :=
  (fusedReleaseTruncate (popLastFrame endWitnessFailedSink) 0 1).pushStack none

@[reducible] def endWitnessArrayOkSink : FusedDomState :=
  endWitnessSink [some 3] [endWitnessParent, endWitnessArrayChild]

@[reducible] def endWitnessArrayOkParser : ParserState :=
  endWitnessParser endWitnessArrayOkSink

@[reducible] def endWitnessListBuildInv : Invocation :=
  listInstall (endWitnessInvocation.alloc 9 (.list [])) 9 [some 3]

@[reducible] def endWitnessArrayOkFinal : FusedDomState :=
  (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
    endWitnessListBuildInv 0).pushStack (some 9)

@[reducible] def endWitnessListFailSink : FusedDomState :=
  endWitnessSink [some 3] [endWitnessParent, endWitnessArrayChild]

@[reducible] def endWitnessListFailParser : ParserState :=
  endWitnessParser endWitnessListFailSink

@[reducible] def endWitnessListFailT : Invocation :=
  endWitnessInvocation.raise ⟨.memory, "PyList_New", none, none⟩

@[reducible] def endWitnessListFailFinal : FusedDomState :=
  (fusedReleaseTruncate
    (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
    0 1).pushStack none

@[reducible] def endWitnessDictSink : FusedDomState :=
  endWitnessSink [] [endWitnessParent, endWitnessDictChild]

@[reducible] def endWitnessDictOkParser : ParserState :=
  endWitnessParser endWitnessDictSink

@[reducible] def endWitnessDictBuildInv : Invocation :=
  endWitnessInvocation.alloc 9 (.dict [])

@[reducible] def endWitnessDictOkFinal : FusedDomState :=
  (fusedBuildPre (popLastFrame endWitnessDictSink)
    endWitnessDictBuildInv 0).pushStack (some 9)

@[reducible] def endWitnessDictFailParser : ParserState :=
  endWitnessParser endWitnessDictSink

@[reducible] def endWitnessDictFailT : Invocation :=
  endWitnessInvocation.raise ⟨.memory, "PyDict_New", none, none⟩

@[reducible] def endWitnessDictFailFinal : FusedDomState :=
  (fusedReleaseTruncate
    (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
    0 0).pushStack none

def endWitnessNoAlloc : AllocOp := { alloc := fun _ _ => none }

private theorem endWitnessNoAlloc_admissible :
    endWitnessNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [endWitnessNoAlloc] at h

@[reducible] def endWitnessNoMemorySink : FusedDomState :=
  endWitnessSink endWitnessFullNoneStack
    [endWitnessParentAt64, endWitnessFailedChildAt64]

@[reducible] def endWitnessNoMemoryParser : ParserState :=
  endWitnessParser endWitnessNoMemorySink

@[reducible] def endWitnessNoMemoryPre : FusedDomState :=
  fusedReleaseTruncate (popLastFrame endWitnessNoMemorySink)
    fusedInlineNodes
    (endWitnessNoMemorySink.base.refs.stack.length - fusedInlineNodes)

/-! ## Build, push and release evaluations -/

private theorem endWitness_alloc_nine_lookup (obj : PyObject) :
    (endWitnessInvocation.alloc 9 obj).heap.lookup 9 =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects (by decide))]
  simp

private theorem endWitnessListDen :
    newListFromRefsDenotes dictEnv endWitnessInvocation [some 3] (.newRef 9)
      endWitnessListBuildInv := by
  right
  refine ⟨[], 9, endWitnessInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false },
      endWitness_alloc_nine_lookup (.list []), rfl, rfl, by decide⟩
  · decide

private theorem endWitnessDictDen :
    newDictFromRefsDenotes sampleSingletons dictEnv endWitnessInvocation []
      (.newRef 9) endWitnessDictBuildInv [] := by
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9,
    endWitnessDictBuildInv, endWitnessDictBuildInv, [], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], ?_⟩, rfl, by decide, ?_⟩
    · unfold dictNew
      dsimp only
      exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
    · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
      exact endWitness_alloc_nine_lookup (.dict [])
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil endWitnessDictBuildInv
  · simp [clearedSlots, clearedPairsSlots]

private theorem endWitnessDictFailDen :
    newDictFromRefsDenotes sampleSingletons dictEnv endWitnessInvocation [] .null
      endWitnessDictFailT [] := by
  refine Or.inl ⟨[], ⟨.memory, "PyDict_New", none, none⟩, rfl, ?_, rfl⟩
  unfold dictNew
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem endWitnessArrayOkBuildDen :
    FusedBuildListDenotes dictEnv (popLastFrame endWitnessArrayOkSink).base 0 1
      (.newRef 9) endWitnessListBuildInv := by
  unfold FusedBuildListDenotes
  refine ⟨?_, ?_⟩
  · simp [endWitnessArrayOkSink, endWitnessSink, popLastFrame, popLast,
      endWitnessParent, endWitnessArrayChild]
  · simpa [fusedStackSlice, endWitnessArrayOkSink, endWitnessSink,
      popLastFrame, popLast, endWitnessParent, endWitnessArrayChild]
      using endWitnessListDen

private theorem endWitnessArrayOkPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
        endWitnessListBuildInv 0) (some 9) =
      .ok endWitnessArrayOkFinal Mem.empty := by
  have hframes : (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
      endWitnessListBuildInv 0).base.frames ≠ [] := by
    simp [fusedBuildPre, popLastFrame, popLast, endWitnessArrayOkSink,
      endWitnessSink, endWitnessParent, endWitnessArrayChild]
  have hlt : (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
      endWitnessListBuildInv 0).base.refs.stack.length <
      (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
        endWitnessListBuildInv 0).base.stackCap := by
    simp [fusedBuildPre, popLastFrame, popLast, endWitnessArrayOkSink,
      endWitnessSink, endWitnessParent, endWitnessArrayChild, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endWitnessArrayOkFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedBuildPre, popLastFrame, popLast, endWitnessArrayOkSink,
    endWitnessSink, endWitnessParent, endWitnessArrayChild]

private theorem endWitnessDictOkBuildDen :
    FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame endWitnessDictSink).base 0 0 (.newRef 9)
      endWitnessDictBuildInv [] := by
  unfold FusedBuildDictDenotes
  refine ⟨?_, ?_⟩
  · simp [endWitnessDictSink, endWitnessSink, popLastFrame, popLast,
      endWitnessParent, endWitnessDictChild]
  · simpa [fusedStackSlice, endWitnessDictSink, endWitnessSink,
      popLastFrame, popLast, endWitnessParent, endWitnessDictChild]
      using endWitnessDictDen

private theorem endWitnessDictOkPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedBuildPre (popLastFrame endWitnessDictSink)
        endWitnessDictBuildInv 0) (some 9) =
      .ok endWitnessDictOkFinal Mem.empty := by
  have hframes : (fusedBuildPre (popLastFrame endWitnessDictSink)
      endWitnessDictBuildInv 0).base.frames ≠ [] := by
    simp [fusedBuildPre, popLastFrame, popLast, endWitnessDictSink,
      endWitnessSink, endWitnessParent, endWitnessDictChild]
  have hlt : (fusedBuildPre (popLastFrame endWitnessDictSink)
      endWitnessDictBuildInv 0).base.refs.stack.length <
      (fusedBuildPre (popLastFrame endWitnessDictSink)
        endWitnessDictBuildInv 0).base.stackCap := by
    simp [fusedBuildPre, popLastFrame, popLast, endWitnessDictSink,
      endWitnessSink, endWitnessParent, endWitnessDictChild, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endWitnessDictOkFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedBuildPre, popLastFrame, popLast, endWitnessDictSink,
    endWitnessSink, endWitnessParent, endWitnessDictChild]

private theorem endWitnessFailedPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedReleaseTruncate (popLastFrame endWitnessFailedSink) 0 1) none =
      .ok endWitnessFailedFinal Mem.empty := by
  have hframes : (fusedReleaseTruncate (popLastFrame endWitnessFailedSink)
      0 1).base.frames ≠ [] := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, popLastFrame, popLast,
      endWitnessFailedSink, endWitnessSink, endWitnessParent,
      endWitnessFailedChild]
  have hlt : (fusedReleaseTruncate (popLastFrame endWitnessFailedSink)
      0 1).base.refs.stack.length <
      (fusedReleaseTruncate (popLastFrame endWitnessFailedSink)
        0 1).base.stackCap := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, clearRange, popLastFrame, popLast,
      endWitnessFailedSink, endWitnessSink, endWitnessParent,
      endWitnessFailedChild, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endWitnessFailedFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, popLastFrame, popLast,
    endWitnessFailedSink, endWitnessSink, endWitnessParent,
    endWitnessFailedChild]

private theorem endWitnessListFailBuildDen :
    FusedBuildListDenotes dictEnv (popLastFrame endWitnessListFailSink).base 0 1
      .null endWitnessListFailT := by
  unfold FusedBuildListDenotes
  refine ⟨?_, ?_⟩
  · simp [endWitnessListFailSink, endWitnessSink, popLastFrame, popLast,
      endWitnessParent, endWitnessArrayChild]
  · have hden : newListFromRefsDenotes dictEnv endWitnessInvocation [some 3]
        .null endWitnessListFailT := by
      left
      refine ⟨[], ⟨.memory, "PyList_New", none, none⟩, ?_⟩
      unfold listNew
      exact ⟨rfl, rfl, rfl, rfl⟩
    simpa [fusedStackSlice, endWitnessListFailSink, endWitnessSink,
      popLastFrame, popLast, endWitnessParent, endWitnessArrayChild]
      using hden

private theorem endWitnessListFailReady :
    ReleaseReady endWitnessListFailT (rangeIds [some 3] 0 1) := by
  constructor
  · intro o ho
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    simp [endWitnessListFailT, Invocation.raise, Invocation.errRefs]
  · intro o ho c hc
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    have hcEq : c = { obj := .list [1, 7], refcnt := 2, immortal := false } := by
      have hl : endWitnessListFailT.heap.lookup 3 =
          some { obj := .list [1, 7], refcnt := 2, immortal := false } := by
        simpa [endWitnessListFailT, Invocation.raise]
          using endWitnessInvocation_heap3
      rw [hl] at hc
      injection hc with h
      exact h.symm
    subst hcEq
    exact ⟨endWitnessReleaseWord, endWitnessReleaseWordMatches_3⟩

private theorem endWitnessListFailPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedReleaseTruncate
        (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
        0 1) none =
      .ok endWitnessListFailFinal Mem.empty := by
  have hframes : (fusedReleaseTruncate
        (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
        0 1).base.frames ≠ [] := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, fusedListFailNote,
      FusedDomState.noteInvDom, popLastFrame, popLast,
      endWitnessListFailSink, endWitnessSink, endWitnessParent,
      endWitnessArrayChild]
  have hlt : (fusedReleaseTruncate
        (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
        0 1).base.refs.stack.length <
      (fusedReleaseTruncate
        (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
        0 1).base.stackCap := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, clearRange, fusedListFailNote,
      FusedDomState.noteInvDom, popLastFrame, popLast,
      endWitnessListFailSink, endWitnessSink, endWitnessParent,
      endWitnessArrayChild, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endWitnessListFailFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, fusedListFailNote,
    FusedDomState.noteInvDom, popLastFrame, popLast,
    endWitnessListFailSink, endWitnessSink, endWitnessParent,
    endWitnessArrayChild]

private theorem endWitnessDictFailBuildDen :
    FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame endWitnessDictSink).base 0 0 .null
      endWitnessDictFailT [] := by
  unfold FusedBuildDictDenotes
  refine ⟨?_, ?_⟩
  · simp [endWitnessDictSink, endWitnessSink, popLastFrame, popLast,
      endWitnessParent, endWitnessDictChild]
  · simpa [fusedStackSlice, endWitnessDictSink, endWitnessSink,
      popLastFrame, popLast, endWitnessParent, endWitnessDictChild]
      using endWitnessDictFailDen

private theorem endWitnessDictFailReady :
    ReleaseReady endWitnessDictFailT
      (rangeIds (endWitnessDictSink.base.refs.stack.take 0 ++ []) 0 0) := by
  constructor
  · intro o ho
    simp [rangeIds] at ho
  · intro o ho
    simp [rangeIds] at ho

private theorem endWitnessDictFailPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedReleaseTruncate
        (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
        0 0) none =
      .ok endWitnessDictFailFinal Mem.empty := by
  have hframes : (fusedReleaseTruncate
        (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
        0 0).base.frames ≠ [] := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, fusedDictFailNote, fusedSliceReplace,
      FusedDomState.noteInvDom, FusedDomState.noteDom, FusedDomState.setInvDom,
      FusedDomState.setStackDom, popLastFrame, popLast,
      endWitnessDictSink, endWitnessSink, endWitnessParent,
      endWitnessDictChild]
  have hlt : (fusedReleaseTruncate
        (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
        0 0).base.refs.stack.length <
      (fusedReleaseTruncate
        (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
        0 0).base.stackCap := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, clearRange, fusedDictFailNote,
      fusedSliceReplace, FusedDomState.noteInvDom, FusedDomState.noteDom,
      FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame, popLast,
      endWitnessDictSink, endWitnessSink, endWitnessParent,
      endWitnessDictChild, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endWitnessDictFailFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, fusedDictFailNote,
    fusedSliceReplace, FusedDomState.noteInvDom, FusedDomState.noteDom,
    FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame, popLast,
    endWitnessDictSink, endWitnessSink, endWitnessParent,
    endWitnessDictChild]

private theorem endWitnessNoMemoryPre_len :
    endWitnessNoMemoryPre.base.refs.stack.length = fusedInlineNodes := by
  unfold endWitnessNoMemoryPre
  change ((clearRange endWitnessNoMemorySink.base.refs.stack fusedInlineNodes
      (endWitnessNoMemorySink.base.refs.stack.length - fusedInlineNodes)).take
        fusedInlineNodes).length = fusedInlineNodes
  rw [List.length_take, clearRange_length]
  have hlen : endWitnessNoMemorySink.base.refs.stack.length = fusedInlineNodes := by
    simp [endWitnessNoMemorySink, endWitnessSink, endWitnessFullNoneStack,
      endWitness_replicate_length]
  rw [hlen]
  simp

private theorem endWitnessNoMemoryPush :
    FusedPushDenotes endWitnessNoAlloc dictEnv Mem.empty
      endWitnessNoMemoryPre none =
      .error .noMemory endWitnessNoMemoryPre Mem.empty := by
  have hlen := endWitnessNoMemoryPre_len
  have hframes : endWitnessNoMemoryPre.base.frames ≠ [] := by
    simp [endWitnessNoMemoryPre, fusedReleaseTruncate,
      FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
      popLastFrame, popLast, endWitnessNoMemorySink, endWitnessSink,
      endWitnessParentAt64, endWitnessFailedChildAt64]
  have hcap : endWitnessNoMemoryPre.base.stackCap = fusedInlineNodes := rfl
  have hnotlt : ¬ endWitnessNoMemoryPre.base.refs.stack.length <
      endWitnessNoMemoryPre.base.stackCap := by
    rw [hlen, hcap]
    decide
  have hcap' : endWitnessNoMemoryPre.base.stackCap = fusedInlineNodes := rfl
  have hnotfit : ¬ fusedInlineNodes + 1 ≤ endWitnessNoMemoryPre.base.stackCap := by
    rw [hcap']
    simp [fusedInlineNodes]
  have hnotinline : ¬ (endWitnessNoMemoryPre.base.onHeap = false ∧
      fusedInlineNodes + 1 ≤ fusedInlineNodes) := by
    intro h
    exact absurd h.2 (by simp [fusedInlineNodes])
  have hstart : fusedEnsureStartCap endWitnessNoMemoryPre = fusedInlineNodes := rfl
  have hgrow : fusedGrowCap fusedInlineNodes (fusedInlineNodes + 1) = some 256 := by
    change fusedGrowCap 64 65 = some 256
    decide
  have hslice : sliceAlloc endWitnessNoAlloc Mem.empty fusedStackElemSize 256 =
      .fail Mem.empty := by
    unfold sliceAlloc
    rw [if_neg (by decide : (256 : Nat) ≠ 0)]
    rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
      maxUsize / fusedStackElemSize < 256))]
    simp [endWitnessNoAlloc]
  have hEnsure : FusedEnsureDenotes endWitnessNoAlloc Mem.empty
      endWitnessNoMemoryPre (fusedInlineNodes + 1) = .fail Mem.empty := by
    unfold FusedEnsureDenotes
    rw [if_neg hnotfit, if_neg hnotinline]
    dsimp only
    rw [hstart, hgrow]
    dsimp only
    rw [hslice]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_neg hnotlt]
  dsimp only
  rw [hlen, hEnsure]

private theorem endWitnessFailedReleaseReady :
    ReleaseReady endWitnessInvocation
      (rangeIds endWitnessFailedSink.base.refs.stack 0
        (endWitnessFailedSink.base.refs.stack.length - 0)) := by
  simpa [endWitnessFailedSink, endWitnessSink, endWitnessFailedChild]
    using endWitnessReleaseReady_3

private theorem endWitnessNoMemoryReady :
    ReleaseReady endWitnessInvocation
      (rangeIds endWitnessNoMemorySink.base.refs.stack fusedInlineNodes
        (endWitnessNoMemorySink.base.refs.stack.length - fusedInlineNodes)) := by
  have hlen : endWitnessNoMemorySink.base.refs.stack.length -
      fusedInlineNodes = 0 := by
    simp [endWitnessNoMemorySink, endWitnessSink, endWitnessFullNoneStack,
      endWitness_replicate_length]
  rw [hlen]
  constructor
  · intro o ho
    simp [rangeIds] at ho
  · intro o ho
    simp [rangeIds] at ho

/-! ## Branch witnesses -/

theorem witness_end_depthBad :
    ParserInv sampleSingletons endWitnessDepthParser ∧
      endWitnessDepthParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessDepthParser.mem endWitnessDepthParser.snk false
        (.error .badTape endWitnessDepthParser.snk endWitnessDepthParser.mem) ∧
      EndPostData sampleSingletons endWitnessDepthParser
        (.error .badTape endWitnessDepthParser.snk endWitnessDepthParser.mem) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessDepthParser
          (.error .badTape endWitnessDepthParser.snk endWitnessDepthParser.mem)).state := by
  have hinv : ParserInv sampleSingletons endWitnessDepthParser := by
    apply endWitnessSink_parserInv [] []
    · exact endWitness_empty_bound
    · decide
    · decide
    · intro f hf
      cases hf
    · decide
    · exact endWitness_empty_combined []
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessDepthParser.snk false
      (.error .badTape endWitnessDepthParser.snk Mem.empty) :=
    FusedEndDenotes.depthBad rfl
  have hpost : EndPostData sampleSingletons endWitnessDepthParser
      (.error .badTape endWitnessDepthParser.snk endWitnessDepthParser.mem) :=
    endPostData_depthBad hinv false rfl
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_frameMismatch :
    ParserInv sampleSingletons endWitnessMismatchParser ∧
      endWitnessMismatchParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessMismatchParser.mem endWitnessMismatchParser.snk false
        (.error .badTape endWitnessMismatchParser.snk endWitnessMismatchParser.mem) ∧
      EndPostData sampleSingletons endWitnessMismatchParser
        (.error .badTape endWitnessMismatchParser.snk endWitnessMismatchParser.mem) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessMismatchParser
          (.error .badTape endWitnessMismatchParser.snk endWitnessMismatchParser.mem)).state := by
  have hinv : ParserInv sampleSingletons endWitnessMismatchParser := by
    apply endWitnessSink_parserInv [some 3]
      [endWitnessParent, endWitnessObjectChild]
    · exact endWitness_one_slot_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessObjectChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_one_combined [endWitnessParent, endWitnessObjectChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessMismatchParser.snk false
      (.error .badTape endWitnessMismatchParser.snk Mem.empty) :=
    FusedEndDenotes.frameMismatch [endWitnessParent] endWitnessObjectChild
      rfl (by decide)
  have hpost : EndPostData sampleSingletons endWitnessMismatchParser
      (.error .badTape endWitnessMismatchParser.snk endWitnessMismatchParser.mem) :=
    endPostData_frameMismatch hinv false [endWitnessParent]
      endWitnessObjectChild rfl (by decide)
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_oddObject :
    ParserInv sampleSingletons endWitnessOddParser ∧
      endWitnessOddParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessOddParser.mem endWitnessOddParser.snk true
        (.error .badTape (popLastFrame endWitnessOddParser.snk)
          endWitnessOddParser.mem) ∧
      EndPostData sampleSingletons endWitnessOddParser
        (.error .badTape (popLastFrame endWitnessOddParser.snk)
          endWitnessOddParser.mem) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessOddParser
          (.error .badTape (popLastFrame endWitnessOddParser.snk)
            endWitnessOddParser.mem)).state := by
  have hinv : ParserInv sampleSingletons endWitnessOddParser := by
    apply endWitnessSink_parserInv [some 3]
      [endWitnessParent, endWitnessObjectChild]
    · exact endWitness_one_slot_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessObjectChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_one_combined [endWitnessParent, endWitnessObjectChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessOddParser.snk true
      (.error .badTape (popLastFrame endWitnessOddParser.snk) Mem.empty) :=
    FusedEndDenotes.oddObject [endWitnessParent] endWitnessObjectChild
      rfl rfl rfl rfl (by decide)
  have hpost : EndPostData sampleSingletons endWitnessOddParser
      (.error .badTape (popLastFrame endWitnessOddParser.snk)
        endWitnessOddParser.mem) :=
    endPostData_oddObject m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv true
      [endWitnessParent] endWitnessObjectChild rfl rfl rfl rfl (by decide)
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endObjectInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_frameFailed :
    ParserInv sampleSingletons endWitnessFailedParser ∧
      endWitnessFailedParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessFailedParser.mem endWitnessFailedParser.snk false
        (.ok endWitnessFailedFinal Mem.empty) ∧
      EndPostData sampleSingletons endWitnessFailedParser
        (.ok endWitnessFailedFinal Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessFailedParser
          (.ok endWitnessFailedFinal Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessFailedParser := by
    apply endWitnessSink_parserInv [some 3]
      [endWitnessParent, endWitnessFailedChild]
    · exact endWitness_one_slot_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessFailedChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_one_combined [endWitnessParent, endWitnessFailedChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessFailedParser.snk false
      (.ok endWitnessFailedFinal Mem.empty) := by
    have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
        endWitnessFailedSink false
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate (popLastFrame endWitnessFailedSink) 0 1)
            none)) :=
      FusedEndDenotes.frameFailed [endWitnessParent] endWitnessFailedChild
        rfl rfl rfl endWitnessFailedReleaseReady
    rw [endWitnessFailedPush] at hc
    simpa [endWitnessFailedParser, endWitnessParser, FusedEndResult.ofPush] using hc
  have hpost : EndPostData sampleSingletons endWitnessFailedParser
      (.ok endWitnessFailedFinal Mem.empty) := by
    have hpost' : EndPostData sampleSingletons endWitnessFailedParser
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate (popLastFrame endWitnessFailedSink) 0 1)
            none)) :=
      endPostData_frameFailed m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions) hinv false
        [endWitnessParent] endWitnessFailedChild rfl rfl rfl
        endWitnessFailedReleaseReady
    rw [endWitnessFailedPush] at hpost'
    simpa [endWitnessFailedParser, endWitnessParser, FusedEndResult.ofPush] using hpost'
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_listOk :
    ParserInv sampleSingletons endWitnessArrayOkParser ∧
      endWitnessArrayOkParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessArrayOkParser.mem endWitnessArrayOkParser.snk false
        (.ok endWitnessArrayOkFinal Mem.empty) ∧
      EndPostData sampleSingletons endWitnessArrayOkParser
        (.ok endWitnessArrayOkFinal Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessArrayOkParser
          (.ok endWitnessArrayOkFinal Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessArrayOkParser := by
    apply endWitnessSink_parserInv [some 3]
      [endWitnessParent, endWitnessArrayChild]
    · exact endWitness_one_slot_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessArrayChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_one_combined [endWitnessParent, endWitnessArrayChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessArrayOkParser.snk false
      (.ok endWitnessArrayOkFinal Mem.empty) := by
    have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
        endWitnessArrayOkSink false
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
              endWitnessListBuildInv 0) (some 9))) :=
      FusedEndDenotes.listOk [endWitnessParent] endWitnessArrayChild 9
        endWitnessListBuildInv rfl rfl rfl rfl endWitnessArrayOkBuildDen
    rw [endWitnessArrayOkPush] at hc
    simpa [endWitnessArrayOkParser, endWitnessParser, FusedEndResult.ofPush] using hc
  have hpost : EndPostData sampleSingletons endWitnessArrayOkParser
      (.ok endWitnessArrayOkFinal Mem.empty) := by
    have hpost' : EndPostData sampleSingletons endWitnessArrayOkParser
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedBuildPre (popLastFrame endWitnessArrayOkSink)
              endWitnessListBuildInv 0) (some 9))) :=
      endPostData_listOk m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions) hinv false
        [endWitnessParent] endWitnessArrayChild 9 endWitnessListBuildInv
        rfl rfl rfl rfl endWitnessArrayOkBuildDen
    rw [endWitnessArrayOkPush] at hpost'
    simpa [endWitnessArrayOkParser, endWitnessParser, FusedEndResult.ofPush] using hpost'
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_listFail :
    ParserInv sampleSingletons endWitnessListFailParser ∧
      endWitnessListFailParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessListFailParser.mem endWitnessListFailParser.snk false
        (.ok endWitnessListFailFinal Mem.empty) ∧
      EndPostData sampleSingletons endWitnessListFailParser
        (.ok endWitnessListFailFinal Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessListFailParser
          (.ok endWitnessListFailFinal Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessListFailParser := by
    apply endWitnessSink_parserInv [some 3]
      [endWitnessParent, endWitnessArrayChild]
    · exact endWitness_one_slot_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessArrayChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_one_combined [endWitnessParent, endWitnessArrayChild]
  have hready : ReleaseReady endWitnessListFailT
      (rangeIds endWitnessListFailSink.base.refs.stack 0
        (endWitnessListFailSink.base.refs.stack.length - 0)) := by
    simpa [endWitnessListFailSink, endWitnessSink, endWitnessArrayChild]
      using endWitnessListFailReady
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessListFailParser.snk false
      (.ok endWitnessListFailFinal Mem.empty) := by
    have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
        endWitnessListFailSink false
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate
              (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
              0 1) none)) :=
      FusedEndDenotes.listFail [endWitnessParent] endWitnessArrayChild
        endWitnessListFailT rfl rfl rfl rfl endWitnessListFailBuildDen
        hready
    rw [endWitnessListFailPush] at hc
    simpa [endWitnessListFailParser, endWitnessParser, FusedEndResult.ofPush] using hc
  have hpost : EndPostData sampleSingletons endWitnessListFailParser
      (.ok endWitnessListFailFinal Mem.empty) := by
    have hpost' : EndPostData sampleSingletons endWitnessListFailParser
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate
              (fusedListFailNote endWitnessListFailSink endWitnessListFailT)
              0 1) none)) :=
      endPostData_listFail m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions) hinv false
        [endWitnessParent] endWitnessArrayChild endWitnessListFailT
        rfl rfl rfl rfl endWitnessListFailBuildDen hready
    rw [endWitnessListFailPush] at hpost'
    simpa [endWitnessListFailParser, endWitnessParser, FusedEndResult.ofPush] using hpost'
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_dictOk :
    ParserInv sampleSingletons endWitnessDictOkParser ∧
      endWitnessDictOkParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessDictOkParser.mem endWitnessDictOkParser.snk true
        (.ok endWitnessDictOkFinal Mem.empty) ∧
      EndPostData sampleSingletons endWitnessDictOkParser
        (.ok endWitnessDictOkFinal Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessDictOkParser
          (.ok endWitnessDictOkFinal Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessDictOkParser := by
    apply endWitnessSink_parserInv [] [endWitnessParent, endWitnessDictChild]
    · exact endWitness_empty_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessDictChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_empty_combined [endWitnessParent, endWitnessDictChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessDictOkParser.snk true
      (.ok endWitnessDictOkFinal Mem.empty) := by
    have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
        endWitnessDictSink true
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedBuildPre (popLastFrame endWitnessDictSink)
              endWitnessDictBuildInv 0) (some 9))) :=
      FusedEndDenotes.dictOk [endWitnessParent] endWitnessDictChild 9
        endWitnessDictBuildInv [] rfl rfl rfl rfl (by decide)
        endWitnessDictOkBuildDen rfl
    rw [endWitnessDictOkPush] at hc
    simpa [endWitnessDictOkParser, endWitnessParser, FusedEndResult.ofPush] using hc
  have hpost : EndPostData sampleSingletons endWitnessDictOkParser
      (.ok endWitnessDictOkFinal Mem.empty) := by
    have hpost' : EndPostData sampleSingletons endWitnessDictOkParser
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedBuildPre (popLastFrame endWitnessDictSink)
              endWitnessDictBuildInv 0) (some 9))) :=
      endPostData_dictOk m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions) hinv true
        [endWitnessParent] endWitnessDictChild 9 endWitnessDictBuildInv []
        rfl rfl rfl rfl (by decide) endWitnessDictOkBuildDen rfl
    rw [endWitnessDictOkPush] at hpost'
    simpa [endWitnessDictOkParser, endWitnessParser, FusedEndResult.ofPush] using hpost'
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endObjectInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_dictFail :
    ParserInv sampleSingletons endWitnessDictFailParser ∧
      endWitnessDictFailParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessDictFailParser.mem endWitnessDictFailParser.snk true
        (.ok endWitnessDictFailFinal Mem.empty) ∧
      EndPostData sampleSingletons endWitnessDictFailParser
        (.ok endWitnessDictFailFinal Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessDictFailParser
          (.ok endWitnessDictFailFinal Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessDictFailParser := by
    apply endWitnessSink_parserInv [] [endWitnessParent, endWitnessDictChild]
    · exact endWitness_empty_bound
    · decide
    · decide
    · intro f hf
      simp [endWitnessParent, endWitnessDictChild] at hf
      rcases hf with rfl | rfl <;> simp
    · decide
    · exact endWitness_empty_combined [endWitnessParent, endWitnessDictChild]
  have hden : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endWitnessDictFailParser.snk true
      (.ok endWitnessDictFailFinal Mem.empty) := by
    have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
        endWitnessDictSink true
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate
              (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
              0 0) none)) :=
      FusedEndDenotes.dictFail [endWitnessParent] endWitnessDictChild
        endWitnessDictFailT [] rfl rfl rfl rfl (by decide)
        endWitnessDictFailBuildDen rfl endWitnessDictFailReady
    rw [endWitnessDictFailPush] at hc
    simpa [endWitnessDictFailParser, endWitnessParser, FusedEndResult.ofPush] using hc
  have hpost : EndPostData sampleSingletons endWitnessDictFailParser
      (.ok endWitnessDictFailFinal Mem.empty) := by
    have hpost' : EndPostData sampleSingletons endWitnessDictFailParser
        (FusedEndResult.ofPush
          (FusedPushDenotes m1Alloc dictEnv Mem.empty
            (fusedReleaseTruncate
              (fusedDictFailNote endWitnessDictSink endWitnessDictFailT 0 [])
              0 0) none)) :=
      endPostData_dictFail m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions) hinv true
        [endWitnessParent] endWitnessDictChild endWitnessDictFailT []
        rfl rfl rfl rfl (by decide) endWitnessDictFailBuildDen rfl
        endWitnessDictFailReady
    rw [endWitnessDictFailPush] at hpost'
    simpa [endWitnessDictFailParser, endWitnessParser, FusedEndResult.ofPush] using hpost'
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endObjectInv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

theorem witness_end_noMemory :
    ParserInv sampleSingletons endWitnessNoMemoryParser ∧
      endWitnessNoMemoryParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons endWitnessNoAlloc dictEnv
        endWitnessNoMemoryParser.mem endWitnessNoMemoryParser.snk false
        (.error .noMemory endWitnessNoMemoryPre Mem.empty) ∧
      EndPostData sampleSingletons endWitnessNoMemoryParser
        (.error .noMemory endWitnessNoMemoryPre Mem.empty) ∧
      ParserInv sampleSingletons
        (applyEndResult endWitnessNoMemoryParser
          (.error .noMemory endWitnessNoMemoryPre Mem.empty)).state := by
  have hinv : ParserInv sampleSingletons endWitnessNoMemoryParser := by
    apply endWitnessSink_parserInv endWitnessFullNoneStack
      [endWitnessParentAt64, endWitnessFailedChildAt64]
    · intro o
      rw [endWitnessFullNoneStack, endWitness_replicate_none_filterMap]
      change ([] : List ObjId).occurs o ≤ endWitnessInvocation.owned.occurs o
      rw [parserDom_occurs_nil]
      exact Nat.zero_le _
    · show endWitnessFullNoneStack.length ≤ fusedInlineNodes
      rw [endWitnessFullNoneStack, endWitness_replicate_length]
      exact Nat.le_refl _
    · decide
    · intro f hf
      simp [endWitnessParentAt64, endWitnessFailedChildAt64] at hf
      rcases hf with rfl | rfl
      · show fusedInlineNodes ≤ endWitnessFullNoneStack.length
        rw [endWitnessFullNoneStack, endWitness_replicate_length]
        exact Nat.le_refl _
      · show fusedInlineNodes ≤ endWitnessFullNoneStack.length
        rw [endWitnessFullNoneStack, endWitness_replicate_length]
        exact Nat.le_refl _
    · show ([fusedInlineNodes, fusedInlineNodes] : List Nat).Pairwise (· ≤ ·)
      decide
    · exact endWitness_full_combined
        [endWitnessParentAt64, endWitnessFailedChildAt64]
  have hden : FusedEndDenotes sampleSingletons endWitnessNoAlloc dictEnv Mem.empty
      endWitnessNoMemoryParser.snk false
      (.error .noMemory endWitnessNoMemoryPre Mem.empty) := by
    have hready : ReleaseReady endWitnessInvocation
        (rangeIds endWitnessNoMemorySink.base.refs.stack fusedInlineNodes
          (endWitnessNoMemorySink.base.refs.stack.length -
            fusedInlineNodes)) := endWitnessNoMemoryReady
    have hc : FusedEndDenotes sampleSingletons endWitnessNoAlloc dictEnv Mem.empty
        endWitnessNoMemorySink false
        (FusedEndResult.ofPush
          (FusedPushDenotes endWitnessNoAlloc dictEnv Mem.empty
            (fusedReleaseTruncate (popLastFrame endWitnessNoMemorySink)
              fusedInlineNodes
              (endWitnessNoMemorySink.base.refs.stack.length -
                fusedInlineNodes)) none)) :=
      FusedEndDenotes.frameFailed [endWitnessParentAt64]
        endWitnessFailedChildAt64 rfl rfl rfl hready
    rw [endWitnessNoMemoryPush] at hc
    simpa [endWitnessNoMemoryParser, endWitnessParser, FusedEndResult.ofPush,
      endWitnessNoMemoryPre] using hc
  have hpost : EndPostData sampleSingletons endWitnessNoMemoryParser
      (.error .noMemory endWitnessNoMemoryPre Mem.empty) :=
    endPostData_noMemory endWitnessNoAlloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv false hden
  refine ⟨hinv, ?_, hden, hpost, ?_⟩
  · show endWitnessCache.ids = [3]
    exact endWitnessCache_ids
  · exact (endArrayInv endWitnessNoAlloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions) hinv _
      hden hpost).1

/-! ## Adapter witness -/

theorem witness_endArrayAdapter_listOk :
    ParserInv sampleSingletons endWitnessArrayOkParser ∧
      endWitnessArrayOkParser.keyCache.ids = [3] ∧
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessArrayOkParser.mem endWitnessArrayOkParser.snk false
        (endArrayAdapter sampleSingletons m1Alloc dictEnv
          endWitnessArrayOkParser) ∧
      EndOutcomeSpec sampleSingletons endWitnessArrayOkParser
        (endArrayAdapter sampleSingletons m1Alloc dictEnv
          endWitnessArrayOkParser) := by
  obtain ⟨hinv, hids, hden, -, -⟩ := witness_end_listOk
  have hex : ∃ out : FusedEndResult,
      FusedEndDenotes sampleSingletons m1Alloc dictEnv
        endWitnessArrayOkParser.mem endWitnessArrayOkParser.snk false out :=
    ⟨.ok endWitnessArrayOkFinal Mem.empty, hden⟩
  have hdenAd : FusedEndDenotes sampleSingletons m1Alloc dictEnv
      endWitnessArrayOkParser.mem endWitnessArrayOkParser.snk false
      (endArrayAdapter sampleSingletons m1Alloc dictEnv
        endWitnessArrayOkParser) := by
    have h := endAdapter_denotes_some (S := sampleSingletons)
      (A := m1Alloc) (E := dictEnv) false endWitnessArrayOkParser hex
    simpa [endArrayAdapter] using h
  have hspec : EndOutcomeSpec sampleSingletons endWitnessArrayOkParser
      (endArrayAdapter sampleSingletons m1Alloc dictEnv
        endWitnessArrayOkParser) :=
    endArrayAdapter_spec m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      endWitnessArrayOkParser _ hinv rfl
  exact ⟨hinv, hids, hdenAd, hspec⟩

end Zjson.ParserProof.FusedRefinement
