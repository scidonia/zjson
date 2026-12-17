/-
Source-level fused-builder range-release and finish contracts.

`FusedSourceState` ties the source receiver's active stack, pending error,
heap-resident marker, scratch state and optional root to the existing
`FusedRefs` ownership model.  `Fused.releaseRange` releases each non-null slot
in a stack range once and clears it; `Fused.finishValue` returns the depth,
pending, missing-root or root cases as distinct tagged outcomes.
-/
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.ReleaseInline
import Zjson.MemoryBridge.RefcountLane

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## I3 — `FusedSourceState` -/

inductive Fail where
  | badTape
  | noMemory
  | pyError
  | other (e : PyErr)
deriving Repr, DecidableEq

structure FusedSourceState where
  refs : FusedRefs
  depth : Nat
  pending : Option Fail
  onHeap : Bool
  scratch : ScratchState
  root : Option ObjId

def FusedSourceState.stackLen (st : FusedSourceState) : Nat :=
  st.refs.stack.length

def FusedSourceInvariant (S : Singletons) (st : FusedSourceState) : Prop :=
  st.refs.Valid S ∧ st.refs.root = st.root

/-! ## F1 — `Fused.releaseRange` -/

def rangeIds (slots : List (Option ObjId)) (start len : Nat) : List ObjId :=
  ((slots.drop start).take len).filterMap id

def clearRange (slots : List (Option ObjId)) (start len : Nat) :
    List (Option ObjId) :=
  (List.range slots.length).map (fun i =>
    if start ≤ i ∧ i < start + len then none else slots.getD i none)

private theorem list_occurs_append' (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem occurs_nil' (o : ObjId) : ([] : List ObjId).occurs o = 0 := rfl

private theorem filterMap_cons_occurs' (x : Option ObjId) (xs : List (Option ObjId))
    (o : ObjId) :
    ((x :: xs).filterMap id).occurs o =
      (match x with | some a => (if a = o then 1 else 0) | none => 0) +
        (xs.filterMap id).occurs o := by
  cases x with
  | none =>
      simp only [List.filterMap_cons_none]
      simp [occurs_nil']
  | some a =>
      have hf : (some a :: xs).filterMap id = a :: xs.filterMap id := by
        simp
      rw [hf, List.occurs_cons]

private theorem rangeIds_cons_zero_succ' (x : Option ObjId) (xs : List (Option ObjId))
    (len : Nat) :
    rangeIds (x :: xs) 0 (len + 1) =
      (match x with | some a => [a] | none => []) ++ rangeIds xs 0 len := by
  unfold rangeIds
  simp only [List.drop_zero, List.take_succ_cons, List.drop_zero]
  cases x <;> simp

private theorem rangeIds_zero_zero (slots : List (Option ObjId)) :
    rangeIds slots 0 0 = [] := by
  simp [rangeIds]

private theorem rangeIds_cons_zero_zero' (x : Option ObjId) (xs : List (Option ObjId)) :
    rangeIds (x :: xs) 0 0 = [] := by
  simp [rangeIds]

private theorem rangeIds_cons_succ' (x : Option ObjId) (xs : List (Option ObjId))
    (start len : Nat) :
    rangeIds (x :: xs) (start + 1) len = rangeIds xs start len := by
  unfold rangeIds
  rw [List.drop_succ_cons]

private theorem clearRange_cons_zero_zero' (x : Option ObjId) (xs : List (Option ObjId)) :
    clearRange (x :: xs) 0 0 = x :: clearRange xs 0 0 := by
  unfold clearRange
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  have hhead : (if 0 ≤ 0 ∧ 0 < 0 then none else (x :: xs).getD 0 none) = x := by
    simp [List.getD]
  rw [hhead]
  have hcomp : (fun i => (if 0 ≤ i ∧ i < 0 then none else (x :: xs).getD i none)) ∘ Nat.succ =
      fun j => (if 0 ≤ j ∧ j < 0 then none else xs.getD j none) := by
    funext j
    simp only [Function.comp, List.getD, List.getElem?_cons_succ]
    have hfalse : ¬ (0 ≤ j ∧ j < 0) := by omega
    have hfalse' : ¬ (0 ≤ j + 1 ∧ j + 1 < 0) := by omega
    rw [if_neg hfalse', if_neg hfalse]
  rw [hcomp]

private theorem clearRange_cons_zero_succ' (x : Option ObjId) (xs : List (Option ObjId))
    (len : Nat) :
    clearRange (x :: xs) 0 (len + 1) = none :: clearRange xs 0 len := by
  unfold clearRange
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  have hhead : (if 0 ≤ 0 ∧ 0 < 0 + (len + 1) then none else (x :: xs).getD 0 none) = none := by
    simp
  rw [hhead]
  have hcomp : (fun i => (if 0 ≤ i ∧ i < 0 + (len + 1) then none else (x :: xs).getD i none)) ∘ Nat.succ =
      fun j => (if 0 ≤ j ∧ j < 0 + len then none else xs.getD j none) := by
    funext j
    simp only [Function.comp, List.getD, List.getElem?_cons_succ]
    have hiff : (0 ≤ j + 1 ∧ j + 1 < 0 + (len + 1)) ↔ (0 ≤ j ∧ j < 0 + len) := by omega
    by_cases h : (0 ≤ j ∧ j < 0 + len)
    · have h' : 0 ≤ j + 1 ∧ j + 1 < 0 + (len + 1) := hiff.mpr h
      rw [if_pos h', if_pos h]
    · have h' : ¬ (0 ≤ j + 1 ∧ j + 1 < 0 + (len + 1)) := fun hh => h (hiff.mp hh)
      rw [if_neg h', if_neg h]
  rw [hcomp]

private theorem clearRange_cons_succ' (x : Option ObjId) (xs : List (Option ObjId))
    (start len : Nat) :
    clearRange (x :: xs) (start + 1) len = x :: clearRange xs start len := by
  unfold clearRange
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  have hhead : (if start + 1 ≤ 0 ∧ 0 < start + 1 + len then none else (x :: xs).getD 0 none) = x := by
    have hn : ¬ (start + 1 ≤ 0) := by omega
    simp [hn, List.getD]
  rw [hhead]
  have hcomp : (fun i => (if start + 1 ≤ i ∧ i < start + 1 + len then none else (x :: xs).getD i none)) ∘ Nat.succ =
      fun j => (if start ≤ j ∧ j < start + len then none else xs.getD j none) := by
    funext j
    simp only [Function.comp, List.getD, List.getElem?_cons_succ]
    have hiff : (start + 1 ≤ j + 1 ∧ j + 1 < start + 1 + len) ↔ (start ≤ j ∧ j < start + len) := by omega
    by_cases h : (start ≤ j ∧ j < start + len)
    · have h' : start + 1 ≤ j + 1 ∧ j + 1 < start + 1 + len := hiff.mpr h
      rw [if_pos h', if_pos h]
    · have h' : ¬ (start + 1 ≤ j + 1 ∧ j + 1 < start + 1 + len) := fun hh => h (hiff.mp hh)
      rw [if_neg h', if_neg h]
  rw [hcomp]

private theorem clearRange_filterMap_occurs' (slots : List (Option ObjId))
    (start len : Nat) (o : ObjId) :
    ((clearRange slots start len).filterMap id).occurs o +
      (rangeIds slots start len).occurs o =
        (slots.filterMap id).occurs o := by
  induction slots generalizing start len with
  | nil =>
      simp [clearRange, rangeIds]
      exact (occurs_nil' o).symm
  | cons x xs ih =>
      cases start with
      | zero =>
          cases len with
          | zero =>
              have hx := ih 0 0
              rw [rangeIds_zero_zero, occurs_nil', Nat.add_zero] at hx
              rw [clearRange_cons_zero_zero', rangeIds_cons_zero_zero',
                filterMap_cons_occurs' x xs o,
                filterMap_cons_occurs' x (clearRange xs 0 0) o,
                occurs_nil', Nat.add_zero]
              omega
          | succ len =>
              have hx := ih 0 len
              rw [clearRange_cons_zero_succ' x xs len,
                rangeIds_cons_zero_succ' x xs len]
              cases x with
              | none =>
                  simp only [filterMap_cons_occurs' none (clearRange xs 0 len) o,
                    filterMap_cons_occurs' none xs o,
                    list_occurs_append' ([] : List ObjId) (rangeIds xs 0 len) o,
                    occurs_nil', Nat.zero_add]
                  exact hx
              | some a =>
                  rw [filterMap_cons_occurs' none (clearRange xs 0 len) o,
                    filterMap_cons_occurs' (some a) xs o,
                    list_occurs_append' ([a] : List ObjId) (rangeIds xs 0 len) o,
                    List.occurs_cons, occurs_nil', Nat.add_zero]
                  simp only [Nat.zero_add]
                  omega
      | succ start =>
          have hx := ih start len
          rw [clearRange_cons_succ' x xs start len,
            rangeIds_cons_succ' x xs start len]
          cases x with
          | none =>
              rw [filterMap_cons_occurs' none (clearRange xs start len) o,
                filterMap_cons_occurs' none xs o]
              simp only [Nat.zero_add]
              exact hx
          | some a =>
              rw [filterMap_cons_occurs' (some a) (clearRange xs start len) o,
                filterMap_cons_occurs' (some a) xs o]
              omega

private theorem occurs_le_of_sublist' {l₁ l₂ : List ObjId} {o : ObjId}
    (h : List.Sublist l₁ l₂) : l₁.occurs o ≤ l₂.occurs o := by
  have hf := h.filter (fun x => decide (x = o))
  exact hf.length_le

private theorem clearRange_getElem?_inside' (slots : List (Option ObjId))
    (start len i : Nat) (hi : i < slots.length)
    (hlo : start ≤ i) (hhi : i < start + len) :
    (clearRange slots start len)[i]? = some none := by
  simp [clearRange, hi, hlo, hhi]

private theorem clearRange_getElem?_outside' (slots : List (Option ObjId))
    (start len i : Nat) (ho : i < start ∨ start + len ≤ i) :
    (clearRange slots start len)[i]? = slots[i]? := by
  by_cases hi : i < slots.length
  · unfold clearRange
    rw [List.getElem?_map, List.getElem?_range hi]
    have hnot : ¬ (start ≤ i ∧ i < start + len) := by omega
    simp only [hnot, if_false, Option.map_some]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · have hnone : slots[i]? = none := List.getElem?_eq_none (by omega)
    have hlen : (clearRange slots start len).length = slots.length := by
      simp [clearRange]
    have hnone' : (clearRange slots start len)[i]? = none :=
      List.getElem?_eq_none (by rw [hlen]; omega)
    rw [hnone, hnone']

theorem clearRange_length (slots : List (Option ObjId)) (start len : Nat) :
    (clearRange slots start len).length = slots.length := by
  simp [clearRange]

theorem Fused_releaseRange_contract {S : Singletons}
    {st : FusedSourceState} (hst : FusedSourceInvariant S st)
    {mem : Mem} (hmem : st.scratch.WF mem)
    {start len : Nat} (hlen : start + len ≤ st.stackLen)
    (herr : ∀ o ∈ rangeIds st.refs.stack start len,
      o ∉ st.refs.inv.errRefs)
    (hword : ∀ o ∈ rangeIds st.refs.stack start len,
      ∀ c : HeapObject, st.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c) :
    let ids := rangeIds st.refs.stack start len
    let rel := releaseOneAll st.refs.inv ids
    let st' := { st with refs :=
      { st.refs with inv := rel,
                     stack := clearRange st.refs.stack start len } }
    Invocation.MultiSafe S rel ∧
      (∀ o, rel.owned.occurs o =
        st.refs.inv.owned.occurs o - ids.occurs o) ∧
      FusedSourceInvariant S st' ∧
      st'.stackLen = st.stackLen ∧
      (st'.scratch = st.scratch) ∧
      (∀ i, start ≤ i ∧ i < start + len →
        st'.refs.stack[i]? = some none) ∧
      (∀ i, i < start ∨ start + len ≤ i →
        st'.refs.stack[i]? = st.refs.stack[i]?) := by
  let ids := rangeIds st.refs.stack start len
  let rel := releaseOneAll st.refs.inv ids
  let st' := { st with refs :=
    { st.refs with inv := rel,
                   stack := clearRange st.refs.stack start len } }
  have hvalid : st.refs.Valid S := hst.1
  have hroot : st.refs.root = st.root := hst.2
  have hmulti : Invocation.MultiSafe S st.refs.inv := hvalid.1
  have hbound : st.refs.OwnedBound := hvalid.2
  have hcount : ∀ o, ids.occurs o ≤ st.refs.inv.owned.occurs o := by
    intro o
    have hsubl : List.Sublist ids st.refs.stackIds := by
      unfold ids rangeIds FusedRefs.stackIds
      exact List.Sublist.filterMap id
        ((List.take_sublist len (List.drop start st.refs.stack)).trans
          (List.drop_sublist start st.refs.stack))
    have hle : ids.occurs o ≤ st.refs.stackIds.occurs o :=
      occurs_le_of_sublist' (o := o) hsubl
    have hb := hbound o
    unfold FusedRefs.OwnedBound at hb
    omega
  have hrelease := releaseOneAll_multiSafe (S := S) (s := st.refs.inv)
    (ids := ids) hmulti hcount herr
  have hrelMulti : Invocation.MultiSafe S rel := hrelease.1
  have hrelOcc : ∀ o, rel.owned.occurs o =
      st.refs.inv.owned.occurs o - ids.occurs o := hrelease.2.1
  have hstackOcc : ∀ o, ids.occurs o ≤ st.refs.stackIds.occurs o := by
    intro o
    have hsubl : List.Sublist ids st.refs.stackIds := by
      unfold ids rangeIds FusedRefs.stackIds
      exact List.Sublist.filterMap id
        ((List.take_sublist len (List.drop start st.refs.stack)).trans
          (List.drop_sublist start st.refs.stack))
    exact occurs_le_of_sublist' (o := o) hsubl
  have hpart : ∀ o,
      ((clearRange st.refs.stack start len).filterMap id).occurs o +
        ids.occurs o = st.refs.stackIds.occurs o := by
    intro o
    unfold FusedRefs.stackIds
    exact clearRange_filterMap_occurs' st.refs.stack start len o
  have hvalid' : FusedRefs.Valid S
      { st.refs with inv := rel, stack := clearRange st.refs.stack start len } := by
    refine ⟨hrelMulti, ?_⟩
    unfold FusedRefs.OwnedBound
    intro o
    change st.refs.cache.occurs o +
      ((clearRange st.refs.stack start len).filterMap id).occurs o +
      rootOccurs st.refs.root o ≤ rel.owned.occurs o
    rw [hrelOcc o]
    have hb := hbound o
    unfold FusedRefs.OwnedBound at hb
    change st.refs.cache.occurs o + st.refs.stackIds.occurs o +
      rootOccurs st.refs.root o ≤ st.refs.inv.owned.occurs o at hb
    have hp := hpart o
    omega
  have hinv' : FusedSourceInvariant S st' := by
    refine ⟨hvalid', ?_⟩
    show st.refs.root = st.root
    exact hroot
  refine ⟨hrelMulti, hrelOcc, hinv', ?_, ?_, ?_, ?_⟩
  · show (clearRange st.refs.stack start len).length = st.refs.stack.length
    exact clearRange_length st.refs.stack start len
  · rfl
  · intro i hi
    have hiLen : i < st.refs.stack.length := by
      have hs : st.stackLen = st.refs.stack.length := rfl
      omega
    show (clearRange st.refs.stack start len)[i]? = some none
    exact clearRange_getElem?_inside' st.refs.stack start len i hiLen hi.1 hi.2
  · intro i ho
    show (clearRange st.refs.stack start len)[i]? = st.refs.stack[i]?
    exact clearRange_getElem?_outside' st.refs.stack start len i ho

/-! ## F2 — `Fused.finishValue` -/

inductive FusedFinishOutcome where
  | depthBad
  | pending (e : Fail)
  | rootMissing
  | root (o : ObjId)

inductive FusedFinishResult (S : Singletons) (st : FusedSourceState) :
    FusedSourceState → FusedFinishOutcome → Prop
  | depthBad (h : st.depth ≠ 0) :
      FusedFinishResult S st st .depthBad
  | pending (e : Fail) (hd : st.depth = 0) (hp : st.pending = some e)
      (hrel : ∀ o ∈ FusedRefs.stackIds st.refs, o ∉ st.refs.inv.errRefs)
      (hword : ∀ o ∈ FusedRefs.stackIds st.refs,
        ∀ c : HeapObject, st.refs.inv.heap.lookup o = some c →
          ∃ w : RefcountWord, ReleaseWordMatches w c) :
      FusedFinishResult S st
        { st with
          pending := st.pending
          refs := { st.refs with
            inv := releaseOneAll st.refs.inv (FusedRefs.stackIds st.refs)
            stack := [] } }
        (.pending e)
  | rootMissing (hd : st.depth = 0) (hp : st.pending = none)
      (hr : st.root = none) :
      FusedFinishResult S st st .rootMissing
  | root (r : ObjId) (hd : st.depth = 0) (hp : st.pending = none)
      (hr : st.root = some r) (hown : r ∈ st.refs.inv.owned) :
      FusedFinishResult S st
        { st with
          root := none
          refs := { st.refs with root := none } }
        (.root r)

theorem Fused_finishValue_contract {S : Singletons}
    {st st' : FusedSourceState} {out : FusedFinishOutcome}
    (hst : FusedSourceInvariant S st)
    (hfin : FusedFinishResult S st st' out) :
    FusedSourceInvariant S st' ∧ Invocation.MultiSafe S st'.refs.inv ∧
      (out = .depthBad →
        st' = st ∧ st.depth ≠ 0) ∧
      (∀ e, out = .pending e →
        st'.refs.stack = [] ∧ st'.stackLen = 0 ∧
        st'.root = st.root ∧ st'.refs.root = st.refs.root ∧
        st'.depth = 0 ∧ st'.pending = some e ∧
        st'.refs.inv = releaseOneAll st.refs.inv (FusedRefs.stackIds st.refs) ∧
        ∀ o, st'.refs.inv.owned.occurs o =
          st.refs.inv.owned.occurs o -
            (FusedRefs.stackIds st.refs).occurs o) ∧
      (out = .rootMissing →
        st' = st ∧ st.depth = 0 ∧ st.pending = none ∧ st.root = none) ∧
      (∀ r, out = .root r →
        st'.root = none ∧ st'.refs.root = none ∧
        st'.depth = 0 ∧ st'.pending = none ∧
        st'.refs.stack = st.refs.stack ∧
        st'.refs.inv.owned.occurs r = st.refs.inv.owned.occurs r) := by
  have hvalid : st.refs.Valid S := hst.1
  have hroot : st.refs.root = st.root := hst.2
  have hmulti : Invocation.MultiSafe S st.refs.inv := hvalid.1
  have hbound : st.refs.OwnedBound := hvalid.2
  cases hfin with
  | depthBad hne =>
      refine ⟨⟨⟨hmulti, hbound⟩, hroot⟩, hmulti, ?_, ?_, ?_, ?_⟩
      · intro hout
        exact ⟨rfl, hne⟩
      · intro e hout
        cases hout
      · intro hout
        cases hout
      · intro r hout
        cases hout
  | pending e hd hp hrel hword =>
      let ids := FusedRefs.stackIds st.refs
      let rel := releaseOneAll st.refs.inv ids
      have hrr := releaseRange_multiSafe (S := S) (f := st.refs) hvalid hrel
      have hrelMulti : Invocation.MultiSafe S rel := hrr.1
      have hrelOcc : ∀ o, rel.owned.occurs o =
          st.refs.inv.owned.occurs o - ids.occurs o := hrr.2
      have hbound' : FusedRefs.OwnedBound
          { st.refs with inv := rel, stack := [] } := by
        unfold FusedRefs.OwnedBound
        intro o
        change st.refs.cache.occurs o +
          (([] : List (Option ObjId)).filterMap id).occurs o +
          rootOccurs st.refs.root o ≤ rel.owned.occurs o
        simp only [List.filterMap_nil, occurs_nil', Nat.zero_add]
        rw [hrelOcc o]
        have hb := hbound o
        unfold FusedRefs.OwnedBound at hb
        change st.refs.cache.occurs o + ids.occurs o +
          rootOccurs st.refs.root o ≤ st.refs.inv.owned.occurs o at hb
        omega
      refine ⟨⟨⟨hrelMulti, hbound'⟩, hroot⟩, hrelMulti, ?_, ?_, ?_, ?_⟩
      · intro hout
        cases hout
      · intro e' hout
        have heq : e' = e := by cases hout; rfl
        subst heq
        refine ⟨rfl, rfl, rfl, rfl, hd, hp, ?_, ?_⟩
        · show rel = releaseOneAll st.refs.inv ids
          rfl
        · intro o
          exact hrelOcc o
      · intro hout
        cases hout
      · intro r hout
        cases hout
  | rootMissing hd hp hr =>
      refine ⟨⟨⟨hmulti, hbound⟩, hroot⟩, hmulti, ?_, ?_, ?_, ?_⟩
      · intro hout
        cases hout
      · intro e hout
        cases hout
      · intro hout
        exact ⟨rfl, hd, hp, hr⟩
      · intro r hout
        cases hout
  | root r hd hp hr hown =>
      have hbound' : FusedRefs.OwnedBound
          { st.refs with root := none } := by
        unfold FusedRefs.OwnedBound
        intro o
        change st.refs.cache.occurs o + st.refs.stackIds.occurs o +
          rootOccurs none o ≤ st.refs.inv.owned.occurs o
        have hb := hbound o
        unfold FusedRefs.OwnedBound at hb
        change st.refs.cache.occurs o + st.refs.stackIds.occurs o +
          rootOccurs st.refs.root o ≤ st.refs.inv.owned.occurs o at hb
        rw [hroot, hr] at hb
        have hrootSome : rootOccurs (some r) o =
            (if r = o then 1 else 0) := by
          unfold rootOccurs
          change ([r] : List ObjId).occurs o = _
          rw [List.occurs_cons, occurs_nil', Nat.add_zero]
        have hrootNone : rootOccurs none o = 0 := by
          unfold rootOccurs
          exact occurs_nil' o
        rw [hrootSome] at hb
        rw [hrootNone]
        omega
      refine ⟨⟨⟨hmulti, hbound'⟩, ?_⟩, hmulti, ?_, ?_, ?_, ?_⟩
      · show none = (none : Option ObjId)
        rfl
      · intro hout
        cases hout
      · intro e hout
        cases hout
      · intro hout
        cases hout
      · intro r' hout
        have heq : r' = r := by cases hout; rfl
        subst heq
        exact ⟨rfl, rfl, hd, hp, rfl, rfl⟩

/-! ## Non-vacuity witnesses and axiom census -/

private def releaseWordOf (c : HeapObject) : RefcountWord :=
  { low := if c.immortal = true then refcountLaneMax else c.refcnt, high := 0 }

private theorem releaseWordMatches_of (c : HeapObject) (hlt : c.refcnt < 2 ^ 31) :
    ReleaseWordMatches (releaseWordOf c) c := by
  unfold ReleaseWordMatches releaseWordOf
  constructor
  · constructor
    · constructor
      · by_cases himm : c.immortal = true
        · rw [if_pos himm]
          exact refcountLaneMax_lt_modulus
        · rw [if_neg himm]
          change c.refcnt < refcountLaneModulus
          have hmod : refcountLaneModulus = 2 ^ 32 := by decide
          omega
      · change 0 < refcountLaneModulus
        have hmod : refcountLaneModulus = 2 ^ 32 := by decide
        rw [hmod]
        decide
    · intro himm
      rw [if_pos himm]
    · intro himmF
      have hnot : ¬ c.immortal = true := by simp [himmF]
      rw [if_neg hnot]
      change c.refcnt = c.refcnt ∧ c.refcnt < refcountLaneModulus ∧ (0 : Nat) = 0
      refine ⟨rfl, ?_, rfl⟩
      have hmod : refcountLaneModulus = 2 ^ 32 := by decide
      omega
  · intro _himmF
    exact hlt

private theorem sampleInvocation_lookup3 :
    sampleInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 1, immortal := false } := by
  rfl

private theorem sampleAcquire3Lookup :
    (sampleInvocation.acquire 3).heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 2, immortal := false } := by
  unfold Invocation.acquire Heap.incRef
  rw [Heap.lookup_modify_self, sampleInvocation_lookup3]
  rfl

private theorem sampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem scratchEmptyWF : ScratchState.empty.WF Mem.empty := by
  unfold ScratchState.WF ScratchState.empty
  rfl

private def fusedReleaseStack : List (Option ObjId) := [some 3, none, some 3]

private def fusedReleaseInv : Invocation := sampleInvocation.acquire 3

private def fusedReleaseState : FusedSourceState :=
  { refs := { inv := fusedReleaseInv, cache := [], stack := fusedReleaseStack, root := none }
    depth := 0
    pending := none
    onHeap := true
    scratch := ScratchState.empty
    root := none }

private def fusedReleaseResult : FusedSourceState :=
  { fusedReleaseState with
    refs := { fusedReleaseState.refs with
      inv := releaseOneAll fusedReleaseInv (rangeIds fusedReleaseStack 0 3)
      stack := clearRange fusedReleaseStack 0 3 } }

private theorem fusedReleaseInvariant :
    FusedSourceInvariant sampleSingletons fusedReleaseState := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · exact Invocation.acquire_multiSafe sampleMultiSafe (by decide)
  · unfold FusedRefs.OwnedBound
    intro o
    change ([] : List ObjId).occurs o +
        (fusedReleaseStack.filterMap id).occurs o + rootOccurs none o ≤
      (sampleInvocation.acquire 3).owned.occurs o
    have hstack : fusedReleaseStack.filterMap id = [3, 3] := rfl
    have hown : (sampleInvocation.acquire 3).owned = [3, 3] := rfl
    have hroot : rootOccurs (none : Option ObjId) o = 0 := occurs_nil' o
    rw [hstack, hown, hroot]
    change ([] : List ObjId).occurs o + ([3, 3] : List ObjId).occurs o + 0 ≤
      ([3, 3] : List ObjId).occurs o
    rw [show ([] : List ObjId).occurs o = 0 from rfl, Nat.zero_add, Nat.add_zero]
    exact Nat.le_refl _

theorem witness_Fused_releaseRange_duplicate :
    Invocation.MultiSafe sampleSingletons
        (releaseOneAll fusedReleaseInv (rangeIds fusedReleaseStack 0 3)) ∧
      FusedSourceInvariant sampleSingletons fusedReleaseResult ∧
      fusedReleaseResult.refs.stack = [none, none, none] ∧
      fusedReleaseResult.refs.inv.owned.occurs 3 = 0 ∧
      fusedReleaseResult.stackLen = fusedReleaseState.stackLen := by
  have hlen : 0 + 3 ≤ fusedReleaseState.stackLen := by decide
  have herr : ∀ o ∈ rangeIds fusedReleaseStack 0 3,
      o ∉ fusedReleaseInv.errRefs := by
    intro o ho
    have ho3 : o = 3 := by
      simpa [rangeIds, fusedReleaseStack] using ho
    rw [ho3]
    have herrEq : fusedReleaseInv.errRefs = [6] := rfl
    rw [herrEq]
    decide
  have hword : ∀ o ∈ rangeIds fusedReleaseStack 0 3,
      ∀ c : HeapObject, fusedReleaseInv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
    intro o ho c hc
    have ho3 : o = 3 := by
      simpa [rangeIds, fusedReleaseStack] using ho
    subst ho3
    have hlook : fusedReleaseInv.heap.lookup 3 =
        some { obj := .list [1, 7], refcnt := 2, immortal := false } :=
      sampleAcquire3Lookup
    rw [hlook] at hc
    injection hc with hcell
    subst hcell
    exact ⟨releaseWordOf _, releaseWordMatches_of _ (by decide)⟩
  have hres := Fused_releaseRange_contract (S := sampleSingletons)
    (st := fusedReleaseState) (mem := Mem.empty)
    fusedReleaseInvariant scratchEmptyWF hlen herr hword
  have hstackEval : clearRange fusedReleaseStack 0 3 = [none, none, none] := by decide
  refine ⟨hres.1, by simpa [fusedReleaseResult, fusedReleaseState] using hres.2.2.1,
    by simp [fusedReleaseResult, fusedReleaseState, hstackEval], ?_, ?_⟩
  · have h := hres.2.1 3
    change (releaseOneAll fusedReleaseInv (rangeIds fusedReleaseStack 0 3)).owned.occurs 3 = 0
    have h' : (releaseOneAll fusedReleaseInv (rangeIds fusedReleaseStack 0 3)).owned.occurs 3 =
        fusedReleaseInv.owned.occurs 3 - (rangeIds fusedReleaseStack 0 3).occurs 3 := by
      simpa [fusedReleaseState, fusedReleaseInv, fusedReleaseStack] using h
    rw [h']
    decide
  · rfl

private def fusedPendingState (e : Fail) : FusedSourceState :=
  { refs := { inv := sampleInvocation, cache := [], stack := [some 3], root := none }
    depth := 0
    pending := some e
    onHeap := true
    scratch := ScratchState.empty
    root := none }

private def fusedPendingResult (e : Fail) : FusedSourceState :=
  { fusedPendingState e with
    pending := (fusedPendingState e).pending
    refs := { (fusedPendingState e).refs with
      inv := releaseOneAll (fusedPendingState e).refs.inv
        (FusedRefs.stackIds (fusedPendingState e).refs)
      stack := [] } }

private theorem fusedPendingInvariant (e : Fail) :
    FusedSourceInvariant sampleSingletons (fusedPendingState e) := by
  refine ⟨⟨sampleMultiSafe, ?_⟩, rfl⟩
  unfold FusedRefs.OwnedBound
  intro o
  change ([] : List ObjId).occurs o +
      (([some 3] : List (Option ObjId)).filterMap id).occurs o +
      rootOccurs none o ≤ sampleInvocation.owned.occurs o
  have hstack : ([some 3] : List (Option ObjId)).filterMap id = [3] := rfl
  have hown : sampleInvocation.owned = [3] := rfl
  have hroot : rootOccurs (none : Option ObjId) o = 0 := occurs_nil' o
  rw [hstack, hown, hroot]
  change ([] : List ObjId).occurs o + ([3] : List ObjId).occurs o + 0 ≤
    ([3] : List ObjId).occurs o
  rw [show ([] : List ObjId).occurs o = 0 from rfl, Nat.zero_add, Nat.add_zero]
  exact Nat.le_refl _

private theorem fusedPendingHrel :
    ∀ o ∈ FusedRefs.stackIds (fusedPendingState Fail.pyError).refs,
      o ∉ (fusedPendingState Fail.pyError).refs.inv.errRefs := by
  intro o ho
  have ho3 : o = 3 := by
    simpa [fusedPendingState, FusedRefs.stackIds] using ho
  rw [ho3]
  change (3 : ObjId) ∉ sampleInvocation.errRefs
  have herrEq : sampleInvocation.errRefs = [6] := rfl
  rw [herrEq]
  decide

private theorem fusedPendingHword :
    ∀ o ∈ FusedRefs.stackIds (fusedPendingState Fail.pyError).refs,
      ∀ c : HeapObject, (fusedPendingState Fail.pyError).refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
  intro o ho c hc
  have ho3 : o = 3 := by
    simpa [fusedPendingState, FusedRefs.stackIds] using ho
  subst ho3
  have hlook : sampleInvocation.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 1, immortal := false } :=
    sampleInvocation_lookup3
  change sampleInvocation.heap.lookup 3 = some c at hc
  rw [hlook] at hc
  injection hc with hcell
  subst hcell
  exact ⟨releaseWordOf _, releaseWordMatches_of _ (by decide)⟩

private theorem fusedPendingContract (e : Fail)
    (hrel : ∀ o ∈ FusedRefs.stackIds (fusedPendingState e).refs,
      o ∉ (fusedPendingState e).refs.inv.errRefs)
    (hword : ∀ o ∈ FusedRefs.stackIds (fusedPendingState e).refs,
      ∀ c : HeapObject, (fusedPendingState e).refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c) :
    FusedSourceInvariant sampleSingletons (fusedPendingResult e) ∧
      Invocation.MultiSafe sampleSingletons (fusedPendingResult e).refs.inv ∧
      (fusedPendingResult e).refs.stack = [] ∧
      (fusedPendingResult e).stackLen = 0 ∧
      (fusedPendingResult e).pending = some e ∧
      ∀ o, (fusedPendingResult e).refs.inv.owned.occurs o =
        (fusedPendingState e).refs.inv.owned.occurs o -
          (FusedRefs.stackIds (fusedPendingState e).refs).occurs o := by
  have hfin : FusedFinishResult sampleSingletons (fusedPendingState e)
      (fusedPendingResult e) (.pending e) :=
    FusedFinishResult.pending e rfl rfl hrel hword
  have hres := Fused_finishValue_contract (S := sampleSingletons)
    (st := fusedPendingState e) (st' := fusedPendingResult e)
    (out := .pending e) (fusedPendingInvariant e) hfin
  have hp := hres.2.2.2.1 e rfl
  exact ⟨hres.1, hres.2.1, hp.1, hp.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

theorem witness_Fused_finishValue_pending :
    FusedSourceInvariant sampleSingletons (fusedPendingResult Fail.pyError) ∧
      Invocation.MultiSafe sampleSingletons (fusedPendingResult Fail.pyError).refs.inv ∧
      (fusedPendingResult Fail.pyError).refs.stack = [] ∧
      (fusedPendingResult Fail.pyError).pending = some Fail.pyError ∧
      (fusedPendingResult Fail.pyError).refs.inv.owned.occurs 3 = 0 := by
  have h := fusedPendingContract Fail.pyError fusedPendingHrel fusedPendingHword
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, ?_⟩
  have hocc := h.2.2.2.2.2 3
  simpa [fusedPendingState, FusedRefs.stackIds, sampleInvocation, List.occurs] using hocc

theorem witness_Fused_finishValue_pendingBadTape :
    FusedSourceInvariant sampleSingletons (fusedPendingResult Fail.badTape) ∧
      Invocation.MultiSafe sampleSingletons (fusedPendingResult Fail.badTape).refs.inv ∧
      (fusedPendingResult Fail.badTape).refs.stack = [] ∧
      (fusedPendingResult Fail.badTape).pending = some Fail.badTape ∧
      (FusedFinishOutcome.pending Fail.badTape : FusedFinishOutcome) ≠ .depthBad := by
  have hrel : ∀ o ∈ FusedRefs.stackIds (fusedPendingState Fail.badTape).refs,
      o ∉ (fusedPendingState Fail.badTape).refs.inv.errRefs := by
    intro o ho
    have ho3 : o = 3 := by
      simpa [fusedPendingState, FusedRefs.stackIds] using ho
    rw [ho3]
    change (3 : ObjId) ∉ sampleInvocation.errRefs
    have herrEq : sampleInvocation.errRefs = [6] := rfl
    rw [herrEq]
    decide
  have hword : ∀ o ∈ FusedRefs.stackIds (fusedPendingState Fail.badTape).refs,
      ∀ c : HeapObject, (fusedPendingState Fail.badTape).refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
    intro o ho c hc
    have ho3 : o = 3 := by
      simpa [fusedPendingState, FusedRefs.stackIds] using ho
    subst ho3
    have hlook : sampleInvocation.heap.lookup 3 =
        some { obj := .list [1, 7], refcnt := 1, immortal := false } :=
      sampleInvocation_lookup3
    change sampleInvocation.heap.lookup 3 = some c at hc
    rw [hlook] at hc
    injection hc with hcell
    subst hcell
    exact ⟨releaseWordOf _, releaseWordMatches_of _ (by decide)⟩
  have h := fusedPendingContract Fail.badTape hrel hword
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, ?_⟩
  intro hc
  cases hc

private def fusedEmptyState : FusedSourceState :=
  { refs := { inv := sampleInvocation, cache := [], stack := [], root := none }
    depth := 0
    pending := none
    onHeap := true
    scratch := ScratchState.empty
    root := none }

private theorem fusedEmptyInvariant :
    FusedSourceInvariant sampleSingletons fusedEmptyState := by
  refine ⟨⟨sampleMultiSafe, ?_⟩, rfl⟩
  unfold FusedRefs.OwnedBound
  intro o
  change ([] : List ObjId).occurs o +
      ([] : List ObjId).occurs o + rootOccurs none o ≤ sampleInvocation.owned.occurs o
  have hroot : rootOccurs (none : Option ObjId) o = 0 := occurs_nil' o
  rw [hroot]
  show (0 : Nat) + 0 + 0 ≤ sampleInvocation.owned.occurs o
  omega

theorem witness_Fused_finishValue_depthBad :
    let st := { fusedEmptyState with depth := 1 }
    FusedSourceInvariant sampleSingletons st ∧
      Invocation.MultiSafe sampleSingletons st.refs.inv ∧
      FusedFinishResult sampleSingletons st st .depthBad ∧
      (1 : Nat) ≠ 0 := by
  let st := { fusedEmptyState with depth := 1 }
  have hinv : FusedSourceInvariant sampleSingletons st := by
    refine ⟨⟨sampleMultiSafe, ?_⟩, rfl⟩
    unfold FusedRefs.OwnedBound
    intro o
    change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
      rootOccurs none o ≤ sampleInvocation.owned.occurs o
    have hroot : rootOccurs (none : Option ObjId) o = 0 := occurs_nil' o
    rw [hroot]
    show (0 : Nat) + 0 + 0 ≤ sampleInvocation.owned.occurs o
    omega
  have hfin : FusedFinishResult sampleSingletons st st .depthBad :=
    FusedFinishResult.depthBad (by decide : st.depth ≠ 0)
  have hres := Fused_finishValue_contract (S := sampleSingletons)
    (st := st) (st' := st) (out := .depthBad) hinv hfin
  exact ⟨hinv, hres.2.1, hfin, by decide⟩

theorem witness_Fused_finishValue_rootMissing :
    FusedSourceInvariant sampleSingletons fusedEmptyState ∧
      Invocation.MultiSafe sampleSingletons fusedEmptyState.refs.inv ∧
      FusedFinishResult sampleSingletons fusedEmptyState fusedEmptyState .rootMissing ∧
      FusedSourceInvariant sampleSingletons fusedEmptyState := by
  have hfin : FusedFinishResult sampleSingletons fusedEmptyState fusedEmptyState .rootMissing :=
    FusedFinishResult.rootMissing rfl rfl rfl
  have hres := Fused_finishValue_contract (S := sampleSingletons)
    (st := fusedEmptyState) (st' := fusedEmptyState)
    (out := .rootMissing) fusedEmptyInvariant hfin
  exact ⟨fusedEmptyInvariant, hres.2.1, hfin, hres.1⟩

private def fusedRootState : FusedSourceState :=
  { refs := { inv := sampleInvocation, cache := [], stack := [], root := some 3 }
    depth := 0
    pending := none
    onHeap := true
    scratch := ScratchState.empty
    root := some 3 }

private def fusedRootResult : FusedSourceState :=
  { fusedRootState with
    root := none
    refs := { fusedRootState.refs with root := none } }

private theorem fusedRootInvariant :
    FusedSourceInvariant sampleSingletons fusedRootState := by
  refine ⟨⟨sampleMultiSafe, ?_⟩, rfl⟩
  unfold FusedRefs.OwnedBound
  intro o
  change ([] : List ObjId).occurs o + ([] : List ObjId).occurs o +
    rootOccurs (some 3) o ≤ sampleInvocation.owned.occurs o
  have hown : sampleInvocation.owned = [3] := rfl
  have hroot : rootOccurs (some 3) o = ([3] : List ObjId).occurs o := by
    unfold rootOccurs
    change ([3] : List ObjId).occurs o = _
    rw [List.occurs_cons, occurs_nil', Nat.add_zero]
  rw [hown, hroot]
  show (0 : Nat) + 0 + ([3] : List ObjId).occurs o ≤
    ([3] : List ObjId).occurs o
  omega

theorem witness_Fused_finishValue_root :
    FusedSourceInvariant sampleSingletons fusedRootResult ∧
      Invocation.MultiSafe sampleSingletons fusedRootResult.refs.inv ∧
      fusedRootResult.root = none ∧
      fusedRootResult.refs.root = none ∧
      fusedRootResult.refs.stack = fusedRootState.refs.stack ∧
      fusedRootResult.refs.inv.owned.occurs 3 =
        fusedRootState.refs.inv.owned.occurs 3 ∧
      FusedFinishResult sampleSingletons fusedRootState fusedRootResult (.root 3) := by
  have hfin : FusedFinishResult sampleSingletons fusedRootState
      fusedRootResult (.root 3) :=
    FusedFinishResult.root 3 rfl rfl rfl (by decide : (3 : ObjId) ∈ sampleInvocation.owned)
  have hres := Fused_finishValue_contract (S := sampleSingletons)
    (st := fusedRootState) (st' := fusedRootResult) (out := .root 3)
    fusedRootInvariant hfin
  have hr := hres.2.2.2.2.2 3 rfl
  exact ⟨hres.1, hres.2.1, hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, hfin⟩

#print axioms Fail
#print axioms FusedSourceState
#print axioms FusedSourceState.stackLen
#print axioms FusedSourceInvariant
#print axioms rangeIds
#print axioms clearRange
#print axioms clearRange_length
#print axioms Fused_releaseRange_contract
#print axioms FusedFinishOutcome
#print axioms FusedFinishResult
#print axioms Fused_finishValue_contract
#print axioms witness_Fused_releaseRange_duplicate
#print axioms witness_Fused_finishValue_pending
#print axioms witness_Fused_finishValue_pendingBadTape
#print axioms witness_Fused_finishValue_depthBad
#print axioms witness_Fused_finishValue_rootMissing
#print axioms witness_Fused_finishValue_root

end Zjson.MemoryBridge
