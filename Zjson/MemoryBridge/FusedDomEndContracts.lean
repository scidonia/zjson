/-
Source-level contract for the fused-builder container-close method
`Fused.end` (`python/src/zigolean_dom.zig` lines 1764-1782) and the two soft
construction helpers it calls, `Fused.listSoft` and `Fused.dictSoft` (lines
1672-1684).

`Fused.end` pops the top frame, checks frame-kind parity, softly builds a list
or dictionary from the frame's stack slice, records the first construction
failure in `pending` and yields null on failure, releases the consumed stack
references on a null value, truncates the active stack to the frame start, and
pushes the built value or null placeholder into the enclosing container.
-/
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.FusedControlContracts
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.ReleaseInline

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source pins -/

private def endJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ endJoinLines xs

private def endSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (endJoinLines seg) else none

def fusedEndSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("Fused.listSoft_dictSoft", "python/src/zigolean_dom.zig", 1672, 1684,
      "    inline fn listSoft(self: *Fused, start: usize, len: usize) ?*PyObject {\n        return self.buildList(start, len) catch |e| {\n            self.note(e);\n            return null;\n        };\n    }\n\n    inline fn dictSoft(self: *Fused, start: usize, pairs: usize) ?*PyObject {\n        return self.buildDict(start, pairs) catch |e| {\n            self.note(e);\n            return null;\n        };\n    }")
  , ("Fused.end", "python/src/zigolean_dom.zig", 1764, 1782,
      "    inline fn end(self: *Fused, is_object: bool) Fail!void {\n        if (self.depth == 0) return error.BadTape;\n        const frame = self.frames[self.depth - 1];\n        if (frame.is_object != is_object) return error.BadTape;\n        self.depth -= 1;\n        const count = self.stack_len - frame.start;\n        var value: ?*PyObject = null;\n        if (!frame.failed) {\n            if (is_object) {\n                if (count % 2 != 0) return error.BadTape;\n                value = self.dictSoft(frame.start, count / 2);\n            } else {\n                value = self.listSoft(frame.start, count);\n            }\n        }\n        if (value == null) self.releaseRange(frame.start, count);\n        self.stack_len = frame.start;\n        try self.push(value);\n    }")
  ]

#eval do
  for entry in fusedEndSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match endSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Fused end source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Fused end source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Fused end source slice texts: {fusedEndSourceSliceTexts.length} rows match exactly"

theorem fusedEndSourceSliceTexts_length :
    fusedEndSourceSliceTexts.length = 2 := by
  decide

/-! ## End result, frame pop, release readiness and range release -/

inductive FusedEndResult where
  | ok    (st : FusedDomState) (m : Mem)
  | error (e : Fail) (st : FusedDomState) (m : Mem)

def FusedEndResult.ofPush : FusedPushResult → FusedEndResult
  | .ok st m => .ok st m
  | .error e st m => .error e st m

def popLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: popLast xs

theorem popLast_append_single {α : Type} (l : List α) (a : α) :
    popLast (l ++ [a]) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          change x :: popLast ((y :: ys) ++ [a]) = x :: y :: ys
          rw [ih]

def popLastFrame (st : FusedDomState) : FusedDomState :=
  { st with base := { st.base with
      frames := popLast st.base.frames } }

theorem popLastFrame_of_split {st : FusedDomState} {rest : List FusedFrame}
    {f : FusedFrame} (h : st.base.frames = rest ++ [f]) :
    popLastFrame st =
      { st with base := { st.base with frames := rest } } := by
  unfold popLastFrame
  simp [h, popLast_append_single]

def ReleaseReady (inv : Invocation) (ids : List ObjId) : Prop :=
  (∀ o ∈ ids, o ∉ inv.errRefs) ∧
  (∀ o ∈ ids, ∀ c : HeapObject, inv.heap.lookup o = some c →
      ∃ w : RefcountWord, ReleaseWordMatches w c)

def FusedDomState.releaseRangeDom (st : FusedDomState) (start len : Nat) :
    FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        inv := releaseOneAll st.base.refs.inv
          (rangeIds st.base.refs.stack start len),
        stack := clearRange st.base.refs.stack start len } } }

def FusedDomState.truncateStackDom (st : FusedDomState) (n : Nat) :
    FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        stack := st.base.refs.stack.take n } } }

def FusedDomState.noteDom (st : FusedDomState) (e : Fail) :
    FusedDomState :=
  { st with base := { st.base with
      pending := if st.base.pending = none then some e else st.base.pending } }

def FusedDomState.setInvDom (st : FusedDomState) (inv : Invocation) :
    FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with inv := inv } } }

def FusedDomState.setStackDom (st : FusedDomState)
    (slots : List (Option ObjId)) : FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with stack := slots } } }

def FusedDomState.noteInvDom (st : FusedDomState) (e : Fail)
    (inv : Invocation) : FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with inv := inv },
      pending := if st.base.pending = none then some e else st.base.pending } }

/-! ## Small occurrence and list helpers -/

private theorem end_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem end_occurs_nil (o : ObjId) :
    ([] : List ObjId).occurs o = 0 := rfl

private theorem end_occurs_sublist {l₁ l₂ : List ObjId} {o : ObjId}
    (h : List.Sublist l₁ l₂) : l₁.occurs o ≤ l₂.occurs o := by
  have hf := h.filter (fun x => decide (x = o))
  exact hf.length_le

private theorem end_tracked_eq (st : FusedDomState) (o : ObjId) :
    st.trackedOccurs o =
      st.base.refs.stackIds.occurs o +
        rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds rootOccurs
  rw [end_occurs_append, end_occurs_append]
  cases st.base.keyCache with
  | none => rfl
  | some kc => simp

private theorem end_rootOccurs_none (o : ObjId) :
    rootOccurs (none : Option ObjId) o = 0 := by
  unfold rootOccurs
  exact end_occurs_nil o

private theorem end_rootOccurs_some (a o : ObjId) :
    rootOccurs (some a) o = (if a = o then 1 else 0) := by
  unfold rootOccurs
  change ([a] : List ObjId).occurs o = _
  rw [List.occurs_cons, end_occurs_nil, Nat.add_zero]

private theorem end_filterMap_eq_nil_of_all_none {α : Type}
    (l : List (Option α)) (h : ∀ x ∈ l, x = none) :
    l.filterMap id = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have ha : a = none := h a (by simp)
      have hrest : ∀ x ∈ rest, x = none :=
        fun x hx => h x (by simp [hx])
      simp [ha, ih hrest]

private theorem end_filterMap_eq_nil_of_all_index_none {α : Type}
    (l : List (Option α))
    (h : ∀ i, i < l.length → l[i]? = some none) :
    l.filterMap id = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have ha : a = none := by
        have h0 := h 0 (by simp)
        simpa using h0
      have hrest : ∀ i, i < rest.length →
          rest[i]? = some none := by
        intro i hi
        have h' := h (i + 1) (by simp; omega)
        simpa [List.getElem?_cons_succ] using h'
      rw [List.filterMap_cons]
      simp [ha, ih hrest]

private theorem end_filterMap_take_eq_of_suffix_none
    (slots : List (Option ObjId)) (n : Nat)
    (hn : n ≤ slots.length)
    (hnone : ∀ i, n ≤ i → i < slots.length → slots[i]? = some none) :
    (slots.take n).filterMap id = slots.filterMap id := by
  induction slots generalizing n with
  | nil => simp
  | cons a rest ih =>
      cases n with
      | zero =>
          have hm : (a :: rest).filterMap id = [] :=
            end_filterMap_eq_nil_of_all_index_none (a :: rest)
              (fun i hi => hnone i (by omega) hi)
          simpa using hm
      | succ k =>
          have hk : k ≤ rest.length := by simpa using hn
          have hnone' : ∀ i, k ≤ i → i < rest.length →
              rest[i]? = some none := by
            intro i hi1 hi2
            have h := hnone (i + 1) (by omega) (by simp only [List.length_cons]; omega)
            simpa [List.getElem?_cons_succ] using h
          have hih := ih k hk hnone'
          rw [List.take_succ_cons]
          cases a with
          | none => simp [hih]
          | some x => simp [hih]

private theorem end_rangeIds_eq_drop (slots : List (Option ObjId)) (start : Nat)
    (h : start ≤ slots.length) :
    rangeIds slots start (slots.length - start) =
      (slots.drop start).filterMap id := by
  unfold rangeIds
  have hlen : (slots.drop start).length = slots.length - start :=
    List.length_drop
  rw [← hlen]
  have ht : (slots.drop start).take (slots.drop start).length =
      slots.drop start := List.take_of_length_le (Nat.le_refl _)
  rw [ht]

private theorem end_filterMap_take_drop_occurs
    (slots : List (Option ObjId)) (start : Nat) (o : ObjId) :
    (slots.filterMap id).occurs o =
      ((slots.take start).filterMap id).occurs o +
      ((slots.drop start).filterMap id).occurs o := by
  have h := List.take_append_drop start slots
  calc (slots.filterMap id).occurs o
      = ((slots.take start ++ slots.drop start).filterMap id).occurs o := by rw [h]
    _ = (((slots.take start).filterMap id) ++
          ((slots.drop start).filterMap id)).occurs o := by rw [List.filterMap_append]
    _ = ((slots.take start).filterMap id).occurs o +
          ((slots.drop start).filterMap id).occurs o := end_occurs_append _ _ _

/-! ## Range and clear helpers re-proved locally -/

private theorem end_filterMap_cons_occurs (x : Option ObjId)
    (xs : List (Option ObjId)) (o : ObjId) :
    ((x :: xs).filterMap id).occurs o =
      (match x with | some a => (if a = o then 1 else 0) | none => 0) +
        (xs.filterMap id).occurs o := by
  cases x with
  | none =>
      simp only [List.filterMap_cons_none]
      simp [end_occurs_nil]
  | some a =>
      have hf : (some a :: xs).filterMap id = a :: xs.filterMap id := by
        simp
      rw [hf, List.occurs_cons]

private theorem end_rangeIds_cons_zero_succ (x : Option ObjId)
    (xs : List (Option ObjId)) (len : Nat) :
    rangeIds (x :: xs) 0 (len + 1) =
      (match x with | some a => [a] | none => []) ++ rangeIds xs 0 len := by
  unfold rangeIds
  simp only [List.drop_zero, List.take_succ_cons, List.drop_zero]
  cases x <;> simp

private theorem end_rangeIds_zero_zero (slots : List (Option ObjId)) :
    rangeIds slots 0 0 = [] := by
  simp [rangeIds]

private theorem end_rangeIds_cons_zero_zero (x : Option ObjId)
    (xs : List (Option ObjId)) :
    rangeIds (x :: xs) 0 0 = [] := by
  simp [rangeIds]

private theorem end_rangeIds_cons_succ (x : Option ObjId)
    (xs : List (Option ObjId)) (start len : Nat) :
    rangeIds (x :: xs) (start + 1) len = rangeIds xs start len := by
  unfold rangeIds
  rw [List.drop_succ_cons]

private theorem end_clearRange_cons_zero_zero (x : Option ObjId)
    (xs : List (Option ObjId)) :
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

private theorem end_clearRange_cons_zero_succ (x : Option ObjId)
    (xs : List (Option ObjId)) (len : Nat) :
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

private theorem end_clearRange_cons_succ (x : Option ObjId)
    (xs : List (Option ObjId)) (start len : Nat) :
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

private theorem end_clearRange_filterMap_occurs (slots : List (Option ObjId))
    (start len : Nat) (o : ObjId) :
    ((clearRange slots start len).filterMap id).occurs o +
      (rangeIds slots start len).occurs o =
        (slots.filterMap id).occurs o := by
  induction slots generalizing start len with
  | nil =>
      simp [clearRange, rangeIds]
      exact (end_occurs_nil o).symm
  | cons x xs ih =>
      cases start with
      | zero =>
          cases len with
          | zero =>
              have hx := ih 0 0
              rw [end_rangeIds_zero_zero, end_occurs_nil, Nat.add_zero] at hx
              rw [end_clearRange_cons_zero_zero, end_rangeIds_cons_zero_zero,
                end_filterMap_cons_occurs x xs o,
                end_filterMap_cons_occurs x (clearRange xs 0 0) o,
                end_occurs_nil, Nat.add_zero]
              omega
          | succ len =>
              have hx := ih 0 len
              rw [end_clearRange_cons_zero_succ x xs len,
                end_rangeIds_cons_zero_succ x xs len]
              cases x with
              | none =>
                  simp only [end_filterMap_cons_occurs none (clearRange xs 0 len) o,
                    end_filterMap_cons_occurs none xs o,
                    end_occurs_append ([] : List ObjId) (rangeIds xs 0 len) o,
                    end_occurs_nil, Nat.zero_add]
                  exact hx
              | some a =>
                  rw [end_filterMap_cons_occurs none (clearRange xs 0 len) o,
                    end_filterMap_cons_occurs (some a) xs o,
                    end_occurs_append ([a] : List ObjId) (rangeIds xs 0 len) o,
                    List.occurs_cons, end_occurs_nil, Nat.add_zero]
                  simp only [Nat.zero_add]
                  omega
      | succ start =>
          have hx := ih start len
          rw [end_clearRange_cons_succ x xs start len,
            end_rangeIds_cons_succ x xs start len]
          cases x with
          | none =>
              rw [end_filterMap_cons_occurs none (clearRange xs start len) o,
                end_filterMap_cons_occurs none xs o]
              simp only [Nat.zero_add]
              exact hx
          | some a =>
              rw [end_filterMap_cons_occurs (some a) (clearRange xs start len) o,
                end_filterMap_cons_occurs (some a) xs o]
              omega

/-! ## Range-release contract over the DOM receiver state -/

private theorem rangeIds_sublist_stackIds (st : FusedDomState)
    (start len : Nat) :
    List.Sublist (rangeIds st.base.refs.stack start len)
      st.base.refs.stackIds := by
  unfold rangeIds FusedRefs.stackIds
  exact List.Sublist.filterMap id
    ((List.take_sublist len (List.drop start st.base.refs.stack)).trans
      (List.drop_sublist start st.base.refs.stack))

private theorem releaseRangeDom_contract {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st)
    {start len : Nat}
    (hlen : start + len ≤ st.base.refs.stack.length)
    (hready : ReleaseReady st.base.refs.inv
      (rangeIds st.base.refs.stack start len)) :
    FusedDomInv S m (st.releaseRangeDom start len) ∧
      Invocation.MultiSafe S (st.releaseRangeDom start len).base.refs.inv ∧
      (∀ o, (st.releaseRangeDom start len).base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o -
          (rangeIds st.base.refs.stack start len).occurs o) ∧
      (st.releaseRangeDom start len).base.refs.stack.length =
        st.base.refs.stack.length ∧
      (∀ i, start ≤ i ∧ i < start + len →
        (st.releaseRangeDom start len).base.refs.stack[i]? = some none) ∧
      (∀ i, i < start ∨ start + len ≤ i →
        (st.releaseRangeDom start len).base.refs.stack[i]? =
          st.base.refs.stack[i]?) := by
  let st' : FusedDomState := st.releaseRangeDom start len
  change FusedDomInv S m st' ∧
    Invocation.MultiSafe S st'.base.refs.inv ∧
    (∀ o, st'.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o -
        (rangeIds st.base.refs.stack start len).occurs o) ∧
    st'.base.refs.stack.length = st.base.refs.stack.length ∧
    (∀ i, start ≤ i ∧ i < start + len →
      st'.base.refs.stack[i]? = some none) ∧
    (∀ i, i < start ∨ start + len ≤ i →
      st'.base.refs.stack[i]? = st.base.refs.stack[i]?)
  let ids := rangeIds st.base.refs.stack start len
  let rel := releaseOneAll st.base.refs.inv ids
  let cleared := clearRange st.base.refs.stack start len
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstarts, hscratch,
    hkcInv⟩ := hvalid
  let src : FusedSourceState :=
    { refs := st.base.refs
      depth := st.base.frames.length
      pending := st.base.pending
      onHeap := st.base.onHeap
      scratch := st.base.scratch
      root := st.base.refs.root }
  have hsrc : FusedSourceInvariant S src := ⟨hrefsValid, rfl⟩
  have hscratchSrc : src.scratch.WF m := hscratch
  have hlenSrc : start + len ≤ src.stackLen := hlen
  have hrel := Fused_releaseRange_contract (S := S) (st := src) (mem := m)
    hsrc hscratchSrc hlenSrc hready.1 hready.2
  obtain ⟨hrelMulti, hrelOcc, hsrcInv', hstackLenSrc, -, hinside, houtside⟩ := hrel
  have hrelMulti' : Invocation.MultiSafe S rel := by
    simpa [src, ids, rel] using hrelMulti
  have hrelOcc' : ∀ o, rel.owned.occurs o =
      st.base.refs.inv.owned.occurs o - ids.occurs o := by
    intro o
    simpa [src, ids, rel] using hrelOcc o
  have hstackLen' : st'.base.refs.stack.length = st.base.refs.stack.length := by
    show (clearRange st.base.refs.stack start len).length = st.base.refs.stack.length
    exact clearRange_length st.base.refs.stack start len
  have hinside' : ∀ i, start ≤ i ∧ i < start + len →
      st'.base.refs.stack[i]? = some none := by
    intro i hi
    simpa [src, cleared, st', FusedDomState.releaseRangeDom] using hinside i hi
  have houtside' : ∀ i, i < start ∨ start + len ≤ i →
      st'.base.refs.stack[i]? = st.base.refs.stack[i]? := by
    intro i hi
    simpa [src, cleared, st', FusedDomState.releaseRangeDom] using houtside i hi
  have hsubl := rangeIds_sublist_stackIds st start len
  have hrelValid : FusedRefs.Valid S
      { st.base.refs with inv := rel, stack := cleared } := by
    simpa [src, ids, rel, cleared] using hsrcInv'.1
  have hvalid' : FusedBuilderValid S m st'.base := by
    refine ⟨hrelValid, ?_, hcapLe, hframesLe, ?_, ?_, ?_⟩
    · show cleared.length ≤ st.base.stackCap
      rw [show cleared.length = st.base.refs.stack.length from
        clearRange_length st.base.refs.stack start len]
      exact hstackLe
    · intro f hf
      have hf' := hstarts f hf
      show f.start ≤ cleared.length
      rw [show cleared.length = st.base.refs.stack.length from
        clearRange_length st.base.refs.stack start len]
      exact hf'
    · show st.base.scratch.WF m
      exact hscratch
    · intro kc hkc
      rcases hkcInv kc hkc with ⟨hslots, hused, hle, hocc, hbound⟩
      refine ⟨hslots, hused, hle, hocc, ?_⟩
      intro x
      have hrelx := hrelOcc' x
      have htr := end_tracked_eq st x
      have hkc' : st.base.keyCache = some kc := hkc
      rw [hkc'] at htr
      dsimp only at htr
      have hidLe := end_occurs_sublist (o := x) hsubl
      have hb := htracked x
      rw [htr] at hb
      dsimp only [ids] at hrelx hidLe
      show kc.ids.occurs x ≤ rel.owned.occurs x
      rw [hrelx]
      omega
  have hord' : (st'.base.frames.map FusedFrame.start).Pairwise (· ≤ ·) := hford
  have hheap' : st'.base.onHeap = true →
      0 < st'.base.stackCap ∧ ∃ p : Ptr,
        st'.stackPtr = some p ∧ FusedDomStackCell st' p m := by
    intro hon
    have hon' : st.base.onHeap = true := hon
    obtain ⟨hcapPos, p, hptr, hcell⟩ := hheap hon'
    refine ⟨hcapPos, p, hptr, ?_⟩
    unfold FusedDomStackCell at hcell ⊢
    obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors, hread⟩ := hcell
    refine ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors, ?_⟩
    intro j hj
    have hlenEq : cleared.length = st.base.refs.stack.length :=
      clearRange_length st.base.refs.stack start len
    have hj' : j < st.base.refs.stack.length * fusedStackElemSize := by
      rw [← hlenEq]
      exact hj
    exact hread j hj'
  have hinline' : st'.base.onHeap = false →
      st'.stackPtr = none ∧
        (st'.base.stackCap = 0 ∨ st'.base.stackCap = fusedInlineNodes) :=
    hinline
  have hcache' : (st'.base.keyCache = none ↔ st'.cachePtr = none) ∧
      ∀ kc, st'.base.keyCache = some kc →
        ∃ cp : Ptr, st'.cachePtr = some cp ∧ FusedDomCacheCell st' cp m :=
    hcache
  have htracked' : ∀ o, st'.trackedOccurs o ≤
      st'.base.refs.inv.owned.occurs o := by
    intro o
    have htr' := end_tracked_eq st' o
    have hb := htracked o
    rw [end_tracked_eq st o] at hb
    have hsum := end_clearRange_filterMap_occurs st.base.refs.stack start len o
    have hidLe := end_occurs_sublist (o := o) hsubl
    have hrelx := hrelOcc' o
    have htr'2 : st'.trackedOccurs o =
        (cleared.filterMap id).occurs o +
          rootOccurs st.base.refs.root o +
          (match st.base.keyCache with
           | none => 0
           | some kc => kc.ids.occurs o) := by
      rw [htr']
      simp [st', FusedDomState.releaseRangeDom, FusedRefs.stackIds, cleared]
    have hstInvEq : st'.base.refs.inv = rel := rfl
    have hb' : ((st.base.refs.stack.filterMap id).occurs o +
        rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o)) ≤
        st.base.refs.inv.owned.occurs o := by
      simpa [FusedRefs.stackIds] using hb
    rw [hstInvEq, htr'2, hrelx]
    dsimp only [cleared, ids] at hrelx hsum ⊢
    omega
  have hinv' : FusedDomInv S m st' := by
    refine ⟨hwf, hvalid', hord', hheap', hinline', hcache', ?_, htracked',
      hdist1, hdist2, hdist3⟩
    · show st'.base.refs.cache = []
      exact hcacheEmpty
  refine ⟨hinv', ?_, ?_, ?_, ?_, ?_⟩
  · exact hrelMulti'
  · intro o
    exact hrelOcc' o
  · exact hstackLen'
  · exact hinside'
  · exact houtside'

/-! ## Frame pop, truncation and build-result pre-states -/

private theorem end_pairwise_prefix_le {l : List Nat} {a : Nat}
    (h : (l ++ [a]).Pairwise (· ≤ ·)) :
    l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x ≤ a := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      have h' : (b :: (bs ++ [a])).Pairwise (· ≤ ·) := by simpa using h
      rw [List.pairwise_cons] at h'
      obtain ⟨hhead, htail⟩ := h'
      obtain ⟨hpw, hle⟩ := ih htail
      refine ⟨?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro x hx
        exact hhead x (List.mem_append.mpr (Or.inl hx))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hhead a (by simp)
        · exact hle x hx'

private theorem frames_prefix_le_last {rest : List FusedFrame} {f : FusedFrame}
    (h : (rest.map FusedFrame.start ++ [f.start]).Pairwise (· ≤ ·)) :
    ∀ g ∈ rest, g.start ≤ f.start := by
  intro g hg
  exact (end_pairwise_prefix_le h).2 g.start (List.mem_map_of_mem hg)

private theorem popLastFrame_inv_of_split {S : Singletons} {m : Mem}
    {st : FusedDomState} {rest : List FusedFrame} {f : FusedFrame}
    (hst : FusedDomInv S m st)
    (hframes : st.base.frames = rest ++ [f]) :
    FusedDomInv S m (popLastFrame st) := by
  let restSt : FusedDomState :=
    { st with base := { st.base with frames := rest } }
  have hEq : popLastFrame st = restSt := popLastFrame_of_split hframes
  rw [hEq]
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstarts, hscratch,
    hkcInv⟩ := hvalid
  have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise (· ≤ ·) := by
    have h := hford
    rw [hframes, List.map_append] at h
    exact h
  have hframeOrd : (rest.map FusedFrame.start).Pairwise (· ≤ ·) :=
    (end_pairwise_prefix_le hordSplit).1
  have hvalid' : FusedBuilderValid S m restSt.base := by
    refine ⟨hrefsValid, hstackLe, hcapLe, ?_, ?_, hscratch, hkcInv⟩
    · show rest.length ≤ maxFrames
      have hlen : (rest ++ [f]).length = rest.length + 1 := by simp
      have hfr := hframesLe
      rw [hframes, hlen] at hfr
      omega
    · intro g hg
      exact hstarts g (by rw [hframes]; exact List.mem_append.mpr (Or.inl hg))
  refine ⟨hwf, hvalid', ?_, hheap, hinline, hcache, hcacheEmpty, htracked,
    hdist1, hdist2, hdist3⟩
  · show (rest.map FusedFrame.start).Pairwise (· ≤ ·)
    exact hframeOrd

private theorem truncateStack_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} {n : Nat}
    (hst : FusedDomInv S m st)
    (hn : n ≤ st.base.refs.stack.length)
    (hnone : ∀ i, n ≤ i → i < st.base.refs.stack.length →
      st.base.refs.stack[i]? = some none)
    (hstarts : ∀ f ∈ st.base.frames, f.start ≤ n) :
    FusedDomInv S m (st.truncateStackDom n) ∧
      Invocation.MultiSafe S (st.truncateStackDom n).base.refs.inv := by
  let st' := st.truncateStackDom n
  have hfilter : (st.base.refs.stack.take n).filterMap id =
      st.base.refs.stack.filterMap id :=
    end_filterMap_take_eq_of_suffix_none st.base.refs.stack n hn hnone
  have hlenTake : (st.base.refs.stack.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left hn]
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstartsOld, hscratch,
    hkcInv⟩ := hvalid
  have hmulti : Invocation.MultiSafe S st.base.refs.inv := hrefsValid.1
  have hOwned' : st'.base.refs.OwnedBound := by
    intro o
    have hb := hrefsValid.2 o
    change st.base.refs.cache.occurs o +
        (st.base.refs.stack.filterMap id).occurs o +
          rootOccurs st.base.refs.root o ≤ st.base.refs.inv.owned.occurs o at hb
    show st.base.refs.cache.occurs o +
        ((st.base.refs.stack.take n).filterMap id).occurs o +
          rootOccurs st.base.refs.root o ≤ st.base.refs.inv.owned.occurs o
    rw [hfilter]
    exact hb
  have hvalid' : FusedBuilderValid S m st'.base := by
    refine ⟨⟨hmulti, hOwned'⟩, ?_, hcapLe, hframesLe, ?_, hscratch, hkcInv⟩
    · show (st.base.refs.stack.take n).length ≤ st.base.stackCap
      rw [hlenTake]
      omega
    · intro g hg
      have := hstarts g hg
      show g.start ≤ (st.base.refs.stack.take n).length
      rw [hlenTake]
      exact this
  have hstackIdsEq : st'.base.refs.stackIds = st.base.refs.stackIds := by
    show (st.base.refs.stack.take n).filterMap id = st.base.refs.stack.filterMap id
    exact hfilter
  have htrackedEq : ∀ o, st'.trackedOccurs o = st.trackedOccurs o := by
    intro o
    rw [end_tracked_eq st' o, end_tracked_eq st o]
    change ((st.base.refs.stack.take n).filterMap id).occurs o +
        rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) =
      (st.base.refs.stack.filterMap id).occurs o +
        rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o)
    rw [hfilter]
  have hheap' : st'.base.onHeap = true →
      0 < st'.base.stackCap ∧ ∃ p : Ptr,
        st'.stackPtr = some p ∧ FusedDomStackCell st' p m := by
    intro hon
    obtain ⟨hcapPos, p, hptr, hcell⟩ := hheap hon
    refine ⟨hcapPos, p, hptr, ?_⟩
    unfold FusedDomStackCell at hcell ⊢
    obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors,
      hread⟩ := hcell
    refine ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors, ?_⟩
    intro j hj
    have hj : j < (st.base.refs.stack.take n).length * fusedStackElemSize := by
      simpa [st', FusedDomState.truncateStackDom] using hj
    have hj' : j < st.base.refs.stack.length * fusedStackElemSize := by
      rw [hlenTake] at hj
      have hmul := Nat.mul_le_mul_right fusedStackElemSize hn
      omega
    exact hread j hj'
  have htracked' : ∀ o, st'.trackedOccurs o ≤
      st'.base.refs.inv.owned.occurs o := by
    intro o
    rw [htrackedEq o]
    exact htracked o
  have hinv' : FusedDomInv S m st' := by
    refine ⟨hwf, hvalid', hford, hheap', hinline, hcache, hcacheEmpty,
      htracked', hdist1, hdist2, hdist3⟩
  exact ⟨hinv', by simp only [st', FusedDomState.truncateStackDom]; exact hmulti⟩

def fusedBuildPre (st : FusedDomState) (inv : Invocation) (start : Nat) :
    FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        inv := inv
        stack := st.base.refs.stack.take start } } }

private theorem buildPre_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} {t : Invocation} {start : Nat}
    {L : List ObjId} {fresh : ObjId}
    (hst : FusedDomInv S m st)
    (hMulti : Invocation.MultiSafe S t)
    (hstartLe : start ≤ st.base.refs.stack.length)
    (hstarts : ∀ g ∈ st.base.frames, g.start ≤ start)
    (hprefix : ∀ x, st.base.refs.stackIds.occurs x =
      ((st.base.refs.stack.take start).filterMap id).occurs x + L.occurs x)
    (hown : ∀ x, t.owned.occurs x =
      st.base.refs.inv.owned.occurs x - L.occurs x +
        (if x = fresh then 1 else 0))
    (hfreshOld : st.base.refs.inv.owned.occurs fresh = 0)
    (hLfresh : L.occurs fresh = 0) :
    let stPre := fusedBuildPre st t start
    FusedDomInv S m stPre ∧
      Invocation.MultiSafe S t ∧
      (∀ x, stPre.trackedOccurs x ≤ t.owned.occurs x) ∧
      stPre.trackedOccurs fresh = 0 ∧
      (∀ x, fresh = x → stPre.trackedOccurs x + 1 ≤ t.owned.occurs x) := by
  intro stPre
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstartsOld, hscratch,
    hkcInv⟩ := hvalid
  have hlenTake : (st.base.refs.stack.take start).length = start := by
    rw [List.length_take, Nat.min_eq_left hstartLe]
  have htrRel : ∀ x, stPre.trackedOccurs x + L.occurs x =
      st.trackedOccurs x := by
    intro x
    have h1 := end_tracked_eq stPre x
    have h2 := end_tracked_eq st x
    rw [h1, h2]
    have hpre := hprefix x
    change ((st.base.refs.stack.take start).filterMap id).occurs x +
        rootOccurs st.base.refs.root x +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs x) + L.occurs x =
      st.base.refs.stackIds.occurs x +
        rootOccurs st.base.refs.root x +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs x)
    rw [hpre]
    omega
  have htrackedNew : ∀ x, stPre.trackedOccurs x ≤ t.owned.occurs x := by
    intro x
    have hrel := htrRel x
    have hb := htracked x
    rw [hown x]
    by_cases hxf : x = fresh
    · subst x
      simp only [if_pos rfl]
      omega
    · simp only [if_neg hxf]
      omega
  have hfreshTracked : stPre.trackedOccurs fresh = 0 := by
    have hrel := htrRel fresh
    have hb := htracked fresh
    rw [hfreshOld] at hb
    omega
  have hslack : ∀ x, fresh = x →
      stPre.trackedOccurs x + 1 ≤ t.owned.occurs x := by
    intro x hx
    subst x
    rw [hfreshTracked, hown fresh, hfreshOld, hLfresh]
    simp
  have hOwned' : stPre.base.refs.OwnedBound := by
    intro x
    have hcacheOcc : stPre.base.refs.cache.occurs x = 0 := by
      have hc : stPre.base.refs.cache = st.base.refs.cache := rfl
      rw [hc, hcacheEmpty]
      rfl
    have htr := end_tracked_eq stPre x
    have htb := htrackedNew x
    have hkcNonneg : 0 ≤ (match stPre.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs x) := by
      cases stPre.base.keyCache <;> simp
    change stPre.base.refs.cache.occurs x + stPre.base.refs.stackIds.occurs x +
      rootOccurs stPre.base.refs.root x ≤ t.owned.occurs x
    rw [hcacheOcc]
    rw [htr] at htb
    omega
  have hkcInv' : ∀ kc, stPre.base.keyCache = some kc →
      KeyCacheState.Inv t kc := by
    intro kc hkcsome
    have hkcsome' : st.base.keyCache = some kc := hkcsome
    rcases hkcInv kc hkcsome' with ⟨hslots, hused, hle, hocc, hbound⟩
    refine ⟨hslots, hused, hle, hocc, ?_⟩
    intro x
    have hrel := htrRel x
    have hb := htracked x
    rw [hown x]
    have htrPre := end_tracked_eq stPre x
    rw [hkcsome] at htrPre
    dsimp only at htrPre
    have hkcLePre : kc.ids.occurs x ≤ stPre.trackedOccurs x := by
      rw [htrPre]
      omega
    by_cases hxf : x = fresh
    · subst x
      simp only [if_pos rfl]
      omega
    · simp only [if_neg hxf]
      omega
  have hvalid' : FusedBuilderValid S m stPre.base := by
    refine ⟨⟨hMulti, hOwned'⟩, ?_, hcapLe, ?_, ?_, ?_, ?_⟩
    · show (st.base.refs.stack.take start).length ≤ st.base.stackCap
      rw [hlenTake]
      omega
    · show st.base.frames.length ≤ maxFrames
      exact hframesLe
    · intro g hg
      have := hstarts g hg
      show g.start ≤ (st.base.refs.stack.take start).length
      rw [hlenTake]
      exact this
    · show st.base.scratch.WF m
      exact hscratch
    · intro kc hkc
      exact hkcInv' kc hkc
  have hheap' : stPre.base.onHeap = true →
      0 < stPre.base.stackCap ∧ ∃ p : Ptr,
        stPre.stackPtr = some p ∧ FusedDomStackCell stPre p m := by
    intro hon
    obtain ⟨hcapPos, p, hptr, hcell⟩ := hheap hon
    refine ⟨hcapPos, p, hptr, ?_⟩
    unfold FusedDomStackCell at hcell ⊢
    obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hownC, hext, hrefs, hbors,
      hread⟩ := hcell
    refine ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hownC, hext, hrefs, hbors, ?_⟩
    intro j hj
    have hj : j < (st.base.refs.stack.take start).length * fusedStackElemSize := by
      simpa [stPre, fusedBuildPre] using hj
    have hj' : j < st.base.refs.stack.length * fusedStackElemSize := by
      rw [hlenTake] at hj
      have hmul := Nat.mul_le_mul_right fusedStackElemSize hstartLe
      omega
    exact hread j hj'
  have hinv' : FusedDomInv S m stPre := by
    refine ⟨hwf, hvalid', hford, hheap', hinline, hcache, hcacheEmpty,
      htrackedNew, hdist1, hdist2, hdist3⟩
  exact ⟨hinv', hMulti, htrackedNew, hfreshTracked, hslack⟩

/-! ## Build-denotation freshness and failure facts -/

private theorem newListDenotes_newRef {E : Env} {s : Invocation}
    {slots : List (Option ObjId)} {l : ObjId} {t : Invocation}
    (hd : newListFromRefsDenotes E s slots (.newRef l) t) :
    l ∉ s.owned ∧ l ∉ s.heap.objects ∧
      l ∉ listSlotChildren slots ∧ t.err = s.err := by
  rcases hd with ⟨out, e, herr⟩ | ⟨out, l0, t0, hok, hcell, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -, -, -⟩ := herr
    cases hrnull
  · have hl0 : l0 = l := by
      injection hr with h
      exact h.symm
    subst l0
    obtain ⟨c0, hc0, hcobj, howned0, hnotin0⟩ := hcell
    unfold listNew at hok
    obtain ⟨halloc, -⟩ := hok
    obtain ⟨o, hrO, hobj, hown, hbor, ht0⟩ := halloc
    have hlo : o = l := by
      injection hrO with h
      exact h.symm
    subst o
    refine ⟨hnotin0, hobj, hdisj, ?_⟩
    rw [ht, ht0]
    simp [listInstall, Invocation.alloc]

private theorem newListDenotes_null_owned {E : Env} {s : Invocation}
    {slots : List (Option ObjId)} {t : Invocation}
    (hd : newListFromRefsDenotes E s slots .null t) :
    t.owned = s.owned ∧ t.heap = s.heap := by
  rcases hd with ⟨out, e, herr⟩ | ⟨out, l, t0, hok, hcell, hdisj, ht, hr⟩
  · unfold listNew at herr
    obtain ⟨-, -, -, htErr⟩ := herr
    rw [htErr]
    simp [Invocation.raise]
  · cases hr

private theorem end_dictUpsert_err (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).err = s.err := by
  unfold Invocation.dictUpsert
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem dictLoopTrace_errRefs {E : Env} {S : Singletons} {d : ObjId} :
    ∀ {s0 pairs sf out}, DictLoopTrace E S d s0 pairs sf out →
      ∀ {o : ObjId}, o ∉ s0.errRefs → o ∉ sf.errRefs := by
  intro s0 pairs sf out h
  induction h with
  | nil s =>
      intro o ho
      exact ho
  | success s0 s1 s2 sf k v cached hh rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro o ho
      have h1eq : s1.errRefs = s0.errRefs := by
        obtain ⟨rK, outK, hpostSet⟩ := hset
        unfold dictSetItemKnownHash at hpostSet
        obtain ⟨-, htSet⟩ := hpostSet
        unfold DictSetPost at htSet
        rw [htSet]
        unfold Invocation.errRefs
        have herrEq : (s0.dictUpsert d k v).err = s0.err :=
          end_dictUpsert_err s0 d k v
        rw [herrEq]
      have h2eq : s2.errRefs = s1.errRefs := by
        rcases hrel with ⟨-, -, -, -, hrelEq, -⟩
        rw [hrelEq]
        unfold Invocation.errRefs
        simp [Invocation.releaseOne]
      have hoS2 : o ∉ s2.errRefs := by
        rw [h2eq, h1eq]
        exact ho
      exact ih hoS2
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro o ho
      unfold objectHash at hpostHash
      obtain ⟨-, -, -, htHash⟩ := hpostHash
      rw [htHash]
      unfold Invocation.errRefs
      simp [Invocation.raise, Invocation.releaseOne]
  | setFail s0 s1 k v rest h rK outK e hpostSet hp =>
      intro o ho
      unfold dictSetItemKnownHash at hpostSet
      obtain ⟨-, -, -, htSet⟩ := hpostSet
      rw [htSet]
      unfold Invocation.errRefs
      simp [Invocation.raise, Invocation.releaseOne]

private theorem newDictCreationPost_facts {E : Env} {s : Invocation}
    {pairs : List (ObjId × ObjId)} {d : ObjId} {t0 : Invocation}
    (h : NewDictCreationPost E s pairs d t0) :
    d ∉ s.owned ∧ d ∉ s.heap.objects ∧ t0.err = s.err := by
  obtain ⟨hcre, -, hdnot, -⟩ := h
  refine ⟨hdnot, ?_, ?_⟩
  · rcases hcre with ⟨-, out, hok⟩ | ⟨-, out, hok⟩
    · unfold dictNew at hok
      obtain ⟨halloc, -⟩ := hok
      obtain ⟨o, hr, hobj, -, -, -⟩ := halloc
      have ho : o = d := by injection hr with h; exact h.symm
      subst ho
      exact hobj
    · unfold dictNewPresized at hok
      obtain ⟨halloc, -⟩ := hok
      obtain ⟨o, hr, hobj, -, -, -⟩ := halloc
      have ho : o = d := by injection hr with h; exact h.symm
      subst ho
      exact hobj
  · rcases hcre with ⟨-, out, hok⟩ | ⟨-, out, hok⟩
    · unfold dictNew at hok
      obtain ⟨halloc, -⟩ := hok
      obtain ⟨o, hr, -, -, -, ht0⟩ := halloc
      rw [ht0]
      simp [Invocation.alloc]
    · unfold dictNewPresized at hok
      obtain ⟨halloc, -⟩ := hok
      obtain ⟨o, hr, -, -, -, ht0⟩ := halloc
      rw [ht0]
      simp [Invocation.alloc]

private theorem end_live_mem_objects {h : Heap} {o : ObjId}
    (hl : h.live o = true) : o ∈ h.objects := by
  unfold Heap.live at hl
  cases hlk : h.lookup o with
  | none => simp [hlk] at hl
  | some e => exact List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hlk)

private theorem newDictDenotes_newRef {S : Singletons} {E : Env}
    {s : Invocation} {slots : List (Option ObjId)} {d : ObjId}
    {t : Invocation} {outSlots : List (Option ObjId)}
    (hs : Invocation.MultiSafe S s)
    (hd : newDictFromRefsDenotes S E s slots (.newRef d) t outSlots) :
    d ∉ s.owned ∧ d ∉ s.heap.objects ∧ d ∉ t.errRefs := by
  rcases hd with
    ⟨out, e, hzero, hpost, hout⟩ |
    ⟨out, e, hnz, hpost, hout⟩ |
    ⟨sp, d0, t0, t', out, hcre, hpairs, htrace, hr, ht, hout⟩ |
    ⟨sp, pref, rest, k, v, d0, t0, t', hsplit, hcre, hpairs, htrace, hr, ht,
      hout⟩
  · unfold dictNew at hpost
    obtain ⟨hrnull, -, -, -⟩ := hpost
    cases hrnull
  · unfold dictNewPresized at hpost
    obtain ⟨hrnull, -, -, -⟩ := hpost
    cases hrnull
  · have hd0 : d0 = d := by
      injection hr with h
      exact h.symm
    subst d0
    obtain ⟨hnotOwn, hnotHeap, ht0err⟩ := newDictCreationPost_facts hcre
    have hdnotErrS : d ∉ s.errRefs := by
      intro hmem
      have hlive := Invocation.errRefs_live_of_exceptionRefsLive hs.2.1 d hmem
      exact hnotHeap (end_live_mem_objects hlive)
    have hdnotErrT0 : d ∉ t0.errRefs := by
      unfold Invocation.errRefs
      rw [ht0err]
      exact hdnotErrS
    refine ⟨hnotOwn, hnotHeap, ?_⟩
    rw [ht]
    exact dictLoopTrace_errRefs htrace hdnotErrT0
  · cases hr

/-! ## Release-truncate, note-invariance and slice replacement -/

def fusedReleaseTruncate (st : FusedDomState) (start len : Nat) :
    FusedDomState :=
  (st.releaseRangeDom start len).truncateStackDom start

def fusedSliceReplace (st : FusedDomState) (t : Invocation) (start : Nat)
    (outSlots : List (Option ObjId)) : FusedDomState :=
  ((popLastFrame st).setInvDom t).setStackDom
    (st.base.refs.stack.take start ++ outSlots)

private theorem releaseTruncate_contract {S : Singletons} {m : Mem}
    {st : FusedDomState} {start len : Nat}
    (hst : FusedDomInv S m st)
    (hlen : start + len = st.base.refs.stack.length)
    (hready : ReleaseReady st.base.refs.inv
      (rangeIds st.base.refs.stack start len))
    (hstarts : ∀ g ∈ st.base.frames, g.start ≤ start) :
    FusedDomInv S m (fusedReleaseTruncate st start len) ∧
      Invocation.MultiSafe S (fusedReleaseTruncate st start len).base.refs.inv ∧
      (fusedReleaseTruncate st start len).base.refs.stack.length = start ∧
      (fusedReleaseTruncate st start len).base.frames = st.base.frames ∧
      (∀ o, (fusedReleaseTruncate st start len).trackedOccurs o ≤
        (fusedReleaseTruncate st start len).base.refs.inv.owned.occurs o) := by
  have hlenLe : start + len ≤ st.base.refs.stack.length := by omega
  obtain ⟨hinvRel, hmultiRel, hoccRel, hstackLenRel, hinside, houtside⟩ :=
    releaseRangeDom_contract (S := S) (m := m) hst hlenLe hready
  have hstartLe : start ≤ (st.releaseRangeDom start len).base.refs.stack.length := by
    rw [hstackLenRel]
    omega
  have hnone : ∀ i, start ≤ i →
      i < (st.releaseRangeDom start len).base.refs.stack.length →
      (st.releaseRangeDom start len).base.refs.stack[i]? = some none := by
    intro i hi1 hi2
    have hi2' : i < start + len := by
      rw [hstackLenRel] at hi2
      omega
    exact hinside i ⟨hi1, hi2'⟩
  have hstartsRel : ∀ g ∈ (st.releaseRangeDom start len).base.frames,
      g.start ≤ start := by
    intro g hg
    exact hstarts g hg
  obtain ⟨hinvPre, hmultiPre⟩ :=
    truncateStack_inv (S := S) (m := m) hinvRel hstartLe hnone hstartsRel
  have hstackLenPre : (fusedReleaseTruncate st start len).base.refs.stack.length =
      start := by
    show ((st.releaseRangeDom start len).base.refs.stack.take start).length = start
    rw [List.length_take, Nat.min_eq_left hstartLe]
  have hframesPre : (fusedReleaseTruncate st start len).base.frames =
      st.base.frames := rfl
  exact ⟨hinvPre, hmultiPre, hstackLenPre, hframesPre, hinvPre.trackedBound⟩

private theorem noteInv_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} {t : Invocation} {e : Fail}
    (hst : FusedDomInv S m st)
    (hMulti : Invocation.MultiSafe S t)
    (hOwned : t.owned = st.base.refs.inv.owned) :
    FusedDomInv S m (st.noteInvDom e t) ∧
      Invocation.MultiSafe S t ∧
      (∀ o, (st.noteInvDom e t).trackedOccurs o = st.trackedOccurs o) := by
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstarts, hscratch,
    hkcInv⟩ := hvalid
  have htrackedN : ∀ o, (st.noteInvDom e t).trackedOccurs o = st.trackedOccurs o := by
    intro o
    rw [end_tracked_eq (st.noteInvDom e t) o, end_tracked_eq st o]
    rfl
  have hOwnedOcc : ∀ o, t.owned.occurs o = st.base.refs.inv.owned.occurs o := by
    intro o
    rw [hOwned]
  have hOwnedBoundN : (st.noteInvDom e t).base.refs.OwnedBound := by
    intro o
    have hb := hrefsValid.2 o
    change st.base.refs.cache.occurs o + st.base.refs.stackIds.occurs o +
      rootOccurs st.base.refs.root o ≤ t.owned.occurs o
    rw [hOwnedOcc o]
    exact hb
  have hkcInvN : ∀ kc, (st.noteInvDom e t).base.keyCache = some kc →
      KeyCacheState.Inv t kc := by
    intro kc hkc
    have hkc' : st.base.keyCache = some kc := hkc
    rcases hkcInv kc hkc' with ⟨hslots, hused, hle, hocc, hbound⟩
    refine ⟨hslots, hused, hle, hocc, ?_⟩
    intro x
    rw [hOwnedOcc x]
    exact hbound x
  have hvalidN : FusedBuilderValid S m (st.noteInvDom e t).base := by
    refine ⟨⟨hMulti, hOwnedBoundN⟩, hstackLe, hcapLe, hframesLe, hstarts,
      hscratch, hkcInvN⟩
  have hheapN : (st.noteInvDom e t).base.onHeap = true →
      0 < (st.noteInvDom e t).base.stackCap ∧ ∃ p : Ptr,
        (st.noteInvDom e t).stackPtr = some p ∧
          FusedDomStackCell (st.noteInvDom e t) p m := by
    intro hon
    exact hheap hon
  have hcacheN : ((st.noteInvDom e t).base.keyCache = none ↔
        (st.noteInvDom e t).cachePtr = none) ∧
      ∀ kc, (st.noteInvDom e t).base.keyCache = some kc →
        ∃ cp : Ptr, (st.noteInvDom e t).cachePtr = some cp ∧
          FusedDomCacheCell (st.noteInvDom e t) cp m := by
    exact hcache
  have htrackedBoundN : ∀ o, (st.noteInvDom e t).trackedOccurs o ≤
      (st.noteInvDom e t).base.refs.inv.owned.occurs o := by
    intro o
    rw [htrackedN o]
    show st.trackedOccurs o ≤ t.owned.occurs o
    rw [hOwnedOcc o]
    exact htracked o
  have hinvN : FusedDomInv S m (st.noteInvDom e t) := by
    refine ⟨hwf, hvalidN, hford, hheapN, hinline, hcacheN, hcacheEmpty,
      htrackedBoundN, hdist1, hdist2, hdist3⟩
  exact ⟨hinvN, hMulti, htrackedN⟩

private theorem sliceReplace_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} {rest : List FusedFrame} {f : FusedFrame}
    {t : Invocation} {start : Nat} {outSlots : List (Option ObjId)}
    {removed : List ObjId}
    (hst : FusedDomInv S m st)
    (hframes : st.base.frames = rest ++ [f])
    (hMulti : Invocation.MultiSafe S t)
    (hstartLe : start ≤ st.base.refs.stack.length)
    (houtLen : outSlots.length = st.base.refs.stack.length - start)
    (hrestStarts : ∀ g ∈ rest, g.start ≤ start)
    (hstackRel : ∀ x, st.base.refs.stackIds.occurs x =
      ((st.base.refs.stack.take start ++ outSlots).filterMap id).occurs x +
        removed.occurs x)
    (hown : ∀ x, t.owned.occurs x =
      st.base.refs.inv.owned.occurs x - removed.occurs x) :
    FusedDomInv S m (fusedSliceReplace st t start outSlots) ∧
      Invocation.MultiSafe S t := by
  obtain ⟨hwf, hvalid, hford, hheap, hinline, hcache, hcacheEmpty,
    htracked, hdist1, hdist2, hdist3⟩ := hst
  obtain ⟨hrefsValid, hstackLe, hcapLe, hframesLe, hstarts, hscratch,
    hkcInv⟩ := hvalid
  let sw := fusedSliceReplace st t start outSlots
  have hpopFrames : (popLastFrame st).base.frames = rest := by
    have hEq := popLastFrame_of_split hframes
    rw [hEq]
  have hswFrames : sw.base.frames = rest := hpopFrames
  have hswStack : sw.base.refs.stack =
      st.base.refs.stack.take start ++ outSlots := rfl
  have hswInv : sw.base.refs.inv = t := rfl
  have hswCache : sw.base.refs.cache = st.base.refs.cache := rfl
  have hswRoot : sw.base.refs.root = st.base.refs.root := rfl
  have hswKey : sw.base.keyCache = st.base.keyCache := rfl
  have hswScratch : sw.base.scratch = st.base.scratch := rfl
  have hswCap : sw.base.stackCap = st.base.stackCap := rfl
  have hswOnHeap : sw.base.onHeap = st.base.onHeap := rfl
  have hswPtr : sw.stackPtr = st.stackPtr := rfl
  have hswCPtr : sw.cachePtr = st.cachePtr := rfl
  have hswElem : sw.cacheElemSize = st.cacheElemSize := rfl
  have hswPending : sw.base.pending = st.base.pending := rfl
  have hswCacheEnabled : sw.base.cacheEnabled = st.base.cacheEnabled := rfl
  have hlenTake : (st.base.refs.stack.take start).length = start := by
    rw [List.length_take, Nat.min_eq_left hstartLe]
  have hnewLenEq : (st.base.refs.stack.take start ++ outSlots).length =
      st.base.refs.stack.length := by
    rw [List.length_append, hlenTake, houtLen]
    omega
  have htrRel : ∀ x, sw.trackedOccurs x + removed.occurs x =
      st.trackedOccurs x := by
    intro x
    have h1 := end_tracked_eq sw x
    have h2 := end_tracked_eq st x
    rw [h1, h2, hswRoot, hswKey]
    have hstackIdsSw : sw.base.refs.stackIds =
        (st.base.refs.stack.take start ++ outSlots).filterMap id := rfl
    rw [hstackIdsSw]
    have hrel := hstackRel x
    omega
  have htrackedSw : ∀ x, sw.trackedOccurs x ≤ t.owned.occurs x := by
    intro x
    have hrel := htrRel x
    have hb := htracked x
    rw [hown x]
    omega
  have hOwnedBoundSw : sw.base.refs.OwnedBound := by
    intro x
    have hcacheOcc : sw.base.refs.cache.occurs x = 0 := by
      rw [hswCache, hcacheEmpty]
      rfl
    have htr := end_tracked_eq sw x
    have htb := htrackedSw x
    change sw.base.refs.cache.occurs x + sw.base.refs.stackIds.occurs x +
      rootOccurs sw.base.refs.root x ≤ t.owned.occurs x
    rw [hcacheOcc]
    rw [htr] at htb
    have hkcNonneg : 0 ≤ (match sw.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs x) := by
      cases sw.base.keyCache <;> simp
    omega
  have hkcInvSw : ∀ kc, sw.base.keyCache = some kc →
      KeyCacheState.Inv t kc := by
    intro kc hkcsome
    have hkcsome' : st.base.keyCache = some kc := by rw [← hswKey]; exact hkcsome
    rcases hkcInv kc hkcsome' with ⟨hslots, hused, hle, hocc, hbound⟩
    refine ⟨hslots, hused, hle, hocc, ?_⟩
    intro x
    have hrel := htrRel x
    have hb := htracked x
    rw [hown x]
    have htrSw := end_tracked_eq sw x
    rw [hswKey] at htrSw
    rw [hkcsome'] at htrSw
    dsimp only at htrSw
    have hkcLeSw : kc.ids.occurs x ≤ sw.trackedOccurs x := by
      rw [htrSw]
      omega
    omega
  have hvalidSw : FusedBuilderValid S m sw.base := by
    refine ⟨⟨hMulti, hOwnedBoundSw⟩, ?_, hcapLe, ?_, ?_, ?_, ?_⟩
    · show (st.base.refs.stack.take start ++ outSlots).length ≤ st.base.stackCap
      rw [hnewLenEq]
      exact hstackLe
    · show sw.base.frames.length ≤ maxFrames
      rw [hswFrames]
      have hlen : (rest ++ [f]).length = rest.length + 1 := by simp
      have hfr := hframesLe
      rw [hframes, hlen] at hfr
      omega
    · intro g hg
      have hgRest : g ∈ rest := by
        have hf' : sw.base.frames = rest := hswFrames
        rw [hf'] at hg
        exact hg
      have hle := hrestStarts g hgRest
      show g.start ≤ (st.base.refs.stack.take start ++ outSlots).length
      rw [hnewLenEq]
      omega
    · show st.base.scratch.WF m
      exact hscratch
    · intro kc hkc
      exact hkcInvSw kc hkc
  have hordSw : (sw.base.frames.map FusedFrame.start).Pairwise (· ≤ ·) := by
    rw [hswFrames]
    have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise (· ≤ ·) := by
      have h := hford
      rw [hframes, List.map_append] at h
      exact h
    exact (end_pairwise_prefix_le hordSplit).1
  have hheapSw : sw.base.onHeap = true →
      0 < sw.base.stackCap ∧ ∃ p : Ptr,
        sw.stackPtr = some p ∧ FusedDomStackCell sw p m := by
    intro hon
    have hon' : st.base.onHeap = true := hon
    obtain ⟨hcapPos, p, hptr, hcell⟩ := hheap hon'
    refine ⟨hcapPos, p, hptr, ?_⟩
    unfold FusedDomStackCell at hcell ⊢
    obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hownC, hext, hrefs, hbors,
      hread⟩ := hcell
    refine ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hownC, hext, hrefs, hbors, ?_⟩
    intro j hj
    have hj' : j < (st.base.refs.stack.take start ++ outSlots).length *
        fusedStackElemSize := by
      simpa [sw, fusedSliceReplace, FusedDomState.setInvDom,
        FusedDomState.setStackDom] using hj
    rw [hnewLenEq] at hj'
    exact hread j hj'
  have hinvSw : FusedDomInv S m sw := by
    refine ⟨hwf, hvalidSw, hordSw, hheapSw, hinline, hcache, ?_, ?_,
      hdist1, hdist2, hdist3⟩
    · show sw.base.refs.cache = []
      rw [hswCache]
      exact hcacheEmpty
    · intro x
      exact htrackedSw x
  exact ⟨by simpa [sw] using hinvSw, by simpa [sw] using hMulti⟩

/-! ## Dict slot-list helpers -/

private theorem end_pairIds_append (ps₁ ps₂ : List (ObjId × ObjId)) :
    pairIds (ps₁ ++ ps₂) = pairIds ps₁ ++ pairIds ps₂ := by
  induction ps₁ with
  | nil => simp [pairIds]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.cons_append, pairIds_cons, ih, List.cons_append]

private theorem end_dictSlotIds_livePairSlots (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).filterMap id = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      show ([some k, some v] ++ livePairSlots rest).filterMap id =
        k :: v :: pairIds rest
      rw [List.filterMap_append, ih]
      simp

private theorem end_dictSlotIds_clearedPairsSlots
    (pairs : List (ObjId × ObjId)) :
    (clearedPairsSlots pairs).filterMap id = [] := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [clearedPairsSlots, List.flatMap_cons, List.filterMap_append,
        ih]
      simp

private theorem end_livePairSlots_length (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      show (([some k, some v] ++ livePairSlots rest) : List (Option ObjId)).length =
        2 * (rest.length + 1)
      rw [List.length_append, ih]
      change (2 : Nat) + 2 * rest.length = 2 * (rest.length + 1)
      omega

/-! ## Push error tracking and goal helpers -/

private theorem end_mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · rw [List.occurs_eq_zero_of_not_mem hm] at h
    omega

private theorem end_owned_occurs_releaseOne (s : Invocation) (a o : ObjId)
    (ha : a ∈ s.owned) :
    (s.releaseOne a).owned.occurs o =
      s.owned.occurs o - (if a = o then 1 else 0) := by
  change (s.owned.removeFirstOwned a).occurs o = _
  by_cases h : a = o
  · subst h
    simp [List.occurs_removeFirstOwned ha]
  · have hne : o ≠ a := fun hh => h hh.symm
    rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := a) (x := o) hne]
    simp [h]

private theorem fusedPushError_tracked {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {value : Option ObjId} {e : Fail}
    {st' : FusedDomState} {m' : Mem}
    (hres : FusedPushDenotes A E m st value = .error e st' m') :
    ∀ o, st'.trackedOccurs o = st.trackedOccurs o := by
  unfold FusedPushDenotes at hres
  by_cases hf : st.base.frames = []
  · simp [hf] at hres
  · rw [if_neg hf] at hres
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · simp [hlt] at hres
    · rw [if_neg hlt] at hres
      dsimp only at hres
      cases hE : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hE] at hres
          simp at hres
      | fail mf =>
          rw [hE] at hres
          dsimp only at hres
          cases value with
          | none =>
              simp at hres
              obtain ⟨he, hst, hm⟩ := hres
              rw [← hst]
              intro o
              rfl
          | some o0 =>
              simp at hres
              obtain ⟨he, hst, hm⟩ := hres
              rw [← hst]
              intro o
              simp [FusedDomState.trackedOccurs, FusedDomState.trackedIds,
                FusedRefs.stackIds]

private theorem fusedPush_ok_goal {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {value : Option ObjId}
    {st' : FusedDomState} {m' : Mem}
    (hA : A.Admissible) (hst : FusedDomInv S m st)
    (herr : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hres : FusedPushDenotes A E m st value = .ok st' m') :
    m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      (∀ o, st'.trackedOccurs o ≤ st'.base.refs.inv.owned.occurs o) := by
  obtain ⟨_, _, _, hok, _⟩ :=
    Fused_push_contract (S := S) (A := A) (E := E) hA hst value herr hslack
  obtain ⟨hwf, hinv, hmulti, -, htracked⟩ := hok st' m' hres
  exact ⟨hwf, hinv, hmulti, htracked⟩

private theorem fusedPush_error_goal {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {value : Option ObjId}
    {e : Fail} {st' : FusedDomState} {m' : Mem}
    (hA : A.Admissible) (hst : FusedDomInv S m st)
    (herr : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hres : FusedPushDenotes A E m st value = .error e st' m') :
    (e = .badTape ∨ e = .noMemory) ∧ m' = m ∧
      (e = .noMemory → ∀ o, st'.trackedOccurs o ≤
        st'.base.refs.inv.owned.occurs o) := by
  obtain ⟨_, _, _, _, herrRes⟩ :=
    Fused_push_contract (S := S) (A := A) (E := E) hA hst value herr hslack
  obtain ⟨he, hm, hcases⟩ := herrRes e st' m' hres
  refine ⟨Or.inr he, hm, ?_⟩
  intro _
  have htrEq := fusedPushError_tracked hres
  rcases hcases with ⟨_, _, _, hstEq⟩ | ⟨o, hvo, _, _, hinvRel, hMultiRel⟩
  · intro x
    rw [hstEq]
    exact hst.trackedBound x
  · intro x
    rw [htrEq x]
    have hrelx : st'.base.refs.inv.owned.occurs x =
        (st.base.refs.inv.releaseOne o).owned.occurs x := by rw [hinvRel]
    rw [hrelx]
    have hoOwn : o ∈ st.base.refs.inv.owned := by
      apply end_mem_of_occurs_pos
      have hs := hslack o hvo
      omega
    rw [end_owned_occurs_releaseOne st.base.refs.inv o x hoOwn]
    by_cases hxo : x = o
    · subst x
      have hs := hslack o hvo
      simp at hs ⊢
      omega
    · have hne : o ≠ x := fun h => hxo h.symm
      simpa [hne] using hst.trackedBound x

def fusedListFailNote (st : FusedDomState) (t : Invocation) : FusedDomState :=
  (popLastFrame st).noteInvDom Fail.pyError t

def fusedDictFailNote (st : FusedDomState) (t : Invocation) (start : Nat)
    (outSlots : List (Option ObjId)) : FusedDomState :=
  (fusedSliceReplace st t start outSlots).noteInvDom Fail.pyError t

/-! ## Key-cache-aware preservation helpers -/

private theorem end_append_cancel_left {α : Type} {a x y : List α}
    (h : a ++ x = a ++ y) : x = y := by
  induction a generalizing x y with
  | nil => simpa using h
  | cons b bs ih =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih h.2

private theorem end_pushStack_tracked (st : FusedDomState)
    (value : Option ObjId) (o : ObjId) :
    (st.pushStack value).trackedOccurs o =
      st.trackedOccurs o + pushTrackedInc value o := by
  rw [end_tracked_eq (st.pushStack value) o, end_tracked_eq st o]
  have hstack : (st.pushStack value).base.refs.stackIds =
      st.base.refs.stackIds ++ [value].filterMap id := by
    simp [FusedDomState.pushStack, FusedRefs.stackIds, List.filterMap_append]
  have hroot : rootOccurs (st.pushStack value).base.refs.root o =
      rootOccurs st.base.refs.root o := rfl
  have hkc : (match (st.pushStack value).base.keyCache with
      | none => 0
      | some kc => kc.ids.occurs o) =
      (match st.base.keyCache with
      | none => 0
      | some kc => kc.ids.occurs o) := rfl
  rw [hstack, hroot, hkc, end_occurs_append]
  cases value with
  | none =>
      have hz : ([none].filterMap id : List ObjId).occurs o = 0 := by
        change ([] : List ObjId).occurs o = 0
        exact end_occurs_nil o
      simp only [pushTrackedInc, hz, Nat.add_zero]
  | some a =>
      have hocc : ([some a].filterMap id : List ObjId).occurs o =
          (if a = o then 1 else 0) := by
        rw [show ([some a].filterMap id : List ObjId) = [a] from rfl,
          List.occurs_cons, end_occurs_nil, Nat.add_zero]
      rw [hocc]
      by_cases hao : a = o
      · simp only [pushTrackedInc, hao, if_true]
        omega
      · simp only [pushTrackedInc, hao, if_false]
        omega

private theorem end_setRoot_tracked_le (st : FusedDomState)
    (value : Option ObjId) (o : ObjId) :
    (st.setRoot value).trackedOccurs o ≤
      st.trackedOccurs o + pushTrackedInc value o := by
  rw [end_tracked_eq (st.setRoot value) o, end_tracked_eq st o]
  have hstack : (st.setRoot value).base.refs.stackIds =
      st.base.refs.stackIds := by
    simp [FusedDomState.setRoot, FusedRefs.stackIds]
  have hroot : rootOccurs (st.setRoot value).base.refs.root o =
      rootOccurs value o := by
    simp [FusedDomState.setRoot]
  have hkc : (match (st.setRoot value).base.keyCache with
      | none => 0
      | some kc => kc.ids.occurs o) =
      (match st.base.keyCache with
      | none => 0
      | some kc => kc.ids.occurs o) := by
    simp [FusedDomState.setRoot]
  rw [hstack, hroot, hkc]
  cases value with
  | none =>
      rw [end_rootOccurs_none]
      simp only [pushTrackedInc]
      omega
  | some a =>
      rw [end_rootOccurs_some]
      by_cases hao : a = o
      · simp only [pushTrackedInc, hao, if_true]
        omega
      · simp only [pushTrackedInc, hao, if_false]
        omega

private theorem end_push_bound_of_le
    {st : FusedDomState} {value : Option ObjId} {st' : FusedDomState}
    {kcIds : List ObjId}
    (o : ObjId)
    (hbound : st'.trackedOccurs o ≤
      st.trackedOccurs o + pushTrackedInc value o)
    (hownEq : ∀ o, st'.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hslackKc : ∀ o, value = some o →
      st.trackedOccurs o + 1 + kcIds.occurs o ≤
        st.base.refs.inv.owned.occurs o) :
    st'.trackedOccurs o + kcIds.occurs o ≤
      st'.base.refs.inv.owned.occurs o := by
  have hb := hbound
  have ho := hownEq o
  cases value with
  | none =>
      have hinc : pushTrackedInc none o = 0 := rfl
      rw [hinc] at hb
      have hc := hcomb o
      omega
  | some a =>
      by_cases hao : a = o
      · subst o
        have hinc : pushTrackedInc (some a) a = 1 := by simp [pushTrackedInc]
        have hs := hslackKc a rfl
        rw [hinc] at hb
        omega
      · have hinc : pushTrackedInc (some a) o = 0 := by
          simp [pushTrackedInc, hao]
        rw [hinc] at hb
        have hc := hcomb o
        omega

private theorem releaseTruncate_kc {S : Singletons} {m : Mem}
    {st : FusedDomState} {start len : Nat}
    (hst : FusedDomInv S m st)
    (hlen : start + len = st.base.refs.stack.length)
    (hready : ReleaseReady st.base.refs.inv
      (rangeIds st.base.refs.stack start len))
    (hstarts : ∀ g ∈ st.base.frames, g.start ≤ start)
    (kcIds : List ObjId)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hdisj : ∀ o ∈ kcIds, o ∉ st.base.refs.inv.errRefs) :
    FusedDomInv S m (fusedReleaseTruncate st start len) ∧
      Invocation.MultiSafe S
        (fusedReleaseTruncate st start len).base.refs.inv ∧
      (∀ o, (fusedReleaseTruncate st start len).trackedOccurs o +
        kcIds.occurs o ≤
        (fusedReleaseTruncate st start len).base.refs.inv.owned.occurs o) ∧
      (∀ o ∈ kcIds,
        o ∉ (fusedReleaseTruncate st start len).base.refs.inv.errRefs) := by
  let st' := fusedReleaseTruncate st start len
  let ids := rangeIds st.base.refs.stack start len
  let cleared := clearRange st.base.refs.stack start len
  have hlenLe : start + len ≤ st.base.refs.stack.length := by omega
  obtain ⟨hinvRel, hmultiRel, hoccRel, hstackLenRel, hinside, houtside⟩ :=
    releaseRangeDom_contract (S := S) (m := m) hst hlenLe hready
  have hstartLen : start ≤ cleared.length := by
    have hcl := clearRange_length st.base.refs.stack start len
    change start ≤ (clearRange st.base.refs.stack start len).length
    rw [hcl]
    omega
  have hnone : ∀ i, start ≤ i → i < cleared.length →
      cleared[i]? = some none := by
    intro i hi1 hi2
    have hi2' : i < start + len := by
      have hcl := clearRange_length st.base.refs.stack start len
      change i < (clearRange st.base.refs.stack start len).length at hi2
      rw [hcl] at hi2
      omega
    exact hinside i ⟨hi1, hi2'⟩
  have hfilter : (cleared.take start).filterMap id =
      cleared.filterMap id :=
    end_filterMap_take_eq_of_suffix_none cleared start hstartLen hnone
  obtain ⟨hinv', hmulti', hstackLen', hframes', -⟩ :=
    releaseTruncate_contract (S := S) (m := m) hst hlen hready hstarts
  have htrRel : ∀ o, st'.trackedOccurs o + ids.occurs o =
      st.trackedOccurs o := by
    intro o
    rw [end_tracked_eq st' o, end_tracked_eq st o]
    have hstackIdsEq : st'.base.refs.stackIds = cleared.filterMap id := by
      change (cleared.take start).filterMap id = cleared.filterMap id
      exact hfilter
    have hstackOcc : st'.base.refs.stackIds.occurs o + ids.occurs o =
        st.base.refs.stackIds.occurs o := by
      rw [hstackIdsEq]
      have hc := end_clearRange_filterMap_occurs st.base.refs.stack start len o
      simpa [ids, cleared, FusedRefs.stackIds] using hc
    have hroot : rootOccurs st'.base.refs.root o =
        rootOccurs st.base.refs.root o := rfl
    have hkc : (match st'.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) =
        (match st.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) := rfl
    rw [hroot, hkc]
    omega
  have hRle : ∀ o, ids.occurs o ≤ st.base.refs.inv.owned.occurs o := by
    intro o
    have hsub : ids.occurs o ≤ st.base.refs.stackIds.occurs o :=
      end_occurs_sublist (o := o)
        (rangeIds_sublist_stackIds st start len)
    have htr := end_tracked_eq st o
    have hb := hst.trackedBound o
    have hroot : 0 ≤ rootOccurs st.base.refs.root o := Nat.zero_le _
    have hkc : 0 ≤ (match st.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) := by
      cases st.base.keyCache <;> simp
    change ids.occurs o ≤ st.base.refs.inv.owned.occurs o
    omega
  have hcomb' : ∀ o, st'.trackedOccurs o + kcIds.occurs o ≤
      st'.base.refs.inv.owned.occurs o := by
    intro o
    have htr := htrRel o
    have hc := hcomb o
    have hR := hRle o
    have hownEq : st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o - ids.occurs o := by
      have hrel := hoccRel o
      simpa [st', ids, fusedReleaseTruncate, FusedDomState.truncateStackDom]
        using hrel
    omega
  have herrEq : st'.base.refs.inv.errRefs = st.base.refs.inv.errRefs := by
    have hmultiSt : Invocation.MultiSafe S st.base.refs.inv := hst.valid.1.1
    have hrelSafe := releaseOneAll_multiSafe (S := S)
      (s := st.base.refs.inv) (ids := ids) hmultiSt hRle hready.1
    have herrRel : (releaseOneAll st.base.refs.inv ids).err =
        st.base.refs.inv.err := hrelSafe.2.2
    have hinvEq : st'.base.refs.inv = releaseOneAll st.base.refs.inv ids := rfl
    rw [hinvEq]
    unfold Invocation.errRefs
    rw [herrRel]
  refine ⟨by simpa [st'] using hinv', by simpa [st'] using hmulti', hcomb', ?_⟩
  intro o ho
  rw [herrEq]
  exact hdisj o ho

private theorem buildPre_kc {S : Singletons} {m : Mem}
    {st : FusedDomState} {t : Invocation} {start : Nat}
    {L : List ObjId} {fresh : ObjId}
    (hst : FusedDomInv S m st)
    (hMulti : Invocation.MultiSafe S t)
    (hstartLe : start ≤ st.base.refs.stack.length)
    (hstarts : ∀ g ∈ st.base.frames, g.start ≤ start)
    (hprefix : ∀ x, st.base.refs.stackIds.occurs x =
      ((st.base.refs.stack.take start).filterMap id).occurs x + L.occurs x)
    (hown : ∀ x, t.owned.occurs x =
      st.base.refs.inv.owned.occurs x - L.occurs x +
        (if x = fresh then 1 else 0))
    (hfreshOld : st.base.refs.inv.owned.occurs fresh = 0)
    (hLfresh : L.occurs fresh = 0)
    (kcIds : List ObjId)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hErrT : ∀ o ∈ kcIds, o ∉ t.errRefs) :
    let stPre := fusedBuildPre st t start
    FusedDomInv S m stPre ∧ Invocation.MultiSafe S t ∧
      (∀ x, stPre.trackedOccurs x + kcIds.occurs x ≤ t.owned.occurs x) ∧
      (∀ x ∈ kcIds, x ∉ stPre.base.refs.inv.errRefs) ∧
      stPre.trackedOccurs fresh = 0 ∧
      (∀ x, fresh = x →
        stPre.trackedOccurs x + 1 + kcIds.occurs x ≤ t.owned.occurs x) := by
  intro stPre
  obtain ⟨hinvPre, hMultiPre, -, hfreshTracked, hslackOld⟩ :=
    buildPre_inv (S := S) (m := m) (st := st) (t := t) (start := start)
      (L := L) (fresh := fresh) hst hMulti hstartLe hstarts hprefix hown
      hfreshOld hLfresh
  have htrRel : ∀ x, stPre.trackedOccurs x + L.occurs x =
      st.trackedOccurs x := by
    intro x
    have h1 := end_tracked_eq stPre x
    have h2 := end_tracked_eq st x
    rw [h1, h2]
    have hpre := hprefix x
    change ((st.base.refs.stack.take start).filterMap id).occurs x +
        rootOccurs st.base.refs.root x +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs x) + L.occurs x =
      st.base.refs.stackIds.occurs x +
        rootOccurs st.base.refs.root x +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs x)
    rw [hpre]
    omega
  have hcombPre : ∀ x, stPre.trackedOccurs x + kcIds.occurs x ≤
      t.owned.occurs x := by
    intro x
    have hrel := htrRel x
    have hc := hcomb x
    rw [hown x]
    omega
  have hdisjPre : ∀ x ∈ kcIds, x ∉ stPre.base.refs.inv.errRefs := by
    intro x hx
    have hEq : stPre.base.refs.inv.errRefs = t.errRefs := rfl
    rw [hEq]
    exact hErrT x hx
  have hkcFresh : kcIds.occurs fresh = 0 := by
    have hc := hcomb fresh
    have hz := hfreshOld
    omega
  have hslackKc : ∀ x, fresh = x →
      stPre.trackedOccurs x + 1 + kcIds.occurs x ≤ t.owned.occurs x := by
    intro x hx
    subst x
    have hs := hslackOld fresh rfl
    rw [hkcFresh]
    simpa using hs
  exact ⟨hinvPre, hMultiPre, hcombPre, hdisjPre, hfreshTracked, hslackKc⟩

private theorem sliceReplace_kc {S : Singletons} {m : Mem}
    {st : FusedDomState} {rest : List FusedFrame} {f : FusedFrame}
    {t : Invocation} {start : Nat} {outSlots : List (Option ObjId)}
    {removed : List ObjId}
    (hst : FusedDomInv S m st)
    (hframes : st.base.frames = rest ++ [f])
    (hMulti : Invocation.MultiSafe S t)
    (hstartLe : start ≤ st.base.refs.stack.length)
    (houtLen : outSlots.length = st.base.refs.stack.length - start)
    (hrestStarts : ∀ g ∈ rest, g.start ≤ start)
    (hstackRel : ∀ x, st.base.refs.stackIds.occurs x =
      ((st.base.refs.stack.take start ++ outSlots).filterMap id).occurs x +
        removed.occurs x)
    (hown : ∀ x, t.owned.occurs x =
      st.base.refs.inv.owned.occurs x - removed.occurs x)
    (kcIds : List ObjId)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hdisjT : ∀ o ∈ kcIds, o ∉ t.errRefs) :
    FusedDomInv S m (fusedSliceReplace st t start outSlots) ∧
      Invocation.MultiSafe S t ∧
      (∀ x, (fusedSliceReplace st t start outSlots).trackedOccurs x +
        kcIds.occurs x ≤ t.owned.occurs x) ∧
      (∀ x ∈ kcIds,
        x ∉ (fusedSliceReplace st t start outSlots).base.refs.inv.errRefs) := by
  obtain ⟨hinvSw, hMultiSw⟩ :=
    sliceReplace_inv (S := S) (m := m) (st := st) (rest := rest) (f := f)
      (t := t) (start := start) (outSlots := outSlots) (removed := removed)
      hst hframes hMulti hstartLe houtLen hrestStarts hstackRel hown
  let sw := fusedSliceReplace st t start outSlots
  have hswRoot : sw.base.refs.root = st.base.refs.root := rfl
  have hswKey : sw.base.keyCache = st.base.keyCache := rfl
  have htrRel : ∀ x, sw.trackedOccurs x + removed.occurs x =
      st.trackedOccurs x := by
    intro x
    have h1 := end_tracked_eq sw x
    have h2 := end_tracked_eq st x
    rw [h1, h2, hswRoot, hswKey]
    have hstackIdsSw : sw.base.refs.stackIds =
        (st.base.refs.stack.take start ++ outSlots).filterMap id := rfl
    rw [hstackIdsSw]
    have hrel := hstackRel x
    omega
  have hcombSw : ∀ x, sw.trackedOccurs x + kcIds.occurs x ≤
      t.owned.occurs x := by
    intro x
    have hrel := htrRel x
    have hc := hcomb x
    have ho := hown x
    omega
  have hdisjSw : ∀ x ∈ kcIds, x ∉ sw.base.refs.inv.errRefs := by
    intro x hx
    have hEq : sw.base.refs.inv.errRefs = t.errRefs := rfl
    rw [hEq]
    exact hdisjT x hx
  exact ⟨by simpa [sw] using hinvSw, hMultiSw, hcombSw, hdisjSw⟩

private theorem fusedPush_kc_ok {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {value : Option ObjId}
    {st' : FusedDomState} {m' : Mem} {kcIds : List ObjId}
    (hA : A.Admissible) (hst : FusedDomInv S m st)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hdisj : ∀ o ∈ kcIds, o ∉ st.base.refs.inv.errRefs)
    (herrVal : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslackKc : ∀ o, value = some o →
      st.trackedOccurs o + 1 + kcIds.occurs o ≤
        st.base.refs.inv.owned.occurs o)
    (hres : FusedPushDenotes A E m st value = .ok st' m') :
    m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      (∀ o, st'.trackedOccurs o + kcIds.occurs o ≤
        st'.base.refs.inv.owned.occurs o) ∧
      (∀ o ∈ kcIds, o ∉ st'.base.refs.inv.errRefs) := by
  have hslackOld : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o := by
    intro o hv
    have hs := hslackKc o hv
    omega
  obtain ⟨hroot, hstack, hequal, hokAll, herrAll⟩ :=
    Fused_push_contract (S := S) (A := A) (E := E) hA hst value herrVal
      hslackOld
  by_cases hframes : st.base.frames = []
  · obtain ⟨hden, hinv, hmulti, hrootEq, hstackEq, hframesEq, hinvEq,
      hkeyEq, hcptrEq⟩ := hroot hframes
    rw [hden] at hres
    injection hres with hstEq hmEq
    rw [← hstEq, ← hmEq]
    refine ⟨hst.wf, hinv, hmulti, ?_, ?_⟩
    · intro o
      have hle := end_setRoot_tracked_le st value o
      have hownEq : ∀ x,
          (st.setRoot value).base.refs.inv.owned.occurs x =
            st.base.refs.inv.owned.occurs x := by
        intro x
        rw [hinvEq]
      exact end_push_bound_of_le o hle hownEq hcomb hslackKc
    · intro o ho
      have herrEq : (st.setRoot value).base.refs.inv.errRefs =
          st.base.refs.inv.errRefs := by rw [hinvEq]
      rw [herrEq]
      exact hdisj o ho
  · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · obtain ⟨hden, hwf, hinv, hstackEq, hinvEq, hrootEq, hframesEq,
        hmem, hheap, htracked⟩ := hstack hframes hlt
      rw [hden] at hres
      injection hres with hstEq hmEq
      rw [← hstEq, ← hmEq]
      refine ⟨hwf, hinv, ?_, ?_, ?_⟩
      · rw [hinvEq]
        exact hst.valid.1.1
      · intro o
        have hownEq : ∀ x,
            (st.pushStack value).base.refs.inv.owned.occurs x =
              st.base.refs.inv.owned.occurs x := by
          intro x
          rw [hinvEq]
        exact end_push_bound_of_le o (by
            rw [htracked o]
            exact Nat.le_refl _)
          hownEq hcomb hslackKc
      · intro o ho
        have herrEq : (st.pushStack value).base.refs.inv.errRefs =
            st.base.refs.inv.errRefs := by rw [hinvEq]
        rw [herrEq]
        exact hdisj o ho
    · have hlenLe := hst.valid.2.1
      have heq : st.base.refs.stack.length = st.base.stackCap := by
        omega
      cases hEnsure : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          exfalso
          unfold FusedPushDenotes at hres
          rw [if_neg hframes, if_neg hlt] at hres
          dsimp only at hres
          rw [hEnsure] at hres
          cases value <;> simp at hres
      | ok es me =>
          obtain ⟨hden, hwf, hinv, hstackEq, hinvEq, hrootEq, hframesEq,
            hcap, hon, hptr, hkey⟩ :=
            (hequal hframes heq).1 es me hEnsure
          rw [hden] at hres
          injection hres with hstEq hmEq
          rw [← hstEq, ← hmEq]
          have hEns := Fused_ensure_contract (S := S) (A := A) hA
            hst.wf hst (st.base.refs.stack.length + 1)
          rw [hEnsure] at hEns
          obtain ⟨hwfE, hinvE, hrefsE, hframesE, hpendingE, hscratchE,
            hkeyE, hcacheEnE, hfitE, hinlE, hgrowE⟩ := hEns
          have htrEs : ∀ o, es.trackedOccurs o = st.trackedOccurs o := by
            intro o
            rw [end_tracked_eq es o, end_tracked_eq st o]
            rw [hrefsE, hkeyE]
          have htracked' : ∀ o, (es.pushStack value).trackedOccurs o =
              st.trackedOccurs o + pushTrackedInc value o := by
            intro o
            rw [end_pushStack_tracked es value o, htrEs o]
          refine ⟨hwf, hinv, ?_, ?_, ?_⟩
          · rw [hinvEq, hrefsE]
            exact hst.valid.1.1
          · intro o
            have hownEq : ∀ x,
                (es.pushStack value).base.refs.inv.owned.occurs x =
                  st.base.refs.inv.owned.occurs x := by
              intro x
              rw [hinvEq, hrefsE]
            exact end_push_bound_of_le o (by
                rw [htracked' o]
                exact Nat.le_refl _)
              hownEq hcomb hslackKc
          · intro o ho
            have herrEq : (es.pushStack value).base.refs.inv.errRefs =
                st.base.refs.inv.errRefs := by
              rw [hinvEq, hrefsE]
            rw [herrEq]
            exact hdisj o ho

private theorem fusedPush_kc_error {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {value : Option ObjId}
    {e : Fail} {st' : FusedDomState} {m' : Mem} {kcIds : List ObjId}
    (hA : A.Admissible) (hst : FusedDomInv S m st)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hdisj : ∀ o ∈ kcIds, o ∉ st.base.refs.inv.errRefs)
    (herrVal : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslackKc : ∀ o, value = some o →
      st.trackedOccurs o + 1 + kcIds.occurs o ≤
        st.base.refs.inv.owned.occurs o)
    (hres : FusedPushDenotes A E m st value = .error e st' m') :
    (e = .badTape ∨ e = .noMemory) ∧ m' = m ∧
      FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      (∀ o, st'.trackedOccurs o + kcIds.occurs o ≤
        st'.base.refs.inv.owned.occurs o) ∧
      (∀ o ∈ kcIds, o ∉ st'.base.refs.inv.errRefs) := by
  have hslackOld : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o := by
    intro o hv
    have hs := hslackKc o hv
    omega
  obtain ⟨hroot, hstack, hequal, hokAll, herrAll⟩ :=
    Fused_push_contract (S := S) (A := A) (E := E) hA hst value herrVal
      hslackOld
  by_cases hframes : st.base.frames = []
  · obtain ⟨hden, -⟩ := hroot hframes
    rw [hden] at hres
    cases hres
  · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · obtain ⟨hden, -⟩ := hstack hframes hlt
      rw [hden] at hres
      cases hres
    · have hlenLe := hst.valid.2.1
      have heq : st.base.refs.stack.length = st.base.stackCap := by
        omega
      cases hEnsure : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | ok es me =>
          obtain ⟨hden, -⟩ := (hequal hframes heq).1 es me hEnsure
          rw [hden] at hres
          cases hres
      | fail mf =>
          obtain ⟨hmf, hnone, hsome⟩ := (hequal hframes heq).2 mf hEnsure
          cases value with
          | none =>
              have hden := hnone rfl
              rw [hden] at hres
              injection hres with he hstEq hmEq
              rw [← hstEq, ← hmEq, ← he]
              exact ⟨Or.inr rfl, rfl, hst, hst.valid.1.1, hcomb, hdisj⟩
          | some o =>
              let t := st.base.refs.inv.releaseOne o
              let stErr : FusedDomState :=
                { st with base := { st.base with
                    refs := { st.base.refs with inv := t } } }
              obtain ⟨hpost, hdenPush, hsafe1, hinvErr, hoccEq, hoccNe⟩ :=
                hsome o rfl
              have hdenPush' : FusedPushDenotes A E m st (some o) =
                  .error .noMemory stErr m := by
                simpa [stErr, t] using hdenPush
              rw [hdenPush'] at hres
              injection hres with he hstEq hmEq
              rw [← hstEq, ← hmEq, ← he]
              have hinvErr' : FusedDomInv S m stErr := by
                simpa [stErr, t] using hinvErr
              have hsafe1' : Invocation.MultiSafe S stErr.base.refs.inv := by
                simpa [stErr, t] using hsafe1
              have hoccEq' : stErr.base.refs.inv.owned.occurs o =
                  st.base.refs.inv.owned.occurs o - 1 := by
                simpa [stErr, t] using hoccEq
              have hoccNe' : ∀ x, x ≠ o →
                  stErr.base.refs.inv.owned.occurs x =
                    st.base.refs.inv.owned.occurs x := by
                intro x hx
                simpa [stErr, t] using hoccNe x hx
              refine ⟨Or.inr rfl, rfl, hinvErr', hsafe1', ?_, ?_⟩
              · intro x
                have htr : stErr.trackedOccurs x = st.trackedOccurs x := rfl
                rw [htr]
                by_cases hxo : x = o
                · subst x
                  have hs := hslackKc o rfl
                  have ho := hoccEq'
                  omega
                · have hc := hcomb x
                  have ho := hoccNe' x hxo
                  omega
              · intro x hx
                have herrEq : stErr.base.refs.inv.errRefs =
                    st.base.refs.inv.errRefs := by
                  simp [stErr, t, Invocation.releaseOne, Invocation.errRefs]
                rw [herrEq]
                exact hdisj x hx

private theorem end_clearedPairsSlots_append
    (ps₁ ps₂ : List (ObjId × ObjId)) :
    clearedPairsSlots (ps₁ ++ ps₂) =
      clearedPairsSlots ps₁ ++ clearedPairsSlots ps₂ := by
  unfold clearedPairsSlots
  rw [List.flatMap_append]

private theorem end_dictFailTrace_out_ne
    (pref rest : List (ObjId × ObjId)) (k v : ObjId) :
    clearedPairsSlots pref ++ [some k, some v] ++ livePairSlots rest ≠
      clearedPairsSlots (pref ++ (k, v) :: rest) := by
  intro h
  rw [end_clearedPairsSlots_append, List.append_assoc] at h
  have hcs : clearedPairsSlots ((k, v) :: rest) =
      none :: none :: clearedPairsSlots rest := by
    simp [clearedPairsSlots]
  rw [hcs] at h
  have h2 := end_append_cancel_left h
  simp only [List.cons_append] at h2
  cases h2

private theorem dictLoopTrace_cleared_err {E : Env} {S : Singletons} {d : ObjId} :
    ∀ {s0 pairs sf out}, DictLoopTrace E S d s0 pairs sf out →
      out = clearedPairsSlots pairs → sf.err = s0.err := by
  intro s0 pairs sf out h
  induction h with
  | nil s =>
      intro _
      rfl
  | success s0 s1 s2 sf k v cached hh rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      have houtRest : outRest = clearedPairsSlots rest := by
        simpa using congrArg (List.drop 2) hout
      have htail := ih houtRest
      have h1eq : s1.err = s0.err := by
        obtain ⟨rK, outK, hpostSet⟩ := hset
        unfold dictSetItemKnownHash at hpostSet
        obtain ⟨-, htSet⟩ := hpostSet
        unfold DictSetPost at htSet
        rw [htSet]
        exact end_dictUpsert_err s0 d k v
      have h2eq : s2.err = s1.err := by
        rcases hrel with ⟨-, -, -, -, hrelEq, -⟩
        rw [hrelEq]
        simp [Invocation.releaseOne]
      rw [htail, h2eq, h1eq]
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      cases hout
  | setFail s0 s1 k v rest h rK outK e hpostSet hp =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      cases hout

private theorem dictLoopTrace_errRefs_nil {E : Env} {S : Singletons} {d : ObjId} :
    ∀ {s0 pairs sf out}, DictLoopTrace E S d s0 pairs sf out →
      out ≠ clearedPairsSlots pairs → sf.errRefs = [] := by
  intro s0 pairs sf out h
  induction h with
  | nil s =>
      intro hne
      exact absurd rfl hne
  | success s0 s1 s2 sf k v cached hh rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro hne
      apply ih
      intro hrest
      apply hne
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs, hrest]
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro _
      unfold objectHash at hpostHash
      obtain ⟨-, -, -, htHash⟩ := hpostHash
      rw [htHash]
      simp [Invocation.errRefs, Invocation.raise, Invocation.releaseOne]
  | setFail s0 s1 k v rest h rK outK e hpostSet hp =>
      intro _
      unfold dictSetItemKnownHash at hpostSet
      obtain ⟨-, -, -, htSet⟩ := hpostSet
      rw [htSet]
      simp [Invocation.errRefs, Invocation.raise, Invocation.releaseOne]

private theorem newListFromRefs_null_errRefs_nil {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {r : ApiResult}
    (hd : newListFromRefsDenotes E s slots r t) (hr : r = .null) :
    t.errRefs = [] := by
  rcases hd with ⟨out, e, herr⟩ | ⟨out, l, t0, hok, hcell, hdisj, ht, hrnew⟩
  · unfold listNew at herr
    obtain ⟨-, -, -, htEq⟩ := herr
    rw [htEq]
    simp [Invocation.raise, Invocation.errRefs]
  · rw [hrnew] at hr
    cases hr

private theorem newDictFromRefs_null_errRefs_nil {S : Singletons} {E : Env}
    {s t : Invocation} {slots : List (Option ObjId)} {r : ApiResult}
    {outSlots : List (Option ObjId)}
    (hd : newDictFromRefsDenotes S E s slots r t outSlots) (hr : r = .null) :
    t.errRefs = [] := by
  rcases hd with
    ⟨out, e, hzero, hpost, hout⟩ |
    ⟨out, e, hnz, hpost, hout⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, hout⟩ |
    ⟨sp, pref, rest, k, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, hout⟩
  · unfold dictNew at hpost
    obtain ⟨-, -, -, htEq⟩ := hpost
    rw [htEq]
    simp [Invocation.raise, Invocation.errRefs]
  · unfold dictNewPresized at hpost
    obtain ⟨-, -, -, htEq⟩ := hpost
    rw [htEq]
    simp [Invocation.raise, Invocation.errRefs]
  · rw [hrnew] at hr
    cases hr
  · have hne : (clearedPairsSlots pref ++ [some k, some v] ++
        livePairSlots rest) ≠ clearedPairsSlots sp.pairs := by
      rw [hsplit]
      exact end_dictFailTrace_out_ne pref rest k v
    rw [ht]
    exact dictLoopTrace_errRefs_nil htrace hne

private theorem newDictFromRefs_newRef_err {S : Singletons} {E : Env}
    {s t : Invocation} {slots : List (Option ObjId)} {r : ApiResult}
    {d : ObjId} {outSlots : List (Option ObjId)}
    (hd : newDictFromRefsDenotes S E s slots r t outSlots)
    (hr : r = .newRef d) : t.err = s.err := by
  rcases hd with
    ⟨out, e, hzero, hpost, hout⟩ |
    ⟨out, e, hnz, hpost, hout⟩ |
    ⟨sp, d0, t0, t', out, hcre, hpairs, htrace, hrnew, ht, hout⟩ |
    ⟨sp, pref, rest, k, v, d0, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, hout⟩
  · unfold dictNew at hpost
    obtain ⟨hrnull, -, -, -⟩ := hpost
    rw [hr] at hrnull
    cases hrnull
  · unfold dictNewPresized at hpost
    obtain ⟨hrnull, -, -, -⟩ := hpost
    rw [hr] at hrnull
    cases hrnull
  · have ht0 := (newDictCreationPost_facts hcre).2.2
    have htr := dictLoopTrace_cleared_err htrace rfl
    rw [ht, htr, ht0]
  · rw [hr] at hrnew
    cases hrnew

/-! ## The source-branch denotation of `Fused.end` -/

inductive FusedEndDenotes (S : Singletons) (A : AllocOp) (E : Env)
    (m : Mem) (st : FusedDomState) (isObject : Bool) : FusedEndResult → Prop
  | depthBad (hf : st.base.frames = []) :
      FusedEndDenotes S A E m st isObject (.error .badTape st m)
  | frameMismatch (rest : List FusedFrame) (f : FusedFrame)
      (hf : st.base.frames = rest ++ [f]) (hne : f.isObject ≠ isObject) :
      FusedEndDenotes S A E m st isObject (.error .badTape st m)
  | oddObject (rest : List FusedFrame) (f : FusedFrame)
      (hf : st.base.frames = rest ++ [f])
      (hmatch : f.isObject = isObject) (hisObj : f.isObject = true)
      (hfailed : f.failed = false)
      (hodd : (st.base.refs.stack.length - f.start) % 2 ≠ 0) :
      FusedEndDenotes S A E m st isObject
        (.error .badTape (popLastFrame st) m)
  | frameFailed (rest : List FusedFrame) (f : FusedFrame)
      (hf : st.base.frames = rest ++ [f])
      (hmatch : f.isObject = isObject)
      (hfailed : f.failed = true)
      (hready : ReleaseReady st.base.refs.inv
        (rangeIds st.base.refs.stack f.start
          (st.base.refs.stack.length - f.start))) :
      FusedEndDenotes S A E m st isObject
        (FusedEndResult.ofPush
          (FusedPushDenotes A E m
            (fusedReleaseTruncate (popLastFrame st) f.start
              (st.base.refs.stack.length - f.start)) none))
  | listOk (rest : List FusedFrame) (f : FusedFrame) (l : ObjId)
      (t : Invocation)
      (hf : st.base.frames = rest ++ [f])
      (hobj : f.isObject = false) (hisObj : isObject = false)
      (hfailed : f.failed = false)
      (hden : FusedBuildListDenotes E (popLastFrame st).base f.start
        (st.base.refs.stack.length - f.start) (.newRef l) t) :
      FusedEndDenotes S A E m st isObject
        (FusedEndResult.ofPush
          (FusedPushDenotes A E m
            (fusedBuildPre (popLastFrame st) t f.start) (some l)))
  | listFail (rest : List FusedFrame) (f : FusedFrame)
      (t : Invocation)
      (hf : st.base.frames = rest ++ [f])
      (hobj : f.isObject = false) (hisObj : isObject = false)
      (hfailed : f.failed = false)
      (hden : FusedBuildListDenotes E (popLastFrame st).base f.start
        (st.base.refs.stack.length - f.start) .null t)
      (hready : ReleaseReady t
        (rangeIds st.base.refs.stack f.start
          (st.base.refs.stack.length - f.start))) :
      FusedEndDenotes S A E m st isObject
        (FusedEndResult.ofPush
          (FusedPushDenotes A E m
            (fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)) none))
  | dictOk (rest : List FusedFrame) (f : FusedFrame) (d : ObjId)
      (t : Invocation) (outSlots : List (Option ObjId))
      (hf : st.base.frames = rest ++ [f])
      (hobj : f.isObject = true) (hisObj : isObject = true)
      (hfailed : f.failed = false)
      (heven : (st.base.refs.stack.length - f.start) % 2 = 0)
      (hden : FusedBuildDictDenotes S E (popLastFrame st).base f.start
        ((st.base.refs.stack.length - f.start) / 2) (.newRef d) t outSlots)
      (houtlen : outSlots.length = st.base.refs.stack.length - f.start) :
      FusedEndDenotes S A E m st isObject
        (FusedEndResult.ofPush
          (FusedPushDenotes A E m
            (fusedBuildPre (popLastFrame st) t f.start) (some d)))
  | dictFail (rest : List FusedFrame) (f : FusedFrame)
      (t : Invocation) (outSlots : List (Option ObjId))
      (hf : st.base.frames = rest ++ [f])
      (hobj : f.isObject = true) (hisObj : isObject = true)
      (hfailed : f.failed = false)
      (heven : (st.base.refs.stack.length - f.start) % 2 = 0)
      (hden : FusedBuildDictDenotes S E (popLastFrame st).base f.start
        ((st.base.refs.stack.length - f.start) / 2) .null t outSlots)
      (houtlen : outSlots.length = st.base.refs.stack.length - f.start)
      (hready : ReleaseReady t
        (rangeIds (st.base.refs.stack.take f.start ++ outSlots)
          f.start (st.base.refs.stack.length - f.start))) :
      FusedEndDenotes S A E m st isObject
        (FusedEndResult.ofPush
          (FusedPushDenotes A E m
            (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
              f.start (st.base.refs.stack.length - f.start)) none))

/-! ## Main contract -/

theorem Fused_end_contract_kc {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (isObject : Bool)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st)
    (kcIds : List ObjId)
    (hcomb : ∀ o, st.trackedOccurs o + kcIds.occurs o ≤
      st.base.refs.inv.owned.occurs o)
    (hdisj : ∀ o ∈ kcIds, o ∉ st.base.refs.inv.errRefs) :
    ∀ out : FusedEndResult, FusedEndDenotes S A E m st isObject out →
      match out with
      | .ok st' m' =>
          m'.WF ∧ FusedDomInv S m' st' ∧
          Invocation.MultiSafe S st'.base.refs.inv ∧
          (∀ o, st'.trackedOccurs o + kcIds.occurs o ≤
            st'.base.refs.inv.owned.occurs o) ∧
          (∀ o ∈ kcIds, o ∉ st'.base.refs.inv.errRefs)
      | .error e st' m' =>
          (e = .badTape ∨ e = .noMemory) ∧ m' = m ∧
          FusedDomInv S m' st' ∧
          Invocation.MultiSafe S st'.base.refs.inv ∧
          (∀ o, st'.trackedOccurs o + kcIds.occurs o ≤
            st'.base.refs.inv.owned.occurs o) ∧
          (∀ o ∈ kcIds, o ∉ st'.base.refs.inv.errRefs) := by
  intro out hden
  cases hden with
  | depthBad hf =>
      exact ⟨Or.inl rfl, rfl, hst, hst.valid.1.1, hcomb, hdisj⟩
  | frameMismatch rest f hf hne =>
      exact ⟨Or.inl rfl, rfl, hst, hst.valid.1.1, hcomb, hdisj⟩
  | oddObject rest f hf hmatch hisObj hfailed hodd =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hpopComb : ∀ o, (popLastFrame st).trackedOccurs o +
          kcIds.occurs o ≤
          (popLastFrame st).base.refs.inv.owned.occurs o := by
        intro o
        have htr : (popLastFrame st).trackedOccurs o = st.trackedOccurs o := rfl
        rw [htr]
        exact hcomb o
      have hpopDisj : ∀ o ∈ kcIds,
          o ∉ (popLastFrame st).base.refs.inv.errRefs := by
        intro o ho
        simpa [popLastFrame] using hdisj o ho
      exact ⟨Or.inl rfl, rfl, hpopInv,
        by simpa [popLastFrame] using hst.valid.1.1, hpopComb, hpopDisj⟩
  | frameFailed rest f hf hmatch hfailed hready =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hstarts0 := hst.valid.2.2.2.2.1
      have hfmem : f ∈ st.base.frames := by rw [hf]; simp
      have hstartLe : f.start ≤ st.base.refs.stack.length := hstarts0 f hfmem
      have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise
          (· ≤ ·) := by
        have h := hst.framesOrdered
        rw [hf, List.map_append] at h
        exact h
      have hrestStarts : ∀ g ∈ rest, g.start ≤ f.start :=
        frames_prefix_le_last hordSplit
      have hstartsPop : ∀ g ∈ (popLastFrame st).base.frames,
          g.start ≤ f.start := by
        intro g hg
        have hEq := popLastFrame_of_split hf
        rw [hEq] at hg
        exact hrestStarts g hg
      have hlen : f.start + (st.base.refs.stack.length - f.start) =
          (popLastFrame st).base.refs.stack.length := by
        show f.start + (st.base.refs.stack.length - f.start) =
          st.base.refs.stack.length
        omega
      have hpopComb : ∀ o, (popLastFrame st).trackedOccurs o +
          kcIds.occurs o ≤
          (popLastFrame st).base.refs.inv.owned.occurs o := by
        intro o
        have htr : (popLastFrame st).trackedOccurs o = st.trackedOccurs o := rfl
        rw [htr]
        exact hcomb o
      have hpopDisj : ∀ o ∈ kcIds,
          o ∉ (popLastFrame st).base.refs.inv.errRefs := by
        intro o ho
        simpa [popLastFrame] using hdisj o ho
      obtain ⟨hinvPre, hMultiPre, hcombPre, hdisjPre⟩ :=
        releaseTruncate_kc (S := S) (m := m) (st := popLastFrame st)
          (start := f.start) (len := st.base.refs.stack.length - f.start)
          hpopInv hlen hready hstartsPop kcIds hpopComb hpopDisj
      have herrPush : ∀ o, (none : Option ObjId) = some o →
          o ∉ (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)).base.refs.inv.errRefs := by
        intro o ho
        cases ho
      have hslackPush : ∀ o, (none : Option ObjId) = some o →
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)).trackedOccurs o + 1 +
              kcIds.occurs o ≤
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)).base.refs.inv.owned.occurs o := by
        intro o ho
        cases ho
      cases hpush : FusedPushDenotes A E m
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)) none with
      | ok st' m' =>
          dsimp [FusedEndResult.ofPush]
          exact fusedPush_kc_ok hA hinvPre hcombPre hdisjPre herrPush
            hslackPush hpush
      | error e st' m' =>
          dsimp [FusedEndResult.ofPush]
          exact fusedPush_kc_error hA hinvPre hcombPre hdisjPre herrPush
            hslackPush hpush
  | listOk rest f l t hf hobj hisObj hfailed hden =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hpopComb : ∀ o, (popLastFrame st).trackedOccurs o +
          kcIds.occurs o ≤
          (popLastFrame st).base.refs.inv.owned.occurs o := by
        intro o
        have htr : (popLastFrame st).trackedOccurs o = st.trackedOccurs o := rfl
        rw [htr]
        exact hcomb o
      have hpopDisj : ∀ o ∈ kcIds,
          o ∉ (popLastFrame st).base.refs.inv.errRefs := by
        intro o ho
        simpa [popLastFrame] using hdisj o ho
      have hstarts0 := hst.valid.2.2.2.2.1
      have hfmem : f ∈ st.base.frames := by rw [hf]; simp
      have hstartLe : f.start ≤ st.base.refs.stack.length := hstarts0 f hfmem
      have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise
          (· ≤ ·) := by
        have h := hst.framesOrdered
        rw [hf, List.map_append] at h
        exact h
      have hrestStarts : ∀ g ∈ rest, g.start ≤ f.start :=
        frames_prefix_le_last hordSplit
      have hstartsPop : ∀ g ∈ (popLastFrame st).base.frames,
          g.start ≤ f.start := by
        intro g hg
        have hEq := popLastFrame_of_split hf
        rw [hEq] at hg
        exact hrestStarts g hg
      obtain ⟨hbound, hMulti, hres⟩ :=
        Fused_buildList_contract (S := S) (E := E) hL hpopInv.valid hden
      rcases hres with ⟨out, e, hpostErr⟩ |
        ⟨out, l', c, hr, hlook, hcobj, hlmem, hocc, hlayout⟩
      · unfold listNew at hpostErr
        obtain ⟨hrnull, -, -, -⟩ := hpostErr
        cases hrnull
      · have hl' : l' = l := by
          injection hr with h
          exact h.symm
        subst l'
        let count := st.base.refs.stack.length - f.start
        let L := listSlotChildren (fusedStackSlice (popLastFrame st).base
          f.start count)
        obtain ⟨hlNotOwn, hlNotHeap, hlDisj, htErr⟩ :=
          newListDenotes_newRef (E := E) (s := (popLastFrame st).base.refs.inv)
            (slots := fusedStackSlice (popLastFrame st).base f.start count)
            (l := l) (t := t) hden.2
        have hErrT : ∀ x ∈ kcIds, x ∉ t.errRefs := by
          intro x hx
          have herrEq : t.errRefs =
              (popLastFrame st).base.refs.inv.errRefs := by
            unfold Invocation.errRefs
            rw [htErr]
          rw [herrEq]
          exact hpopDisj x hx
        have hlNotErrT : l ∉ t.errRefs := by
          have hErrOld : l ∉ (popLastFrame st).base.refs.inv.errRefs := by
            intro hmem
            have hlive := Invocation.errRefs_live_of_exceptionRefsLive
              (s := (popLastFrame st).base.refs.inv)
              hst.valid.1.1.2.1 l hmem
            exact hlNotHeap (end_live_mem_objects hlive)
          unfold Invocation.errRefs
          rw [htErr]
          exact hErrOld
        have hsliceEq : fusedStackSlice (popLastFrame st).base f.start count =
            st.base.refs.stack.drop f.start := by
          unfold fusedStackSlice
          show (st.base.refs.stack.drop f.start).take count =
            st.base.refs.stack.drop f.start
          have hlen : (st.base.refs.stack.drop f.start).length = count :=
            List.length_drop
          rw [← hlen]
          exact List.take_of_length_le (Nat.le_refl _)
        have hprefix : ∀ x, (popLastFrame st).base.refs.stackIds.occurs x =
            ((st.base.refs.stack.take f.start).filterMap id).occurs x +
              L.occurs x := by
          intro x
          have h1 := end_filterMap_take_drop_occurs st.base.refs.stack f.start x
          change (st.base.refs.stack.filterMap id).occurs x = _
          rw [h1]
          have hdropEq : st.base.refs.stack.drop f.start =
              fusedStackSlice (popLastFrame st).base f.start count :=
            hsliceEq.symm
          rw [hdropEq]
          rfl
        have hown : ∀ x, t.owned.occurs x =
            (popLastFrame st).base.refs.inv.owned.occurs x - L.occurs x +
              (if x = l then 1 else 0) := by
          intro x
          simpa [L, count] using hocc x
        have hfreshOld : (popLastFrame st).base.refs.inv.owned.occurs l = 0 :=
          List.occurs_eq_zero_of_not_mem hlNotOwn
        have hLfresh : L.occurs l = 0 :=
          List.occurs_eq_zero_of_not_mem (by simpa [L, count] using hlDisj)
        obtain ⟨hinvPre, hMultiPre, hcombPre, hdisjPre, hfreshTracked,
          hslackKcPre⟩ :=
          buildPre_kc (S := S) (m := m) (st := popLastFrame st)
            (t := t) (start := f.start) (L := L) (fresh := l)
            hpopInv hMulti hstartLe hstartsPop hprefix hown hfreshOld hLfresh
            kcIds hpopComb hErrT
        have herrPush : ∀ o, (some l : Option ObjId) = some o →
            o ∉ t.errRefs := by
          intro o ho
          injection ho with h
          subst o
          exact hlNotErrT
        have hslackPush : ∀ o, (some l : Option ObjId) = some o →
            (fusedBuildPre (popLastFrame st) t f.start).trackedOccurs o + 1 +
              kcIds.occurs o ≤ t.owned.occurs o := by
          intro o ho
          injection ho with h
          exact hslackKcPre o h
        cases hpush : FusedPushDenotes A E m
            (fusedBuildPre (popLastFrame st) t f.start) (some l) with
        | ok st' m' =>
            dsimp [FusedEndResult.ofPush]
            exact fusedPush_kc_ok hA hinvPre hcombPre hdisjPre herrPush
              hslackPush hpush
        | error e st' m' =>
            dsimp [FusedEndResult.ofPush]
            exact fusedPush_kc_error hA hinvPre hcombPre hdisjPre herrPush
              hslackPush hpush
  | listFail rest f t hf hobj hisObj hfailed hden hready =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hpopComb : ∀ o, (popLastFrame st).trackedOccurs o +
          kcIds.occurs o ≤
          (popLastFrame st).base.refs.inv.owned.occurs o := by
        intro o
        have htr : (popLastFrame st).trackedOccurs o = st.trackedOccurs o := rfl
        rw [htr]
        exact hcomb o
      have hpopDisj : ∀ o ∈ kcIds,
          o ∉ (popLastFrame st).base.refs.inv.errRefs := by
        intro o ho
        simpa [popLastFrame] using hdisj o ho
      have hstarts0 := hst.valid.2.2.2.2.1
      have hfmem : f ∈ st.base.frames := by rw [hf]; simp
      have hstartLe : f.start ≤ st.base.refs.stack.length := hstarts0 f hfmem
      have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise
          (· ≤ ·) := by
        have h := hst.framesOrdered
        rw [hf, List.map_append] at h
        exact h
      have hrestStarts : ∀ g ∈ rest, g.start ≤ f.start :=
        frames_prefix_le_last hordSplit
      have hstartsPop : ∀ g ∈ (popLastFrame st).base.frames,
          g.start ≤ f.start := by
        intro g hg
        have hEq := popLastFrame_of_split hf
        rw [hEq] at hg
        exact hrestStarts g hg
      obtain ⟨hbound, hMulti, hres⟩ :=
        Fused_buildList_contract (S := S) (E := E) hL hpopInv.valid hden
      rcases hres with ⟨out, e, hpostErr⟩ |
        ⟨out, l, c, hr, hlook, hcobj, hlmem, hocc, hlayout⟩
      · have hOwnedEq := (newListDenotes_null_owned (E := E)
          (s := (popLastFrame st).base.refs.inv)
          (slots := fusedStackSlice (popLastFrame st).base f.start
            (st.base.refs.stack.length - f.start))
          (t := t) hden.2).1
        obtain ⟨hinvN, hMultiN, htrackedN⟩ :=
          noteInv_inv (S := S) (m := m)
            (st := popLastFrame st) (t := t) (e := Fail.pyError)
            hpopInv hMulti hOwnedEq
        have herrNull : t.errRefs = [] :=
          newListFromRefs_null_errRefs_nil (E := E) hden.2 rfl
        have hcombN : ∀ o, (fusedListFailNote st t).trackedOccurs o +
            kcIds.occurs o ≤
            (fusedListFailNote st t).base.refs.inv.owned.occurs o := by
          intro o
          have h := hpopComb o
          have htr := htrackedN o
          have hinvOwned : (fusedListFailNote st t).base.refs.inv.owned =
              t.owned := by
            simp [fusedListFailNote, FusedDomState.noteInvDom]
          rw [hinvOwned, hOwnedEq]
          change ((popLastFrame st).noteInvDom Fail.pyError t).trackedOccurs o +
            kcIds.occurs o ≤ (popLastFrame st).base.refs.inv.owned.occurs o
          rw [htr]
          exact h
        have hdisjN : ∀ x ∈ kcIds,
            x ∉ (fusedListFailNote st t).base.refs.inv.errRefs := by
          intro x hx
          have herrN : (fusedListFailNote st t).base.refs.inv.errRefs = [] := by
            have hinvEq : (fusedListFailNote st t).base.refs.inv = t := rfl
            rw [hinvEq]
            exact herrNull
          rw [herrN]
          simp
        have hstartsN : ∀ g ∈ (fusedListFailNote st t).base.frames,
            g.start ≤ f.start := by
          intro g hg
          have hgPop : g ∈ (popLastFrame st).base.frames := by
            simpa [fusedListFailNote, FusedDomState.noteInvDom,
              FusedDomState.noteDom, FusedDomState.setInvDom] using hg
          exact hstartsPop g hgPop
        have hlenN : f.start + (st.base.refs.stack.length - f.start) =
            (fusedListFailNote st t).base.refs.stack.length := by
          have hsl : (fusedListFailNote st t).base.refs.stack.length =
              st.base.refs.stack.length := by
            simp [fusedListFailNote, FusedDomState.noteInvDom,
              FusedDomState.noteDom, FusedDomState.setInvDom, popLastFrame]
          rw [hsl]
          omega
        have hreadyN : ReleaseReady (fusedListFailNote st t).base.refs.inv
            (rangeIds (fusedListFailNote st t).base.refs.stack f.start
              (st.base.refs.stack.length - f.start)) := by
          simpa [fusedListFailNote, FusedDomState.noteInvDom, FusedDomState.noteDom,
            FusedDomState.setInvDom, popLastFrame] using hready
        obtain ⟨hinvPre, hMultiPre, hcombPre, hdisjPre⟩ :=
          releaseTruncate_kc (S := S) (m := m)
            (st := fusedListFailNote st t) (start := f.start)
            (len := st.base.refs.stack.length - f.start)
            hinvN hlenN hreadyN hstartsN kcIds hcombN hdisjN
        have herrPush : ∀ o, (none : Option ObjId) = some o →
            o ∉ (fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)).base.refs.inv.errRefs := by
          intro o ho
          cases ho
        have hslackPush : ∀ o, (none : Option ObjId) = some o →
            (fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)).trackedOccurs o + 1 +
                kcIds.occurs o ≤
            (fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)).base.refs.inv.owned.occurs o := by
          intro o ho
          cases ho
        cases hpush : FusedPushDenotes A E m
            (fusedReleaseTruncate (fusedListFailNote st t) f.start
              (st.base.refs.stack.length - f.start)) none with
        | ok st' m' =>
            dsimp [FusedEndResult.ofPush]
            exact fusedPush_kc_ok hA hinvPre hcombPre hdisjPre herrPush
              hslackPush hpush
        | error e st' m' =>
            dsimp [FusedEndResult.ofPush]
            exact fusedPush_kc_error hA hinvPre hcombPre hdisjPre herrPush
              hslackPush hpush
      · cases hr
  | dictOk rest f d t outSlots hf hobj hisObj hfailed heven hden houtlen =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hpopComb : ∀ o, (popLastFrame st).trackedOccurs o +
          kcIds.occurs o ≤
          (popLastFrame st).base.refs.inv.owned.occurs o := by
        intro o
        have htr : (popLastFrame st).trackedOccurs o = st.trackedOccurs o := rfl
        rw [htr]
        exact hcomb o
      have hpopDisj : ∀ o ∈ kcIds,
          o ∉ (popLastFrame st).base.refs.inv.errRefs := by
        intro o ho
        simpa [popLastFrame] using hdisj o ho
      have hstarts0 := hst.valid.2.2.2.2.1
      have hfmem : f ∈ st.base.frames := by rw [hf]; simp
      have hstartLe : f.start ≤ st.base.refs.stack.length := hstarts0 f hfmem
      have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise
          (· ≤ ·) := by
        have h := hst.framesOrdered
        rw [hf, List.map_append] at h
        exact h
      have hrestStarts : ∀ g ∈ rest, g.start ≤ f.start :=
        frames_prefix_le_last hordSplit
      have hstartsPop : ∀ g ∈ (popLastFrame st).base.frames,
          g.start ≤ f.start := by
        intro g hg
        have hEq := popLastFrame_of_split hf
        rw [hEq] at hg
        exact hrestStarts g hg
      let count := st.base.refs.stack.length - f.start
      let pairs := count / 2
      have hden' : FusedBuildDictDenotes S E (popLastFrame st).base
          f.start pairs (.newRef d) t outSlots := by
        simpa [count, pairs] using hden
      obtain ⟨hbound, hMulti, hres⟩ :=
        Fused_buildDict_contract (S := S) (E := E) hpopInv.valid hden'
      rcases hres with hAB | hCD
      · rcases hAB with ⟨out, e, hzero, hpost, howned, houtslots⟩ |
          ⟨out, e, hnz, hpost, howned, houtslots⟩
        · unfold dictNew at hpost
          obtain ⟨hrnull, -, -, -⟩ := hpost
          cases hrnull
        · unfold dictNewPresized at hpost
          obtain ⟨hrnull, -, -, -⟩ := hpost
          cases hrnull
      · rcases hCD with ⟨sp, d0, c, es, hr, hlook, hcobj, hdocc, hocc, houtslots⟩ |
          ⟨sp, pref, restp, k, v, d0, hsplit, hdNotOwnS, hdNotOwnT, hoccOther,
            hkIn, hvIn, hrestIn, houtslots, hrnull⟩
        · have hd0 : d0 = d := by
            injection hr with h
            exact h.symm
          subst d0
          have h2p : 2 * pairs = count := by
            have hdm := Nat.div_add_mod count 2
            rw [heven, Nat.add_zero] at hdm
            exact hdm
          have hsliceEq : fusedStackSlice (popLastFrame st).base f.start
              (2 * pairs) = st.base.refs.stack.drop f.start := by
            unfold fusedStackSlice
            show (st.base.refs.stack.drop f.start).take (2 * pairs) =
              st.base.refs.stack.drop f.start
            have hlen : (st.base.refs.stack.drop f.start).length = count :=
              List.length_drop
            rw [h2p, ← hlen]
            exact List.take_of_length_le (Nat.le_refl _)
          have hleftLen :
              (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).length =
                2 * pairs := by
            rw [hsliceEq, List.length_drop]
            exact h2p.symm
          have hlenSplit : 2 * sp.pairs.length + sp.tail.length = 2 * pairs := by
            have h := congrArg List.length sp.split
            rw [List.length_append, end_livePairSlots_length, hleftLen] at h
            exact h.symm
          have htailEmpty : sp.tail = [] := by
            have hle := sp.tailLen
            have hzero : sp.tail.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero hzero
          have hsliceIds :
              (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap
                id = pairIds sp.pairs := by
            have h1 := congrArg (fun l : List (Option ObjId) => l.filterMap id)
              sp.split
            calc (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id
                = (livePairSlots sp.pairs ++ sp.tail).filterMap id := h1
              _ = pairIds sp.pairs := by
                    rw [List.filterMap_append, end_dictSlotIds_livePairSlots,
                      htailEmpty]
                    simp
          obtain ⟨hdNotOwn, hdNotHeap, hdNotErrT⟩ :=
            newDictDenotes_newRef (S := S) (E := E) (s := (popLastFrame st).base.refs.inv)
              (slots := fusedStackSlice (popLastFrame st).base f.start (2 * pairs))
              (d := d) (t := t) (outSlots := outSlots)
              (by simpa [popLastFrame] using hst.valid.1.1)
              (by simpa [count, pairs, fusedStackSlice, popLastFrame] using hden.2)
          have htErr : t.err = (popLastFrame st).base.refs.inv.err :=
            newDictFromRefs_newRef_err (S := S) (E := E)
              (s := (popLastFrame st).base.refs.inv)
              (slots := fusedStackSlice (popLastFrame st).base f.start (2 * pairs))
              (r := .newRef d) (d := d) (t := t) (outSlots := outSlots)
              (by simpa [count, pairs, fusedStackSlice, popLastFrame] using hden.2)
              rfl
          have hErrT : ∀ x ∈ kcIds, x ∉ t.errRefs := by
            intro x hx
            have herrEq : t.errRefs =
                (popLastFrame st).base.refs.inv.errRefs := by
              unfold Invocation.errRefs
              rw [htErr]
            rw [herrEq]
            exact hpopDisj x hx
          have hpairD : (pairIds sp.pairs).occurs d = 0 := by
            apply List.occurs_eq_zero_of_not_mem
            intro hmem
            have hmemSlice :
                d ∈ (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id := by
              rw [hsliceIds]
              exact hmem
            have hpos : 0 <
                ((fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id).occurs d :=
              List.occurs_pos_of_mem hmemSlice
            have hsub : List.Sublist
                ((fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id)
                st.base.refs.stackIds := by
              have hsubSlots :=
                (List.take_sublist (2 * pairs)
                  (List.drop f.start st.base.refs.stack)).trans
                  (List.drop_sublist f.start st.base.refs.stack)
              exact List.Sublist.filterMap id hsubSlots
            have hle := end_occurs_sublist (o := d) hsub
            have hb := hst.valid.1.2 d
            unfold FusedRefs.OwnedBound at hb
            have hcachez : st.base.refs.cache.occurs d = 0 := by
              rw [hst.refsCacheEmpty]
              rfl
            have hmemOwn : d ∈ st.base.refs.inv.owned := by
              apply end_mem_of_occurs_pos
              omega
            have hlive := List.all_eq_true.mp hst.valid.1.1.2.2.1 d hmemOwn
            exact hdNotHeap (end_live_mem_objects hlive)
          have hprefix : ∀ x, (popLastFrame st).base.refs.stackIds.occurs x =
              ((st.base.refs.stack.take f.start).filterMap id).occurs x +
                (pairIds sp.pairs).occurs x := by
            intro x
            have h1 := end_filterMap_take_drop_occurs st.base.refs.stack f.start x
            change (st.base.refs.stack.filterMap id).occurs x = _
            rw [h1]
            have hdropEq : st.base.refs.stack.drop f.start =
                fusedStackSlice (popLastFrame st).base f.start (2 * pairs) :=
              hsliceEq.symm
            rw [hdropEq]
            change ((st.base.refs.stack.take f.start).filterMap id).occurs x +
                ((fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id).occurs x = _
            rw [hsliceIds]
          have hown : ∀ x, t.owned.occurs x =
              (popLastFrame st).base.refs.inv.owned.occurs x -
                (pairIds sp.pairs).occurs x +
                (if x = d then 1 else 0) := by
            intro x
            by_cases hxd : x = d
            · subst x
              have hN : t.owned.occurs d =
                  (popLastFrame st).base.refs.inv.owned.occurs d + 1 := hdocc
              rw [hN]
              have hOld : (popLastFrame st).base.refs.inv.owned.occurs d = 0 :=
                List.occurs_eq_zero_of_not_mem hdNotOwn
              rw [hOld, hpairD]
              simp
            · rw [if_neg hxd]
              exact hocc x hxd
          have hfreshOld : (popLastFrame st).base.refs.inv.owned.occurs d = 0 :=
            List.occurs_eq_zero_of_not_mem hdNotOwn
          obtain ⟨hinvPre, hMultiPre, hcombPre, hdisjPre, hfreshTracked,
            hslackKcPre⟩ :=
            buildPre_kc (S := S) (m := m) (st := popLastFrame st)
              (t := t) (start := f.start) (L := pairIds sp.pairs) (fresh := d)
              hpopInv hMulti hstartLe hstartsPop hprefix hown hfreshOld hpairD
              kcIds hpopComb hErrT
          have herrPush : ∀ o, (some d : Option ObjId) = some o →
              o ∉ t.errRefs := by
            intro o ho
            injection ho with h
            subst o
            exact hdNotErrT
          have hslackPush : ∀ o, (some d : Option ObjId) = some o →
              (fusedBuildPre (popLastFrame st) t f.start).trackedOccurs o + 1 +
                kcIds.occurs o ≤ t.owned.occurs o := by
            intro o ho
            injection ho with h
            exact hslackKcPre o h
          cases hpush : FusedPushDenotes A E m
              (fusedBuildPre (popLastFrame st) t f.start) (some d) with
          | ok st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_ok hA hinvPre hcombPre hdisjPre herrPush
                hslackPush hpush
          | error e st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_error hA hinvPre hcombPre hdisjPre herrPush
                hslackPush hpush
        · cases hrnull
  | dictFail rest f t outSlots hf hobj hisObj hfailed heven hden houtlen hready =>
      have hpopInv : FusedDomInv S m (popLastFrame st) :=
        popLastFrame_inv_of_split hst hf
      have hstarts0 := hst.valid.2.2.2.2.1
      have hfmem : f ∈ st.base.frames := by rw [hf]; simp
      have hstartLe : f.start ≤ st.base.refs.stack.length := hstarts0 f hfmem
      have hordSplit : ((rest.map FusedFrame.start) ++ [f.start]).Pairwise
          (· ≤ ·) := by
        have h := hst.framesOrdered
        rw [hf, List.map_append] at h
        exact h
      have hrestStarts : ∀ g ∈ rest, g.start ≤ f.start :=
        frames_prefix_le_last hordSplit
      have hstartsPop : ∀ g ∈ (popLastFrame st).base.frames,
          g.start ≤ f.start := by
        intro g hg
        have hEq := popLastFrame_of_split hf
        rw [hEq] at hg
        exact hrestStarts g hg
      let count := st.base.refs.stack.length - f.start
      let pairs := count / 2
      have hden' : FusedBuildDictDenotes S E (popLastFrame st).base
          f.start pairs .null t outSlots := by
        simpa [count, pairs] using hden
      obtain ⟨hbound, hMulti, hres⟩ :=
        Fused_buildDict_contract (S := S) (E := E) hpopInv.valid hden'
      have hT : t.errRefs = [] :=
        newDictFromRefs_null_errRefs_nil (S := S) (E := E) hden'.2 rfl
      have hdisjT : ∀ x ∈ kcIds, x ∉ t.errRefs := by
        intro x hx
        rw [hT]
        simp
      have h2p : 2 * pairs = count := by
        have hdm := Nat.div_add_mod count 2
        rw [heven, Nat.add_zero] at hdm
        exact hdm
      have hsliceEq : fusedStackSlice (popLastFrame st).base f.start
          (2 * pairs) = st.base.refs.stack.drop f.start := by
        unfold fusedStackSlice
        show (st.base.refs.stack.drop f.start).take (2 * pairs) =
          st.base.refs.stack.drop f.start
        have hlen : (st.base.refs.stack.drop f.start).length = count :=
          List.length_drop
        rw [h2p, ← hlen]
        exact List.take_of_length_le (Nat.le_refl _)
      have hfinish : ∀ (hinvSw : FusedDomInv S m
          (fusedSliceReplace st t f.start outSlots)),
          (∀ o, (fusedSliceReplace st t f.start outSlots).trackedOccurs o +
            kcIds.occurs o ≤ t.owned.occurs o) →
          (∀ o ∈ kcIds,
            o ∉ (fusedSliceReplace st t f.start outSlots).base.refs.inv.errRefs) →
          FusedDomInv S m (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start count) ∧
          Invocation.MultiSafe S (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start count).base.refs.inv ∧
          (∀ o, (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start count).trackedOccurs o +
            kcIds.occurs o ≤
            (fusedReleaseTruncate
              (fusedDictFailNote st t f.start outSlots) f.start count).base.refs.inv.owned.occurs o) ∧
          (∀ o ∈ kcIds, o ∉ (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start count).base.refs.inv.errRefs) := by
        intro hinvSw hcombSw hdisjSw
        have hnote := noteInv_inv (S := S) (m := m)
          (st := fusedSliceReplace st t f.start outSlots) (t := t)
          (e := Fail.pyError) hinvSw hMulti rfl
        obtain ⟨hinvN, hMultiN, htrackedN⟩ := hnote
        have hcombN : ∀ o, (fusedDictFailNote st t f.start outSlots).trackedOccurs o +
            kcIds.occurs o ≤
            (fusedDictFailNote st t f.start outSlots).base.refs.inv.owned.occurs o := by
          intro o
          have h := hcombSw o
          have htr := htrackedN o
          have hinvEq : (fusedDictFailNote st t f.start outSlots).base.refs.inv = t := rfl
          rw [hinvEq]
          change ((fusedSliceReplace st t f.start outSlots).noteInvDom Fail.pyError t).trackedOccurs o +
            kcIds.occurs o ≤ t.owned.occurs o
          rw [htr]
          exact h
        have hdisjN : ∀ x ∈ kcIds,
            x ∉ (fusedDictFailNote st t f.start outSlots).base.refs.inv.errRefs := by
          intro x hx
          have hEq : (fusedDictFailNote st t f.start outSlots).base.refs.inv.errRefs =
              (fusedSliceReplace st t f.start outSlots).base.refs.inv.errRefs := rfl
          rw [hEq]
          exact hdisjSw x hx
        have hstartsN : ∀ g ∈ (fusedDictFailNote st t f.start outSlots).base.frames,
            g.start ≤ f.start := by
          intro g hg
          have hgPop : g ∈ (popLastFrame st).base.frames := by
            simpa [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
              FusedDomState.noteDom, FusedDomState.setInvDom,
              FusedDomState.setStackDom] using hg
          exact hstartsPop g hgPop
        have hlenN : f.start + (st.base.refs.stack.length - f.start) =
            (fusedDictFailNote st t f.start outSlots).base.refs.stack.length := by
          have hstackN : (fusedDictFailNote st t f.start outSlots).base.refs.stack.length =
              (st.base.refs.stack.take f.start ++ outSlots).length := by
            simp [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
              FusedDomState.noteDom, FusedDomState.setInvDom,
              FusedDomState.setStackDom]
          rw [hstackN]
          simp [List.length_append, List.length_take, Nat.min_eq_left hstartLe,
            houtlen]
        have hreadyN : ReleaseReady
            (fusedDictFailNote st t f.start outSlots).base.refs.inv
            (rangeIds (fusedDictFailNote st t f.start outSlots).base.refs.stack
              f.start (st.base.refs.stack.length - f.start)) := by
          simpa [fusedDictFailNote, fusedSliceReplace, FusedDomState.noteInvDom,
            FusedDomState.noteDom, FusedDomState.setInvDom,
            FusedDomState.setStackDom] using hready
        obtain ⟨hinvPre, hMultiPre, hcombPre, hdisjPre⟩ :=
          releaseTruncate_kc (S := S) (m := m)
            (st := fusedDictFailNote st t f.start outSlots)
            (start := f.start) (len := st.base.refs.stack.length - f.start)
            hinvN hlenN hreadyN hstartsN kcIds hcombN hdisjN
        exact ⟨hinvPre, hMultiPre, hcombPre, hdisjPre⟩
      rcases hres with hAB | hCD
      · rcases hAB with ⟨out, e, hzero, hpost, howned, houtslots⟩ |
          ⟨out, e, hnz, hpost, howned, houtslots⟩
        · have hstackEq : st.base.refs.stack.take f.start ++ outSlots =
              st.base.refs.stack := by
            rw [houtslots, hsliceEq]
            exact List.take_append_drop f.start st.base.refs.stack
          have hstackRel : ∀ x, st.base.refs.stackIds.occurs x =
              ((st.base.refs.stack.take f.start ++ outSlots).filterMap id).occurs x +
                ([] : List ObjId).occurs x := by
            intro x
            rw [hstackEq]
            change (st.base.refs.stack.filterMap id).occurs x =
              (st.base.refs.stack.filterMap id).occurs x + 0
            simp
          have hPopEq : (popLastFrame st).base.refs.inv = st.base.refs.inv := by
            simp [popLastFrame]
          have howned' : t.owned = st.base.refs.inv.owned := by
            simpa [hPopEq] using howned
          have hown : ∀ x, t.owned.occurs x =
              st.base.refs.inv.owned.occurs x - ([] : List ObjId).occurs x := by
            intro x
            rw [howned', end_occurs_nil, Nat.sub_zero]
          obtain ⟨hinvSw, hMultiSw, hcombSw, hdisjSw⟩ :=
            sliceReplace_kc (S := S) (m := m) (st := st) (rest := rest)
              (f := f) (t := t) (start := f.start) (outSlots := outSlots)
              (removed := []) hst hf hMulti hstartLe houtlen hrestStarts
              hstackRel hown kcIds hcomb hdisjT
          have hpre := hfinish hinvSw hcombSw hdisjSw
          have herrPush : ∀ o, (none : Option ObjId) = some o →
              o ∉ (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.errRefs := by
            intro o ho
            cases ho
          have hslackPush : ∀ o, (none : Option ObjId) = some o →
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).trackedOccurs o + 1 + kcIds.occurs o ≤
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.owned.occurs o := by
            intro o ho
            cases ho
          cases hpush : FusedPushDenotes A E m
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start (st.base.refs.stack.length - f.start)) none with
          | ok st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_ok hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush
          | error e st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_error hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush
        · have hstackEq : st.base.refs.stack.take f.start ++ outSlots =
              st.base.refs.stack := by
            rw [houtslots, hsliceEq]
            exact List.take_append_drop f.start st.base.refs.stack
          have hstackRel : ∀ x, st.base.refs.stackIds.occurs x =
              ((st.base.refs.stack.take f.start ++ outSlots).filterMap id).occurs x +
                ([] : List ObjId).occurs x := by
            intro x
            rw [hstackEq]
            change (st.base.refs.stack.filterMap id).occurs x =
              (st.base.refs.stack.filterMap id).occurs x + 0
            simp
          have hPopEq : (popLastFrame st).base.refs.inv = st.base.refs.inv := by
            simp [popLastFrame]
          have howned' : t.owned = st.base.refs.inv.owned := by
            simpa [hPopEq] using howned
          have hown : ∀ x, t.owned.occurs x =
              st.base.refs.inv.owned.occurs x - ([] : List ObjId).occurs x := by
            intro x
            rw [howned', end_occurs_nil, Nat.sub_zero]
          obtain ⟨hinvSw, hMultiSw, hcombSw, hdisjSw⟩ :=
            sliceReplace_kc (S := S) (m := m) (st := st) (rest := rest)
              (f := f) (t := t) (start := f.start) (outSlots := outSlots)
              (removed := []) hst hf hMulti hstartLe houtlen hrestStarts
              hstackRel hown kcIds hcomb hdisjT
          have hpre := hfinish hinvSw hcombSw hdisjSw
          have herrPush : ∀ o, (none : Option ObjId) = some o →
              o ∉ (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.errRefs := by
            intro o ho
            cases ho
          have hslackPush : ∀ o, (none : Option ObjId) = some o →
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).trackedOccurs o + 1 + kcIds.occurs o ≤
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.owned.occurs o := by
            intro o ho
            cases ho
          cases hpush : FusedPushDenotes A E m
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start (st.base.refs.stack.length - f.start)) none with
          | ok st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_ok hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush
          | error e st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_error hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush
      · rcases hCD with ⟨sp, d0, c, es, hr, hlook, hcobj, hdocc, hocc, houtslots⟩ |
          ⟨sp, pref, restp, k, v, d0, hsplit, hdNotOwnS, hdNotOwnT, hoccOther,
            hkIn, hvIn, hrestIn, houtslots, hrnull⟩
        · cases hr
        · have hleftLen :
              (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).length =
                2 * pairs := by
            rw [hsliceEq, List.length_drop]
            exact h2p.symm
          have hlenSplit : 2 * sp.pairs.length + sp.tail.length = 2 * pairs := by
            have h := congrArg List.length sp.split
            rw [List.length_append, end_livePairSlots_length, hleftLen] at h
            exact h.symm
          have htailEmpty : sp.tail = [] := by
            have hle := sp.tailLen
            have hzero : sp.tail.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero hzero
          have hsliceIds :
              (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap
                id = pairIds sp.pairs := by
            have h1 := congrArg (fun l : List (Option ObjId) => l.filterMap id)
              sp.split
            calc (fusedStackSlice (popLastFrame st).base f.start (2 * pairs)).filterMap id
                = (livePairSlots sp.pairs ++ sp.tail).filterMap id := h1
              _ = pairIds sp.pairs := by
                    rw [List.filterMap_append, end_dictSlotIds_livePairSlots,
                      htailEmpty]
                    simp
          have hPopEq : (popLastFrame st).base.refs.inv = st.base.refs.inv := by
            simp [popLastFrame]
          have houtIds : outSlots.filterMap id = pairIds ((k, v) :: restp) := by
            rw [houtslots, htailEmpty]
            simp only [List.append_assoc, List.filterMap_append,
              end_dictSlotIds_clearedPairsSlots]
            rw [end_dictSlotIds_livePairSlots restp]
            simp [pairIds_cons]
          have hstackRel : ∀ x, st.base.refs.stackIds.occurs x =
              ((st.base.refs.stack.take f.start ++ outSlots).filterMap id).occurs x +
                (pairIds pref).occurs x := by
            intro x
            have htakeDrop :=
              end_filterMap_take_drop_occurs st.base.refs.stack f.start x
            have hnewOcc :
                ((st.base.refs.stack.take f.start ++ outSlots).filterMap id).occurs x =
                  ((st.base.refs.stack.take f.start).filterMap id).occurs x +
                    (pairIds ((k, v) :: restp)).occurs x := by
              rw [List.filterMap_append, houtIds, end_occurs_append]
            have holdOcc : st.base.refs.stackIds.occurs x =
                ((st.base.refs.stack.take f.start).filterMap id).occurs x +
                  (pairIds sp.pairs).occurs x := by
              change (st.base.refs.stack.filterMap id).occurs x = _
              rw [htakeDrop]
              have hdropEq : st.base.refs.stack.drop f.start =
                  fusedStackSlice (popLastFrame st).base f.start (2 * pairs) :=
                hsliceEq.symm
              rw [hdropEq, hsliceIds]
            rw [hnewOcc, holdOcc, hsplit, end_pairIds_append, end_occurs_append]
            omega
          have hown : ∀ x, t.owned.occurs x =
              st.base.refs.inv.owned.occurs x - (pairIds pref).occurs x := by
            intro x
            by_cases hxd : x = d0
            · subst x
              have hdNotOwnS' : d0 ∉ st.base.refs.inv.owned := by
                simpa [hPopEq] using hdNotOwnS
              have hOld := List.occurs_eq_zero_of_not_mem hdNotOwnS'
              have hT0 := List.occurs_eq_zero_of_not_mem hdNotOwnT
              rw [hOld, hT0]
              simp
            · have := hoccOther x hxd
              simpa [hPopEq] using this
          obtain ⟨hinvSw, hMultiSw, hcombSw, hdisjSw⟩ :=
            sliceReplace_kc (S := S) (m := m) (st := st) (rest := rest)
              (f := f) (t := t) (start := f.start) (outSlots := outSlots)
              (removed := pairIds pref) hst hf hMulti hstartLe houtlen
              hrestStarts hstackRel hown kcIds hcomb hdisjT
          have hpre := hfinish hinvSw hcombSw hdisjSw
          have herrPush : ∀ o, (none : Option ObjId) = some o →
              o ∉ (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.errRefs := by
            intro o ho
            cases ho
          have hslackPush : ∀ o, (none : Option ObjId) = some o →
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).trackedOccurs o + 1 + kcIds.occurs o ≤
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start count).base.refs.inv.owned.occurs o := by
            intro o ho
            cases ho
          cases hpush : FusedPushDenotes A E m
              (fusedReleaseTruncate (fusedDictFailNote st t f.start outSlots)
                f.start (st.base.refs.stack.length - f.start)) none with
          | ok st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_ok hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush
          | error e st' m' =>
              dsimp [FusedEndResult.ofPush]
              exact fusedPush_kc_error hA hpre.1 hpre.2.2.1 hpre.2.2.2 herrPush
                hslackPush hpush

theorem Fused_end_contract {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (isObject : Bool)
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hst : FusedDomInv S m st) :
    ∀ out : FusedEndResult, FusedEndDenotes S A E m st isObject out →
      match out with
      | .ok st' m' =>
          m'.WF ∧ FusedDomInv S m' st' ∧
          Invocation.MultiSafe S st'.base.refs.inv ∧
          (∀ o, st'.trackedOccurs o ≤ st'.base.refs.inv.owned.occurs o)
      | .error e st' m' =>
          (e = .badTape ∨ e = .noMemory) ∧ m' = m ∧
          (e = .noMemory → ∀ o,
            st'.trackedOccurs o ≤ st'.base.refs.inv.owned.occurs o) := by
  intro out hden
  have h := Fused_end_contract_kc (S := S) (A := A) (E := E) (m := m)
    (st := st) isObject hA hL hst [] (by
      intro o
      rw [end_occurs_nil, Nat.add_zero]
      exact hst.trackedBound o) (by
      intro o ho
      simp at ho) out hden
  cases out with
  | ok st' m' =>
      refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      intro o
      have hb := h.2.2.2.1 o
      rw [end_occurs_nil, Nat.add_zero] at hb
      exact hb
  | error e st' m' =>
      refine ⟨h.1, h.2.1, ?_⟩
      intro _
      intro o
      have hb := h.2.2.2.2.1 o
      rw [end_occurs_nil, Nat.add_zero] at hb
      exact hb

/-! ## Non-vacuity witnesses -/

private theorem endSampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private def endInlineState (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame) : FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := stack, root := none }
        stackCap := cap
        onHeap := false
        frames := frames
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := true }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

private theorem endInlineInv (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o)
    (hlen : stack.length ≤ cap)
    (hcap : cap = 0 ∨ cap = fusedInlineNodes)
    (hflen : frames.length ≤ maxFrames)
    (hstarts : ∀ f ∈ frames, f.start ≤ stack.length)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·)) :
    FusedDomInv sampleSingletons Mem.empty (endInlineState stack cap frames) := by
  refine ⟨Mem.empty_WF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨endSampleMultiSafe, ?_⟩, hlen, ?_, hflen, hstarts, ?_, ?_⟩
    · intro o
      have hb := hbound o
      change ([] : List ObjId).occurs o + (stack.filterMap id).occurs o +
        rootOccurs (none : Option ObjId) o ≤ sampleInvocation.owned.occurs o
      rw [end_occurs_nil, end_rootOccurs_none, Nat.zero_add, Nat.add_zero]
      exact hb
    · cases hcap with
      | inl h => rw [h]; show (0 : Nat) ≤ maxUsize; decide
      | inr h => rw [h]; show fusedInlineNodes ≤ maxUsize; decide
    · show ScratchState.empty.WF Mem.empty
      simp [ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      simp [endInlineState] at hkc
  · simpa [endInlineState] using hord
  · intro hon
    simp [endInlineState] at hon
  · intro honF
    exact ⟨rfl, hcap⟩
  · refine ⟨?_, ?_⟩
    · simp [endInlineState]
    · intro kc hkc
      simp [endInlineState] at hkc
  · rfl
  · intro o
    have htr : (endInlineState stack cap frames).trackedOccurs o =
        (stack.filterMap id).occurs o := by
      rw [end_tracked_eq]
      simp [endInlineState, FusedRefs.stackIds, rootOccurs, List.occurs]
    rw [htr]
    exact hbound o
  · intro sp cp hsp
    simp [endInlineState] at hsp
  · intro sp q hsp
    simp [endInlineState] at hsp
  · intro cp q hcp
    simp [endInlineState] at hcp

@[reducible] private def endParentFrame : FusedFrame :=
  { isObject := false, start := 0, failed := false }

@[reducible] private def endArrayChildFrame : FusedFrame :=
  { isObject := false, start := 0, failed := false }

@[reducible] private def endFailedChildFrame : FusedFrame :=
  { isObject := false, start := 0, failed := true }

@[reducible] private def endObjectChildFrame : FusedFrame :=
  { isObject := true, start := 0, failed := false }

@[reducible] private def endDictChildFrame : FusedFrame :=
  { isObject := true, start := 0, failed := false }

private theorem end_one_slot_bound (o : ObjId) :
    (([some 3] : List (Option ObjId)).filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  change ([3] : List ObjId).occurs o ≤ ([3] : List ObjId).occurs o
  exact Nat.le_refl _

private theorem end_empty_bound (o : ObjId) :
    (([] : List (Option ObjId)).filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  rw [end_occurs_nil]
  exact Nat.zero_le _

@[reducible] private def endListT : Invocation :=
  listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 3]

private theorem endListDen :
    newListFromRefsDenotes dictEnv sampleInvocation [some 3] (.newRef 9)
      endListT := by
  right
  refine ⟨[], 9, sampleInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl,
      by decide⟩
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects (by decide))]
    simp
  · decide

@[reducible] private def endDictT : Invocation :=
  sampleInvocation.alloc 9 (.dict [])

private theorem endDictDen :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation []
      (.newRef 9) endDictT [] := by
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9, endDictT, endDictT,
    [], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], ?_⟩, rfl, by decide, ?_⟩
    · unfold dictNew
      dsimp only
      exact ⟨⟨9, rfl, by decide, by decide, by decide, rfl⟩, rfl⟩
    · refine ⟨{ obj := .dict [], refcnt := 1, immortal := false }, ?_, rfl⟩
      simp [sampleInvocation, Invocation.alloc, Heap.lookup]
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil endDictT
  · simp [clearedSlots, clearedPairsSlots]

@[reducible] private def endDictFailT : Invocation :=
  sampleInvocation.raise ⟨.memory, "PyDict_New", none, none⟩

private theorem end_releaseWordMatches_3 :
    ReleaseWordMatches { low := 1, high := 0 }
      { obj := .list [1, 7], refcnt := 1, immortal := false } := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show (1 : Nat) < refcountLaneModulus
      decide
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro h
      simp at h
    · intro _
      exact ⟨rfl, by decide, rfl⟩
  · intro _
    show (1 : Nat) < 2 ^ 31
    decide

private theorem endDictFailDen :
    newDictFromRefsDenotes sampleSingletons dictEnv sampleInvocation [] .null
      endDictFailT [] := by
  refine Or.inl ⟨[], ⟨.memory, "PyDict_New", none, none⟩, rfl, ?_, rfl⟩
  unfold dictNew
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem end_releaseReady_3 :
    ReleaseReady sampleInvocation (rangeIds [some 3] 0 1) := by
  constructor
  · intro o ho
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    decide
  · intro o ho c hc
    have ho3 : o = 3 := by simpa [rangeIds] using ho
    subst o
    have hcEq : c = { obj := .list [1, 7], refcnt := 1, immortal := false } := by
      have hl : sampleInvocation.heap.lookup 3 =
          some { obj := .list [1, 7], refcnt := 1, immortal := false } := rfl
      rw [hl] at hc
      injection hc with h
      exact h.symm
    subst hcEq
    exact ⟨{ low := 1, high := 0 }, end_releaseWordMatches_3⟩

/-! ### Array success witness -/

@[reducible] private def endArrayState : FusedDomState :=
  endInlineState [some 3] fusedInlineNodes [endParentFrame, endArrayChildFrame]

@[reducible] private def endArrayPre : FusedDomState :=
  fusedBuildPre (popLastFrame endArrayState) endListT 0

@[reducible] private def endArrayFinal : FusedDomState :=
  endArrayPre.pushStack (some 9)

private theorem endArrayInv :
    FusedDomInv sampleSingletons Mem.empty endArrayState := by
  apply endInlineInv
  · exact end_one_slot_bound
  · decide
  · exact Or.inr rfl
  · decide
  · intro f hf
    simp [endArrayState, endInlineState, endParentFrame, endArrayChildFrame] at hf
    rcases hf with rfl | rfl <;> simp
  · decide

private theorem endArrayBuildDen :
    FusedBuildListDenotes dictEnv (popLastFrame endArrayState).base 0 1
      (.newRef 9) endListT := by
  unfold FusedBuildListDenotes
  refine ⟨?_, ?_⟩
  · simp [endArrayState, endInlineState, popLastFrame, popLast,
      endParentFrame, endArrayChildFrame]
  · simpa [fusedStackSlice, endArrayState, endInlineState, popLastFrame,
      popLast, endParentFrame, endArrayChildFrame] using endListDen

private theorem endArrayPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty endArrayPre (some 9) =
      .ok endArrayFinal Mem.empty := by
  have hframes : endArrayPre.base.frames ≠ [] := by
    simp [endArrayPre, fusedBuildPre, popLastFrame, popLast, endArrayState,
      endInlineState, endParentFrame, endArrayChildFrame]
  have hlt : endArrayPre.base.refs.stack.length < endArrayPre.base.stackCap := by
    simp [endArrayPre, fusedBuildPre, popLastFrame, popLast, endInlineState,
      endArrayState, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endArrayFinal, FusedDomState.pushStack, writeStackSlotMem, endArrayPre,
    fusedBuildPre, popLastFrame, popLast, endArrayState, endInlineState,
    endParentFrame, endArrayChildFrame]

private theorem endArrayDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endArrayState false
      (.ok endArrayFinal Mem.empty) := by
  have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endArrayState false
      (FusedEndResult.ofPush
        (FusedPushDenotes m1Alloc dictEnv Mem.empty
          (fusedBuildPre (popLastFrame endArrayState) endListT 0) (some 9))) :=
    FusedEndDenotes.listOk [endParentFrame] endArrayChildFrame 9 endListT
      rfl rfl rfl rfl endArrayBuildDen
  rw [show FusedPushDenotes m1Alloc dictEnv Mem.empty
        (fusedBuildPre (popLastFrame endArrayState) endListT 0) (some 9) =
      .ok endArrayFinal Mem.empty from by simpa [endArrayPre] using endArrayPush] at hc
  simpa [FusedEndResult.ofPush] using hc

theorem witness_Fused_end_array_ok :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endArrayState false
        (.ok endArrayFinal Mem.empty) ∧
      endArrayFinal.base.frames = [endParentFrame] ∧
      endArrayFinal.base.refs.stack = [some 9] ∧
      endArrayFinal.base.refs.root = none ∧
      Invocation.MultiSafe sampleSingletons endArrayFinal.base.refs.inv ∧
      FusedDomInv sampleSingletons Mem.empty endArrayFinal ∧
      (∀ o, endArrayFinal.trackedOccurs o ≤
        endArrayFinal.base.refs.inv.owned.occurs o) := by
  have hc := Fused_end_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) (m := Mem.empty) (st := endArrayState) false
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions) endArrayInv
    (.ok endArrayFinal Mem.empty) endArrayDen
  dsimp at hc
  rcases hc with ⟨-, hinv, hmulti, htrack⟩
  refine ⟨endArrayDen, ?_, ?_, ?_, hmulti, hinv, htrack⟩
  all_goals simp [endArrayFinal, FusedDomState.pushStack, endArrayPre,
    fusedBuildPre, popLastFrame, popLast, endArrayState, endInlineState,
    endParentFrame, endArrayChildFrame]

/-! ### Failed-frame release witness -/

@[reducible] private def endFailedState : FusedDomState :=
  endInlineState [some 3] fusedInlineNodes [endParentFrame, endFailedChildFrame]

@[reducible] private def endFailedPre : FusedDomState :=
  fusedReleaseTruncate (popLastFrame endFailedState) 0 1

@[reducible] private def endFailedFinal : FusedDomState :=
  endFailedPre.pushStack none

private theorem endFailedInv :
    FusedDomInv sampleSingletons Mem.empty endFailedState := by
  apply endInlineInv
  · exact end_one_slot_bound
  · decide
  · exact Or.inr rfl
  · decide
  · intro f hf
    simp [endFailedState, endInlineState, endParentFrame,
      endFailedChildFrame] at hf
    rcases hf with rfl | rfl <;> simp
  · decide

private theorem endFailedPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
        (fusedReleaseTruncate (popLastFrame endFailedState) 0 1) none =
      .ok endFailedFinal Mem.empty := by
  have hframes : (fusedReleaseTruncate (popLastFrame endFailedState) 0
      1).base.frames ≠ [] := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, popLastFrame, popLast, endFailedState,
      endInlineState, endParentFrame, endFailedChildFrame]
  have hlt : (fusedReleaseTruncate (popLastFrame endFailedState) 0
      1).base.refs.stack.length <
      (fusedReleaseTruncate (popLastFrame endFailedState) 0 1).base.stackCap := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, clearRange, popLastFrame, popLast,
      endFailedState, endInlineState, endParentFrame, endFailedChildFrame,
      fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endFailedFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, popLastFrame, popLast,
    endFailedState, endInlineState, endParentFrame, endFailedChildFrame]

private theorem endFailedDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endFailedState false
      (.ok endFailedFinal Mem.empty) := by
  have hready : ReleaseReady endFailedState.base.refs.inv
      (rangeIds endFailedState.base.refs.stack 0
        (endFailedState.base.refs.stack.length - 0)) := by
    simpa [endFailedState, endInlineState, endParentFrame,
      endFailedChildFrame] using end_releaseReady_3
  have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endFailedState false
      (FusedEndResult.ofPush
        (FusedPushDenotes m1Alloc dictEnv Mem.empty
          (fusedReleaseTruncate (popLastFrame endFailedState) 0
            (endFailedState.base.refs.stack.length - 0)) none)) :=
    FusedEndDenotes.frameFailed [endParentFrame] endFailedChildFrame
      rfl rfl rfl hready
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty
      (fusedReleaseTruncate (popLastFrame endFailedState) 0
        (endFailedState.base.refs.stack.length - 0)) none =
      .ok endFailedFinal Mem.empty := by
    simpa [endFailedState, endInlineState] using endFailedPush
  rw [hpush] at hc
  simpa [FusedEndResult.ofPush] using hc

theorem witness_Fused_end_failed_frame_release :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endFailedState false
        (.ok endFailedFinal Mem.empty) ∧
      endFailedFinal.base.refs.stack = [none] ∧
      endFailedFinal.base.frames = [{ endParentFrame with failed := true }] ∧
      sampleInvocation.owned.occurs 3 = 1 ∧
      endFailedFinal.base.refs.inv.owned.occurs 3 = 0 ∧
      Invocation.MultiSafe sampleSingletons endFailedFinal.base.refs.inv ∧
      FusedDomInv sampleSingletons Mem.empty endFailedFinal := by
  have hc := Fused_end_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) (m := Mem.empty) (st := endFailedState) false
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions) endFailedInv
    (.ok endFailedFinal Mem.empty) endFailedDen
  dsimp at hc
  rcases hc with ⟨-, hinv, hmulti, -⟩
  have howned0 : endFailedFinal.base.refs.inv.owned.occurs 3 = 0 := by
    have hpopInv : FusedDomInv sampleSingletons Mem.empty
        (popLastFrame endFailedState) :=
      popLastFrame_inv_of_split (rest := [endParentFrame])
        (f := endFailedChildFrame) endFailedInv rfl
    have hready : ReleaseReady (popLastFrame endFailedState).base.refs.inv
        (rangeIds (popLastFrame endFailedState).base.refs.stack 0 1) := by
      simpa [endFailedState, endInlineState, popLastFrame, popLast,
        endParentFrame, endFailedChildFrame] using end_releaseReady_3
    have hrel := releaseRangeDom_contract (S := sampleSingletons) (m := Mem.empty)
      (st := popLastFrame endFailedState) (start := 0) (len := 1)
      hpopInv (by decide) hready
    have hocc := hrel.2.2.1 3
    have hpopOcc : (popLastFrame endFailedState).base.refs.inv.owned.occurs 3 = 1 := by
      change ([3] : List ObjId).occurs 3 = 1
      decide
    have hids : (rangeIds (popLastFrame endFailedState).base.refs.stack 0 1).occurs 3 = 1 := by
      change ([3] : List ObjId).occurs 3 = 1
      decide
    have hocc0 : ((popLastFrame endFailedState).releaseRangeDom 0 1).base.refs.inv.owned.occurs 3 = 0 := by
      rw [hocc, hpopOcc, hids]
    simpa [endFailedFinal, endFailedPre, fusedReleaseTruncate,
      FusedDomState.truncateStackDom, FusedDomState.pushStack, popLastFrame,
      popLast, endFailedState, endInlineState, endParentFrame,
      endFailedChildFrame] using hocc0
  refine ⟨endFailedDen, ?_, ?_, rfl, howned0, hmulti, hinv⟩
  all_goals simp [endFailedFinal, endFailedPre, fusedReleaseTruncate,
    FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
    FusedDomState.pushStack, markLastFailed, clearRange, popLastFrame, popLast,
    endFailedState, endInlineState, endParentFrame, endFailedChildFrame]

/-! ### Odd-object BadTape and frame-mismatch witnesses -/

@[reducible] private def endObjectState : FusedDomState :=
  endInlineState [some 3] fusedInlineNodes [endParentFrame, endObjectChildFrame]

private theorem endObjectInv :
    FusedDomInv sampleSingletons Mem.empty endObjectState := by
  apply endInlineInv
  · exact end_one_slot_bound
  · decide
  · exact Or.inr rfl
  · decide
  · intro f hf
    simp [endObjectState, endInlineState, endParentFrame,
      endObjectChildFrame] at hf
    rcases hf with rfl | rfl <;> simp
  · decide

private theorem endOddDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endObjectState true
      (.error .badTape (popLastFrame endObjectState) Mem.empty) := by
  refine FusedEndDenotes.oddObject [endParentFrame] endObjectChildFrame
    rfl rfl rfl rfl ?_
  decide

theorem witness_Fused_end_odd_object_badTape :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endObjectState true
        (.error .badTape (popLastFrame endObjectState) Mem.empty) ∧
      (popLastFrame endObjectState).base.frames = [endParentFrame] ∧
      (popLastFrame endObjectState).base.refs.stack = [some 3] ∧
      FusedDomInv sampleSingletons Mem.empty (popLastFrame endObjectState) ∧
      (Fail.badTape = Fail.badTape ∨ Fail.badTape = Fail.noMemory) ∧
      Mem.empty = Mem.empty := by
  have hpopInv := popLastFrame_inv_of_split (rest := [endParentFrame])
    (f := endObjectChildFrame) endObjectInv rfl
  have hc := Fused_end_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) (m := Mem.empty) (st := endObjectState) true
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions) endObjectInv
    (.error .badTape (popLastFrame endObjectState) Mem.empty) endOddDen
  dsimp at hc
  rcases hc with ⟨hbad, hm, -⟩
  refine ⟨endOddDen, ?_, ?_, hpopInv, hbad, hm⟩
  all_goals simp [popLastFrame, popLast, endObjectState, endInlineState,
    endParentFrame, endObjectChildFrame]

private theorem endMismatchDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endObjectState false
      (.error .badTape endObjectState Mem.empty) := by
  refine FusedEndDenotes.frameMismatch [endParentFrame] endObjectChildFrame
    rfl ?_
  decide

theorem witness_Fused_end_frame_mismatch :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endObjectState false
        (.error .badTape endObjectState Mem.empty) ∧
      endObjectState.base.frames = [endParentFrame, endObjectChildFrame] ∧
      endObjectState.base.refs.stack = [some 3] ∧
      FusedDomInv sampleSingletons Mem.empty endObjectState := by
  refine ⟨endMismatchDen, ?_, ?_, endObjectInv⟩
  all_goals simp [endObjectState, endInlineState, endParentFrame,
    endObjectChildFrame]

/-! ### Dict success and dict failure witnesses -/

@[reducible] private def endDictOkState : FusedDomState :=
  endInlineState [] fusedInlineNodes [endParentFrame, endDictChildFrame]

@[reducible] private def endDictOkPre : FusedDomState :=
  fusedBuildPre (popLastFrame endDictOkState) endDictT 0

@[reducible] private def endDictOkFinal : FusedDomState :=
  endDictOkPre.pushStack (some 9)

private theorem endDictOkInv :
    FusedDomInv sampleSingletons Mem.empty endDictOkState := by
  apply endInlineInv
  · exact end_empty_bound
  · decide
  · exact Or.inr rfl
  · decide
  · intro f hf
    simp [endDictOkState, endInlineState, endParentFrame,
      endDictChildFrame] at hf
    rcases hf with rfl | rfl <;> simp
  · decide

private theorem endDictOkBuildDen :
    FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame endDictOkState).base 0 0 (.newRef 9) endDictT [] := by
  unfold FusedBuildDictDenotes
  refine ⟨?_, ?_⟩
  · simp [endDictOkState, endInlineState, popLastFrame, popLast,
      endParentFrame, endDictChildFrame]
  · simpa [fusedStackSlice, endDictOkState, endInlineState, popLastFrame,
      popLast, endParentFrame, endDictChildFrame] using endDictDen

private theorem endDictOkPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty endDictOkPre (some 9) =
      .ok endDictOkFinal Mem.empty := by
  have hframes : endDictOkPre.base.frames ≠ [] := by
    simp [endDictOkPre, fusedBuildPre, popLastFrame, popLast, endDictOkState,
      endInlineState, endParentFrame, endDictChildFrame]
  have hlt : endDictOkPre.base.refs.stack.length < endDictOkPre.base.stackCap := by
    simp [endDictOkPre, fusedBuildPre, popLastFrame, popLast, endDictOkState,
      endInlineState, fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endDictOkFinal, FusedDomState.pushStack, writeStackSlotMem,
    endDictOkPre, fusedBuildPre, popLastFrame, popLast, endDictOkState,
    endInlineState, endParentFrame, endDictChildFrame]

private theorem endDictOkDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endDictOkState true
      (.ok endDictOkFinal Mem.empty) := by
  have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endDictOkState true
      (FusedEndResult.ofPush
        (FusedPushDenotes m1Alloc dictEnv Mem.empty
          (fusedBuildPre (popLastFrame endDictOkState) endDictT 0) (some 9))) :=
    FusedEndDenotes.dictOk [endParentFrame] endDictChildFrame 9 endDictT []
      rfl rfl rfl rfl (by decide) endDictOkBuildDen rfl
  rw [show FusedPushDenotes m1Alloc dictEnv Mem.empty
        (fusedBuildPre (popLastFrame endDictOkState) endDictT 0) (some 9) =
      .ok endDictOkFinal Mem.empty from by simpa [endDictOkPre] using endDictOkPush] at hc
  simpa [FusedEndResult.ofPush] using hc

theorem witness_Fused_end_dict_ok :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endDictOkState true
        (.ok endDictOkFinal Mem.empty) ∧
      endDictOkFinal.base.frames = [endParentFrame] ∧
      endDictOkFinal.base.refs.stack = [some 9] ∧
      endDictOkFinal.base.refs.root = none ∧
      Invocation.MultiSafe sampleSingletons endDictOkFinal.base.refs.inv ∧
      FusedDomInv sampleSingletons Mem.empty endDictOkFinal ∧
      (∀ o, endDictOkFinal.trackedOccurs o ≤
        endDictOkFinal.base.refs.inv.owned.occurs o) := by
  have hc := Fused_end_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) (m := Mem.empty) (st := endDictOkState) true
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions) endDictOkInv
    (.ok endDictOkFinal Mem.empty) endDictOkDen
  dsimp at hc
  rcases hc with ⟨-, hinv, hmulti, htrack⟩
  refine ⟨endDictOkDen, ?_, ?_, ?_, hmulti, hinv, htrack⟩
  all_goals simp [endDictOkFinal, FusedDomState.pushStack, endDictOkPre,
    fusedBuildPre, popLastFrame, popLast, endDictOkState, endInlineState,
    endParentFrame, endDictChildFrame]

@[reducible] private def endDictFailPre : FusedDomState :=
  fusedReleaseTruncate
    (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0

@[reducible] private def endDictFailFinal : FusedDomState :=
  endDictFailPre.pushStack none

private theorem endDictFailBuildDen :
    FusedBuildDictDenotes sampleSingletons dictEnv
      (popLastFrame endDictOkState).base 0 0 .null endDictFailT [] := by
  unfold FusedBuildDictDenotes
  refine ⟨?_, ?_⟩
  · simp [endDictOkState, endInlineState, popLastFrame, popLast,
      endParentFrame, endDictChildFrame]
  · simpa [fusedStackSlice, endDictOkState, endInlineState, popLastFrame,
      popLast, endParentFrame, endDictChildFrame] using endDictFailDen

private theorem endDictFailReady :
    ReleaseReady endDictFailT
      (rangeIds (endDictOkState.base.refs.stack.take 0 ++ []) 0 0) := by
  constructor
  · intro o ho
    simp [rangeIds] at ho
  · intro o ho
    simp [rangeIds] at ho

private theorem endDictFailPush :
    FusedPushDenotes m1Alloc dictEnv Mem.empty
        (fusedReleaseTruncate
          (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0) none =
      .ok endDictFailFinal Mem.empty := by
  have hframes : (fusedReleaseTruncate
        (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0).base.frames ≠ [] := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, fusedDictFailNote, fusedSliceReplace,
      FusedDomState.noteInvDom, FusedDomState.noteDom, FusedDomState.setInvDom,
      FusedDomState.setStackDom, popLastFrame, popLast, endDictOkState,
      endInlineState, endParentFrame, endDictChildFrame]
  have hlt : (fusedReleaseTruncate
        (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0).base.refs.stack.length <
      (fusedReleaseTruncate
        (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0).base.stackCap := by
    simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, clearRange, fusedDictFailNote,
      fusedSliceReplace, FusedDomState.noteInvDom, FusedDomState.noteDom,
      FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame, popLast,
      endDictOkState, endInlineState, endParentFrame, endDictChildFrame,
      fusedInlineNodes]
  unfold FusedPushDenotes
  rw [if_neg hframes, if_pos hlt]
  simp [endDictFailFinal, FusedDomState.pushStack, writeStackSlotMem,
    fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, fusedDictFailNote,
    fusedSliceReplace, FusedDomState.noteInvDom, FusedDomState.noteDom,
    FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame, popLast,
    endDictOkState, endInlineState, endParentFrame, endDictChildFrame]

private theorem endDictFailEndDen :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endDictOkState true
      (.ok endDictFailFinal Mem.empty) := by
  have hc : FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty
      endDictOkState true
      (FusedEndResult.ofPush
        (FusedPushDenotes m1Alloc dictEnv Mem.empty
          (fusedReleaseTruncate
            (fusedDictFailNote endDictOkState endDictFailT 0 []) 0 0) none)) :=
    FusedEndDenotes.dictFail [endParentFrame] endDictChildFrame endDictFailT []
      rfl rfl rfl rfl (by decide) endDictFailBuildDen rfl endDictFailReady
  rw [endDictFailPush] at hc
  simpa [FusedEndResult.ofPush] using hc

theorem witness_Fused_end_dict_fail :
    FusedEndDenotes sampleSingletons m1Alloc dictEnv Mem.empty endDictOkState true
        (.ok endDictFailFinal Mem.empty) ∧
      endDictFailFinal.base.frames =
        [{ endParentFrame with failed := true }] ∧
      endDictFailFinal.base.refs.stack = [none] ∧
      endDictFailFinal.base.pending = some Fail.pyError ∧
      Invocation.MultiSafe sampleSingletons endDictFailFinal.base.refs.inv ∧
      FusedDomInv sampleSingletons Mem.empty endDictFailFinal := by
  have hc := Fused_end_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) (m := Mem.empty) (st := endDictOkState) true
    m1Alloc_admissible (by decide : dictEnv.layout.sequence.Assumptions) endDictOkInv
    (.ok endDictFailFinal Mem.empty) endDictFailEndDen
  dsimp at hc
  rcases hc with ⟨-, hinv, hmulti, -⟩
  refine ⟨endDictFailEndDen, ?_, ?_, ?_, hmulti, hinv⟩
  all_goals simp [endDictFailFinal, endDictFailPre, FusedDomState.pushStack,
    markLastFailed, fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, clearRange, fusedDictFailNote,
    fusedSliceReplace, FusedDomState.noteInvDom, FusedDomState.noteDom,
    FusedDomState.setInvDom, FusedDomState.setStackDom, popLastFrame, popLast,
    endDictOkState, endInlineState, endParentFrame, endDictChildFrame]

/-! ### Push failure (NoMemory) witness -/

private def endNoAlloc : AllocOp := { alloc := fun _ _ => none }

private theorem endNoAlloc_admissible : endNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [endNoAlloc] at h

private theorem end_replicate_none_filterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem end_replicate_none_length (n : Nat) :
    (List.replicate n (none : Option ObjId)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

@[reducible] private def endFullStack : List (Option ObjId) :=
  List.replicate fusedInlineNodes none

@[reducible] private def endParentAtCap : FusedFrame :=
  { isObject := false, start := fusedInlineNodes, failed := false }

@[reducible] private def endFailedChildAtCap : FusedFrame :=
  { isObject := false, start := fusedInlineNodes, failed := true }

@[reducible] private def endPushFailState : FusedDomState :=
  endInlineState endFullStack fusedInlineNodes
    [endParentAtCap, endFailedChildAtCap]

@[reducible] private def endPushFailPre : FusedDomState :=
  fusedReleaseTruncate (popLastFrame endPushFailState) fusedInlineNodes 0

private theorem endPushFailInv :
    FusedDomInv sampleSingletons Mem.empty endPushFailState := by
  apply endInlineInv
  · intro o
    rw [show endFullStack.filterMap id = [] from
      end_replicate_none_filterMap fusedInlineNodes]
    change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
    rw [end_occurs_nil]
    exact Nat.zero_le _
  · show endFullStack.length ≤ fusedInlineNodes
    rw [endFullStack, end_replicate_none_length]
    exact Nat.le_refl _
  · exact Or.inr rfl
  · decide
  · intro f hf
    simp [endPushFailState, endInlineState, endParentAtCap,
      endFailedChildAtCap] at hf
    rcases hf with rfl | rfl
    · show fusedInlineNodes ≤ endFullStack.length
      rw [endFullStack, end_replicate_none_length]
      exact Nat.le_refl _
    · show fusedInlineNodes ≤ endFullStack.length
      rw [endFullStack, end_replicate_none_length]
      exact Nat.le_refl _
  · show ([fusedInlineNodes, fusedInlineNodes] : List Nat).Pairwise (· ≤ ·)
    decide

private theorem endPushFailPopInv :
    FusedDomInv sampleSingletons Mem.empty (popLastFrame endPushFailState) :=
  popLastFrame_inv_of_split (rest := [endParentAtCap])
    (f := endFailedChildAtCap) endPushFailInv rfl

private theorem endPushFailReady :
    ReleaseReady (popLastFrame endPushFailState).base.refs.inv
      (rangeIds (popLastFrame endPushFailState).base.refs.stack
        fusedInlineNodes 0) := by
  constructor
  · intro o ho
    simp [rangeIds] at ho
  · intro o ho
    simp [rangeIds] at ho

private theorem endPushFailStarts :
    ∀ g ∈ (popLastFrame endPushFailState).base.frames,
      g.start ≤ fusedInlineNodes := by
  intro g hg
  simp [endPushFailState, endInlineState, popLastFrame, popLast,
    endParentAtCap, endFailedChildAtCap] at hg
  rcases hg with rfl
  simp [endParentAtCap]

private theorem endPushFailLenEq :
    fusedInlineNodes + 0 =
      (popLastFrame endPushFailState).base.refs.stack.length := by
  simp [endPushFailState, endInlineState, endFullStack, popLastFrame, popLast,
    endParentAtCap, endFailedChildAtCap, end_replicate_none_length]

private theorem endPushFailPreFacts :
    FusedDomInv sampleSingletons Mem.empty endPushFailPre ∧
      endPushFailPre.base.refs.stack.length = fusedInlineNodes := by
  have h := releaseTruncate_contract (S := sampleSingletons) (m := Mem.empty)
    (st := popLastFrame endPushFailState) (start := fusedInlineNodes) (len := 0)
    endPushFailPopInv endPushFailLenEq endPushFailReady endPushFailStarts
  exact ⟨h.1, h.2.2.1⟩

private theorem endPushFailEnsure :
    FusedEnsureDenotes endNoAlloc Mem.empty
        (fusedReleaseTruncate (popLastFrame endPushFailState)
          fusedInlineNodes 0) (fusedInlineNodes + 1) =
      .fail Mem.empty := by
  unfold FusedEnsureDenotes
  have hcap : (fusedReleaseTruncate (popLastFrame endPushFailState)
      fusedInlineNodes 0).base.stackCap = fusedInlineNodes := rfl
  have hon : (fusedReleaseTruncate (popLastFrame endPushFailState)
      fusedInlineNodes 0).base.onHeap = false := rfl
  have hnotfit : ¬ fusedInlineNodes + 1 ≤
      (fusedReleaseTruncate (popLastFrame endPushFailState)
        fusedInlineNodes 0).base.stackCap := by
    rw [hcap]
    simp [fusedInlineNodes]
  have hnotinline : ¬ ((fusedReleaseTruncate (popLastFrame endPushFailState)
        fusedInlineNodes 0).base.onHeap = false ∧
      fusedInlineNodes + 1 ≤ fusedInlineNodes) := by
    simp [fusedInlineNodes]
  rw [if_neg hnotfit, if_neg hnotinline]
  dsimp only
  have hstart : fusedEnsureStartCap
      (fusedReleaseTruncate (popLastFrame endPushFailState) fusedInlineNodes 0) =
      fusedInlineNodes := by
    rfl
  rw [hstart]
  have hgrow : fusedGrowCap fusedInlineNodes (fusedInlineNodes + 1) = some 256 := by
    change fusedGrowCap 64 65 = some 256
    decide
  rw [hgrow]
  dsimp only
  have hslice : sliceAlloc endNoAlloc Mem.empty fusedStackElemSize 256 =
      .fail Mem.empty := by
    unfold sliceAlloc
    rw [if_neg (by decide : (256 : Nat) ≠ 0)]
    rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
      maxUsize / fusedStackElemSize < 256))]
    simp [endNoAlloc]
  simp [hslice]

private theorem endPushFailResult :
    FusedPushDenotes endNoAlloc dictEnv Mem.empty endPushFailPre none =
      .error .noMemory endPushFailPre Mem.empty := by
  have hlen := endPushFailPreFacts.2
  have hcap : endPushFailPre.base.stackCap = fusedInlineNodes := rfl
  have hframes : endPushFailPre.base.frames ≠ [] := by
    simp [endPushFailPre, fusedReleaseTruncate, FusedDomState.releaseRangeDom,
      FusedDomState.truncateStackDom, popLastFrame, popLast, endPushFailState,
      endInlineState, endParentAtCap, endFailedChildAtCap]
  have hnotlt : ¬ endPushFailPre.base.refs.stack.length <
      endPushFailPre.base.stackCap := by
    rw [hlen, hcap]
    decide
  unfold FusedPushDenotes
  rw [if_neg hframes, if_neg hnotlt]
  dsimp only
  rw [hlen, endPushFailEnsure]

private theorem endPushFailDen :
    FusedEndDenotes sampleSingletons endNoAlloc dictEnv Mem.empty endPushFailState
      false (.error .noMemory endPushFailPre Mem.empty) := by
  have hready : ReleaseReady endPushFailState.base.refs.inv
      (rangeIds endPushFailState.base.refs.stack fusedInlineNodes
        (endPushFailState.base.refs.stack.length - fusedInlineNodes)) := by
    have hr : endPushFailState.base.refs.stack.length - fusedInlineNodes = 0 := by
      simp [endPushFailState, endInlineState, endFullStack,
        end_replicate_none_length]
    rw [hr]
    constructor
    · intro o ho
      simp [rangeIds] at ho
    · intro o ho
      simp [rangeIds] at ho
  have hc : FusedEndDenotes sampleSingletons endNoAlloc dictEnv Mem.empty
      endPushFailState false
      (FusedEndResult.ofPush
        (FusedPushDenotes endNoAlloc dictEnv Mem.empty
          (fusedReleaseTruncate (popLastFrame endPushFailState)
            fusedInlineNodes
            (endPushFailState.base.refs.stack.length - fusedInlineNodes))
          none)) := by
    refine FusedEndDenotes.frameFailed [endParentAtCap] endFailedChildAtCap
      rfl rfl rfl ?_
    simpa [endPushFailState, endInlineState, endFullStack,
      end_replicate_none_length] using hready
  have hpush : FusedPushDenotes endNoAlloc dictEnv Mem.empty
      (fusedReleaseTruncate (popLastFrame endPushFailState)
        fusedInlineNodes
        (endPushFailState.base.refs.stack.length - fusedInlineNodes)) none =
      .error .noMemory endPushFailPre Mem.empty := by
    have hzero : endPushFailState.base.refs.stack.length - fusedInlineNodes = 0 := by
      simp [endPushFailState, endInlineState, endFullStack,
        end_replicate_none_length]
    rw [hzero]
    simpa [endPushFailPre] using endPushFailResult
  rw [hpush] at hc
  simpa [FusedEndResult.ofPush] using hc

theorem witness_Fused_end_push_failure :
    FusedEndDenotes sampleSingletons endNoAlloc dictEnv Mem.empty endPushFailState
        false (.error .noMemory endPushFailPre Mem.empty) ∧
      endPushFailPre.base.frames = [endParentAtCap] ∧
      endPushFailPre.base.refs.stack.length = fusedInlineNodes ∧
      FusedDomInv sampleSingletons Mem.empty endPushFailPre ∧
      Invocation.MultiSafe sampleSingletons endPushFailPre.base.refs.inv ∧
      (Fail.noMemory = Fail.noMemory ∨ Fail.noMemory = Fail.badTape) ∧
      (∀ o, endPushFailPre.trackedOccurs o ≤
        endPushFailPre.base.refs.inv.owned.occurs o) := by
  have hinv := endPushFailPreFacts.1
  have hlen := endPushFailPreFacts.2
  have hc := Fused_end_contract (S := sampleSingletons) (A := endNoAlloc)
    (E := dictEnv) (m := Mem.empty) (st := endPushFailState) false
    endNoAlloc_admissible (by decide : dictEnv.layout.sequence.Assumptions)
    endPushFailInv (.error .noMemory endPushFailPre Mem.empty) endPushFailDen
  dsimp at hc
  rcases hc with ⟨-, -, hbound⟩
  have hbound' := hbound rfl
  refine ⟨endPushFailDen, ?_, hlen, hinv, hinv.valid.1.1, Or.inl rfl, hbound'⟩
  simp [endPushFailPre, fusedReleaseTruncate, FusedDomState.releaseRangeDom,
    FusedDomState.truncateStackDom, popLastFrame, popLast, endPushFailState,
    endInlineState, endParentAtCap, endFailedChildAtCap]

/-! ## Axiom census -/

#print axioms fusedEndSourceSliceTexts_length
#print axioms FusedEndResult
#print axioms FusedEndDenotes
#print axioms releaseTruncate_contract
#print axioms sliceReplace_inv
#print axioms Fused_end_contract_kc
#print axioms Fused_end_contract
#print axioms witness_Fused_end_array_ok
#print axioms witness_Fused_end_failed_frame_release
#print axioms witness_Fused_end_odd_object_badTape
#print axioms witness_Fused_end_frame_mismatch
#print axioms witness_Fused_end_dict_ok
#print axioms witness_Fused_end_dict_fail
#print axioms witness_Fused_end_push_failure

end Zjson.MemoryBridge
