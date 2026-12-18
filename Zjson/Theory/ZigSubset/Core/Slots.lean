/-
Fixed-capacity slot storage with explicit active-count bounds, range views,
clearing, and saved frames.

The model is generic in the stored element type. A slot list always has one
`Option` entry per capacity index; entries above `count` are empty in a
well-formed array. A range view produces the present ids in a window, and
clearing a range removes exactly those entries while preserving list length.
-/
import Zjson.Core.Basic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset

structure SlotArray (α : Type) where
  capacity : Nat
  slots : List (Option α)
  count : Nat

structure SlotSlice (α : Type) where
  arr : SlotArray α
  start : Nat
  len : Nat

structure SlotFrame (α : Type) where
  capacity : Nat
  slots : List (Option α)
  count : Nat

def SlotArray.WF {α : Type} (a : SlotArray α) : Prop :=
  a.slots.length = a.capacity ∧ a.count ≤ a.capacity ∧
    ∀ i, a.count ≤ i → i < a.capacity → a.slots[i]? = some none

def SlotArray.empty {α : Type} (capacity : Nat) : SlotArray α :=
  { capacity := capacity, slots := List.replicate capacity none, count := 0 }

def SlotArray.get? {α : Type} (a : SlotArray α) (i : Nat) : Option α :=
  match a.slots[i]? with
  | some (some v) => some v
  | _ => none

def SlotArray.set? {α : Type} (a : SlotArray α) (i : Nat) (v : α) : Option (SlotArray α) :=
  if i < a.count ∧ i < a.slots.length then
    some { a with slots := a.slots.set i (some v) }
  else none

def SlotArray.push? {α : Type} (a : SlotArray α) (v : α) : Option (SlotArray α) :=
  if a.count < a.capacity ∧ a.count < a.slots.length then
    some { a with
      slots := a.slots.set a.count (some v)
      count := a.count + 1 }
  else none

def rangeIds {α : Type} (slots : List (Option α)) (start len : Nat) : List α :=
  ((slots.drop start).take len).filterMap id

def clearRange {α : Type} (slots : List (Option α)) (start len : Nat) : List (Option α) :=
  (List.range slots.length).map (fun i =>
    if start ≤ i ∧ i < start + len then none else slots.getD i none)

def SlotArray.clearRange {α : Type} (a : SlotArray α) (start len : Nat) : SlotArray α :=
  { a with slots := Zjson.Theory.ZigSubset.clearRange a.slots start len }

def SlotArray.clearPrefix {α : Type} (a : SlotArray α) : SlotArray α :=
  { capacity := a.capacity, slots := List.replicate a.capacity none, count := 0 }

def SlotArray.activeIds {α : Type} (a : SlotArray α) : List α := a.slots.filterMap id

def SlotArray.rangeIds {α : Type} (a : SlotArray α) (start len : Nat) : List α :=
  Zjson.Theory.ZigSubset.rangeIds a.slots start len

def SlotSlice.ids {α : Type} (r : SlotSlice α) : List α := r.arr.rangeIds r.start r.len

def SlotSlice.WF {α : Type} (r : SlotSlice α) : Prop := r.arr.WF ∧ r.start + r.len ≤ r.arr.count

def SlotArray.save {α : Type} (a : SlotArray α) : SlotFrame α :=
  { capacity := a.capacity, slots := a.slots, count := a.count }

def SlotArray.restore {α : Type} (a : SlotArray α) (f : SlotFrame α)
    (h : f.slots.length = a.capacity) : SlotArray α :=
  { capacity := a.capacity, slots := f.slots, count := f.count }

/-! ## Range helpers -/

private theorem rangeIds_zero_zero {α : Type} (slots : List (Option α)) :
    rangeIds slots 0 0 = [] := by
  simp [rangeIds]

private theorem rangeIds_cons_zero_zero {α : Type} (x : Option α)
    (xs : List (Option α)) : rangeIds (x :: xs) 0 0 = [] := by
  simp [rangeIds]

private theorem rangeIds_cons_zero_succ {α : Type} (x : Option α)
    (xs : List (Option α)) (len : Nat) :
    rangeIds (x :: xs) 0 (len + 1) =
      (match x with | some a => [a] | none => []) ++ rangeIds xs 0 len := by
  unfold rangeIds
  simp only [List.drop_zero, List.take_succ_cons, List.drop_zero]
  cases x <;> simp

private theorem rangeIds_cons_succ {α : Type} (x : Option α)
    (xs : List (Option α)) (start len : Nat) :
    rangeIds (x :: xs) (start + 1) len = rangeIds xs start len := by
  unfold rangeIds
  rw [List.drop_succ_cons]

private theorem clearRange_cons_zero_zero {α : Type} (x : Option α)
    (xs : List (Option α)) :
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
    rw [ite_eq_right hfalse', ite_eq_right hfalse]
  rw [hcomp]

private theorem clearRange_cons_zero_succ {α : Type} (x : Option α)
    (xs : List (Option α)) (len : Nat) :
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
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ (0 ≤ j + 1 ∧ j + 1 < 0 + (len + 1)) := fun hh => h (hiff.mp hh)
      rw [ite_eq_right h', ite_eq_right h]
  rw [hcomp]

private theorem clearRange_cons_succ {α : Type} (x : Option α)
    (xs : List (Option α)) (start len : Nat) :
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
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ (start + 1 ≤ j + 1 ∧ j + 1 < start + 1 + len) := fun hh => h (hiff.mp hh)
      rw [ite_eq_right h', ite_eq_right h]
  rw [hcomp]

theorem clearRange_length {α : Type} (slots : List (Option α)) (start len : Nat) :
    (clearRange slots start len).length = slots.length := by
  simp [clearRange]

theorem clearRange_getElem?_inside {α : Type} (slots : List (Option α))
    (start len i : Nat) (hi : i < slots.length)
    (hlo : start ≤ i) (hhi : i < start + len) :
    (clearRange slots start len)[i]? = some none := by
  simp [clearRange, hi, hlo, hhi]

theorem clearRange_getElem?_outside {α : Type} (slots : List (Option α))
    (start len i : Nat) (ho : i < start ∨ start + len ≤ i) :
    (clearRange slots start len)[i]? = slots[i]? := by
  by_cases hi : i < slots.length
  · unfold clearRange
    rw [List.getElem?_map, List.getElem?_range hi]
    have hnot : ¬ (start ≤ i ∧ i < start + len) := by omega
    simp only [hnot, ↓reduceIte, Option.map_some]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · have hnone : slots[i]? = none := List.getElem?_eq_none (by omega)
    have hlen : (clearRange slots start len).length = slots.length :=
      clearRange_length slots start len
    have hnone' : (clearRange slots start len)[i]? = none :=
      List.getElem?_eq_none (by rw [hlen]; omega)
    rw [hnone, hnone']

theorem clearRange_idempotent {α : Type} (slots : List (Option α))
    (start len : Nat) :
    clearRange (clearRange slots start len) start len =
      clearRange slots start len := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < slots.length
  · have hlen : (clearRange slots start len).length = slots.length :=
      clearRange_length slots start len
    have hi' : i < (clearRange slots start len).length := by rw [hlen]; exact hi
    by_cases hin : start ≤ i ∧ i < start + len
    · rw [clearRange_getElem?_inside _ _ _ i hi' hin.1 hin.2,
          clearRange_getElem?_inside _ _ _ i hi hin.1 hin.2]
    · have hout : i < start ∨ start + len ≤ i := by omega
      rw [clearRange_getElem?_outside _ _ _ i hout,
          clearRange_getElem?_outside _ _ _ i hout]
  · have hlen : (clearRange slots start len).length = slots.length :=
      clearRange_length slots start len
    have hnone1 : (clearRange slots start len)[i]? = none :=
      List.getElem?_eq_none (by omega)
    have hnone2 : (clearRange (clearRange slots start len) start len)[i]? = none :=
      List.getElem?_eq_none (by rw [clearRange_length]; rw [hlen]; omega)
    rw [hnone1, hnone2]

/-! ## Occurrence accounting for clearing a range -/

private theorem filterMap_cons_countP {α : Type} (p : α → Bool)
    (x : Option α) (xs : List (Option α)) :
    ((x :: xs).filterMap id).countP p =
      (match x with | some a => (if p a then 1 else 0) | none => 0) +
        (xs.filterMap id).countP p := by
  cases x with
  | none =>
      simp
  | some a =>
      simp [List.filterMap, List.countP_cons, Nat.add_comm]

private theorem clearRange_filterMap_countP {α : Type} (p : α → Bool)
    (slots : List (Option α)) (start len : Nat) :
    ((clearRange slots start len).filterMap id).countP p +
      (rangeIds slots start len).countP p =
        (slots.filterMap id).countP p := by
  induction slots generalizing start len with
  | nil =>
      simp [clearRange, rangeIds]
  | cons x xs ih =>
      cases start with
      | zero =>
          cases len with
          | zero =>
              have hx := ih 0 0
              rw [rangeIds_zero_zero, List.countP_nil, Nat.add_zero] at hx
              rw [clearRange_cons_zero_zero, rangeIds_cons_zero_zero,
                filterMap_cons_countP p x xs,
                filterMap_cons_countP p x (clearRange xs 0 0),
                List.countP_nil, Nat.add_zero]
              omega
          | succ len =>
              have hx := ih 0 len
              rw [clearRange_cons_zero_succ x xs len,
                rangeIds_cons_zero_succ x xs len]
              cases x with
              | none =>
                  simp only [filterMap_cons_countP p none (clearRange xs 0 len),
                    filterMap_cons_countP p none xs,
                    List.countP_append, List.countP_nil, Nat.zero_add]
                  exact hx
              | some a =>
                  rw [filterMap_cons_countP p none (clearRange xs 0 len),
                    filterMap_cons_countP p (some a) xs,
                    List.countP_append]
                  simp only [List.countP_singleton]
                  rw [Nat.zero_add]
                  omega
      | succ start =>
          have hx := ih start len
          rw [clearRange_cons_succ x xs start len,
            rangeIds_cons_succ x xs start len]
          cases x with
          | none =>
              rw [filterMap_cons_countP p none (clearRange xs start len),
                filterMap_cons_countP p none xs]
              simp only [Nat.zero_add]
              exact hx
          | some a =>
              rw [filterMap_cons_countP p (some a) (clearRange xs start len),
                filterMap_cons_countP p (some a) xs]
              omega

/-! ## Slot-array operations -/

theorem SlotArray.empty_wf (α : Type) (capacity : Nat) :
    (SlotArray.empty (α := α) capacity).WF := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SlotArray.empty]
  · simp [SlotArray.empty]
  · intro i _ hic
    simp only [SlotArray.empty] at hic ⊢
    exact List.getElem?_replicate_of_lt hic

theorem SlotArray.push?_wf
    {α : Type} {a : SlotArray α} {v : α} {a' : SlotArray α}
    (hwf : a.WF) (h : a.push? v = some a') : a'.WF := by
  unfold SlotArray.push? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rcases hcond with ⟨hltcap, hltlen⟩
      rcases hwf with ⟨hlen, hcnt, hsuf⟩
      rw [SlotArray.WF]
      refine ⟨?_, ?_, ?_⟩
      · simp [hlen]
      · exact Nat.succ_le_of_lt hltcap
      · intro i hci hic
        change a.count + 1 ≤ i at hci
        change i < a.capacity at hic
        change (a.slots.set a.count (some v))[i]? = some none
        have hne : a.count ≠ i := by omega
        rw [List.getElem?_set_ne (i := a.count) (j := i) (h := hne)]
        exact hsuf i (by omega) hic
  · simp at h

theorem SlotArray.push?_get_old
    {α : Type} {a : SlotArray α} {v : α} {a' : SlotArray α} {i : Nat}
    (h : a.push? v = some a') (hi : i < a.count) :
    a'.get? i = a.get? i ∧ a'.count = a.count + 1 := by
  unfold SlotArray.push? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      constructor
      · unfold SlotArray.get?
        have hne : a.count ≠ i := by omega
        rw [List.getElem?_set_ne (i := a.count) (j := i) (h := hne)]
      · rfl
  · simp at h

theorem SlotArray.push?_get_new
    {α : Type} {a : SlotArray α} {v : α} {a' : SlotArray α}
    (h : a.push? v = some a') : a'.get? a.count = some v := by
  unfold SlotArray.push? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rcases hcond with ⟨hltcap, hltlen⟩
      unfold SlotArray.get?
      rw [List.getElem?_set_self (l := a.slots) (i := a.count) hltlen]
  · simp at h

theorem SlotArray.push?_capacity
    {α : Type} {a : SlotArray α} {v : α} {a' : SlotArray α}
    (h : a.push? v = some a') : a'.capacity = a.capacity := by
  unfold SlotArray.push? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rfl
  · simp at h

theorem SlotArray.push?_none_of_not_lt
    {α : Type} (a : SlotArray α) (v : α) (h : ¬ (a.count < a.capacity ∧ a.count < a.slots.length)) :
    a.push? v = none := by
  simp [SlotArray.push?, h]

theorem SlotArray.set?_wf
    {α : Type} {a : SlotArray α} {i : Nat} {v : α} {a' : SlotArray α}
    (hwf : a.WF) (h : a.set? i v = some a') : a'.WF := by
  unfold SlotArray.set? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rcases hwf with ⟨hlen, hcnt, hsuf⟩
      rw [SlotArray.WF]
      refine ⟨?_, ?_, ?_⟩
      · simp [hlen]
      · exact hcnt
      · intro k hki hkc
        change (a.slots.set i (some v))[k]? = some none
        change a.count ≤ k at hki
        change k < a.capacity at hkc
        have hilt : i < a.count := hcond.1
        have hne : i ≠ k := by omega
        rw [List.getElem?_set_ne (i := i) (j := k) (h := hne)]
        exact hsuf k hki hkc
  · simp at h

theorem SlotArray.set?_get_self
    {α : Type} {a : SlotArray α} {i : Nat} {v : α} {a' : SlotArray α}
    (h : a.set? i v = some a') : a'.get? i = some v := by
  unfold SlotArray.set? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      unfold SlotArray.get?
      rw [List.getElem?_set_self (l := a.slots) (i := i) hcond.2]
  · simp at h

theorem SlotArray.set?_get_ne
    {α : Type} {a : SlotArray α} {i j : Nat} {v : α} {a' : SlotArray α}
    (h : a.set? i v = some a') (hne : j ≠ i) : a'.get? j = a.get? j := by
  unfold SlotArray.set? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      unfold SlotArray.get?
      rw [List.getElem?_set_ne (i := i) (j := j) (h := fun hij => hne hij.symm)]
  · simp at h

theorem SlotArray.set?_count
    {α : Type} {a : SlotArray α} {i : Nat} {v : α} {a' : SlotArray α}
    (h : a.set? i v = some a') : a'.count = a.count := by
  unfold SlotArray.set? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rfl
  · simp at h

theorem SlotArray.set?_slots
    {α : Type} {a : SlotArray α} {i : Nat} {v : α} {a' : SlotArray α}
    (h : a.set? i v = some a') : a'.slots = a.slots.set i (some v) := by
  unfold SlotArray.set? at h
  split at h
  · next hcond =>
      simp only [Option.some.injEq] at h
      cases h
      rfl
  · simp at h

theorem SlotArray.clearRange_wf {α : Type} {a : SlotArray α}
    (hwf : a.WF) (start len : Nat) : (a.clearRange start len).WF := by
  rcases hwf with ⟨hlen, hcnt, hsuf⟩
  refine ⟨?_, ?_, ?_⟩
  · change (Zjson.Theory.ZigSubset.clearRange a.slots start len).length = a.capacity
    rw [clearRange_length, hlen]
  · exact hcnt
  · intro i hci hic
    simp only [SlotArray.clearRange] at hci hic
    by_cases hin : start ≤ i ∧ i < start + len
    · exact clearRange_getElem?_inside a.slots start len i
        (by omega) hin.1 hin.2
    · have hout : i < start ∨ start + len ≤ i := by omega
      change (Zjson.Theory.ZigSubset.clearRange a.slots start len)[i]? = some none
      rw [clearRange_getElem?_outside a.slots start len i hout]
      exact hsuf i hci hic

theorem SlotArray.clearPrefix_wf {α : Type} (a : SlotArray α) :
    a.clearPrefix.WF := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SlotArray.clearPrefix]
  · simp [SlotArray.clearPrefix]
  · intro i _ hic
    simp only [SlotArray.clearPrefix] at hic ⊢
    exact List.getElem?_replicate_of_lt hic

theorem SlotArray.clearPrefix_activeIds {α : Type} (a : SlotArray α) :
    a.clearPrefix.activeIds = [] := by
  have h : (List.replicate a.capacity (none : Option α)).filterMap id = [] := by
    induction a.capacity with
    | zero => rfl
    | succ n ih =>
        simp [List.replicate_succ, ih]
  simp [SlotArray.clearPrefix, SlotArray.activeIds]

theorem SlotArray.activeIds_clearRange_occurs
    {α : Type} [DecidableEq α] (a : SlotArray α) (start len : Nat) (x : α) :
    (a.clearRange start len).activeIds.countP (fun y => decide (y = x)) +
      (a.rangeIds start len).countP (fun y => decide (y = x)) =
    a.activeIds.countP (fun y => decide (y = x)) := by
  simpa [SlotArray.clearRange, SlotArray.activeIds, SlotArray.rangeIds] using
    clearRange_filterMap_countP (fun y : α => decide (y = x)) a.slots start len

/-! ## Save and restore -/

theorem SlotArray.restore_save {α : Type} (a : SlotArray α)
    (hlen : a.save.slots.length = a.capacity) :
    a.restore a.save hlen = a := by
  cases a
  rfl

theorem SlotArray.restore_count {α : Type} (a : SlotArray α) (f : SlotFrame α)
    (h : f.slots.length = a.capacity) :
    (a.restore f h).count = f.count := rfl

theorem SlotArray.restore_get? {α : Type} (a : SlotArray α) (f : SlotFrame α)
    (h : f.slots.length = a.capacity) (i : Nat) :
    (a.restore f h).get? i =
      (match f.slots[i]? with
       | some (some v) => some v
       | _ => none) := rfl

theorem SlotArray.restore_wf {α : Type} {a : SlotArray α} {f : SlotFrame α}
    (h : f.slots.length = a.capacity)
    (hcount : f.count ≤ a.capacity)
    (hsuf : ∀ i, f.count ≤ i → i < a.capacity → f.slots[i]? = some none) :
    (a.restore f h).WF := by
  refine ⟨?_, ?_, ?_⟩
  · exact h
  · exact hcount
  · exact hsuf

theorem SlotArray.restore_save_wf {α : Type} {a : SlotArray α}
    (hwf : a.WF) (hlen : a.save.slots.length = a.capacity) :
    (a.restore a.save hlen).WF := by
  rw [SlotArray.restore_save a hlen]
  exact hwf

#print axioms SlotArray.push?_wf
#print axioms SlotArray.push?_get_old
#print axioms SlotArray.push?_get_new
#print axioms SlotArray.push?_capacity
#print axioms SlotArray.set?_wf
#print axioms SlotArray.set?_get_self
#print axioms SlotArray.set?_get_ne
#print axioms clearRange_length
#print axioms clearRange_getElem?_inside
#print axioms clearRange_getElem?_outside
#print axioms clearRange_idempotent
#print axioms SlotArray.clearRange_wf
#print axioms SlotArray.clearPrefix_wf
#print axioms SlotArray.clearPrefix_activeIds
#print axioms SlotArray.activeIds_clearRange_occurs
#print axioms SlotArray.restore_save
#print axioms SlotArray.restore_wf
#print axioms SlotArray.restore_count
#print axioms SlotArray.restore_get?

end Zjson.Theory.ZigSubset
