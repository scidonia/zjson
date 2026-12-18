/-
Generic fixed-capacity slot encodings, `errdefer` unwind, and list/dict finish
composition for the bounded direct builder (`python/src/zigolean_tiny_ext.zig`).

The module applies the merged core semantics to the tiny builder's local
`items`/`codes` slot arrays and its two trailing `errdefer` release loops.  It
introduces a generic prefix slot-array constructor, encodes the tiny builder's
slot/code arrays with it, proves the item/code push and clear operations and
save/restore facts, and connects the source `errdefer` loop to the generic
`UnwindStack` and `OwnershipFrame.releaseActive_contract` layer.  It then
composes `newListFromRefs` and `newDictFromRefs` with the builder invariant,
including a concrete odd-tail dictionary slot witness, and pins the two source
`errdefer` loops by exact inclusive line range.
-/
import Zjson.MemoryBridge.TinyBuilderCore
import Zjson.MemoryBridge.CoreOwnership
import Zjson.MemoryBridge.CoreAllocFrame
import Zjson.Theory.ZigSubset.Core.Control
import Zjson.Theory.ZigSubset.Core.Unwind

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Generic prefix slot array -/

/-- A fixed-capacity slot array whose active prefix is `xs` and whose unused
tail is empty. -/
def slotArrayOfPrefix (α : Type) (cap : Nat) (xs : List (Option α))
    (hlen : xs.length ≤ cap) : SlotArray α :=
  { capacity := cap
    slots := xs ++ List.replicate (cap - xs.length) none
    count := xs.length }

@[simp] theorem slotArrayOfPrefix_capacity (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).capacity = cap := rfl

@[simp] theorem slotArrayOfPrefix_count (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).count = xs.length := rfl

@[simp] theorem slotArrayOfPrefix_slots (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).slots =
      xs ++ List.replicate (cap - xs.length) none := rfl

theorem slotArrayOfPrefix_slots_length (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).slots.length = cap := by
  simp [slotArrayOfPrefix, Nat.add_sub_of_le hlen]

theorem slotArrayOfPrefix_take_count (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).slots.take xs.length = xs := by
  simp [slotArrayOfPrefix, List.take_append_of_le_length (Nat.le_refl xs.length),
    List.take_of_length_le (Nat.le_refl xs.length)]

private theorem filterMap_id_replicate_none (α : Type) (n : Nat) :
    (List.replicate n (none : Option α)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, ih]

theorem slotArrayOfPrefix_activeIds (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).activeIds = xs.filterMap id := by
  simp [SlotArray.activeIds, slotArrayOfPrefix, List.filterMap_append,
    filterMap_id_replicate_none]

theorem slotArrayOfPrefix_wf (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).WF := by
  refine ⟨?_, hlen, ?_⟩
  · exact slotArrayOfPrefix_slots_length α cap xs hlen
  · intro i hci hic
    change xs.length ≤ i at hci
    change i < cap at hic
    change (xs ++ List.replicate (cap - xs.length) none)[i]? = some none
    have hnot : ¬ i < xs.length := by omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt hnot)]
    rw [List.getElem?_replicate]
    have hj : i - xs.length < cap - xs.length := by omega
    simp [hj]

/-- The slot array after a generic `push?` under a non-full prefix is the
prefix array of the appended element. -/
theorem slotArrayOfPrefix_push? (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) (v : α)
    (hlt : xs.length < cap) :
    (slotArrayOfPrefix α cap xs hlen).push? v =
      some (slotArrayOfPrefix α cap (xs ++ [some v])
        (by simp; omega)) := by
  unfold SlotArray.push?
  simp only [slotArrayOfPrefix_count, slotArrayOfPrefix_capacity,
    slotArrayOfPrefix_slots_length]
  rw [if_pos ⟨hlt, hlt⟩]
  congr 1
  -- compare the two slot arrays by their slots list
  have hset : ((slotArrayOfPrefix α cap xs hlen).slots.set xs.length (some v)) =
      (slotArrayOfPrefix α cap (xs ++ [some v]) (by simp; omega)).slots := by
    rw [slotArrayOfPrefix_slots, slotArrayOfPrefix_slots]
    simp only [List.length_append, List.length_singleton]
    change ((xs ++ List.replicate (cap - xs.length) none).set xs.length (some v)) =
      xs ++ [some v] ++ List.replicate (cap - (xs.length + 1)) none
    rw [List.set_append_right xs.length (some v) (Nat.le_refl _), Nat.sub_self]
    obtain ⟨m, hm⟩ : ∃ m, cap - xs.length = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hm, List.replicate_succ, List.set_cons_zero]
    rw [List.append_assoc]
    congr 1
    have hm' : cap - (xs.length + 1) = m := by omega
    rw [hm']
    rfl
  -- after set equality the structures agree
  rw [SlotArray.mk.injEq]
  refine ⟨rfl, hset, ?_⟩
  simp

/-- A well-formed slot array's active ids are exactly the active entries of
its count-sized prefix. -/
theorem SlotArray_activeIds_eq_prefix_filterMap {α : Type} {a : SlotArray α}
    (hwf : a.WF) :
    a.activeIds = (a.slots.take a.count).filterMap id := by
  rcases hwf with ⟨hlen, hcnt, hsuf⟩
  have hdrop : a.slots.drop a.count =
      List.replicate (a.capacity - a.count) none := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_replicate]
    by_cases hj : j < a.capacity - a.count
    · rw [if_pos hj]
      have hlt : a.count + j < a.slots.length := by omega
      rw [List.getElem?_drop]
      have hs := hsuf (a.count + j) (by omega) (by omega)
      simpa using hs
    · rw [if_neg hj]
      apply List.getElem?_eq_none
      rw [List.length_drop]
      omega
  have hsplit := List.take_append_drop a.count a.slots
  calc
    a.activeIds = a.slots.filterMap id := rfl
    _ = (a.slots.take a.count ++ a.slots.drop a.count).filterMap id := by
        rw [hsplit]
    _ = (a.slots.take a.count).filterMap id ++
          (a.slots.drop a.count).filterMap id := List.filterMap_append
    _ = (a.slots.take a.count).filterMap id := by
        rw [hdrop, filterMap_id_replicate_none, List.append_nil]

theorem SlotArray_activeIds_length_le_count {α : Type} {a : SlotArray α}
    (hwf : a.WF) : a.activeIds.length ≤ a.count := by
  rw [SlotArray_activeIds_eq_prefix_filterMap hwf]
  have h1 : ((a.slots.take a.count).filterMap id).length ≤
      (a.slots.take a.count).length :=
    List.length_filterMap_le id (a.slots.take a.count)
  have h2 : (a.slots.take a.count).length ≤ a.count := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  exact Nat.le_trans h1 h2

theorem SlotArray_clearPrefix_eq_empty {α : Type} (a : SlotArray α) :
    a.clearPrefix = SlotArray.empty a.capacity := rfl

theorem slotArrayOfPrefix_clearPrefix (α : Type) (cap : Nat)
    (xs : List (Option α)) (hlen : xs.length ≤ cap) :
    (slotArrayOfPrefix α cap xs hlen).clearPrefix = SlotArray.empty cap := rfl

/-- Clearing a whole prefix of a slot list yields the cleared prefix followed
by the untouched suffix. -/
theorem clearRange_zero_eq_replicate_drop {α : Type} (slots : List (Option α))
    (k : Nat) (hk : k ≤ slots.length) :
    Zjson.Theory.ZigSubset.clearRange slots 0 k =
      List.replicate k none ++ slots.drop k := by
  apply List.ext_getElem?
  intro i
  by_cases hik : i < k
  · have hislots : i < slots.length := by omega
    rw [clearRange_getElem?_inside slots 0 k i hislots (by omega) (by omega)]
    rw [List.getElem?_append_left (by simpa using hik), List.getElem?_replicate]
    simp [hik]
  · by_cases hislots : i < slots.length
    · have hout : 0 + k ≤ i := by omega
      rw [clearRange_getElem?_outside slots 0 k i (Or.inr hout)]
      rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
      simp only [List.length_replicate]
      rw [List.getElem?_drop]
      congr 1
      omega
    · have hnone : slots[i]? = none := List.getElem?_eq_none (by omega)
      have hnoneR : (List.replicate k none ++ slots.drop k)[i]? = none := by
        rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
        simp only [List.length_replicate]
        rw [List.getElem?_drop]
        apply List.getElem?_eq_none
        omega
      rw [clearRange_getElem?_outside slots 0 k i (Or.inr (by omega)), hnone, hnoneR]

private theorem take_replicate_drop_length {α : Type} (slots : List (Option α))
    (start len : Nat) :
    (slots.take start ++
      (List.replicate (min len (slots.length - start)) none ++
        slots.drop (start + len))).length = slots.length := by
  rw [List.length_append, List.length_append, List.length_take,
    List.length_replicate, List.length_drop]
  by_cases hs : start ≤ slots.length
  · rw [Nat.min_eq_left hs]
    by_cases hlenL : start + len ≤ slots.length
    · have hmin : min len (slots.length - start) = len :=
        Nat.min_eq_left (by omega)
      rw [hmin]
      omega
    · have hmin : min len (slots.length - start) = slots.length - start :=
        Nat.min_eq_right (by omega)
      rw [hmin]
      have hzero : slots.length - (start + len) = 0 :=
        Nat.sub_eq_zero_of_le (by omega)
      rw [hzero]
      omega
  · have hnot : slots.length ≤ start := by omega
    have hmin1 : min start slots.length = slots.length :=
      Nat.min_eq_right hnot
    rw [hmin1]
    have hsub0 : slots.length - start = 0 := Nat.sub_eq_zero_of_le hnot
    rw [hsub0]
    have hmin2 : min len 0 = 0 := Nat.min_zero len
    rw [hmin2]
    have hdrop0 : slots.length - (start + len) = 0 :=
      Nat.sub_eq_zero_of_le (by omega)
    rw [hdrop0]
    omega

/-- Clearing an arbitrary window splits the slot list into its untouched
prefix, the cleared window, and the untouched suffix. -/
theorem clearRange_eq_take_replicate_drop {α : Type} (slots : List (Option α))
    (start len : Nat) :
    Zjson.Theory.ZigSubset.clearRange slots start len =
      slots.take start ++
        List.replicate (min len (slots.length - start)) none ++
        slots.drop (start + len) := by
  rw [List.append_assoc]
  apply List.ext_getElem?
  intro i
  by_cases hin : start ≤ i ∧ i < start + len
  · by_cases hislots : i < slots.length
    · rw [clearRange_getElem?_inside slots start len i hislots hin.1 hin.2]
      have htakeLen : (slots.take start).length = start := by
        rw [List.length_take]
        exact Nat.min_eq_left (by omega)
      have hge : ¬ i < (slots.take start).length := by
        rw [htakeLen]; omega
      rw [List.getElem?_append_right (Nat.le_of_not_gt hge), htakeLen]
      have hmidlt : i - start < min len (slots.length - start) :=
        Nat.lt_min.mpr ⟨by omega, by omega⟩
      rw [List.getElem?_append_left (by
        rw [List.length_replicate]; exact hmidlt)]
      rw [List.getElem?_replicate]
      simp [hmidlt]
    · have hlenL : (Zjson.Theory.ZigSubset.clearRange slots start len).length =
          slots.length :=
        Zjson.Theory.ZigSubset.clearRange_length slots start len
      have hnoneL : (Zjson.Theory.ZigSubset.clearRange slots start len)[i]? =
          none :=
        List.getElem?_eq_none (by omega)
      have hlenR : (slots.take start ++
          (List.replicate (min len (slots.length - start)) none ++
            slots.drop (start + len))).length = slots.length :=
        take_replicate_drop_length slots start len
      have hnoneR : (slots.take start ++
          (List.replicate (min len (slots.length - start)) none ++
            slots.drop (start + len)))[i]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnoneL, hnoneR]
  · by_cases hislots : i < slots.length
    · have hout : i < start ∨ start + len ≤ i := by omega
      rw [clearRange_getElem?_outside slots start len i hout]
      by_cases hltStart : i < start
      · have htakeLen : i < (slots.take start).length := by
          rw [List.length_take]
          exact Nat.lt_min.mpr ⟨hltStart, hislots⟩
        rw [List.getElem?_append_left htakeLen,
          List.getElem?_take_of_lt hltStart, List.getElem?_eq_getElem hislots]
      · have htakeLen : (slots.take start).length = start := by
          rw [List.length_take]
          exact Nat.min_eq_left (by omega)
        have hge : ¬ i < (slots.take start).length := by
          rw [htakeLen]; omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt hge), htakeLen]
        have hm : min len (slots.length - start) = len := by
          rw [Nat.min_eq_left]
          omega
        have hmidOut : ¬ (i - start < min len (slots.length - start)) := by
          omega
        rw [List.getElem?_append_right (by
          simp only [List.length_replicate]
          exact Nat.le_of_not_gt hmidOut), List.getElem?_drop]
        simp only [List.length_replicate]
        congr 1
        omega
    · have hlenL : (Zjson.Theory.ZigSubset.clearRange slots start len).length =
          slots.length :=
        Zjson.Theory.ZigSubset.clearRange_length slots start len
      have hnoneL : (Zjson.Theory.ZigSubset.clearRange slots start len)[i]? =
          none :=
        List.getElem?_eq_none (by omega)
      have hlenR : (slots.take start ++
          (List.replicate (min len (slots.length - start)) none ++
            slots.drop (start + len))).length = slots.length :=
        take_replicate_drop_length slots start len
      have hnoneR : (slots.take start ++
          (List.replicate (min len (slots.length - start)) none ++
            slots.drop (start + len)))[i]? = none :=
        List.getElem?_eq_none (by omega)
      exact hnoneL.trans hnoneR.symm

/-! ## Tiny slot/code array encodings -/

/-- The local `items` slot array of a tiny builder state. -/
def tinyItemsArray (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) : SlotArray ObjId :=
  slotArrayOfPrefix ObjId tinyItemCapacity st.items h

/-- The local `codes` code-point buffer viewed as a slot array. -/
def tinyCodesArray (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) : SlotArray Nat :=
  slotArrayOfPrefix Nat tinyCodeCapacity (st.codes.map some)
    (by simpa using h)

@[simp] theorem tinyItemsArray_capacity (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsArray st h).capacity = tinyItemCapacity := rfl

@[simp] theorem tinyItemsArray_count (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsArray st h).count = st.items.length := rfl

@[simp] theorem tinyItemsArray_slots (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsArray st h).slots =
      st.items ++ List.replicate (tinyItemCapacity - st.items.length) none := rfl

theorem tinyItemsArray_wf (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsArray st h).WF :=
  slotArrayOfPrefix_wf ObjId tinyItemCapacity st.items h

theorem tinyItemsArray_activeIds (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsArray st h).activeIds = slotIds st.items := by
  rw [tinyItemsArray, slotArrayOfPrefix_activeIds]
  rfl

@[simp] theorem tinyCodesArray_capacity (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesArray st h).capacity = tinyCodeCapacity := rfl

@[simp] theorem tinyCodesArray_count (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesArray st h).count = st.codes.length := by
  simp [tinyCodesArray, slotArrayOfPrefix]

@[simp] theorem tinyCodesArray_slots (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesArray st h).slots =
      st.codes.map some ++
        List.replicate (tinyCodeCapacity - st.codes.length) none := by
  simp [tinyCodesArray, slotArrayOfPrefix]

theorem tinyCodesArray_wf (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesArray st h).WF :=
  slotArrayOfPrefix_wf Nat tinyCodeCapacity (st.codes.map some) (by simpa using h)

theorem tinyCodesArray_activeIds (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesArray st h).activeIds = st.codes := by
  rw [tinyCodesArray, slotArrayOfPrefix_activeIds]
  simp

/-! ## Item/code state operations -/

/-- The source item push operation: append a new active item slot. -/
def tinyItemPush (st : TinyBuilderState) (k : ObjId) : TinyBuilderState :=
  { st with items := slotPush st.items k }

/-- The source item clear operation: clear the local item slots. -/
def tinyItemsClear (st : TinyBuilderState) : TinyBuilderState :=
  { st with items := [] }

/-- The source code-buffer push operation. -/
def tinyCodePush (st : TinyBuilderState) (c : Nat) : TinyBuilderState :=
  { st with codes := st.codes ++ [c] }

/-- The source code-buffer clear operation. -/
def tinyCodesClear (st : TinyBuilderState) : TinyBuilderState :=
  { st with codes := [] }

theorem tinyItemPush_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) {k : ObjId}
    (hcap : st.items.length + 1 ≤ tinyItemCapacity)
    (hmore : (slotIds st.items).occurs k + 1 ≤ st.inv.owned.occurs k)
    (herrK : k ∉ st.inv.errRefs) :
    TinyInvariant S m0 (tinyItemPush st k) := by
  refine hinv.itemsFrame (items' := slotPush st.items k) ?_ ?_ ?_
  · rw [slotPush_length]
    exact hcap
  · intro x
    rw [slotPush_ids, occurs_append_local, occurs_singleton_local]
    by_cases hxk : x = k
    · rw [if_pos hxk.symm]
      simpa [hxk] using hmore
    · have hkx : ¬ k = x := fun h => hxk h.symm
      rw [if_neg hkx]
      simpa using hinv.slotBound x
  · intro o ho
    rw [slotPush_ids, List.mem_append] at ho
    rcases ho with ho | ho
    · exact hinv.slotErr o ho
    · have hok : o = k := by simpa [List.mem_singleton] using ho
      subst o
      exact herrK

theorem tinyItemsClear_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    TinyInvariant S m0 (tinyItemsClear st) := by
  refine hinv.itemsFrame (items' := []) ?_ ?_ ?_
  · simp [tinyItemCapacity]
  · intro x
    change ([] : List ObjId).occurs x ≤ st.inv.owned.occurs x
    have hz : ([] : List ObjId).occurs x = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · intro o ho
    simp [slotIds] at ho

theorem tinyCodePush_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) (c : Nat)
    (hcap : st.codes.length + 1 ≤ tinyCodeCapacity) :
    TinyInvariant S m0 (tinyCodePush st c) := by
  refine hinv.codesFrame (codes' := st.codes ++ [c]) ?_
  simp [hcap]

theorem tinyCodesClear_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    TinyInvariant S m0 (tinyCodesClear st) := by
  refine hinv.codesFrame (codes' := []) ?_
  simp [tinyCodeCapacity]

theorem tinyItemsArray_push? (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) (k : ObjId)
    (hlt : st.items.length < tinyItemCapacity) :
    (tinyItemsArray st h).push? k =
      some (tinyItemsArray (tinyItemPush st k)
        (by rw [tinyItemPush]; simp [slotPush_length]; omega)) := by
  unfold tinyItemsArray tinyItemPush
  exact slotArrayOfPrefix_push? ObjId tinyItemCapacity st.items h k hlt

/-! ## Saved frames and state restore -/

/-- Rebuild a slot array from a saved frame, given the frame's slot-list
length equals the target capacity. -/
def slotArrayOfFrame {α : Type} (cap : Nat) (f : SlotFrame α)
    (h : f.slots.length = cap) : SlotArray α :=
  { capacity := cap, slots := f.slots, count := f.count }

@[simp] theorem slotArrayOfFrame_capacity {α : Type} (cap : Nat)
    (f : SlotFrame α) (h : f.slots.length = cap) :
    (slotArrayOfFrame cap f h).capacity = cap := rfl

@[simp] theorem slotArrayOfFrame_count {α : Type} (cap : Nat)
    (f : SlotFrame α) (h : f.slots.length = cap) :
    (slotArrayOfFrame cap f h).count = f.count := rfl

@[simp] theorem slotArrayOfFrame_slots {α : Type} (cap : Nat)
    (f : SlotFrame α) (h : f.slots.length = cap) :
    (slotArrayOfFrame cap f h).slots = f.slots := rfl

theorem slotArrayOfFrame_save {α : Type} (a : SlotArray α)
    (h : a.save.slots.length = a.capacity) :
    slotArrayOfFrame a.capacity a.save h = a := by
  cases a
  rfl

theorem slotArrayOfFrame_wf {α : Type} {cap : Nat} {f : SlotFrame α}
    (h : f.slots.length = cap) (hcount : f.count ≤ cap)
    (hsuf : ∀ i, f.count ≤ i → i < cap → f.slots[i]? = some none) :
    (slotArrayOfFrame cap f h).WF := by
  exact ⟨h, hcount, hsuf⟩

theorem slotArrayOfFrame_eq_restore {α : Type} (a : SlotArray α)
    (f : SlotFrame α) (h : f.slots.length = a.capacity) :
    slotArrayOfFrame a.capacity f h = a.restore f h := rfl

/-- Saved frame of the tiny builder's `items` array. -/
def tinyItemsSlotFrame (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) : SlotFrame ObjId :=
  (tinyItemsArray st h).save

/-- Saved frame of the tiny builder's `codes` array. -/
def tinyCodesSlotFrame (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) : SlotFrame Nat :=
  (tinyCodesArray st h).save

theorem tinyItemsSlotFrame_slots (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsSlotFrame st h).slots =
      st.items ++ List.replicate (tinyItemCapacity - st.items.length) none := rfl

theorem tinyItemsSlotFrame_slots_length (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsSlotFrame st h).slots.length = tinyItemCapacity := by
  rw [tinyItemsSlotFrame_slots, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le h

theorem tinyItemsSlotFrame_count (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsSlotFrame st h).count = st.items.length := rfl

theorem tinyCodesSlotFrame_slots (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesSlotFrame st h).slots =
      st.codes.map some ++
        List.replicate (tinyCodeCapacity - st.codes.length) none := by
  simp [tinyCodesSlotFrame, SlotArray.save, tinyCodesArray_slots]

theorem tinyCodesSlotFrame_slots_length (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesSlotFrame st h).slots.length = tinyCodeCapacity := by
  rw [tinyCodesSlotFrame_slots, List.length_append, List.length_map,
    List.length_replicate]
  exact Nat.add_sub_of_le h

theorem tinyCodesSlotFrame_count (st : TinyBuilderState)
    (h : st.codes.length ≤ tinyCodeCapacity) :
    (tinyCodesSlotFrame st h).count = st.codes.length := by
  simp [tinyCodesSlotFrame, SlotArray.save, tinyCodesArray_count]

/-- Restore a builder state's local slot and code prefixes from saved frames. -/
def tinyStateRestore (st : TinyBuilderState)
    (fi : SlotFrame ObjId) (fc : SlotFrame Nat)
    (hi : fi.slots.length = tinyItemCapacity)
    (hc : fc.slots.length = tinyCodeCapacity) : TinyBuilderState :=
  let ai : SlotArray ObjId := slotArrayOfFrame tinyItemCapacity fi hi
  let ac : SlotArray Nat := slotArrayOfFrame tinyCodeCapacity fc hc
  { st with
    items := ai.slots.take ai.count
    codes := (ac.slots.take ac.count).filterMap id }

theorem tinyStateRestore_save (st : TinyBuilderState)
    (hItems : st.items.length ≤ tinyItemCapacity)
    (hCodes : st.codes.length ≤ tinyCodeCapacity) :
    tinyStateRestore st (tinyItemsSlotFrame st hItems)
      (tinyCodesSlotFrame st hCodes)
      (tinyItemsSlotFrame_slots_length st hItems)
      (tinyCodesSlotFrame_slots_length st hCodes) = st := by
  cases st with
  | mk doc cur inv mem items codes =>
    simp [tinyStateRestore, slotArrayOfFrame, tinyItemsSlotFrame,
      tinyCodesSlotFrame, tinyItemsArray, tinyCodesArray, SlotArray.save,
      slotArrayOfPrefix, List.take_append_of_le_length,
      List.take_of_length_le, List.filterMap_append,
      filterMap_id_replicate_none]

/-- Restoring from frames preserves the builder invariant whenever the restored
arrays are well-formed, the restored item prefix obeys the ownership bound, and
no restored item id is held by the active exception. -/
theorem tinyStateRestore_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    {fi : SlotFrame ObjId} {fc : SlotFrame Nat}
    {hi : fi.slots.length = tinyItemCapacity}
    {hc : fc.slots.length = tinyCodeCapacity}
    (hfiWF : (slotArrayOfFrame tinyItemCapacity fi hi).WF)
    (hfcWF : (slotArrayOfFrame tinyCodeCapacity fc hc).WF)
    (hbound : ∀ x,
      (slotIds ((slotArrayOfFrame tinyItemCapacity fi hi).slots.take
        (slotArrayOfFrame tinyItemCapacity fi hi).count)).occurs x ≤
        st.inv.owned.occurs x)
    (herr : ∀ o ∈ slotIds ((slotArrayOfFrame tinyItemCapacity fi hi).slots.take
        (slotArrayOfFrame tinyItemCapacity fi hi).count),
      o ∉ st.inv.errRefs) :
    TinyInvariant S m0 (tinyStateRestore st fi fc hi hc) := by
  let ai := slotArrayOfFrame tinyItemCapacity fi hi
  let ac := slotArrayOfFrame tinyCodeCapacity fc hc
  have hcapItems : (ai.slots.take ai.count).length ≤ tinyItemCapacity := by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) hfiWF.2.1
  have hcapCodes : ((ac.slots.take ac.count).filterMap id).length ≤
      tinyCodeCapacity := by
    have h1 := List.length_filterMap_le id (ac.slots.take ac.count)
    have h2 : (ac.slots.take ac.count).length ≤ ac.count := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have h3 : ac.count ≤ tinyCodeCapacity := hfcWF.2.1
    omega
  have h1 := hinv.itemsFrame (items' := ai.slots.take ai.count)
    hcapItems (by simpa [ai] using hbound) (by simpa [ai] using herr)
  have h2 := h1.codesFrame (codes' := (ac.slots.take ac.count).filterMap id) hcapCodes
  simpa [tinyStateRestore, ai, ac] using h2

/-! ## The `errdefer` release loop and ownership frame -/

/-- The ownership frame of the tiny builder's active item slots. -/
def tinyItemsOwnershipFrame (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) : OwnershipFrame :=
  { inv := st.inv, slots := tinyItemsArray st h }

theorem tinyItemsOwnershipFrame_valid {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    (tinyItemsOwnershipFrame st hinv.itemsCap).Valid S := by
  refine ⟨hinv.multiSafe, tinyItemsArray_wf st hinv.itemsCap, ?_⟩
  intro o
  rw [tinyItemsOwnershipFrame, OwnershipFrame.slots, tinyItemsArray_activeIds]
  exact hinv.slotBound o

theorem tinyItemsOwnershipFrame_activeSlots (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsOwnershipFrame st h).activeSlots =
      st.items ++ List.replicate (tinyItemCapacity - st.items.length) none := rfl

theorem tinyItemsOwnershipFrame_activeIds (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsOwnershipFrame st h).slots.activeIds = slotIds st.items :=
  tinyItemsArray_activeIds st h

theorem tinyItemsOwnershipFrame_clearActive_wf (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsOwnershipFrame st h).clearActive.slots.WF :=
  SlotArray.clearPrefix_wf (tinyItemsArray st h)

theorem tinyItemsOwnershipFrame_clearActive_activeIds (st : TinyBuilderState)
    (h : st.items.length ≤ tinyItemCapacity) :
    (tinyItemsOwnershipFrame st h).clearActive.slots.activeIds = [] :=
  SlotArray.clearPrefix_activeIds (tinyItemsArray st h)

/-- The state after the tiny builder's `errdefer` loop: release all active item
slots and clear the item frame. -/
def tinyErrdeferState (st : TinyBuilderState) : TinyBuilderState :=
  { st with inv := releaseOneAll st.inv (slotIds st.items), items := [] }

theorem tinyErrdeferState_inv (st : TinyBuilderState) :
    (tinyErrdeferState st).inv = releaseOneAll st.inv (slotIds st.items) := rfl

theorem tinyErrdeferState_items (st : TinyBuilderState) :
    (tinyErrdeferState st).items = [] := rfl

theorem tinyErrdeferState_mem (st : TinyBuilderState) :
    (tinyErrdeferState st).mem = st.mem := rfl

theorem tinyErrdeferState_doc (st : TinyBuilderState) :
    (tinyErrdeferState st).doc = st.doc := rfl

theorem tinyErrdeferState_cur (st : TinyBuilderState) :
    (tinyErrdeferState st).cur = st.cur := rfl

theorem tinyErrdeferState_codes (st : TinyBuilderState) :
    (tinyErrdeferState st).codes = st.codes := rfl

/-- The source `errdefer` action as an unwind entry: on any state it releases
the active item slots and clears the item frame, always succeeding. -/
def tinyErrdeferEntry : UnwindEntry TinyBuilderState SemFault :=
  { kind := .err
    action := { run := fun st => .ok (tinyErrdeferState st) } }

theorem tinyErrdeferEntry_kind : tinyErrdeferEntry.kind = .err := rfl

theorem tinyErrdeferEntry_run (st : TinyBuilderState) :
    tinyErrdeferEntry.action.run st = .ok (tinyErrdeferState st) := rfl

theorem tinyErrdefer_selected_false (rest : UnwindStack TinyBuilderState SemFault) :
    UnwindStack.selected false (tinyErrdeferEntry :: rest) =
      UnwindStack.selected false rest :=
  UnwindStack.selected_false_cons_err tinyErrdeferEntry rest rfl

theorem tinyErrdefer_selected_true (rest : UnwindStack TinyBuilderState SemFault) :
    UnwindStack.selected true (tinyErrdeferEntry :: rest) =
      tinyErrdeferEntry :: UnwindStack.selected true rest :=
  UnwindStack.selected_true_cons tinyErrdeferEntry rest

theorem tinyErrdefer_selected_singleton_false :
    UnwindStack.selected false [tinyErrdeferEntry] = [] := by
  rw [tinyErrdefer_selected_false]
  rfl

theorem tinyErrdefer_selected_singleton_true :
    UnwindStack.selected true [tinyErrdeferEntry] = [tinyErrdeferEntry] := by
  rw [tinyErrdefer_selected_true]
  rfl

theorem tinyErrdefer_runUnwind_false (rest : UnwindStack TinyBuilderState SemFault)
    (st : TinyBuilderState) :
    UnwindStack.runUnwind (UnwindStack.selected false
      (tinyErrdeferEntry :: rest)) st =
      UnwindStack.runUnwind (UnwindStack.selected false rest) st := by
  rw [tinyErrdefer_selected_false]

theorem tinyErrdefer_runUnwind_true (rest : UnwindStack TinyBuilderState SemFault)
    (st : TinyBuilderState) :
    UnwindStack.runUnwind (UnwindStack.selected true
      (tinyErrdeferEntry :: rest)) st =
      UnwindStack.runUnwind (UnwindStack.selected true rest)
        (tinyErrdeferState st) := by
  rw [tinyErrdefer_selected_true]
  exact UnwindStack.runUnwind_cons_ok tinyErrdeferEntry _ st
    (tinyErrdeferState st) rfl

theorem tinyErrdefer_runUnwind_normal (st : TinyBuilderState) :
    UnwindStack.runUnwind
      (UnwindStack.selected false [tinyErrdeferEntry]) st = .ok st := by
  rw [tinyErrdefer_selected_singleton_false]
  rfl

theorem tinyErrdefer_runUnwind_error (st : TinyBuilderState) :
    UnwindStack.runUnwind
      (UnwindStack.selected true [tinyErrdeferEntry]) st =
      .ok (tinyErrdeferState st) := by
  rw [tinyErrdefer_selected_singleton_true]
  rfl

/-- The contract of the shipped item `errdefer` loop: the released invocation
is multiplicity-safe, loses exactly the active slot occurrences, conserves the
error slot, and restores the builder invariant with an empty item frame and a
cleared item array. -/
theorem tinyErrdefer_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    let st' := tinyErrdeferState st
    Invocation.MultiSafe S st'.inv ∧
      (∀ o, st'.inv.owned.occurs o =
        st.inv.owned.occurs o - (slotIds st.items).occurs o) ∧
      st'.inv.err = st.inv.err ∧
      TinyInvariant S m0 st' ∧
      st'.items = [] ∧
      st'.mem = st.mem ∧ st'.doc = st.doc ∧
      st'.cur = st.cur ∧ st'.codes = st.codes ∧
      (tinyItemsArray st hinv.itemsCap).clearPrefix.WF ∧
      (tinyItemsArray st hinv.itemsCap).clearPrefix.activeIds = [] := by
  let st' := tinyErrdeferState st
  have hrel := slotReleaseAll_contract hinv
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_⟩
  · exact SlotArray.clearPrefix_wf (tinyItemsArray st hinv.itemsCap)
  · exact SlotArray.clearPrefix_activeIds (tinyItemsArray st hinv.itemsCap)

/-- Frame-validity view of the item `errdefer` loop, as an `OwnershipFrame`
contract; the active slots and ids are exactly the item slots. -/
theorem tinyErrdefer_frame_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    let f := tinyItemsOwnershipFrame st hinv.itemsCap
    f.Valid S ∧ f.activeSlots =
      st.items ++ List.replicate (tinyItemCapacity - st.items.length) none ∧
      f.slots.activeIds = slotIds st.items ∧
      f.clearActive.slots.WF ∧ f.clearActive.slots.activeIds = [] := by
  let f := tinyItemsOwnershipFrame st hinv.itemsCap
  exact ⟨tinyItemsOwnershipFrame_valid hinv,
    tinyItemsOwnershipFrame_activeSlots st hinv.itemsCap,
    tinyItemsOwnershipFrame_activeIds st hinv.itemsCap,
    tinyItemsOwnershipFrame_clearActive_wf st hinv.itemsCap,
    tinyItemsOwnershipFrame_clearActive_activeIds st hinv.itemsCap⟩

/-- Trace-based `errdefer` contract: a supplied inline release trace over the
active item slot ids realizes the generic `releaseActive_contract`, including
the cleared active frame. -/
theorem tinyErrdefer_trace_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    {t : Invocation}
    (htrace : ReleaseTrace S st.inv (slotIds st.items) t) :
    let f := tinyItemsOwnershipFrame st hinv.itemsCap
    Invocation.MultiSafe S t ∧
      t = releaseOneAll st.inv (slotIds st.items) ∧
      (∀ o, t.owned.occurs o =
        st.inv.owned.occurs o - (slotIds st.items).occurs o) ∧
      t.err = st.inv.err ∧
      f.clearActive.slots.WF ∧
      f.clearActive.slots.activeIds = [] := by
  let f := tinyItemsOwnershipFrame st hinv.itemsCap
  have hact : f.slots.activeIds = slotIds st.items :=
    tinyItemsOwnershipFrame_activeIds st hinv.itemsCap
  have htrace' : ReleaseTrace S f.inv f.slots.activeIds t := by
    rw [hact]
    exact htrace
  have herr : ∀ o ∈ f.slots.activeIds, o ∉ f.inv.errRefs := by
    intro o ho
    rw [hact] at ho
    exact hinv.slotErr o ho
  have h := OwnershipFrame.releaseActive_contract
    (S := S) (f := f) (t := t) (tinyItemsOwnershipFrame_valid hinv) herr htrace'
  refine ⟨h.1, ?_, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have hrel := h.2.1
    rw [hact] at hrel
    exact hrel
  · intro o
    have hocc := h.2.2.1 o
    rw [hact] at hocc
    exact hocc

/-- Composing the trace-based `errdefer` with `Invocation.clearErr` clears the
active exception and leaves the cleared active frame. -/
theorem tinyErrdefer_trace_clearErr_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    {t : Invocation}
    (htrace : ReleaseTrace S st.inv (slotIds st.items) t) :
    let f := tinyItemsOwnershipFrame st hinv.itemsCap
    Invocation.MultiSafe S t.clearErr ∧
      t.clearErr.err = none ∧
      t.clearErr.errRefs = [] ∧
      (∀ o, t.clearErr.owned.occurs o =
        st.inv.owned.occurs o - (slotIds st.items).occurs o) ∧
      f.clearActive.slots.WF ∧
      f.clearActive.slots.activeIds = [] := by
  let f := tinyItemsOwnershipFrame st hinv.itemsCap
  have hact : f.slots.activeIds = slotIds st.items :=
    tinyItemsOwnershipFrame_activeIds st hinv.itemsCap
  have htrace' : ReleaseTrace S f.inv f.slots.activeIds t := by
    rw [hact]
    exact htrace
  have herr : ∀ o ∈ f.slots.activeIds, o ∉ f.inv.errRefs := by
    intro o ho
    rw [hact] at ho
    exact hinv.slotErr o ho
  have h := OwnershipFrame.releaseActive_clearErr_multiSafe
    (S := S) (f := f) (t := t) (tinyItemsOwnershipFrame_valid hinv) herr htrace'
  refine ⟨h.1, h.2.1, (by rfl), ?_, h.2.2.2.1, h.2.2.2.2⟩
  intro o
  have hocc := h.2.2.1 o
  rw [hact] at hocc
  exact hocc

/-- Without a trace, clearing the active exception after the invariant-based
`errdefer` release preserves the builder invariant and empties `err` and
`errRefs`. -/
theorem tinyErrdefer_clearErr_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    let st' := tinyErrdeferState st
    Invocation.MultiSafe S st'.inv.clearErr ∧
      st'.inv.clearErr.err = none ∧
      st'.inv.clearErr.errRefs = [] ∧
      TinyInvariant S m0 { st' with inv := st'.inv.clearErr } ∧
      (tinyItemsArray st hinv.itemsCap).clearPrefix.WF ∧
      (tinyItemsArray st hinv.itemsCap).clearPrefix.activeIds = [] := by
  let st' := tinyErrdeferState st
  obtain ⟨hms, hocc, herr, hinv', hitems, hmem, hdoc, hcur, hcodes, hwf, hids⟩ :=
    tinyErrdefer_contract hinv
  have hclearInv : TinyInvariant S m0 { st' with inv := st'.inv.clearErr } :=
    hinv'.clearErr
  exact ⟨Invocation.clearErr_multiSafe hms, rfl, rfl, hclearInv, hwf, hids⟩

/-! ## List finish composition -/

private def tinyItemsActiveSlots (st : TinyBuilderState) : SlotArray ObjId :=
  { capacity := st.items.length, slots := st.items, count := st.items.length }

private theorem tinyItemsActiveSlots_wf (st : TinyBuilderState) :
    (tinyItemsActiveSlots st).WF := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i hi hic
  simp [tinyItemsActiveSlots] at hi hic
  omega

private theorem tinyItemsActiveSlots_activeIds (st : TinyBuilderState) :
    (tinyItemsActiveSlots st).activeIds = slotIds st.items := rfl

private def tinyItemsActiveOwnershipFrame (st : TinyBuilderState) : OwnershipFrame :=
  { inv := st.inv, slots := tinyItemsActiveSlots st }

private theorem tinyItemsActiveOwnershipFrame_valid {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    (tinyItemsActiveOwnershipFrame st).Valid S := by
  refine ⟨hinv.multiSafe, tinyItemsActiveSlots_wf st, ?_⟩
  intro o
  rw [tinyItemsActiveOwnershipFrame, OwnershipFrame.slots,
    tinyItemsActiveSlots_activeIds]
  exact hinv.slotBound o

private theorem tinyItemsActiveOwnershipFrame_activeSlots (st : TinyBuilderState) :
    (tinyItemsActiveOwnershipFrame st).activeSlots = st.items := rfl

private theorem listNew_postErr_shape {E : Zjson.CPython.Env} {s : Invocation}
    {n : Nat} {r : ApiResult} {out : List Arg} {e : PyErr} {t : Invocation}
    (h : (listNew E).postErr s [.num n] r out e t) :
    r = .null ∧ out = [] ∧
      e = ⟨.memory, "PyList_New", none, none⟩ ∧
      t = s.raise ⟨.memory, "PyList_New", none, none⟩ := by
  unfold listNew at h
  simpa using h

/-- The list finish composition: `newListFromRefs` over the active item slots
preserves multiplicity safety; on success it returns a fresh list object with
the consumed slot children and empties the item frame while preserving the
builder invariant; on an allocation error the active item frame stays in place
and the following `errdefer` releases it, clears the frame, and preserves the
error slot. -/
theorem tinyListFinish_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} {E : Zjson.CPython.Env}
    {r : ApiResult} {t : Invocation}
    (hinv : TinyInvariant S m0 st)
    (hL : E.layout.sequence.Assumptions)
    (hden : newListFromRefsDenotes E st.inv st.items r t) :
    Invocation.MultiSafe S t ∧
      (((∃ out e, (listNew E).postErr st.inv [.num st.items.length] r out e t) ∧
        TinyInvariant S m0 { st with inv := t } ∧
        TinyInvariant S m0 (tinyErrdeferState { st with inv := t }) ∧
        (tinyErrdeferState { st with inv := t }).items = [] ∧
        (tinyErrdeferState { st with inv := t }).inv.err = t.err ∧
        (∀ o, (tinyErrdeferState { st with inv := t }).inv.owned.occurs o =
          t.owned.occurs o - (slotIds st.items).occurs o)) ∨
       (∃ out : List Arg, ∃ l : ObjId, ∃ c : HeapObject,
        r = .newRef l ∧ t.heap.lookup l = some c ∧
          c.obj = .list (listSlotChildren st.items) ∧
          l ∈ t.owned ∧
          (∀ x, t.owned.occurs x =
            st.inv.owned.occurs x - (listSlotChildren st.items).occurs x +
              (if x = l then 1 else 0)) ∧
          PyListSlotLayout E.layout.sequence t l
            (ListSlotImage.ofSlots st.items) ∧
          TinyInvariant S m0 { st with inv := t, items := [] })) := by
  have hcount : ∀ x, (listSlotChildren st.items).occurs x ≤
      st.inv.owned.occurs x := by
    intro x
    simpa [listSlotChildren, slotIds] using hinv.slotBound x
  let f := tinyItemsActiveOwnershipFrame st
  have hv : f.Valid S := tinyItemsActiveOwnershipFrame_valid hinv
  have hslots : st.items = f.activeSlots := rfl
  have hfin := OwnershipFrame.finishList_contract
    (S := S) (E := E) (f := f) (slots := st.items) (r := r) (t := t)
    hL hv hslots hcount hden
  refine ⟨hfin.1, ?_⟩
  rcases hfin.2.1 with herrBranch | hokBranch
  · -- allocation error: active items remain and errdefer releases them
    rcases herrBranch with ⟨out, e, hpostErr⟩
    have hshape := listNew_postErr_shape hpostErr
    have hraise : t = st.inv.raise ⟨.memory, "PyList_New", none, none⟩ := hshape.2.2.2
    have hownedT : t.owned = st.inv.owned := by rw [hraise]; rfl
    have herrT : ∀ o, o ∉ t.errRefs := by
      intro o
      rw [hraise]
      simp [Invocation.errRefs, Invocation.raise]
    have hinvState : TinyInvariant S m0 { st with inv := t } := by
      refine hinv.invFrame hfin.1 ?_ ?_
      · intro x
        rw [hownedT]
        exact hinv.slotBound x
      · intro o ho
        exact herrT o
    have hed := tinyErrdefer_contract hinvState
    obtain ⟨hms', hocc', herr', hInv', hitems', -, -, -, -, -, -⟩ := hed
    refine Or.inl ⟨⟨out, e, hpostErr⟩, hinvState, hInv', hitems', herr', hocc'⟩
  · -- success: consume the item frame and return the list object
    rcases hokBranch with ⟨out, l, c, hr, hlook, hobj, hlmem, hocc, hlay⟩
    have hres : TinyContainerResult S st.items st { st with inv := t } l := by
      refine ⟨hfin.1, ?_⟩
      intro x
      have hocc' := hocc x
      simpa [TinyContainerResult, listSlotChildren, slotIds, f,
        tinyItemsActiveOwnershipFrame] using hocc'
    have hinv' := hinv.containerConsume hres rfl rfl rfl rfl
    refine Or.inr ⟨out, l, c, hr, hlook, hobj, hlmem, ?_, hlay, hinv'⟩
    intro x
    have hocc' := hocc x
    simpa [f, tinyItemsActiveOwnershipFrame] using hocc'

/-! ## Dictionary finish composition and odd tail -/

private theorem pairIds_append_aux (a b : List (ObjId × ObjId)) :
    pairIds (a ++ b) = pairIds a ++ pairIds b := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp [pairIds, ih, List.append_assoc]

private theorem slotIds_livePairSlots (pairs : List (ObjId × ObjId)) :
    slotIds (livePairSlots pairs) = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change slotIds ([some k, some v] ++ livePairSlots rest) =
        k :: v :: pairIds rest
      rw [slotIds_append, ih]
      rfl

private theorem slotIds_clearedPairsSlots (pairs : List (ObjId × ObjId)) :
    slotIds (clearedPairsSlots pairs) = [] := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change slotIds ([none, none] ++ clearedPairsSlots rest) = []
      rw [slotIds_append, ih]
      rfl

private theorem slotIds_clearedSlots (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) :
    slotIds (clearedSlots pairs tail) = slotIds tail := by
  rw [clearedSlots, slotIds_append, slotIds_clearedPairsSlots, List.nil_append]

private theorem livePairSlots_length (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      have hflat : livePairSlots ((k, v) :: rest) =
          [some k, some v] ++ livePairSlots rest := rfl
      rw [hflat, List.length_append, ih]
      simp
      omega

private theorem clearedPairsSlots_length (pairs : List (ObjId × ObjId)) :
    (clearedPairsSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      have hflat : clearedPairsSlots ((k, v) :: rest) =
          [none, none] ++ clearedPairsSlots rest := rfl
      rw [hflat, List.length_append, ih]
      simp
      omega


/-- Error-slot references after a dict construction are either unchanged or
the construction raised a fresh error holding no object references. -/
private theorem newDictCreationPost_err {E : Zjson.CPython.Env}
    {s : Invocation} {pairs : List (ObjId × ObjId)} {d : ObjId}
    {t0 : Invocation} (hcre : NewDictCreationPost E s pairs d t0) :
    t0.err = s.err := by
  obtain ⟨hchoice, -, -, -⟩ := hcre
  rcases hchoice with ⟨_, out, hpost⟩ | ⟨_, out, hpost⟩
  · unfold dictNew at hpost
    dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    rcases halloc with ⟨o, hr, -, -, -, ht⟩
    rw [ht]
    rfl
  · unfold dictNewPresized at hpost
    dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    rcases halloc with ⟨o, hr, -, -, -, ht⟩
    rw [ht]
    rfl

private theorem DictLoopTrace.errRefs_eq_or_nil
    {E : Zjson.CPython.Env} {S : Singletons} {d : ObjId}
    {s0 sf : Invocation} {pairs : List (ObjId × ObjId)}
    {out : List (Option ObjId)}
    (htr : DictLoopTrace E S d s0 pairs sf out) :
    sf.errRefs = s0.errRefs ∨ sf.errRefs = [] := by
  induction htr with
  | nil s => exact Or.inl rfl
  | success s0 s1 s2 sf k v cached h rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      rcases ih with h | h
      · left
        rw [h]
        unfold Invocation.errRefs
        rw [hp.err_eq]
      · right; exact h
  | @hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      right
      unfold objectHash at hpostHash
      dsimp only at hpostHash
      obtain ⟨-, -, he, ht⟩ := hpostHash
      rw [ht]
      unfold Invocation.releaseOne Invocation.raise Invocation.errRefs
      simp [he]
  | @setFail s0 s1 k v rest h rK outK e hpostSet hp =>
      right
      unfold dictSetItemKnownHash at hpostSet
      dsimp only at hpostSet
      obtain ⟨-, -, he, ht⟩ := hpostSet
      rw [ht]
      unfold Invocation.releaseOne Invocation.raise Invocation.errRefs
      simp [he]

private theorem newDictFromRefsDenotes_errRefs_eq_or_nil
    {S : Singletons} {E : Zjson.CPython.Env} {s : Invocation}
    {slots : List (Option ObjId)} {r : ApiResult} {t : Invocation}
    {outSlots : List (Option ObjId)}
    (hden : newDictFromRefsDenotes S E s slots r t outSlots) :
    t.errRefs = s.errRefs ∨ t.errRefs = [] := by
  unfold newDictFromRefsDenotes at hden
  rcases hden with h1 | h2 | h3 | h4
  · rcases h1 with ⟨out, e, hz, hpostErr, houtSlots⟩
    right
    unfold dictNew at hpostErr
    dsimp only at hpostErr
    obtain ⟨-, -, he, ht⟩ := hpostErr
    rw [ht]
    unfold Invocation.raise Invocation.errRefs
    simp [he]
  · rcases h2 with ⟨out, e, hnz, hpostErr, houtSlots⟩
    right
    unfold dictNewPresized at hpostErr
    dsimp only at hpostErr
    obtain ⟨-, -, he, ht⟩ := hpostErr
    rw [ht]
    unfold Invocation.raise Invocation.errRefs
    simp [he]
  · rcases h3 with ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hr, ht, houtSlots⟩
    have ht0err := newDictCreationPost_err hcre
    have htr := DictLoopTrace.errRefs_eq_or_nil htrace
    rcases htr with htr | htr
    · left
      rw [ht, htr]
      simp [Invocation.errRefs, ht0err]
    · right
      rw [ht, htr]
  · rcases h4 with ⟨sp, pref, rest, k, v, d, t0, t', hsplit, hcre, hpairs,
      htrace, hr, ht, houtSlots⟩
    have ht0err := newDictCreationPost_err hcre
    have htr := DictLoopTrace.errRefs_eq_or_nil htrace
    rcases htr with htr | htr
    · left
      rw [ht, htr]
      simp [Invocation.errRefs, ht0err]
    · right
      rw [ht, htr]

private theorem clearedPairsSlots_eq_replicate (pairs : List (ObjId × ObjId)) :
    clearedPairsSlots pairs = List.replicate (2 * pairs.length) none := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      have hflat : clearedPairsSlots ((k, v) :: rest) =
          [none, none] ++ clearedPairsSlots rest := rfl
      rw [hflat, ih]
      simp only [List.length_cons]
      have h : 2 * (rest.length + 1) = (2 * rest.length + 1) + 1 := by omega
      rw [h, List.replicate_succ, List.replicate_succ]
      rfl

private theorem drop_length_append {α : Type} (a b : List α) :
    (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      simp [List.drop_succ_cons, ih]

/-- The dictionary success slot list is exactly a `clearRange` of the pair
window, leaving the odd tail untouched. -/
theorem clearedSlots_eq_clearRange (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) :
    clearedSlots pairs tail =
      Zjson.Theory.ZigSubset.clearRange (livePairSlots pairs ++ tail) 0
        (2 * pairs.length) := by
  have hlen : 2 * pairs.length ≤ (livePairSlots pairs ++ tail).length := by
    rw [List.length_append, livePairSlots_length]
    omega
  rw [clearRange_zero_eq_replicate_drop _ _ hlen]
  have hdrop : (livePairSlots pairs ++ tail).drop (2 * pairs.length) = tail := by
    have hlen' : (livePairSlots pairs).length = 2 * pairs.length :=
      livePairSlots_length pairs
    rw [← hlen', drop_length_append]
  rw [hdrop, clearedSlots, clearedPairsSlots_eq_replicate]

/-- The dict finish composition: `newDictFromRefs` preserves multiplicity
safety; creation failures and loop failures leave the item state with the
still-active slots (including any odd tail) invariant-preserving and then
releasable by `errdefer`; loop success clears the processed pair slots, leaves
the odd tail untouched, consumes exactly the pair occurrences, and yields the
builder invariant with the cleared slot list as the item frame. -/
theorem tinyObjectFinish_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} {E : Zjson.CPython.Env}
    {r : ApiResult} {t : Invocation}
    {outSlots : List (Option ObjId)}
    (hinv : TinyInvariant S m0 st)
    (hden : newDictFromRefsDenotes S E st.inv st.items r t outSlots) :
    Invocation.MultiSafe S t ∧
      (((∃ out e,
          st.items.length / 2 = 0 ∧
            (dictNew E).postErr st.inv [] r out e t ∧
            t.owned = st.inv.owned ∧ outSlots = st.items ∧
            TinyInvariant S m0 { st with inv := t, items := outSlots } ∧
            TinyInvariant S m0
              (tinyErrdeferState { st with inv := t, items := outSlots }) ∧
            (tinyErrdeferState { st with inv := t, items := outSlots }).items = []) ∨
        (∃ out e,
          st.items.length / 2 ≠ 0 ∧
            (dictNewPresized E).postErr st.inv
              [.num (Int.ofNat (st.items.length / 2))] r out e t ∧
            t.owned = st.inv.owned ∧ outSlots = st.items ∧
            TinyInvariant S m0 { st with inv := t, items := outSlots } ∧
            TinyInvariant S m0
              (tinyErrdeferState { st with inv := t, items := outSlots }) ∧
            (tinyErrdeferState { st with inv := t, items := outSlots }).items = [])) ∨
      ((∃ sp : DictSlotSplit st.items, ∃ d c es,
          r = .newRef d ∧ t.heap.lookup d = some c ∧ c.obj = .dict es ∧
          t.owned.occurs d = st.inv.owned.occurs d + 1 ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            st.inv.owned.occurs x - (pairIds sp.pairs).occurs x) ∧
          outSlots = clearedSlots sp.pairs sp.tail ∧
          TinyInvariant S m0 { st with inv := t, items := outSlots }) ∨
       (∃ sp : DictSlotSplit st.items, ∃ pref rest k v d,
          sp.pairs = pref ++ (k, v) :: rest ∧
          d ∉ st.inv.owned ∧ d ∉ t.owned ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            st.inv.owned.occurs x - (pairIds pref).occurs x) ∧
          k ∈ t.owned ∧ v ∈ t.owned ∧
          (∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned) ∧
          outSlots = clearedPairsSlots pref ++ [some k, some v] ++
            livePairSlots rest ++ sp.tail ∧
          r = .null ∧
          TinyInvariant S m0 { st with inv := t, items := outSlots } ∧
          TinyInvariant S m0
            (tinyErrdeferState { st with inv := t, items := outSlots }) ∧
          (tinyErrdeferState { st with inv := t, items := outSlots }).items = []))) := by
  let f := tinyItemsActiveOwnershipFrame st
  have hv : f.Valid S := tinyItemsActiveOwnershipFrame_valid hinv
  have hslots : st.items = f.activeSlots := rfl
  have hcount : ∀ x, (dictSlotIds st.items).occurs x ≤ st.inv.owned.occurs x := by
    intro x
    simpa [dictSlotIds, slotIds] using hinv.slotBound x
  have hfin := OwnershipFrame.finishDict_contract
    (S := S) (E := E) (f := f) (slots := st.items) (outSlots := outSlots)
    (r := r) (t := t) hv hslots hcount hden
  have herrT := newDictFromRefsDenotes_errRefs_eq_or_nil hden
  -- shared helpers for item-frame invariant construction
  have mkInv : ∀ {items : List (Option ObjId)},
      ∀ (hcap : items.length ≤ tinyItemCapacity),
      (∀ x, (slotIds items).occurs x ≤ t.owned.occurs x) →
      (∀ o ∈ slotIds items, o ∉ t.errRefs) →
      TinyInvariant S m0 { st with inv := t, items := items } := by
    intro items hcap hbound herr
    exact ⟨hfin.1, hinv.memWF, hinv.docCells, hinv.docReadable,
      hinv.bytesAgree, hinv.posLe, hcap, hinv.codesCap, hbound, herr⟩
  have herrFromSubset : ∀ {items : List (Option ObjId)},
      (∀ x, (slotIds items).occurs x ≤ (slotIds st.items).occurs x) →
      (∀ o ∈ slotIds items, o ∉ t.errRefs) := by
    intro items hsub o ho
    have hpos : 0 < (slotIds st.items).occurs o := by
      have hp := List.occurs_pos_of_mem ho
      exact Nat.lt_of_lt_of_le hp (hsub o)
    have hmem := mem_of_occurs_pos_local hpos
    rcases herrT with herrSame | herrNil
    · rw [herrSame]
      exact hinv.slotErr o hmem
    · rw [herrNil]
      simp
  refine ⟨hfin.1, ?_⟩
  rcases hfin.2.1 with hcreate | hrest
  · -- creation error branches
    rcases hcreate with ⟨out, e, hz, hpostErr, htowned, houtSlots⟩ |
        ⟨out, e, hnz, hpostErr, htowned, houtSlots⟩
    · have hinvItems : TinyInvariant S m0 { st with inv := t, items := outSlots } := by
        have hcap : outSlots.length ≤ tinyItemCapacity := by
          rw [houtSlots]; exact hinv.itemsCap
        have hbound : ∀ x, (slotIds outSlots).occurs x ≤ t.owned.occurs x := by
          intro x
          rw [houtSlots, htowned]
          exact hinv.slotBound x
        have herr : ∀ o ∈ slotIds outSlots, o ∉ t.errRefs := by
          intro o ho
          rw [houtSlots] at ho
          rcases herrT with hs | hnil
          · rw [hs]; exact hinv.slotErr o ho
          · rw [hnil]; simp
        exact mkInv hcap hbound herr
      have hed := tinyErrdefer_contract hinvItems
      obtain ⟨-, -, -, hInvE, hitemsE, -, -, -, -, -, -⟩ := hed
      refine Or.inl (Or.inl ⟨out, e, hz, hpostErr, htowned, houtSlots,
        hinvItems, hInvE, hitemsE⟩)
    · have hinvItems : TinyInvariant S m0 { st with inv := t, items := outSlots } := by
        have hcap : outSlots.length ≤ tinyItemCapacity := by
          rw [houtSlots]; exact hinv.itemsCap
        have hbound : ∀ x, (slotIds outSlots).occurs x ≤ t.owned.occurs x := by
          intro x
          rw [houtSlots, htowned]
          exact hinv.slotBound x
        have herr : ∀ o ∈ slotIds outSlots, o ∉ t.errRefs := by
          intro o ho
          rw [houtSlots] at ho
          rcases herrT with hs | hnil
          · rw [hs]; exact hinv.slotErr o ho
          · rw [hnil]; simp
        exact mkInv hcap hbound herr
      have hed := tinyErrdefer_contract hinvItems
      obtain ⟨-, -, -, hInvE, hitemsE, -, -, -, -, -, -⟩ := hed
      refine Or.inl (Or.inr ⟨out, e, hnz, hpostErr, htowned, houtSlots,
        hinvItems, hInvE, hitemsE⟩)
  · rcases hrest with hsuccess | hloopfail
    · -- loop success
      rcases hsuccess with ⟨sp, d, c, es, hr, hlook, hobj, hdocc, hdelta,
        houtSlots⟩
      have houtIds : slotIds outSlots = slotIds sp.tail := by
        rw [houtSlots, slotIds_clearedSlots]
      have hitemsIds : slotIds st.items =
          pairIds sp.pairs ++ slotIds sp.tail := by
        have := congrArg slotIds sp.split
        rw [slotIds_append, slotIds_livePairSlots] at this
        exact this
      have hdocc' : t.owned.occurs d = st.inv.owned.occurs d + 1 := by
        simpa [f, tinyItemsActiveOwnershipFrame] using hdocc
      have hdelta' : ∀ x, x ≠ d → t.owned.occurs x =
          st.inv.owned.occurs x - (pairIds sp.pairs).occurs x := by
        intro x hx
        simpa [f, tinyItemsActiveOwnershipFrame] using hdelta x hx
      have hcap : outSlots.length ≤ tinyItemCapacity := by
        have hlenEq : outSlots.length = st.items.length := by
          rw [houtSlots, clearedSlots, List.length_append,
            clearedPairsSlots_length]
          have hsplitLen := congrArg List.length sp.split
          rw [List.length_append, livePairSlots_length] at hsplitLen
          omega
        rw [hlenEq]
        exact hinv.itemsCap
      have hbound : ∀ x, (slotIds outSlots).occurs x ≤ t.owned.occurs x := by
        intro x
        rw [houtIds]
        have h0 := hinv.slotBound x
        rw [hitemsIds, occurs_append_local] at h0
        by_cases hxd : x = d
        · subst x
          rw [hdocc']
          omega
        · rw [hdelta' x hxd]
          omega
      have herr : ∀ o ∈ slotIds outSlots, o ∉ t.errRefs := by
        intro o ho
        exact herrFromSubset (items := outSlots) (fun x => by
          rw [houtIds, hitemsIds, occurs_append_local]; omega) o ho
      have hinvOut := mkInv hcap hbound herr
      refine Or.inr (Or.inl ⟨sp, d, c, es, hr, hlook, hobj, hdocc', hdelta',
        houtSlots, hinvOut⟩)
    · -- loop failure
      rcases hloopfail with ⟨sp, pref, rest, k, v, d, hsplitPrefix, hdNotOwn,
        hdNotTOwn, hdelta, hkOwn, hvOwn, hrestOwn, houtSlots, hr⟩
      have hitemsIds : slotIds st.items =
          pairIds sp.pairs ++ slotIds sp.tail := by
        have := congrArg slotIds sp.split
        rw [slotIds_append, slotIds_livePairSlots] at this
        exact this
      have houtIds : slotIds outSlots =
          pairIds ((k, v) :: rest) ++ slotIds sp.tail := by
        rw [houtSlots]
        have hassoc : clearedPairsSlots pref ++ [some k, some v] ++
            livePairSlots rest ++ sp.tail =
            clearedPairsSlots pref ++ ([some k, some v] ++
              (livePairSlots rest ++ sp.tail)) := by
          simp [List.append_assoc]
        rw [hassoc]
        rw [slotIds_append, slotIds_clearedPairsSlots, List.nil_append]
        rw [slotIds_append, slotIds_append, slotIds_livePairSlots]
        rfl
      have hsubOcc : ∀ x, (slotIds outSlots).occurs x ≤ (slotIds st.items).occurs x := by
        intro x
        rw [houtIds, hitemsIds, hsplitPrefix, pairIds_append_aux]
        have hR : pairIds pref ++ pairIds ((k, v) :: rest) ++ slotIds sp.tail =
            pairIds pref ++ (pairIds ((k, v) :: rest) ++ slotIds sp.tail) := by
          simp [List.append_assoc]
        rw [hR]
        have hle := occurs_append_local (pairIds pref)
          (pairIds ((k, v) :: rest) ++ slotIds sp.tail) x
        rw [hle]
        exact Nat.le_add_left _ _
      have hdelta' : ∀ x, x ≠ d → t.owned.occurs x =
          st.inv.owned.occurs x - (pairIds pref).occurs x := by
        intro x hx
        simpa [f, tinyItemsActiveOwnershipFrame] using hdelta x hx
      have hdNotOwn' : d ∉ st.inv.owned := by
        simpa [f, tinyItemsActiveOwnershipFrame] using hdNotOwn
      have hcap : outSlots.length ≤ tinyItemCapacity := by
        have hlenEq : outSlots.length = st.items.length := by
          rw [houtSlots]
          simp only [List.length_append, clearedPairsSlots_length,
            livePairSlots_length, List.length_cons, List.length_nil]
          have hsplitLen := congrArg List.length sp.split
          rw [List.length_append, livePairSlots_length] at hsplitLen
          have hpairLen : sp.pairs.length = pref.length + (1 + rest.length) := by
            rw [hsplitPrefix]
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          omega
        rw [hlenEq]
        exact hinv.itemsCap
      have hbound : ∀ x, (slotIds outSlots).occurs x ≤ t.owned.occurs x := by
        intro x
        by_cases hxd : x = d
        · subst x
          have hnotOwn : d ∉ st.inv.owned := by
            simpa [f, tinyItemsActiveOwnershipFrame] using hdNotOwn
          have hmemNot : d ∉ slotIds st.items := by
            intro hmem
            have hpos := List.occurs_pos_of_mem hmem
            have h0 := hinv.slotBound d
            have hzero : st.inv.owned.occurs d = 0 :=
              List.occurs_eq_zero_of_not_mem hnotOwn
            rw [hzero] at h0
            omega
          have hzeroOut : (slotIds outSlots).occurs d = 0 := by
            have hle := hsubOcc d
            have hzeroSt := List.occurs_eq_zero_of_not_mem hmemNot
            omega
          rw [hzeroOut]
          exact Nat.zero_le _
        · rw [hdelta' x hxd, houtIds]
          have h0 := hinv.slotBound x
          rw [hitemsIds, hsplitPrefix, pairIds_append_aux] at h0
          have h0' : (pairIds pref ++
              (pairIds ((k, v) :: rest) ++ slotIds sp.tail)).occurs x ≤
              st.inv.owned.occurs x := by
            simpa [List.append_assoc] using h0
          rw [occurs_append_local] at h0'
          omega
      have herr : ∀ o ∈ slotIds outSlots, o ∉ t.errRefs :=
        herrFromSubset (items := outSlots) hsubOcc
      have hinvOut := mkInv hcap hbound herr
      have hed := tinyErrdefer_contract hinvOut
      obtain ⟨-, -, -, hInvE, hitemsE, -, -, -, -, -, -⟩ := hed
      refine Or.inr (Or.inr ⟨sp, pref, rest, k, v, d, hsplitPrefix,
        hdNotOwn', hdNotTOwn, hdelta', hkOwn, hvOwn, hrestOwn, houtSlots, hr,
        hinvOut, hInvE, hitemsE⟩)

/-- The source `Tiny.object` success frame: after `newDictFromRefs` succeeds
the source resets `count = 0`, so the active item frame is empty. The cleared
slot list produced by `tinyObjectFinish_contract` can be replaced by the
empty list while preserving the builder invariant. -/
theorem tinyObjectFinish_success_emptyFrame {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} {t : Invocation}
    {outSlots : List (Option ObjId)}
    (h : TinyInvariant S m0 { st with inv := t, items := outSlots }) :
    TinyInvariant S m0 { st with inv := t, items := [] } := by
  refine h.itemsFrame (items' := []) ?_ ?_ ?_
  · change ([] : List (Option ObjId)).length ≤ tinyItemCapacity
    simp [tinyItemCapacity]
  · intro x
    change ([] : List ObjId).occurs x ≤ _
    have hz : ([] : List ObjId).occurs x = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · intro o ho
    simp [slotIds] at ho

/-! ## Concrete odd-tail witness -/

@[reducible] def tinyOddHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] },
          refcnt := 1, immortal := false }) ]

@[reducible] def tinyOddInv : Invocation :=
  { heap := tinyOddHeap, owned := [6], borrowed := [], err := none }

private theorem tinyOddInv_multiSafe :
    Invocation.MultiSafe sampleSingletons tinyOddInv :=
  (by decide : Invocation.Safe sampleSingletons tinyOddInv).toMultiSafe

@[reducible] def tinyOddState : TinyBuilderState :=
  { doc := { prov := ⟨0, 0⟩, offset := 0, width := 1, isConst := true,
             borrowed := false }
    cur := { bytes := fun _ => 0, n := 0, i := 0 }
    inv := tinyOddInv
    mem := Mem.empty
    items := clearedSlots [(4, 5)] [some 6]
    codes := [] }

private theorem tinyOddState_slotIds :
    slotIds tinyOddState.items = [6] := by
  decide

private theorem tinyOddState_invariant :
    TinyInvariant sampleSingletons Mem.empty tinyOddState := by
  refine ⟨tinyOddInv_multiSafe, Mem.empty_WF, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp [tinyOddState, TinyCursor] at hk
  · intro k hk
    simp [tinyOddState, TinyCursor] at hk
  · simp [tinyOddState]
  · decide
  · decide
  · intro x
    rw [tinyOddState_slotIds]
    change ([6] : List ObjId).occurs x ≤ ([6] : List ObjId).occurs x
    exact Nat.le_refl _
  · intro o ho
    rw [tinyOddState_slotIds] at ho
    have ho6 : o = 6 := by simpa using ho
    subst ho6
    simp [tinyOddState, tinyOddInv, Invocation.errRefs]

theorem witness_tiny_odd_tail_errdefer :
    clearedSlots [(4, 5)] [some 6] = [none, none, some 6] ∧
      (clearedSlots [(4, 5)] [some 6]).getD 2 none = some 6 ∧
      slotIds (clearedSlots [(4, 5)] [some 6]) = [6] ∧
      (∃ sp : DictSlotSplit [some 4, some 5, some 6],
        sp.pairs = [(4, 5)] ∧ sp.tail = [some 6] ∧
        clearedSlots sp.pairs sp.tail = [none, none, some 6]) ∧
      TinyInvariant sampleSingletons Mem.empty tinyOddState ∧
      (tinyErrdeferState tinyOddState).items = [] ∧
      (tinyErrdeferState tinyOddState).inv.owned = [] ∧
      (tinyErrdeferState tinyOddState).inv.err = none := by
  have hcleared : clearedSlots [(4, 5)] [some 6] = [none, none, some 6] := by
    decide
  refine ⟨hcleared, by rw [hcleared]; rfl, by rw [hcleared]; decide,
    ⟨⟨[(4, 5)], [some 6], by decide, by decide⟩, rfl, rfl, hcleared⟩,
    tinyOddState_invariant, rfl, ?_, rfl⟩
  change (releaseOneAll tinyOddInv (slotIds tinyOddState.items)).owned = []
  decide

/-! ## Exact source pins -/

structure TinySourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  text : String
  deriving Repr

/-- Exact source text of the array `errdefer` release loop
(`python/src/zigolean_tiny_ext.zig:148-153`). -/
def tinyErrdeferArraySourceText : String :=
  "        errdefer {\n" ++
  "            var k: usize = 0;\n" ++
  "            while (k < count) : (k += 1) {\n" ++
  "                if (items[k]) |o| dom.release(o);\n" ++
  "            }\n" ++
  "        }"

/-- Exact source text of the object `errdefer` release loop
(`python/src/zigolean_tiny_ext.zig:182-187`). -/
def tinyErrdeferObjectSourceText : String :=
  "        errdefer {\n" ++
  "            var k: usize = 0;\n" ++
  "            while (k < count) : (k += 1) {\n" ++
  "                if (items[k]) |o| dom.release(o);\n" ++
  "            }\n" ++
  "        }"

def tinyErrdeferArrayPin : TinySourcePin :=
  { symbol := "Tiny.array.errdefer"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 148
    endLine := 153
    text := tinyErrdeferArraySourceText }

def tinyErrdeferObjectPin : TinySourcePin :=
  { symbol := "Tiny.object.errdefer"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 182
    endLine := 187
    text := tinyErrdeferObjectSourceText }

def tinyArrayHeaderPin : TinySourcePin :=
  { symbol := "Tiny.array"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 139
    endLine := 139
    text := "    fn array(self: *Tiny) TinyError!*PyObject {" }

def tinyArrayEndPin : TinySourcePin :=
  { symbol := "Tiny.array.end"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 171
    endLine := 171
    text := "    }" }

def tinyObjectHeaderPin : TinySourcePin :=
  { symbol := "Tiny.object"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 173
    endLine := 173
    text := "    fn object(self: *Tiny) TinyError!*PyObject {" }

def tinyObjectEndPin : TinySourcePin :=
  { symbol := "Tiny.object.end"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 214
    endLine := 214
    text := "    }" }

def tinySlotsSourcePins : List TinySourcePin :=
  [tinyErrdeferArrayPin, tinyErrdeferObjectPin, tinyArrayHeaderPin,
    tinyArrayEndPin, tinyObjectHeaderPin, tinyObjectEndPin]

/-- Pinned source line count for `python/src/zigolean_tiny_ext.zig`. -/
def tinySourceLineCount : Nat := 545

theorem tinySourcePins_ranges_exist :
    ∀ p ∈ tinySlotsSourcePins,
      1 ≤ p.startLine ∧ p.startLine ≤ p.endLine ∧
        p.endLine ≤ tinySourceLineCount := by
  intro p hp
  simp [tinySlotsSourcePins, tinyErrdeferArrayPin, tinyErrdeferObjectPin,
    tinyArrayHeaderPin, tinyArrayEndPin, tinyObjectHeaderPin,
    tinyObjectEndPin, tinySourceLineCount] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def tinyJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyJoinLines xs

private def tinySliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (tinyJoinLines seg) else none

#eval do
  let needle ← IO.FS.readFile "python/src/zigolean_tiny_ext.zig"
  let lines := needle.splitOn "\n"
  if lines.length < tinySourceLineCount then
    throw (IO.userError
      s!"tiny source line count shrank: {lines.length} < {tinySourceLineCount}")
  for pin in tinySlotsSourcePins do
    let src ← IO.FS.readFile pin.path
    match tinySliceText? src pin.startLine pin.endLine with
    | none =>
        throw (IO.userError
          s!"tiny slot source pin range missing: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
    | some actual =>
        if actual != pin.text then
          throw (IO.userError
            s!"tiny slot source pin text mismatch: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})\n--- expected ---\n{pin.text}\n--- actual ---\n{actual}")
  IO.println s!"tiny slot source pins: {tinySlotsSourcePins.length} rows; line count {lines.length}; array/object errdefer loops match exactly; tiny_bound=64 tiny_items=34"

theorem tinySlots_capacity_ties :
    tinyBoundBytes = 64 ∧ tinyItemCapacity = 34 :=
  ⟨tinyBoundBytes_eq, tinyItemCapacity_eq⟩

#print axioms slotArrayOfPrefix_wf
#print axioms slotArrayOfPrefix_activeIds
#print axioms slotArrayOfPrefix_push?
#print axioms SlotArray_activeIds_eq_prefix_filterMap
#print axioms SlotArray_activeIds_length_le_count
#print axioms clearRange_zero_eq_replicate_drop
#print axioms clearRange_eq_take_replicate_drop
#print axioms tinyItemsArray_wf
#print axioms tinyItemsArray_activeIds
#print axioms tinyCodesArray_wf
#print axioms tinyCodesArray_activeIds
#print axioms tinyItemPush_invariant
#print axioms tinyItemsClear_invariant
#print axioms tinyCodePush_invariant
#print axioms tinyCodesClear_invariant
#print axioms tinyStateRestore_save
#print axioms tinyStateRestore_invariant
#print axioms tinyErrdefer_contract
#print axioms tinyErrdefer_frame_contract
#print axioms tinyErrdefer_trace_contract
#print axioms tinyErrdefer_trace_clearErr_contract
#print axioms tinyErrdefer_clearErr_contract
#print axioms tinyListFinish_contract
#print axioms tinyObjectFinish_contract
#print axioms tinyObjectFinish_success_emptyFrame
#print axioms clearedSlots_eq_clearRange
#print axioms witness_tiny_odd_tail_errdefer
#print axioms tinySourcePins_ranges_exist
#print axioms tinySlots_capacity_ties

end Zjson.MemoryBridge
