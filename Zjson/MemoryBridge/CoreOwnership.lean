/-
Multiplicity-safe ownership frames over the CPython invocation model.

A release trace records one inline-release step per listed object: the object is
owned, is not held by the active error slot, names a live heap cell, and carries
a matching refcount word.  Replaying such a trace removes one owned occurrence
per step and preserves `Invocation.MultiSafe`, the error slot, and the
`releaseOneAll` result.

An ownership frame pairs an invocation with a fixed-capacity slot array of
object ids.  Its validity requires multiplicity safety, a well-formed slot
array, and that every active slot occurrence is backed by an owned occurrence.
The frame contracts wrap the existing slot release, list construction, dict
construction, inline trailing release, and error-clear laws without redefining
their semantics.
-/
import Zjson.Theory.ZigSubset.Core.Slots
import Zjson.Theory.ZigSubset.Core.Unwind
import Zjson.MemoryBridge.ReleaseInline
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset

/-! ## Release traces -/

/-- A step-by-step inline-release trace over the object ids in a slot list. -/
inductive ReleaseTrace (S : Singletons) : Invocation → List ObjId → Invocation → Prop
  | nil (s : Invocation) : ReleaseTrace S s [] s
  | cons {s t : Invocation} {o : ObjId} {c : HeapObject} {w : RefcountWord}
      {rest : List ObjId} :
      o ∈ s.owned → o ∉ s.errRefs → s.heap.lookup o = some c →
      ReleaseWordMatches w c →
      ReleaseTrace S (s.releaseOne o) rest t →
      ReleaseTrace S s (o :: rest) t

private theorem owned_occurs_releaseOne_aux (s : Invocation) (a x : ObjId)
    (ha : a ∈ s.owned) :
    (s.releaseOne a).owned.occurs x =
      s.owned.occurs x - (if a = x then 1 else 0) := by
  change (s.owned.removeFirstOwned a).occurs x = _
  by_cases h : a = x
  · subst h
    rw [ite_eq_left rfl]
    exact List.occurs_removeFirstOwned ha
  · have hx : x ≠ a := fun hh => h hh.symm
    rw [ite_eq_right h, List.occurs_removeFirstOwned_of_ne (o := a) (x := x) hx]
    simp

theorem ReleaseTrace.multiSafe
    {S : Singletons} {s t : Invocation} {ids : List ObjId}
    (hs : Invocation.MultiSafe S s)
    (ht : ReleaseTrace S s ids t) :
    Invocation.MultiSafe S t ∧
      t = releaseOneAll s ids ∧
      (∀ o, t.owned.occurs o = s.owned.occurs o - ids.occurs o) ∧
      t.err = s.err := by
  revert hs
  induction ht with
  | nil s =>
      intro hs
      exact ⟨hs, rfl, by intro o; simp [List.occurs], rfl⟩
  | @cons s0 t o c w rest hown herr hl hword htail ih =>
      intro hs
      have hrel := release_inline_contract (S := S) (s := s0) (o := o)
        (c := c) (w := w) hs hown herr hl hword
      have hrec := ih hrel.1
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [hrec.2.1]
        rfl
      · intro x
        rw [hrec.2.2.1 x, owned_occurs_releaseOne_aux s0 o x hown,
          List.occurs_cons]
        exact Nat.sub_sub _ _ _
      · simpa [Invocation.releaseOne] using hrec.2.2.2

/-- The CPython allocation post condition composes with the safe invocation
discipline and lifts to multiplicity safety. -/
theorem Invocation.multiSafe_of_allocPost_safe
    {S : Singletons} {s t : Invocation} {k : PyObject} {r : ApiResult}
    (hsafe : Invocation.Safe S s) (hpost : AllocPost s k r t)
    (hobj : k.wellFormed) (hch : k.children = []) (hde : k.dictEntries = [])
    (hne : k ≠ .none) (htrue : k ≠ .bool true) (hfalse : k ≠ .bool false) :
    Invocation.MultiSafe S t :=
  (allocPost_safe hsafe hpost hobj hch hde hne htrue hfalse).toMultiSafe

theorem Invocation.clearErr_multiSafe
    {S : Singletons} {s : Invocation} (hs : Invocation.MultiSafe S s) :
    Invocation.MultiSafe S s.clearErr := by
  rcases hs with ⟨hheap, -, hown, hbor, hbound⟩
  refine ⟨hheap, ?_, hown, hbor, hbound⟩
  simp [Invocation.clearErr, Invocation.exceptionRefsLive]

/-! ## Ownership frames -/

structure OwnershipFrame where
  inv : Invocation
  slots : SlotArray ObjId

namespace OwnershipFrame

def Valid (S : Singletons) (f : OwnershipFrame) : Prop :=
  Invocation.MultiSafe S f.inv ∧ f.slots.WF ∧
    ∀ o, f.slots.activeIds.occurs o ≤ f.inv.owned.occurs o

def activeSlots (f : OwnershipFrame) : List (Option ObjId) :=
  f.slots.slots

def clearActive (f : OwnershipFrame) : OwnershipFrame :=
  { f with slots := f.slots.clearPrefix }

theorem releaseActive_contract
    {S : Singletons} {f : OwnershipFrame} {t : Invocation}
    (hv : f.Valid S)
    (herr : ∀ o ∈ f.slots.activeIds, o ∉ f.inv.errRefs)
    (htrace : ReleaseTrace S f.inv f.slots.activeIds t) :
    Invocation.MultiSafe S t ∧
      t = releaseOneAll f.inv f.slots.activeIds ∧
      (∀ o, t.owned.occurs o =
        f.inv.owned.occurs o - f.slots.activeIds.occurs o) ∧
      t.err = f.inv.err ∧
      f.clearActive.slots.WF ∧
      f.clearActive.slots.activeIds = [] := by
  have hcount : ∀ o, f.slots.activeIds.occurs o ≤ f.inv.owned.occurs o :=
    hv.2.2
  have htr := ReleaseTrace.multiSafe hv.1 htrace
  have hrel := releaseOneAll_multiSafe (S := S) (s := f.inv)
    (ids := f.slots.activeIds) hv.1 hcount herr
  refine ⟨?_, htr.2.1, ?_, ?_, ?_, ?_⟩
  · rw [htr.2.1]
    exact hrel.1
  · intro o
    rw [htr.2.1]
    exact hrel.2.1 o
  · rw [htr.2.1]
    exact hrel.2.2
  · exact SlotArray.clearPrefix_wf f.slots
  · exact SlotArray.clearPrefix_activeIds f.slots

theorem finishList_contract
    {S : Singletons} {E : Zjson.CPython.Env} {f : OwnershipFrame}
    {slots : List (Option ObjId)} {r : ApiResult} {t : Invocation}
    (hL : E.layout.sequence.Assumptions)
    (hv : f.Valid S)
    (hslots : slots = f.activeSlots)
    (hcount : ∀ x, (listSlotChildren slots).occurs x ≤ f.inv.owned.occurs x)
    (hden : newListFromRefsDenotes E f.inv slots r t) :
    Invocation.MultiSafe S t ∧
      ((∃ out e, (listNew E).postErr f.inv [.num slots.length] r out e t) ∨
       ∃ out : List Arg, ∃ l c,
         r = .newRef l ∧ t.heap.lookup l = some c ∧
           c.obj = .list (listSlotChildren slots) ∧
           l ∈ t.owned ∧
           (∀ x, t.owned.occurs x =
             f.inv.owned.occurs x - (listSlotChildren slots).occurs x +
               (if x = l then 1 else 0)) ∧
           PyListSlotLayout E.layout.sequence t l
             (ListSlotImage.ofSlots slots)) ∧
      f.clearActive.slots.WF := by
  have h := newListFromRefs_contract (S := S) (E := E)
    (s := f.inv) (t := t) (slots := slots) (r := r) hL hv.1 hcount hden
  exact ⟨h.1, h.2, SlotArray.clearPrefix_wf f.slots⟩

theorem finishDict_contract
    {S : Singletons} {E : Zjson.CPython.Env} {f : OwnershipFrame}
    {slots outSlots : List (Option ObjId)} {r : ApiResult} {t : Invocation}
    (hv : f.Valid S)
    (hslots : slots = f.activeSlots)
    (hcount : ∀ x, (dictSlotIds slots).occurs x ≤ f.inv.owned.occurs x)
    (hden : newDictFromRefsDenotes S E f.inv slots r t outSlots) :
    Invocation.MultiSafe S t ∧
      (((∃ out e, slots.length / 2 = 0 ∧
          (dictNew E).postErr f.inv [] r out e t ∧
          t.owned = f.inv.owned ∧ outSlots = slots) ∨
        (∃ out e, slots.length / 2 ≠ 0 ∧
          (dictNewPresized E).postErr f.inv
            [.num (Int.ofNat (slots.length / 2))] r out e t ∧
          t.owned = f.inv.owned ∧ outSlots = slots)) ∨
       (∃ sp : DictSlotSplit slots, ∃ d c es,
          r = .newRef d ∧ t.heap.lookup d = some c ∧ c.obj = .dict es ∧
          t.owned.occurs d = f.inv.owned.occurs d + 1 ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            f.inv.owned.occurs x - (pairIds sp.pairs).occurs x) ∧
          outSlots = clearedSlots sp.pairs sp.tail) ∨
       (∃ sp : DictSlotSplit slots, ∃ pref rest k v d,
          sp.pairs = pref ++ (k, v) :: rest ∧
          d ∉ f.inv.owned ∧ d ∉ t.owned ∧
          (∀ x, x ≠ d → t.owned.occurs x =
            f.inv.owned.occurs x - (pairIds pref).occurs x) ∧
          k ∈ t.owned ∧ v ∈ t.owned ∧
          (∀ p ∈ rest, p.1 ∈ t.owned ∧ p.2 ∈ t.owned) ∧
          outSlots = clearedPairsSlots pref ++ [some k, some v] ++
            livePairSlots rest ++ sp.tail ∧
          r = .null)) ∧
      f.clearActive.slots.WF := by
  have h := newDictFromRefs_contract (S := S) (E := E)
    (s := f.inv) (t := t) (slots := slots) (outSlots := outSlots)
    (r := r) hv.1 hcount hden
  exact ⟨h.1, h.2, SlotArray.clearPrefix_wf f.slots⟩

theorem clearActive_valid
    {S : Singletons} {f : OwnershipFrame} (hv : f.Valid S) :
    f.clearActive.Valid S := by
  refine ⟨hv.1, SlotArray.clearPrefix_wf f.slots, ?_⟩
  intro o
  have hzero : f.clearActive.slots.activeIds.occurs o = 0 := by
    simp [OwnershipFrame.clearActive, SlotArray.clearPrefix_activeIds, List.occurs]
  rw [hzero]
  exact Nat.zero_le _

theorem releaseActive_clearErr_multiSafe
    {S : Singletons} {f : OwnershipFrame} {t : Invocation}
    (hv : f.Valid S)
    (herr : ∀ o ∈ f.slots.activeIds, o ∉ f.inv.errRefs)
    (htrace : ReleaseTrace S f.inv f.slots.activeIds t) :
    Invocation.MultiSafe S t.clearErr ∧
      t.clearErr.err = none ∧
      (∀ o, t.clearErr.owned.occurs o =
        f.inv.owned.occurs o - f.slots.activeIds.occurs o) ∧
      f.clearActive.slots.WF ∧
      f.clearActive.slots.activeIds = [] := by
  have h := releaseActive_contract hv herr htrace
  refine ⟨Zjson.MemoryBridge.Invocation.clearErr_multiSafe h.1, rfl, ?_,
    h.2.2.2.2.1, h.2.2.2.2.2⟩
  intro o
  simpa [Invocation.clearErr] using h.2.2.1 o

end OwnershipFrame

theorem trailingRelease_multiSafe
    {S : Singletons} {s : Invocation} {o : ObjId} {c : HeapObject}
    {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hown : o ∈ s.owned)
    (herr : o ∉ s.errRefs) (hl : s.heap.lookup o = some c)
    (hword : ReleaseWordMatches w c) :
    Invocation.MultiSafe S (s.releaseOne o) ∧
      (s.releaseOne o).owned.occurs o = s.owned.occurs o - 1 ∧
      (c.immortal = true → (s.releaseOne o).heap.lookup o = some c) ∧
      (c.immortal = false ∧ 0 < c.refcnt →
        (c.refcnt = 1 → (s.releaseOne o).heap.lookup o = none) ∧
        (1 < c.refcnt →
          (s.releaseOne o).heap.lookup o =
            some { c with refcnt := c.refcnt - 1 })) :=
  release_inline_contract hs hown herr hl hword

#print axioms ReleaseTrace.multiSafe
#print axioms OwnershipFrame.releaseActive_contract
#print axioms OwnershipFrame.finishList_contract
#print axioms OwnershipFrame.finishDict_contract
#print axioms OwnershipFrame.clearActive_valid
#print axioms OwnershipFrame.releaseActive_clearErr_multiSafe
#print axioms Invocation.multiSafe_of_allocPost_safe
#print axioms Invocation.clearErr_multiSafe
#print axioms trailingRelease_multiSafe

end Zjson.MemoryBridge
