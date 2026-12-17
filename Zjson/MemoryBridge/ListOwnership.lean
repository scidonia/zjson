/-
Source-level list slot/ownership contracts for `newListFromRefs`.

The list slot image separates the optional `PyListObject.ob_item` slots
(including null holes) from the `.list` child projection.  `listInstall`
replaces a fresh empty list cell's children and consumes one owned occurrence
per non-null slot child without adding the list id itself; the fresh-list
denotation composes `listNew` with that install step.
-/
import Zjson.MemoryBridge.DictMultiplicity
import Zjson.CPython.Api
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.MemoryBridge

open Zjson.CPython

/-! ## I1 — `PyListSlotLayout` -/

/-- Optional-slot image of a list's item array; slots past `length` are absent. -/
structure ListSlotImage where
  length : Nat
  slot : Nat → Option ObjId

def ListSlotImage.slots (img : ListSlotImage) : List (Option ObjId) :=
  (List.range img.length).map img.slot

def ListSlotImage.children (img : ListSlotImage) : List ObjId :=
  img.slots.filterMap id

def ListSlotImage.ofSlots (slots : List (Option ObjId)) : ListSlotImage :=
  { length := slots.length, slot := fun j => slots.getD j none }

def PyListSlotLayout (L : PySequenceLayout) (s : Invocation) (l : ObjId)
    (img : ListSlotImage) : Prop :=
  L.Assumptions ∧
    ∃ c : HeapObject, s.heap.lookup l = some c ∧
      c.obj = .list img.children ∧
      (∀ j, img.length ≤ j → img.slot j = none)

/-! ## L1 — slot installation and `newListFromRefs` -/

def listSlotChildren (slots : List (Option ObjId)) : List ObjId :=
  slots.filterMap id

def removeSlots (owned ids : List ObjId) : List ObjId :=
  ids.foldl (fun acc x => List.removeFirstOwned acc x) owned

def listInstall (s : Invocation) (l : ObjId) (slots : List (Option ObjId)) :
    Invocation :=
  { s with
    heap := s.heap.modify l (fun c => { c with obj := .list (listSlotChildren slots) }),
    owned := removeSlots s.owned (listSlotChildren slots) }

private theorem slots_map_getD_range (slots : List (Option ObjId)) :
    (List.range slots.length).map (fun j => slots.getD j none) = slots := by
  induction slots with
  | nil => rfl
  | cons a t ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [show (fun j => (a :: t).getD j none) ∘ Nat.succ =
          fun j => t.getD j none by
        funext j
        simp [Function.comp, List.getD, List.getElem?_cons_succ]]
      have hhead : (a :: t).getD 0 none = a := by simp [List.getD]
      rw [hhead, ih]

private theorem ofSlots_slots (slots : List (Option ObjId)) :
    (ListSlotImage.ofSlots slots).slots = slots := by
  unfold ListSlotImage.ofSlots ListSlotImage.slots
  exact slots_map_getD_range slots

private theorem ofSlots_children (slots : List (Option ObjId)) :
    (ListSlotImage.ofSlots slots).children = listSlotChildren slots := by
  unfold ListSlotImage.children listSlotChildren
  rw [ofSlots_slots]

private theorem listOwnership_mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega

private theorem mem_removeSlots_subset {owned ids : List ObjId} {x : ObjId}
    (h : x ∈ removeSlots owned ids) : x ∈ owned := by
  induction ids generalizing owned with
  | nil => simpa [removeSlots] using h
  | cons a rest ih =>
      simp only [removeSlots, List.foldl_cons] at h
      exact List.mem_removeFirstOwned_subset (ih (owned := owned.removeFirstOwned a) h)

private theorem edgeCount_modify_list_set {h : Heap} {l : ObjId} {c : HeapObject}
    {children : List ObjId} (hl : h.lookup l = some c) (hc : c.obj = .list [])
    (x : ObjId) :
    (h.modify l (fun e => { e with obj := .list children })).edgeCount x =
      h.edgeCount x + children.occurs x := by
  have hmod := Heap.edgeCount_modify_of_lookup_add h l
    (fun e => { e with obj := .list children }) hl x
  have hold : (c.obj.children.filter (fun c => decide (c = x))).length = 0 := by
    rw [hc]; simp [PyObject.children]
  have hnew : ((({ c with obj := .list children } : HeapObject).obj.children.filter
      (fun c => decide (c = x))).length) = children.occurs x := by
    simp [PyObject.children, List.occurs]
  rw [hold, hnew] at hmod
  omega

private theorem allocPostMultiSafeAux {S : Singletons} {s t : Invocation} {k : PyObject}
    {r : ApiResult}
    (hs : Invocation.MultiSafe S s) (hpost : AllocPost s k r t)
    (hobj : k.wellFormed) (hch : k.children = []) (hde : k.dictEntries = [])
    (hne : k ≠ .none) (htrue : k ≠ .bool true) (hfalse : k ≠ .bool false) :
    Invocation.MultiSafe S t := by
  obtain ⟨o, hr, hfresh, hown, hborFresh, ht⟩ := hpost
  subst ht
  rcases hs with ⟨hheapWF, herrLive, hownLive, hborInv, hbound⟩
  have hheap : Heap.WellFormed S (s.alloc o k).heap :=
    alloc_wellFormed hheapWF hfresh hown hborFresh hobj hch hde hne htrue hfalse
  have hedge0 : s.heap.edgeCount o = 0 := by
    cases hzero : s.heap.edgeCount o with
    | zero => rfl
    | succ n =>
        exfalso
        have hpos : 0 < s.heap.edgeCount o := by omega
        have hlive := Heap.live_of_edgeCount_pos hheapWF hpos
        unfold Heap.live at hlive
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
        simp at hlive
  refine ⟨hheap, ?_, ?_, ?_, ?_⟩
  · unfold Invocation.exceptionRefsLive at herrLive ⊢
    rw [show (s.alloc o k).err = s.err from rfl]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at herrLive
        simp only at herrLive
        constructor
        · cases hv : e.value with
          | none => trivial
          | some x =>
              simp only [hv] at herrLive ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at herrLive
                simp at herrLive
              rw [Invocation.alloc_live_of_ne hxo]
              exact herrLive.1
        · cases ht' : e.traceback with
          | none => trivial
          | some x =>
              simp only [ht'] at herrLive ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at herrLive
                simp at herrLive
              rw [Invocation.alloc_live_of_ne hxo]
              exact herrLive.2
  · unfold Invocation.alloc
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Invocation.alloc_live_self hfresh
    · change (s.alloc o k).heap.live x = true
      rw [Invocation.alloc_live_of_ne (by intro h; rw [h] at hx; exact hown hx)]
      exact List.all_eq_true.mp hownLive x hx
  · refine ⟨hborInv.1, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro x hx
      have hxo : x ≠ o := by intro h; rw [h] at hx; exact hborFresh hx
      change (s.alloc o k).heap.live x = true
      rw [Invocation.alloc_live_of_ne hxo]
      exact List.all_eq_true.mp hborInv.2.1 x hx
    · unfold Invocation.alloc
      rw [List.all_eq_true]
      intro x hx
      rw [decide_eq_true_eq]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hborFresh
      · exact BorrowInvariant.not_mem_borrowed_of_mem_owned hborInv hx
  · rw [Invocation.alloc, List.all_append]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      rw [decide_eq_true_eq]
      have hpre := List.all_eq_true.mp hbound e he
      rw [decide_eq_true_eq] at hpre
      have hne' : e.1 ≠ o := by
        intro h
        exact hfresh (h ▸ List.mem_map_of_mem (f := fun c => c.1) he)
      have hmultF : ((o :: s.owned).filter (fun x => decide (x = e.1))).length =
          (s.owned.filter (fun x => decide (x = e.1))).length := by
        have hocc : (o :: s.owned).occurs e.1 = s.owned.occurs e.1 := by
          rw [List.occurs_cons]
          have hne2 : ¬ o = e.1 := fun h => hne' h.symm
          rw [if_neg hne2]
          simp
        simpa [List.occurs] using hocc
      have hrc : (s.alloc o k).referenceCountMulti e.1 = s.referenceCountMulti e.1 := by
        unfold Invocation.referenceCountMulti
        change (s.heap ++
              [(o, ({ obj := k, refcnt := 1, immortal := false } : HeapObject))]).edgeCount e.1 +
            Invocation.multiplicity (s.alloc o k) e.1 =
          s.heap.edgeCount e.1 + Invocation.multiplicity s e.1
        rw [Heap.edgeCount_append_of_children_nil hch e.1]
        have hm : Invocation.multiplicity (s.alloc o k) e.1 =
            Invocation.multiplicity s e.1 := by
          unfold Invocation.multiplicity Invocation.alloc
          exact hmultF
        rw [hm]
      change (s.alloc o k).referenceCountMulti e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true
      rw [hrc]
      exact hpre
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      rw [decide_eq_true_eq]
      left
      simp only [Invocation.referenceCountMulti, Invocation.alloc,
        Invocation.multiplicity]
      have hoccF : ((o :: s.owned).filter (fun x => decide (x = o))).length = 1 := by
        have hocc : (o :: s.owned).occurs o = 1 := by
          rw [List.occurs_cons, if_pos rfl]
          have hz : s.owned.occurs o = 0 := List.occurs_eq_zero_of_not_mem hown
          omega
        simpa [List.occurs] using hocc
      rw [Heap.edgeCount_append_of_children_nil hch, hedge0, hoccF]
      omega

theorem removeSlots_occurs {owned ids : List ObjId} {x : ObjId}
    (hcount : ∀ y, ids.occurs y ≤ owned.occurs y) :
    (removeSlots owned ids).occurs x = owned.occurs x - ids.occurs x := by
  induction ids generalizing owned x with
  | nil =>
      simp [removeSlots, List.occurs]
  | cons a rest ih =>
      have hmem : a ∈ owned := by
        apply listOwnership_mem_of_occurs_pos
        have hc := hcount a
        rw [List.occurs_cons, if_pos rfl] at hc
        omega
      have hcount1 : ∀ y, rest.occurs y ≤ (owned.removeFirstOwned a).occurs y := by
        intro y
        have hc := hcount y
        rw [List.occurs_cons] at hc
        by_cases hay : a = y
        · subst hay
          rw [List.occurs_removeFirstOwned hmem]
          simp at hc
          omega
        · rw [List.occurs_removeFirstOwned_of_ne (l := owned) (o := a) (x := y)
            (fun h => hay h.symm)]
          simp [hay] at hc
          omega
      have hih := ih (owned := owned.removeFirstOwned a) (x := x) hcount1
      have hfold : removeSlots owned (a :: rest) =
          removeSlots (owned.removeFirstOwned a) rest := by
        simp [removeSlots, List.foldl_cons]
      rw [hfold, hih, List.occurs_cons]
      by_cases hax : a = x
      · subst hax
        rw [if_pos rfl, List.occurs_removeFirstOwned hmem]
        have hc := hcount a
        rw [List.occurs_cons, if_pos rfl] at hc
        omega
      · rw [if_neg hax]
        rw [List.occurs_removeFirstOwned_of_ne (l := owned) (o := a) (x := x)
          (fun h => hax h.symm)]
        omega

theorem listInstall_multiSafe {S : Singletons} {s : Invocation} {l : ObjId}
    {slots : List (Option ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hl : s.heap.lookup l = some c) (hc : c.obj = .list [])
    (hlOwned : 0 < s.owned.occurs l)
    (hchildrenLive : ∀ x ∈ listSlotChildren slots, s.heap.live x = true)
    (hdisjoint : l ∉ listSlotChildren slots)
    (hcount : ∀ x, (listSlotChildren slots).occurs x ≤ s.owned.occurs x) :
    Invocation.MultiSafe S (listInstall s l slots) ∧
      (listInstall s l slots).owned.occurs l = s.owned.occurs l ∧
      ∀ x, x ≠ l →
        (listInstall s l slots).owned.occurs x =
          s.owned.occurs x - (listSlotChildren slots).occurs x := by
  let ch := listSlotChildren slots
  let f : HeapObject → HeapObject := fun e => { e with obj := .list ch }
  let h' := s.heap.modify l f
  let t := listInstall s l slots
  have ht_heap : t.heap = h' := rfl
  have ht_owned : t.owned = removeSlots s.owned ch := rfl
  have ht_borrowed : t.borrowed = s.borrowed := rfl
  have ht_err : t.err = s.err := rfl
  rcases hs with ⟨hheapWF, herrLive, hownLive, hborInv, hbound⟩
  have hmemc : (l, c) ∈ s.heap := Heap.mem_of_lookup hl
  have hfc : f c = { c with obj := .list ch } := rfl
  have hnoNone : l ≠ S.none := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hheapWF.singleton_none)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .none := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoTrue : l ≠ S.true := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hheapWF.singleton_true)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool true := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hnoFalse : l ≠ S.false := by
    intro hln
    obtain ⟨e, hle, hk, -⟩ :=
      Heap.singletonShape_some (hln.symm ▸ hheapWF.singleton_false)
    rw [hl] at hle
    have hce : c = e := Option.some.inj hle
    have hcobj : c.obj = .bool false := by rw [hce]; exact hk
    rw [hc] at hcobj
    exact absurd hcobj (by simp)
  have hwfB : (f c).obj.wellFormedB = true := by
    rw [hfc]; rfl
  have hpos : 0 < (f c).refcnt ∨ (f c).immortal = true := by
    have hp := List.all_eq_true.mp hheapWF.all_pos (l, c) hmemc
    rw [decide_eq_true_eq] at hp
    rw [hfc]; exact hp
  have hnone : (f c).obj = .none → l = S.none ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have htrue : (f c).obj = .bool true → l = S.true ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have hfalse : (f c).obj = .bool false → l = S.false ∧ (f c).immortal = true := by
    intro h; rw [hfc] at h; exact absurd h (by simp)
  have hchild : (f c).obj.children.all (fun x => h'.live x) = true := by
    rw [hfc, List.all_eq_true]
    intro x hx
    have hxch : x ∈ ch := by simpa [ch, PyObject.children] using hx
    show h'.live x = true
    rw [show h' = s.heap.modify l f from rfl, Heap.live_modify]
    exact hchildrenLive x hxch
  have hdict : (f c).obj.dictEntries.all
      (fun p => h'.live p.1 && h'.live p.2) = true := by
    rw [hfc]; rfl
  have hkeynodup : ((f c).obj.dictEntries.map Prod.fst).Nodup := by
    rw [hfc]; simp [PyObject.dictEntries]
  have hkeys : h'.keysDistinct (f c).obj.dictEntries = true := by
    rw [hfc]; rfl
  have hke : ∀ a b, (s.heap.modify l f).keyEqualB a b = s.heap.keyEqualB a b :=
    fun a b => Heap.keyEqualB_modify_list s.heap l f hl hc (by rw [hfc]) a b
  have hwf1 : Heap.WellFormed S h' :=
    Heap.WellFormed.modify_payload (hwf := hheapWF) hl hke hnoNone hnoTrue
      hnoFalse hwfB hpos hnone htrue hfalse hchild hdict hkeynodup hkeys
  have hliveEq : ∀ x, t.heap.live x = s.heap.live x := by
    intro x
    show h'.live x = s.heap.live x
    exact Heap.live_modify s.heap l f x
  have hexc : t.exceptionRefsLive := by
    unfold Invocation.exceptionRefsLive at herrLive ⊢
    rw [show t.err = s.err from rfl]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at herrLive
        simp only at herrLive ⊢
        constructor
        · cases hv : e.value with
          | none => trivial
          | some v =>
              simp only [hv] at herrLive ⊢
              rw [hliveEq v]
              exact herrLive.1
        · cases ht : e.traceback with
          | none => trivial
          | some tb =>
              simp only [ht] at herrLive ⊢
              rw [hliveEq tb]
              exact herrLive.2
  have hownLive' : t.owned.all (fun o => t.heap.live o) = true := by
    rw [List.all_eq_true]
    intro x hx
    have hx' : x ∈ removeSlots s.owned ch := by simpa [t, listInstall, ch] using hx
    have hxmem := mem_removeSlots_subset hx'
    rw [hliveEq x]
    exact List.all_eq_true.mp hownLive x hxmem
  have hbor' : BorrowInvariant t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show t.borrowed = s.borrowed from rfl]
      exact hborInv.borrowed_nodup
    · rw [show t.borrowed = s.borrowed from rfl]
      rw [List.all_eq_true]
      intro x hx
      rw [hliveEq x]
      exact List.all_eq_true.mp hborInv.borrowed_live x hx
    · rw [List.all_eq_true]
      intro x hx
      rw [decide_eq_true_eq]
      have hx' : x ∈ removeSlots s.owned ch := by simpa [t, listInstall, ch] using hx
      have hxmem := mem_removeSlots_subset hx'
      rw [show t.borrowed = s.borrowed from rfl]
      exact hborInv.not_mem_borrowed_of_mem_owned hxmem
  have hrc : ∀ x, t.referenceCountMulti x = s.referenceCountMulti x := by
    intro x
    unfold Invocation.referenceCountMulti
    have hmult_t : t.multiplicity x = (removeSlots s.owned ch).occurs x := by
      rw [Invocation.multiplicity_eq_occurs]
      congr 1
    have hmult_s : s.multiplicity x = s.owned.occurs x :=
      Invocation.multiplicity_eq_occurs s x
    have hedge_t : t.heap.edgeCount x = s.heap.edgeCount x + ch.occurs x := by
      show h'.edgeCount x = _
      exact edgeCount_modify_list_set hl hc x
    change t.heap.edgeCount x + t.multiplicity x =
      s.heap.edgeCount x + s.multiplicity x
    rw [hmult_t, hmult_s, hedge_t]
    have hrem := removeSlots_occurs (owned := s.owned) (ids := ch) (x := x) hcount
    rw [hrem]
    have hcx : ch.occurs x ≤ s.owned.occurs x := by simpa [ch] using hcount x
    omega
  have hbound' : t.heap.all
      (fun e => decide (t.referenceCountMulti e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true)) = true := by
    show h'.all _ = true
    rw [Heap.all_modify_of_nodup s.heap l f
      (fun c => decide (t.referenceCountMulti c.1 ≤ c.2.refcnt ∨
        c.2.immortal = true)) hheapWF.objects_nodup]
    rw [List.all_eq_true]
    intro e he
    have hpre := List.all_eq_true.mp hbound e he
    rw [decide_eq_true_eq] at hpre
    by_cases hel : e.1 = l
    · rw [if_pos hel, decide_eq_true_eq]
      rw [hrc e.1]
      rw [hel] at hpre ⊢
      simpa [f] using hpre
    · rw [if_neg hel, decide_eq_true_eq, hrc e.1]
      exact hpre
  refine ⟨⟨hwf1, hexc, hownLive', hbor', hbound'⟩, ?_, ?_⟩
  · -- occurrence of l unchanged because l is not a child
    have hrem := removeSlots_occurs (owned := s.owned) (ids := ch) (x := l) hcount
    have hz : ch.occurs l = 0 := List.occurs_eq_zero_of_not_mem hdisjoint
    show (removeSlots s.owned ch).occurs l = s.owned.occurs l
    rw [hrem, hz]
    omega
  · intro x hxl
    show (removeSlots s.owned ch).occurs x = s.owned.occurs x - ch.occurs x
    exact removeSlots_occurs (owned := s.owned) (ids := ch) (x := x) hcount

def newListFromRefsDenotes (E : Env) (s : Invocation)
    (slots : List (Option ObjId)) (r : ApiResult) (t : Invocation) : Prop :=
  (∃ out e, (listNew E).postErr s [.num slots.length] r out e t) ∨
  ∃ out l t0,
    (listNew E).postOk s [.num slots.length] (.newRef l) out t0 ∧
      (∃ c : HeapObject,
        t0.heap.lookup l = some c ∧ c.obj = .list [] ∧
        t0.owned = l :: s.owned ∧ l ∉ s.owned) ∧
      l ∉ listSlotChildren slots ∧
      t = listInstall t0 l slots ∧ r = .newRef l

theorem newListFromRefs_contract {S : Singletons} {E : Env}
    {s t : Invocation} {slots : List (Option ObjId)} {r : ApiResult}
    (hL : E.layout.sequence.Assumptions)
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ x, (listSlotChildren slots).occurs x ≤ s.owned.occurs x)
    (hden : newListFromRefsDenotes E s slots r t) :
    Invocation.MultiSafe S t ∧
      ((∃ out e, (listNew E).postErr s [.num slots.length] r out e t) ∨
       ∃ out : List Arg, ∃ l c,
         r = .newRef l ∧ t.heap.lookup l = some c ∧
           c.obj = .list (listSlotChildren slots) ∧
           l ∈ t.owned ∧
           (∀ x, t.owned.occurs x =
             s.owned.occurs x - (listSlotChildren slots).occurs x +
               (if x = l then 1 else 0)) ∧
           PyListSlotLayout E.layout.sequence t l
             (ListSlotImage.ofSlots slots)) := by
  rcases hden with ⟨out, e, herr⟩ | ⟨out, l, t0, hok, hcell0, hdisj, ht, hr⟩
  · -- allocation error branch
    have herr0 := herr
    unfold listNew at herr
    obtain ⟨hrnull, houtnil, he, htEq⟩ := herr
    have ht' : t = s.raise e := by rw [he]; exact htEq
    have hm : Invocation.MultiSafe S t := by
      rw [ht']
      rcases hs with ⟨hheap, herrL, hownL, hbor, hbound⟩
      refine ⟨hheap, ?_, hownL, hbor, hbound⟩
      unfold Invocation.exceptionRefsLive
      rw [he]
      simp [Invocation.raise]
    exact ⟨hm, Or.inl ⟨out, e, herr0⟩⟩
  · -- allocation success branch
    obtain ⟨c0, hl0, hc0, howned0, hnotin0⟩ := hcell0
    unfold listNew at hok
    obtain ⟨hpost, hout⟩ := hok
    have hpost0 : AllocPost s (.list []) (.newRef l) t0 := hpost
    obtain ⟨l', hr', hfresh, hownFresh, hborFresh, ht0Eq⟩ := hpost
    have hl' : l' = l := by
      have hinj := hr'
      injection hinj with h
      exact h.symm
    subst l'
    have hm0 : Invocation.MultiSafe S t0 :=
      allocPostMultiSafeAux (S := S) (s := s) (t := t0)
        (k := .list []) (r := .newRef l) hs hpost0
        (by decide) rfl rfl (by decide) (by decide) (by decide)
    let ch := listSlotChildren slots
    have hcount0 : ∀ x, ch.occurs x ≤ t0.owned.occurs x := by
      intro x
      rw [howned0, List.occurs_cons]
      by_cases hxl : l = x
      · subst hxl
        have hz : ch.occurs l = 0 := List.occurs_eq_zero_of_not_mem hdisj
        rw [if_pos rfl, hz]
        exact Nat.zero_le _
      · rw [if_neg hxl]
        simpa using hcount x
    have hchildrenLive0 : ∀ x ∈ ch, t0.heap.live x = true := by
      intro x hx
      have hchpos : 0 < ch.occurs x := List.occurs_pos_of_mem hx
      have hchpos' : 0 < (listSlotChildren slots).occurs x := by
        simpa [ch] using hchpos
      have hxocc : 0 < s.owned.occurs x :=
        Nat.lt_of_lt_of_le hchpos' (hcount x)
      have hxmem : x ∈ s.owned := listOwnership_mem_of_occurs_pos hxocc
      have hxl : x ≠ l := fun h => hnotin0 (h ▸ hxmem)
      have hlives : s.heap.live x = true :=
        List.all_eq_true.mp hs.2.2.1 x hxmem
      rw [ht0Eq]
      rw [Invocation.alloc_live_of_ne hxl]
      exact hlives
    have hlOwned0 : 0 < t0.owned.occurs l := by
      rw [howned0, List.occurs_cons, if_pos rfl]
      have hz : s.owned.occurs l = 0 := List.occurs_eq_zero_of_not_mem hnotin0
      omega
    have hinst := listInstall_multiSafe (S := S) (s := t0) (l := l)
      (slots := slots) (c := c0) hm0 hl0 hc0 hlOwned0
      hchildrenLive0 hdisj hcount0
    have hmT : Invocation.MultiSafe S t := by
      rw [ht]
      exact hinst.1
    have hlookT : t.heap.lookup l = some { c0 with obj := .list ch } := by
      rw [ht]
      show (t0.heap.modify l (fun c => { c with obj := .list ch })).lookup l = _
      rw [Heap.lookup_modify_self, hl0]
      rfl
    have hlMemT : l ∈ t.owned := by
      rw [ht]
      show l ∈ removeSlots t0.owned ch
      have hocc := removeSlots_occurs (owned := t0.owned) (ids := ch) (x := l) hcount0
      have hchz := List.occurs_eq_zero_of_not_mem hdisj
      have hgt : 0 < (removeSlots t0.owned ch).occurs l := by
        rw [hocc, hchz]
        omega
      exact listOwnership_mem_of_occurs_pos hgt
    have hoccT : ∀ x, t.owned.occurs x =
        s.owned.occurs x - ch.occurs x + (if x = l then 1 else 0) := by
      intro x
      rw [ht]
      show (removeSlots t0.owned ch).occurs x = _
      rw [removeSlots_occurs (owned := t0.owned) (ids := ch) (x := x) hcount0]
      by_cases hxl : x = l
      · subst hxl
        rw [if_pos rfl, howned0, List.occurs_cons, if_pos rfl]
        have hchz := List.occurs_eq_zero_of_not_mem hdisj
        rw [hchz]
        omega
      · rw [if_neg hxl, howned0, List.occurs_cons]
        have hne : ¬ l = x := fun h => hxl h.symm
        rw [if_neg hne]
        simp
    have hlayout : PyListSlotLayout E.layout.sequence t l
        (ListSlotImage.ofSlots slots) := by
      refine ⟨hL, { c0 with obj := .list ch }, hlookT, ?_, ?_⟩
      · show PyObject.list ch = PyObject.list (ListSlotImage.ofSlots slots).children
        rw [ofSlots_children]
      intro j hj
      show slots.getD j none = none
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
      rfl
    exact ⟨hmT, Or.inr ⟨out, l, { c0 with obj := .list ch },
      hr, hlookT, rfl, hlMemT, hoccT, hlayout⟩⟩

/-! ## Source branch equivalence -/

/-- The `len = 1` direct slot store branch. -/
def listBranchLen1 (slots : List (Option ObjId)) : List (Option ObjId) :=
  match slots with
  | [] => []
  | x :: _ => [x]

/-- The `len ≤ 8` indexed copy loop branch. -/
def listBranchLoop (slots : List (Option ObjId)) : List (Option ObjId) :=
  (List.range slots.length).map (fun j => slots.getD j none)

/-- The `len > 8` `@memcpy` branch. -/
def listBranchMemcpy (slots : List (Option ObjId)) : List (Option ObjId) :=
  slots

theorem newListFromRefs_slot_branches (slots : List (Option ObjId))
    (hpos : 0 < slots.length) :
    (slots.length = 1 → listBranchLen1 slots = slots) ∧
      (2 ≤ slots.length → slots.length ≤ 8 → listBranchLoop slots = slots) ∧
      (8 < slots.length → listBranchMemcpy slots = slots) := by
  have hloop : ∀ l : List (Option ObjId),
      (List.range l.length).map (fun j => l.getD j none) = l :=
    slots_map_getD_range
  refine ⟨?_, ?_, ?_⟩
  · intro hlen
    cases slots with
    | nil => simp at hlen
    | cons a t =>
        have hzero : t.length = 0 := by simp only [List.length_cons] at hlen; omega
        have hnil : t = [] := List.eq_nil_of_length_eq_zero hzero
        subst hnil
        rfl
  · intro _h2 _h8
    exact hloop slots
  · intro _h8
    rfl

/-! ## Non-vacuity witnesses and axiom census -/

private def listOwnershipEnv : Env :=
  { layout := CpythonLayout.pinned
    unicodeProbe := pinnedUnicodeProbe
    unicodeOk := witness_pinnedUnicodeProbe
    longProbe := pinnedLongProbe
    longOk := witness_pinnedLongProbe
    bytesResizeReady := true
    privateLinked := true }

private theorem listOwnershipEnv_layout :
    listOwnershipEnv.layout.sequence.Assumptions := by decide

private theorem listSampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem newListFromRefs_contract_success_aux
    (slots : List (Option ObjId)) (l : ObjId) (s : Invocation)
    (hs : Invocation.MultiSafe sampleSingletons s)
    (hcount : ∀ x, (listSlotChildren slots).occurs x ≤ s.owned.occurs x)
    (hfreshHeap : l ∉ s.heap.objects)
    (hnotOwn : l ∉ s.owned)
    (hnotBor : l ∉ s.borrowed)
    (hdisj : l ∉ listSlotChildren slots) :
    let t := listInstall (s.alloc l (.list [])) l slots
    Invocation.MultiSafe sampleSingletons t ∧
      ∃ c : HeapObject, t.heap.lookup l = some c ∧
        c.obj = .list (listSlotChildren slots) ∧ l ∈ t.owned ∧
        (∀ x, t.owned.occurs x =
          s.owned.occurs x - (listSlotChildren slots).occurs x +
            (if x = l then 1 else 0)) ∧
        PyListSlotLayout listOwnershipEnv.layout.sequence t l
          (ListSlotImage.ofSlots slots) := by
  have hden : newListFromRefsDenotes listOwnershipEnv s slots (.newRef l)
      (listInstall (s.alloc l (.list [])) l slots) := by
    right
    refine ⟨[], l, s.alloc l (.list []), ?_, ?_, hdisj, rfl, rfl⟩
    · unfold listNew
      exact ⟨⟨l, rfl, hfreshHeap, hnotOwn, hnotBor, rfl⟩, rfl⟩
    · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl, hnotOwn⟩
      unfold Invocation.alloc
      rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfreshHeap)]
      simp
  have hres := newListFromRefs_contract (S := sampleSingletons)
    (E := listOwnershipEnv) (s := s) (slots := slots) (r := .newRef l)
    (t := listInstall (s.alloc l (.list [])) l slots)
    listOwnershipEnv_layout hs hcount hden
  rcases hres.2 with ⟨out, e, herr⟩ | ⟨out, l', c, hr, hlook, hcobj, hlmem, hocc, hlay⟩
  · unfold listNew at herr
    obtain ⟨hrnull, -, -, -⟩ := herr
    cases hrnull
  · have hl' : l' = l := by
      injection hr with h
      exact h.symm
    subst l'
    exact ⟨hres.1, c, hlook, hcobj, hlmem, hocc, hlay⟩

theorem witness_PyListSlotLayout_duplicate :
    PyListSlotLayout listOwnershipEnv.layout.sequence
        (sampleInvocation.alloc 9 (.list [3, 3])) 9
        (ListSlotImage.ofSlots [some 3, none, some 3]) ∧
      (ListSlotImage.ofSlots [some 3, none, some 3]).length = 3 ∧
      (ListSlotImage.ofSlots [some 3, none, some 3]).children = [3, 3] := by
  refine ⟨⟨listOwnershipEnv_layout, ?_⟩, by decide, ?_⟩
  · refine ⟨{ obj := .list [3, 3], refcnt := 1, immortal := false }, ?_, ?_, ?_⟩
    · unfold Invocation.alloc
      have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
      rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
      simp
    · show PyObject.list [3, 3] =
        PyObject.list (ListSlotImage.ofSlots [some 3, none, some 3]).children
      rw [ofSlots_children]
      decide
    · intro j hj
      show ([some 3, none, some 3] : List (Option ObjId)).getD j none = none
      rw [List.getD_eq_getElem?_getD]
      have hj3 : 3 ≤ j := by simpa [ListSlotImage.ofSlots] using hj
      have hj' : ([some 3, none, some 3] : List (Option ObjId)).length ≤ j := by
        change 3 ≤ j
        exact hj3
      rw [List.getElem?_eq_none hj']
      rfl
  · rw [ofSlots_children]
    decide

theorem witness_newListFromRefs_empty :
    Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []).owned.occurs 9 = 1 ∧
      PyListSlotLayout listOwnershipEnv.layout.sequence
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 []) 9
        (ListSlotImage.ofSlots []) := by
  have h := newListFromRefs_contract_success_aux [] 9 sampleInvocation
    listSampleMultiSafe
    (by intro x; simp [listSlotChildren, List.occurs])
    (by decide) (by decide) (by decide) (by simp [listSlotChildren])
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, hlay⟩
  have h9 := hocc 9
  simpa [listSlotChildren, List.occurs, sampleInvocation] using h9

theorem witness_newListFromRefs_one :
    Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 3]) ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 3]).owned.occurs 3 = 0 ∧
      PyListSlotLayout listOwnershipEnv.layout.sequence
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 3]) 9
        (ListSlotImage.ofSlots [some 3]) := by
  have hcount : ∀ x, (listSlotChildren [some 3]).occurs x ≤
      sampleInvocation.owned.occurs x := by
    intro x
    change ([3] : List ObjId).occurs x ≤ sampleInvocation.owned.occurs x
    simp [sampleInvocation]
  have h := newListFromRefs_contract_success_aux [some 3] 9 sampleInvocation
    listSampleMultiSafe hcount
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, hlay⟩
  have h3 := hocc 3
  simpa [listSlotChildren, List.occurs, sampleInvocation] using h3

theorem witness_newListFromRefs_loop8 :
    Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9
          [some 3, none, none, none, none, none, none, none]) ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9
          [some 3, none, none, none, none, none, none, none]).owned.occurs 3 = 0 ∧
      (ListSlotImage.ofSlots
          [some 3, none, none, none, none, none, none, none]).length = 8 := by
  have hcount : ∀ x,
      (listSlotChildren [some 3, none, none, none, none, none, none, none]).occurs x ≤
        sampleInvocation.owned.occurs x := by
    intro x
    change ([3] : List ObjId).occurs x ≤ sampleInvocation.owned.occurs x
    simp [sampleInvocation]
  have h := newListFromRefs_contract_success_aux
    [some 3, none, none, none, none, none, none, none] 9 sampleInvocation
    listSampleMultiSafe hcount
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, by decide⟩
  have h3 := hocc 3
  simpa [listSlotChildren, List.occurs, sampleInvocation] using h3

theorem witness_newListFromRefs_memcpy9 :
    Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9
          [some 3, none, none, none, none, none, none, none, none]) ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9
          [some 3, none, none, none, none, none, none, none, none]).owned.occurs 3 = 0 ∧
      (ListSlotImage.ofSlots
          [some 3, none, none, none, none, none, none, none, none]).length = 9 := by
  have hcount : ∀ x,
      (listSlotChildren [some 3, none, none, none, none, none, none, none, none]).occurs x ≤
        sampleInvocation.owned.occurs x := by
    intro x
    change ([3] : List ObjId).occurs x ≤ sampleInvocation.owned.occurs x
    simp [sampleInvocation]
  have h := newListFromRefs_contract_success_aux
    [some 3, none, none, none, none, none, none, none, none] 9 sampleInvocation
    listSampleMultiSafe hcount
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, by decide⟩
  have h3 := hocc 3
  simpa [listSlotChildren, List.occurs, sampleInvocation] using h3

theorem witness_newListFromRefs_duplicate :
    Invocation.MultiSafe sampleSingletons
        (listInstall ((sampleInvocation.acquire 3).alloc 9 (.list [])) 9
          [some 3, some 3]) ∧
      (listInstall ((sampleInvocation.acquire 3).alloc 9 (.list [])) 9
          [some 3, some 3]).owned.occurs 3 = 0 ∧
      (listInstall ((sampleInvocation.acquire 3).alloc 9 (.list [])) 9
          [some 3, some 3]).owned.occurs 9 = 1 := by
  have hmultiDup : Invocation.MultiSafe sampleSingletons (sampleInvocation.acquire 3) :=
    Invocation.acquire_multiSafe listSampleMultiSafe (by decide)
  have hcount : ∀ x, (listSlotChildren [some 3, some 3]).occurs x ≤
      (sampleInvocation.acquire 3).owned.occurs x := by
    intro x
    change ([3, 3] : List ObjId).occurs x ≤
      (sampleInvocation.acquire 3).owned.occurs x
    simp [sampleInvocation, Invocation.acquire]
  have h := newListFromRefs_contract_success_aux [some 3, some 3] 9
    (sampleInvocation.acquire 3) hmultiDup hcount
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, ?_⟩
  · have h3 := hocc 3
    simpa [listSlotChildren, List.occurs, sampleInvocation, Invocation.acquire] using h3
  · have h9 := hocc 9
    simpa [listSlotChildren, List.occurs, sampleInvocation, Invocation.acquire] using h9

theorem witness_newListFromRefs_nullHole :
    Invocation.MultiSafe sampleSingletons
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [none, some 3, none]) ∧
      (ListSlotImage.ofSlots [none, some 3, none]).children = [3] ∧
      (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [none, some 3, none]).owned.occurs 3 = 0 ∧
      PyListSlotLayout listOwnershipEnv.layout.sequence
        (listInstall (sampleInvocation.alloc 9 (.list [])) 9 [none, some 3, none]) 9
        (ListSlotImage.ofSlots [none, some 3, none]) := by
  have hcount : ∀ x, (listSlotChildren [none, some 3, none]).occurs x ≤
      sampleInvocation.owned.occurs x := by
    intro x
    change ([3] : List ObjId).occurs x ≤ sampleInvocation.owned.occurs x
    simp [sampleInvocation]
  have h := newListFromRefs_contract_success_aux [none, some 3, none] 9
    sampleInvocation listSampleMultiSafe hcount
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hm, c, hlook, hcobj, hlmem, hocc, hlay⟩ := h
  refine ⟨hm, ?_, ?_, hlay⟩
  · rw [ofSlots_children]
    decide
  · have h3 := hocc 3
    simpa [listSlotChildren, List.occurs, sampleInvocation] using h3

theorem witness_newListFromRefs_allocFail :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.memory, "PyList_New", none, none⟩) ∧
      (listNew listOwnershipEnv).postErr sampleInvocation [.num 1] .null []
        ⟨.memory, "PyList_New", none, none⟩
        (sampleInvocation.raise ⟨.memory, "PyList_New", none, none⟩) := by
  have hcount : ∀ x, (listSlotChildren [some 3]).occurs x ≤
      sampleInvocation.owned.occurs x := by
    intro x
    change ([3] : List ObjId).occurs x ≤ sampleInvocation.owned.occurs x
    simp [sampleInvocation]
  have hpostErr : (listNew listOwnershipEnv).postErr sampleInvocation [.num 1]
      .null [] ⟨.memory, "PyList_New", none, none⟩
      (sampleInvocation.raise ⟨.memory, "PyList_New", none, none⟩) := by
    unfold listNew
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hden : newListFromRefsDenotes listOwnershipEnv sampleInvocation [some 3]
      .null (sampleInvocation.raise ⟨.memory, "PyList_New", none, none⟩) := by
    left
    exact ⟨[], ⟨.memory, "PyList_New", none, none⟩, hpostErr⟩
  have hres := newListFromRefs_contract (S := sampleSingletons)
    (E := listOwnershipEnv) (s := sampleInvocation) (slots := [some 3])
    (r := .null) (t := sampleInvocation.raise ⟨.memory, "PyList_New", none, none⟩)
    listOwnershipEnv_layout listSampleMultiSafe hcount hden
  exact ⟨hres.1, hpostErr⟩

theorem witness_listInstall_noListAdd :
    let t0 := sampleInvocation.alloc 9 (.list [])
    let t := listInstall t0 9 [some 3]
    Invocation.MultiSafe sampleSingletons t ∧
      t.owned.occurs 9 = t0.owned.occurs 9 ∧
      t.owned.occurs 9 = 1 ∧
      9 ∉ listSlotChildren [some 3] ∧
      (10 : ObjId) ∉ t.owned := by
  let t0 := sampleInvocation.alloc 9 (.list [])
  let t := listInstall t0 9 [some 3]
  have hlook : t0.heap.lookup 9 = some { obj := .list [], refcnt := 1, immortal := false } := by
    unfold t0 Invocation.alloc
    have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
    rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  have howned : t0.owned = 9 :: sampleInvocation.owned := rfl
  have hmulti0 : Invocation.MultiSafe sampleSingletons t0 :=
    allocPostMultiSafeAux (S := sampleSingletons) (s := sampleInvocation)
      (t := t0) (k := .list []) (r := .newRef 9) listSampleMultiSafe
      ⟨9, rfl, by decide, by decide, by decide, rfl⟩
      (by decide) rfl rfl (by decide) (by decide) (by decide)
  have hcount : ∀ x, (listSlotChildren [some 3]).occurs x ≤ t0.owned.occurs x := by
    intro x
    rw [howned]
    change ([3] : List ObjId).occurs x ≤ (9 :: sampleInvocation.owned).occurs x
    have hsplit : (9 :: sampleInvocation.owned).occurs x =
        ([9] : List ObjId).occurs x + ([3] : List ObjId).occurs x := by
      change ([9, 3] : List ObjId).occurs x = _
      unfold List.occurs
      rw [show ([9, 3] : List ObjId) = [9] ++ [3] from rfl,
        List.filter_append, List.length_append]
    rw [hsplit]
    omega
  have hlOwned : 0 < t0.owned.occurs 9 := by
    rw [howned]
    simp [List.occurs]
  have hchildLive : ∀ x ∈ listSlotChildren [some 3], t0.heap.live x = true := by
    intro x hx
    have hx3 : x = 3 := by simpa [listSlotChildren] using hx
    subst hx3
    change (sampleInvocation.alloc 9 (.list [])).heap.live 3 = true
    rw [Invocation.alloc_live_of_ne (by decide : (3 : ObjId) ≠ 9)]
    decide
  have hdisj : 9 ∉ listSlotChildren [some 3] := by decide
  have hinst := listInstall_multiSafe (S := sampleSingletons) (s := t0) (l := 9)
    (slots := [some 3]) (c := { obj := .list [], refcnt := 1, immortal := false })
    hmulti0 hlook rfl hlOwned hchildLive hdisj hcount
  exact ⟨hinst.1, hinst.2.1, by
      rw [hinst.2.1, howned, List.occurs_cons]
      simp [List.occurs], by decide, by
      intro hm
      have hsub := mem_removeSlots_subset (owned := t0.owned)
        (ids := listSlotChildren [some 3]) (x := 10) hm
      rw [howned] at hsub
      simp [sampleInvocation] at hsub⟩

#print axioms ListSlotImage
#print axioms ListSlotImage.slots
#print axioms ListSlotImage.children
#print axioms ListSlotImage.ofSlots
#print axioms PyListSlotLayout
#print axioms listSlotChildren
#print axioms removeSlots
#print axioms listInstall
#print axioms removeSlots_occurs
#print axioms listInstall_multiSafe
#print axioms newListFromRefsDenotes
#print axioms newListFromRefs_contract
#print axioms listBranchLen1
#print axioms listBranchLoop
#print axioms listBranchMemcpy
#print axioms newListFromRefs_slot_branches
#print axioms witness_PyListSlotLayout_duplicate
#print axioms witness_newListFromRefs_empty
#print axioms witness_newListFromRefs_one
#print axioms witness_newListFromRefs_loop8
#print axioms witness_newListFromRefs_memcpy9
#print axioms witness_newListFromRefs_duplicate
#print axioms witness_newListFromRefs_nullHole
#print axioms witness_newListFromRefs_allocFail
#print axioms witness_listInstall_noListAdd

end Zjson.MemoryBridge
