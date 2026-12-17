/-
Refcount, ownership, borrow and exception-transfer laws for the CPython
object universe: the heap write primitive and its count operations, the
invocation reference operations, the small-step relation and its preservation
laws, and the cleanup discipline for success and error returns.

This module adds the operational layer C1 deliberately omits.  C1 states the
invariant bundles (`Heap.WellFormed`, `Invocation.WellFormed`, `BorrowInvariant`)
as decidable `List.all` checks; here every operation of the reference surface is
defined and every law is a preservation/effect statement over those invariants.
`Invocation.Safe` is the discipline the laws use: C1's invocation invariant plus
the borrow invariant (borrowed `Nodup`, borrowed liveness, and owned/borrowed
disjointness), which `Invocation.WellFormed` alone does not carry.

The model is the observed-count *lower bound* C1 fixes: `referenceCount` is
heap edges plus this invocation's owned reference, `immortal` short-circuits,
and external references may make the real count larger.  Consequences:

* freeing is justified only for a cell that the lower bound shows is
  sole-reference (no heap edge, no other owned handle, no borrow, no active
  exception reference) — the no-use-after-free statements;
* leak-freedom is stated over the ownership set (every owned temporary is
  discharged), not as orphan-free heap reclamation: `dropEdge` does not run a
  child-decref cascade, which belongs to the allocator item;
* the error slot's references are required live and refused by release, but
  they are not counted as owned references;
* dict update selects by key *id*, not by key denotation.

The heaps the laws quantify over are `Nodup` maps, so `lookup` has one cell
per id and `modify` rewrites exactly that cell.
-/
import Zjson.CPython.Heap

set_option autoImplicit false

namespace Zjson.CPython

/-! ### Heap cell operations -/

/-- Replace the first cell whose id is `o` by `f` of its cell; leave an absent
id alone and keep every other cell unchanged. -/
def Heap.modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject) : Heap :=
  match h with
  | [] => []
  | (i, e) :: rest => if i = o then (i, f e) :: rest else (i, e) :: Heap.modify rest o f

/-- Remove the cell at `o`, if there is one. -/
def Heap.eraseId (h : Heap) (o : ObjId) : Heap :=
  h.filter (fun e => decide (e.1 ≠ o))

/-- `Py_IncRef`: raise the observed count of the cell at `o`. -/
def Heap.incRef (h : Heap) (o : ObjId) : Heap :=
  h.modify o (fun e => { e with refcnt := e.refcnt + 1 })

/-- The raw decrement; it does not free.  Freeing is `dropEdge`'s guarded
branch. -/
def Heap.decRef (h : Heap) (o : ObjId) : Heap :=
  h.modify o (fun e => { e with refcnt := e.refcnt - 1 })

/-- Drop one reference to `o`: an immortal cell is untouched, a cell at count
`≤ 1` loses its cell, and a cell above that is only decremented. -/
def Heap.dropEdge (h : Heap) (o : ObjId) : Heap :=
  match h.lookup o with
  | none => h
  | some e =>
      if e.immortal = true then h
      else if e.refcnt ≤ 1 then h.eraseId o
      else h.decRef o

/-- Discharge one owned/borrowed entry. -/
def List.removeId (l : List ObjId) (o : ObjId) : List ObjId :=
  l.filter (fun x => decide (x ≠ o))

/-! ### Invocation operations -/

/-- The heap references an active exception holds. -/
def Invocation.errRefs (s : Invocation) : List ObjId :=
  match s.err with
  | none => []
  | some e => e.value.toList ++ e.traceback.toList

/-- Take one owned reference to `o`; a borrow of `o` ends, because the owned
and borrowed sets are disjoint. -/
def Invocation.acquire (s : Invocation) (o : ObjId) : Invocation :=
  { heap := s.heap.incRef o
    owned := o :: s.owned
    borrowed := List.removeId s.borrowed o
    err := s.err
    buffers := s.buffers }

/-- Discharge one owned reference to `o` (`Py_DecRef`). -/
def Invocation.release (s : Invocation) (o : ObjId) : Invocation :=
  { heap := s.heap.dropEdge o
    owned := List.removeId s.owned o
    borrowed := s.borrowed
    err := s.err
    buffers := s.buffers }

/-- Take a non-owning reference. -/
def Invocation.takeBorrow (s : Invocation) (o : ObjId) : Invocation :=
  { s with borrowed := o :: s.borrowed }

/-- Drop a non-owning reference. -/
def Invocation.dropBorrow (s : Invocation) (o : ObjId) : Invocation :=
  { s with borrowed := List.removeId s.borrowed o }

/-- A stolen parameter: the caller's owned reference leaves without a count
drop, because the callee now holds it. -/
def Invocation.steal (s : Invocation) (o : ObjId) : Invocation :=
  { s with owned := List.removeId s.owned o }

/-- Install an active exception. -/
def Invocation.raise (s : Invocation) (e : PyErr) : Invocation :=
  { s with err := some e }

/-- Clear the active exception. -/
def Invocation.clearErr (s : Invocation) : Invocation :=
  { s with err := none }

/-- Replace the error slot (`PyErr_Restore`). -/
def Invocation.restore (s : Invocation) (e : Option PyErr) : Invocation :=
  { s with err := e }

/-- Discharge every owned reference (the error-return cleanup). -/
def Invocation.releaseAll (s : Invocation) : Invocation :=
  s.owned.foldl (fun acc o => acc.release o) s

/-- Discharge every owned reference except the result's. -/
def Invocation.releaseAllBut (s : Invocation) (r : ObjId) : Invocation :=
  (s.owned.filter (fun o => decide (o ≠ r))).foldl (fun acc o => acc.release o) s

/-- One reference operation, each constructor carrying the side condition a
call site must establish. -/
inductive Step : Invocation → Invocation → Prop where
  | acquire {s : Invocation} {o : ObjId}
      (hlive : s.heap.live o = true) (hfresh : o ∉ s.owned) :
      Step s (s.acquire o)
  | release {s : Invocation} {o : ObjId}
      (hown : o ∈ s.owned) (herr : o ∉ s.errRefs) :
      Step s (s.release o)
  | borrow {s : Invocation} {o : ObjId}
      (hlive : s.heap.live o = true) (hown : o ∉ s.owned)
      (hfresh : o ∉ s.borrowed) :
      Step s (s.takeBorrow o)
  | unborrow {s : Invocation} {o : ObjId}
      (hbor : o ∈ s.borrowed) :
      Step s (s.dropBorrow o)
  | steal {s : Invocation} {o : ObjId}
      (hown : o ∈ s.owned) :
      Step s (s.steal o)
  | raise {s : Invocation} {e : PyErr}
      (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
        s.heap.live o = true) :
      Step s (s.raise e)
  | clear {s : Invocation} :
      Step s s.clearErr

/-- A nonempty sequence of reference operations. -/
inductive Steps : Invocation → Invocation → Prop where
  | refl (s : Invocation) : Steps s s
  | tail {s t u : Invocation} (h : Steps s t) (hstep : Step t u) : Steps s u

/-- The reference discipline the laws use: C1's invocation invariant plus the
borrow invariant C1 keeps separately in `Invariants`. -/
@[reducible] def Invocation.Safe (S : Singletons) (s : Invocation) : Prop :=
  Invocation.WellFormed S s ∧ BorrowInvariant s

/-! ### List helper lemmas -/

theorem List.all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x, x ∈ l → f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.all_cons, List.all_cons, h a (List.mem_cons_self ..)]
      rw [ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

theorem List.nodup_filter {α : Type} {l : List α} (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem List.filter_filter_bool {α : Type} {l : List α} (p q : α → Bool) :
    (l.filter p).filter q = l.filter (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      by_cases hp : p a = true <;> by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq,
          List.filter_cons_of_pos (by simp [hp, hq]), ih]
      · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg hq, ih,
          List.filter_cons_of_neg (by simp [hp, hq])]
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg (by simp [hp]), ih]
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg (by simp [hp]), ih]

theorem List.sum_pos_of_mem {l : List Nat} {n : Nat} (hn : n ∈ l) (hpos : 0 < n) :
    0 < l.sum := by
  induction l with
  | nil => cases hn
  | cons a rest ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | hmem
      · omega
      · have := ih hmem
        omega

theorem List.sum_map_filter_le (l : List (ObjId × HeapObject))
    (p : ObjId × HeapObject → Bool) (x : ObjId) :
    ((l.filter p).map (fun e =>
        (e.2.obj.children.filter (fun c => decide (c = x))).length)).sum
      ≤ (l.map (fun e =>
        (e.2.obj.children.filter (fun c => decide (c = x))).length)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons]
        omega
      · rw [List.filter_cons_of_neg hp, List.map_cons, List.sum_cons]
        omega

theorem List.filter_eq_singleton_of_mem {α : Type} [DecidableEq α] {l : List α} {r : α}
    (hr : r ∈ l) (hnd : l.Nodup) : l.filter (fun x => decide (x = r)) = [r] := by
  induction l with
  | nil => cases hr
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hr with h | hmem
      · rw [← h] at hnd ⊢
        have hnone : rest.filter (fun x => decide (x = r)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [decide_eq_true_eq]
          intro hxr
          exact hnd.1 (hxr ▸ hx)
        rw [List.filter_cons_of_pos (p := fun (x : α) => decide (x = r)) (a := r) (l := rest)
          (decide_eq_true_eq.mpr rfl), hnone]
      · have hfalse : ¬ decide (a = r) = true := by
          rw [decide_eq_true_eq]
          intro har
          exact hnd.1 (har.symm ▸ hmem)
        rw [List.filter_cons_of_neg (p := fun (x : α) => decide (x = r)) (a := a) (l := rest)
          hfalse]
        exact ih hmem hnd.2

theorem List.mem_filter_of_mem {α : Type} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hp : p x = true) : x ∈ l.filter p :=
  List.mem_filter.mpr ⟨hx, hp⟩

theorem decide_not_mem_cons (x o : ObjId) (l : List ObjId) :
    (decide (x ≠ o) && decide (x ∉ l)) = decide (x ∉ o :: l) := by
  by_cases h1 : x = o
  · subst h1
    simp
  · by_cases h2 : x ∈ l
    · have hthis : x ∈ o :: l := List.mem_cons.mpr (Or.inr h2)
      simp [h1, h2, hthis]
    · have hthis : ¬ x ∈ o :: l := by
        intro h
        rcases List.mem_cons.mp h with hh | hh
        · exact h1 hh
        · exact h2 hh
      simp [h1, h2, hthis]

/-! ### Names for the invariant conjuncts -/

theorem Heap.WellFormed.distinct {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    S.Distinct := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hwf
  exact h1

theorem Heap.WellFormed.objects_nodup {S : Singletons} {h : Heap}
    (hwf : Heap.WellFormed S h) : h.objects.Nodup := by
  obtain ⟨-, h2, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hwf
  exact h2

theorem Heap.WellFormed.all_wfB {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => e.2.obj.wellFormedB) = true := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, -, -⟩ := hwf
  exact h3

theorem Heap.WellFormed.all_pos {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => decide (0 < e.2.refcnt ∨ e.2.immortal = true)) = true := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, -⟩ := hwf
  exact h4

theorem Heap.WellFormed.singleton_none {S : Singletons} {h : Heap}
    (hwf : Heap.WellFormed S h) : h.singletonShape S.none .none := by
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hwf
  exact h5

theorem Heap.WellFormed.singleton_true {S : Singletons} {h : Heap}
    (hwf : Heap.WellFormed S h) : h.singletonShape S.true (.bool true) := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, -, -⟩ := hwf
  exact h6

theorem Heap.WellFormed.singleton_false {S : Singletons} {h : Heap}
    (hwf : Heap.WellFormed S h) : h.singletonShape S.false (.bool false) := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, -, -, -⟩ := hwf
  exact h7

theorem Heap.WellFormed.all_none {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => decide (e.2.obj = .none → e.1 = S.none ∧ e.2.immortal = true)) = true := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, -, -⟩ := hwf
  exact h8

theorem Heap.WellFormed.all_true {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => decide (e.2.obj = .bool true → e.1 = S.true ∧ e.2.immortal = true)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, -, -⟩ := hwf
  exact h9

theorem Heap.WellFormed.all_false {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => decide (e.2.obj = .bool false → e.1 = S.false ∧ e.2.immortal = true)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, -, -, -⟩ := hwf
  exact h10

theorem Heap.WellFormed.children_live {S : Singletons} {h : Heap}
    (hwf : Heap.WellFormed S h) :
    h.all (fun e => e.2.obj.children.all (fun c => h.live c)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -, -⟩ := hwf
  exact h11

theorem Heap.WellFormed.dict_live {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => e.2.obj.dictEntries.all (fun p => h.live p.1 && h.live p.2)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -⟩ := hwf
  exact h12

theorem Heap.WellFormed.key_nodup {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => decide ((e.2.obj.dictEntries.map Prod.fst).Nodup)) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hwf
  exact h13

theorem Heap.WellFormed.keys_distinct {S : Singletons} {h : Heap} (hwf : Heap.WellFormed S h) :
    h.all (fun e => h.keysDistinct e.2.obj.dictEntries) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14⟩ := hwf
  exact h14

theorem Invocation.WellFormed.heap {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) : s.heap.WellFormed S := hwf.1

theorem Invocation.WellFormed.exceptionRefsLive {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) : s.exceptionRefsLive := hwf.2.1

theorem Invocation.WellFormed.owned_nodup {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) : s.owned.Nodup := hwf.2.2.1

theorem Invocation.WellFormed.owned_live {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) : s.owned.all (fun o => s.heap.live o) = true :=
  hwf.2.2.2.1

theorem Invocation.WellFormed.borrowed_live {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) : s.borrowed.all (fun o => s.heap.live o) = true :=
  hwf.2.2.2.2.1

theorem Invocation.WellFormed.bound {S : Singletons} {s : Invocation}
    (hwf : Invocation.WellFormed S s) :
    s.heap.all
      (fun e => decide (s.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true :=
  hwf.2.2.2.2.2

theorem BorrowInvariant.borrowed_nodup {s : Invocation} (h : BorrowInvariant s) :
    s.borrowed.Nodup := h.1

theorem BorrowInvariant.borrowed_live {s : Invocation} (h : BorrowInvariant s) :
    s.borrowed.all (fun o => s.heap.live o) = true := h.2.1

theorem BorrowInvariant.disjoint {s : Invocation} (h : BorrowInvariant s) :
    s.owned.all (fun o => decide (o ∉ s.borrowed)) = true := h.2.2

theorem BorrowInvariant.not_mem_borrowed_of_mem_owned {s : Invocation}
    (h : BorrowInvariant s) {o : ObjId} (ho : o ∈ s.owned) : o ∉ s.borrowed :=
  of_decide_eq_true (List.all_eq_true.mp h.disjoint o ho)

theorem Invocation.Safe.wellFormed {S : Singletons} {s : Invocation}
    (h : Invocation.Safe S s) : Invocation.WellFormed S s := h.1

theorem Invocation.Safe.borrow {S : Singletons} {s : Invocation}
    (h : Invocation.Safe S s) : BorrowInvariant s := h.2

theorem Invocation.safe_iff_invariants (S : Singletons) (s : Invocation) :
    Invocation.Safe S s ↔ Invariants S s ∧ s.exceptionRefsLive := by
  unfold Invocation.Safe Invocation.WellFormed Invariants TypeInvariant
    OwnershipInvariant BorrowInvariant
  constructor
  · rintro ⟨⟨hA, hB, hC, hD, hE, hF⟩, hG, hH, hI⟩
    exact ⟨⟨hA, ⟨hC, hD, hF⟩, ⟨hG, hH, hI⟩⟩, hB⟩
  · rintro ⟨⟨hA, ⟨hC, hD, hF⟩, ⟨hG, hH, hI⟩⟩, hB⟩
    exact ⟨⟨hA, hB, hC, hD, hH, hF⟩, hG, hH, hI⟩

/-! ### P1–P19: arithmetic, `List.all` and `lookup` facts -/

theorem Heap.lookup_modify_self (h : Heap) (o : ObjId) (f : HeapObject → HeapObject) :
    (h.modify o f).lookup o = (h.lookup o).map f := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · simp only [Heap.modify, if_pos hio, Heap.lookup]
        rfl
      · simp only [Heap.modify, if_neg hio, Heap.lookup, if_neg hio]
        exact ih

theorem Heap.lookup_modify_of_ne (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    {o' : ObjId} (hne : o' ≠ o) : (h.modify o f).lookup o' = h.lookup o' := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · have hio' : ¬ i = o' := fun h => hne (h.symm.trans hio)
        simp only [Heap.modify, if_pos hio, Heap.lookup, if_neg hio']
      · by_cases hio' : i = o'
        · simp only [Heap.modify, if_neg hio, Heap.lookup, if_pos hio']
        · simp only [Heap.modify, if_neg hio, Heap.lookup, if_neg hio']
          exact ih

theorem Heap.objects_modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject) :
    (h.modify o f).objects = h.objects := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · simp only [Heap.modify, if_pos hio]
        show i :: Heap.objects rest = i :: Heap.objects rest
        rfl
      · simp only [Heap.modify, if_neg hio]
        show i :: Heap.objects (Heap.modify rest o f) = i :: Heap.objects rest
        rw [ih]

theorem Heap.all_modify_of_nodup (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) (p : ObjId × HeapObject → Bool)
    (hnd : h.objects.Nodup) :
    (h.modify o f).all p = true ↔
      h.all (fun e => if e.1 = o then p (e.1, f e.2) else p e) = true := by
  induction h with
  | nil => simp [Heap.modify]
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      have hnd' : Heap.objects rest |>.Nodup := (List.nodup_cons.mp hnd).2
      have hni : i ∉ Heap.objects rest := (List.nodup_cons.mp hnd).1
      by_cases hio : i = o
      · rw [Heap.modify, if_pos hio]
        simp only [List.all_cons, if_pos hio]
        have hrest : rest.all (fun x => if x.1 = o then p (x.1, f x.2) else p x) =
            rest.all p := by
          apply List.all_congr_mem
          intro x hx
          have hxi : ¬ x.1 = o := by
            intro hxi
            have hxi' : x.1 = i := hxi.trans hio.symm
            exact hni (hxi' ▸ List.mem_map_of_mem (f := fun e => e.1) hx)
          rw [if_neg hxi]
        rw [hrest]
      · rw [Heap.modify, if_neg hio]
        simp only [List.all_cons, if_neg hio]
        have hb : (Heap.modify rest o f).all p =
            rest.all (fun e => if e.1 = o then p (e.1, f e.2) else p e) := by
          cases h1 : (Heap.modify rest o f).all p <;>
            cases h2 : rest.all (fun e => if e.1 = o then p (e.1, f e.2) else p e)
          · rfl
          · exfalso
            have h1' := (ih hnd').mpr h2
            rw [h1] at h1'
            exact absurd h1' (by simp)
          · exfalso
            have h2' := (ih hnd').mp h1
            rw [h2] at h2'
            exact absurd h2' (by simp)
          · rfl
        rw [hb]

theorem List.all_filter_eq_true {α : Type} (l : List α) (p : α → Bool) (q : α → Bool) :
    (l.filter p).all q = true ↔ ∀ x, x ∈ l → p x = true → q x = true := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.all_cons, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hqa, hrest⟩ x hx hpx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hqa
          · exact hrest x hx hpx
        · intro h
          exact ⟨h a (List.mem_cons_self ..) hp,
            fun x hx hpx => h x (List.mem_cons.mpr (Or.inr hx)) hpx⟩
      · rw [List.filter_cons_of_neg hp, ih]
        constructor
        · intro h x hx hpx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hpx hp
          · exact h x hx hpx
        · intro h x hx hpx
          exact h x (List.mem_cons.mpr (Or.inr hx)) hpx

theorem Heap.all_eraseId (h : Heap) (o : ObjId) (p : ObjId × HeapObject → Bool) :
    (h.eraseId o).all p = true ↔
      h.all (fun e => decide (e.1 = o) || p e) = true := by
  rw [Heap.eraseId, List.all_filter_eq_true, List.all_eq_true]
  constructor
  · intro hh x hx
    by_cases hxo : x.1 = o
    · rw [hxo]
      simp
    · have hpx := hh x hx (by rw [decide_eq_true_eq]; exact hxo)
      rw [Bool.or_eq_true]
      exact Or.inr hpx
  · intro hh x hx hne
    have hx' := hh x hx
    rw [Bool.or_eq_true] at hx'
    rcases hx' with h1 | h1
    · rw [decide_eq_true_eq] at h1
      rw [decide_eq_true_eq] at hne
      exact absurd h1 hne
    · exact h1

theorem Heap.all_erase_of_all (h : Heap) (o : ObjId) (p : ObjId × HeapObject → Bool)
    (hall : h.all p = true) : (h.eraseId o).all p = true := by
  rw [Heap.all_eraseId, List.all_eq_true]
  intro x hx
  rw [Bool.or_eq_true]
  exact Or.inr (List.all_eq_true.mp hall x hx)

theorem Heap.objects_eraseId (h : Heap) (o : ObjId) :
    (h.eraseId o).objects = h.objects.filter (fun i => decide (i ≠ o)) := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · have hfalse : ¬ decide (i ≠ o) = true := by
          rw [decide_eq_true_eq]
          intro h
          exact h hio
        unfold Heap.eraseId Heap.objects
        rw [List.filter_cons_of_neg
          (p := fun (a : ObjId × HeapObject) => decide (a.1 ≠ o)) hfalse]
        simp only [List.map_cons]
        rw [List.filter_cons_of_neg (p := fun (a : ObjId) => decide (a ≠ o)) hfalse]
        exact ih
      · have htrue : decide (i ≠ o) = true := by
          rw [decide_eq_true_eq]
          exact hio
        unfold Heap.eraseId Heap.objects
        rw [List.filter_cons_of_pos
          (p := fun (a : ObjId × HeapObject) => decide (a.1 ≠ o)) htrue]
        simp only [List.map_cons]
        rw [List.filter_cons_of_pos (p := fun (a : ObjId) => decide (a ≠ o)) htrue]
        exact congrArg (List.cons i) ih

theorem Heap.lookup_cons (c : ObjId × HeapObject) (rest : Heap) (x : ObjId) :
    Heap.lookup (c :: rest) x = if c.1 = x then some c.2 else Heap.lookup rest x := rfl

theorem Heap.lookup_eraseId_of_ne (h : Heap) {o x : ObjId} (hne : x ≠ o) :
    (h.eraseId o).lookup x = h.lookup x := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      by_cases hio : i = o
      · have hfalse : ¬ decide (i ≠ o) = true := by
          rw [decide_eq_true_eq]
          intro h
          exact h hio
        have hxi : ¬ i = x := fun h => hne (h.symm.trans hio)
        unfold Heap.eraseId
        rw [List.filter_cons_of_neg
          (p := fun (a : ObjId × HeapObject) => decide (a.1 ≠ o)) hfalse]
        have hstep : Heap.lookup ((i, e) :: rest) x = Heap.lookup rest x := by
          rw [Heap.lookup_cons, if_neg hxi]
        rw [hstep]
        exact ih
      · have htrue : decide (i ≠ o) = true := by
          rw [decide_eq_true_eq]
          exact hio
        unfold Heap.eraseId
        rw [List.filter_cons_of_pos
          (p := fun (a : ObjId × HeapObject) => decide (a.1 ≠ o)) htrue]
        by_cases hix : i = x
        · have hstepL : Heap.lookup ((i, e) ::
              List.filter (fun a => decide (a.1 ≠ o)) rest) x = some e := by
            rw [Heap.lookup_cons, if_pos hix]
          have hstepR : Heap.lookup ((i, e) :: rest) x = some e := by
            rw [Heap.lookup_cons, if_pos hix]
          rw [hstepL, hstepR]
        · have hstepL : Heap.lookup ((i, e) ::
              List.filter (fun a => decide (a.1 ≠ o)) rest) x =
              Heap.lookup (List.filter (fun a => decide (a.1 ≠ o)) rest) x := by
            rw [Heap.lookup_cons, if_neg hix]
          have hstepR : Heap.lookup ((i, e) :: rest) x = Heap.lookup rest x := by
            rw [Heap.lookup_cons, if_neg hix]
          rw [hstepL, hstepR]
          exact ih

theorem Heap.live_modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    (x : ObjId) : (h.modify o f).live x = h.live x := by
  unfold Heap.live
  by_cases hx : x = o
  · subst hx
    rw [Heap.lookup_modify_self]
    cases h.lookup x <;> rfl
  · rw [Heap.lookup_modify_of_ne h o f (o' := x) hx]

theorem Heap.live_incRef (h : Heap) (o x : ObjId) : (h.incRef o).live x = h.live x :=
  Heap.live_modify h o _ x

theorem Heap.live_eraseId_of_ne (h : Heap) {o x : ObjId} (hne : x ≠ o) :
    (h.eraseId o).live x = h.live x := by
  unfold Heap.live
  rw [Heap.lookup_eraseId_of_ne h hne]

theorem Heap.live_eraseId_of_edgeCount_zero (h : Heap) {o x : ObjId} (hx : x ≠ o) :
    (h.eraseId o).live x = h.live x :=
  Heap.live_eraseId_of_ne h hx

theorem Heap.live_dropEdge_of_ne (h : Heap) {o x : ObjId} (hne : x ≠ o) :
    (h.dropEdge o).live x = h.live x := by
  unfold Heap.dropEdge
  cases hl : h.lookup o with
  | none => dsimp only
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
      · rw [if_neg himm]
        by_cases hc : e.refcnt ≤ 1
        · rw [if_pos hc]
          exact Heap.live_eraseId_of_ne h hne
        · rw [if_neg hc]
          exact Heap.live_modify h o _ x

theorem Heap.edgeCount_cons (c : ObjId × HeapObject) (rest : Heap) (x : ObjId) :
    Heap.edgeCount (c :: rest) x =
      (c.2.obj.children.filter (fun a => decide (a = x))).length +
        Heap.edgeCount rest x := by
  unfold Heap.edgeCount
  rw [List.map_cons, List.sum_cons]

theorem Heap.edgeCount_modify_of_obj {h : Heap} {o : ObjId} {f : HeapObject → HeapObject}
    (hobj : ∀ e, (f e).obj = e.obj) (x : ObjId) :
    (h.modify o f).edgeCount x = h.edgeCount x := by
  induction h with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      rw [Heap.edgeCount_cons]
      by_cases hio : i = o
      · rw [Heap.modify, if_pos hio, Heap.edgeCount_cons, hobj e]
      · rw [Heap.modify, if_neg hio, Heap.edgeCount_cons, ih]

theorem Heap.edgeCount_incRef (h : Heap) (o x : ObjId) :
    (h.incRef o).edgeCount x = h.edgeCount x := by
  unfold Heap.incRef
  exact Heap.edgeCount_modify_of_obj (f := fun e => { e with refcnt := e.refcnt + 1 })
    (fun e => rfl) x

theorem Heap.edgeCount_eraseId_le (h : Heap) (o x : ObjId) :
    (h.eraseId o).edgeCount x ≤ h.edgeCount x := by
  unfold Heap.eraseId Heap.edgeCount
  exact List.sum_map_filter_le h (fun e => decide (e.1 ≠ o)) x

theorem Heap.edgeCount_dropEdge_le (h : Heap) (o x : ObjId) :
    (h.dropEdge o).edgeCount x ≤ h.edgeCount x := by
  unfold Heap.dropEdge
  cases hl : h.lookup o with
  | none => dsimp only; exact Nat.le_refl _
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        exact Nat.le_refl _
      · rw [if_neg himm]
        by_cases hc : e.refcnt ≤ 1
        · rw [if_pos hc]
          exact Heap.edgeCount_eraseId_le h o x
        · rw [if_neg hc]
          unfold Heap.decRef
          exact Nat.le_of_eq (Heap.edgeCount_modify_of_obj
            (f := fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl) x)

theorem Heap.edgeCount_pos_of_mem_child {h : Heap} {e : ObjId × HeapObject}
    (he : e ∈ h) {x : ObjId} (hx : x ∈ e.2.obj.children) : 0 < h.edgeCount x := by
  induction h with
  | nil => cases he
  | cons c rest ih =>
      obtain ⟨i, c'⟩ := c
      rw [Heap.edgeCount_cons]
      rcases List.mem_cons.mp he with heq | hmem
      · subst heq
        dsimp only
        have hlen : 0 < (c'.obj.children.filter (fun a => decide (a = x))).length := by
          rw [List.length_pos_iff]
          intro hnil
          have hmem' : x ∈ c'.obj.children.filter (fun a => decide (a = x)) :=
            List.mem_filter_of_mem hx (by rw [decide_eq_true_eq])
          rw [hnil] at hmem'
          cases hmem'
        omega
      · have := ih hmem
        omega

theorem Heap.exists_mem_child_of_edgeCount_pos {h : Heap} {x : ObjId}
    (hx : 0 < h.edgeCount x) : ∃ e, e ∈ h ∧ x ∈ e.2.obj.children := by
  induction h with
  | nil => simp [Heap.edgeCount] at hx
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      rw [Heap.edgeCount_cons] at hx
      by_cases hlen : 0 < (e.obj.children.filter (fun a => decide (a = x))).length
      · have hxchild : x ∈ e.obj.children := by
          by_cases hxc : x ∈ e.obj.children
          · exact hxc
          · exfalso
            have hnil : e.obj.children.filter (fun a => decide (a = x)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro a ha
              rw [decide_eq_true_eq]
              intro h
              exact hxc (h ▸ ha)
            rw [hnil] at hlen
            simp at hlen
        exact ⟨(i, e), List.mem_cons_self .., hxchild⟩
      · have hzero : (e.obj.children.filter (fun a => decide (a = x))).length = 0 := by
          cases h : (e.obj.children.filter (fun a => decide (a = x))).length with
          | zero => rfl
          | succ n => exact absurd (Nat.zero_lt_succ n) (by rw [h] at hlen; exact hlen)
        have hrest : 0 < Heap.edgeCount rest x := by
          rw [hzero] at hx
          simpa using hx
        obtain ⟨e', hmem', hchild⟩ := ih hrest
        exact ⟨e', List.mem_cons.mpr (Or.inr hmem'), hchild⟩

theorem Heap.live_of_edgeCount_pos {S : Singletons} {h : Heap} {x : ObjId}
    (hwf : Heap.WellFormed S h) (hx : 0 < h.edgeCount x) : h.live x = true := by
  obtain ⟨e, hmem, hchild⟩ := Heap.exists_mem_child_of_edgeCount_pos hx
  exact List.all_eq_true.mp (List.all_eq_true.mp hwf.children_live e hmem) x hchild

theorem Heap.lookup_mem {h : Heap} {o : ObjId} {e : HeapObject}
    (hl : h.lookup o = some e) : ∃ i, (i, e) ∈ h := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons c rest ih =>
      obtain ⟨i, c'⟩ := c
      rw [Heap.lookup] at hl
      by_cases hio : i = o
      · rw [if_pos hio] at hl
        injection hl with h
        subst h
        exact ⟨i, List.mem_cons_self ..⟩
      · rw [if_neg hio] at hl
        obtain ⟨j, hj⟩ := ih hl
        exact ⟨j, List.mem_cons.mpr (Or.inr hj)⟩

theorem Heap.mem_of_lookup {h : Heap} {o : ObjId} {e : HeapObject}
    (hl : h.lookup o = some e) : (o, e) ∈ h := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons c rest ih =>
      obtain ⟨i, c'⟩ := c
      rw [Heap.lookup] at hl
      by_cases hio : i = o
      · rw [if_pos hio] at hl
        injection hl with h
        subst h hio
        exact List.mem_cons_self ..
      · rw [if_neg hio] at hl
        exact List.mem_cons.mpr (Or.inr (ih hl))

theorem Heap.lookup_eq_some_of_mem {h : Heap} {o : ObjId} {e : HeapObject}
    (hnd : h.objects.Nodup) (hm : (o, e) ∈ h) : h.lookup o = some e := by
  induction h with
  | nil => cases hm
  | cons c rest ih =>
      obtain ⟨i, c'⟩ := c
      rw [Heap.objects, List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with heq | hmem
      · obtain ⟨rfl, rfl⟩ := heq
        rw [Heap.lookup, if_pos rfl]
      · have hio : ¬ i = o := by
          intro hio
          exact hnd.1 (hio.symm ▸ List.mem_map_of_mem (f := fun e => e.1) hmem)
        rw [Heap.lookup, if_neg hio]
        exact ih hnd.2 hmem

theorem Heap.live_of_mem {h : Heap} {o : ObjId} {e : HeapObject}
    (hm : (o, e) ∈ h) : h.live o = true := by
  induction h with
  | nil => cases hm
  | cons c rest ih =>
      obtain ⟨i, c'⟩ := c
      rcases List.mem_cons.mp hm with heq | hmem
      · obtain ⟨rfl, rfl⟩ := heq
        unfold Heap.live
        rw [Heap.lookup, if_pos rfl]
        rfl
      · by_cases hio : i = o
        · unfold Heap.live
          rw [Heap.lookup, if_pos hio]
          rfl
        · unfold Heap.live
          rw [Heap.lookup, if_neg hio]
          exact ih hmem

theorem PyObject.fst_snd_mem_children {o : PyObject} {p : ObjId × ObjId}
    (h : p ∈ o.dictEntries) : p.1 ∈ o.children ∧ p.2 ∈ o.children := by
  cases o with
  | none => simp [PyObject.dictEntries] at h
  | bool b => simp [PyObject.dictEntries] at h
  | int n => simp [PyObject.dictEntries] at h
  | float f => simp [PyObject.dictEntries] at h
  | str s => simp [PyObject.dictEntries] at h
  | bytes b => simp [PyObject.dictEntries] at h
  | byteArray ba => simp [PyObject.dictEntries] at h
  | memoryView mv => simp [PyObject.dictEntries] at h
  | list xs => simp [PyObject.dictEntries] at h
  | tuple xs => simp [PyObject.dictEntries] at h
  | dict es =>
      simp only [PyObject.dictEntries] at h
      simp only [PyObject.children]
      exact ⟨List.mem_flatMap.mpr ⟨p, h, by simp⟩,
        List.mem_flatMap.mpr ⟨p, h, by simp⟩⟩
  | other name => simp [PyObject.dictEntries] at h

theorem Heap.lookup_modify_as (h : Heap) (o x : ObjId) (f : HeapObject → HeapObject) :
    (h.modify o f).lookup x = (h.lookup x).map (fun e => if x = o then f e else e) := by
  by_cases hx : x = o
  · have hfun : (fun e => if x = o then f e else e) = f := by
      funext e
      rw [if_pos hx]
    rw [hfun, hx]
    exact Heap.lookup_modify_self h o f
  · have hfun : (fun e => if x = o then f e else e) = id := by
      funext e
      rw [if_neg hx]
      rfl
    rw [hfun, Heap.lookup_modify_of_ne h o f (o' := x) hx]
    cases h.lookup x <;> rfl

theorem Heap.keyEqualB_modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    (hobj : ∀ e, (f e).obj = e.obj) (a b : ObjId) :
    (h.modify o f).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  rw [Heap.lookup_modify_as h o a f, Heap.lookup_modify_as h o b f]
  cases h.lookup a with
  | none => rfl
  | some ea =>
      cases h.lookup b with
      | none => rfl
      | some eb =>
          simp only [Option.map_some]
          by_cases hao : a = o
          · by_cases hbo : b = o
            · simp only [if_pos hao, if_pos hbo, hobj ea, hobj eb]
            · simp only [if_pos hao, if_neg hbo, hobj ea]
          · by_cases hbo : b = o
            · simp only [if_neg hao, if_pos hbo, hobj eb]
            · simp only [if_neg hao, if_neg hbo]

theorem Heap.keysDistinct_modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    (hobj : ∀ e, (f e).obj = e.obj) (es : List (ObjId × ObjId)) :
    (h.modify o f).keysDistinct es = h.keysDistinct es := by
  unfold Heap.keysDistinct
  apply List.all_congr_mem
  intro p _
  apply List.all_congr_mem
  intro q _
  by_cases hpq : p.1 = q.1
  · rw [if_pos hpq, if_pos hpq]
  · rw [if_neg hpq, if_neg hpq, Heap.keyEqualB_modify h o f hobj p.1 q.1]

theorem Heap.keyEqualB_eraseId_of_ne (h : Heap) {o a b : ObjId}
    (ha : a ≠ o) (hb : b ≠ o) :
    (h.eraseId o).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  rw [Heap.lookup_eraseId_of_ne h ha, Heap.lookup_eraseId_of_ne h hb]

theorem Heap.keysDistinct_eraseId_of_keys_ne {h : Heap} {o : ObjId}
    {es : List (ObjId × ObjId)}
    (hkeys : h.keysDistinct es = true)
    (hne : ∀ p, p ∈ es → p.1 ≠ o) :
    (h.eraseId o).keysDistinct es = true := by
  have hcongr : (h.eraseId o).keysDistinct es = h.keysDistinct es := by
    unfold Heap.keysDistinct
    apply List.all_congr_mem
    intro p hp
    apply List.all_congr_mem
    intro q hq
    by_cases hpq : p.1 = q.1
    · rw [if_pos hpq, if_pos hpq]
    · rw [if_neg hpq, if_neg hpq, Heap.keyEqualB_eraseId_of_ne h (hne p hp) (hne q hq)]
  rw [hcongr]
  exact hkeys

theorem Heap.singletonShape_some {h : Heap} {s : ObjId} {k : PyObject}
    (hs : h.singletonShape s k) :
    ∃ e, h.lookup s = some e ∧ e.obj = k ∧ e.immortal = true := by
  unfold Heap.singletonShape at hs
  cases hl : h.lookup s with
  | none => simp only [hl] at hs
  | some e =>
      simp only [hl] at hs
      exact ⟨e, rfl, hs.1, hs.2⟩

theorem Heap.singletonShape_modify (h : Heap) (o : ObjId) (f : HeapObject → HeapObject)
    {s : ObjId} {k : PyObject}
    (hobj : ∀ e, (f e).obj = e.obj) (himm : ∀ e, (f e).immortal = e.immortal)
    (hs : h.singletonShape s k) : (h.modify o f).singletonShape s k := by
  obtain ⟨e, hl, hk, him⟩ := Heap.singletonShape_some hs
  unfold Heap.singletonShape
  rw [Heap.lookup_modify_as h o s f, hl]
  simp only [Option.map_some]
  by_cases hso : s = o
  · simp only [if_pos hso]
    exact ⟨by rw [hobj e]; exact hk, by rw [himm e]; exact him⟩
  · simp only [if_neg hso]
    exact ⟨hk, him⟩

theorem Heap.singletonShape_eraseId (h : Heap) (o : ObjId) {s : ObjId} {k : PyObject}
    (hne : s ≠ o) (hs : h.singletonShape s k) : (h.eraseId o).singletonShape s k := by
  unfold Heap.singletonShape at hs ⊢
  rw [Heap.lookup_eraseId_of_ne h (o := o) (x := s) hne]
  exact hs

theorem PyObject.keyEqualB_list_left (xs : List ObjId) (o : PyObject) :
    PyObject.keyEqualB (.list xs) o = false := by
  cases o <;> rfl

theorem PyObject.keyEqualB_list_right (o : PyObject) (xs : List ObjId) :
    PyObject.keyEqualB o (.list xs) = false := by
  cases o <;> rfl

theorem PyObject.keyEqualB_dict_left (es : List (ObjId × ObjId)) (o : PyObject) :
    PyObject.keyEqualB (.dict es) o = false := by
  cases o <;> rfl

theorem PyObject.keyEqualB_dict_right (o : PyObject) (es : List (ObjId × ObjId)) :
    PyObject.keyEqualB o (.dict es) = false := by
  cases o <;> rfl

/-! ### Heap well-formedness under the count operations -/

theorem Heap.WellFormed.modify {S : Singletons} {h : Heap} {o : ObjId}
    {f : HeapObject → HeapObject}
    (hwf : Heap.WellFormed S h)
    (hobj : ∀ e, (f e).obj = e.obj)
    (himm : ∀ e, (f e).immortal = e.immortal)
    (hpos : ∀ e, e ∈ h → e.1 = o → 0 < e.2.refcnt ∨ e.2.immortal = true →
      0 < (f e.2).refcnt ∨ (f e.2).immortal = true) :
    Heap.WellFormed S (h.modify o f) := by
  have hnd : h.objects.Nodup := hwf.objects_nodup
  refine ⟨hwf.distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Heap.objects_modify]
    exact hnd
  · refine (Heap.all_modify_of_nodup h o f (fun c => c.2.obj.wellFormedB) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2]
      exact List.all_eq_true.mp hwf.all_wfB e he
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_wfB e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (0 < c.2.refcnt ∨ c.2.immortal = true)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, decide_eq_true_eq]
      exact hpos e he hio (of_decide_eq_true (List.all_eq_true.mp hwf.all_pos e he))
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_pos e he
  · exact Heap.singletonShape_modify h o f hobj himm hwf.singleton_none
  · exact Heap.singletonShape_modify h o f hobj himm hwf.singleton_true
  · exact Heap.singletonShape_modify h o f hobj himm hwf.singleton_false
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .none → c.1 = S.none ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2, himm e.2]
      exact List.all_eq_true.mp hwf.all_none e he
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_none e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .bool true → c.1 = S.true ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2, himm e.2]
      exact List.all_eq_true.mp hwf.all_true e he
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_true e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide (c.2.obj = .bool false → c.1 = S.false ∧ c.2.immortal = true))
      hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2, himm e.2]
      exact List.all_eq_true.mp hwf.all_false e he
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.all_false e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => c.2.obj.children.all (fun x => (h.modify o f).live x)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2,
        List.all_congr_mem (fun x _ => Heap.live_modify h o f x)]
      exact List.all_eq_true.mp hwf.children_live e he
    · rw [if_neg hio, List.all_congr_mem (fun x _ => Heap.live_modify h o f x)]
      exact List.all_eq_true.mp hwf.children_live e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => c.2.obj.dictEntries.all
        (fun p => (h.modify o f).live p.1 && (h.modify o f).live p.2)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2,
        List.all_congr_mem (fun p _ => by rw [Heap.live_modify, Heap.live_modify])]
      exact List.all_eq_true.mp hwf.dict_live e he
    · rw [if_neg hio,
        List.all_congr_mem (fun p _ => by rw [Heap.live_modify, Heap.live_modify])]
      exact List.all_eq_true.mp hwf.dict_live e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => decide ((c.2.obj.dictEntries.map Prod.fst).Nodup)) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, hobj e.2]
      exact List.all_eq_true.mp hwf.key_nodup e he
    · rw [if_neg hio]
      exact List.all_eq_true.mp hwf.key_nodup e he
  · refine (Heap.all_modify_of_nodup h o f
      (fun c => (h.modify o f).keysDistinct c.2.obj.dictEntries) hnd).mpr ?_
    rw [List.all_eq_true]
    intro e he
    by_cases hio : e.1 = o
    · rw [if_pos hio, Heap.keysDistinct_modify h o f hobj, hobj e.2]
      exact List.all_eq_true.mp hwf.keys_distinct e he
    · rw [if_neg hio, Heap.keysDistinct_modify h o f hobj]
      exact List.all_eq_true.mp hwf.keys_distinct e he

theorem Heap.WellFormed.incRef {S : Singletons} {h : Heap} {o : ObjId}
    (hwf : Heap.WellFormed S h) :
    Heap.WellFormed S (h.incRef o) := by
  unfold Heap.incRef
  exact hwf.modify (fun e => rfl) (fun e => rfl)
    (fun e _ _ _ => Or.inl (Nat.zero_lt_succ e.2.refcnt))

theorem Heap.WellFormed.decRef {S : Singletons} {h : Heap} {o : ObjId}
    (hwf : Heap.WellFormed S h)
    (hcount : match h.lookup o with
              | some e => 2 ≤ e.refcnt ∨ e.immortal = true
              | none => True) :
    Heap.WellFormed S (h.decRef o) := by
  unfold Heap.decRef
  refine hwf.modify (fun e => rfl) (fun e => rfl) ?_
  intro e he hio hpos
  obtain ⟨i, c⟩ := e
  dsimp only at hio ⊢
  have hc : h.lookup o = some c :=
    Heap.lookup_eq_some_of_mem hwf.objects_nodup (by rwa [← hio])
  rw [hc] at hcount
  rcases hcount with h2 | him
  · left
    omega
  · right
    simpa using him

theorem Heap.WellFormed.eraseId {S : Singletons} {h : Heap} {o : ObjId}
    (hwf : Heap.WellFormed S h)
    (himm : ∀ e, h.lookup o = some e → e.immortal = false)
    (hnoEdge : h.edgeCount o = 0) :
    Heap.WellFormed S (h.eraseId o) := by
  have hnoNone : o ≠ S.none := by
    intro ho
    obtain ⟨e, hl, -, him⟩ := Heap.singletonShape_some hwf.singleton_none
    exact absurd (himm e (by simpa [ho] using hl)) (by simp [him])
  have hnoTrue : o ≠ S.true := by
    intro ho
    obtain ⟨e, hl, -, him⟩ := Heap.singletonShape_some hwf.singleton_true
    exact absurd (himm e (by simpa [ho] using hl)) (by simp [him])
  have hnoFalse : o ≠ S.false := by
    intro ho
    obtain ⟨e, hl, -, him⟩ := Heap.singletonShape_some hwf.singleton_false
    exact absurd (himm e (by simpa [ho] using hl)) (by simp [him])
  have hchild : h.all (fun e => e.2.obj.children.all (fun c => (h.eraseId o).live c)) = true := by
    rw [List.all_eq_true]
    intro e he
    rw [List.all_eq_true]
    intro c hc
    have hcne : c ≠ o := by
      intro hco
      have := Heap.edgeCount_pos_of_mem_child he (hco ▸ hc)
      omega
    rw [Heap.live_eraseId_of_ne h hcne]
    exact List.all_eq_true.mp (List.all_eq_true.mp hwf.children_live e he) c hc
  have hdict : h.all (fun e => e.2.obj.dictEntries.all
      (fun p => (h.eraseId o).live p.1 && (h.eraseId o).live p.2)) = true := by
    rw [List.all_eq_true]
    intro e he
    rw [List.all_eq_true]
    intro p hp
    have hp1 := (PyObject.fst_snd_mem_children hp).1
    have hp2 := (PyObject.fst_snd_mem_children hp).2
    have h1ne : p.1 ≠ o := by
      intro hpo
      have := Heap.edgeCount_pos_of_mem_child he (hpo ▸ hp1)
      omega
    have h2ne : p.2 ≠ o := by
      intro hpo
      have := Heap.edgeCount_pos_of_mem_child he (hpo ▸ hp2)
      omega
    rw [Heap.live_eraseId_of_ne h h1ne, Heap.live_eraseId_of_ne h h2ne]
    exact List.all_eq_true.mp (List.all_eq_true.mp hwf.dict_live e he) p hp
  have hkeys : h.all (fun e => (h.eraseId o).keysDistinct e.2.obj.dictEntries) = true := by
    rw [List.all_eq_true]
    intro e he
    apply Heap.keysDistinct_eraseId_of_keys_ne
      (hkeys := List.all_eq_true.mp hwf.keys_distinct e he)
    intro p hp
    have hp1 := (PyObject.fst_snd_mem_children hp).1
    intro hpo
    have := Heap.edgeCount_pos_of_mem_child he (hpo ▸ hp1)
    omega
  refine ⟨hwf.distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Heap.objects_eraseId]
    exact List.nodup_filter (fun i => decide (i ≠ o)) hwf.objects_nodup
  · exact Heap.all_erase_of_all h o _ hwf.all_wfB
  · exact Heap.all_erase_of_all h o _ hwf.all_pos
  · exact Heap.singletonShape_eraseId h o (fun h => hnoNone h.symm) hwf.singleton_none
  · exact Heap.singletonShape_eraseId h o (fun h => hnoTrue h.symm) hwf.singleton_true
  · exact Heap.singletonShape_eraseId h o (fun h => hnoFalse h.symm) hwf.singleton_false
  · exact Heap.all_erase_of_all h o _ hwf.all_none
  · exact Heap.all_erase_of_all h o _ hwf.all_true
  · exact Heap.all_erase_of_all h o _ hwf.all_false
  · exact Heap.all_erase_of_all h o _ hchild
  · exact Heap.all_erase_of_all h o _ hdict
  · exact Heap.all_erase_of_all h o _ hwf.key_nodup
  · exact Heap.all_erase_of_all h o _ hkeys

/-! ### Reference-count deltas and invariant transport -/

theorem Invocation.referenceCount_acquire {s : Invocation} {o x : ObjId} :
    (s.acquire o).referenceCount x =
      s.heap.edgeCount x + (if x = o then 1 else if x ∈ s.owned then 1 else 0) := by
  unfold Invocation.referenceCount Invocation.acquire
  rw [Heap.edgeCount_incRef]
  by_cases hx : x = o
  · subst hx
    simp
  · rw [if_neg hx]
    by_cases hmem : x ∈ s.owned <;> simp [List.mem_cons, hx, hmem]

theorem Invocation.referenceCount_release_le {s : Invocation} {o : ObjId}
    (hown : o ∈ s.owned) (x : ObjId) :
    (s.release o).referenceCount x ≤ s.referenceCount x := by
  unfold Invocation.release Invocation.referenceCount List.removeId
  dsimp only
  have hle := Heap.edgeCount_dropEdge_le s.heap o x
  by_cases hx : x = o
  · have hnot : ¬ x ∈ s.owned.filter (fun y => decide (y ≠ o)) := by
      intro hmem
      have h' := (List.mem_filter.mp hmem).2
      rw [decide_eq_true_eq] at h'
      exact h' hx
    rw [if_neg hnot, if_pos (hx.symm ▸ hown)]
    omega
  · have hmem : x ∈ s.owned.filter (fun y => decide (y ≠ o)) ↔ x ∈ s.owned := by
      rw [List.mem_filter]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, by rw [decide_eq_true_eq]; exact hx⟩
    by_cases hmem' : x ∈ s.owned
    · rw [if_pos (hmem.mpr hmem'), if_pos hmem']
      omega
    · rw [if_neg (fun h => hmem' (hmem.mp h)), if_neg hmem']
      omega

theorem Invocation.referenceCount_steal_le {s : Invocation} {o : ObjId}
    (hown : o ∈ s.owned) (x : ObjId) :
    (s.steal o).referenceCount x ≤ s.referenceCount x := by
  unfold Invocation.steal Invocation.referenceCount List.removeId
  dsimp only
  by_cases hx : x = o
  · have hnot : ¬ x ∈ s.owned.filter (fun y => decide (y ≠ o)) := by
      intro hmem
      have h' := (List.mem_filter.mp hmem).2
      rw [decide_eq_true_eq] at h'
      exact h' hx
    rw [if_neg hnot, if_pos (hx.symm ▸ hown)]
    omega
  · have hmem : x ∈ s.owned.filter (fun y => decide (y ≠ o)) ↔ x ∈ s.owned := by
      rw [List.mem_filter]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, by rw [decide_eq_true_eq]; exact hx⟩
    by_cases hmem' : x ∈ s.owned
    · rw [if_pos (hmem.mpr hmem'), if_pos hmem']
      omega
    · rw [if_neg (fun h => hmem' (hmem.mp h)), if_neg hmem']
      omega

theorem Invocation.referenceCount_borrow {s : Invocation} {o : ObjId} (x : ObjId) :
    (s.takeBorrow o).referenceCount x = s.referenceCount x ∧
      (s.dropBorrow o).referenceCount x = s.referenceCount x := by
  unfold Invocation.takeBorrow Invocation.dropBorrow Invocation.referenceCount
  exact ⟨rfl, rfl⟩

theorem Invocation.errRefs_live_of_exceptionRefsLive {s : Invocation}
    (h : s.exceptionRefsLive) : ∀ o, o ∈ s.errRefs → s.heap.live o = true := by
  cases hr : s.err with
  | none =>
      intro o ho
      simp [Invocation.exceptionRefsLive, Invocation.errRefs, hr] at ho
  | some e =>
      have h' := h
      simp only [Invocation.exceptionRefsLive, hr] at h'
      intro o ho
      simp only [Invocation.errRefs, hr, List.mem_append] at ho
      rcases ho with ho | ho
      · have hv : e.value = some o := by
          cases hval : e.value with
          | none => simp [hval] at ho
          | some v =>
              simp only [hval, Option.toList_some, List.mem_singleton] at ho
              rw [← ho]
        rw [hv] at h'
        simpa using h'.1
      · have ht : e.traceback = some o := by
          cases hval : e.traceback with
          | none => simp [hval] at ho
          | some v =>
              simp only [hval, Option.toList_some, List.mem_singleton] at ho
              rw [← ho]
        rw [ht] at h'
        simpa using h'.2

theorem Invocation.exceptionRefsLive_congr {s t : Invocation}
    (herr : t.err = s.err)
    (hlive : ∀ x, x ∈ s.errRefs → t.heap.live x = s.heap.live x)
    (h : s.exceptionRefsLive) : t.exceptionRefsLive := by
  have h' := h
  unfold Invocation.exceptionRefsLive at h' ⊢
  rw [herr]
  cases hr : s.err with
  | none => simp [hr]
  | some e =>
      simp only [hr] at h' ⊢
      refine ⟨?_, ?_⟩
      · cases hv : e.value with
        | none => simp
        | some v =>
            simp only [hv] at h' ⊢
            have hm : v ∈ s.errRefs := by
              unfold Invocation.errRefs
              rw [hr]
              simp [hv]
            rw [hlive v hm]
            exact h'.1
      · cases ht : e.traceback with
        | none => simp
        | some tb =>
            simp only [ht] at h' ⊢
            have hm : tb ∈ s.errRefs := by
              unfold Invocation.errRefs
              simp only [hr]
              simp [ht]
            rw [hlive tb hm]
            exact h'.2

theorem Invocation.bound_of_le {s t : Invocation} (hheap : t.heap = s.heap)
    (hle : ∀ x, t.referenceCount x ≤ s.referenceCount x)
    (h : s.heap.all
      (fun e => decide (s.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true) :
    t.heap.all
      (fun e => decide (t.referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)) = true := by
  rw [hheap]
  rw [List.all_eq_true]
  intro e he
  have hpre := List.all_eq_true.mp h e he
  rw [decide_eq_true_eq] at hpre ⊢
  rcases hpre with hb | hb
  · exact Or.inl (Nat.le_trans (hle e.1) hb)
  · exact Or.inr hb

theorem Invocation.exceptionRefsLive_raise {s : Invocation} {e : PyErr}
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    (s.raise e).exceptionRefsLive := by
  unfold Invocation.exceptionRefsLive Invocation.raise
  refine ⟨?_, ?_⟩
  · cases hv : e.value with
    | none => trivial
    | some v =>
        simp only [hv]
        exact hlive v (by simp [hv])
  · cases ht : e.traceback with
    | none => trivial
    | some t =>
        simp only [ht]
        exact hlive t (by simp [ht])

theorem Invocation.exceptionRefsLive_clear (s : Invocation) : s.clearErr.exceptionRefsLive := by
  simp [Invocation.clearErr, Invocation.exceptionRefsLive]

/-! ### R1–R24 -/

theorem acquire_wellFormed {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s)
    (hlive : s.heap.live o = true) (hfresh : o ∉ s.owned) :
    Invocation.Safe S (s.acquire o) := by
  have hwf := hsafe.wellFormed
  have hbor := hsafe.borrow
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hwf.heap.incRef
  · refine Invocation.exceptionRefsLive_congr (s := s) (t := s.acquire o) rfl ?_
      hwf.exceptionRefsLive
    intro x _
    exact Heap.live_incRef s.heap o x
  · unfold Invocation.acquire
    exact List.nodup_cons.mpr ⟨hfresh, hwf.owned_nodup⟩
  · unfold Invocation.acquire
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Heap.live_incRef]
      exact hlive
    · rw [Heap.live_incRef]
      exact List.all_eq_true.mp hwf.owned_live x hx
  · unfold Invocation.acquire
    rw [List.all_eq_true]
    intro x hx
    have hx' := (List.mem_filter.mp hx).1
    rw [Heap.live_incRef]
    exact List.all_eq_true.mp hwf.borrowed_live x hx'
  · show (s.heap.incRef o).all
      (fun c => decide ((s.acquire o).referenceCount c.1 ≤ c.2.refcnt ∨
        c.2.immortal = true)) = true
    rw [Heap.incRef, Heap.all_modify_of_nodup s.heap o
      (fun e => { e with refcnt := e.refcnt + 1 })
      (fun c => decide ((s.acquire o).referenceCount c.1 ≤ c.2.refcnt ∨
        c.2.immortal = true)) hwf.heap.objects_nodup]
    rw [List.all_eq_true]
    intro e he
    have hpre := List.all_eq_true.mp hwf.bound e he
    rw [decide_eq_true_eq] at hpre
    by_cases heo : e.1 = o
    · rw [if_pos heo, decide_eq_true_eq, Invocation.referenceCount_acquire, if_pos heo]
      show s.heap.edgeCount e.1 + 1 ≤ e.2.refcnt + 1 ∨ e.2.immortal = true
      have hpre' : s.heap.edgeCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true := by
        simpa [Invocation.referenceCount, heo, hfresh] using hpre
      rcases hpre' with hb | hb
      · exact Or.inl (by omega)
      · exact Or.inr hb
    · rw [if_neg heo, decide_eq_true_eq, Invocation.referenceCount_acquire, if_neg heo]
      rw [Invocation.referenceCount] at hpre
      exact hpre
  · unfold Invocation.acquire List.removeId
    exact List.nodup_filter _ hbor.borrowed_nodup
  · unfold Invocation.acquire List.removeId
    rw [List.all_eq_true]
    intro x hx
    have hx' := (List.mem_filter.mp hx).1
    rw [Heap.live_incRef]
    exact List.all_eq_true.mp hbor.borrowed_live x hx'
  · unfold Invocation.acquire List.removeId
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    intro hmem
    rcases List.mem_cons.mp hx with rfl | hx
    · have h' := (List.mem_filter.mp hmem).2
      rw [decide_eq_true_eq] at h'
      exact h' rfl
    · exact hbor.not_mem_borrowed_of_mem_owned hx (List.mem_filter.mp hmem).1

theorem acquire_spec {s : Invocation} {o : ObjId} :
    (s.acquire o).owned = o :: s.owned ∧
    (s.acquire o).borrowed = List.removeId s.borrowed o ∧
    (s.acquire o).heap = s.heap.incRef o ∧
    (s.acquire o).err = s.err :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem steal_wellFormed {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s) (hown : o ∈ s.owned) :
    Invocation.Safe S (s.steal o) := by
  have hwf := hsafe.wellFormed
  have hbor := hsafe.borrow
  refine ⟨⟨hwf.heap, hwf.exceptionRefsLive, ?_, ?_, hwf.borrowed_live, ?_⟩,
    hbor.borrowed_nodup, hbor.borrowed_live, ?_⟩
  · unfold Invocation.steal List.removeId
    exact List.nodup_filter _ hwf.owned_nodup
  · unfold Invocation.steal List.removeId
    rw [List.all_eq_true]
    intro x hx
    exact List.all_eq_true.mp hwf.owned_live x (List.mem_filter.mp hx).1
  · exact Invocation.bound_of_le (s := s) (t := s.steal o) rfl
      (fun x => Invocation.referenceCount_steal_le hown x) hwf.bound
  · unfold Invocation.steal List.removeId
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    intro hmem
    exact hbor.not_mem_borrowed_of_mem_owned (List.mem_filter.mp hx).1 hmem

theorem steal_spec {s : Invocation} {o : ObjId} :
    (s.steal o).owned = List.removeId s.owned o ∧
    (s.steal o).heap = s.heap ∧
    (s.steal o).borrowed = s.borrowed ∧
    (s.steal o).err = s.err :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem takeBorrow_wellFormed {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s)
    (hlive : s.heap.live o = true) (hown : o ∉ s.owned)
    (hfresh : o ∉ s.borrowed) :
    Invocation.Safe S (s.takeBorrow o) := by
  have hwf := hsafe.wellFormed
  have hbor := hsafe.borrow
  refine ⟨⟨hwf.heap, hwf.exceptionRefsLive, hwf.owned_nodup, hwf.owned_live, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · unfold Invocation.takeBorrow
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlive
    · exact List.all_eq_true.mp hwf.borrowed_live x hx
  · exact Invocation.bound_of_le (s := s) (t := s.takeBorrow o) rfl
      (fun x => Nat.le_of_eq (Invocation.referenceCount_borrow x).1) hwf.bound
  · unfold Invocation.takeBorrow
    exact List.nodup_cons.mpr ⟨hfresh, hbor.borrowed_nodup⟩
  · unfold Invocation.takeBorrow
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlive
    · exact List.all_eq_true.mp hbor.borrowed_live x hx
  · unfold Invocation.takeBorrow
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hown hx
    · exact hbor.not_mem_borrowed_of_mem_owned hx hmem

theorem dropBorrow_wellFormed {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s) (hbor : o ∈ s.borrowed) :
    Invocation.Safe S (s.dropBorrow o) := by
  have hwf := hsafe.wellFormed
  have hbi := hsafe.borrow
  refine ⟨⟨hwf.heap, hwf.exceptionRefsLive, hwf.owned_nodup, hwf.owned_live, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · unfold Invocation.dropBorrow List.removeId
    rw [List.all_eq_true]
    intro x hx
    exact List.all_eq_true.mp hwf.borrowed_live x (List.mem_filter.mp hx).1
  · exact Invocation.bound_of_le (s := s) (t := s.dropBorrow o) rfl
      (fun x => Nat.le_of_eq (Invocation.referenceCount_borrow x).2) hwf.bound
  · unfold Invocation.dropBorrow List.removeId
    exact List.nodup_filter _ hbi.borrowed_nodup
  · unfold Invocation.dropBorrow List.removeId
    rw [List.all_eq_true]
    intro x hx
    exact List.all_eq_true.mp hbi.borrowed_live x (List.mem_filter.mp hx).1
  · unfold Invocation.dropBorrow List.removeId
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    intro hmem
    exact hbi.not_mem_borrowed_of_mem_owned hx (List.mem_filter.mp hmem).1

theorem borrow_spec {s : Invocation} {o : ObjId} :
    (s.takeBorrow o).borrowed = o :: s.borrowed ∧
    (s.takeBorrow o).owned = s.owned ∧
    (s.takeBorrow o).heap = s.heap ∧
    (s.takeBorrow o).err = s.err :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem unborrow_spec {s : Invocation} {o : ObjId} :
    (s.dropBorrow o).borrowed = List.removeId s.borrowed o ∧
    (s.dropBorrow o).owned = s.owned ∧
    (s.dropBorrow o).heap = s.heap ∧
    (s.dropBorrow o).err = s.err :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem release_live_of_ne {s : Invocation} {o x : ObjId} (hne : x ≠ o) :
    (s.release o).heap.live x = s.heap.live x :=
  Heap.live_dropEdge_of_ne s.heap hne

theorem release_wellFormed {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.Safe S s)
    (hown : o ∈ s.owned) (herr : o ∉ s.errRefs) :
    Invocation.Safe S (s.release o) := by
  have hwf := hsafe.wellFormed
  have hbor := hsafe.borrow
  have hnotbor : o ∉ s.borrowed := hbor.not_mem_borrowed_of_mem_owned hown
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- heap well-formedness
    show (s.heap.dropEdge o).WellFormed S
    simp only [Heap.dropEdge]
    cases hl : s.heap.lookup o with
    | none => dsimp only; exact hwf.heap
    | some e =>
        dsimp only
        by_cases himm : e.immortal = true
        · rw [if_pos himm]; exact hwf.heap
        · rw [if_neg himm]
          by_cases hc : e.refcnt ≤ 1
          · rw [if_pos hc]
            refine Heap.WellFormed.eraseId hwf.heap ?_ ?_
            · intro e' hl'
              rw [hl] at hl'
              injection hl' with h
              subst h
              simpa using himm
            · have hb := List.all_eq_true.mp hwf.bound (o, e) (Heap.mem_of_lookup hl)
              dsimp only at hb
              rw [decide_eq_true_eq] at hb
              have hrc : s.referenceCount o = s.heap.edgeCount o + 1 := by
                unfold Invocation.referenceCount
                rw [if_pos hown]
              rcases hb with hb | hb
              · rw [hrc] at hb
                omega
              · exact absurd hb himm
          · rw [if_neg hc]
            refine Heap.WellFormed.decRef hwf.heap ?_
            rw [hl]
            left
            omega
  · -- exception liveness
    refine Invocation.exceptionRefsLive_congr (s := s) (t := s.release o) rfl ?_
      hwf.exceptionRefsLive
    intro x hx
    have hxo : x ≠ o := fun h => herr (h ▸ hx)
    exact Heap.live_dropEdge_of_ne s.heap hxo
  · -- owned nodup
    unfold Invocation.release List.removeId
    exact List.nodup_filter _ hwf.owned_nodup
  · -- owned liveness
    unfold Invocation.release List.removeId
    rw [List.all_filter_eq_true]
    intro x hx hpx
    rw [decide_eq_true_eq] at hpx
    rw [Heap.live_dropEdge_of_ne s.heap hpx]
    exact List.all_eq_true.mp hwf.owned_live x hx
  · -- borrowed liveness
    unfold Invocation.release
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := fun h => hnotbor (h ▸ hx)
    rw [Heap.live_dropEdge_of_ne s.heap hxo]
    exact List.all_eq_true.mp hwf.borrowed_live x hx
  · -- refcount lower bound
    show (s.heap.dropEdge o).all
      (fun c => decide ((s.release o).referenceCount c.1 ≤ c.2.refcnt ∨
        c.2.immortal = true)) = true
    simp only [Heap.dropEdge]
    cases hl : s.heap.lookup o with
    | none =>
        dsimp only
        rw [List.all_eq_true]
        intro c hc
        have hpre := List.all_eq_true.mp hwf.bound c hc
        rw [decide_eq_true_eq] at hpre ⊢
        rcases hpre with hb | hb
        · exact Or.inl (Nat.le_trans (Invocation.referenceCount_release_le hown c.1) hb)
        · exact Or.inr hb
    | some e =>
        dsimp only
        by_cases himm : e.immortal = true
        · rw [if_pos himm]
          rw [List.all_eq_true]
          intro c hc
          have hpre := List.all_eq_true.mp hwf.bound c hc
          rw [decide_eq_true_eq] at hpre ⊢
          rcases hpre with hb | hb
          · exact Or.inl (Nat.le_trans (Invocation.referenceCount_release_le hown c.1) hb)
          · exact Or.inr hb
        · rw [if_neg himm]
          by_cases hc : e.refcnt ≤ 1
          · rw [if_pos hc]
            refine Heap.all_erase_of_all s.heap o (fun c => decide
              ((s.release o).referenceCount c.1 ≤ c.2.refcnt ∨
                c.2.immortal = true)) ?_
            rw [List.all_eq_true]
            intro c hc_mem
            rw [decide_eq_true_eq]
            have hpre := List.all_eq_true.mp hwf.bound c hc_mem
            rw [decide_eq_true_eq] at hpre
            rcases hpre with hb | hb
            · exact Or.inl (Nat.le_trans (Invocation.referenceCount_release_le hown c.1)
                hb)
            · exact Or.inr hb
          · rw [if_neg hc]
            have hdrop : s.heap.dropEdge o = s.heap.decRef o := by
              simp only [Heap.dropEdge, hl, if_neg himm, if_neg hc]
            show (s.heap.decRef o).all (fun c => decide
              ((s.release o).referenceCount c.1 ≤ c.2.refcnt ∨
                c.2.immortal = true)) = true
            unfold Heap.decRef
            rw [Heap.all_modify_of_nodup s.heap o (fun e => { e with refcnt := e.refcnt - 1 })
              (fun c => decide ((s.release o).referenceCount c.1 ≤ c.2.refcnt ∨
                c.2.immortal = true)) hwf.heap.objects_nodup]
            rw [List.all_eq_true]
            intro c hc_mem
            have hpre := List.all_eq_true.mp hwf.bound c hc_mem
            rw [decide_eq_true_eq] at hpre
            have hpre' : s.heap.edgeCount c.1 + (if c.1 ∈ s.owned then 1 else 0)
                ≤ c.2.refcnt ∨ c.2.immortal = true := by
              simpa [Invocation.referenceCount] using hpre
            by_cases hco : c.1 = o
            · rw [if_pos hco, decide_eq_true_eq]
              have hrc : (s.release o).referenceCount c.1 = s.heap.edgeCount c.1 := by
                unfold Invocation.release Invocation.referenceCount List.removeId
                rw [hdrop]
                unfold Heap.decRef
                rw [Heap.edgeCount_modify_of_obj
                  (f := fun e => { e with refcnt := e.refcnt - 1 }) (fun e => rfl)]
                have hnot : ¬ c.1 ∈ s.owned.filter (fun y => decide (y ≠ o)) := by
                  rw [hco]
                  intro hmem
                  have h' := (List.mem_filter.mp hmem).2
                  rw [decide_eq_true_eq] at h'
                  exact h' rfl
                rw [if_neg hnot]
                omega
              rw [hrc]
              rcases hpre' with hb | hb
              · left
                show s.heap.edgeCount c.1 ≤ c.2.refcnt - 1
                rw [if_pos (hco.symm ▸ hown)] at hb
                omega
              · right
                show ({c.2 with refcnt := c.2.refcnt - 1}).immortal = true
                simpa using hb
            · rw [if_neg hco, decide_eq_true_eq]
              rcases hpre' with hb | hb
              · exact Or.inl (Nat.le_trans (Invocation.referenceCount_release_le hown c.1)
                  hb)
              · exact Or.inr hb
  · -- borrowed nodup
    exact hbor.borrowed_nodup
  · -- borrowed liveness
    unfold Invocation.release
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := fun h => hnotbor (h ▸ hx)
    rw [Heap.live_dropEdge_of_ne s.heap hxo]
    exact List.all_eq_true.mp hbor.borrowed_live x hx
  · -- owned/borrowed disjointness
    unfold Invocation.release List.removeId
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    intro hmem
    exact hbor.not_mem_borrowed_of_mem_owned (List.mem_filter.mp hx).1 hmem

theorem release_spec {s : Invocation} {o : ObjId} :
    (s.release o).owned = List.removeId s.owned o ∧
    (s.release o).borrowed = s.borrowed ∧
    (s.release o).err = s.err ∧
    (s.release o).heap = s.heap.dropEdge o :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Step.wellFormed {S : Singletons} {s s' : Invocation}
    (hsafe : Invocation.Safe S s) (hstep : Step s s') :
    Invocation.Safe S s' := by
  cases hstep with
  | acquire hlive hfresh => exact acquire_wellFormed hsafe hlive hfresh
  | release hown herr => exact release_wellFormed hsafe hown herr
  | borrow hlive hown hfresh => exact takeBorrow_wellFormed hsafe hlive hown hfresh
  | unborrow hbor => exact dropBorrow_wellFormed hsafe hbor
  | steal hown => exact steal_wellFormed hsafe hown
  | raise hlive =>
      obtain ⟨hwf, hborinv⟩ := hsafe
      obtain ⟨hh, -, hnd, hown, hbor, hbound⟩ := hwf
      exact ⟨⟨hh, Invocation.exceptionRefsLive_raise hlive, hnd, hown, hbor, hbound⟩,
        hborinv⟩
  | clear =>
      obtain ⟨hwf, hborinv⟩ := hsafe
      obtain ⟨hh, -, hnd, hown, hbor, hbound⟩ := hwf
      exact ⟨⟨hh, Invocation.exceptionRefsLive_clear s, hnd, hown, hbor, hbound⟩,
        hborinv⟩

theorem Step.references_live {S : Singletons} {s s' : Invocation}
    (hsafe : Invocation.Safe S s) (hstep : Step s s') :
    (∀ o, o ∈ s'.owned → s'.heap.live o = true) ∧
    (∀ o, o ∈ s'.borrowed → s'.heap.live o = true) ∧
    (∀ o, o ∈ s'.errRefs → s'.heap.live o = true) ∧
    (∀ e, e ∈ s'.heap →
      e.2.obj.children.all (fun c => s'.heap.live c) = true) ∧
    (∀ e, e ∈ s'.heap →
      e.2.obj.dictEntries.all (fun p => s'.heap.live p.1 && s'.heap.live p.2) = true) ∧
    (∀ e, e ∈ s'.heap → (e.2.obj.dictEntries.map Prod.fst).Nodup) ∧
    (∀ e, e ∈ s'.heap → s'.heap.keysDistinct e.2.obj.dictEntries = true) := by
  have hwf := Step.wellFormed hsafe hstep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    exact List.all_eq_true.mp hwf.wellFormed.owned_live o ho
  · intro o ho
    exact List.all_eq_true.mp hwf.wellFormed.borrowed_live o ho
  · intro o ho
    exact Invocation.errRefs_live_of_exceptionRefsLive hwf.wellFormed.exceptionRefsLive o ho
  · intro e he
    exact List.all_eq_true.mp hwf.wellFormed.heap.children_live e he
  · intro e he
    exact List.all_eq_true.mp hwf.wellFormed.heap.dict_live e he
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp hwf.wellFormed.heap.key_nodup e he)
  · intro e he
    exact List.all_eq_true.mp hwf.wellFormed.heap.keys_distinct e he

theorem Step.live_cases {s s' : Invocation} (hstep : Step s s') :
    (∀ x, s'.heap.live x = s.heap.live x) ∨
      ∃ o, s' = s.release o ∧ o ∈ s.owned ∧ o ∉ s.errRefs := by
  cases hstep with
  | acquire _ _ => exact Or.inl (fun x => Heap.live_incRef s.heap _ x)
  | release hown herr => exact Or.inr ⟨_, rfl, hown, herr⟩
  | borrow _ _ _ => exact Or.inl (fun _ => rfl)
  | unborrow _ => exact Or.inl (fun _ => rfl)
  | steal _ => exact Or.inl (fun _ => rfl)
  | raise _ => exact Or.inl (fun _ => rfl)
  | clear => exact Or.inl (fun _ => rfl)

theorem Step.freed_sole_reference {S : Singletons} {s s' : Invocation} {x : ObjId}
    (hsafe : Invocation.Safe S s) (hstep : Step s s')
    (hwas : s.heap.live x = true) (hnow : s'.heap.live x = false) :
    s.heap.edgeCount x = 0 ∧ x ∈ s.owned ∧ x ∉ s.borrowed ∧ x ∉ s.errRefs := by
  have hwf := hsafe.wellFormed
  have hbor := hsafe.borrow
  rcases Step.live_cases hstep with hsame | ⟨o, hs', hown, herr⟩
  · exfalso
    rw [hsame, hwas] at hnow
    exact absurd hnow (by simp)
  · subst hs'
    have hxo : x = o := by
      by_cases h : x = o
      · exact h
      · exfalso
        have hkeep : (s.release o).heap.live x = s.heap.live x :=
          Heap.live_dropEdge_of_ne s.heap h
        rw [hkeep, hwas] at hnow
        exact absurd hnow (by simp)
    rw [hxo] at hwas hnow ⊢
    have hl : ∃ e, s.heap.lookup o = some e := by
      cases h : s.heap.lookup o with
      | none => rw [Heap.live, h] at hwas; simp at hwas
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hl
    have hb := List.all_eq_true.mp hwf.bound (o, e) (Heap.mem_of_lookup he)
    dsimp only at hb
    rw [decide_eq_true_eq] at hb
    have hrc : s.referenceCount o = s.heap.edgeCount o + 1 := by
      unfold Invocation.referenceCount
      rw [if_pos hown]
    have hcnt : e.refcnt ≤ 1 := by
      by_cases hc : e.refcnt ≤ 1
      · exact hc
      · exfalso
        by_cases himm : e.immortal = true
        · have hdrop : s.heap.dropEdge o = s.heap := by
            simp only [Heap.dropEdge, he, if_pos himm]
          change (s.heap.dropEdge o).live o = false at hnow
          rw [hdrop, hwas] at hnow
          exact absurd hnow (by simp)
        · have hdrop : s.heap.dropEdge o = s.heap.decRef o := by
            simp only [Heap.dropEdge, he, if_neg himm, if_neg hc]
          change (s.heap.dropEdge o).live o = false at hnow
          rw [hdrop] at hnow
          unfold Heap.decRef at hnow
          rw [Heap.live_modify] at hnow
          exact absurd hwas (by rw [hnow]; simp)
    have hedge : s.heap.edgeCount o = 0 := by
      rcases hb with hb | hb
      · rw [hrc] at hb
        omega
      · exfalso
        have hdrop : s.heap.dropEdge o = s.heap := by
          simp only [Heap.dropEdge, he, if_pos hb]
        change (s.heap.dropEdge o).live o = false at hnow
        rw [hdrop, hwas] at hnow
        exact absurd hnow (by simp)
    exact ⟨hedge, hown, hbor.not_mem_borrowed_of_mem_owned hown, herr⟩

theorem Steps.wellFormed {S : Singletons} {s s' : Invocation}
    (hsafe : Invocation.Safe S s) (hsteps : Steps s s') :
    Invocation.Safe S s' := by
  revert hsafe
  induction hsteps with
  | refl => exact id
  | tail h hstep ih => exact fun hsafe => Step.wellFormed (ih hsafe) hstep

/-! ### Cleanup folds -/

theorem release_fold_owned (l : List ObjId) :
    ∀ (a : Invocation), (l.foldl (fun acc o => acc.release o) a).owned =
      a.owned.filter (fun x => decide (x ∉ l)) := by
  induction l with
  | nil =>
      intro a
      rw [List.foldl_nil]
      symm
      rw [List.filter_eq_self]
      intro x _
      rw [decide_eq_true_eq]
      simp
  | cons o rest ih =>
      intro a
      rw [List.foldl_cons, ih]
      unfold Invocation.release List.removeId
      rw [List.filter_filter_bool]
      apply List.filter_congr
      intro x _
      rw [decide_not_mem_cons]

theorem release_fold_safe {S : Singletons} (l : List ObjId) :
    ∀ (a : Invocation), Invocation.Safe S a →
      (∀ o, o ∈ l → o ∈ a.owned) → l.Nodup →
      (∀ o, o ∈ l → o ∉ a.errRefs) →
      Invocation.Safe S (l.foldl (fun acc o => acc.release o) a) := by
  induction l with
  | nil =>
      intro a hsafe _ _ _
      simpa using hsafe
  | cons o rest ih =>
      intro a hsafe hown hnd herr
      rw [List.foldl_cons]
      have hmem : o ∈ o :: rest := List.mem_cons_self ..
      have hsafe' : Invocation.Safe S (a.release o) :=
        release_wellFormed hsafe (hown o hmem) (herr o hmem)
      have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hno : o ∉ rest := (List.nodup_cons.mp hnd).1
      refine ih (a.release o) hsafe' ?_ hnd' ?_
      · intro x hx
        unfold Invocation.release List.removeId
        exact List.mem_filter.mpr
          ⟨hown x (List.mem_cons.mpr (Or.inr hx)),
            by rw [decide_eq_true_eq]; exact fun h => hno (h ▸ hx)⟩
      · intro x hx
        exact herr x (List.mem_cons.mpr (Or.inr hx))

theorem release_fold_live (l : List ObjId) :
    ∀ (a : Invocation) (x : ObjId), a.heap.live x = true →
      (∀ o, o ∈ l → o ≠ x) →
      (l.foldl (fun acc o => acc.release o) a).heap.live x = true := by
  induction l with
  | nil =>
      intro a x hlive _
      exact hlive
  | cons o rest ih =>
      intro a x hlive hne
      rw [List.foldl_cons]
      refine ih (a.release o) x ?_ ?_
      · rw [Invocation.release,
          Heap.live_dropEdge_of_ne a.heap (o := o) (x := x)
            (fun h => hne o (List.mem_cons_self ..) h.symm)]
        exact hlive
      · intro y hy
        exact hne y (List.mem_cons.mpr (Or.inr hy))

theorem releaseAll_owned_nil {s : Invocation} (hnd : s.owned.Nodup) :
    s.releaseAll.owned = [] := by
  unfold Invocation.releaseAll
  rw [release_fold_owned s.owned s]
  rw [List.filter_eq_nil_iff]
  intro x hx
  rw [decide_eq_true_eq]
  exact fun h => h hx

theorem releaseAll_wellFormed {S : Singletons} {s : Invocation}
    (hsafe : Invocation.Safe S s)
    (herr : ∀ o, o ∈ s.owned → o ∉ s.errRefs) :
    Invocation.Safe S s.releaseAll := by
  unfold Invocation.releaseAll
  exact release_fold_safe s.owned s hsafe (fun o ho => ho) hsafe.wellFormed.owned_nodup herr

theorem releaseAll_preserves_live {s : Invocation} {x : ObjId}
    (hlive : s.heap.live x = true) (hown : x ∉ s.owned) :
    s.releaseAll.heap.live x = true := by
  unfold Invocation.releaseAll
  exact release_fold_live s.owned s x hlive (fun o ho h => hown (h ▸ ho))

theorem releaseAllBut_owned {s : Invocation} {r : ObjId}
    (hr : r ∈ s.owned) (hnd : s.owned.Nodup) :
    (s.releaseAllBut r).owned = [r] := by
  unfold Invocation.releaseAllBut
  rw [release_fold_owned (s.owned.filter (fun o => decide (o ≠ r))) s]
  rw [List.filter_congr
    (p := fun x => decide (x ∉ s.owned.filter (fun y => decide (y ≠ r))))
    (q := fun x => decide (x = r)) ?_]
  · exact List.filter_eq_singleton_of_mem hr hnd
  · intro x hx
    by_cases hP : x ∈ s.owned.filter (fun y => decide (y ≠ r))
    · have hxr : ¬ x = r := by
        intro h
        subst h
        have h' := (List.mem_filter.mp hP).2
        rw [decide_eq_true_eq] at h'
        exact h' rfl
      simp [hP, hxr, hx]
    · have hxr : x = r := by
        by_cases h : x = r
        · exact h
        · exact absurd (List.mem_filter.mpr ⟨hx, by rw [decide_eq_true_eq]; exact h⟩) hP
      simp [hP, hxr, hx]

theorem releaseAllBut_wellFormed {S : Singletons} {s : Invocation} {r : ObjId}
    (hsafe : Invocation.Safe S s)
    (hr : r ∈ s.owned)
    (herr : ∀ o, o ∈ s.owned → o ≠ r → o ∉ s.errRefs) :
    Invocation.Safe S (s.releaseAllBut r) := by
  unfold Invocation.releaseAllBut
  refine release_fold_safe (s.owned.filter (fun o => decide (o ≠ r))) s hsafe ?_
    (List.nodup_filter _ hsafe.wellFormed.owned_nodup) ?_
  · intro o ho
    exact (List.mem_filter.mp ho).1
  · intro o ho
    have h1 := (List.mem_filter.mp ho).1
    have h2 := (List.mem_filter.mp ho).2
    rw [decide_eq_true_eq] at h2
    exact herr o h1 h2

theorem releaseAllBut_result_live {S : Singletons} {s : Invocation} {r : ObjId}
    (hsafe : Invocation.Safe S s) (hr : r ∈ s.owned) :
    (s.releaseAllBut r).heap.live r = true := by
  unfold Invocation.releaseAllBut
  refine release_fold_live (s.owned.filter (fun o => decide (o ≠ r))) s r ?_ ?_
  · exact List.all_eq_true.mp hsafe.wellFormed.owned_live r hr
  · intro o ho
    have h := (List.mem_filter.mp ho).2
    rw [decide_eq_true_eq] at h
    exact h

theorem successReturn_leakFree {S : Singletons} {s : Invocation} {r : ObjId}
    (hsafe : Invocation.Safe S s)
    (hr : r ∈ s.owned)
    (herr : ∀ o, o ∈ s.owned → o ≠ r → o ∉ s.errRefs) :
    Invocation.Safe S (s.releaseAllBut r) ∧
    (s.releaseAllBut r).owned = [r] ∧
    (s.releaseAllBut r).heap.live r = true :=
  ⟨releaseAllBut_wellFormed hsafe hr herr,
    releaseAllBut_owned hr hsafe.wellFormed.owned_nodup,
    releaseAllBut_result_live hsafe hr⟩

theorem errorReturn_leakFree {S : Singletons} {s : Invocation}
    (hsafe : Invocation.Safe S s)
    (herr : ∀ o, o ∈ s.owned → o ∉ s.errRefs) :
    Invocation.Safe S s.releaseAll ∧
    s.releaseAll.owned = [] ∧
    s.releaseAll.exceptionRefsLive :=
  ⟨releaseAll_wellFormed hsafe herr,
    releaseAll_owned_nil hsafe.wellFormed.owned_nodup,
    (releaseAll_wellFormed hsafe herr).wellFormed.exceptionRefsLive⟩

end Zjson.CPython
