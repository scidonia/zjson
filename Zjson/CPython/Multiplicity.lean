/-
Multiplicity-aware reference counts: the owned list may contain the same handle
more than once, so the justified lower bound counts owned occurrences instead
of a single membership bit.  `Invocation.MultiSafe` is the discipline that
allows duplicate owned handles while keeping the heap, borrow and exception
laws; `Invocation.Safe` embeds into it because a `Nodup` owned list has an
occurrence count equal to its membership indicator.  `releaseOne` discharges
one occurrence, removing only the first copy from the owned list, and
`acquire_duplicate_multiSafe` records that taking the same owned handle twice
is allowed under the multiplicity bound.
-/
import Zjson.CPython.Refcount

set_option autoImplicit false

namespace Zjson.CPython

/-! ### Removing one occurrence and counting occurrences -/

/-- Remove the first occurrence of `o`, leaving later duplicates in place. -/
def _root_.List.removeFirstOwned (l : List ObjId) (o : ObjId) : List ObjId :=
  match l with
  | [] => []
  | x :: rest => if x = o then rest else x :: List.removeFirstOwned rest o

/-- The number of occurrences of `o` in a list. -/
def _root_.List.occurs (l : List ObjId) (o : ObjId) : Nat :=
  (l.filter (fun x => decide (x = o))).length

theorem List.occurs_cons (a : ObjId) (l : List ObjId) (o : ObjId) :
    (a :: l).occurs o = (if a = o then 1 else 0) + l.occurs o := by
  unfold List.occurs
  by_cases h : a = o
  · rw [if_pos h]
    rw [List.filter_cons_of_pos (p := fun x => decide (x = o))
      (by rw [decide_eq_true_eq]; exact h)]
    simp only [List.length_cons]
    omega
  · rw [if_neg h]
    rw [List.filter_cons_of_neg (p := fun x => decide (x = o))
      (by rw [decide_eq_true_eq]; exact h)]
    simp

theorem List.occurs_eq_zero_of_not_mem {l : List ObjId} {o : ObjId} (h : o ∉ l) :
    l.occurs o = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have ha : a ≠ o := fun hh => h (List.mem_cons.mpr (Or.inl hh.symm))
      have hrest : o ∉ rest := fun hh => h (List.mem_cons.mpr (Or.inr hh))
      rw [List.occurs_cons, if_neg ha]
      rw [ih hrest]

theorem List.occurs_pos_of_mem {l : List ObjId} {o : ObjId} (h : o ∈ l) :
    0 < l.occurs o := by
  unfold List.occurs
  rw [List.length_pos_iff]
  intro hnil
  have hmem : o ∈ l.filter (fun x => decide (x = o)) :=
    List.mem_filter_of_mem h (decide_eq_true_eq.mpr rfl)
  rw [hnil] at hmem
  cases hmem

theorem List.occurs_eq_one_of_nodup_mem {l : List ObjId} {o : ObjId}
    (hnd : l.Nodup) (h : o ∈ l) : l.occurs o = 1 := by
  have hf := List.filter_eq_singleton_of_mem h hnd
  simp [List.occurs, hf]

theorem List.filter_ne_eq_self_of_not_mem {l : List ObjId} {o : ObjId}
    (h : o ∉ l) : l.filter (fun x => decide (x ≠ o)) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have ha : a ≠ o := fun hh => h (List.mem_cons.mpr (Or.inl hh.symm))
      have hrest : o ∉ rest := fun hh => h (List.mem_cons.mpr (Or.inr hh))
      rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ o))
        (by rw [decide_eq_true_eq]; exact ha)]
      rw [ih hrest]

theorem List.mem_removeFirstOwned_subset {l : List ObjId} {o x : ObjId}
    (h : x ∈ l.removeFirstOwned o) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.removeFirstOwned] at h
      by_cases hao : a = o
      · rw [if_pos hao] at h
        exact List.mem_cons.mpr (Or.inr h)
      · rw [if_neg hao] at h
        rcases List.mem_cons.mp h with hh | hh
        · exact List.mem_cons.mpr (Or.inl hh)
        · exact List.mem_cons.mpr (Or.inr (ih hh))

theorem List.removeFirstOwned_nodup {l : List ObjId} {o : ObjId} (hnd : l.Nodup) :
    (l.removeFirstOwned o).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        exact hnd.2
      · rw [if_neg hao]
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        exact hnd.1 (List.mem_removeFirstOwned_subset hmem)

theorem List.occurs_removeFirstOwned {l : List ObjId} {o : ObjId} (h : o ∈ l) :
    (l.removeFirstOwned o).occurs o = l.occurs o - 1 := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        rw [List.occurs_cons a rest o, if_pos hao]
        omega
      · rw [if_neg hao]
        have hmem : o ∈ rest := by
          rcases List.mem_cons.mp h with hh | hh
          · exact absurd hh.symm hao
          · exact hh
        rw [List.occurs_cons a (rest.removeFirstOwned o) o, if_neg hao]
        rw [List.occurs_cons a rest o, if_neg hao]
        rw [ih hmem]
        omega

theorem List.occurs_removeFirstOwned_of_ne {l : List ObjId} {o x : ObjId}
    (hne : x ≠ o) : (l.removeFirstOwned o).occurs x = l.occurs x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        have hax : ¬ a = x := fun h => hne (h.symm.trans hao)
        rw [List.occurs_cons a rest x, if_neg hax]
        simp
      · rw [if_neg hao]
        rw [List.occurs_cons a (rest.removeFirstOwned o) x,
          List.occurs_cons a rest x]
        simp [ih]

theorem List.one_lt_occurs_of_mem_removeFirstOwned {l : List ObjId} {o : ObjId}
    (h : o ∈ l.removeFirstOwned o) : 1 < l.occurs o := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.removeFirstOwned] at h
      by_cases hao : a = o
      · rw [if_pos hao] at h
        have hpos : 0 < rest.occurs o := List.occurs_pos_of_mem h
        rw [List.occurs_cons a rest o, if_pos hao]
        omega
      · rw [if_neg hao] at h
        rcases List.mem_cons.mp h with hh | hh
        · exact absurd hh.symm hao
        · have ih' := ih hh
          rw [List.occurs_cons a rest o, if_neg hao]
          omega

theorem List.removeFirstOwned_eq_removeId_of_nodup {l : List ObjId} {o : ObjId}
    (hnd : l.Nodup) : List.removeFirstOwned l o = List.removeId l o := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        unfold List.removeId
        have hnot : o ∉ rest := hao ▸ hnd.1
        have hfalse : ¬ decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          intro h
          exact h hao
        rw [List.filter_cons_of_neg (p := fun x => decide (x ≠ o)) hfalse]
        exact (List.filter_ne_eq_self_of_not_mem hnot).symm
      · rw [if_neg hao]
        unfold List.removeId
        have htrue : decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          exact hao
        rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ o)) htrue]
        show a :: List.removeFirstOwned rest o = a :: List.removeId rest o
        exact congrArg (List.cons a) (ih hnd.2)

/-! ### Multiplicity-based reference counts -/

/-- The number of owned occurrences of `o`. -/
def Invocation.multiplicity (s : Invocation) (o : ObjId) : Nat :=
  (s.owned.filter (fun x => decide (x = o))).length

theorem Invocation.multiplicity_eq_occurs (s : Invocation) (o : ObjId) :
    s.multiplicity o = s.owned.occurs o := rfl

/-- The justified lower bound with duplicated owned handles counted by
occurrence. -/
def Invocation.referenceCountMulti (s : Invocation) (o : ObjId) : Nat :=
  s.heap.edgeCount o + s.multiplicity o

/-- The multiplicity-aware safe invocation discipline. -/
@[reducible] def Invocation.MultiSafe (S : Singletons) (s : Invocation) : Prop :=
  s.heap.WellFormed S ∧ s.exceptionRefsLive ∧
  s.owned.all (fun o => s.heap.live o) = true ∧ BorrowInvariant s ∧
  s.heap.all (fun e => decide (s.referenceCountMulti e.1 ≤ e.2.refcnt ∨
    e.2.immortal = true)) = true

theorem Invocation.multiplicity_acquire (s : Invocation) (o x : ObjId) :
    (s.acquire o).multiplicity x =
      s.multiplicity x + (if x = o then 1 else 0) := by
  unfold Invocation.acquire Invocation.multiplicity
  change ((o :: s.owned).filter (fun a => decide (a = x))).length =
    (s.owned.filter (fun a => decide (a = x))).length +
      (if x = o then 1 else 0)
  by_cases hx : x = o
  · rw [if_pos hx]
    have hpos : decide (o = x) = true := decide_eq_true_eq.mpr hx.symm
    rw [List.filter_cons_of_pos (p := fun a => decide (a = x)) hpos]
    simp
  · rw [if_neg hx]
    have hneg : ¬ decide (o = x) = true := by
      rw [decide_eq_true_eq]
      intro h
      exact hx h.symm
    rw [List.filter_cons_of_neg (p := fun a => decide (a = x)) hneg]
    simp

theorem Invocation.referenceCountMulti_acquire (s : Invocation) (o x : ObjId) :
    (s.acquire o).referenceCountMulti x =
      s.referenceCountMulti x + (if x = o then 1 else 0) := by
  rw [Invocation.referenceCountMulti, Invocation.referenceCountMulti]
  rw [show (s.acquire o).heap = s.heap.incRef o from rfl]
  rw [Heap.edgeCount_incRef]
  rw [Invocation.multiplicity_acquire]
  omega

theorem Invocation.multiReferenceCount_eq_referenceCount_of_nodup {s : Invocation}
    (hnd : s.owned.Nodup) (x : ObjId) :
    s.referenceCountMulti x = s.referenceCount x := by
  unfold Invocation.referenceCountMulti Invocation.referenceCount
  rw [Invocation.multiplicity_eq_occurs]
  by_cases hx : x ∈ s.owned
  · rw [if_pos hx, List.occurs_eq_one_of_nodup_mem hnd hx]
  · rw [if_neg hx, List.occurs_eq_zero_of_not_mem hx]

theorem Invocation.Safe.toMultiSafe {S : Singletons} {s : Invocation}
    (h : Invocation.Safe S s) : Invocation.MultiSafe S s := by
  have hwf := h.wellFormed
  have hbor := h.borrow
  refine ⟨hwf.heap, hwf.exceptionRefsLive, hwf.owned_live, hbor, ?_⟩
  rw [List.all_eq_true]
  intro e he
  have hpre := List.all_eq_true.mp hwf.bound e he
  rw [decide_eq_true_eq] at hpre ⊢
  rcases hpre with hb | hb
  · left
    rw [Invocation.multiReferenceCount_eq_referenceCount_of_nodup hwf.owned_nodup e.1]
    exact hb
  · right
    exact hb

theorem Invocation.acquire_multiSafe {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.MultiSafe S s)
    (hlive : s.heap.live o = true) :
    Invocation.MultiSafe S (s.acquire o) := by
  have hheapWF : s.heap.WellFormed S := hsafe.1
  have herr : s.exceptionRefsLive := hsafe.2.1
  have hownlive : s.owned.all (fun x => s.heap.live x) = true := hsafe.2.2.1
  have hbor : BorrowInvariant s := hsafe.2.2.2.1
  have hbound : s.heap.all
      (fun e => decide (s.referenceCountMulti e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true)) = true := hsafe.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hheapWF.incRef
  · refine Invocation.exceptionRefsLive_congr (s := s) (t := s.acquire o) rfl ?_ herr
    intro x _
    exact Heap.live_incRef s.heap o x
  · unfold Invocation.acquire
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Heap.live_incRef]
      exact hlive
    · rw [Heap.live_incRef]
      exact List.all_eq_true.mp hownlive x hx
  · refine ⟨?_, ?_, ?_⟩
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
  · show (s.heap.incRef o).all
        (fun c => decide ((s.acquire o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
          c.2.immortal = true)) = true
    rw [Heap.incRef, Heap.all_modify_of_nodup s.heap o
      (fun e => { e with refcnt := e.refcnt + 1 })
      (fun c => decide ((s.acquire o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
        c.2.immortal = true)) hheapWF.objects_nodup]
    rw [List.all_eq_true]
    intro e he
    have hpre := List.all_eq_true.mp hbound e he
    rw [decide_eq_true_eq] at hpre
    by_cases heo : e.1 = o
    · rw [if_pos heo, decide_eq_true_eq]
      rcases hpre with hb | hb
      · left
        rw [Invocation.referenceCountMulti_acquire, if_pos heo]
        show s.referenceCountMulti e.1 + 1 ≤ e.2.refcnt + 1
        omega
      · right
        simpa using hb
    · rw [if_neg heo, decide_eq_true_eq]
      rcases hpre with hb | hb
      · left
        rw [Invocation.referenceCountMulti_acquire, if_neg heo, Nat.add_zero]
        exact hb
      · right
        exact hb

/-- Discharge one owned occurrence of `o`, removing the first copy from the
owned list. -/
def Invocation.releaseOne (s : Invocation) (o : ObjId) : Invocation :=
  { heap := s.heap.dropEdge o
    owned := List.removeFirstOwned s.owned o
    borrowed := s.borrowed
    err := s.err
    buffers := s.buffers }

theorem Invocation.multiplicity_releaseOne {s : Invocation} {o : ObjId}
    (hown : o ∈ s.owned) :
    (s.releaseOne o).multiplicity o = s.multiplicity o - 1 := by
  have h1 : (s.releaseOne o).multiplicity o =
      (s.owned.removeFirstOwned o).occurs o := by
    unfold Invocation.releaseOne Invocation.multiplicity
    rfl
  rw [h1, Invocation.multiplicity_eq_occurs, List.occurs_removeFirstOwned hown]

theorem Invocation.referenceCountMulti_releaseOne_le {s : Invocation} {o : ObjId}
    (hown : o ∈ s.owned) (x : ObjId) :
    (s.releaseOne o).referenceCountMulti x ≤ s.referenceCountMulti x := by
  have hmulti : (s.releaseOne o).multiplicity x =
      (s.owned.removeFirstOwned o).occurs x := by
    unfold Invocation.releaseOne Invocation.multiplicity
    rfl
  unfold Invocation.referenceCountMulti
  rw [hmulti, Invocation.multiplicity_eq_occurs]
  change (s.heap.dropEdge o).edgeCount x +
      (s.owned.removeFirstOwned o).occurs x ≤
    s.heap.edgeCount x + s.owned.occurs x
  have hle := Heap.edgeCount_dropEdge_le s.heap o x
  by_cases hx : x = o
  · subst hx
    rw [List.occurs_removeFirstOwned hown]
    omega
  · rw [List.occurs_removeFirstOwned_of_ne hx]
    omega

theorem Heap.live_dropEdge_self {h : Heap} {o : ObjId} {e : HeapObject}
    (hl : h.lookup o = some e) (hbig : 2 ≤ e.refcnt ∨ e.immortal = true) :
    (h.dropEdge o).live o = true := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
    exact Heap.live_of_mem (Heap.mem_of_lookup hl)
  · rw [if_neg himm]
    rcases hbig with h2 | hb
    · have hnot : ¬ e.refcnt ≤ 1 := by omega
      rw [if_neg hnot]
      unfold Heap.decRef
      rw [Heap.live_modify]
      exact Heap.live_of_mem (Heap.mem_of_lookup hl)
    · exact absurd hb himm

theorem Invocation.releaseOne_multiSafe {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.MultiSafe S s) (hown : o ∈ s.owned) (herr : o ∉ s.errRefs) :
    Invocation.MultiSafe S (s.releaseOne o) := by
  have hheapWF : s.heap.WellFormed S := hsafe.1
  have herrLive : s.exceptionRefsLive := hsafe.2.1
  have hownlive : s.owned.all (fun x => s.heap.live x) = true := hsafe.2.2.1
  have hbor : BorrowInvariant s := hsafe.2.2.2.1
  have hbound : s.heap.all
      (fun e => decide (s.referenceCountMulti e.1 ≤ e.2.refcnt ∨
        e.2.immortal = true)) = true := hsafe.2.2.2.2
  have hnotbor : o ∉ s.borrowed := hbor.not_mem_borrowed_of_mem_owned hown
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (s.heap.dropEdge o).WellFormed S
    simp only [Heap.dropEdge]
    cases hl : s.heap.lookup o with
    | none => dsimp only; exact hheapWF
    | some e =>
        dsimp only
        by_cases himm : e.immortal = true
        · rw [if_pos himm]; exact hheapWF
        · rw [if_neg himm]
          by_cases hc : e.refcnt ≤ 1
          · rw [if_pos hc]
            refine Heap.WellFormed.eraseId hheapWF ?_ ?_
            · intro e' hl'
              rw [hl] at hl'
              injection hl' with h
              subst h
              simpa using himm
            · have hb := List.all_eq_true.mp hbound (o, e) (Heap.mem_of_lookup hl)
              dsimp only at hb
              rw [decide_eq_true_eq] at hb
              have hpos : 0 < s.multiplicity o := by
                rw [Invocation.multiplicity_eq_occurs]
                exact List.occurs_pos_of_mem hown
              rcases hb with hb | hb
              · rw [Invocation.referenceCountMulti] at hb
                omega
              · exact absurd hb himm
          · rw [if_neg hc]
            refine Heap.WellFormed.decRef hheapWF ?_
            rw [hl]
            left
            omega
  · refine Invocation.exceptionRefsLive_congr (s := s) (t := s.releaseOne o) rfl ?_
      herrLive
    intro x hx
    have hxo : x ≠ o := fun h => herr (h ▸ hx)
    exact Heap.live_dropEdge_of_ne s.heap hxo
  · show (List.removeFirstOwned s.owned o).all
        (fun x => (s.heap.dropEdge o).live x) = true
    rw [List.all_eq_true]
    intro x hx
    have hxmem : x ∈ s.owned := List.mem_removeFirstOwned_subset hx
    by_cases hxo : x = o
    · have hmult' : 1 < s.owned.occurs o :=
        List.one_lt_occurs_of_mem_removeFirstOwned (hxo ▸ hx)
      have hmult : 1 < s.multiplicity x := by
        rw [Invocation.multiplicity_eq_occurs, hxo]
        exact hmult'
      have hliveOld : s.heap.live x = true :=
        List.all_eq_true.mp hownlive x hxmem
      cases hl : s.heap.lookup x with
      | none =>
          simp [Heap.live, hl] at hliveOld
      | some e =>
          have hpre := List.all_eq_true.mp hbound (x, e) (Heap.mem_of_lookup hl)
          dsimp only at hpre
          rw [decide_eq_true_eq] at hpre
          rw [hxo] at hl
          rw [hxo]
          apply Heap.live_dropEdge_self hl
          rcases hpre with hb | hb
          · left
            rw [Invocation.referenceCountMulti] at hb
            omega
          · right
            exact hb
    · rw [Heap.live_dropEdge_of_ne s.heap hxo]
      exact List.all_eq_true.mp hownlive x hxmem
  · refine ⟨?_, ?_, ?_⟩
    · exact hbor.borrowed_nodup
    · show s.borrowed.all (fun x => (s.heap.dropEdge o).live x) = true
      rw [List.all_eq_true]
      intro x hx
      have hxo : x ≠ o := fun h => hnotbor (h ▸ hx)
      rw [Heap.live_dropEdge_of_ne s.heap hxo]
      exact List.all_eq_true.mp hbor.borrowed_live x hx
    · show (List.removeFirstOwned s.owned o).all
          (fun x => decide (x ∉ s.borrowed)) = true
      rw [List.all_eq_true]
      intro x hx
      rw [decide_eq_true_eq]
      exact hbor.not_mem_borrowed_of_mem_owned
        (List.mem_removeFirstOwned_subset hx)
  · show (s.heap.dropEdge o).all
        (fun c => decide ((s.releaseOne o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
          c.2.immortal = true)) = true
    simp only [Heap.dropEdge]
    cases hl : s.heap.lookup o with
    | none =>
        dsimp only
        rw [List.all_eq_true]
        intro c hc
        have hpre := List.all_eq_true.mp hbound c hc
        rw [decide_eq_true_eq] at hpre ⊢
        rcases hpre with hb | hb
        · exact Or.inl
            (Nat.le_trans (Invocation.referenceCountMulti_releaseOne_le hown c.1) hb)
        · exact Or.inr hb
    | some e =>
        dsimp only
        by_cases himm : e.immortal = true
        · rw [if_pos himm]
          rw [List.all_eq_true]
          intro c hc
          have hpre := List.all_eq_true.mp hbound c hc
          rw [decide_eq_true_eq] at hpre ⊢
          rcases hpre with hb | hb
          · exact Or.inl
              (Nat.le_trans (Invocation.referenceCountMulti_releaseOne_le hown c.1) hb)
          · exact Or.inr hb
        · rw [if_neg himm]
          by_cases hc : e.refcnt ≤ 1
          · rw [if_pos hc]
            refine Heap.all_erase_of_all s.heap o (fun c => decide
              ((s.releaseOne o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
                c.2.immortal = true)) ?_
            rw [List.all_eq_true]
            intro c hc_mem
            rw [decide_eq_true_eq]
            have hpre := List.all_eq_true.mp hbound c hc_mem
            rw [decide_eq_true_eq] at hpre
            rcases hpre with hb | hb
            · exact Or.inl
                (Nat.le_trans (Invocation.referenceCountMulti_releaseOne_le hown c.1) hb)
            · exact Or.inr hb
          · rw [if_neg hc]
            have hdrop : s.heap.dropEdge o = s.heap.decRef o := by
              simp only [Heap.dropEdge, hl, if_neg himm, if_neg hc]
            show (s.heap.decRef o).all (fun c => decide
              ((s.releaseOne o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
                c.2.immortal = true)) = true
            unfold Heap.decRef
            rw [Heap.all_modify_of_nodup s.heap o
              (fun e => { e with refcnt := e.refcnt - 1 })
              (fun c => decide
                ((s.releaseOne o).referenceCountMulti c.1 ≤ c.2.refcnt ∨
                  c.2.immortal = true)) hheapWF.objects_nodup]
            rw [List.all_eq_true]
            intro c hc_mem
            have hpre := List.all_eq_true.mp hbound c hc_mem
            rw [decide_eq_true_eq] at hpre
            by_cases hco : c.1 = o
            · rw [if_pos hco, decide_eq_true_eq]
              rcases hpre with hb | hb
              · left
                have hnewedge : (s.releaseOne o).heap.edgeCount c.1 =
                    s.heap.edgeCount c.1 := by
                  show (s.heap.dropEdge o).edgeCount c.1 = s.heap.edgeCount c.1
                  rw [hdrop]
                  unfold Heap.decRef
                  exact Heap.edgeCount_modify_of_obj
                    (f := fun e => { e with refcnt := e.refcnt - 1 })
                    (fun e => rfl) c.1
                have hmultnew : (s.releaseOne o).multiplicity c.1 =
                    s.multiplicity c.1 - 1 := by
                  rw [hco]
                  exact Invocation.multiplicity_releaseOne hown
                have hpos : 0 < s.multiplicity c.1 := by
                  rw [hco, Invocation.multiplicity_eq_occurs]
                  exact List.occurs_pos_of_mem hown
                rw [Invocation.referenceCountMulti, hnewedge, hmultnew]
                change s.heap.edgeCount c.1 + (s.multiplicity c.1 - 1) ≤
                  c.2.refcnt - 1
                rw [Invocation.referenceCountMulti] at hb
                omega
              · right
                simpa using hb
            · rw [if_neg hco, decide_eq_true_eq]
              rcases hpre with hb | hb
              · exact Or.inl
                  (Nat.le_trans (Invocation.referenceCountMulti_releaseOne_le hown c.1) hb)
              · exact Or.inr hb

theorem Invocation.releaseOne_eq_release_of_nodup {s : Invocation} {o : ObjId}
    (hnd : s.owned.Nodup) : s.releaseOne o = s.release o := by
  unfold Invocation.releaseOne Invocation.release
  rw [List.removeFirstOwned_eq_removeId_of_nodup hnd]

theorem Invocation.acquire_duplicate_multiSafe {S : Singletons} {s : Invocation}
    {o : ObjId} (hsafe : Invocation.MultiSafe S s) (hlive : s.heap.live o = true) :
    Invocation.MultiSafe S ((s.acquire o).acquire o) := by
  have hlive' : (s.acquire o).heap.live o = true := by
    show (s.heap.incRef o).live o = true
    rw [Heap.live_incRef]
    exact hlive
  exact Invocation.acquire_multiSafe (Invocation.acquire_multiSafe hsafe hlive) hlive'

end Zjson.CPython
