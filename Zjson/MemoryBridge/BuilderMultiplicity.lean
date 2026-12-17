/-
Multiplicity-aware model of the shipped fused-builder cache, stack and root
ownership steps.

`retainCached` increments an ordinary object's reference count and takes a
saturated immortal lane without a heap write; `pushCached`, `rememberKey`,
`deinit`, `releaseRange` and the dict-pair cleanup each discharge or retain
one occurrence.  This module connects those steps to `Invocation.MultiSafe`
and `Invocation.releaseOne`.

The Safe-only dict-insert wall is retained: `DictRefs.dictSource_pair_success`,
`dictSource_pair_replace`, `dictSourceLoop_ok` and `dictSourceLoop_fail` stay
under old `Invocation.Safe`, and no full `newDictFromRefs` insert-step theorem
under `MultiSafe` is claimed here.
-/
import Zjson.CPython.Multiplicity
import Zjson.CPython.Api
import Zjson.CPython.MultiRelease
import Zjson.CPython.Ownership

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.CPython

private theorem list_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem list_occurs_singleton (a o : ObjId) :
    ([a] : List ObjId).occurs o = if a = o then 1 else 0 := by
  rw [List.occurs_cons]
  simp [List.occurs]

private theorem list_mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hmem : o ∈ l
  · exact hmem
  · have hz := List.occurs_eq_zero_of_not_mem hmem
    omega

private theorem list_mem_removeFirstOwned_of_mem_of_ne {l : List ObjId} {k v : ObjId}
    (hv : v ∈ l) (hne : v ≠ k) : v ∈ l.removeFirstOwned k := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hak : a = k
      · rw [if_pos hak]
        rcases List.mem_cons.mp hv with h | h
        · exact absurd (h.trans hak) hne
        · exact h
      · rw [if_neg hak]
        rcases List.mem_cons.mp hv with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem Invocation.owned_occurs_releaseOne (s : Invocation) (a o : ObjId)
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

/-- The `retainCached` model: lookup the cell; an immortal object takes the
saturated lane (owned occurrence added, borrow removed, no heap count write);
an ordinary live object is acquired; a missing object is unchanged. -/
def Invocation.retainCachedModel (s : Invocation) (o : ObjId) : Invocation :=
  match s.heap.lookup o with
  | none => s
  | some e =>
      if e.immortal = true then
        { s with owned := o :: s.owned, borrowed := List.removeId s.borrowed o }
      else
        s.acquire o

private theorem Invocation.retainCachedModel_owned_occurs {s : Invocation} {k o : ObjId}
    (hlive : s.heap.live k = true) :
    (s.retainCachedModel k).owned.occurs o =
      s.owned.occurs o + (if o = k then 1 else 0) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none =>
      have hlive' : s.heap.live k = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega
      · simp only [himm, if_false]
        change (s.acquire k).owned.occurs o = _
        unfold Invocation.acquire
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega

theorem retainCachedModel_multiSafe {S : Singletons} {s : Invocation} {o : ObjId}
    (hsafe : Invocation.MultiSafe S s) (hlive : s.heap.live o = true) :
    Invocation.MultiSafe S (s.retainCachedModel o) ∧
      (s.retainCachedModel o).owned.occurs o = s.owned.occurs o + 1 := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      have hlive' : s.heap.live o = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        have hm : Invocation.MultiSafe S
            { s with owned := o :: s.owned, borrowed := List.removeId s.borrowed o } := by
          rcases hsafe with ⟨hheapWF, herrLive, hownLive, hbor, hbound⟩
          rcases hbor with ⟨hborNodup, hborLive, hdisj⟩
          refine ⟨hheapWF, herrLive, ?_, ?_, ?_⟩
          · simpa [List.all_cons, hlive, hownLive]
          · refine ⟨?_, ?_, ?_⟩
            · exact List.nodup_filter _ hborNodup
            · rw [List.all_eq_true]
              intro x hx
              have hx' : x ∈ s.borrowed := (List.mem_filter.mp hx).1
              exact List.all_eq_true.mp hborLive x hx'
            · rw [List.all_eq_true]
              intro x hx
              rw [decide_eq_true_eq]
              intro hxrm
              rcases List.mem_cons.mp hx with rfl | hxold
              · have hbad := (List.mem_filter.mp hxrm).2
                simp [List.removeId] at hbad
              · have hnot := List.all_eq_true.mp hdisj x hxold
                rw [decide_eq_true_eq] at hnot
                exact hnot (List.mem_filter.mp hxrm).1
          · rw [List.all_eq_true]
            intro c hc
            rw [decide_eq_true_eq]
            have hpre := List.all_eq_true.mp hbound c hc
            rw [decide_eq_true_eq] at hpre
            obtain ⟨i, obj⟩ := c
            by_cases hio : i = o
            · subst hio
              right
              have hlook_o : s.heap.lookup i = some obj :=
                Heap.lookup_eq_some_of_mem hheapWF.objects_nodup hc
              have hobj : obj = e := by
                rw [hl] at hlook_o
                exact (Option.some.inj hlook_o).symm
              rw [hobj]
              exact himm
            · let t : Invocation := { s with owned := o :: s.owned, borrowed := List.removeId s.borrowed o }
              have hmult : t.multiplicity i = s.multiplicity i := by
                unfold Invocation.multiplicity
                change ((o :: s.owned).filter (fun x => decide (x = i))).length =
                  (s.owned.filter (fun x => decide (x = i))).length
                have hne : ¬ decide (o = i) = true := by
                  rw [decide_eq_true_eq]
                  intro h
                  exact hio h.symm
                rw [List.filter_cons_of_neg (p := fun x => decide (x = i)) hne]
              have hrc : t.referenceCountMulti i = s.referenceCountMulti i := by
                unfold Invocation.referenceCountMulti
                rw [hmult]
              rw [hrc]
              rcases hpre with hle | himm2
              · exact Or.inl hle
              · exact Or.inr himm2
        refine ⟨hm, ?_⟩
        change (o :: s.owned).occurs o = s.owned.occurs o + 1
        rw [List.occurs_cons, if_pos rfl]
        omega
      · simp only [himm, if_false]
        refine ⟨Invocation.acquire_multiSafe hsafe hlive, ?_⟩
        have hm := Invocation.multiplicity_acquire s o o
        simpa [Invocation.multiplicity, List.occurs] using hm

/-- The builder's live ownership lists: invocation state, cache, stack slots
and an optional root. -/
structure FusedRefs where
  inv : Invocation
  cache : List ObjId
  stack : List (Option ObjId)
  root : Option ObjId
deriving Repr

def FusedRefs.stackIds (f : FusedRefs) : List ObjId :=
  f.stack.filterMap id

def FusedRefs.deinitIds (f : FusedRefs) : List ObjId :=
  f.stackIds ++ f.root.toList ++ f.cache

/-- The number of occurrences of `o` in the optional root slot. -/
def rootOccurs (root : Option ObjId) (o : ObjId) : Nat :=
  root.toList.occurs o

/-- Every tracked cache/stack/root occurrence is backed by an owned occurrence
in the invocation. -/
def FusedRefs.OwnedBound (f : FusedRefs) : Prop :=
  ∀ o, f.cache.occurs o + f.stackIds.occurs o + rootOccurs f.root o ≤
    f.inv.owned.occurs o

def FusedRefs.Valid (S : Singletons) (f : FusedRefs) : Prop :=
  Invocation.MultiSafe S f.inv ∧ f.OwnedBound

def FusedRefs.pushStack (f : FusedRefs) (k : ObjId) : FusedRefs :=
  { f with inv := f.inv.retainCachedModel k, stack := f.stack ++ [some k] }

def FusedRefs.pushRoot (f : FusedRefs) (k : ObjId) : FusedRefs :=
  { f with inv := f.inv.retainCachedModel k, root := some k }

def FusedRefs.remember (f : FusedRefs) (k : ObjId) : FusedRefs :=
  { f with inv := f.inv.retainCachedModel k, cache := k :: f.cache }

private theorem rootOccurs_none (o : ObjId) : rootOccurs none o = 0 := by
  simp [rootOccurs, List.occurs]

private theorem rootOccurs_some (k o : ObjId) :
    rootOccurs (some k) o = if k = o then 1 else 0 := by
  unfold rootOccurs
  change ([k] : List ObjId).occurs o = _
  exact list_occurs_singleton k o

private theorem rootOccurs_le_one (root : Option ObjId) (o : ObjId) :
    rootOccurs root o ≤ 1 := by
  cases root with
  | none => simp [rootOccurs_none]
  | some k =>
      rw [rootOccurs_some]
      split <;> omega

theorem pushStack_multiSafe {S : Singletons} {f : FusedRefs} {k : ObjId}
    (hv : f.Valid S) (hlive : f.inv.heap.live k = true) :
    (f.pushStack k).Valid S ∧
      (f.pushStack k).inv.owned.occurs k = f.inv.owned.occurs k + 1 := by
  rcases hv with ⟨hmulti, hbound⟩
  have hret := retainCachedModel_multiSafe hmulti hlive
  refine ⟨⟨hret.1, ?_⟩, ?_⟩
  · unfold FusedRefs.OwnedBound
    intro o
    have hstack : (f.stack ++ [some k]).filterMap id = f.stackIds ++ [k] := by
      simp [FusedRefs.stackIds, List.filterMap_append]
    change f.cache.occurs o +
        ((f.stack ++ [some k]).filterMap id).occurs o + rootOccurs f.root o ≤
      (f.inv.retainCachedModel k).owned.occurs o
    rw [hstack, list_occurs_append, list_occurs_singleton,
      Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := o) hlive]
    have hb := hbound o
    by_cases hko : k = o
    · have hok : o = k := hko.symm
      rw [if_pos hko, if_pos hok]
      omega
    · have hok : ¬ o = k := fun hh => hko hh.symm
      rw [if_neg hko, if_neg hok]
      omega
  · change (f.inv.retainCachedModel k).owned.occurs k = f.inv.owned.occurs k + 1
    rw [Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := k) hlive]
    simp

theorem pushRoot_multiSafe {S : Singletons} {f : FusedRefs} {k : ObjId}
    (hv : f.Valid S) (hlive : f.inv.heap.live k = true) :
    (f.pushRoot k).Valid S ∧
      (f.pushRoot k).inv.owned.occurs k = f.inv.owned.occurs k + 1 := by
  rcases hv with ⟨hmulti, hbound⟩
  have hret := retainCachedModel_multiSafe hmulti hlive
  refine ⟨⟨hret.1, ?_⟩, ?_⟩
  · unfold FusedRefs.OwnedBound
    intro o
    change f.cache.occurs o + f.stackIds.occurs o + rootOccurs (some k) o ≤
      (f.inv.retainCachedModel k).owned.occurs o
    rw [rootOccurs_some, Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := o) hlive]
    have hb := hbound o
    have hrootle := rootOccurs_le_one f.root o
    by_cases hko : k = o
    · have hok : o = k := hko.symm
      rw [if_pos hko, if_pos hok]
      omega
    · have hok : ¬ o = k := fun hh => hko hh.symm
      rw [if_neg hko, if_neg hok]
      omega
  · change (f.inv.retainCachedModel k).owned.occurs k = f.inv.owned.occurs k + 1
    rw [Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := k) hlive]
    simp

theorem remember_multiSafe {S : Singletons} {f : FusedRefs} {k : ObjId}
    (hv : f.Valid S) (hlive : f.inv.heap.live k = true) :
    (f.remember k).Valid S ∧
      (f.remember k).inv.owned.occurs k = f.inv.owned.occurs k + 1 := by
  rcases hv with ⟨hmulti, hbound⟩
  have hret := retainCachedModel_multiSafe hmulti hlive
  refine ⟨⟨hret.1, ?_⟩, ?_⟩
  · unfold FusedRefs.OwnedBound
    intro o
    change (k :: f.cache).occurs o + f.stackIds.occurs o + rootOccurs f.root o ≤
      (f.inv.retainCachedModel k).owned.occurs o
    rw [List.occurs_cons, Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := o) hlive]
    have hb := hbound o
    by_cases hko : k = o
    · have hok : o = k := hko.symm
      rw [if_pos hko, if_pos hok]
      omega
    · have hok : ¬ o = k := fun hh => hko hh.symm
      rw [if_neg hko, if_neg hok]
      omega
  · change (f.inv.retainCachedModel k).owned.occurs k = f.inv.owned.occurs k + 1
    rw [Invocation.retainCachedModel_owned_occurs (s := f.inv) (k := k) (o := k) hlive]
    simp

theorem pushStack_of_cached_duplicate {S : Singletons} {f : FusedRefs} {k : ObjId}
    (hv : f.Valid S) (hk : k ∈ f.cache) :
    2 ≤ (f.pushStack k).inv.owned.occurs k := by
  rcases hv with ⟨hmulti, hbound⟩
  have hkpos : 0 < f.cache.occurs k := List.occurs_pos_of_mem hk
  have hbk := hbound k
  have hownpos : 0 < f.inv.owned.occurs k := by omega
  have hmemOwn : k ∈ f.inv.owned := list_mem_of_occurs_pos hownpos
  have hliveAll : f.inv.owned.all (fun o => f.inv.heap.live o) = true :=
    hmulti.2.2.1
  have hlive : f.inv.heap.live k = true :=
    List.all_eq_true.mp hliveAll k hmemOwn
  have hret := retainCachedModel_multiSafe hmulti hlive
  have hocc := hret.2
  change 2 ≤ (f.inv.retainCachedModel k).owned.occurs k
  omega

/-- Release each listed id once, in order. -/
def releaseOneAll (s : Invocation) (ids : List ObjId) : Invocation :=
  ids.foldl (fun acc o => acc.releaseOne o) s

private theorem releaseOneAll_aux {S : Singletons} {s : Invocation} {ids : List ObjId}
    (hsafe : Invocation.MultiSafe S s)
    (hcount : ∀ o, ids.occurs o ≤ s.owned.occurs o)
    (herr : ∀ o ∈ ids, o ∉ s.errRefs) :
    Invocation.MultiSafe S (releaseOneAll s ids) ∧
      (∀ o, (releaseOneAll s ids).owned.occurs o = s.owned.occurs o - ids.occurs o) ∧
      (releaseOneAll s ids).err = s.err := by
  induction ids generalizing s with
  | nil =>
      change Invocation.MultiSafe S s ∧
        (∀ o, s.owned.occurs o = s.owned.occurs o - ([] : List ObjId).occurs o) ∧
        s.err = s.err
      refine ⟨hsafe, ?_, rfl⟩
      intro o
      simp [List.occurs]
  | cons a rest ih =>
      have hcount_cons : ∀ o,
          (if a = o then (1 : Nat) else 0) + rest.occurs o ≤ s.owned.occurs o := by
        intro o
        have hc := hcount o
        rw [List.occurs_cons a rest o] at hc
        exact hc
      have ha_occ : 0 < s.owned.occurs a := by
        have hc := hcount a
        rw [List.occurs_cons a rest a, if_pos rfl] at hc
        omega
      have hmem : a ∈ s.owned := list_mem_of_occurs_pos ha_occ
      have herrA : a ∉ s.errRefs := herr a (by simp)
      have hsafe1 := Invocation.releaseOne_multiSafe hsafe hmem herrA
      have hcount1 : ∀ o, rest.occurs o ≤ (s.releaseOne a).owned.occurs o := by
        intro o
        have hrel := Invocation.owned_occurs_releaseOne s a o hmem
        have hc := hcount_cons o
        rw [hrel]
        by_cases h : a = o
        · rw [if_pos h] at hc ⊢
          omega
        · rw [if_neg h] at hc ⊢
          omega
      have herrRest : ∀ o ∈ rest, o ∉ (s.releaseOne a).errRefs := by
        intro o ho hoerr
        have hmemrest : o ∈ a :: rest := List.mem_cons.mpr (Or.inr ho)
        exact herr o hmemrest
          (by simpa [Invocation.releaseOne, Invocation.errRefs] using hoerr)
      have ih' := ih hsafe1 hcount1 herrRest
      have hfold : releaseOneAll s (a :: rest) =
          releaseOneAll (s.releaseOne a) rest := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hfold]
        exact ih'.1
      · intro o
        rw [hfold, ih'.2.1 o]
        have hrel := Invocation.owned_occurs_releaseOne s a o hmem
        have hoccCons := List.occurs_cons a rest o
        rw [hrel, hoccCons]
        by_cases h : a = o
        · rw [if_pos h] at *
          omega
        · rw [if_neg h] at *
          omega
      · rw [hfold, ih'.2.2]
        rfl

theorem releaseOneAll_multiSafe {S : Singletons} {s : Invocation} {ids : List ObjId}
    (hsafe : Invocation.MultiSafe S s)
    (hcount : ∀ o, ids.occurs o ≤ s.owned.occurs o)
    (herr : ∀ o ∈ ids, o ∉ s.errRefs) :
    Invocation.MultiSafe S (releaseOneAll s ids) ∧
      (∀ o, (releaseOneAll s ids).owned.occurs o = s.owned.occurs o - ids.occurs o) ∧
      (releaseOneAll s ids).err = s.err :=
  releaseOneAll_aux hsafe hcount herr

/-- The `releaseRange` corollary over the stack's id list. -/
theorem releaseRange_multiSafe {S : Singletons} {f : FusedRefs}
    (hv : f.Valid S)
    (herr : ∀ o ∈ f.stackIds, o ∉ f.inv.errRefs) :
    Invocation.MultiSafe S (releaseOneAll f.inv f.stackIds) ∧
      (∀ o, (releaseOneAll f.inv f.stackIds).owned.occurs o =
        f.inv.owned.occurs o - f.stackIds.occurs o) := by
  rcases hv with ⟨hmulti, hbound⟩
  have hcount : ∀ o, f.stackIds.occurs o ≤ f.inv.owned.occurs o := by
    intro o
    have hb := hbound o
    omega
  have h := releaseOneAll_multiSafe hmulti hcount herr
  exact ⟨h.1, h.2.1⟩

/-- `Fused.deinit`: discharge every tracked cache/stack/root occurrence once. -/
theorem deinit_multiSafe {S : Singletons} {f : FusedRefs}
    (hv : f.Valid S)
    (herr : ∀ o ∈ f.deinitIds, o ∉ f.inv.errRefs) :
    Invocation.MultiSafe S (releaseOneAll f.inv f.deinitIds) ∧
      (∀ o, (releaseOneAll f.inv f.deinitIds).owned.occurs o =
        f.inv.owned.occurs o - f.deinitIds.occurs o) := by
  rcases hv with ⟨hmulti, hbound⟩
  have hcount : ∀ o, f.deinitIds.occurs o ≤ f.inv.owned.occurs o := by
    intro o
    have hb := hbound o
    have hocc : f.deinitIds.occurs o =
        f.stackIds.occurs o + rootOccurs f.root o + f.cache.occurs o := by
      unfold FusedRefs.deinitIds
      rw [list_occurs_append, list_occurs_append]
      unfold rootOccurs
      omega
    rw [hocc]
    omega
  have h := releaseOneAll_multiSafe hmulti hcount herr
  exact ⟨h.1, h.2.1⟩

/-- `newDictFromRefs`'s pair cleanup: the key and distinct value temporaries
each lose exactly one owned occurrence while `MultiSafe` is preserved. -/
theorem dictPair_cleanup_multiSafe {S : Singletons} {s : Invocation}
    {k v : ObjId}
    (hsafe : Invocation.MultiSafe S s) (hk : k ∈ s.owned) (hv : v ∈ s.owned)
    (hne : k ≠ v) (hke : k ∉ s.errRefs) (hve : v ∉ s.errRefs) :
    Invocation.MultiSafe S ((s.releaseOne k).releaseOne v) ∧
      ((s.releaseOne k).releaseOne v).owned.occurs k = s.owned.occurs k - 1 ∧
      ((s.releaseOne k).releaseOne v).owned.occurs v = s.owned.occurs v - 1 := by
  have hsafe1 := Invocation.releaseOne_multiSafe hsafe hk hke
  have hvne : v ≠ k := fun h => hne h.symm
  have hv1 : v ∈ (s.releaseOne k).owned :=
    list_mem_removeFirstOwned_of_mem_of_ne hv hvne
  have hve1 : v ∉ (s.releaseOne k).errRefs := by
    simpa [Invocation.releaseOne, Invocation.errRefs] using hve
  have hsafe2 := Invocation.releaseOne_multiSafe hsafe1 hv1 hve1
  refine ⟨hsafe2, ?_, ?_⟩
  · have hrel2 := Invocation.owned_occurs_releaseOne (s.releaseOne k) v k hv1
    have hrel1 := Invocation.owned_occurs_releaseOne s k k hk
    rw [hrel2]
    by_cases h : v = k
    · exact absurd h hvne
    · rw [if_neg h]
      -- first release effect on k
      have h1 : (s.releaseOne k).owned.occurs k = s.owned.occurs k - 1 := by
        rw [hrel1]
        simp
      rw [h1]
      omega
  · have hrel2 := Invocation.owned_occurs_releaseOne (s.releaseOne k) v v hv1
    have hrel1 := Invocation.owned_occurs_releaseOne s k v hk
    rw [hrel2]
    rw [if_pos rfl]
    rw [hrel1]
    have hkne : ¬ (k = v) := hne
    rw [if_neg hkne]
    omega

end Zjson.CPython
