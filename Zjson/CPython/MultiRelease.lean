/-
Multiplicity-aware C3 release contracts and exact one-occurrence walls.

The shipped `Py_DecRef` and `PyBuffer_Release` discharge one reference, while
the existing C3 `decRef` and `bufferRelease` posts use `Invocation.release`,
which removes every owned occurrence of the id.  The contracts below are the
one-occurrence versions built on `Invocation.releaseOne`; the wall theorems
show that the old contracts cannot express the shipped one-reference step.
-/
import Zjson.CPython.Multiplicity
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.CPython

open LeanLLVM.JSON

/-- One occurrence helper: a list with at most one occurrence of `o` has the
same `removeFirstOwned` and `removeId` result. -/
theorem List.removeFirstOwned_eq_removeId_of_occurs_le_one {l : List ObjId} {o : ObjId}
    (h : l.occurs o ≤ 1) : l.removeFirstOwned o = List.removeId l o := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        have hrest0 : rest.occurs o = 0 := by
          rw [List.occurs_cons a rest o, if_pos hao] at h
          omega
        have hnot : o ∉ rest := by
          intro hm
          have hpos := List.occurs_pos_of_mem hm
          omega
        unfold List.removeId
        have hfalse : ¬ decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          intro hne
          exact hne hao
        rw [List.filter_cons_of_neg (p := fun x => decide (x ≠ o)) hfalse]
        exact (List.filter_ne_eq_self_of_not_mem hnot).symm
      · rw [if_neg hao]
        have hrestle : rest.occurs o ≤ 1 := by
          rw [List.occurs_cons a rest o, if_neg hao] at h
          omega
        unfold List.removeId
        have htrue : decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          exact hao
        rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ o)) htrue]
        show a :: List.removeFirstOwned rest o = a :: List.removeId rest o
        exact congrArg (List.cons a) (ih hrestle)

/-- `Py_DecRef` discharging exactly one owned occurrence. -/
def decRefOne (E : Env) : Contract where
  shape := (decRef E).shape
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o)] => o ∈ s.owned ∧ o ∉ s.errRefs
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o)] => r = .null ∧ t = s.releaseOne o
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

/-- `PyBuffer_Release` discharging exactly one owned occurrence of the token. -/
def bufferReleaseOne (E : Env) : Contract where
  shape := (bufferRelease E).shape
  hyp := True
  pre := fun _ a => match a with
    | [.num _] => True
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _] => ∃ o, o ∈ s.owned ∧ o ∉ s.errRefs ∧ r = .null ∧ t = s.releaseOne o
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

theorem decRefOne_post_multiSafe {S : Singletons} {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : Args} {t : Invocation}
    (hsafe : Invocation.MultiSafe S s)
    (hpre : (decRefOne E).pre s [.obj (some o)])
    (hpost : (decRefOne E).postOk s [.obj (some o)] r out t) :
    Invocation.MultiSafe S t ∧ t = s.releaseOne o ∧
      t.owned.occurs o = s.owned.occurs o - 1 := by
  have hpre' : o ∈ s.owned ∧ o ∉ s.errRefs := by
    simpa [decRefOne] using hpre
  have hpost' : r = .null ∧ t = s.releaseOne o := by
    simpa [decRefOne] using hpost
  rcases hpre' with ⟨hown, herr⟩
  rcases hpost' with ⟨_, ht⟩
  subst ht
  refine ⟨Invocation.releaseOne_multiSafe hsafe hown herr, rfl, ?_⟩
  have hm := Invocation.multiplicity_releaseOne (s := s) (o := o) hown
  simpa [Invocation.multiplicity, List.occurs] using hm

theorem bufferReleaseOne_post_multiSafe {S : Singletons} {E : Env} {s : Invocation}
    {r : ApiResult} {out : Args} {t : Invocation}
    (hsafe : Invocation.MultiSafe S s)
    (hpost : (bufferReleaseOne E).postOk s [.num 0] r out t) :
    Invocation.MultiSafe S t ∧
      ∃ o, o ∈ s.owned ∧ o ∉ s.errRefs ∧ t = s.releaseOne o := by
  have hpost' : ∃ o, o ∈ s.owned ∧ o ∉ s.errRefs ∧ r = .null ∧
      t = s.releaseOne o := by
    simpa [bufferReleaseOne] using hpost
  rcases hpost' with ⟨o, hown, herr, _, ht⟩
  refine ⟨?_, o, hown, herr, ht⟩
  rw [ht]
  exact Invocation.releaseOne_multiSafe hsafe hown herr

theorem decRefOne_eq_decRef_of_nodup {E : Env} {s : Invocation}
    (hnd : s.owned.Nodup) :
    ∀ a r out t, (decRefOne E).postOk s a r out t ↔ (decRef E).postOk s a r out t := by
  intro a r out t
  cases a with
  | nil => simp [decRefOne, decRef]
  | cons a1 rest =>
      cases rest with
      | cons a2 rest2 => simp [decRefOne, decRef]
      | nil =>
          cases a1 with
          | num n => simp [decRefOne, decRef]
          | obj oo =>
              cases oo with
              | none => simp [decRefOne, decRef]
              | some o =>
                  simp only [decRefOne, decRef]
                  rw [Invocation.releaseOne_eq_release_of_nodup hnd]

theorem c3_decRef_not_oneOccurrence (E : Env) :
    ∃ s : Invocation, ∃ k : ObjId, (decRef E).pre s [.obj (some k)] ∧
      ¬ (decRef E).postOk s [.obj (some k)] .null [] (s.releaseOne k) := by
  let s : Invocation := { heap := [], owned := [0, 0], borrowed := [], err := none }
  refine ⟨s, 0, ?_, ?_⟩
  · show (0 : ObjId) ∈ s.owned ∧ (0 : ObjId) ∉ s.errRefs
    exact ⟨by simp [s], by simp [s, Invocation.errRefs]⟩
  · intro h
    have hrel : s.releaseOne 0 = s.release 0 := by
      unfold decRef at h
      exact h.2
    have hown := congrArg Invocation.owned hrel
    simp [s, Invocation.releaseOne, Invocation.release, List.removeFirstOwned,
      List.removeId] at hown

theorem c3_bufferRelease_not_oneOccurrence (E : Env) :
    ∃ s : Invocation, ∃ k : ObjId, k ∉ s.errRefs ∧
      ¬ (bufferRelease E).postOk s [.num 0] .null [] (s.releaseOne k) := by
  let s : Invocation := { heap := [], owned := [0, 0], borrowed := [], err := none }
  refine ⟨s, 0, ?_, ?_⟩
  · show (0 : ObjId) ∉ s.errRefs
    simp [s, Invocation.errRefs]
  · intro h
    unfold bufferRelease at h
    rcases h with ⟨o, ho, _, _, ht⟩
    have ho' : o = 0 := by
      have hm : o ∈ ([0, 0] : List ObjId) := by simpa [s] using ho
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with hm | hm <;> simp [hm]
    subst ho'
    have hown := congrArg Invocation.owned ht
    simp [s, Invocation.releaseOne, Invocation.release, List.removeFirstOwned,
      List.removeId] at hown

end Zjson.CPython
