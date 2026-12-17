/-
Exception-state laws: raising, clearing and restoring the active exception.

`raise`, `clearErr` and `restore` (in `Refcount.lean`) replace only the error
slot; the heap, the owned references and the borrows are untouched.  The laws
here show that the invocation invariant survives such a change when the new
error's value and traceback are live, that the slot's references are exactly
that value and traceback, and that the error-free slot references nothing.

The error slot is not counted by `referenceCount`; its references are enforced
live instead (C1 `exceptionRefsLive`), which is why the liveness view over
`errRefs` is the form the cleanup law consumes.
-/
import Zjson.CPython.Refcount

set_option autoImplicit false

namespace Zjson.CPython

/-- The error slot's liveness predicate is the quantified view over its
references: a present value and traceback must both be live. -/
theorem exceptionRefsLive_iff (s : Invocation) :
    s.exceptionRefsLive ↔ ∀ o, o ∈ s.errRefs → s.heap.live o = true := by
  cases h : s.err with
  | none =>
      simp [Invocation.exceptionRefsLive, Invocation.errRefs, h]
  | some e =>
      simp only [Invocation.exceptionRefsLive, Invocation.errRefs, h]
      cases hv : e.value with
      | none =>
          cases ht : e.traceback with
          | none =>
              simp
          | some t =>
              constructor
              · rintro ⟨-, hl⟩ o ho
                simp only [Option.toList_none, Option.toList_some,
                  List.nil_append, List.mem_singleton] at ho
                rw [ho]
                exact hl
              · intro hlive
                exact ⟨trivial, hlive t (by simp)⟩
      | some v =>
          cases ht : e.traceback with
          | none =>
              constructor
              · rintro ⟨hl, -⟩ o ho
                simp only [Option.toList_some, Option.toList_none,
                  List.append_nil, List.mem_singleton] at ho
                rw [ho]
                exact hl
              · intro hlive
                exact ⟨hlive v (by simp), trivial⟩
          | some t =>
              constructor
              · rintro ⟨hlv, hlt⟩ o ho
                simp only [Option.toList_some, List.mem_append,
                  List.mem_singleton] at ho
                rcases ho with rfl | rfl
                · exact hlv
                · exact hlt
              · intro hlive
                exact ⟨hlive v (by simp), hlive t (by simp)⟩

/-- Raising a live exception preserves the invocation invariant and the
reference discipline: only the error slot changes. -/
theorem raise_wellFormed {S : Singletons} {s : Invocation} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
      s.heap.live o = true) :
    Invocation.Safe S (s.raise e) := by
  obtain ⟨hwf, hborinv⟩ := hsafe
  obtain ⟨hh, -, hnd, hown, hbor, hbound⟩ := hwf
  exact ⟨⟨hh, (exceptionRefsLive_iff (s.raise e)).mpr (fun o ho => hlive o ho),
    hnd, hown, hbor, hbound⟩, hborinv⟩

/-- The exact effect of raising: the error slot holds the new exception and
the heap, owned set and borrows are unchanged. -/
theorem raise_spec {s : Invocation} {e : PyErr} :
    (s.raise e).err = some e ∧ (s.raise e).heap = s.heap ∧
    (s.raise e).owned = s.owned ∧ (s.raise e).borrowed = s.borrowed :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The raised exception's references are exactly its value and traceback. -/
theorem raise_errRefs {s : Invocation} {e : PyErr} :
    (s.raise e).errRefs = e.value.toList ++ e.traceback.toList :=
  rfl

/-- Clearing the active exception preserves the invocation invariant and the
reference discipline. -/
theorem clearErr_wellFormed {S : Singletons} {s : Invocation}
    (hsafe : Invocation.Safe S s) :
    Invocation.Safe S s.clearErr := by
  obtain ⟨hwf, hborinv⟩ := hsafe
  obtain ⟨hh, -, hnd, hown, hbor, hbound⟩ := hwf
  refine ⟨⟨hh, ?_, hnd, hown, hbor, hbound⟩, hborinv⟩
  show True
  trivial

/-- The cleared error slot references nothing. -/
theorem clearErr_errRefs {s : Invocation} : s.clearErr.errRefs = [] :=
  rfl

/-- Restoring a live error preserves the invocation invariant and the
reference discipline; `restore` with a present error is raising it. -/
theorem restore_wellFormed {S : Singletons} {s : Invocation} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
      s.heap.live o = true) :
    Invocation.Safe S (s.restore (some e)) :=
  raise_wellFormed (S := S) (s := s) (e := e) hsafe hlive

/-- Fetching the error slot and restoring it is the identity. -/
theorem restore_self (s : Invocation) : s.restore s.err = s := by
  cases s with
  | mk heap owned borrowed err buffers => rfl

/-- A release leaves the error slot untouched. -/
private theorem release_err (s : Invocation) (o : ObjId) :
    (s.release o).err = s.err :=
  rfl

/-- Cleaning up the owned references leaves the error slot untouched. -/
private theorem releaseAll_err (s : Invocation) :
    s.releaseAll.err = s.err := by
  unfold Invocation.releaseAll
  generalize s.owned = l
  induction l generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      rw [List.foldl_cons]
      exact (ih (s.release hd)).trans (release_err s hd)

/-- Raising a live exception and then discharging every owned temporary keeps
the state well-formed and leak-free: the error stays active, the ownership set
is empty, and the error's value and traceback remain live. -/
theorem raise_error_leakFree {S : Singletons} {s : Invocation} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
      s.heap.live o = true)
    (hsep : ∀ o, o ∈ s.owned → o ∉ e.value.toList ++ e.traceback.toList) :
    Invocation.Safe S (s.raise e).releaseAll ∧
    (s.raise e).releaseAll.owned = [] ∧
    (s.raise e).releaseAll.err = some e ∧
    (∀ o, o ∈ (s.raise e).releaseAll.errRefs →
      (s.raise e).releaseAll.heap.live o = true) := by
  have hsafe' : Invocation.Safe S (s.raise e) := raise_wellFormed hsafe hlive
  have herr : ∀ o, o ∈ (s.raise e).owned → o ∉ (s.raise e).errRefs := by
    intro o ho hm
    exact hsep o ho hm
  have hclean : Invocation.Safe S (s.raise e).releaseAll :=
    releaseAll_wellFormed (S := S) (s := s.raise e) hsafe' herr
  have hsafe'_wf : Invocation.WellFormed S (s.raise e) := hsafe'.1
  obtain ⟨-, -, hnd, -, -, -⟩ := hsafe'_wf
  have hclean_wf : Invocation.WellFormed S (s.raise e).releaseAll := hclean.1
  obtain ⟨-, herrlive, -, -, -, -⟩ := hclean_wf
  refine ⟨hclean, ?_, ?_, ?_⟩
  · exact releaseAll_owned_nil (s := s.raise e) hnd
  · rw [releaseAll_err]
    rfl
  · exact (exceptionRefsLive_iff ((s.raise e).releaseAll)).mp herrlive

end Zjson.CPython
