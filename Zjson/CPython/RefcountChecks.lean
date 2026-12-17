/-
Witnesses for the C2 reference surface.

`c2Heap` extends the sample heap with an empty-list temporary, an error object
and a last-reference dict value; `c2Inv` owns the empty list and the shared
list, borrows the first string, and holds an active exception on the error
object.  Every definition, law and step constructor of the reference surface is
exercised on those two values, the exception-liveness detector is shown to
distinguish a live error reference from an absent one, and the axiom census
covers the whole C2 module set.

The proofs are `by decide` for the concrete propositions or an application of
the proved law where the conclusion is quantified over an infinite domain.
-/
import Zjson.CPython.Checks
import Zjson.CPython.Refcount
import Zjson.CPython.Ownership
import Zjson.CPython.Exception

set_option autoImplicit false
-- The unfolded invariant conjunctions exceed the default instance-search size;
-- the option is local to this witness and census module.
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

/-! ### The witness heap and invocation -/

def c2Heap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .list [1, 7], refcnt := 1, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 1, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }),
    (7, { obj := .dict [(4, 6), (5, 11)], refcnt := 1, immortal := false }),
    (8, { obj := .int { sign := .positive, digits := [12345] }, refcnt := 1, immortal := false }),
    (9, { obj := .list [], refcnt := 1, immortal := false }),
    (10, { obj := .str { kind := .ascii, codePoints := [0x65] }, refcnt := 1, immortal := false }),
    (11, { obj := .int { sign := .positive, digits := [7] }, refcnt := 1, immortal := false }) ]

def c2Inv : Invocation :=
  { heap := c2Heap, owned := [9, 3], borrowed := [4],
    err := some { cls := .jsonDecode, message := "unexpectedByte",
                  value := some 10, traceback := none } }

theorem c2Heap_wellFormed : Heap.WellFormed sampleSingletons c2Heap := by decide

theorem c2Inv_wellFormed : Invocation.WellFormed sampleSingletons c2Inv := by decide

theorem c2Inv_safe : Invocation.Safe sampleSingletons c2Inv := by decide

/-! ### Cells and their lookups -/

def c2Cell3 : HeapObject := { obj := .list [1, 7], refcnt := 1, immortal := false }

def c2Cell6 : HeapObject :=
  { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }

def c2Cell7 : HeapObject := { obj := .dict [(4, 6), (5, 11)], refcnt := 1, immortal := false }

def c2Cell9 : HeapObject := { obj := .list [], refcnt := 1, immortal := false }

theorem c2_lookup_3 : c2Heap.lookup 3 = some c2Cell3 := by rfl

theorem c2_lookup_6 : c2Heap.lookup 6 = some c2Cell6 := by rfl

theorem c2_lookup_7 : c2Heap.lookup 7 = some c2Cell7 := by rfl

theorem c2_lookup_9 : c2Heap.lookup 9 = some c2Cell9 := by rfl

/-! ### The witness error -/

def c2Err : PyErr :=
  { cls := .value, message := "x", value := some 10, traceback := none }

theorem c2Err_live : ∀ o, o ∈ c2Err.value.toList ++ c2Err.traceback.toList →
    c2Inv.heap.live o = true := by
  intro o ho
  have ho' : o ∈ ([10] : List ObjId) := by simpa [c2Err] using ho
  have ho10 : o = 10 := by simpa using ho'
  rw [ho10]
  decide

theorem c2Err_sep : ∀ o, o ∈ c2Inv.owned →
    o ∉ c2Err.value.toList ++ c2Err.traceback.toList := by
  intro o ho hmem
  have ho' : o = 9 ∨ o = 3 := by simpa [c2Inv] using ho
  have hmem' : o = 10 := by
    have h : o ∈ ([10] : List ObjId) := by simpa [c2Err] using hmem
    simpa using h
  rcases ho' with rfl | rfl <;> simp at hmem'

theorem c2_inv_errRefs : c2Inv.errRefs = [10] := by decide

theorem c2Owned_not_errRefs : ∀ o, o ∈ c2Inv.owned → o ∉ c2Inv.errRefs := by
  intro o ho
  rw [c2_inv_errRefs]
  have ho' : o = 9 ∨ o = 3 := by simpa [c2Inv] using ho
  rcases ho' with rfl | rfl <;> decide

theorem c2OwnedBut_not_errRefs : ∀ o, o ∈ c2Inv.owned → o ≠ 3 → o ∉ c2Inv.errRefs := by
  intro o ho _
  exact c2Owned_not_errRefs o ho

/-! ### D1–D7: heap operations and the error-reference view -/

theorem witness_lookup_modify_self :
    (c2Heap.modify 3 (fun e => { e with refcnt := e.refcnt + 1 })).lookup 3 =
      (c2Heap.lookup 3).map (fun e => { e with refcnt := e.refcnt + 1 }) :=
  Heap.lookup_modify_self c2Heap 3 (fun e => { e with refcnt := e.refcnt + 1 })

theorem witness_lookup_modify_of_ne :
    (c2Heap.modify 3 (fun e => { e with refcnt := e.refcnt + 1 })).lookup 7 =
      c2Heap.lookup 7 :=
  Heap.lookup_modify_of_ne c2Heap 3 (fun e => { e with refcnt := e.refcnt + 1 })
    (o' := 7) (by decide)

theorem witness_objects_modify :
    (c2Heap.modify 3 (fun e => { e with refcnt := e.refcnt + 1 })).objects =
      c2Heap.objects :=
  Heap.objects_modify c2Heap 3 (fun e => { e with refcnt := e.refcnt + 1 })

theorem witness_all_eraseId :
    (c2Heap.eraseId 3).all (fun e => decide (0 < e.2.refcnt)) = true ↔
      c2Heap.all (fun e => decide (e.1 = 3) || decide (0 < e.2.refcnt)) = true :=
  Heap.all_eraseId c2Heap 3 (fun e => decide (0 < e.2.refcnt))

theorem witness_errRefs : c2Inv.errRefs = [10] := c2_inv_errRefs

/-! ### D13: one step per constructor -/

theorem c2StepAcquire : Step c2Inv (c2Inv.acquire 4) :=
  Step.acquire (s := c2Inv) (o := 4) (by decide) (by decide)

theorem c2StepRelease : Step c2Inv (c2Inv.release 3) :=
  Step.release (s := c2Inv) (o := 3) (by decide) (by decide)

theorem c2StepBorrow : Step c2Inv (c2Inv.takeBorrow 8) :=
  Step.borrow (s := c2Inv) (o := 8) (by decide) (by decide) (by decide)

theorem c2StepUnborrow : Step c2Inv (c2Inv.dropBorrow 4) :=
  Step.unborrow (s := c2Inv) (o := 4) (by decide)

theorem c2StepSteal : Step c2Inv (c2Inv.steal 3) :=
  Step.steal (s := c2Inv) (o := 3) (by decide)

theorem c2StepRaise : Step c2Inv (c2Inv.raise c2Err) := by
  refine Step.raise (s := c2Inv) (e := c2Err) ?_
  intro o ho
  have ho' : o ∈ ([10] : List ObjId) := by simpa [c2Err] using ho
  have ho10 : o = 10 := by simpa using ho'
  rw [ho10]
  decide

theorem c2StepClear : Step c2Inv c2Inv.clearErr := Step.clear (s := c2Inv)

/-! ### D8, D9 and R1–R13 -/

theorem witness_acquire_spec :
    (c2Inv.acquire 4).owned = 4 :: c2Inv.owned ∧
    (c2Inv.acquire 4).borrowed = List.removeId c2Inv.borrowed 4 ∧
    (c2Inv.acquire 4).heap = c2Inv.heap.incRef 4 ∧
    (c2Inv.acquire 4).err = c2Inv.err :=
  acquire_spec (s := c2Inv) (o := 4)

theorem witness_acquire_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.acquire 4) :=
  acquire_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 4)
    c2Inv_safe (by decide) (by decide)

theorem witness_acquire_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.acquire 4) := by decide

theorem witness_release_spec :
    (c2Inv.release 3).owned = List.removeId c2Inv.owned 3 ∧
    (c2Inv.release 3).borrowed = c2Inv.borrowed ∧
    (c2Inv.release 3).err = c2Inv.err ∧
    (c2Inv.release 3).heap = c2Inv.heap.dropEdge 3 :=
  release_spec (s := c2Inv) (o := 3)

theorem witness_release_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.release 3) :=
  release_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 3)
    c2Inv_safe (by decide) (by decide)

theorem witness_release_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.release 3) := by decide

theorem witness_freed_sole_reference :
    c2Inv.heap.edgeCount 3 = 0 ∧ 3 ∈ c2Inv.owned ∧
      3 ∉ c2Inv.borrowed ∧ 3 ∉ c2Inv.errRefs :=
  Step.freed_sole_reference (S := sampleSingletons) (s := c2Inv)
    (s' := c2Inv.release 3) (x := 3) c2Inv_safe c2StepRelease
    (by decide) (by decide)

theorem witness_references_live :
    (∀ o, o ∈ (c2Inv.release 3).owned → (c2Inv.release 3).heap.live o = true) ∧
    (∀ o, o ∈ (c2Inv.release 3).borrowed →
      (c2Inv.release 3).heap.live o = true) ∧
    (∀ o, o ∈ (c2Inv.release 3).errRefs → (c2Inv.release 3).heap.live o = true) ∧
    (∀ e, e ∈ (c2Inv.release 3).heap →
      e.2.obj.children.all (fun c => (c2Inv.release 3).heap.live c) = true) ∧
    (∀ e, e ∈ (c2Inv.release 3).heap →
      e.2.obj.dictEntries.all
        (fun p => (c2Inv.release 3).heap.live p.1 && (c2Inv.release 3).heap.live p.2) = true) ∧
    (∀ e, e ∈ (c2Inv.release 3).heap → (e.2.obj.dictEntries.map Prod.fst).Nodup) ∧
    (∀ e, e ∈ (c2Inv.release 3).heap →
      (c2Inv.release 3).heap.keysDistinct e.2.obj.dictEntries = true) :=
  Step.references_live (S := sampleSingletons) (s := c2Inv)
    (s' := c2Inv.release 3) c2Inv_safe c2StepRelease

theorem witness_references_live_acquire :
    (c2Inv.acquire 4).heap.live 4 = true :=
  (Step.references_live (S := sampleSingletons) (s := c2Inv)
    (s' := c2Inv.acquire 4) c2Inv_safe c2StepAcquire).1 4 (by decide)

theorem witness_step_wellFormed_acquire :
    Invocation.Safe sampleSingletons (c2Inv.acquire 4) :=
  Step.wellFormed c2Inv_safe c2StepAcquire

theorem witness_step_wellFormed_release :
    Invocation.Safe sampleSingletons (c2Inv.release 3) :=
  Step.wellFormed c2Inv_safe c2StepRelease

theorem witness_step_wellFormed_borrow :
    Invocation.Safe sampleSingletons (c2Inv.takeBorrow 8) :=
  Step.wellFormed c2Inv_safe c2StepBorrow

theorem witness_step_wellFormed_unborrow :
    Invocation.Safe sampleSingletons (c2Inv.dropBorrow 4) :=
  Step.wellFormed c2Inv_safe c2StepUnborrow

theorem witness_step_wellFormed_steal :
    Invocation.Safe sampleSingletons (c2Inv.steal 3) :=
  Step.wellFormed c2Inv_safe c2StepSteal

theorem witness_step_wellFormed_raise :
    Invocation.Safe sampleSingletons (c2Inv.raise c2Err) :=
  Step.wellFormed c2Inv_safe c2StepRaise

theorem witness_step_wellFormed_clear :
    Invocation.Safe sampleSingletons c2Inv.clearErr :=
  Step.wellFormed c2Inv_safe c2StepClear

theorem witness_steal_spec :
    (c2Inv.steal 3).owned = List.removeId c2Inv.owned 3 ∧
    (c2Inv.steal 3).heap = c2Inv.heap ∧
    (c2Inv.steal 3).borrowed = c2Inv.borrowed ∧
    (c2Inv.steal 3).err = c2Inv.err :=
  steal_spec (s := c2Inv) (o := 3)

theorem witness_steal_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.steal 3) :=
  steal_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 3)
    c2Inv_safe (by decide)

theorem witness_takeBorrow_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.takeBorrow 8) :=
  takeBorrow_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 8)
    c2Inv_safe (by decide) (by decide) (by decide)

theorem witness_dropBorrow_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.dropBorrow 4) :=
  dropBorrow_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 4)
    c2Inv_safe (by decide)

theorem witness_borrow_spec :
    (c2Inv.takeBorrow 8).borrowed = 8 :: c2Inv.borrowed ∧
    (c2Inv.takeBorrow 8).owned = c2Inv.owned ∧
    (c2Inv.takeBorrow 8).heap = c2Inv.heap ∧
    (c2Inv.takeBorrow 8).err = c2Inv.err :=
  borrow_spec (s := c2Inv) (o := 8)

theorem witness_unborrow_spec :
    (c2Inv.dropBorrow 4).borrowed = List.removeId c2Inv.borrowed 4 ∧
    (c2Inv.dropBorrow 4).owned = c2Inv.owned ∧
    (c2Inv.dropBorrow 4).heap = c2Inv.heap ∧
    (c2Inv.dropBorrow 4).err = c2Inv.err :=
  unborrow_spec (s := c2Inv) (o := 4)

theorem c2StepAcquire8 : Step c2Inv (c2Inv.acquire 8) :=
  Step.acquire (s := c2Inv) (o := 8) (by decide) (by decide)

theorem c2StepRelease3After : Step (c2Inv.acquire 8) ((c2Inv.acquire 8).release 3) :=
  Step.release (s := c2Inv.acquire 8) (o := 3) (by decide) (by decide)

theorem c2Steps : Steps c2Inv ((c2Inv.acquire 8).release 3) :=
  Steps.tail (Steps.tail (Steps.refl c2Inv) c2StepAcquire8) c2StepRelease3After

theorem witness_steps_wellFormed :
    Invocation.Safe sampleSingletons ((c2Inv.acquire 8).release 3) :=
  Steps.wellFormed (S := sampleSingletons) (s := c2Inv)
    (s' := (c2Inv.acquire 8).release 3) c2Inv_safe c2Steps

theorem witness_steps_safe_decide :
    Invocation.Safe sampleSingletons ((c2Inv.acquire 8).release 3) := by decide

theorem witness_release_live_of_ne :
    (c2Inv.release 3).heap.live 4 = c2Inv.heap.live 4 :=
  release_live_of_ne (s := c2Inv) (o := 3) (x := 4) (by decide)

/-! ### R14–R16: heap-level preservation -/

theorem witness_incRef_wellFormed :
    Heap.WellFormed sampleSingletons (c2Heap.incRef 6) :=
  Heap.WellFormed.incRef (S := sampleSingletons) (h := c2Heap) (o := 6)
    c2Heap_wellFormed

theorem witness_incRef_wellFormed_decide :
    Heap.WellFormed sampleSingletons (c2Heap.incRef 6) := by decide

theorem witness_decRef_wellFormed :
    Heap.WellFormed sampleSingletons (c2Heap.decRef 6) :=
  Heap.WellFormed.decRef (S := sampleSingletons) (h := c2Heap) (o := 6)
    c2Heap_wellFormed (by
      rw [c2_lookup_6]
      decide)

theorem witness_eraseId_himm : ∀ e, c2Heap.lookup 3 = some e → e.immortal = false := by
  intro e he
  rw [c2_lookup_3] at he
  have he' : e = c2Cell3 := (Option.some.inj he).symm
  subst he'
  rfl

theorem witness_eraseId_wellFormed :
    Heap.WellFormed sampleSingletons (c2Heap.eraseId 3) :=
  Heap.WellFormed.eraseId (S := sampleSingletons) (h := c2Heap) (o := 3)
    c2Heap_wellFormed witness_eraseId_himm (by decide)

theorem witness_eraseId_wellFormed_decide :
    Heap.WellFormed sampleSingletons (c2Heap.eraseId 3) := by decide

/-! ### R17–R24: cleanup -/

theorem witness_releaseAll_owned_nil : (c2Inv.releaseAll).owned = [] :=
  releaseAll_owned_nil (s := c2Inv) (by decide)

theorem witness_releaseAll_wellFormed :
    Invocation.Safe sampleSingletons c2Inv.releaseAll :=
  releaseAll_wellFormed (S := sampleSingletons) (s := c2Inv)
    c2Inv_safe c2Owned_not_errRefs

theorem witness_releaseAll_safe_decide :
    Invocation.Safe sampleSingletons c2Inv.releaseAll := by decide

theorem witness_releaseAll_preserves_live_6 :
    c2Inv.releaseAll.heap.live 6 = true :=
  releaseAll_preserves_live (s := c2Inv) (x := 6) (by decide) (by decide)

theorem witness_releaseAll_preserves_live_10 :
    c2Inv.releaseAll.heap.live 10 = true :=
  releaseAll_preserves_live (s := c2Inv) (x := 10) (by decide) (by decide)

theorem witness_releaseAll_preserves_live_4 :
    c2Inv.releaseAll.heap.live 4 = true :=
  releaseAll_preserves_live (s := c2Inv) (x := 4) (by decide) (by decide)

theorem witness_releaseAll_concrete :
    c2Inv.releaseAll.heap.live 3 = false ∧
    c2Inv.releaseAll.heap.live 9 = false ∧
    c2Inv.releaseAll.heap.live 4 = true ∧
    c2Inv.releaseAll.heap.live 6 = true ∧
    c2Inv.releaseAll.heap.live 10 = true := by decide

theorem witness_releaseAllBut_owned : (c2Inv.releaseAllBut 3).owned = [3] :=
  releaseAllBut_owned (s := c2Inv) (r := 3) (by decide) (by decide)

theorem witness_releaseAllBut_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.releaseAllBut 3) :=
  releaseAllBut_wellFormed (S := sampleSingletons) (s := c2Inv) (r := 3)
    c2Inv_safe (by decide) c2OwnedBut_not_errRefs

theorem witness_releaseAllBut_result_live :
    (c2Inv.releaseAllBut 3).heap.live 3 = true :=
  releaseAllBut_result_live (S := sampleSingletons) (s := c2Inv) (r := 3)
    c2Inv_safe (by decide)

theorem witness_releaseAllBut_concrete :
    (c2Inv.releaseAllBut 3).owned = [3] ∧
    (c2Inv.releaseAllBut 3).heap.live 3 = true ∧
    (c2Inv.releaseAllBut 3).heap.live 9 = false := by decide

theorem witness_successReturn_leakFree :
    Invocation.Safe sampleSingletons (c2Inv.releaseAllBut 3) ∧
    (c2Inv.releaseAllBut 3).owned = [3] ∧
    (c2Inv.releaseAllBut 3).heap.live 3 = true :=
  successReturn_leakFree (S := sampleSingletons) (s := c2Inv) (r := 3)
    c2Inv_safe (by decide) c2OwnedBut_not_errRefs

theorem witness_errorReturn_leakFree :
    Invocation.Safe sampleSingletons c2Inv.releaseAll ∧
    c2Inv.releaseAll.owned = [] ∧
    c2Inv.releaseAll.exceptionRefsLive :=
  errorReturn_leakFree (S := sampleSingletons) (s := c2Inv)
    c2Inv_safe c2Owned_not_errRefs

/-! ### D15, O1–O14: ownership transfer -/

theorem witness_appendItem_owned_spec :
    (c2Inv.appendItem 9 6).owned = c2Inv.owned ∧
    (c2Inv.appendItem 9 6).borrowed = c2Inv.borrowed ∧
    (c2Inv.appendItem 9 6).err = c2Inv.err ∧
    (c2Inv.appendItem 9 6).heap = c2Inv.heap.appendItem 9 6 :=
  appendItem_owned_spec (s := c2Inv) (l := 9) (item := 6)

theorem witness_appendItem_edgeCount :
    (c2Inv.appendItem 9 6).heap.edgeCount 6 = c2Inv.heap.edgeCount 6 + 1 ∧
    (∀ x, x ≠ 6 →
      (c2Inv.appendItem 9 6).heap.edgeCount x = c2Inv.heap.edgeCount x) :=
  appendItem_edgeCount (s := c2Inv) (l := 9) (item := 6) (xs := []) (c := c2Cell9)
    c2_lookup_9 rfl

theorem witness_appendItem_edgeCount_concrete :
    (c2Inv.appendItem 9 6).heap.edgeCount 6 = c2Inv.heap.edgeCount 6 + 1 := by decide

theorem witness_appendItem_lookup :
    (c2Inv.appendItem 9 6).heap.lookup 9 =
      some { c2Cell9 with obj := .list ([] ++ [6]) } ∧
    (c2Inv.appendItem 9 6).heap.lookup 6 =
      (c2Inv.heap.lookup 6).map (fun e => { e with refcnt := e.refcnt + 1 }) ∧
    (∀ x, x ≠ 9 → x ≠ 6 →
      (c2Inv.appendItem 9 6).heap.lookup x = c2Inv.heap.lookup x) :=
  appendItem_lookup (s := c2Inv) (l := 9) (item := 6) (xs := []) (c := c2Cell9)
    c2_lookup_9 rfl (by decide)

theorem witness_appendItem_live :
    (c2Inv.appendItem 9 6).heap.live 7 = true :=
  appendItem_live (s := c2Inv) (l := 9) (item := 6) (x := 7) (by decide)

theorem witness_appendItem_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.appendItem 9 6) :=
  appendItem_wellFormed (S := sampleSingletons) (s := c2Inv) (l := 9) (item := 6)
    (xs := []) (c := c2Cell9) c2Inv_safe c2_lookup_9 rfl (by decide)

theorem witness_appendItem_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.appendItem 9 6) := by decide

theorem witness_dictInsert_edgeCount :
    ∀ x, (c2Inv.dictInsert 7 8 6).heap.edgeCount x =
      c2Inv.heap.edgeCount x + (if x = 8 then 1 else 0) +
        (if x = 6 then 1 else 0) :=
  dictInsert_edgeCount (s := c2Inv) (d := 7) (k := 8) (v := 6)
    (es := [(4, 6), (5, 11)]) (c := c2Cell7) c2_lookup_7 rfl

theorem witness_dictInsert_edgeCount_concrete :
    (c2Inv.dictInsert 7 8 6).heap.edgeCount 6 = c2Inv.heap.edgeCount 6 + 1 ∧
    (c2Inv.dictInsert 7 8 6).heap.edgeCount 8 = c2Inv.heap.edgeCount 8 + 1 := by
  decide

def c2Cell7Insert : HeapObject :=
  { obj := .dict ([(4, 6), (5, 11)] ++ [(8, 6)]),
    refcnt := c2Cell7.refcnt + (if 7 = 8 then 1 else 0) + (if 7 = 6 then 1 else 0),
    immortal := c2Cell7.immortal }

theorem witness_dictInsert_lookup :
    (c2Inv.dictInsert 7 8 6).heap.lookup 7 = some c2Cell7Insert ∧
    (∀ x, x ≠ 7 →
      (c2Inv.dictInsert 7 8 6).heap.lookup x =
        (c2Inv.heap.lookup x).map
          (fun e => { e with refcnt := e.refcnt + (if x = 8 then 1 else 0) +
                                            (if x = 6 then 1 else 0) })) :=
  by
    simpa [c2Cell7Insert] using
      dictInsert_lookup (s := c2Inv) (d := 7) (k := 8) (v := 6)
        (es := [(4, 6), (5, 11)]) (c := c2Cell7) c2_lookup_7 rfl

theorem witness_dictInsert_live :
    (c2Inv.dictInsert 7 8 6).heap.live 7 = true :=
  dictInsert_live (s := c2Inv) (d := 7) (k := 8) (v := 6) (x := 7) (by decide)

theorem witness_dictInsert_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.dictInsert 7 8 6) :=
  dictInsert_wellFormed (S := sampleSingletons) (s := c2Inv) (d := 7) (k := 8) (v := 6)
    (es := [(4, 6), (5, 11)]) (c := c2Cell7) c2Inv_safe c2_lookup_7 rfl
    (by decide) (by decide) (by decide) (by decide)

theorem witness_dictInsert_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.dictInsert 7 8 6) := by decide

theorem witness_replaceKey_spec :
    (([(4, 6), (5, 8)] : List (ObjId × ObjId)).map Prod.fst) =
      (([(4, 6), (5, 11)] : List (ObjId × ObjId)).map Prod.fst) ∧
    (5, 11) ∈ ([(4, 6), (5, 11)] : List (ObjId × ObjId)) ∧
    (5, 8) ∈ ([(4, 6), (5, 8)] : List (ObjId × ObjId)) ∧
    (∀ p, p ∈ ([(4, 6), (5, 8)] : List (ObjId × ObjId)) → p.1 = 5 → p = (5, 8)) :=
  replaceKey_spec (es := [(4, 6), (5, 11)]) (k := 5) (v := 8) (old := 11)
    (es' := [(4, 6), (5, 8)]) (h := by decide) (hes := by decide)

theorem witness_replaceKey_value :
    List.replaceKey [(4, 6), (5, 11)] 5 8 = ([(4, 6), (5, 8)], some 11) := by decide

theorem witness_replaceKey_keys_nodup :
    (([(4, 6), (5, 11)] : List (ObjId × ObjId)).map Prod.fst).Nodup := by decide

theorem witness_keysDistinct_congr_fst :
    c2Heap.keysDistinct [(4, 6), (5, 11)] =
      c2Heap.keysDistinct [(4, 6), (5, 8)] :=
  Heap.keysDistinct_congr_fst (h := c2Heap) (es := [(4, 6), (5, 11)])
    (es' := [(4, 6), (5, 8)]) (by decide)

theorem witness_dictReplace_lookup :
    ∃ c', (c2Inv.dictReplace 7 5 8).heap.lookup 7 = some c' ∧
      c'.obj = .dict [(4, 6), (5, 8)] :=
  Heap.dictReplace_lookup (s := c2Inv) (d := 7) (k := 5) (v := 8)
    (es := [(4, 6), (5, 11)]) (es' := [(4, 6), (5, 8)]) (old := 11) (c := c2Cell7)
    c2_lookup_7 rfl (by decide) (by decide)

theorem witness_dictReplace_missing :
    c2Inv.dictReplace 7 8 6 = c2Inv.dictInsert 7 8 6 :=
  dictReplace_missing_eq_insert (s := c2Inv) (d := 7) (k := 8) (v := 6)
    (es := [(4, 6), (5, 11)]) (c := c2Cell7) c2_lookup_7 rfl (by decide)

theorem witness_dictReplace_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.dictReplace 7 5 8) :=
  dictReplace_wellFormed (S := sampleSingletons) (s := c2Inv) (d := 7) (k := 5) (v := 8)
    (es := [(4, 6), (5, 11)]) (es' := [(4, 6), (5, 8)]) (old := 11) (c := c2Cell7)
    c2Inv_safe c2_lookup_7 rfl (by decide) (by decide) (by decide) (by decide) (by decide)

theorem witness_dictReplace_old_reference :
    c2Inv.heap.edgeCount 11 = 1 ∧ 11 ∉ c2Inv.owned ∧
      11 ∉ c2Inv.borrowed ∧ 11 ∉ c2Inv.errRefs := by decide

theorem witness_dictReplace_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.dictReplace 7 5 8) := by decide

theorem witness_dictReplace_result :
    (c2Inv.dictReplace 7 5 8).heap.live 11 = false ∧
    (c2Inv.dictReplace 7 5 8).heap.live 8 = true ∧
    (c2Inv.dictReplace 7 5 8).heap.live 6 = true := by decide

theorem witness_cacheKey_spec :
    (c2Inv.cacheKey 4).owned = 4 :: c2Inv.owned ∧
    (c2Inv.cacheKey 4).borrowed = List.removeId c2Inv.borrowed 4 ∧
    (c2Inv.cacheKey 4).heap = c2Inv.heap.incRef 4 ∧
    (c2Inv.cacheKey 4).err = c2Inv.err :=
  acquire_spec (s := c2Inv) (o := 4)

theorem witness_cacheKey_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.cacheKey 4) :=
  acquire_wellFormed (S := sampleSingletons) (s := c2Inv) (o := 4)
    c2Inv_safe (by decide) (by decide)

/-! ### E1–E9: exception state -/

theorem witness_raise_spec :
    (c2Inv.raise c2Err).err = some c2Err ∧ (c2Inv.raise c2Err).heap = c2Inv.heap ∧
    (c2Inv.raise c2Err).owned = c2Inv.owned ∧
    (c2Inv.raise c2Err).borrowed = c2Inv.borrowed :=
  raise_spec (s := c2Inv) (e := c2Err)

theorem witness_raise_errRefs :
    (c2Inv.raise c2Err).errRefs = c2Err.value.toList ++ c2Err.traceback.toList :=
  raise_errRefs (s := c2Inv) (e := c2Err)

theorem witness_raise_errRefs_concrete : (c2Inv.raise c2Err).errRefs = [10] := by decide

theorem witness_raise_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.raise c2Err) :=
  raise_wellFormed (S := sampleSingletons) (s := c2Inv) (e := c2Err)
    c2Inv_safe c2Err_live

theorem witness_raise_safe_decide :
    Invocation.Safe sampleSingletons (c2Inv.raise c2Err) := by decide

theorem witness_clearErr_wellFormed :
    Invocation.Safe sampleSingletons c2Inv.clearErr :=
  clearErr_wellFormed (S := sampleSingletons) (s := c2Inv) c2Inv_safe

theorem witness_clearErr_errRefs : c2Inv.clearErr.errRefs = [] :=
  clearErr_errRefs (s := c2Inv)

theorem witness_clearErr_errRefs_concrete : c2Inv.clearErr.errRefs = [] := by decide

theorem witness_restore_wellFormed :
    Invocation.Safe sampleSingletons (c2Inv.restore (some c2Err)) :=
  restore_wellFormed (S := sampleSingletons) (s := c2Inv) (e := c2Err)
    c2Inv_safe c2Err_live

theorem witness_restore_self : c2Inv.restore c2Inv.err = c2Inv :=
  restore_self c2Inv

theorem witness_restore_self_cleared : c2Inv.clearErr.restore c2Inv.clearErr.err =
    c2Inv.clearErr :=
  restore_self c2Inv.clearErr

theorem witness_exceptionRefsLive_iff :
    c2Inv.exceptionRefsLive ↔ ∀ o, o ∈ c2Inv.errRefs → c2Inv.heap.live o = true :=
  exceptionRefsLive_iff c2Inv

theorem witness_exceptionRefsLive_positive : c2Inv.exceptionRefsLive := by decide

theorem witness_exceptionRefsLive_cleared : c2Inv.clearErr.exceptionRefsLive := by decide

def c2HeapNoErr : Heap := c2Heap.eraseId 10

def c2InvNoErr : Invocation := { c2Inv with heap := c2HeapNoErr }

theorem witness_exceptionRefsLive_negative : ¬ c2InvNoErr.exceptionRefsLive := by decide

theorem witness_exceptionRefsLive_negative_control :
    10 ∈ c2InvNoErr.errRefs ∧ c2InvNoErr.heap.live 10 = false := by decide

theorem witness_exceptionRefsLive_negative_iff :
    ¬ (∀ o, o ∈ c2InvNoErr.errRefs → c2InvNoErr.heap.live o = true) := by
  intro h
  have hmem : 10 ∈ c2InvNoErr.errRefs := by decide
  have hmiss : c2InvNoErr.heap.live 10 = false := by decide
  rw [h 10 hmem] at hmiss
  exact Bool.noConfusion hmiss

theorem witness_raise_error_leakFree :
    Invocation.Safe sampleSingletons (c2Inv.raise c2Err).releaseAll ∧
    (c2Inv.raise c2Err).releaseAll.owned = [] ∧
    (c2Inv.raise c2Err).releaseAll.err = some c2Err ∧
    (∀ o, o ∈ (c2Inv.raise c2Err).releaseAll.errRefs →
      (c2Inv.raise c2Err).releaseAll.heap.live o = true) :=
  raise_error_leakFree (S := sampleSingletons) (s := c2Inv) (e := c2Err)
    c2Inv_safe c2Err_live c2Err_sep

theorem witness_raise_error_leakFree_concrete :
    (c2Inv.raise c2Err).releaseAll.owned = [] ∧
    (c2Inv.raise c2Err).releaseAll.heap.live 10 = true ∧
    (c2Inv.raise c2Err).releaseAll.heap.live 3 = false ∧
    (c2Inv.raise c2Err).releaseAll.heap.live 9 = false := by decide

/-! ### V2: the invariant packaging -/

theorem witness_safe_iff_invariants :
    Invocation.Safe sampleSingletons c2Inv ↔
      Invariants sampleSingletons c2Inv ∧ c2Inv.exceptionRefsLive :=
  Invocation.safe_iff_invariants sampleSingletons c2Inv

theorem witness_invariants : Invariants sampleSingletons c2Inv := by decide

/-! ### Axiom census -/

#print axioms Heap.modify
#print axioms Heap.eraseId
#print axioms Heap.incRef
#print axioms Heap.decRef
#print axioms Heap.dropEdge
#print axioms List.removeId
#print axioms Invocation.errRefs
#print axioms Invocation.acquire
#print axioms Invocation.release
#print axioms Invocation.takeBorrow
#print axioms Invocation.dropBorrow
#print axioms Invocation.steal
#print axioms Invocation.raise
#print axioms Invocation.clearErr
#print axioms Invocation.restore
#print axioms Step
#print axioms Steps
#print axioms Invocation.releaseAll
#print axioms Invocation.releaseAllBut
#print axioms List.replaceKey
#print axioms Heap.appendItem
#print axioms Heap.dictInsert
#print axioms Heap.dictReplace
#print axioms Invocation.appendItem
#print axioms Invocation.dictInsert
#print axioms Invocation.dictReplace
#print axioms Invocation.cacheKey
#print axioms Heap.lookup_modify_self
#print axioms Heap.lookup_modify_of_ne
#print axioms Heap.objects_modify
#print axioms Heap.all_modify_of_nodup
#print axioms List.all_filter_eq_true
#print axioms Heap.all_eraseId
#print axioms Heap.all_erase_of_all
#print axioms Heap.objects_eraseId
#print axioms Heap.live_incRef
#print axioms Heap.live_eraseId_of_ne
#print axioms Heap.live_dropEdge_of_ne
#print axioms Heap.edgeCount_incRef
#print axioms Heap.edgeCount_pos_of_mem_child
#print axioms Heap.live_of_edgeCount_pos
#print axioms Heap.lookup_mem
#print axioms PyObject.fst_snd_mem_children
#print axioms Heap.keysDistinct_eraseId_of_keys_ne
#print axioms Heap.live_eraseId_of_edgeCount_zero
#print axioms PyObject.keyEqualB_list_left
#print axioms PyObject.keyEqualB_list_right
#print axioms PyObject.keyEqualB_dict_left
#print axioms PyObject.keyEqualB_dict_right
#print axioms Invocation.Safe
#print axioms Invocation.safe_iff_invariants
#print axioms acquire_wellFormed
#print axioms acquire_spec
#print axioms release_wellFormed
#print axioms release_spec
#print axioms Step.freed_sole_reference
#print axioms Step.references_live
#print axioms Step.wellFormed
#print axioms steal_wellFormed
#print axioms steal_spec
#print axioms takeBorrow_wellFormed
#print axioms dropBorrow_wellFormed
#print axioms borrow_spec
#print axioms unborrow_spec
#print axioms Steps.wellFormed
#print axioms release_live_of_ne
#print axioms Heap.WellFormed.incRef
#print axioms Heap.WellFormed.decRef
#print axioms Heap.WellFormed.eraseId
#print axioms releaseAll_owned_nil
#print axioms releaseAll_wellFormed
#print axioms releaseAll_preserves_live
#print axioms releaseAllBut_owned
#print axioms releaseAllBut_wellFormed
#print axioms releaseAllBut_result_live
#print axioms successReturn_leakFree
#print axioms errorReturn_leakFree
#print axioms appendItem_owned_spec
#print axioms appendItem_edgeCount
#print axioms appendItem_lookup
#print axioms appendItem_live
#print axioms appendItem_wellFormed
#print axioms dictInsert_edgeCount
#print axioms dictInsert_lookup
#print axioms dictInsert_live
#print axioms dictInsert_wellFormed
#print axioms replaceKey_spec
#print axioms Heap.keysDistinct_congr_fst
#print axioms Heap.dictReplace_lookup
#print axioms dictReplace_missing_eq_insert
#print axioms dictReplace_wellFormed
#print axioms exceptionRefsLive_iff
#print axioms raise_wellFormed
#print axioms raise_spec
#print axioms raise_errRefs
#print axioms clearErr_wellFormed
#print axioms clearErr_errRefs
#print axioms restore_wellFormed
#print axioms restore_self
#print axioms raise_error_leakFree

/-! ### Witness census -/

#print axioms c2Heap
#print axioms c2Inv
#print axioms c2Heap_wellFormed
#print axioms c2Inv_wellFormed
#print axioms c2Inv_safe
#print axioms c2_lookup_3
#print axioms c2_lookup_6
#print axioms c2_lookup_7
#print axioms c2_lookup_9
#print axioms c2Cell3
#print axioms c2Cell6
#print axioms c2Cell7
#print axioms c2Cell9
#print axioms c2Err
#print axioms c2Err_live
#print axioms c2Err_sep
#print axioms c2HeapNoErr
#print axioms c2InvNoErr
#print axioms c2_inv_errRefs
#print axioms c2Owned_not_errRefs
#print axioms c2OwnedBut_not_errRefs
#print axioms witness_lookup_modify_self
#print axioms witness_lookup_modify_of_ne
#print axioms witness_objects_modify
#print axioms witness_all_eraseId
#print axioms witness_errRefs
#print axioms c2StepAcquire
#print axioms c2StepRelease
#print axioms c2StepBorrow
#print axioms c2StepUnborrow
#print axioms c2StepSteal
#print axioms c2StepRaise
#print axioms c2StepClear
#print axioms c2StepAcquire8
#print axioms c2StepRelease3After
#print axioms witness_acquire_spec
#print axioms witness_acquire_wellFormed
#print axioms witness_acquire_safe_decide
#print axioms witness_release_spec
#print axioms witness_release_wellFormed
#print axioms witness_release_safe_decide
#print axioms witness_freed_sole_reference
#print axioms witness_references_live
#print axioms witness_references_live_acquire
#print axioms witness_step_wellFormed_acquire
#print axioms witness_step_wellFormed_release
#print axioms witness_step_wellFormed_borrow
#print axioms witness_step_wellFormed_unborrow
#print axioms witness_step_wellFormed_steal
#print axioms witness_step_wellFormed_raise
#print axioms witness_step_wellFormed_clear
#print axioms witness_steal_spec
#print axioms witness_steal_wellFormed
#print axioms witness_takeBorrow_wellFormed
#print axioms witness_dropBorrow_wellFormed
#print axioms witness_borrow_spec
#print axioms witness_unborrow_spec
#print axioms c2Steps
#print axioms witness_steps_wellFormed
#print axioms witness_steps_safe_decide
#print axioms witness_release_live_of_ne
#print axioms witness_incRef_wellFormed
#print axioms witness_incRef_wellFormed_decide
#print axioms witness_decRef_wellFormed
#print axioms witness_eraseId_himm
#print axioms witness_eraseId_wellFormed
#print axioms witness_eraseId_wellFormed_decide
#print axioms witness_releaseAll_owned_nil
#print axioms witness_releaseAll_wellFormed
#print axioms witness_releaseAll_safe_decide
#print axioms witness_releaseAll_preserves_live_6
#print axioms witness_releaseAll_preserves_live_10
#print axioms witness_releaseAll_preserves_live_4
#print axioms witness_releaseAll_concrete
#print axioms witness_releaseAllBut_owned
#print axioms witness_releaseAllBut_wellFormed
#print axioms witness_releaseAllBut_result_live
#print axioms witness_releaseAllBut_concrete
#print axioms witness_successReturn_leakFree
#print axioms witness_errorReturn_leakFree
#print axioms witness_appendItem_owned_spec
#print axioms witness_appendItem_edgeCount
#print axioms witness_appendItem_edgeCount_concrete
#print axioms witness_appendItem_lookup
#print axioms witness_appendItem_live
#print axioms witness_appendItem_wellFormed
#print axioms witness_appendItem_safe_decide
#print axioms witness_dictInsert_edgeCount
#print axioms witness_dictInsert_edgeCount_concrete
#print axioms witness_dictInsert_lookup
#print axioms witness_dictInsert_live
#print axioms witness_dictInsert_wellFormed
#print axioms witness_dictInsert_safe_decide
#print axioms witness_replaceKey_spec
#print axioms witness_replaceKey_value
#print axioms witness_replaceKey_keys_nodup
#print axioms witness_keysDistinct_congr_fst
#print axioms witness_dictReplace_lookup
#print axioms witness_dictReplace_missing
#print axioms witness_dictReplace_wellFormed
#print axioms witness_dictReplace_old_reference
#print axioms witness_dictReplace_safe_decide
#print axioms witness_dictReplace_result
#print axioms witness_cacheKey_spec
#print axioms witness_cacheKey_wellFormed
#print axioms witness_raise_spec
#print axioms witness_raise_errRefs
#print axioms witness_raise_errRefs_concrete
#print axioms witness_raise_wellFormed
#print axioms witness_raise_safe_decide
#print axioms witness_clearErr_wellFormed
#print axioms witness_clearErr_errRefs
#print axioms witness_clearErr_errRefs_concrete
#print axioms witness_restore_wellFormed
#print axioms witness_restore_self
#print axioms witness_restore_self_cleared
#print axioms witness_exceptionRefsLive_iff
#print axioms witness_exceptionRefsLive_positive
#print axioms witness_exceptionRefsLive_cleared
#print axioms witness_exceptionRefsLive_negative
#print axioms witness_exceptionRefsLive_negative_control
#print axioms witness_exceptionRefsLive_negative_iff
#print axioms witness_raise_error_leakFree
#print axioms witness_raise_error_leakFree_concrete
#print axioms witness_safe_iff_invariants
#print axioms witness_invariants

end Zjson.CPython
