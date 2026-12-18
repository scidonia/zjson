/-
Concrete witnesses for the reusable allocator, ownership, unwind and Z0
construct layers.

The witnesses instantiate the generic frame and contract statements with real
`sampleInvocation` heap cells, M1 allocation/free cells, concrete
`RefcountWord` values, and executable Z0 programs.  They record the remaining
integration path for the bounded tiny builder and parser rows:

* encode `Tiny.items` and `Tiny.codes` as slot arrays and map the two `errdefer`
  release loops to `OwnershipFrame.releaseActive_contract` and
  `SlotArray.clearPrefix`;
* compose `dom.newListFromRefs` / `dom.newDictFromRefs` with
  `finishList_contract` / `finishDict_contract`, leaving a trailing odd
  `items` slot untouched;
* map the trailing-junk `dom.release(result)` to
  `trailingRelease_multiSafe`, `dom.clearError()` to
  `Invocation.clearErr_multiSafe`, and the builder's memory/ownership
  obligations to `FusedExtSourceContracts.TinyMaterializeOps.Admissible`;
* connect parser local/loop/defer rows to the Core construct, slot, unwind and
  control lemmas.

No wall row is claimed closed by this module.
-/
import Zjson.Theory.ZigSubset.Core.Constructs
import Zjson.Theory.ZigSubset.Core.EnvCells
import Zjson.Theory.ZigSubset.Core.Slots
import Zjson.Theory.ZigSubset.Core.Unwind
import Zjson.Theory.ZigSubset.Core.Control
import Zjson.MemoryBridge.CoreAllocFrame
import Zjson.MemoryBridge.CoreOwnership
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.CPython.Checks
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Core (SliceDesc)
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Shared release-word and slot helpers -/

private theorem releaseWordMatches_ordinary {c : HeapObject} {n : Nat}
    (himm : c.immortal = false) (href : c.refcnt = n)
    (hnmod : n < refcountLaneModulus) (hn31 : n < 2 ^ 31) :
    ReleaseWordMatches ({ low := n, high := 0 } : RefcountWord) c := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show n < refcountLaneModulus
      exact hnmod
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro h
      rw [himm] at h
      cases h
    · intro _
      exact ⟨href.symm, by rw [href]; exact hnmod, rfl⟩
  · intro _
    rw [href]
    exact hn31

private theorem slotArray_wf_of_prefix {α : Type} (xs : List (Option α))
    (cap : Nat) (hlen : xs.length ≤ cap) :
    ({ capacity := cap,
       slots := xs ++ List.replicate (cap - xs.length) none,
       count := xs.length } : SlotArray α).WF := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le hlen
  · exact hlen
  · intro i hci hic
    change xs.length ≤ i at hci
    change i < cap at hic
    have hnot : ¬ i < xs.length := by omega
    have hj : i - xs.length < cap - xs.length := by omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt hnot)]
    rw [List.getElem?_replicate]
    simp [hj]

/-! ## Tiny-shaped slot frame and release trace -/

@[reducible] def tinyHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .list [1, 7], refcnt := 2, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] },
          refcnt := 2, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] },
          refcnt := 1, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] },
          refcnt := 2, immortal := false }),
    (7, { obj := .dict [(4, 6), (5, 6)], refcnt := 1, immortal := false }),
    (8, { obj := .int { sign := .positive, digits := [12345] },
          refcnt := 1, immortal := false }) ]

@[reducible] def tinyInv : Invocation :=
  { heap := tinyHeap, owned := [4, 3, 3], borrowed := [],
    err := sampleInvocation.err }

@[reducible] def tinyCell3Start : HeapObject :=
  { obj := .list [1, 7], refcnt := 2, immortal := false }

@[reducible] def tinyCell3After1 : HeapObject :=
  { obj := .list [1, 7], refcnt := 1, immortal := false }

@[reducible] def tinyCell4Start : HeapObject :=
  { obj := .str { kind := .ascii, codePoints := [0x61] },
    refcnt := 2, immortal := false }

@[reducible] def tinySlotSlots : List (Option ObjId) :=
  [some 3, some 3, some 4]

@[reducible] def tinySlotArray : SlotArray ObjId :=
  { capacity := 34
    slots := tinySlotSlots ++ List.replicate (34 - tinySlotSlots.length) none
    count := tinySlotSlots.length }

@[reducible] def tinyInv1 : Invocation := tinyInv.releaseOne 3
@[reducible] def tinyInv2 : Invocation := tinyInv1.releaseOne 3
@[reducible] def tinyInv3 : Invocation := tinyInv2.releaseOne 4

private theorem tinyInv_multiSafe :
    Invocation.MultiSafe sampleSingletons tinyInv := by
  decide

private theorem tinySlotArray_wf : tinySlotArray.WF := by
  simpa [tinySlotArray, tinySlotSlots] using
    slotArray_wf_of_prefix (α := ObjId) [some 3, some 3, some 4] 34 (by decide)

private theorem tinySlotArray_active :
    tinySlotArray.activeIds = [3, 3, 4] := by
  decide

private theorem tinySlotArray_bound (o : ObjId) :
    tinySlotArray.activeIds.occurs o ≤ tinyInv.owned.occurs o := by
  rw [tinySlotArray_active]
  by_cases h3 : o = 3
  · subst o
    simp [tinyInv, List.occurs]
  · by_cases h4 : o = 4
    · subst o
      simp [h3, tinyInv, List.occurs]
    · have h3' : (3 : ObjId) ≠ o := fun h => h3 h.symm
      have h4' : (4 : ObjId) ≠ o := fun h => h4 h.symm
      simp [h3, h3', h4, h4', tinyInv, List.occurs]

private theorem tinyInv_lookup3 :
    tinyInv.heap.lookup 3 = some tinyCell3Start := by
  unfold tinyInv tinyHeap tinyCell3Start
  rfl

private theorem tinyInv_lookup4 :
    tinyInv.heap.lookup 4 = some tinyCell4Start := by
  unfold tinyInv tinyHeap tinyCell4Start
  rfl

private theorem tinyInv1_lookup3 :
    tinyInv1.heap.lookup 3 = some tinyCell3After1 := by
  unfold tinyInv1 tinyInv tinyHeap tinyCell3After1
  rfl

private theorem tinyInv1_lookup4 :
    tinyInv1.heap.lookup 4 = some tinyCell4Start := by
  unfold tinyInv1 tinyInv tinyHeap tinyCell4Start
  rfl

private theorem tinyInv2_lookup3 :
    tinyInv2.heap.lookup 3 = none := by
  unfold tinyInv2 tinyInv1 tinyInv tinyHeap
  rfl

private theorem tinyInv2_lookup4 :
    tinyInv2.heap.lookup 4 = some tinyCell4Start := by
  unfold tinyInv2 tinyInv1 tinyInv tinyHeap tinyCell4Start
  rfl

private theorem tinyInv_errRefs : tinyInv.errRefs = [6] := by
  unfold tinyInv sampleInvocation Invocation.errRefs
  rfl

private theorem tinyInv2_errRefs : tinyInv2.errRefs = [6] := by
  unfold tinyInv2 tinyInv1 Invocation.releaseOne
  change tinyInv.errRefs = [6]
  exact tinyInv_errRefs

private theorem tinyInv_releaseTrace :
    ReleaseTrace sampleSingletons tinyInv tinySlotArray.activeIds tinyInv3 := by
  rw [tinySlotArray_active]
  have hw4 : ReleaseWordMatches ({ low := 2, high := 0 } : RefcountWord)
      tinyCell4Start :=
    releaseWordMatches_ordinary (c := tinyCell4Start) (n := 2)
      rfl rfl (by decide) (by decide)
  have hw3b : ReleaseWordMatches ({ low := 1, high := 0 } : RefcountWord)
      tinyCell3After1 :=
    releaseWordMatches_ordinary (c := tinyCell3After1) (n := 1)
      rfl rfl (by decide) (by decide)
  have hw3a : ReleaseWordMatches ({ low := 2, high := 0 } : RefcountWord)
      tinyCell3Start :=
    releaseWordMatches_ordinary (c := tinyCell3Start) (n := 2)
      rfl rfl (by decide) (by decide)
  have hstep3 : ReleaseTrace sampleSingletons tinyInv2 [4] tinyInv3 :=
    ReleaseTrace.cons (s := tinyInv2) (t := tinyInv3) (o := 4)
      (c := tinyCell4Start) (w := { low := 2, high := 0 })
      (by decide) (by decide) tinyInv2_lookup4 hw4
      (ReleaseTrace.nil tinyInv3)
  have hstep2 : ReleaseTrace sampleSingletons tinyInv1 [3, 4] tinyInv3 :=
    ReleaseTrace.cons (s := tinyInv1) (t := tinyInv3) (o := 3)
      (c := tinyCell3After1) (w := { low := 1, high := 0 })
      (by decide) (by decide) tinyInv1_lookup3 hw3b hstep3
  exact ReleaseTrace.cons (s := tinyInv) (t := tinyInv3) (o := 3)
    (c := tinyCell3Start) (w := { low := 2, high := 0 })
    (by decide) (by decide) tinyInv_lookup3 hw3a hstep2

private theorem tinySlotFrame_herr :
    ∀ o ∈ tinySlotArray.activeIds, o ∉ tinyInv.errRefs := by
  intro o ho
  rw [tinySlotArray_active] at ho
  rw [tinyInv_errRefs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h <;> (subst o; decide)

theorem witness_tiny_slot_frame_errdefer :
    ∃ (S : Singletons) (f : OwnershipFrame) (t : Invocation),
      let cap := 64 / 2 + 2
      f.slots.capacity = cap ∧ f.Valid S ∧
      f.slots.activeIds ≠ [] ∧
      ReleaseTrace S f.inv f.slots.activeIds t ∧
      Invocation.MultiSafe S t ∧
      (f.clearActive.slots.activeIds = []) ∧
      (f.clearActive.slots.WF) := by
  let f : OwnershipFrame := { inv := tinyInv, slots := tinySlotArray }
  let t : Invocation := tinyInv3
  have hv : f.Valid sampleSingletons :=
    ⟨tinyInv_multiSafe, tinySlotArray_wf, tinySlotArray_bound⟩
  have herr : ∀ o ∈ f.slots.activeIds, o ∉ f.inv.errRefs :=
    tinySlotFrame_herr
  have htrace : ReleaseTrace sampleSingletons f.inv f.slots.activeIds t :=
    tinyInv_releaseTrace
  have hrel := f.releaseActive_contract hv herr htrace
  refine ⟨sampleSingletons, f, t, ?_⟩
  refine ⟨by decide, hv, ?_, htrace, hrel.1, ?_, ?_⟩
  · have hact : f.slots.activeIds = [3, 3, 4] := tinySlotArray_active
    rw [hact]
    decide
  · exact hrel.2.2.2.2.2
  · exact hrel.2.2.2.2.1

theorem witness_tiny_slot_frame_release_effects :
    let f : OwnershipFrame := { inv := tinyInv, slots := tinySlotArray }
    let t : Invocation := tinyInv3
    f.Valid sampleSingletons ∧
      (∀ o, t.owned.occurs o =
        f.inv.owned.occurs o - f.slots.activeIds.occurs o) ∧
      t.owned.occurs 3 = 0 ∧
      t.owned.occurs 4 = 0 ∧
      t.owned = [] ∧
      f.clearActive.slots.activeIds = [] ∧
      f.clearActive.slots.WF := by
  let f : OwnershipFrame := { inv := tinyInv, slots := tinySlotArray }
  let t : Invocation := tinyInv3
  have hv : f.Valid sampleSingletons :=
    ⟨tinyInv_multiSafe, tinySlotArray_wf, tinySlotArray_bound⟩
  have htrace : ReleaseTrace sampleSingletons f.inv f.slots.activeIds t :=
    tinyInv_releaseTrace
  have hrel := f.releaseActive_contract hv tinySlotFrame_herr htrace
  have hocc := hrel.2.2.1
  refine ⟨hv, hocc, ?_, ?_, ?_, hrel.2.2.2.2.2, hrel.2.2.2.2.1⟩
  · have h := hocc 3
    simpa [f, tinyInv, tinySlotArray_active, List.occurs] using h
  · have h := hocc 4
    simpa [f, tinyInv, tinySlotArray_active, List.occurs] using h
  · change tinyInv3.owned = []
    decide

/-! ## Concrete errdefer/normal selection -/

private def unwindInc : UnwindAction Nat Unit := ⟨fun n => .ok (n + 1)⟩
private def unwindDouble : UnwindAction Nat Unit := ⟨fun n => .ok (n * 2)⟩
private def unwindFail : UnwindAction Nat Unit := ⟨fun _ => .error ()⟩
private def unwindPartialFail : UnwindAction Nat Unit :=
  ⟨fun n => if n = 0 then .ok 1 else .error ()⟩

private def unwindNormalEntry : UnwindEntry Nat Unit :=
  { kind := .normal, action := unwindInc }

private def unwindErrEntry : UnwindEntry Nat Unit :=
  { kind := .err, action := unwindDouble }

private def unwindTrailEntry : UnwindEntry Nat Unit :=
  { kind := .normal, action := unwindInc }

private def unwindFailEntry : UnwindEntry Nat Unit :=
  { kind := .normal, action := unwindFail }

private def unwindPartialEntry : UnwindEntry Nat Unit :=
  { kind := .normal, action := unwindPartialFail }

private def sampleUnwindStack : UnwindStack Nat Unit :=
  [unwindNormalEntry, unwindErrEntry, unwindTrailEntry]

private def unwindPartialStack : UnwindStack Nat Unit :=
  [unwindPartialEntry]

theorem witness_errdefer_selection_distinction :
    UnwindStack.selected false sampleUnwindStack =
        [unwindNormalEntry, unwindTrailEntry] ∧
      UnwindStack.selected true sampleUnwindStack = sampleUnwindStack ∧
      UnwindStack.runUnwind
        (UnwindStack.selected false sampleUnwindStack) 0 = .ok 2 ∧
      UnwindStack.runUnwind
        (UnwindStack.selected true sampleUnwindStack) 0 = .ok 3 := by
  have hselFalse : UnwindStack.selected false sampleUnwindStack =
      [unwindNormalEntry, unwindTrailEntry] := by
    simp [sampleUnwindStack, UnwindStack.selected, unwindNormalEntry,
      unwindErrEntry, unwindTrailEntry]
  have hselTrue : UnwindStack.selected true sampleUnwindStack =
      sampleUnwindStack := UnwindStack.selected_true _
  have hrunFalse : UnwindStack.runUnwind
      (UnwindStack.selected false sampleUnwindStack) 0 = .ok 2 := by
    rw [hselFalse]
    simp [UnwindStack.runUnwind, unwindNormalEntry, unwindTrailEntry, unwindInc]
  have hrunTrue : UnwindStack.runUnwind
      (UnwindStack.selected true sampleUnwindStack) 0 = .ok 3 := by
    rw [hselTrue]
    simp [UnwindStack.runUnwind, sampleUnwindStack, unwindNormalEntry,
      unwindErrEntry, unwindTrailEntry, unwindInc, unwindDouble]
  exact ⟨hselFalse, hselTrue, hrunFalse, hrunTrue⟩

theorem witness_unwind_error_prefix_stops :
    UnwindStack.runUnwind [unwindFailEntry] 5 = .error () ∧
      UnwindStack.runUnwind ([unwindFailEntry] ++ [unwindNormalEntry]) 5 =
        .error () ∧
      UnwindStack.runUnwind [unwindFailEntry, unwindNormalEntry] 5 =
        .error () := by
  have hfail : UnwindStack.runUnwind [unwindFailEntry] 5 = .error () := by
    simp [UnwindStack.runUnwind, unwindFailEntry, unwindFail]
  have hpref : UnwindStack.runUnwind
      ([unwindFailEntry] ++ [unwindNormalEntry]) 5 = .error () :=
    UnwindStack.runUnwind_error_prefix [unwindFailEntry] [unwindNormalEntry]
      5 () hfail
  refine ⟨hfail, hpref, ?_⟩
  simpa using hpref

theorem witness_unwind_preserves_with_failing_action :
    UnwindStack.runUnwind unwindPartialStack 0 = .ok 1 ∧
      (1 : Nat) ≥ 0 ∧
      UnwindStack.runUnwind unwindPartialStack 1 = .error () := by
  have hok : UnwindStack.runUnwind unwindPartialStack 0 = .ok 1 := by
    simp [unwindPartialStack, UnwindStack.runUnwind, unwindPartialEntry,
      unwindPartialFail]
  have herr : UnwindStack.runUnwind unwindPartialStack 1 = .error () := by
    simp [unwindPartialStack, UnwindStack.runUnwind, unwindPartialEntry,
      unwindPartialFail]
  have hpres : (1 : Nat) ≥ 0 := by
    apply UnwindStack.runUnwind_preserves (P := fun n : Nat => n ≥ 0)
      (st := unwindPartialStack) (s := 0) (t := 1)
    · exact hok
    · decide
    · intro e he x y hrun hx
      have he' : e = unwindPartialEntry := by
        simpa [unwindPartialStack] using he
      subst he'
      simp [unwindPartialEntry, unwindPartialFail] at hrun
      by_cases hx0 : x = 0
      · rw [ite_eq_left hx0] at hrun
        injection hrun with hy
        omega
      · rw [ite_eq_right hx0] at hrun
        cases hrun
  exact ⟨hok, hpres, herr⟩

/-! ## Container ownership transfer and trailing release -/

@[reducible] def witnessEnv : Zjson.CPython.Env :=
  { layout := CpythonLayout.pinned
    unicodeProbe := pinnedUnicodeProbe
    unicodeOk := witness_pinnedUnicodeProbe
    longProbe := pinnedLongProbe
    longOk := witness_pinnedLongProbe
    bytesResizeReady := true
    privateLinked := true }

private theorem witnessEnv_sequence :
    witnessEnv.layout.sequence.Assumptions := by decide

@[reducible] def listOwnershipFrame : OwnershipFrame :=
  { inv := sampleInvocation,
    slots := { capacity := 1, slots := [some 3], count := 1 } }

private theorem listOwnershipFrame_valid :
    listOwnershipFrame.Valid sampleSingletons := by
  have hms : Invocation.MultiSafe sampleSingletons sampleInvocation :=
    (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe
  have hwf : listOwnershipFrame.slots.WF := by
    refine ⟨rfl, by decide, ?_⟩
    intro i hi hic
    change 1 ≤ i at hi
    change i < 1 at hic
    omega
  refine ⟨hms, hwf, ?_⟩
  intro o
  change ([3] : List ObjId).occurs o ≤ ([3] : List ObjId).occurs o
  exact Nat.le_refl _

@[reducible] def tinyListResult : Invocation :=
  listInstall (sampleInvocation.alloc 9 (.list [])) 9 [some 3]

@[reducible] def tinyListCell : HeapObject :=
  { obj := .list [3], refcnt := 1, immortal := false }

private theorem sampleInvocation_alloc9_lookup :
    (sampleInvocation.alloc 9 (.list [])).heap.lookup 9 =
      some { obj := .list [], refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

private theorem tinyList_lookup :
    tinyListResult.heap.lookup 9 = some tinyListCell := by
  unfold tinyListResult listInstall Invocation.alloc
  change ((sampleInvocation.heap ++
      [(9, ({ obj := .list [], refcnt := 1, immortal := false } : HeapObject))]).modify 9
    (fun c => { c with obj := .list (listSlotChildren [some 3]) })).lookup 9 =
      some tinyListCell
  rw [Heap.lookup_modify_self]
  have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp [tinyListCell, listSlotChildren]

private theorem tinyList_errRefs : tinyListResult.errRefs = [6] := by
  unfold tinyListResult listInstall Invocation.alloc
  change sampleInvocation.errRefs = [6]
  exact tinyInv_errRefs

private theorem tinyList_newListFromRefsDenotes :
    newListFromRefsDenotes witnessEnv sampleInvocation [some 3] (.newRef 9)
      tinyListResult := by
  refine Or.inr ⟨[], 9, sampleInvocation.alloc 9 (.list []), ?_, ?_, ?_, rfl, rfl⟩
  · unfold listNew
    refine ⟨?_, rfl⟩
    refine ⟨9, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  · refine ⟨{ obj := .list [], refcnt := 1, immortal := false },
      sampleInvocation_alloc9_lookup, rfl, rfl, (by decide)⟩
  · decide

private theorem tinyList_hcount :
    ∀ x, (listSlotChildren [some 3]).occurs x ≤
      sampleInvocation.owned.occurs x := by
  intro x
  change ([3] : List ObjId).occurs x ≤ ([3] : List ObjId).occurs x
  exact Nat.le_refl _

theorem witness_tiny_container_transfer_trailing :
    ∃ (S : Singletons) (E : Zjson.CPython.Env) (f : OwnershipFrame)
      (slots : List (Option ObjId)) (r : ApiResult) (t : Invocation)
      (res : ObjId) (c : HeapObject) (w : RefcountWord),
      f.Valid S ∧
      newListFromRefsDenotes E f.inv slots r t ∧
      (∀ x, (listSlotChildren slots).occurs x ≤ f.inv.owned.occurs x) ∧
      Invocation.MultiSafe S t ∧
      (∃ out : List Arg, ∃ l : ObjId,
        r = .newRef l ∧ t.owned.occurs l ≥ 1) ∧
      res ∈ t.owned ∧ res ∉ t.errRefs ∧
      t.heap.lookup res = some c ∧ ReleaseWordMatches w c ∧
      Invocation.MultiSafe S (t.releaseOne res) ∧
      (t.releaseOne res).owned.occurs res = t.owned.occurs res - 1 := by
  let S := sampleSingletons
  let E := witnessEnv
  let f := listOwnershipFrame
  let slots : List (Option ObjId) := [some 3]
  let r : ApiResult := .newRef 9
  let t := tinyListResult
  let res : ObjId := 9
  let c := tinyListCell
  let w : RefcountWord := { low := 1, high := 0 }
  have hv : f.Valid S := listOwnershipFrame_valid
  have hden : newListFromRefsDenotes E f.inv slots r t :=
    tinyList_newListFromRefsDenotes
  have hcount : ∀ x, (listSlotChildren slots).occurs x ≤ f.inv.owned.occurs x :=
    tinyList_hcount
  have hfin := OwnershipFrame.finishList_contract (S := S) (E := E)
    (f := f) (slots := slots) (r := r) (t := t)
    witnessEnv_sequence hv rfl hcount hden
  have hmulti : Invocation.MultiSafe S t := hfin.1
  have hocc9 : t.owned.occurs 9 = 1 := by
    rcases hfin.2.1 with ⟨out, e, herr⟩ | ⟨out, l, c', hr, hlook, hcobj,
      hlmem, hocc, hlay⟩
    · unfold listNew at herr
      obtain ⟨hrnull, -, -, -⟩ := herr
      simp [r] at hrnull
    · have hl9 : l = 9 := by
        injection hr with h
        exact h.symm
      subst l
      have h := hocc 9
      simpa [f, listOwnershipFrame, slots, listSlotChildren,
        sampleInvocation, List.occurs] using h
  have hocc9pos : t.owned.occurs 9 ≥ 1 := by rw [hocc9]; decide
  have hown9 : res ∈ t.owned := by
    by_cases hmem : res ∈ t.owned
    · exact hmem
    · exfalso
      have hz := List.occurs_eq_zero_of_not_mem hmem
      rw [hocc9] at hz
      omega
  have herr9 : res ∉ t.errRefs := by
    rw [tinyList_errRefs]
    decide
  have hword : ReleaseWordMatches w c :=
    releaseWordMatches_ordinary (c := tinyListCell) (n := 1)
      rfl rfl (by decide) (by decide)
  have hrel := trailingRelease_multiSafe (S := S) (s := t) (o := res)
    (c := c) (w := w) hmulti hown9 herr9 tinyList_lookup hword
  exact ⟨S, E, f, slots, r, t, res, c, w, hv, hden, hcount, hmulti,
    ⟨[], 9, rfl, hocc9pos⟩, hown9, herr9, tinyList_lookup, hword,
    hrel.1, hrel.2.1⟩

/-! ## Dict finish and odd-tail witnesses -/

@[reducible] def emptyDictFrame : OwnershipFrame :=
  { inv := sampleInvocation, slots := SlotArray.empty 0 }

private theorem emptyDictFrame_valid :
    emptyDictFrame.Valid sampleSingletons := by
  have hms : Invocation.MultiSafe sampleSingletons sampleInvocation :=
    (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe
  refine ⟨hms, SlotArray.empty_wf (α := ObjId) 0, ?_⟩
  intro o
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  simp [List.occurs]

@[reducible] def tinyEmptyDictResult : Invocation :=
  sampleInvocation.alloc 9 (.dict [])

private theorem tinyEmptyDictDenotes :
    newDictFromRefsDenotes sampleSingletons witnessEnv sampleInvocation []
      (.newRef 9) tinyEmptyDictResult [] := by
  have hpost : (dictNew witnessEnv).postOk sampleInvocation []
      (.newRef 9) [] tinyEmptyDictResult := by
    unfold dictNew
    dsimp only
    refine ⟨?_, rfl⟩
    refine ⟨9, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  have hlook : tinyEmptyDictResult.heap.lookup 9 =
      some { obj := .dict [], refcnt := 1, immortal := false } := by
    unfold tinyEmptyDictResult Invocation.alloc
    have hfresh : (9 : ObjId) ∉ sampleInvocation.heap.objects := by decide
    rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
    simp
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨⟨[], [], by simp [livePairSlots], by decide⟩, 9,
    tinyEmptyDictResult, tinyEmptyDictResult, [], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Or.inl ⟨rfl, [], hpost⟩, rfl, ?_, ?_⟩
    · decide
    · exact ⟨{ obj := .dict [], refcnt := 1, immortal := false }, hlook, rfl⟩
  · intro p hp
    cases hp
  · exact DictLoopTrace.nil tinyEmptyDictResult
  · simp [clearedSlots, clearedPairsSlots]

theorem witness_tiny_dict_finish_empty_pairs :
    let f : OwnershipFrame := emptyDictFrame
    let t := tinyEmptyDictResult
    f.Valid sampleSingletons ∧
      f.activeSlots = [] ∧
      newDictFromRefsDenotes sampleSingletons witnessEnv sampleInvocation []
        (.newRef 9) t [] ∧
      Invocation.MultiSafe sampleSingletons t ∧
      f.clearActive.slots.WF := by
  let f := emptyDictFrame
  let t := tinyEmptyDictResult
  have hv := emptyDictFrame_valid
  have hden := tinyEmptyDictDenotes
  have hcount : ∀ x, (dictSlotIds []).occurs x ≤
      sampleInvocation.owned.occurs x := by
    intro x
    simp [dictSlotIds, List.occurs]
  have hfin := OwnershipFrame.finishDict_contract (S := sampleSingletons)
    (E := witnessEnv) (f := f) (slots := []) (outSlots := [])
    (r := .newRef 9) (t := t) hv rfl hcount hden
  exact ⟨hv, by decide, hden, hfin.1, hfin.2.2⟩

@[reducible] def tinyDictSplit : DictSlotSplit [some 4, some 5, some 6] :=
  { pairs := [(4, 5)]
    tail := [some 6]
    split := by decide
    tailLen := by decide }

theorem witness_tiny_dict_odd_tail :
    clearedSlots [(4, 5)] [some 6] = [none, none, some 6] ∧
      (∃ sp : DictSlotSplit [some 4, some 5, some 6],
        sp.pairs = [(4, 5)] ∧ sp.tail = [some 6] ∧
        clearedSlots sp.pairs sp.tail = [none, none, some 6] ∧
        (clearedSlots sp.pairs sp.tail).getD 2 none = some 6) ∧
      Invocation.MultiSafe sampleSingletons (sampleInvocation.alloc 9 (.dict [])) := by
  refine ⟨witness_clearedSlots_odd_tail,
    ⟨tinyDictSplit, rfl, rfl, ?_, ?_⟩,
    witness_newDictFromRefs_empty_pairs.2⟩
  · simpa using witness_clearedSlots_odd_tail
  · decide

/-! ## M1 allocation rollback and clearError -/

theorem witness_tiny_clearError_mem_wf :
    ∃ (S : Singletons) (s : Invocation) (m : Mem) (f : AllocFrame),
      Invocation.MultiSafe S s ∧ s.err ≠ none ∧
      Invocation.MultiSafe S s.clearErr ∧ s.clearErr.err = none ∧
      m.WF ∧ (f.rollback m).WF := by
  let S := sampleSingletons
  let s := sampleInvocation
  let p : Ptr := (Mem.empty.alloc 8 .zig).1
  let m : Mem := (Mem.empty.alloc 8 .zig).2
  let f : AllocFrame := AllocFrame.empty.push p
  have hms : Invocation.MultiSafe S s :=
    (by decide : Invocation.Safe S s).toMultiSafe
  have hclear : Invocation.MultiSafe S s.clearErr :=
    Zjson.MemoryBridge.Invocation.clearErr_multiSafe hms
  have hmwf : m.WF := Mem.alloc_wf Mem.empty_WF 8 .zig
  have hroll : (f.rollback m).WF := by
    have h := AllocFrame.m1Alloc_push_rollback (m := Mem.empty) (n := 8)
      Mem.empty_WF
    simpa [f, m, p] using h.1
  refine ⟨S, s, m, f, hms, ?_, hclear, rfl, hmwf, hroll⟩
  simp [s, sampleInvocation]

theorem witness_tiny_m1Alloc_rollback_kills :
    let p : Ptr := (Mem.empty.alloc 8 .zig).1
    let m : Mem := (Mem.empty.alloc 8 .zig).2
    let f : AllocFrame := AllocFrame.empty.push p
    (f.rollback m).WF ∧ (f.rollback m).cells p.prov.id = none ∧
      m.cells p.prov.id ≠ none := by
  let p : Ptr := (Mem.empty.alloc 8 .zig).1
  let m : Mem := (Mem.empty.alloc 8 .zig).2
  let f : AllocFrame := AllocFrame.empty.push p
  have h := AllocFrame.m1Alloc_push_rollback (m := Mem.empty) (n := 8)
    Mem.empty_WF
  obtain ⟨c, hc, -, -, -, -, -⟩ := Mem.alloc_cell_full Mem.empty 8 .zig
  refine ⟨by simpa [f, m, p] using h.1,
    by simpa [f, m, p] using h.2.1, ?_⟩
  have hc' : m.cells p.prov.id = some c := by
    simpa [m, p] using hc
  rw [hc']
  simp

/-! ## Parser-shaped Z0 construct/frame/unwind witness -/

def parserSpan : Zjson.Core.Span := ⟨0, 100⟩

def parserV1 : Val := .scalar (.int false 32 1)
def parserV7 : Val := .scalar (.int false 32 7)
def parserV99 : Val := .scalar (.int false 32 99)
def parserV88 : Val := .scalar (.int false 32 88)

def parserShapeErrBody : Stmt :=
  .assign parserSpan 0 (.intLit parserSpan Ty.u32 99)

def parserShapeWhileBody : Stmt :=
  .assign parserSpan 0 (.intLit parserSpan Ty.u32 88)

def parserShapeWhile : Stmt :=
  .while parserSpan (.boolLit parserSpan false) none parserShapeWhileBody

def parserShapeRet : Stmt :=
  .ret parserSpan (.local parserSpan 0 Ty.u32)

def parserShapeSeqWhileRet : Stmt :=
  .seq parserSpan parserShapeWhile parserShapeRet

def parserShapeErrDefer : Defer :=
  { isErr := true, body := parserShapeErrBody }

def parserShapeSeqErr : Stmt :=
  .seq parserSpan (.errdeferStmt parserSpan parserShapeErrBody)
    parserShapeSeqWhileRet

def parserShapeAssign7 : Stmt :=
  .assign parserSpan 0 (.intLit parserSpan Ty.u32 7)

def parserShapeSeqAssign : Stmt :=
  .seq parserSpan parserShapeAssign7 parserShapeSeqErr

def parserShapeBody : Stmt :=
  .decl parserSpan .var 0 Ty.u32 (.intLit parserSpan Ty.u32 1)
    parserShapeSeqAssign

def parserShapeFunc : Func :=
  { span := parserSpan
    id := 0
    params := []
    ret := Ty.u32
    body := parserShapeBody }

def parserShapeProgram : Program :=
  { funcs := [parserShapeFunc]
    externs := []
    asserts := []
    entry := 0
    layout := []
    globals := []
    tables := [] }

def parserShapeState1 : State :=
  { initialState with env := [⟨0, parserV1, .var⟩], defers := [] }

def parserShapeState7 : State :=
  { initialState with env := [⟨0, parserV7, .var⟩], defers := [] }

def parserShapeStateErr : State :=
  { parserShapeState7 with defers := [parserShapeErrDefer] }

def parserShapeState99 : State :=
  { initialState with env := [⟨0, parserV99, .var⟩], defers := [] }

theorem witness_parserShape_wf : parserShapeProgram.wf = true := by
  decide

private theorem parserExpr_boolLit (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Zjson.Core.Span) (b : Bool) :
    runTask p o (fuel + 1) (.expr st (.boolLit s b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [runTask.eq_def]

theorem witness_parserShape_denotation :
    ∃ st, call parserShapeProgram ExternOracle.never 18 0 [] initialState =
        .ok parserV7 st ∧
      st = initialState ∧
      UnwindStack.runUnwind
        (UnwindStack.selected false
          (z0DeferEntries parserShapeProgram ExternOracle.never 9 false
            [parserShapeErrDefer]))
        parserShapeState7 = .ok parserShapeState7 ∧
      UnwindStack.runUnwind
        (UnwindStack.selected true
          (z0DeferEntries parserShapeProgram ExternOracle.never 9 true
            [parserShapeErrDefer]))
        parserShapeState7 = .ok parserShapeState99 ∧
      UnwindStack.selected false
        (z0DeferEntries parserShapeProgram ExternOracle.never 9 false
          [parserShapeErrDefer]) = [] ∧
      Env.lookup parserShapeState99.env 0 =
        some ⟨0, parserV99, .var⟩ := by
  let p := parserShapeProgram
  let o := ExternOracle.never
  have hof1 : Val.ofIntAt? Ty.u32 1 = some parserV1 := by
    simp [parserV1, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hof7 : Val.ofIntAt? Ty.u32 7 = some parserV7 := by
    simp [parserV7, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hof88 : Val.ofIntAt? Ty.u32 88 = some parserV88 := by
    simp [parserV88, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hof99 : Val.ofIntAt? Ty.u32 99 = some parserV99 := by
    simp [parserV99, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  -- Boolean condition and while loop.
  have hCond10 : runTask p o 10
      (.expr parserShapeStateErr (.boolLit parserSpan false)) =
      .ev (.ok (.scalar (.bool false)) parserShapeStateErr) :=
    parserExpr_boolLit p o 9 parserShapeStateErr parserSpan false
  have hLoop11 : runTask p o 11
      (.loop parserShapeStateErr (.boolLit parserSpan false) none
        parserShapeWhileBody) = .ex (.normal parserShapeStateErr) :=
    runTask_loop_cond_false p o 10 parserShapeStateErr parserShapeStateErr
      (.boolLit parserSpan false) none parserShapeWhileBody hCond10
  have hWhile12 : runTask p o 12
      (.stmt parserShapeStateErr parserShapeWhile) =
      .ex (.normal parserShapeStateErr) := by
    change runTask p o 12 (.stmt parserShapeStateErr
      (.while parserSpan (.boolLit parserSpan false) none
        parserShapeWhileBody)) = .ex (.normal parserShapeStateErr)
    rw [runTask_stmt_while p o 11 parserShapeStateErr parserSpan
      (.boolLit parserSpan false) none parserShapeWhileBody]
    exact hLoop11
  -- Return of the assigned local.
  have hLook7 : Env.lookup parserShapeStateErr.env 0 =
      some ⟨0, parserV7, .var⟩ := by
    simp [parserShapeStateErr, parserShapeState7, Env.lookup]
  have hExpr11 : runTask p o 11
      (.expr parserShapeStateErr (.local parserSpan 0 Ty.u32)) =
      .ev (.ok parserV7 parserShapeStateErr) :=
    runTask_expr_local p o 10 parserShapeStateErr parserSpan 0 Ty.u32
      ⟨0, parserV7, .var⟩ hLook7
  have hRet12 : runTask p o 12 (.stmt parserShapeStateErr parserShapeRet) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeRet] using
      runTask_stmt_ret p o 11 parserShapeStateErr parserShapeStateErr
        parserSpan (.local parserSpan 0 Ty.u32) parserV7 hExpr11
  have hSeqWhileRet13 : runTask p o 13
      (.stmt parserShapeStateErr parserShapeSeqWhileRet) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeSeqWhileRet] using
      runTask_stmt_seq_normal p o 12 parserShapeStateErr parserShapeStateErr
        parserSpan parserShapeWhile parserShapeRet
        (.ex (.returned parserV7 parserShapeStateErr)) hWhile12 hRet12
  -- Errdefer registration and normal cleanup.
  have hErrdefer13 : runTask p o 13
      (.stmt parserShapeState7
        (.errdeferStmt parserSpan parserShapeErrBody)) =
      .ex (.normal parserShapeStateErr) := by
    simpa [parserShapeStateErr, parserShapeErrDefer, parserShapeState7,
      parserShapeState1, initialState] using
      runTask_stmt_errdeferStmt p o 12 parserShapeState7 parserSpan
        parserShapeErrBody
  have hSeqErr14 : runTask p o 14
      (.stmt parserShapeState7 parserShapeSeqErr) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeSeqErr] using
      runTask_stmt_seq_normal p o 13 parserShapeState7 parserShapeStateErr
        parserSpan (.errdeferStmt parserSpan parserShapeErrBody)
        parserShapeSeqWhileRet
        (.ex (.returned parserV7 parserShapeStateErr)) hErrdefer13
        hSeqWhileRet13
  -- Assignment of 7 and literal init for the declaration.
  have hLit7_13 : runTask p o 13
      (.expr parserShapeState1 (.intLit parserSpan Ty.u32 7)) =
      .ev (.ok parserV7 parserShapeState1) :=
    runTask_expr_intLit p o 12 parserShapeState1 parserSpan Ty.u32 7 parserV7 hof7
  have hass7 : Env.assign? parserShapeState1.env 0 parserV7 =
      .ok parserShapeState7.env := by
    simp [parserShapeState1, parserShapeState7, initialState, Env.assign?]
  have hAssign7_14 : runTask p o 14
      (.stmt parserShapeState1 parserShapeAssign7) =
      .ex (.normal parserShapeState7) := by
    simpa [parserShapeAssign7, parserShapeState7, parserShapeState1,
      initialState]
      using runTask_stmt_assign_ok p o 13 parserShapeState1 parserShapeState1
        parserSpan 0 (.intLit parserSpan Ty.u32 7) parserV7
        parserShapeState7.env hLit7_13 hass7
  have hSeqAssign15 : runTask p o 15
      (.stmt parserShapeState1 parserShapeSeqAssign) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeSeqAssign] using
      runTask_stmt_seq_normal p o 14 parserShapeState1 parserShapeState7
        parserSpan parserShapeAssign7 parserShapeSeqErr
        (.ex (.returned parserV7 parserShapeStateErr)) hAssign7_14 hSeqErr14
  have hLit1_15 : runTask p o 15
      (.expr initialState (.intLit parserSpan Ty.u32 1)) =
      .ev (.ok parserV1 initialState) :=
    runTask_expr_intLit p o 14 initialState parserSpan Ty.u32 1 parserV1 hof1
  have hBodyDecl15 : runTask p o 15
      (.stmt { initialState with
          env := ⟨0, parserV1, .var⟩ :: initialState.env, defers := [] }
        parserShapeSeqAssign) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeState1, initialState] using hSeqAssign15
  have hDecl16 : runTask p o 16 (.stmt initialState parserShapeBody) =
      .ex (.returned parserV7 parserShapeStateErr) := by
    simpa [parserShapeBody] using
      runTask_stmt_decl_ok p o 15 initialState initialState parserSpan .var
        0 Ty.u32 (.intLit parserSpan Ty.u32 1) parserShapeSeqAssign
        parserV1 (.ex (.returned parserV7 parserShapeStateErr))
        hLit1_15 hBodyDecl15
  -- Normal defer cleanup at the function body's block.
  have hDefers16 : runTask p o 16
      (.defers parserShapeState7 false [parserShapeErrDefer]) =
      .defs (.ok parserShapeState7) := by
    have hskip := runTask_defers_skip_error p o 15 parserShapeState7
      parserShapeErrDefer [] rfl
    have hnil := runTask_defers_nil p o 14 parserShapeState7 false
    rw [hskip]
    exact hnil
  have hBlock17 : runTask p o 17
      (.stmt initialState
        (Stmt.block parserShapeFunc.span parserShapeFunc.body)) =
      .ex (.returned parserV7 parserShapeState7) := by
    have h := runTask_stmt_block_returned p o 16 initialState
      parserShapeStateErr parserShapeState7 parserSpan parserShapeBody
      parserV7 (by simpa [parserShapeBody, parserShapeFunc, initialState]
        using hDecl16)
      (by simpa [parserShapeStateErr, parserShapeState7] using hDefers16)
    simpa [parserShapeState7, parserShapeFunc, initialState] using h
  have hFunc : p.func? 0 = some parserShapeFunc := by
    simp [p, parserShapeProgram, Program.func?, parserShapeFunc]
  have hlen : ([] : List Val).length = parserShapeFunc.params.length := rfl
  have hty : parserV7.hasTy parserShapeFunc.ret = true := by
    simp [parserV7, parserShapeFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun := runTask_call_succ_returned p o 17 0 [] initialState
    parserShapeFunc parserV7 parserShapeState7 hFunc hlen
    (by simpa [callBodyTask, parserShapeFunc, initialState, Env.ofParams]
      using hBlock17)
    hty
  have hfinal : ({ parserShapeState7 with
      env := initialState.env, defers := initialState.defers } : State) =
      initialState := by
    simp [parserShapeState7, parserShapeState1, initialState]
  have hCall : call p o 18 0 [] initialState = .ok parserV7 initialState := by
    simp only [call]
    rw [hCallRun, hfinal]
    simp [TaskRes.asRun]
  -- Error and normal bridge for the registered errdefer.
  have hLit99_8 : runTask p o 8
      (.expr parserShapeState7 (.intLit parserSpan Ty.u32 99)) =
      .ev (.ok parserV99 parserShapeState7) :=
    runTask_expr_intLit p o 7 parserShapeState7 parserSpan Ty.u32 99 parserV99 hof99
  have hass99 : Env.assign? parserShapeState7.env 0 parserV99 =
      .ok parserShapeState99.env := by
    simp [parserShapeState7, parserShapeState1, parserShapeState99,
      initialState, Env.assign?]
  have hAssign99_9 : runTask p o 9
      (.stmt parserShapeState7 parserShapeErrBody) =
      .ex (.normal parserShapeState99) := by
    simpa [parserShapeErrBody, parserShapeState7, parserShapeState1,
      parserShapeState99, initialState]
      using runTask_stmt_assign_ok p o 8 parserShapeState7 parserShapeState7
        parserSpan 0 (.intLit parserSpan Ty.u32 99) parserV99
        parserShapeState99.env hLit99_8 hass99
  have hbody9 : runTask p o 9
      (.stmt { parserShapeState7 with defers := [] } parserShapeErrDefer.body) =
      .ex (.normal parserShapeState99) := by
    simpa [parserShapeErrDefer, parserShapeState7] using hAssign99_9
  have hnil9 : runTask p o 9 (.defers parserShapeState99 true []) =
      .defs (.ok parserShapeState99) := by
    simpa [parserShapeState99] using
      runTask_defers_nil p o 8 parserShapeState99 true
  have hErrDefs10 : runTask p o 10
      (.defers parserShapeState7 true [parserShapeErrDefer]) =
      .defs (.ok parserShapeState99) :=
    runTask_defers_run_normal p o 9 parserShapeState7 parserShapeState99
      parserShapeState99 true parserShapeErrDefer []
      (.defs (.ok parserShapeState99)) (by decide) hbody9 hnil9 hnil9
  have hNormDefs10 : runTask p o 10
      (.defers parserShapeState7 false [parserShapeErrDefer]) =
      .defs (.ok parserShapeState7) := by
    have hskip := runTask_defers_skip_error p o 9 parserShapeState7
      parserShapeErrDefer [] rfl
    have hnil := runTask_defers_nil p o 8 parserShapeState7 false
    rw [hskip]
    exact hnil
  have hUnwindNorm : UnwindStack.runUnwind
      (UnwindStack.selected false
        (z0DeferEntries p o 9 false [parserShapeErrDefer]))
      parserShapeState7 = .ok parserShapeState7 := by
    rw [runUnwind_z0DeferEntries_normal p o 9 parserShapeState7
      [parserShapeErrDefer] (by decide)]
    simp [hNormDefs10, TaskRes.asDefs]
  have hUnwindErr : UnwindStack.runUnwind
      (UnwindStack.selected true
        (z0DeferEntries p o 9 true [parserShapeErrDefer]))
      parserShapeState7 = .ok parserShapeState99 := by
    rw [runUnwind_z0DeferEntries_errored p o 9 parserShapeState7
      [parserShapeErrDefer] (by decide)]
    simp [hErrDefs10, TaskRes.asDefs]
  have hSelFalse : UnwindStack.selected false
      (z0DeferEntries p o 9 false [parserShapeErrDefer]) = [] := by
    simp [z0DeferEntries, z0DeferEntries_nil, UnwindStack.selected,
      parserShapeErrDefer]
  have hLook99 : Env.lookup parserShapeState99.env 0 =
      some ⟨0, parserV99, .var⟩ := by
    simp [parserShapeState99, initialState, Env.lookup]
  refine ⟨initialState, ?_, rfl, ?_, ?_, ?_, hLook99⟩
  · simpa [p, o] using hCall
  · simpa [p, o] using hUnwindNorm
  · simpa [p, o] using hUnwindErr
  · simpa [p, o] using hSelFalse

/-! ## FC1 concrete construct and local-cell witnesses -/

def fc1ErrTy : Ty := .errorUnion [0, 1] Ty.u32
def fc1Int9 : Val := .scalar (.int false 32 9)

@[reducible] def fc1SomeState : State :=
  { initialState with env := [⟨0, .opt Ty.u32 (some parserV7), .const⟩], defers := [] }

@[reducible] def fc1NoneState : State :=
  { initialState with env := [⟨0, .opt Ty.u32 none, .const⟩], defers := [] }

@[reducible] def fc1CatchState : State :=
  { initialState with env := [⟨1, .err fc1ErrTy 7, .const⟩], defers := [] }

theorem witness_fc1_orelse_and_val_laws :
    runTask parserShapeProgram ExternOracle.never 2
        (.expr fc1SomeState
          (.orelseE parserSpan Ty.u32
            (.local parserSpan 0 (.optional Ty.u32))
            (.intLit parserSpan Ty.u32 7))) =
      .ev (.ok parserV7 fc1SomeState) ∧
    runTask parserShapeProgram ExternOracle.never 2
        (.expr fc1NoneState
          (.orelseE parserSpan Ty.u32
            (.local parserSpan 0 (.optional Ty.u32))
            (.intLit parserSpan Ty.u32 7))) =
      .ev (.ok parserV7 fc1NoneState) ∧
    Val.asOpt? (.opt Ty.u32 (some parserV7)) = some (some parserV7) ∧
    Val.asOpt? (.opt Ty.u32 none) = some none ∧
    Val.asOk? (.ok fc1ErrTy parserV7) = some parserV7 ∧
    Val.asErr? (.err fc1ErrTy 7) = some 7 := by
  let p := parserShapeProgram
  let o := ExternOracle.never
  have hof7 : Val.ofIntAt? Ty.u32 7 = some parserV7 := by
    simp [parserV7, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hSomeLook : Env.lookup fc1SomeState.env 0 =
      some ⟨0, .opt Ty.u32 (some parserV7), .const⟩ := by
    simp [fc1SomeState, initialState, Env.lookup]
  have hSomeLocal : runTask p o 1
      (.expr fc1SomeState (.local parserSpan 0 (.optional Ty.u32))) =
      .ev (.ok (.opt Ty.u32 (some parserV7)) fc1SomeState) :=
    runTask_expr_local p o 0 fc1SomeState parserSpan 0 (.optional Ty.u32)
      ⟨0, .opt Ty.u32 (some parserV7), .const⟩ hSomeLook
  have hOrelseSome : runTask p o 2
      (.expr fc1SomeState
        (.orelseE parserSpan Ty.u32
          (.local parserSpan 0 (.optional Ty.u32))
          (.intLit parserSpan Ty.u32 7))) =
      .ev (.ok parserV7 fc1SomeState) :=
    runTask_expr_orelseE_some p o 1 fc1SomeState fc1SomeState parserSpan
      Ty.u32 (.local parserSpan 0 (.optional Ty.u32))
      (.intLit parserSpan Ty.u32 7) Ty.u32 parserV7 hSomeLocal
  have hNoneLook : Env.lookup fc1NoneState.env 0 =
      some ⟨0, .opt Ty.u32 none, .const⟩ := by
    simp [fc1NoneState, initialState, Env.lookup]
  have hNoneLocal : runTask p o 1
      (.expr fc1NoneState (.local parserSpan 0 (.optional Ty.u32))) =
      .ev (.ok (.opt Ty.u32 none) fc1NoneState) :=
    runTask_expr_local p o 0 fc1NoneState parserSpan 0 (.optional Ty.u32)
      ⟨0, .opt Ty.u32 none, .const⟩ hNoneLook
  have hNoneStep := runTask_expr_orelseE_none p o 1 fc1NoneState fc1NoneState
    parserSpan Ty.u32 (.local parserSpan 0 (.optional Ty.u32))
    (.intLit parserSpan Ty.u32 7) Ty.u32 hNoneLocal
  have hDefault : runTask p o 1
      (.expr fc1NoneState (.intLit parserSpan Ty.u32 7)) =
      .ev (.ok parserV7 fc1NoneState) :=
    runTask_expr_intLit p o 0 fc1NoneState parserSpan Ty.u32 7 parserV7 hof7
  have hOrelseNone : runTask p o 2
      (.expr fc1NoneState
        (.orelseE parserSpan Ty.u32
          (.local parserSpan 0 (.optional Ty.u32))
          (.intLit parserSpan Ty.u32 7))) =
      .ev (.ok parserV7 fc1NoneState) := by
    rw [hNoneStep]
    exact hDefault
  refine ⟨hOrelseSome, hOrelseNone, ?_, ?_, ?_, ?_⟩
  · exact Val.asOpt?_opt_some Ty.u32 parserV7
  · exact Val.asOpt?_opt_none Ty.u32
  · exact Val.asOk?_ok fc1ErrTy parserV7
  · exact Val.asErr?_err fc1ErrTy 7

theorem witness_fc1_try_catch_and_val_laws :
    runTask parserShapeProgram ExternOracle.never 2
        (.expr initialState
          (.tryE parserSpan fc1ErrTy [0, 1]
            (.errLit parserSpan fc1ErrTy 7))) =
      .ev (.err 7 initialState) ∧
    runTask parserShapeProgram ExternOracle.never 2
        (.expr initialState
          (.catchE parserSpan fc1ErrTy [0, 1]
            (.errLit parserSpan fc1ErrTy 7) 1
            (.intLit parserSpan Ty.u32 9))) =
      .ev (.ok fc1Int9 fc1CatchState) ∧
    Val.asOk? (.ok fc1ErrTy parserV7) = some parserV7 ∧
    Val.asErr? (.err fc1ErrTy 7) = some 7 := by
  let p := parserShapeProgram
  let o := ExternOracle.never
  have hErrLit1 : runTask p o 1
      (.expr initialState (.errLit parserSpan fc1ErrTy 7)) =
      .ev (.ok (.err fc1ErrTy 7) initialState) := by
    rw [runTask.eq_def]
  have hTry2 : runTask p o 2
      (.expr initialState
        (.tryE parserSpan fc1ErrTy [0, 1]
          (.errLit parserSpan fc1ErrTy 7))) =
      .ev (.err 7 initialState) :=
    runTask_expr_tryE_err p o 1 initialState initialState parserSpan fc1ErrTy
      [0, 1] (.errLit parserSpan fc1ErrTy 7) 7 hErrLit1
  have hof9 : Val.ofIntAt? Ty.u32 9 = some fc1Int9 := by
    simp [fc1Int9, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hHandler : runTask p o 1
      (.expr fc1CatchState (.intLit parserSpan Ty.u32 9)) =
      .ev (.ok fc1Int9 fc1CatchState) :=
    runTask_expr_intLit p o 0 fc1CatchState parserSpan Ty.u32 9 fc1Int9 hof9
  have hCatchState :
      ({ initialState with
          env := ⟨1, .err fc1ErrTy 7, .const⟩ :: initialState.env } : State) =
        fc1CatchState := by
    simp [fc1CatchState, initialState]
  have hHandler' : runTask p o 1
      (.expr
        { initialState with
          env := ⟨1, .err fc1ErrTy 7, .const⟩ :: initialState.env }
        (.intLit parserSpan Ty.u32 9)) =
      .ev (.ok fc1Int9 fc1CatchState) := by
    rw [hCatchState]
    exact hHandler
  have hCatch2 : runTask p o 2
      (.expr initialState
        (.catchE parserSpan fc1ErrTy [0, 1]
          (.errLit parserSpan fc1ErrTy 7) 1
          (.intLit parserSpan Ty.u32 9))) =
      .ev (.ok fc1Int9 fc1CatchState) :=
    runTask_expr_catchE_err p o 1 initialState initialState parserSpan fc1ErrTy
      [0, 1] (.errLit parserSpan fc1ErrTy 7)
      (.intLit parserSpan Ty.u32 9) 1 7
      (.ev (.ok fc1Int9 fc1CatchState)) hErrLit1 hHandler'
  exact ⟨hTry2, hCatch2, Val.asOk?_ok fc1ErrTy parserV7,
    Val.asErr?_err fc1ErrTy 7⟩

def fc1SliceDesc : SliceDesc := ⟨0, 0, 0, .readOnly⟩

@[reducible] def fc1SliceState : State :=
  { initialState with
    env := [⟨0, .slice fc1SliceDesc Ty.u8, .const⟩], defers := [] }

theorem witness_fc1_sliceFor :
    runTask parserShapeProgram ExternOracle.never 5
        (.stmt fc1SliceState
          (.sliceFor parserSpan (.local parserSpan 0 (.slice false Ty.u8))
            1 parserShapeWhileBody)) =
      .ex (.normal fc1SliceState) := by
  let p := parserShapeProgram
  let o := ExternOracle.never
  have hcount : SliceOps.elemCount? fc1SliceDesc Ty.u8 = some 0 := by decide
  have hlook : Env.lookup fc1SliceState.env 0 =
      some ⟨0, .slice fc1SliceDesc Ty.u8, .const⟩ := by
    simp [fc1SliceState, initialState, Env.lookup]
  have hiter4 : runTask p o 4
      (.expr fc1SliceState (.local parserSpan 0 (.slice false Ty.u8))) =
      .ev (.ok (.slice fc1SliceDesc Ty.u8) fc1SliceState) :=
    runTask_expr_local p o 3 fc1SliceState parserSpan 0 (.slice false Ty.u8)
      ⟨0, .slice fc1SliceDesc Ty.u8, .const⟩ hlook
  have hdone4 : runTask p o 4
      (.sliceFor fc1SliceState fc1SliceDesc Ty.u8 0 0 1
        parserShapeWhileBody) = .ex (.normal fc1SliceState) :=
    runTask_sliceFor_done p o 3 fc1SliceState fc1SliceDesc Ty.u8 0 0 1
      parserShapeWhileBody (by decide)
  have hentry5 := runTask_stmt_sliceFor_entry p o 4 fc1SliceState
    fc1SliceState parserSpan (.local parserSpan 0 (.slice false Ty.u8))
    1 parserShapeWhileBody fc1SliceDesc Ty.u8 0 hiter4 hcount
  simpa [p, o] using hentry5.trans hdone4

/-! ## FC2 failing-action and Z0 defer-pair witnesses -/

def parserV2 : Val := .scalar (.int false 32 2)
def parserV9 : Val := .scalar (.int false 32 9)

def parserShapeState2 : State :=
  { initialState with env := [⟨0, parserV2, .var⟩], defers := [] }

def parserNormalDeferBody : Stmt :=
  .assign parserSpan 0 (.intLit parserSpan Ty.u32 2)

def parserNormalDefer : Defer :=
  { isErr := false, body := parserNormalDeferBody }

theorem witness_z0_normal_errdefer_pair :
    runTask parserShapeProgram ExternOracle.never 17
        (.defers parserShapeState1 false
          [parserNormalDefer, parserShapeErrDefer]) =
      .defs (.ok parserShapeState2) ∧
    runTask parserShapeProgram ExternOracle.never 17
        (.defers parserShapeState1 true
          [parserNormalDefer, parserShapeErrDefer]) =
      .defs (.ok parserShapeState99) := by
  let p := parserShapeProgram
  let o := ExternOracle.never
  have hof2 : Val.ofIntAt? Ty.u32 2 = some parserV2 := by
    simp [parserV2, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hof99 : Val.ofIntAt? Ty.u32 99 = some parserV99 := by
    simp [parserV99, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hLit2_15 : runTask p o 15
      (.expr parserShapeState1 (.intLit parserSpan Ty.u32 2)) =
      .ev (.ok parserV2 parserShapeState1) :=
    runTask_expr_intLit p o 14 parserShapeState1 parserSpan Ty.u32 2 parserV2 hof2
  have hass2 : Env.assign? parserShapeState1.env 0 parserV2 =
      .ok parserShapeState2.env := by
    simp [parserShapeState1, parserShapeState2, initialState, Env.assign?]
  have hAssign2_16 : runTask p o 16
      (.stmt parserShapeState1 parserNormalDeferBody) =
      .ex (.normal parserShapeState2) := by
    simpa [parserNormalDeferBody, parserShapeState2, parserShapeState1,
      initialState]
      using runTask_stmt_assign_ok p o 15 parserShapeState1 parserShapeState1
        parserSpan 0 (.intLit parserSpan Ty.u32 2) parserV2
        parserShapeState2.env hLit2_15 hass2
  have hLit99_14 : runTask p o 14
      (.expr parserShapeState2 (.intLit parserSpan Ty.u32 99)) =
      .ev (.ok parserV99 parserShapeState2) :=
    runTask_expr_intLit p o 13 parserShapeState2 parserSpan Ty.u32 99
      parserV99 hof99
  have hass99_2 : Env.assign? parserShapeState2.env 0 parserV99 =
      .ok parserShapeState99.env := by
    simp [parserShapeState2, parserShapeState99, initialState, Env.assign?]
  have hAssign99_15 : runTask p o 15
      (.stmt parserShapeState2 parserShapeErrBody) =
      .ex (.normal parserShapeState99) := by
    simpa [parserShapeErrBody, parserShapeState99, parserShapeState2,
      initialState]
      using runTask_stmt_assign_ok p o 14 parserShapeState2 parserShapeState2
        parserSpan 0 (.intLit parserSpan Ty.u32 99) parserV99
        parserShapeState99.env hLit99_14 hass99_2
  have hNormBody16 : runTask p o 16
      (.stmt { parserShapeState1 with defers := [] }
        parserNormalDefer.body) =
      .ex (.normal parserShapeState2) := by
    simpa [parserNormalDefer, parserShapeState1] using hAssign2_16
  have hErrBody15 : runTask p o 15
      (.stmt { parserShapeState2 with defers := [] }
        parserShapeErrDefer.body) =
      .ex (.normal parserShapeState99) := by
    simpa [parserShapeErrDefer, parserShapeState2] using hAssign99_15
  have hInnerNorm16 : runTask p o 16
      (.defers { parserShapeState2 with defers := [] } false
        parserShapeState2.defers) =
      .defs (.ok parserShapeState2) := by
    simpa [parserShapeState2] using
      runTask_defers_nil p o 15 parserShapeState2 false
  have hInnerErr16 : runTask p o 16
      (.defers { parserShapeState2 with defers := [] } true
        parserShapeState2.defers) =
      .defs (.ok parserShapeState2) := by
    simpa [parserShapeState2] using
      runTask_defers_nil p o 15 parserShapeState2 true
  have hRestNorm16 : runTask p o 16
      (.defers parserShapeState2 false [parserShapeErrDefer]) =
      .defs (.ok parserShapeState2) := by
    have hskip := runTask_defers_skip_error p o 15 parserShapeState2
      parserShapeErrDefer [] rfl
    have hnil := runTask_defers_nil p o 14 parserShapeState2 false
    rw [hskip]
    exact hnil
  have hRestErr16 : runTask p o 16
      (.defers parserShapeState2 true [parserShapeErrDefer]) =
      .defs (.ok parserShapeState99) :=
    runTask_defers_run_normal p o 15 parserShapeState2 parserShapeState99
      parserShapeState99 true parserShapeErrDefer [] (.defs (.ok parserShapeState99))
      (by decide) hErrBody15
      (by simpa [parserShapeState99] using
        runTask_defers_nil p o 14 parserShapeState99 true)
      (by simpa [parserShapeState99] using
        runTask_defers_nil p o 14 parserShapeState99 true)
  have hNormal17 : runTask p o 17
      (.defers parserShapeState1 false
        [parserNormalDefer, parserShapeErrDefer]) =
      .defs (.ok parserShapeState2) :=
    runTask_defers_run_normal p o 16 parserShapeState1 parserShapeState2
      parserShapeState2 false parserNormalDefer [parserShapeErrDefer]
      (.defs (.ok parserShapeState2)) (by decide) hNormBody16
      hInnerNorm16 hRestNorm16
  have hError17 : runTask p o 17
      (.defers parserShapeState1 true
        [parserNormalDefer, parserShapeErrDefer]) =
      .defs (.ok parserShapeState99) :=
    runTask_defers_run_normal p o 16 parserShapeState1 parserShapeState2
      parserShapeState2 true parserNormalDefer [parserShapeErrDefer]
      (.defs (.ok parserShapeState99)) (by decide) hNormBody16
      hInnerErr16 hRestErr16
  exact ⟨hNormal17, hError17⟩

/-! ## FC3 concrete slot-array witness -/

private theorem list_length_set {α : Type} (l : List α) (i : Nat) (v : α) :
    (l.set i v).length = l.length := by
  induction l generalizing i with
  | nil => simp [List.set]
  | cons a rest ih =>
      cases i with
      | zero => simp [List.set]
      | succ i => simp [List.set, ih]

def fc3A : ObjId := 10
def fc3B : ObjId := 11
def fc3C : ObjId := 12
def fc3D : ObjId := 13

def fc3Empty : SlotArray ObjId :=
  { capacity := 4, slots := [none, none, none, none], count := 0 }

def fc3SlotA : SlotArray ObjId :=
  { fc3Empty with slots := fc3Empty.slots.set 0 (some fc3A), count := 1 }

def fc3SlotB : SlotArray ObjId :=
  { fc3SlotA with slots := fc3SlotA.slots.set 1 (some fc3B), count := 2 }

def fc3SlotABC : SlotArray ObjId :=
  { fc3SlotB with slots := fc3SlotB.slots.set 2 (some fc3C), count := 3 }

def fc3SlotSetB : SlotArray ObjId :=
  { fc3SlotABC with slots := fc3SlotABC.slots.set 1 (some fc3D), count := 3 }

def fc3Slice : SlotSlice ObjId :=
  { arr := fc3SlotSetB, start := 1, len := 1 }

private theorem fc3_empty_wf : fc3Empty.WF := by
  simpa [fc3Empty] using
    slotArray_wf_of_prefix (α := ObjId) ([] : List (Option ObjId)) 4 (by decide)

private theorem fc3_pushA :
    fc3Empty.push? fc3A = some fc3SlotA := by
  simp [SlotArray.push?, fc3Empty, fc3SlotA, fc3A]

private theorem fc3_pushB :
    fc3SlotA.push? fc3B = some fc3SlotB := by
  simp [SlotArray.push?, fc3Empty, fc3SlotA, fc3SlotB, fc3B, fc3A,
    list_length_set]

private theorem fc3_pushC :
    fc3SlotB.push? fc3C = some fc3SlotABC := by
  simp [SlotArray.push?, fc3Empty, fc3SlotB, fc3SlotA, fc3SlotABC, fc3C,
    fc3B, fc3A, list_length_set]

private theorem fc3_setB :
    fc3SlotABC.set? 1 fc3D = some fc3SlotSetB := by
  simp [SlotArray.set?, fc3Empty, fc3SlotABC, fc3SlotB, fc3SlotA,
    fc3SlotSetB, fc3D, fc3C, fc3B, fc3A, list_length_set]

private theorem fc3_slotSetB_wf : fc3SlotSetB.WF := by
  have h1 := SlotArray.push?_wf fc3_empty_wf fc3_pushA
  have h2 := SlotArray.push?_wf h1 fc3_pushB
  have h3 := SlotArray.push?_wf h2 fc3_pushC
  exact SlotArray.set?_wf h3 fc3_setB

theorem witness_fc3_slotArray :
    fc3Empty.push? fc3A = some fc3SlotA ∧
      fc3SlotA.push? fc3B = some fc3SlotB ∧
      fc3SlotB.push? fc3C = some fc3SlotABC ∧
      fc3SlotABC.set? 1 fc3D = some fc3SlotSetB ∧
      fc3SlotSetB.set? 4 fc3D = none ∧
      fc3SlotSetB.WF ∧
      fc3SlotSetB.rangeIds 1 1 = [fc3D] ∧
      (fc3SlotSetB.clearRange 1 1).activeIds = [fc3A, fc3C] ∧
      (fc3SlotSetB.clearRange 1 1).get? 0 = some fc3A ∧
      (fc3SlotSetB.clearRange 1 1).get? 1 = none ∧
      (fc3SlotSetB.clearRange 1 1).get? 2 = some fc3C ∧
      (fc3SlotSetB.clearRange 1 1).WF ∧
      fc3SlotSetB.clearPrefix.activeIds = [] ∧
      fc3SlotSetB.clearPrefix.WF ∧
      (∀ hlen : fc3SlotSetB.save.slots.length = fc3SlotSetB.capacity,
        fc3SlotSetB.restore fc3SlotSetB.save hlen = fc3SlotSetB) ∧
      fc3Slice.WF ∧
      fc3Slice.ids = [fc3D] := by
  have hwf := fc3_slotSetB_wf
  refine ⟨fc3_pushA, fc3_pushB, fc3_pushC, fc3_setB, ?_, hwf, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SlotArray.set?, fc3SlotSetB, list_length_set]
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact SlotArray.clearRange_wf hwf 1 1
  · exact SlotArray.clearPrefix_activeIds fc3SlotSetB
  · exact SlotArray.clearPrefix_wf fc3SlotSetB
  · intro hlen
    exact SlotArray.restore_save fc3SlotSetB hlen
  · refine ⟨hwf, by decide⟩
  · decide

/-! ## FC4 odd-tail dict contract witness -/

def dictOddSlots : List (Option ObjId) := [some 4, some 5, some 6]

def dictOddSlotArray : SlotArray ObjId :=
  { capacity := 3, slots := dictOddSlots, count := 3 }

def dictOddInv : Invocation :=
  ((sampleInvocation.acquire 4).acquire 5).acquire 6

def dictOddCreationErr : PyErr :=
  ⟨.memory, "_PyDict_NewPresized", none, none⟩

def dictOddCreationFailure : Invocation :=
  dictOddInv.raise dictOddCreationErr

def dictOddFrame : OwnershipFrame :=
  { inv := dictOddInv, slots := dictOddSlotArray }

private theorem sampleInvocation_multiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem dictOddInv_multiSafe :
    Invocation.MultiSafe sampleSingletons dictOddInv := by
  have h0 := sampleInvocation_multiSafe
  have h4 : sampleInvocation.heap.live 4 = true := by decide
  have h1 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation) (o := 4) h0 h4
  have h5 : (sampleInvocation.acquire 4).heap.live 5 = true := by
    simp [Invocation.acquire, Heap.incRef, Heap.live, Heap.lookup,
      sampleInvocation, sampleHeap, Heap.modify]
  have h2 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation.acquire 4) (o := 5) h1 h5
  have h6 : ((sampleInvocation.acquire 4).acquire 5).heap.live 6 = true := by
    simp [Invocation.acquire, Heap.incRef, Heap.live, Heap.lookup,
      sampleInvocation, sampleHeap, Heap.modify]
  exact Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := (sampleInvocation.acquire 4).acquire 5) (o := 6) h2 h6

private theorem dictOddSlotArray_wf : dictOddSlotArray.WF := by
  refine ⟨rfl, by decide, ?_⟩
  intro i hi hic
  change 3 ≤ i at hi
  change i < 3 at hic
  omega

private theorem dictOddSlotArray_active :
    dictOddSlotArray.activeIds = [4, 5, 6] := by
  decide

private theorem dictOddSlotArray_bound (o : ObjId) :
    dictOddSlotArray.activeIds.occurs o ≤ dictOddInv.owned.occurs o := by
  rw [dictOddSlotArray_active]
  change ([4, 5, 6] : List ObjId).occurs o ≤
    ([6, 5, 4, 3] : List ObjId).occurs o
  by_cases h4 : o = 4
  · subst o
    simp [List.occurs]
  · by_cases h5 : o = 5
    · subst o
      simp [h4, List.occurs]
    · by_cases h6 : o = 6
      · subst o
        simp [h4, h5, List.occurs]
      · have h4' : (4 : ObjId) ≠ o := fun h => h4 h.symm
        have h5' : (5 : ObjId) ≠ o := fun h => h5 h.symm
        have h6' : (6 : ObjId) ≠ o := fun h => h6 h.symm
        simp [h4, h4', h5, h5', h6, h6', List.occurs]

private theorem dictOddFrame_valid :
    dictOddFrame.Valid sampleSingletons :=
  ⟨dictOddInv_multiSafe, dictOddSlotArray_wf, dictOddSlotArray_bound⟩

private theorem dictOddCreationDenotes :
    newDictFromRefsDenotes sampleSingletons witnessEnv dictOddInv dictOddSlots
      .null dictOddCreationFailure dictOddSlots := by
  unfold newDictFromRefsDenotes
  refine Or.inr (Or.inl ?_)
  refine ⟨[], dictOddCreationErr, by decide, ?_, rfl⟩
  unfold dictNewPresized
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem witness_tiny_dict_odd_tail_contract :
    ∃ (outSlots : List (Option ObjId)),
      dictOddFrame.Valid sampleSingletons ∧
      newDictFromRefsDenotes sampleSingletons witnessEnv dictOddFrame.inv
        dictOddSlots .null dictOddCreationFailure outSlots ∧
      (∀ x, (dictSlotIds dictOddSlots).occurs x ≤
        dictOddFrame.inv.owned.occurs x) ∧
      Invocation.MultiSafe sampleSingletons dictOddCreationFailure ∧
      outSlots = [some 4, some 5, some 6] ∧
      outSlots.getD 2 none = some 6 ∧
      dictOddFrame.clearActive.slots.WF ∧
      clearedSlots [(4, 5)] [some 6] = [none, none, some 6] := by
  have hden0 : newDictFromRefsDenotes sampleSingletons witnessEnv
      dictOddInv dictOddSlots .null dictOddCreationFailure dictOddSlots :=
    dictOddCreationDenotes
  have hden : newDictFromRefsDenotes sampleSingletons witnessEnv
      dictOddFrame.inv dictOddSlots .null dictOddCreationFailure
      dictOddSlots := by
    simpa [dictOddFrame] using hden0
  have hcount : ∀ x, (dictSlotIds dictOddSlots).occurs x ≤
      dictOddFrame.inv.owned.occurs x := by
    intro x
    have h := dictOddSlotArray_bound x
    rw [dictOddSlotArray_active] at h
    simpa [dictOddFrame, dictSlotIds, dictOddSlots] using h
  have hfin := OwnershipFrame.finishDict_contract (S := sampleSingletons)
    (E := witnessEnv) (f := dictOddFrame) (slots := dictOddSlots)
    (outSlots := dictOddSlots) (r := .null) (t := dictOddCreationFailure)
    dictOddFrame_valid rfl hcount hden
  refine ⟨dictOddSlots, dictOddFrame_valid, hden, hcount, hfin.1, ?_, ?_,
    hfin.2.2, witness_clearedSlots_odd_tail⟩
  · decide
  · decide

/-! ## Control slice-iteration invariant witness and tiny-bound ABI witness -/

theorem witness_control_sliceFor_invariant :
    ∃ e : Exit,
      runTask parserShapeProgram ExternOracle.never 1
          (.sliceFor initialState (⟨0, 0, 0, .readOnly⟩ : SliceDesc) Ty.u8
            0 0 1 parserShapeWhileBody) = .ex e ∧
      ExitIndexedSatisfies (fun _ _ => True) 0 0 e := by
  refine runTask_sliceFor_invariant parserShapeProgram ExternOracle.never
    (⟨0, 0, 0, .readOnly⟩ : SliceDesc) Ty.u8 1 parserShapeWhileBody 0
    (fun _ _ => True) ?_ ?_ 1 initialState 0 (by decide) (by decide) trivial
  · intro fuel st i v hQ hi hbound
    omega
  · intro fuel st i v e hQ hi hbound hrun
    omega

theorem witness_tiny_bound_abi_capacity :
    tinyDocumentBytes = 64 ∧
      (tinyDocumentBytes / 2 + 2) = 34 ∧
      tinySlotArray.capacity = tinyDocumentBytes / 2 + 2 ∧
      tinyMaterializeAbiMatch ∧
      tinyMaterializeDeclAbi.result = .optionalPyObjectPtr ∧
      tinyMaterializeExportAbi.callConv = "C" := by
  refine ⟨by decide, by decide, ?_, tiny_materialize_abi_match, rfl, rfl⟩
  simp [tinySlotArray, tinyDocumentBytes]

/-! ## Axiom census -/

#print axioms AllocFrame.rollback_cons
#print axioms AllocFrame.rollback_wf
#print axioms AllocFrame.alloc_push_rollback
#print axioms AllocFrame.m1Alloc_push_rollback
#print axioms AllocFrame.sliceAlloc_rollback
#print axioms AllocFrame.witness_allocFrame_rollback_nonvacuous
#print axioms ReleaseTrace.multiSafe
#print axioms OwnershipFrame.releaseActive_contract
#print axioms OwnershipFrame.finishList_contract
#print axioms OwnershipFrame.finishDict_contract
#print axioms OwnershipFrame.clearActive_valid
#print axioms OwnershipFrame.releaseActive_clearErr_multiSafe
#print axioms Invocation.clearErr_multiSafe
#print axioms trailingRelease_multiSafe
#print axioms witness_tiny_slot_frame_errdefer
#print axioms witness_tiny_slot_frame_release_effects
#print axioms Invocation.multiSafe_of_allocPost_safe
#print axioms witness_errdefer_selection_distinction
#print axioms witness_unwind_error_prefix_stops
#print axioms witness_unwind_preserves_with_failing_action
#print axioms witness_tiny_container_transfer_trailing
#print axioms witness_tiny_dict_finish_empty_pairs
#print axioms witness_tiny_dict_odd_tail
#print axioms witness_tiny_dict_odd_tail_contract
#print axioms witness_tiny_clearError_mem_wf
#print axioms witness_tiny_m1Alloc_rollback_kills
#print axioms witness_fc1_orelse_and_val_laws
#print axioms witness_fc1_try_catch_and_val_laws
#print axioms witness_fc1_sliceFor
#print axioms witness_z0_normal_errdefer_pair
#print axioms witness_fc3_slotArray
#print axioms witness_control_sliceFor_invariant
#print axioms witness_tiny_bound_abi_capacity
#print axioms witness_parserShape_wf
#print axioms witness_parserShape_denotation

/-! ## FC1–FC4 principal theorem census -/

#print axioms runTask_args_nil
#print axioms runTask_args_cons
#print axioms runTask_stmt_skip
#print axioms runTask_stmt_seq_normal
#print axioms runTask_stmt_seq_returned
#print axioms runTask_stmt_seq_errored
#print axioms runTask_stmt_seq_broke
#print axioms runTask_stmt_seq_continued
#print axioms runTask_stmt_seq_faulted
#print axioms runTask_stmt_decl_ok
#print axioms runTask_stmt_assign_ok
#print axioms runTask_stmt_assign_unbound
#print axioms runTask_stmt_assign_const
#print axioms runTask_stmt_ret
#print axioms runTask_stmt_ret_errored
#print axioms runTask_stmt_ret_fault
#print axioms runTask_stmt_ite_true
#print axioms runTask_stmt_ite_false
#print axioms runTask_stmt_ifOpt_some
#print axioms runTask_stmt_ifOpt_none
#print axioms runTask_stmt_ifOpt_fault
#print axioms runTask_stmt_block_normal
#print axioms runTask_stmt_block_returned
#print axioms runTask_stmt_block_errored
#print axioms runTask_stmt_block_broke
#print axioms runTask_stmt_block_continued
#print axioms runTask_stmt_block_normal_defers_any
#print axioms runTask_stmt_block_errored_defers_any
#print axioms runTask_stmt_block_returned_defers_any
#print axioms runTask_stmt_block_broke_defers_any
#print axioms runTask_stmt_block_continued_defers_any
#print axioms runTask_stmt_block_faulted_body
#print axioms runTask_stmt_block_exhausted_body
#print axioms runTask_stmt_tryStmt_ok
#print axioms runTask_stmt_tryStmt_err
#print axioms runTask_stmt_tryStmt_fault
#print axioms runTask_stmt_deferStmt
#print axioms runTask_stmt_errdeferStmt
#print axioms runTask_defers_nil
#print axioms runTask_defers_skip_error
#print axioms runTask_defers_run_normal
#print axioms runTask_defers_run_body_faulted
#print axioms runTask_defers_run_body_unsupported
#print axioms runTask_defers_run_inner_error
#print axioms runTask_expr_tryE_ok
#print axioms runTask_expr_tryE_err
#print axioms runTask_expr_tryE_fault
#print axioms runTask_expr_tryE_eval_err
#print axioms runTask_expr_catchE_ok
#print axioms runTask_expr_catchE_err
#print axioms runTask_expr_catchE_fault
#print axioms runTask_expr_catchE_eval_err
#print axioms runTask_expr_orelseE_some
#print axioms runTask_expr_orelseE_none
#print axioms runTask_expr_orelseE_none_result
#print axioms runTask_expr_unwrapOpt_some
#print axioms runTask_expr_unwrapOpt_none
#print axioms runTask_expr_ifE_true
#print axioms runTask_expr_ifE_false
#print axioms runTask_expr_call_ok
#print axioms runTask_expr_call_err
#print axioms runTask_expr_call_fault
#print axioms runTask_expr_call_exhausted
#print axioms runTask_expr_callExtern_ok
#print axioms runTask_expr_callExtern_err
#print axioms runTask_expr_callExtern_unmodeled
#print axioms runTask_call_missing
#print axioms runTask_call_arity
#print axioms runTask_call_returned
#print axioms runTask_expr_callIndirect_ok
#print axioms runTask_stmt_switchStmt_arm
#print axioms runTask_stmt_switchStmt_default
#print axioms runTask_stmt_switchStmt_noMatch
#print axioms runTask_stmt_while
#print axioms runTask_loop_cond_false
#print axioms runTask_loop_cond_fault
#print axioms runTask_loop_cond_true_normal_none
#print axioms runTask_loop_cond_true_normal_some
#print axioms runTask_loop_cond_true_continue_none
#print axioms runTask_loop_cond_true_continue_some
#print axioms runTask_loop_cond_true_break
#print axioms runTask_loop_cond_true_returned
#print axioms runTask_loop_cond_true_errored
#print axioms runTask_loop_cond_true_fault
#print axioms runTask_stmt_sliceFor_entry
#print axioms runTask_stmt_sliceFor_badLayout
#print axioms runTask_sliceFor_done
#print axioms runTask_sliceFor_read_error
#print axioms runTask_sliceFor_step_normal
#print axioms runTask_sliceFor_step_continue
#print axioms runTask_sliceFor_step_break
#print axioms runTask_sliceFor_step_returned
#print axioms runTask_sliceFor_step_errored
#print axioms runTask_sliceFor_step_fault
#print axioms eval_def
#print axioms exec_def
#print axioms call_def
#print axioms eval_eq
#print axioms exec_eq
#print axioms call_eq
#print axioms Env.lookup_nil
#print axioms Env.lookup_cons_self
#print axioms Env.lookup_cons_ne
#print axioms Env.lookup_push_self
#print axioms Env.lookup_push_ne
#print axioms Env.assign?_nil
#print axioms Env.assign?_cons_self_var
#print axioms Env.assign?_cons_self_const
#print axioms Env.assign?_cons_ne
#print axioms Env.assign?_lookup_other
#print axioms Env.assign?_lookup_eq
#print axioms Env.assign?_lookup_self
#print axioms Env.drop_nil
#print axioms Env.drop_cons_self
#print axioms Env.drop_cons_ne
#print axioms Env.drop_lookup_ne
#print axioms Env.drop_push_self
#print axioms Env.ofParams_nil_params
#print axioms Env.ofParams_nil_args
#print axioms Env.ofParams_cons
#print axioms Env.ofParams_length
#print axioms Env.ofParams_all_const
#print axioms Env.lookup_ofParams_cons
#print axioms Val.asOpt?_opt
#print axioms Val.asOpt?_opt_some
#print axioms Val.asOpt?_opt_none
#print axioms Val.asOk?_ok
#print axioms Val.asErr?_err
#print axioms Val.ty?_opt
#print axioms Val.ty?_ok
#print axioms Val.ty?_err
#print axioms Val.asOpt?_eq_some_iff
#print axioms Val.asOk?_eq_some_iff
#print axioms Val.asErr?_eq_some_iff
#print axioms Val.asOpt?_none_of_scalar
#print axioms Val.asOk?_none_of_err
#print axioms Val.asErr?_none_of_ok
#print axioms UnwindAction.run_id
#print axioms UnwindAction.run_comp
#print axioms UnwindAction.comp_assoc
#print axioms UnwindStack.runUnwind_nil
#print axioms UnwindStack.runUnwind_cons_ok
#print axioms UnwindStack.runUnwind_cons_error
#print axioms UnwindStack.selected_false
#print axioms UnwindStack.selected_true
#print axioms UnwindStack.selected_false_cons_err
#print axioms UnwindStack.selected_false_cons_normal
#print axioms UnwindStack.runUnwind_selected_false_skip_err
#print axioms UnwindStack.selected_true_cons
#print axioms UnwindStack.runUnwind_append
#print axioms UnwindStack.runUnwind_error_prefix
#print axioms UnwindStack.runUnwind_preserves
#print axioms z0DeferEntries_nil
#print axioms z0DeferEntries_cons
#print axioms selected_z0DeferEntries_false_kinds
#print axioms z0DeferAction_run_normal
#print axioms z0DeferAction_run_faulted
#print axioms z0DeferAction_run_inner_error
#print axioms z0DeferAction_run_unsupported
#print axioms runUnwind_z0DeferEntries
#print axioms runUnwind_z0DeferEntries_normal
#print axioms runUnwind_z0DeferEntries_errored
#print axioms clearRange_length
#print axioms clearRange_getElem?_inside
#print axioms clearRange_getElem?_outside
#print axioms clearRange_idempotent
#print axioms SlotArray.empty_wf
#print axioms SlotArray.push?_wf
#print axioms SlotArray.push?_get_old
#print axioms SlotArray.push?_get_new
#print axioms SlotArray.push?_capacity
#print axioms SlotArray.push?_none_of_not_lt
#print axioms SlotArray.set?_wf
#print axioms SlotArray.set?_get_self
#print axioms SlotArray.set?_get_ne
#print axioms SlotArray.set?_count
#print axioms SlotArray.set?_slots
#print axioms SlotArray.clearRange_wf
#print axioms SlotArray.clearPrefix_wf
#print axioms SlotArray.clearPrefix_activeIds
#print axioms SlotArray.activeIds_clearRange_occurs
#print axioms SlotArray.restore_save
#print axioms SlotArray.restore_count
#print axioms SlotArray.restore_get?
#print axioms SlotArray.restore_wf
#print axioms SlotArray.restore_save_wf
#print axioms ExitSatisfies.mono
#print axioms ExitIndexedSatisfies.mono_lo
#print axioms runTask_loop_invariant_ranking
#print axioms runTask_sliceFor_invariant
#print axioms runTask_call_succ_normal_unit
#print axioms runTask_call_succ_returned
#print axioms runTask_expr_call_call_task_fuel
#print axioms runTask_nested_call_fuel_decrease

end Zjson.MemoryBridge
