/-
Source-level refcount-lane correspondence for the pinned `retainCached`,
`newNone`, `newTrue` and `newFalse` slices.

The pinned `retainCached` body splits the 64-bit `ob_refcnt` into two 32-bit
lanes, adds one with wrapping to the low lane, and stores it only when the sum
is nonzero.  An immortal singleton's low lane is all ones, so the add wraps to
zero and the store is skipped.  This module models that low-lane step over a
`RefcountWord` (the two 32-bit lanes) and proves that, on a word matching the
CPython heap cell, the source step corresponds to the invocation
`retainCachedModel` update while preserving `Invocation.MultiSafe`.

For an ordinary cell the correspondence is exact below the saturated lane;
reaching the all-ones low lane is the documented source saturation boundary, so
the helper carries the non-saturated premise `e.refcnt < 2^32 - 1` (the step
from `2^32 - 2` stores the all-ones lane).  The
`newNone`/`newTrue`/`newFalse` wrappers use the same saturated lane step for
the singleton global's `Py_IncRef` and return the mapped singleton id.
-/
import Zjson.MemoryBridge.BuilderSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-- The low 32-bit lane modulus, `2^32`. -/
def refcountLaneModulus : Nat := 4294967296

/-- The all-ones low lane, `2^32 - 1`, used by CPython's immortal singletons. -/
def refcountLaneMax : Nat := 4294967295

theorem refcountLaneMax_lt_modulus : refcountLaneMax < refcountLaneModulus := by decide

/-- The two little-endian 32-bit lanes of a 64-bit `ob_refcnt` word. -/
structure RefcountWord where
  low : Nat
  high : Nat
deriving Repr, DecidableEq

/-- A lane word is well formed when each lane fits in 32 bits. -/
structure RefcountWord.WellFormed (w : RefcountWord) : Prop where
  low_lt : w.low < refcountLaneModulus
  high_lt : w.high < refcountLaneModulus

/-- The source word matches the model heap cell: an immortal cell has an
all-ones low lane; an ordinary cell below saturation carries its refcount in
the low lane and zero in the high lane. -/
structure RefcountWord.Matches (w : RefcountWord) (e : HeapObject) : Prop where
  wf : w.WellFormed
  immortal_low : e.immortal = true → w.low = refcountLaneMax
  ordinary_low : e.immortal = false →
    w.low = e.refcnt ∧ e.refcnt < refcountLaneModulus ∧ w.high = 0

/-- The pinned `retainCached` low-lane update:
`next = split[0] +% 1; if next != 0 then split[0] = next`. -/
def retainCachedLane (low : Nat) : Nat :=
  let next := (low + 1) % refcountLaneModulus
  if next = 0 then low else next

/-- Apply the pinned low-lane update while leaving the high lane unchanged. -/
def retainCachedWord (w : RefcountWord) : RefcountWord :=
  { w with low := retainCachedLane w.low }

theorem retainCachedLane_of_lt {low : Nat} (h : low < refcountLaneMax) :
    retainCachedLane low = low + 1 := by
  have hlt : low + 1 < refcountLaneModulus := by
    simp only [refcountLaneMax, refcountLaneModulus] at h ⊢
    omega
  have hmod : (low + 1) % refcountLaneModulus = low + 1 :=
    Nat.mod_eq_of_lt hlt
  have hne : low + 1 ≠ 0 := by omega
  unfold retainCachedLane
  dsimp only
  rw [hmod]
  simp [hne]

theorem retainCachedLane_at_max : retainCachedLane refcountLaneMax = refcountLaneMax := by
  have hmod : (refcountLaneMax + 1) % refcountLaneModulus = 0 := by
    unfold refcountLaneMax refcountLaneModulus
    decide
  unfold retainCachedLane
  dsimp only
  rw [hmod]
  simp

private theorem retainCachedWord_matches_immortal {w : RefcountWord} {e : HeapObject}
    (hw : w.Matches e) (himm : e.immortal = true) :
    (retainCachedWord w).Matches e := by
  have hlow : (retainCachedWord w).low = w.low := by
    unfold retainCachedWord
    dsimp only
    rw [hw.immortal_low himm, retainCachedLane_at_max]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, hw.wf.high_lt⟩
    show (retainCachedWord w).low < refcountLaneModulus
    rw [hlow]
    exact hw.wf.low_lt
  · intro _
    exact hlow.trans (hw.immortal_low himm)
  · intro hfalse
    rw [himm] at hfalse
    cases hfalse

private theorem retainCachedWord_matches_ordinary {w : RefcountWord} {e : HeapObject}
    (hw : w.Matches e) (himm : e.immortal = false)
    (hnoSat : e.refcnt < refcountLaneMax) :
    (retainCachedWord w).Matches { e with refcnt := e.refcnt + 1 } := by
  obtain ⟨hlowEq, hlt, hhigh⟩ := hw.ordinary_low himm
  have hstep : retainCachedLane w.low = w.low + 1 :=
    retainCachedLane_of_lt (by rw [hlowEq]; exact hnoSat)
  have hlowNew : (retainCachedWord w).low = e.refcnt + 1 := by
    unfold retainCachedWord
    dsimp only
    rw [hstep, hlowEq]
  have hhighNew : (retainCachedWord w).high = 0 := by
    unfold retainCachedWord
    exact hhigh
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, hw.wf.high_lt⟩
    show (retainCachedWord w).low < refcountLaneModulus
    rw [hlowNew]
    simp only [refcountLaneMax, refcountLaneModulus] at hnoSat ⊢
    omega
  · intro htrue
    have hfalse : e.immortal = true := by simpa using htrue
    rw [himm] at hfalse
    cases hfalse
  · intro _
    refine ⟨?_, ?_, hhighNew⟩
    · simpa using hlowNew
    · simp only [refcountLaneMax, refcountLaneModulus] at hnoSat ⊢
      omega

/-- On a lane word matching the heap cell, the pinned `retainCached` low-lane
step agrees with `Invocation.retainCachedModel`: it preserves
`Invocation.MultiSafe`, adds one owned occurrence, and carries the lane word to
one matching the post-state cell.  An ordinary cell must stay below saturation
(`e.refcnt < 2^32 - 1`, so an increment up to the all-ones lane is covered while
the all-ones lane itself stays the documented saturation boundary); immortal
cells take the all-ones saturation lane. -/
theorem retainCached_lane_multiSafe {S : Singletons} {s : Invocation}
    {o : ObjId} {e : HeapObject} {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hl : s.heap.lookup o = some e)
    (hnoSat : e.immortal = false → e.refcnt < refcountLaneMax)
    (hw : w.Matches e) :
    Invocation.MultiSafe S (s.retainCachedModel o) ∧
      (s.retainCachedModel o).owned.occurs o = s.owned.occurs o + 1 ∧
      ∃ e', (s.retainCachedModel o).heap.lookup o = some e' ∧
        (retainCachedWord w).Matches e' := by
  have hlive : s.heap.live o = true := by
    unfold Heap.live
    rw [hl]
    rfl
  have hret := retainCachedModel_multiSafe (S := S) (s := s) (o := o) hs hlive
  have hmodel : s.retainCachedModel o =
      if e.immortal = true then
        { s with owned := o :: s.owned,
                 borrowed := List.removeId s.borrowed o }
      else s.acquire o := by
    simp only [Invocation.retainCachedModel, hl]
  refine ⟨hret.1, hret.2, ?_⟩
  rw [hmodel]
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
    refine ⟨e, ?_, retainCachedWord_matches_immortal hw himm⟩
    dsimp only
    exact hl
  · have hfalse : e.immortal = false := by
      cases h : e.immortal <;> simp_all
    rw [if_neg himm]
    refine ⟨{ e with refcnt := e.refcnt + 1 }, ?_, ?_⟩
    · unfold Invocation.acquire
      have hlook := Heap.lookup_incRef_map_some s.heap o o hl
      simpa using hlook
    · exact retainCachedWord_matches_ordinary hw hfalse (hnoSat hfalse)

/-- The `newNone` wrapper: `Py_IncRef(&_Py_NoneStruct)` is the saturated lane
step on the mapped singleton `S.none`, returning that singleton. -/
theorem newNone_source_lane {S : Singletons} {s : Invocation}
    {e : HeapObject} {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hl : s.heap.lookup S.none = some e)
    (hnoSat : e.immortal = false → e.refcnt < refcountLaneMax)
    (hw : w.Matches e) :
    Invocation.MultiSafe S (newNoneDenotes S s).2 ∧
      (newNoneDenotes S s).1 = S.none ∧
      (newNoneDenotes S s).2.owned.occurs S.none = s.owned.occurs S.none + 1 ∧
      ∃ e', (newNoneDenotes S s).2.heap.lookup S.none = some e' ∧
        (retainCachedWord w).Matches e' := by
  have h := retainCached_lane_multiSafe (S := S) (s := s) (o := S.none)
    (e := e) (w := w) hs hl hnoSat hw
  rcases h with ⟨hm, hocc, e', he', hw'⟩
  refine ⟨hm, rfl, hocc, e', ?_, hw'⟩
  simpa [newNoneDenotes] using he'

/-- The `newTrue` wrapper: the saturated lane step on `S.true`, returning it. -/
theorem newTrue_source_lane {S : Singletons} {s : Invocation}
    {e : HeapObject} {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hl : s.heap.lookup S.true = some e)
    (hnoSat : e.immortal = false → e.refcnt < refcountLaneMax)
    (hw : w.Matches e) :
    Invocation.MultiSafe S (newTrueDenotes S s).2 ∧
      (newTrueDenotes S s).1 = S.true ∧
      (newTrueDenotes S s).2.owned.occurs S.true = s.owned.occurs S.true + 1 ∧
      ∃ e', (newTrueDenotes S s).2.heap.lookup S.true = some e' ∧
        (retainCachedWord w).Matches e' := by
  have h := retainCached_lane_multiSafe (S := S) (s := s) (o := S.true)
    (e := e) (w := w) hs hl hnoSat hw
  rcases h with ⟨hm, hocc, e', he', hw'⟩
  refine ⟨hm, rfl, hocc, e', ?_, hw'⟩
  simpa [newTrueDenotes] using he'

/-- The `newFalse` wrapper: the saturated lane step on `S.false`, returning it. -/
theorem newFalse_source_lane {S : Singletons} {s : Invocation}
    {e : HeapObject} {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hl : s.heap.lookup S.false = some e)
    (hnoSat : e.immortal = false → e.refcnt < refcountLaneMax)
    (hw : w.Matches e) :
    Invocation.MultiSafe S (newFalseDenotes S s).2 ∧
      (newFalseDenotes S s).1 = S.false ∧
      (newFalseDenotes S s).2.owned.occurs S.false = s.owned.occurs S.false + 1 ∧
      ∃ e', (newFalseDenotes S s).2.heap.lookup S.false = some e' ∧
        (retainCachedWord w).Matches e' := by
  have h := retainCached_lane_multiSafe (S := S) (s := s) (o := S.false)
    (e := e) (w := w) hs hl hnoSat hw
  rcases h with ⟨hm, hocc, e', he', hw'⟩
  refine ⟨hm, rfl, hocc, e', ?_, hw'⟩
  simpa [newFalseDenotes] using he'

/-! ## Concrete non-vacuity witness -/

/-- A singleton cell and its saturated all-ones lane word. -/
@[reducible] def laneWitnessCell : HeapObject :=
  { obj := .none, refcnt := 1, immortal := true }

@[reducible] def laneWitnessWord : RefcountWord :=
  { low := refcountLaneMax, high := 0 }

theorem witness_retainCached_lane :
    laneWitnessWord.Matches laneWitnessCell ∧
      retainCachedWord laneWitnessWord = laneWitnessWord ∧
      Invocation.MultiSafe sampleSingletons sampleInvocation ∧
      (newNoneDenotes sampleSingletons sampleInvocation).1 = sampleSingletons.none := by
  have hword : laneWitnessWord.Matches laneWitnessCell := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show refcountLaneMax < refcountLaneModulus
      decide
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro _; rfl
    · intro h; cases h
  have hfixed : retainCachedWord laneWitnessWord = laneWitnessWord := by
    unfold retainCachedWord laneWitnessWord
    dsimp only
    rw [retainCachedLane_at_max]
  refine ⟨hword, hfixed, ?_, rfl⟩
  exact (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

/-- An ordinary (non-immortal) lane increment: the source stores `low + 1` and
the resulting word matches the incremented heap cell. -/
@[reducible] def ordinaryLaneCell : HeapObject :=
  { obj := .none, refcnt := 1, immortal := false }

@[reducible] def ordinaryLaneWord : RefcountWord :=
  { low := 1, high := 0 }

theorem witness_retainCached_ordinary_lane :
    ordinaryLaneWord.Matches ordinaryLaneCell ∧
      retainCachedLane 1 = 2 ∧
      retainCachedWord ordinaryLaneWord = { low := 2, high := 0 } ∧
      (retainCachedWord ordinaryLaneWord).Matches
        { ordinaryLaneCell with refcnt := 2 } := by
  have hmatch : ordinaryLaneWord.Matches ordinaryLaneCell := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show (1 : Nat) < refcountLaneModulus
      decide
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro h
      cases h
    · intro _
      exact ⟨rfl, by decide, rfl⟩
  have hstep : retainCachedLane 1 = 2 := by decide
  refine ⟨hmatch, hstep, ?_, ?_⟩
  · unfold retainCachedWord ordinaryLaneWord
    dsimp only
    rw [hstep]
  · exact retainCachedWord_matches_ordinary (w := ordinaryLaneWord) (e := ordinaryLaneCell)
      hmatch rfl (by decide)

/-- The explicit saturation boundary: on a non-immortal cell whose low lane is
all ones, the source wraps to zero and skips the store (leaving the lane
unchanged), while the abstract heap increment would raise the word count.  The
`retainCached_lane_multiSafe` premise excludes exactly this boundary. -/
theorem retainCached_saturation_boundary :
    let e : HeapObject :=
      { obj := .none, refcnt := refcountLaneMax, immortal := false }
    let w : RefcountWord := { low := refcountLaneMax, high := 0 }
    w.Matches e ∧ retainCachedWord w = w ∧
      (Heap.incRef [(0, e)] 0).lookup 0 =
        some { e with refcnt := e.refcnt + 1 } := by
  dsimp only
  have hmatch : (({ low := refcountLaneMax, high := 0 } : RefcountWord)).Matches
      ({ obj := .none, refcnt := refcountLaneMax, immortal := false } : HeapObject) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show refcountLaneMax < refcountLaneModulus
      decide
    · show (0 : Nat) < refcountLaneModulus
      decide
    · intro h
      cases h
    · intro _
      exact ⟨rfl, by decide, rfl⟩
  refine ⟨hmatch, ?_, ?_⟩
  · unfold retainCachedWord
    dsimp only
    rw [retainCachedLane_at_max]
  · unfold Heap.incRef
    simp [Heap.modify, Heap.lookup]

/-! ## Axiom census -/

#print axioms Zjson.MemoryBridge.refcountLaneModulus
#print axioms Zjson.MemoryBridge.refcountLaneMax
#print axioms Zjson.MemoryBridge.RefcountWord
#print axioms Zjson.MemoryBridge.RefcountWord.Matches
#print axioms Zjson.MemoryBridge.retainCachedLane
#print axioms Zjson.MemoryBridge.retainCachedWord
#print axioms Zjson.MemoryBridge.retainCachedLane_of_lt
#print axioms Zjson.MemoryBridge.retainCachedLane_at_max
#print axioms Zjson.MemoryBridge.retainCached_lane_multiSafe
#print axioms Zjson.MemoryBridge.newNone_source_lane
#print axioms Zjson.MemoryBridge.newTrue_source_lane
#print axioms Zjson.MemoryBridge.newFalse_source_lane
#print axioms Zjson.MemoryBridge.witness_retainCached_lane
#print axioms Zjson.MemoryBridge.witness_retainCached_ordinary_lane
#print axioms Zjson.MemoryBridge.retainCached_saturation_boundary

end Zjson.MemoryBridge
