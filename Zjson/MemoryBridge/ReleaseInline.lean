/-
Source-level inline `release` contract for the pinned `release` body.

Source pin `release` (`python/src/zigolean_dom.zig`, lines 1370–1374,
inclusive):

```zig
/// Drop one reference the caller owns, with the interpreter's inline decref
/// fast path: immortal objects keep their count, and only a count reaching
/// zero calls the deallocation hook.
pub inline fn release(o: *PyObject) void {
    if (@as(i32, @truncate(o.ob_refcnt)) < 0) return;
    o.ob_refcnt -= 1;
    if (o.ob_refcnt == 0) _Py_Dealloc(o);
}
```

The source body inspects the signed low 32-bit lane of `ob_refcnt`: the
all-ones lane truncates to `-1`, so the immortal fast path returns without
touching the cell.  An ordinary cell is claimed below the signed range
(`refcnt < 2^31`), is decremented once, and calls the deallocation hook when
the count reaches zero.  This module ties that low-lane step to the existing
`RefcountWord` representation and the `Invocation.releaseOne` primitive so
`DictOwnership` (`release(kobj)`/`release(vobj)`) and `FusedSourceContracts`
(`releaseRange`) share one source-release contract.
-/
import Zjson.MemoryBridge.RefcountLane

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-! ## R1 — `release_inline_contract` -/

/-- The source lane word matches the heap cell and the ordinary cell stays in
the signed 32-bit decrement range `refcnt < 2^31`; immortal cells carry the
all-ones low lane through `RefcountWord.Matches`. -/
def ReleaseWordMatches (w : RefcountWord) (c : HeapObject) : Prop :=
  w.Matches c ∧ (c.immortal = false → c.refcnt < 2 ^ 31)

/-- The pinned inline `release` fast path agrees with `Invocation.releaseOne`:
the invocation stays multiplicity-safe, one owned occurrence is removed, an
immortal cell is left unchanged in the heap, and an ordinary cell below `2^31`
is decremented—or erased when its count reaches zero. -/
theorem release_inline_contract {S : Singletons} {s : Invocation}
    {o : ObjId} {c : HeapObject} {w : RefcountWord}
    (hs : Invocation.MultiSafe S s) (hown : o ∈ s.owned)
    (herr : o ∉ s.errRefs) (hl : s.heap.lookup o = some c)
    (hword : ReleaseWordMatches w c) :
    Invocation.MultiSafe S (s.releaseOne o) ∧
      (s.releaseOne o).owned.occurs o = s.owned.occurs o - 1 ∧
      (c.immortal = true →
        (s.releaseOne o).heap.lookup o = some c) ∧
      (c.immortal = false ∧ 0 < c.refcnt →
        (c.refcnt = 1 →
          (s.releaseOne o).heap.lookup o = none) ∧
        (1 < c.refcnt →
          (s.releaseOne o).heap.lookup o =
            some { c with refcnt := c.refcnt - 1 })) := by
  have hsafe := Invocation.releaseOne_multiSafe hs hown herr
  refine ⟨hsafe, ?_, ?_, ?_⟩
  · show (s.owned.removeFirstOwned o).occurs o = s.owned.occurs o - 1
    exact List.occurs_removeFirstOwned hown
  · intro himm
    unfold Invocation.releaseOne
    show (s.heap.dropEdge o).lookup o = some c
    unfold Heap.dropEdge
    rw [hl]
    dsimp only
    rw [if_pos himm]
    exact hl
  · intro ⟨himmf, hpos⟩
    constructor
    · intro href1
      unfold Invocation.releaseOne
      show (s.heap.dropEdge o).lookup o = none
      unfold Heap.dropEdge
      rw [hl]
      dsimp only
      have hnot : ¬ c.immortal = true := by simp [himmf]
      have hle : c.refcnt ≤ 1 := by omega
      rw [if_neg hnot]
      rw [if_pos hle]
      exact Heap.lookup_eraseId_self s.heap o
    · intro hgt
      unfold Invocation.releaseOne
      show (s.heap.dropEdge o).lookup o = some { c with refcnt := c.refcnt - 1 }
      unfold Heap.dropEdge
      rw [hl]
      dsimp only
      have hnot : ¬ c.immortal = true := by simp [himmf]
      have hnotle : ¬ c.refcnt ≤ 1 := by omega
      rw [if_neg hnot]
      rw [if_neg hnotle]
      unfold Heap.decRef
      rw [Heap.lookup_modify_self, hl]
      rfl

/-! ## Non-vacuity witnesses and axiom census -/

@[reducible] def r1OrdinaryCell : HeapObject :=
  { obj := .str { kind := .ascii, codePoints := [0x61] },
    refcnt := 2, immortal := false }

@[reducible] def r1OrdinaryInvocation : Invocation := sampleInvocation.acquire 4

theorem witness_release_ordinary_decrement :
    (r1OrdinaryInvocation.releaseOne 4).owned.occurs 4 =
        r1OrdinaryInvocation.owned.occurs 4 - 1 ∧
      (r1OrdinaryInvocation.releaseOne 4).heap.lookup 4 =
        some { r1OrdinaryCell with refcnt := 1 } := by
  have hmulti : Invocation.MultiSafe sampleSingletons r1OrdinaryInvocation :=
    Invocation.acquire_multiSafe (S := sampleSingletons) (s := sampleInvocation)
      (o := 4) (by decide)
      (by decide : sampleInvocation.heap.live 4 = true)
  have hl : r1OrdinaryInvocation.heap.lookup 4 = some r1OrdinaryCell := by
    simp [r1OrdinaryInvocation, r1OrdinaryCell, sampleInvocation, sampleHeap,
      Invocation.acquire, Heap.incRef, Heap.modify, Heap.lookup]
  have hown : 4 ∈ r1OrdinaryInvocation.owned := by
    simp [r1OrdinaryInvocation, Invocation.acquire]
  have herr : 4 ∉ r1OrdinaryInvocation.errRefs := by
    simp [r1OrdinaryInvocation, Invocation.acquire, sampleInvocation,
      Invocation.errRefs]
  have hword : ReleaseWordMatches { low := 2, high := 0 } r1OrdinaryCell := by
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show (2 : Nat) < refcountLaneModulus
        decide
      · show (0 : Nat) < refcountLaneModulus
        decide
      · intro h
        simp at h
      · intro _
        exact ⟨rfl, by decide, rfl⟩
    · intro _
      show (2 : Nat) < 2 ^ 31
      decide
  have h := release_inline_contract (S := sampleSingletons)
    (s := r1OrdinaryInvocation) (o := 4) (c := r1OrdinaryCell)
    (w := { low := 2, high := 0 }) hmulti hown herr hl hword
  refine ⟨h.2.1, ?_⟩
  have hlook := (h.2.2.2 ⟨rfl, by decide⟩).2 (by decide)
  simpa [r1OrdinaryCell] using hlook

@[reducible] def r1LastCell : HeapObject :=
  { obj := .list [1, 7], refcnt := 1, immortal := false }

theorem witness_release_last_reference_erase :
    sampleInvocation.heap.lookup 3 = some r1LastCell ∧
      (sampleInvocation.releaseOne 3).heap.lookup 3 = none := by
  have hmulti : Invocation.MultiSafe sampleSingletons sampleInvocation :=
    (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe
  have hl : sampleInvocation.heap.lookup 3 = some r1LastCell := by
    simp [sampleInvocation, sampleHeap, r1LastCell, Heap.lookup]
  have hown : 3 ∈ sampleInvocation.owned := by
    simp [sampleInvocation]
  have herr : 3 ∉ sampleInvocation.errRefs := by
    simp [sampleInvocation, Invocation.errRefs]
  have hword : ReleaseWordMatches { low := 1, high := 0 } r1LastCell := by
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show (1 : Nat) < refcountLaneModulus
        decide
      · show (0 : Nat) < refcountLaneModulus
        decide
      · intro h
        simp at h
      · intro _
        exact ⟨rfl, by decide, rfl⟩
    · intro _
      show (1 : Nat) < 2 ^ 31
      decide
  have h := release_inline_contract (S := sampleSingletons)
    (s := sampleInvocation) (o := 3) (c := r1LastCell)
    (w := { low := 1, high := 0 }) hmulti hown herr hl hword
  have herase := (h.2.2.2 ⟨rfl, by decide⟩).1 rfl
  exact ⟨hl, herase⟩

@[reducible] def r1ImmortalCell : HeapObject :=
  { obj := .bool true, refcnt := 2, immortal := true }

@[reducible] def r1ImmortalInvocation : Invocation := sampleInvocation.acquire 1

theorem witness_release_immortal_unchanged :
    (r1ImmortalInvocation.releaseOne 1).owned.occurs 1 =
        r1ImmortalInvocation.owned.occurs 1 - 1 ∧
      (r1ImmortalInvocation.releaseOne 1).heap.lookup 1 =
        some r1ImmortalCell := by
  have hmulti : Invocation.MultiSafe sampleSingletons r1ImmortalInvocation :=
    Invocation.acquire_multiSafe (S := sampleSingletons) (s := sampleInvocation)
      (o := 1) (by decide)
      (by decide : sampleInvocation.heap.live 1 = true)
  have hl : r1ImmortalInvocation.heap.lookup 1 = some r1ImmortalCell := by
    simp [r1ImmortalInvocation, r1ImmortalCell, sampleInvocation, sampleHeap,
      Invocation.acquire, Heap.incRef, Heap.modify, Heap.lookup]
  have hown : 1 ∈ r1ImmortalInvocation.owned := by
    simp [r1ImmortalInvocation, Invocation.acquire]
  have herr : 1 ∉ r1ImmortalInvocation.errRefs := by
    simp [r1ImmortalInvocation, Invocation.acquire, sampleInvocation,
      Invocation.errRefs]
  have hword : ReleaseWordMatches { low := refcountLaneMax, high := 0 }
      r1ImmortalCell := by
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show refcountLaneMax < refcountLaneModulus
        decide
      · show (0 : Nat) < refcountLaneModulus
        decide
      · intro _
        rfl
      · intro h
        simp at h
    · intro h
      simp at h
  have h := release_inline_contract (S := sampleSingletons)
    (s := r1ImmortalInvocation) (o := 1) (c := r1ImmortalCell)
    (w := { low := refcountLaneMax, high := 0 }) hmulti hown herr hl hword
  refine ⟨h.2.1, ?_⟩
  exact h.2.2.1 rfl

#print axioms Zjson.MemoryBridge.ReleaseWordMatches
#print axioms Zjson.MemoryBridge.release_inline_contract
#print axioms Zjson.MemoryBridge.witness_release_ordinary_decrement
#print axioms Zjson.MemoryBridge.witness_release_last_reference_erase
#print axioms Zjson.MemoryBridge.witness_release_immortal_unchanged


end Zjson.MemoryBridge
