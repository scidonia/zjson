/-
# ReleaseFast safety: access, initialization, and the tape frame

The ReleaseFast walk's actual accesses are the document reads `doc.getD`, the
staged entry reads `ModelFull.epAt`, and the guarded pushes `pushWord`, all
over `stagedBase st` and `stagedState st`. This module states them at the
staged input: the document and padded-window bytes on the logical read
surface are in bounds and byte-valued; every staged entry read is at most `n`
and, below `n`, names an in-bounds document byte; the walkFull run preserves
the tape `Frame`; and, under the named `InitLink` hypothesis, the Agreement
monad run is fault-free and preserves `TapeWithin` across each recorded push.
`PhaseState` carries no heap, so the heap-level statement is conditional on
`InitLink` and is not claimed for `walkFull`.

Anchors: `Zjson/ParserProof/Provenance/Safety.lean:32` (`covered_mem_safe`),
`Zjson/ParserProof/Provenance/HeapLink.lean:30` (`InitLink`),
`Zjson/ParserProof/ModelFull/GapTrailing.lean:77-150` (root post lemmas),
`Zjson/ParserProof/Agreement/ContractEntry.lean:114` (`walkM`),
`Zjson/ParserProof/ModelFull/Containers.lean:55` (`epAt`).
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ParserProof.Provenance.Safety
import Zjson.ParserProof.Provenance.Tape
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.Agreement.ContractEntry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Safety

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Provenance
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging

theorem staged_readable_bytes {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) :
    (∀ j, j < st.n → j < st.doc.length ∧ st.doc.getD j 0 < 256) ∧
    (∀ j, j < st.n → j < st.win.length ∧ st.win.getD j 0 = st.doc.getD j 0) ∧
    st.doc.take st.n = st.win.take st.n := by
  have hr := staged_readable h
  have hbytes : ∀ j, j < st.n → st.doc.getD j 0 < 256 := by
    simpa [stagedEntryInput, stagedBase, stagedState] using
      (staged_scoredPre stagedCfgEmpty hpre h).2.2.2.2.2
  refine ⟨?_, ?_, hr.surface⟩
  · intro j hj
    exact ⟨by rw [hr.docLength]; exact hj, hbytes j hj⟩
  · intro j hj
    exact ⟨by rw [hr.winLength]; show j < st.n + 128; omega, hr.winAgree j hj⟩

theorem staged_entry_read_bound {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) {k : Nat} (hk : k < st.n + 8) :
    st.ep.getD k 0 ≤ st.n := by
  have hs := staged_fields h
  have hspec : st.ep = entryArray st.doc st.n := by
    rw [hs.epEq, ← hs.docEq, ← hs.nEq]
  rw [hspec]
  exact entryArray_getD_le st.doc st.n k hk

theorem staged_epAt_le {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) (k : Nat) :
    Zjson.ParserProof.ModelFull.epAt (stagedBase st) k ≤ st.n := by
  have hr := staged_readable h
  by_cases hk : k < (stagedBase st).ep.length
  · rw [Zjson.ParserProof.ModelFull.epAt_of_lt hk]
    have hk' : k < st.n + 8 := by
      rw [← hr.epLength]
      exact hk
    simpa [stagedBase] using staged_entry_read_bound h hk'
  · rw [Zjson.ParserProof.ModelFull.epAt_of_ge (Nat.le_of_not_lt hk)]
    exact Nat.le_refl st.n

theorem staged_epAt_byte {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) {k : Nat}
    (hk : Zjson.ParserProof.ModelFull.epAt (stagedBase st) k < st.n) :
    Zjson.ParserProof.ModelFull.epAt (stagedBase st) k < st.doc.length ∧
      st.doc.getD (Zjson.ParserProof.ModelFull.epAt (stagedBase st) k) 0 < 256 := by
  by_cases hklen : k < (stagedBase st).ep.length
  · have he : Zjson.ParserProof.ModelFull.epAt (stagedBase st) k =
        (stagedBase st).ep.getD k 0 :=
      Zjson.ParserProof.ModelFull.epAt_of_lt hklen
    rw [he] at hk ⊢
    exact (staged_readable_bytes hpre h).1 ((stagedBase st).ep.getD k 0) hk
  · exfalso
    have hge : (stagedBase st).ep.length ≤ k := Nat.le_of_not_lt hklen
    rw [Zjson.ParserProof.ModelFull.epAt_of_ge hge] at hk
    exact Nat.lt_irrefl st.n hk

theorem staged_walkFrame {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (h : StageRun a (.staged st)) (cfg : WalkConfig) :
    Frame (stagedState st) (walkFull (stagedEntryInput cfg st) (stagedState st)).state := by
  have hpre' : walkContract.pre (stagedEntryInput cfg st) (stagedState st) :=
    ⟨staged_phasePre hpre h, rfl, rfl, rfl, rfl⟩
  cases hres : (walkFull (stagedEntryInput cfg st) (stagedState st)).res with
  | ok =>
      obtain ⟨_, hf⟩ :=
        walk_ok_final (stagedEntryInput cfg st) (stagedState st) hpre' hres
      obtain ⟨_, _, _, _, _, _, hf⟩ := hf
      exact hf
  | invalid =>
      obtain ⟨_, _, hf⟩ :=
        walk_invalid_reject (stagedEntryInput cfg st) (stagedState st) hres
      obtain ⟨_, _, _, hf⟩ := hf
      exact hf
  | limit =>
      obtain ⟨_, _, hf⟩ :=
        walk_limit_reject (stagedEntryInput cfg st) (stagedState st) hres
      obtain ⟨_, _, _, hf⟩ := hf
      exact hf
  | aborted =>
      obtain ⟨_, _, hf⟩ :=
        walk_abort_reject (stagedEntryInput cfg st) (stagedState st) hres
      obtain ⟨_, _, _, hf⟩ := hf
      exact hf

theorem staged_mem_safe {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hl : InitLink h c (stagedState st)) (hn : st.n = c.n) (cfg : WalkConfig) :
    (walkM (stagedEntryInput cfg st) (stagedState st)).fault = false ∧
    (∀ p, p < st.n →
      (peek (stagedState st) p).fault = false ∧
      (∃ a, h.lookup c.docPtr.alloc = some a ∧ a.init p = true ∧
        (peek (stagedState st) p).val = (a.bytes p).toNat)) ∧
    (∀ k, k < st.n + 8 → st.ep.getD k 0 ≤ st.n) ∧
    (∀ k, k < st.n + 8 → st.ep.getD k 0 < st.n →
      ∃ a, h.lookup c.docPtr.alloc = some a ∧
        a.inBounds (st.ep.getD k 0) = true ∧ a.init (st.ep.getD k 0) = true) ∧
    (∀ tag start stop, Emitted (stagedState st) st.n tag start stop →
      TokenWithin st.n tag start stop) ∧
    (∀ s' tag start stop, TapePush (stagedState st) s' tag start stop →
      Emitted (stagedState st) st.n tag start stop → TapeWithin st.n (stagedState st) →
        TapeWithin st.n s') := by
  have hpre' : walkContract.pre (stagedEntryInput cfg st) (stagedState st) :=
    ⟨staged_phasePre hpre hrun, rfl, rfl, rfl, rfl⟩
  have hs := staged_fields hrun
  have hep : (stagedEntryInput cfg st).base.ep =
      entryArray (stagedState st).doc (stagedEntryInput cfg st).base.n := by
    simp only [stagedEntryInput, stagedBase, stagedState]
    rw [hs.epEq, ← hs.docEq, ← hs.nEq]
  have hn' : (stagedEntryInput cfg st).base.n = c.n := by
    simpa [stagedEntryInput, stagedBase] using hn
  simpa [stagedEntryInput, stagedBase, stagedState] using
    covered_mem_safe (h := h) (c := c) (s := stagedState st)
      (i := stagedEntryInput cfg st) hl hn' hep hpre'

/-! ## Witness fixtures -/

/-- The document allocation carrying `trueData` in four initialized bytes. -/
def r4DocAlloc : Alloc :=
  ⟨4, fun i => UInt8.ofNat (trueData.getD i 0), fun _ => true⟩

/-- The witness heap: allocations `0` and `1` both carry `r4DocAlloc`. -/
def r4Heap : Heap :=
  Heap.setAlloc (Heap.setAlloc Heap.empty 0 r4DocAlloc) 1 r4DocAlloc

/-- The witness constructor: unpacked base, `n = 4`, zero document pointer,
window pointer at allocation `1`. -/
def r4Ctor : Ctor := ⟨false, false, 600, 4, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩

theorem r4InitLink : InitLink r4Heap r4Ctor (stagedState stTrue) := by
  refine ⟨rfl, rfl, ⟨r4DocAlloc, ?_, ?_⟩, ⟨r4DocAlloc, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · refine ⟨by decide, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : r4Ctor.n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        (simp [stagedState, stTrue]; decide)
  · rfl
  · refine ⟨by decide, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : r4Ctor.n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        (simp [stagedState, stTrue, paddedWindow]; decide)
  · intro i hi
    have hn : r4Ctor.n = 4 := rfl
    rw [hn] at hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;>
      (simp [stagedState, stTrue]; decide)
  · change r4Ctor.n ≤ (stagedState stTrue).doc.length
    decide
  · change r4Ctor.n ≤ (paddedWindow trueData 4).length
    rw [paddedWindow_length (by decide : 4 ≤ trueData.length)]
    decide

end Zjson.ReleaseFast.Safety
