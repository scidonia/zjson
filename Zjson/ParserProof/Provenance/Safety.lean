/-
# Covered-entry memory safety

Under the heap link and the root precondition, the covered walk is fault-free
(T7's `walk_mem_safe`, cited), every `peek` below `n` is a fault-free
initialized document byte, every staged entry read is at most `n` and names an
initialized document byte when below `n`, every recorded push form is within
`n`, and `TapeWithin` is preserved by a recorded push.

Anchors: `Zjson/ParserProof/Safety/Entry.lean:796` (`walk_mem_safe`),
`Zjson/ParserProof/Agreement/ContractEntry.lean:114` (`walkM`),
`Zjson/ParserProof/Agreement/Defs.lean:181,186` (`peek`, `peekEp`),
`walk.zig:767-831` (`walk`).
-/
import Zjson.ParserProof.Provenance.ReadOrigin
import Zjson.ParserProof.Provenance.Tape
import Zjson.ParserProof.Agreement.ContractEntry
import Zjson.ParserProof.Safety.Entry

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Memory
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Safety

theorem covered_mem_safe {h : Heap} {c : Ctor} {s : PhaseState} {i : EntryInput}
    (hl : InitLink h c s) (hn : i.base.n = c.n)
    (hep : i.base.ep = entryArray s.doc i.base.n)
    (hpre : walkContract.pre i s) :
    (walkM i s).fault = false ∧
    (∀ p, p < i.base.n →
      (peek s p).fault = false ∧
      (∃ a, h.lookup c.docPtr.alloc = some a ∧ a.init p = true ∧
        (peek s p).val = (a.bytes p).toNat)) ∧
    (∀ k, k < i.base.n + 8 → (i.base.ep.getD k 0) ≤ i.base.n) ∧
    (∀ k, k < i.base.n + 8 → (i.base.ep.getD k 0) < i.base.n →
      ∃ a, h.lookup c.docPtr.alloc = some a ∧
        a.inBounds (i.base.ep.getD k 0) = true ∧
        a.init (i.base.ep.getD k 0) = true) ∧
    (∀ tag start stop, Emitted s i.base.n tag start stop →
      TokenWithin i.base.n tag start stop) ∧
    (∀ s' tag start stop, TapePush s s' tag start stop →
      Emitted s i.base.n tag start stop → TapeWithin i.base.n s →
        TapeWithin i.base.n s') := by
  refine ⟨(walk_mem_safe hpre).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p < c.n := hn ▸ hp
    obtain ⟨a, hlook, _, hinit, hval, hfault⟩ := peek_origin hl hp'
    exact ⟨hfault, ⟨a, hlook, hinit, hval⟩⟩
  · intro k hk
    rw [hep]
    exact entryArray_getD_le s.doc i.base.n k hk
  · intro k hk hlt
    rw [hep] at hlt ⊢
    obtain ⟨a, hlook, hcar⟩ := hl.doc_carries
    have hltc : (entryArray s.doc i.base.n).getD k 0 < c.n := by
      rw [← hn]
      exact hlt
    refine ⟨a, hlook, ?_, hcar.2.1 _ hltc⟩
    unfold Alloc.inBounds
    rw [decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le hltc hcar.1
  · intro tag start stop hemit
    exact emitted_tokenWithin hemit
  · intro s' tag start stop hpush hemit hs
    exact tapeWithin_push hpush (emitted_tokenWithin hemit) hs
#print axioms covered_mem_safe

/-! ## Witness and negative control -/

private def witnessDoc : List Nat := [0x74, 0x72, 0x75, 0x65]

private def witnessBytes : Nat → UInt8 := fun i => UInt8.ofNat (witnessDoc.getD i 0)

private def witnessAlloc : Alloc := ⟨4, witnessBytes, fun _ => true⟩

private def witnessHeap : Heap :=
  ⟨fun id => if id = 0 then some witnessAlloc else none⟩

private def witnessCtor : Ctor := ⟨false, false, 520, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def witnessState : PhaseState :=
  { doc := witnessDoc
    win := witnessDoc
    scratch := []
    tape := []
    count := 0
    capacity := 1
    anyHi := false
    error := none
    refusal := none }

private def witnessInput : EntryInput :=
  { cfg := ⟨false, false, false, false, false⟩
    base := { n := 4, ep := entryArray witnessDoc 4, xp := [], nxp := 0, depthLimit := 520 } }

private def badAlloc : Alloc := ⟨4, witnessBytes, fun i => decide (i ≠ 2)⟩

private def badHeap : Heap :=
  ⟨fun id => if id = 0 then some badAlloc else none⟩

private theorem witnessLink : InitLink witnessHeap witnessCtor witnessState := by
  refine ⟨rfl, rfl, ⟨witnessAlloc, rfl, ?_⟩, ⟨witnessAlloc, rfl, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : witnessCtor.n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : witnessCtor.n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have hn : witnessCtor.n = 4 := rfl
    rw [hn] at hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · decide
  · decide
#print axioms witnessLink

private theorem witnessPre : walkContract.pre witnessInput witnessState := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, by decide, by decide, by decide, rfl, ?_, by decide, by decide⟩
  simp only [witnessInput]
  rw [entryArray_length]
  decide
#print axioms witnessPre

/-- Witness: the covered entry's hypotheses are satisfiable, and the run is
fault-free. -/
example : (walkM witnessInput witnessState).fault = false :=
  (covered_mem_safe (h := witnessHeap) (c := witnessCtor) (s := witnessState)
    (i := witnessInput) witnessLink rfl rfl witnessPre).1

/-- Witness: the second conjunct gives the initialized document byte at `p = 0`. -/
example : (peek witnessState 0).fault = false :=
  ((covered_mem_safe (h := witnessHeap) (c := witnessCtor) (s := witnessState)
    (i := witnessInput) witnessLink rfl rfl witnessPre).2.1 0 (by decide)).1

/-- Negative control: leaving byte `2` uninitialized breaks the heap link, so the
initialization conjunct cannot be discharged from that heap. -/
example : ¬ InitLink badHeap witnessCtor witnessState := by
  intro hl
  obtain ⟨_, _, hdoc, _, _, _, _⟩ := hl
  obtain ⟨a, ha, hcar⟩ := hdoc
  have hlook : badHeap.lookup 0 = some badAlloc := rfl
  have ha' : badHeap.lookup 0 = some a := ha
  rw [hlook] at ha'
  have hae : a = badAlloc := (Option.some.inj ha').symm
  subst a
  have hinit := hcar.2.1 2 (by decide)
  simp [badAlloc] at hinit

end Zjson.ParserProof.Provenance
