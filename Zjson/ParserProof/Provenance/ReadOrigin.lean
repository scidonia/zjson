/-
# Read origins: document bytes and staged entries

A document read below `n` is fault-free and returns the initialized heap byte at
the read offset, on the document allocation or — under `padded_base` — the
window allocation. A staged entry read below `n + 8` returns at most `n`, and a
value below `n` names an in-bounds initialized document byte.

Anchors: `walk.zig:787` (read base selection), `Zjson/ParserProof/Agreement/Defs.lean:181`
(`peek`), `:186` (`peekEp`), `Zjson/ParserProof/Stage1/Defs.lean:218`
(`entryArray_length`), `:231` (`entryArray_getD_real`), `:238`
(`entryArray_sentinel`), `:249` (`entryArray_epLen`).
-/
import Zjson.ParserProof.Provenance.HeapLink
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Agreement.Defs

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Memory
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement

/-- The phase's entry array is the model entry array of its document. -/
def EpLink (i : PhaseInput) (s : PhaseState) : Prop :=
  i.ep = entryArray s.doc i.n

theorem entryArray_getD_le (doc : List Nat) (n k : Nat) (hk : k < n + 8) :
    (entryArray doc n).getD k 0 ≤ n := by
  by_cases hkL : k < (stage1Positions (docU8 doc n)).length
  · rw [entryArray_getD_real doc n k hkL]
    have hmem : (stage1Positions (docU8 doc n)).getD k 0 ∈ stage1Positions (docU8 doc n) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL]
      exact List.getElem_mem hkL
    exact Nat.le_of_lt (stage1Positions_docU8_lt doc n hmem)
  · rw [entryArray_sentinel doc n k (by omega) hk]
    exact Nat.le_refl n
#print axioms entryArray_getD_le

theorem peek_origin {h : Heap} {c : Ctor} {s : PhaseState} (hl : InitLink h c s)
    {p : Nat} (hp : p < c.n) :
    ∃ a, h.lookup c.docPtr.alloc = some a ∧ a.inBounds p = true ∧
      a.init p = true ∧ (peek s p).val = (a.bytes p).toNat ∧
      (peek s p).fault = false := by
  obtain ⟨a, hlook, hcar⟩ := hl.doc_carries
  have hlen : c.n ≤ s.doc.length := hl.doc_length
  refine ⟨a, hlook, ?_, hcar.2.1 p hp, ?_, ?_⟩
  · unfold Alloc.inBounds
    rw [decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le hp hcar.1
  · show s.doc.getD p 0 = (a.bytes p).toNat
    exact (hcar.2.2 p hp).symm
  · show decide (¬ p < s.doc.length) = false
    by_cases hdoc : p < s.doc.length
    · simp [hdoc]
    · exfalso
      omega
#print axioms peek_origin

theorem peek_window_origin {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) (hpad : c.paddedBase = true) {p : Nat} (hp : p < c.n) :
    (initOf c).readPtr = c.winPtr ∧
    ∃ a, h.lookup c.winPtr.alloc = some a ∧ a.inBounds p = true ∧
      a.init p = true ∧ (peek s p).val = (a.bytes p).toNat := by
  refine ⟨?_, ?_⟩
  · simp [initOf, hpad]
  · obtain ⟨a, hlook, hcar⟩ := hl.win_carries
    refine ⟨a, hlook, ?_, hcar.2.1 p hp, ?_⟩
    · unfold Alloc.inBounds
      rw [decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le hp hcar.1
    · show s.doc.getD p 0 = (a.bytes p).toNat
      rw [hl.surface_agree p hp]
      exact (hcar.2.2 p hp).symm
#print axioms peek_window_origin

theorem peekEp_origin {h : Heap} {c : Ctor} {s : PhaseState} {i : PhaseInput}
    (hl : InitLink h c s) (he : EpLink i s) (hn : i.n = c.n) {k : Nat}
    (hk : k < i.n + 8) :
    (peekEp i k).fault = false ∧ (peekEp i k).val ≤ i.n ∧
      ((peekEp i k).val < i.n →
        ∃ a, h.lookup c.docPtr.alloc = some a ∧
          a.inBounds (peekEp i k).val = true ∧ a.init (peekEp i k).val = true) := by
  have hlen : k < i.ep.length := by
    rw [he, entryArray_length]
    omega
  have hval : (peekEp i k).val = (entryArray s.doc i.n).getD k 0 := by
    show i.ep.getD k 0 = (entryArray s.doc i.n).getD k 0
    rw [he]
  refine ⟨?_, ?_, ?_⟩
  · show decide (¬ k < i.ep.length) = false
    by_cases h : k < i.ep.length
    · simp [h]
    · exfalso
      omega
  · rw [hval]
    exact entryArray_getD_le s.doc i.n k hk
  · intro hlt
    rw [hval] at hlt ⊢
    obtain ⟨a, hlook, hcar⟩ := hl.doc_carries
    have hltc : (entryArray s.doc i.n).getD k 0 < c.n := by
      rw [← hn]
      exact hlt
    refine ⟨a, hlook, ?_, hcar.2.1 _ hltc⟩
    unfold Alloc.inBounds
    rw [decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le hltc hcar.1
#print axioms peekEp_origin

/-! ## Witness and negative controls -/

private def witnessDoc : List Nat := [0x74, 0x72, 0x75, 0x65]

private def witnessBytes : Nat → UInt8 := fun i => UInt8.ofNat (witnessDoc.getD i 0)

private def witnessAlloc : Alloc := ⟨4, witnessBytes, fun _ => true⟩

private def witnessHeap : Heap :=
  ⟨fun id => if id = 0 then some witnessAlloc else none⟩

private def witnessCtor : Ctor := ⟨false, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def witnessCtorPad : Ctor := ⟨true, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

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

private def witnessInput : PhaseInput :=
  { n := 4, ep := entryArray witnessDoc 4, xp := [], nxp := 0, depthLimit := 520 }

private theorem witnessLinkOf (pad : Bool) :
    InitLink witnessHeap ⟨pad, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ witnessState := by
  refine ⟨rfl, rfl, ⟨witnessAlloc, rfl, ?_⟩, ⟨witnessAlloc, rfl, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨Nat.le_refl 4, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : (⟨pad, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Ctor).n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨Nat.le_refl 4, ?_, ?_⟩
    · intro i _
      rfl
    · intro i hi
      have hn : (⟨pad, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Ctor).n = 4 := rfl
      rw [hn] at hi
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have hn : (⟨pad, false, 600, 4, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ : Ctor).n = 4 := rfl
    rw [hn] at hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 4
  · exact Nat.le_refl 4
#print axioms witnessLinkOf

private theorem witnessLink : InitLink witnessHeap witnessCtor witnessState :=
  witnessLinkOf false
#print axioms witnessLink

private theorem witnessLinkPad : InitLink witnessHeap witnessCtorPad witnessState :=
  witnessLinkOf true
#print axioms witnessLinkPad

/-- Witness: a document read below `n` is fault-free and returns the
initialized document byte. -/
example : (peek witnessState 0).fault = false ∧ (peek witnessState 0).val = 0x74 := by
  refine ⟨?_, ?_⟩
  · simp [peek, witnessState, witnessDoc]
  · simp [peek, witnessState, witnessDoc]

/-- Witness: the origin theorem at `p = 0` names an initialized heap byte. -/
example : ∃ a, witnessHeap.lookup witnessCtor.docPtr.alloc = some a ∧
    a.init 0 = true ∧ (peek witnessState 0).val = (a.bytes 0).toNat := by
  obtain ⟨a, hlook, _, hinit, hval, _⟩ :=
    peek_origin (h := witnessHeap) (c := witnessCtor) (s := witnessState)
      witnessLink (p := 0) (by decide)
  exact ⟨a, hlook, hinit, hval⟩

/-- Witness: under `padded_base` the read pointer is the window pointer and the
read value is the window allocation's initialized byte. -/
example : (initOf witnessCtorPad).readPtr = witnessCtorPad.winPtr ∧
    ∃ a, witnessHeap.lookup witnessCtorPad.winPtr.alloc = some a ∧
      a.init 0 = true ∧ (peek witnessState 0).val = (a.bytes 0).toNat := by
  obtain ⟨hp, a, hlook, _, hinit, hval⟩ :=
    peek_window_origin (h := witnessHeap) (c := witnessCtorPad) (s := witnessState)
      witnessLinkPad rfl (p := 0) (by decide)
  exact ⟨hp, ⟨a, hlook, hinit, hval⟩⟩

/-- Negative control: `p = 4` is not below `n`, so the read faults. -/
example : (peek witnessState 4).fault = true ∧ ¬ (4 < witnessCtor.n) := by
  refine ⟨?_, ?_⟩
  · simp [peek, witnessState, witnessDoc]
  · decide

/-- Witness: the staged entry array is total to `n + 8`; slot `3` is
bounded by `n`. -/
example : (entryArray witnessDoc 4).getD 3 0 ≤ 4 :=
  entryArray_getD_le _ _ _ (by decide)

/-- Witness: an entry read below `n + 8` is fault-free and at most `n`. -/
example : (peekEp witnessInput 3).fault = false ∧ (peekEp witnessInput 3).val ≤ 4 := by
  obtain ⟨hf, hle, _⟩ :=
    peekEp_origin (h := witnessHeap) (c := witnessCtor) (s := witnessState)
      (i := witnessInput) witnessLink rfl rfl (k := 3) (by decide)
  exact ⟨hf, hle⟩

/-- Negative control: slot `12` is outside `n + 8`, so the entry read faults. -/
example : (peekEp witnessInput 12).fault = true := by
  have hlen : (entryArray witnessDoc 4).length = 12 := entryArray_length witnessDoc 4
  simp [peekEp, witnessInput, hlen]

end Zjson.ParserProof.Provenance
