/-
# The heap link: initialized storage for the phase's read surface

`InitLink` ties the abstract phase byte lists to the heap's per-byte
initialization and contents: the document and window allocations are live, the
first `n` bytes are storage, initialized, and carry the phase's bytes, the two
surfaces agree on those bytes, and both lists are long enough. The pointer
offsets are zero, so the read footprint of an `n`-byte surface is exactly the
carried indices.

Anchors: `walk.zig:787` (read base selection), `Zjson/Semantics/Model/Heap.lean:15`
(`Alloc` with separate `bytes`/`init`), `Zjson/Memory/Basic.lean:25`
(`Footprint.range`), `:117` (`Footprint.mem_range_iff`).
-/
import Zjson.ParserProof.Provenance.Init
import Zjson.Semantics.Model.Heap
import Zjson.Memory.Basic

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Memory
open Zjson.ParserProof.Core

/-- The first `n` bytes of an allocation are storage, initialized, and carry a
byte list. -/
def AllocCarries (a : Alloc) (n : Nat) (bytes : List Nat) : Prop :=
  n ≤ a.extent ∧ (∀ i, i < n → a.init i = true) ∧
    (∀ i, i < n → (a.bytes i).toNat = bytes.getD i 0)

/-- The document and window allocations carry the phase's read surface, with
zero pointer offsets and pointwise agreement on the first `n` bytes. -/
def InitLink (h : Heap) (c : Ctor) (s : PhaseState) : Prop :=
  c.docPtr.toNat = 0 ∧ c.winPtr.toNat = 0 ∧
  (∃ a, h.lookup c.docPtr.alloc = some a ∧ AllocCarries a c.n s.doc) ∧
  (∃ a, h.lookup c.winPtr.alloc = some a ∧ AllocCarries a c.n s.win) ∧
  (∀ i, i < c.n → s.doc.getD i 0 = s.win.getD i 0) ∧
  c.n ≤ s.doc.length ∧ c.n ≤ s.win.length

theorem InitLink.doc_carries {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) :
    ∃ a, h.lookup c.docPtr.alloc = some a ∧ AllocCarries a c.n s.doc := by
  obtain ⟨_, _, hdoc, _, _, _, _⟩ := hl
  exact hdoc
#print axioms InitLink.doc_carries

theorem InitLink.win_carries {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) :
    ∃ a, h.lookup c.winPtr.alloc = some a ∧ AllocCarries a c.n s.win := by
  obtain ⟨_, _, _, hwin, _, _, _⟩ := hl
  exact hwin
#print axioms InitLink.win_carries

theorem InitLink.surface_agree {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) :
    ∀ i, i < c.n → s.doc.getD i 0 = s.win.getD i 0 := by
  obtain ⟨_, _, _, _, hsurf, _, _⟩ := hl
  exact hsurf
#print axioms InitLink.surface_agree

theorem InitLink.doc_length {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) : c.n ≤ s.doc.length := by
  obtain ⟨_, _, _, _, _, hlen, _⟩ := hl
  exact hlen
#print axioms InitLink.doc_length

theorem InitLink.win_length {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) : c.n ≤ s.win.length := by
  obtain ⟨_, _, _, _, _, _, hlen⟩ := hl
  exact hlen
#print axioms InitLink.win_length

theorem InitLink.byte_initialized {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) {i : Nat} (hi : i < c.n) :
    ∃ a, h.lookup c.docPtr.alloc = some a ∧ a.readable i = true ∧
      (a.bytes i).toNat = s.doc.getD i 0 := by
  obtain ⟨_, _, hdoc, _, _, _, _⟩ := hl
  obtain ⟨a, ha, hcar⟩ := hdoc
  refine ⟨a, ha, ?_, hcar.2.2 i hi⟩
  unfold Alloc.readable
  rw [Bool.and_eq_true]
  exact ⟨by unfold Alloc.inBounds; rw [decide_eq_true_eq]; exact Nat.lt_of_lt_of_le hi hcar.1,
    hcar.2.1 i hi⟩
#print axioms InitLink.byte_initialized

theorem readSurface_footprint_initialized {h : Heap} {c : Ctor} {s : PhaseState}
    (hl : InitLink h c s) {l : Loc} (hmem : l ∈ c.docPtr.footprint c.n) :
    ∃ a, h.lookup l.alloc = some a ∧ a.readable l.off = true := by
  obtain ⟨hd, _, hdoc, _, _, _, _⟩ := hl
  obtain ⟨a, ha, hcar⟩ := hdoc
  simp only [Ptr.footprint, Footprint.mem_range_iff] at hmem
  obtain ⟨halloc, _, hlt⟩ := hmem
  have hoff : l.off < c.n := by
    rw [hd] at hlt
    simpa using hlt
  rw [halloc]
  refine ⟨a, ha, ?_⟩
  unfold Alloc.readable
  rw [Bool.and_eq_true]
  exact ⟨by unfold Alloc.inBounds; rw [decide_eq_true_eq]; exact Nat.lt_of_lt_of_le hoff hcar.1,
    hcar.2.1 l.off hoff⟩
#print axioms readSurface_footprint_initialized

/-! ## Witness and negative control -/

private def witnessDoc : List Nat := [0x74, 0x72, 0x75, 0x65]

private def witnessBytes : Nat → UInt8 := fun i => UInt8.ofNat (witnessDoc.getD i 0)

private def witnessAlloc : Alloc := ⟨4, witnessBytes, fun _ => true⟩

private def witnessHeap : Heap :=
  ⟨fun id => if id = 0 then some witnessAlloc else if id = 1 then some witnessAlloc else none⟩

private def witnessCtor : Ctor := ⟨false, false, 600, 4, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩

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

private def badAlloc : Alloc := ⟨4, witnessBytes, fun i => decide (i ≠ 2)⟩

private def badHeap : Heap :=
  ⟨fun id => if id = 0 then some badAlloc else if id = 1 then some badAlloc else none⟩

/-- Witness: the document and window allocations carry the first four bytes and
the surfaces agree. -/
example : InitLink witnessHeap witnessCtor witnessState := by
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

/-- Negative control: leaving byte `2` uninitialized breaks the link. -/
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
