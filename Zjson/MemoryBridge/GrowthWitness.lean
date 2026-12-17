import Zjson.MemoryBridge.BufferGrowth

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Theory.ZigSubset.MemoryModel

/-- A concrete successful `Sink.grow` from the empty sink, witnessed by the
first-allocation and layout-allocation extensions of `Mem.empty`. -/
theorem witness_sinkGrow_ok_empty :
    ∃ (s' : SinkState) (m' : Mem),
      SinkGrow m1Alloc 16 Mem.empty ⟨none, none, 0, 0⟩ (.ok s' m') ∧
      s'.nodeCount = 0 ∧ s'.cap = 64 := by
  let pn : Ptr := (Mem.empty.alloc (64 * 16) .zig).1
  let m1 : Mem := (Mem.empty.alloc (64 * 16) .zig).2
  let pl : Ptr := (m1.alloc (128 * 4) .zig).1
  let m2 : Mem := (m1.alloc (128 * 4) .zig).2
  have h1 : sliceAlloc m1Alloc Mem.empty 16 64 = .ok (some pn) 64 m1 := by
    unfold sliceAlloc
    rw [if_neg (by decide : (64 : Nat) ≠ 0)]
    rw [if_neg (by decide : ¬ ((16 : Nat) = 0 ∨ maxUsize / 16 < 64))]
    simp only [m1Alloc]
    dsimp
  have h2 : sliceAlloc m1Alloc m1 4 128 = .ok (some pl) 128 m2 := by
    unfold sliceAlloc
    rw [if_neg (by decide : (128 : Nat) ≠ 0)]
    rw [if_neg (by decide : ¬ ((4 : Nat) = 0 ∨ maxUsize / 4 < 128))]
    simp only [m1Alloc]
    dsimp
  obtain ⟨hwf1, hp1⟩ :=
    sliceAlloc_ok_fields m1Alloc_admissible Mem.empty_WF h1
  obtain ⟨hoffn, hwidn, hconn, hborn, hcelln, hother1⟩ := hp1 pn rfl
  obtain ⟨hwf2, hp2⟩ :=
    sliceAlloc_ok_fields m1Alloc_admissible hwf1 h2
  obtain ⟨hoffl, hwidl, hconl, hborl, hcelll, hother2⟩ := hp2 pl rfl
  obtain ⟨cl, hcl, hgl, hol, hxl, hrl, hbl⟩ := hcelll
  have hdst : ∀ j, j < 256 → pl.InBounds m2 (256 + j) := by
    intro j hj
    exact Ptr.inBounds_of_cell hcl hgl hoffl hwidl (ext := 128 * 4) hxl
      (256 + j) (by omega)
  obtain ⟨m3, hwrite, hwf3, _⟩ :=
    writeRange_spec (dst := pl) (get := fun _ => 0) (db := 256) (n := 256)
      hwidl hconl hwf2 hdst
  have hcopyN : copyRange pn pn 0 0 0 m3 = .ok m3 :=
    copyRange_zero pn pn 0 0 m3
  have hcopyP : copyRange pl pl 0 0 0 m3 = .ok m3 :=
    copyRange_zero pl pl 0 0 m3
  have hcopyC : copyRange pl pl 256 0 0 m3 = .ok m3 :=
    copyRange_zero pl pl 256 0 m3
  have hgrow :
      SinkGrow m1Alloc 16 Mem.empty ⟨none, none, 0, 0⟩
        (.ok ⟨some pn, some pl, 64, 0⟩ m3) := by
    refine SinkGrow.ok (m := Mem.empty) (m1 := m1) (m2 := m2)
      (m3 := m3) (m4 := m3) (m5 := m3) (m6 := m3) (m7 := m3) (m8 := m3)
      (s := ⟨none, none, 0, 0⟩) (pn := pn) (pl := pl)
      ?_ h1 h2 hwrite hcopyN hcopyP hcopyC rfl rfl
    decide
  exact ⟨⟨some pn, some pl, 64, 0⟩, m3, hgrow, rfl, rfl⟩

end Zjson.MemoryBridge
