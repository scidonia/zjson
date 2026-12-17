/-
Source-level denotation of the shipped SIMD copy helper
(`python/src/zigolean_dumps.zig:1061-1087`), whose exact text and SHA-256 digest
are pinned in `Encoder.Externs`.

The source walks `src` in ascending 32-byte vector blocks, then one block each
of 16, 8, 4, 2 and 1 bytes as the remainder allows.  The model below writes
each block into a shared destination byte function at the same source offset
and proves the resulting bytes are exactly `src[0..len)` in order and that
every byte at or past `len` is unchanged.  `Externs.copyWall_storeBytes`
realizes the same byte-wise copy as the M1 `CopyWall` contract.
-/
import Zjson.Theory.ZigSubset.Encoder.Externs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-- Write one `w`-byte block from `src` at offset `off` to `dst` at the same
offset, matching the source block load/store. -/
def copyBlockWrite (dst src : Nat → UInt8) (off w : Nat) : Nat → UInt8 :=
  fun j => if off ≤ j ∧ j < off + w then src j else dst j

theorem copyBytes_pin_shape :
    copyBytesSha256.length = 64 := by
  decide

theorem copyBlockWrite_inside (dst src : Nat → UInt8) {off w j : Nat}
    (hlo : off ≤ j) (hhi : j < off + w) :
    copyBlockWrite dst src off w j = src j := by
  simp [copyBlockWrite, hlo, hhi]

theorem copyBlockWrite_left (dst src : Nat → UInt8) {off w j : Nat}
    (h : j < off) :
    copyBlockWrite dst src off w j = dst j := by
  have hnot : ¬ (off ≤ j ∧ j < off + w) := by omega
  simp [copyBlockWrite, hnot]

theorem copyBlockWrite_right (dst src : Nat → UInt8) {off w j : Nat}
    (h : off + w ≤ j) :
    copyBlockWrite dst src off w j = dst j := by
  have hnot : ¬ (off ≤ j ∧ j < off + w) := by omega
  simp [copyBlockWrite, hnot]

/-- The source's leading 32-byte block loop with a fuel bound; `len` steps are
always enough because each step advances by 32. -/
def copyBlocks32Fuel (src : Nat → UInt8) (len : Nat) :
    Nat → (Nat → UInt8) → Nat → (Nat → UInt8) × Nat
  | 0, d, i => (d, i)
  | f + 1, d, i =>
      if i + 32 ≤ len then
        copyBlocks32Fuel src len f (copyBlockWrite d src i 32) (i + 32)
      else (d, i)

/-- The source starts the 32-byte loop at offset zero with `len` fuel. -/
def copyBlocks32 (src : Nat → UInt8) (len : Nat) (d : Nat → UInt8) :
    (Nat → UInt8) × Nat :=
  copyBlocks32Fuel src len len d 0

theorem copyBlocks32Fuel_spec (src : Nat → UInt8) (len : Nat) :
    ∀ (f : Nat) (d : Nat → UInt8) (i : Nat), i ≤ len →
      len - i < 32 * (f + 1) →
      let r := copyBlocks32Fuel src len f d i
      i ≤ r.2 ∧ r.2 ≤ len ∧ len < r.2 + 32 ∧
        (∀ k, k < i → r.1 k = d k) ∧
        (∀ k, i ≤ k → k < r.2 → r.1 k = src k) ∧
        (∀ j, len ≤ j → r.1 j = d j) := by
  intro f
  induction f with
  | zero =>
      intro d i hi hfuel
      have hnot : ¬ i + 32 ≤ len := by omega
      simp only [copyBlocks32Fuel]
      refine ⟨Nat.le_refl i, hi, by omega, ?_, ?_, ?_⟩
      · intro k hk; trivial
      · intro k hki hkr; omega
      · intro j hj; trivial
  | succ f ih =>
      intro d i hi hfuel
      by_cases h : i + 32 ≤ len
      · simp only [copyBlocks32Fuel, h, if_true]
        have hi' : i + 32 ≤ len := h
        have hfuel' : len - (i + 32) < 32 * (f + 1) := by omega
        have hres := ih (copyBlockWrite d src i 32) (i + 32) hi' hfuel'
        dsimp only at hres
        obtain ⟨hge, hle, hrem, hpre, hrange, hout⟩ := hres
        refine ⟨by omega, hle, hrem, ?_, ?_, ?_⟩
        · intro k hk
          have hk' : k < i + 32 := by omega
          rw [hpre k hk']
          exact copyBlockWrite_left d src (by omega)
        · intro k hki hkr
          by_cases hk32 : k < i + 32
          · rw [hpre k hk32]
            exact copyBlockWrite_inside d src hki hk32
          · have hki' : i + 32 ≤ k := Nat.le_of_not_gt hk32
            exact hrange k hki' hkr
        · intro j hj
          rw [hout j hj]
          exact copyBlockWrite_right d src (by omega)
      · simp only [copyBlocks32Fuel, if_neg h]
        refine ⟨Nat.le_refl i, hi, by omega, ?_, ?_, ?_⟩
        · intro k hk; trivial
        · intro k hki hkr; omega
        · intro j hj; trivial

theorem copyBlocks32_spec (src : Nat → UInt8) (len : Nat)
    (d : Nat → UInt8) :
    let r := copyBlocks32 src len d
    r.2 ≤ len ∧ len < r.2 + 32 ∧
      (∀ k, k < r.2 → r.1 k = src k) ∧
      (∀ j, len ≤ j → r.1 j = d j) := by
  have h := copyBlocks32Fuel_spec src len len d 0 (Nat.zero_le len) (by omega)
  dsimp only [copyBlocks32] at h ⊢
  obtain ⟨-, hle, hrem, -, hrange, hout⟩ := h
  exact ⟨hle, hrem, fun k hk => hrange k (Nat.zero_le _) hk, hout⟩

/-- One tail block of width `w`: the source advances and writes it when the
remaining length still holds the whole block. -/
def copyTailStep (src : Nat → UInt8) (len w : Nat)
    (st : Nat × (Nat → UInt8)) : Nat × (Nat → UInt8) :=
  if st.1 + w ≤ len then
    (st.1 + w, copyBlockWrite st.2 src st.1 w)
  else st

theorem copyTailStep_spec (src : Nat → UInt8) (len w : Nat)
    (st : Nat × (Nat → UInt8))
    (hi : st.1 ≤ len) (hpre : ∀ k < st.1, st.2 k = src k) :
    let r := copyTailStep src len w st
    r.1 ≤ len ∧ (∀ k < r.1, r.2 k = src k) ∧
      (∀ j, len ≤ j → r.2 j = st.2 j) := by
  unfold copyTailStep
  by_cases h : st.1 + w ≤ len
  · rw [if_pos h]
    dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      by_cases hkold : k < st.1
      · rw [copyBlockWrite_left st.2 src hkold]
        exact hpre k hkold
      · have hkge : st.1 ≤ k := Nat.le_of_not_gt hkold
        exact copyBlockWrite_inside st.2 src hkge hk
    · intro j hj
      exact copyBlockWrite_right st.2 src (by omega)
  · rw [if_neg h]
    exact ⟨hi, hpre, fun _ _ => rfl⟩

/-- The source's 16/8/4/2/1 tail sequence. -/
def copyTailSt (src : Nat → UInt8) (len : Nat) (d : Nat → UInt8) (i : Nat) :
    Nat × (Nat → UInt8) :=
  copyTailStep src len 1
    (copyTailStep src len 2
      (copyTailStep src len 4
        (copyTailStep src len 8
          (copyTailStep src len 16 (i, d)))))

theorem copyTailSt_spec (src : Nat → UInt8) (len : Nat)
    (d : Nat → UInt8) (i : Nat) (hi : i ≤ len)
    (hrem : len < i + 32)
    (hpre : ∀ k < i, d k = src k) :
    (copyTailSt src len d i).1 = len ∧
      (∀ k < len, (copyTailSt src len d i).2 k = src k) ∧
      (∀ j, len ≤ j → (copyTailSt src len d i).2 j = d j) := by
  let s1 := copyTailStep src len 16 (i, d)
  let s2 := copyTailStep src len 8 s1
  let s3 := copyTailStep src len 4 s2
  let s4 := copyTailStep src len 2 s3
  let s5 := copyTailStep src len 1 s4
  have hcopy : copyTailSt src len d i = s5 := rfl
  rw [hcopy]
  have h1 : s1.1 ≤ len ∧ (∀ k < s1.1, s1.2 k = src k) ∧
      (∀ j, len ≤ j → s1.2 j = d j) :=
    copyTailStep_spec src len 16 (i, d) hi hpre
  have h2 : s2.1 ≤ len ∧ (∀ k < s2.1, s2.2 k = src k) ∧
      (∀ j, len ≤ j → s2.2 j = s1.2 j) :=
    copyTailStep_spec src len 8 s1 h1.1 h1.2.1
  have h3 : s3.1 ≤ len ∧ (∀ k < s3.1, s3.2 k = src k) ∧
      (∀ j, len ≤ j → s3.2 j = s2.2 j) :=
    copyTailStep_spec src len 4 s2 h2.1 h2.2.1
  have h4 : s4.1 ≤ len ∧ (∀ k < s4.1, s4.2 k = src k) ∧
      (∀ j, len ≤ j → s4.2 j = s3.2 j) :=
    copyTailStep_spec src len 2 s3 h3.1 h3.2.1
  have h5 : s5.1 ≤ len ∧ (∀ k < s5.1, s5.2 k = src k) ∧
      (∀ j, len ≤ j → s5.2 j = s4.2 j) :=
    copyTailStep_spec src len 1 s4 h4.1 h4.2.1
  have hend : s5.1 = len := by
    simp only [s5, s4, s3, s2, s1, copyTailStep]
    repeat (first | split | omega)
  have hout : ∀ j, len ≤ j → s5.2 j = d j := by
    intro j hj
    rw [h5.2.2 j hj, h4.2.2 j hj, h3.2.2 j hj, h2.2.2 j hj, h1.2.2 j hj]
  refine ⟨hend, ?_, hout⟩
  intro k hk
  exact h5.2.1 k (by omega)

/-- The source `copyBytes` byte denotation: after the 32-byte loop and the
tail sequence, the destination at `[0, len)` holds `src` and every byte at or
past `len` is the caller's original byte. -/
def copyBytesSource (dst src : Nat → UInt8) (len : Nat) : Nat → UInt8 :=
  let main := copyBlocks32 src len dst
  (copyTailSt src len main.1 main.2).2

theorem copyBytesSource_spec (dst src : Nat → UInt8) (len : Nat) :
    (∀ k < len, copyBytesSource dst src len k = src k) ∧
      (∀ j, len ≤ j → copyBytesSource dst src len j = dst j) := by
  unfold copyBytesSource
  have hmain := copyBlocks32_spec src len dst
  dsimp only at hmain
  obtain ⟨hle, hrem, hpre, hout⟩ := hmain
  have htail := copyTailSt_spec src len
    (copyBlocks32 src len dst).1 (copyBlocks32 src len dst).2 hle hrem hpre
  obtain ⟨hend, htailPre, htailOut⟩ := htail
  constructor
  · intro k hk
    exact htailPre k hk
  · intro j hj
    exact (htailOut j hj).trans (hout j hj)

/-- Concrete source-copy witness at the middle byte and just past the copied
length; the full prefix/suffix claim is `copyBytesSource_spec`. -/
theorem witness_copyBytesSource_len8 :
    copyBytesSource (fun _ => (0 : UInt8)) (fun _ => (42 : UInt8)) 8 3 = 42 ∧
      copyBytesSource (fun _ => (0 : UInt8)) (fun _ => (42 : UInt8)) 8 8 = 0 := by
  have h := copyBytesSource_spec (fun _ => (0 : UInt8)) (fun _ => (42 : UInt8)) 8
  exact ⟨h.1 3 (by decide), h.2 8 (by decide)⟩

#print axioms copyBytes_pin_shape
#print axioms copyBlockWrite_inside
#print axioms copyBlockWrite_left
#print axioms copyBlockWrite_right
#print axioms copyBlocks32Fuel_spec
#print axioms copyBlocks32_spec
#print axioms copyTailStep_spec
#print axioms copyTailSt_spec
#print axioms copyBytesSource_spec
#print axioms witness_copyBytesSource_len8

end Zjson.Theory.ZigSubset.Encoder
