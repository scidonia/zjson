/-
# Little-endian encoding of the document and the entry array

The canonical ABI memory (`Compiled.stageMem`) writes the document's bytes at
`docBase` and each entry as four little-endian bytes at `epBase + 4 * j`. This
module proves that encoding both ways: a covered byte at `docBase + j` is the
document's byte, a 32-bit word at `epBase + 4 * j` is the array's entry `j`, and
the list-level images of the two readings recover the model's `docU8` view and
its entry array.

The digit identity is the only arithmetic: `Mem.word32` weights the four bytes
by `1, 256, 65536, 16777216`, and a value below `2 ^ 32` is recovered exactly.
The document region cannot shadow the entry region because `epBase = 2 ^ 32`
is above every document the covered domain admits.
-/
import Zjson.ParserProof.Compiled.ABI
import Zjson.ParserProof.Stage1.Defs

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open Zjson.ParserProof.Stage1

/-- The four little-endian bytes of a 32-bit value, under `Mem.word32`'s
weights, sum back to the value. -/
theorem word32_digits (v : Nat) (h : v < 2 ^ 32) :
    leByte v 0 + 256 * leByte v 1 + 65536 * leByte v 2 + 16777216 * leByte v 3 = v := by
  have h0 : leByte v 0 = v % 256 := by
    show (v / 256 ^ 0) % 256 = v % 256
    rw [show 256 ^ 0 = 1 from rfl, Nat.div_one]
  have h1 : leByte v 1 = (v / 256) % 256 := by
    show (v / 256 ^ 1) % 256 = (v / 256) % 256
    rfl
  have h2 : leByte v 2 = (v / 65536) % 256 := by
    show (v / 256 ^ 2) % 256 = (v / 65536) % 256
    rfl
  have h3 : leByte v 3 = (v / 16777216) % 256 := by
    show (v / 256 ^ 3) % 256 = (v / 16777216) % 256
    rfl
  rw [h0, h1, h2, h3]
  have e1 : 256 * (v / 256) + v % 256 = v := Nat.div_add_mod v 256
  have e2 : 256 * (v / 65536) + (v / 256) % 256 = v / 256 := by
    have hh := Nat.div_add_mod (v / 256) 256
    rw [Nat.div_div_eq_div_mul, show 256 * 256 = 65536 from rfl] at hh
    exact hh
  have e3 : 256 * (v / 16777216) + (v / 65536) % 256 = v / 65536 := by
    have hh := Nat.div_add_mod (v / 65536) 256
    rw [Nat.div_div_eq_div_mul, show 65536 * 256 = 16777216 from rfl] at hh
    exact hh
  have hd : v / 16777216 < 256 := by
    have h2' : v < 16777216 * 256 := by
      have : (16777216 * 256 : Nat) = 2 ^ 32 := by decide
      rw [this]; exact h
    exact Nat.div_lt_of_lt_mul h2'
  have e4 : (v / 16777216) % 256 = v / 16777216 := Nat.mod_eq_of_lt hd
  rw [e4]
  omega

/-- The ABI memory holds the document's byte at every covered index, and the
byte is a valid `uint8_t`. -/
theorem stageMem_byte (doc : List Nat) (n : Nat) (ep : List Nat) (j : Nat)
    (hj : j < n) (hb : doc.getD j 0 < 256) :
    (stageMem doc n ep).byte (docBase + j) = doc.getD j 0 ∧
      (stageMem doc n ep).byte (docBase + j) < 256 := by
  have hb' : (stageMem doc n ep).byte (docBase + j) = doc.getD j 0 := by
    simp [stageMem, docBase, hj]
  exact ⟨hb', by rw [hb']; exact hb⟩

/-- The 32-bit little-endian word at `epBase + 4 * j` is the array's entry `j`.
The length bound keeps the document region from shadowing the entry region. -/
theorem stageMem_word32 (doc : List Nat) (n : Nat) (ep : List Nat) (j : Nat)
    (hn : n ≤ epBase) (hj : j < ep.length) (hb : ep.getD j 0 < 2 ^ 32) :
    (stageMem doc n ep).word32 (epBase + 4 * j) = ep.getD j 0 := by
  have hbyte : ∀ i, i < 4 →
      (stageMem doc n ep).byte (epBase + 4 * j + i) = leByte (ep.getD j 0) i := by
    intro i hi
    have hnot : ¬ (epBase + 4 * j + i < n) := by omega
    have hcond : epBase ≤ epBase + 4 * j + i ∧ epBase + 4 * j + i < epBase + 4 * ep.length := by
      omega
    simp only [stageMem, if_neg hnot, if_pos hcond]
    have h4 : epBase + 4 * j + i - epBase = i + 4 * j := by omega
    rw [h4]
    have hdiv : (i + 4 * j) / 4 = j := by
      rw [Nat.add_mul_div_left i j (by decide : 0 < 4), Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (i + 4 * j) % 4 = i := by
      rw [Nat.add_mul_mod_self_left i 4 j, Nat.mod_eq_of_lt hi]
    rw [hdiv, hmod]
  have h0 := hbyte 0 (by decide)
  have h1 := hbyte 1 (by decide)
  have h2 := hbyte 2 (by decide)
  have h3 := hbyte 3 (by decide)
  rw [Nat.add_zero] at h0
  unfold Zjson.Externs.Mem.word32
  rw [h0, h1, h2, h3]
  exact word32_digits (ep.getD j 0) hb

/-- Reading the memory's first `n` bytes as naturals recovers the model's
`docU8` image. -/
theorem stageMem_doc (doc : List Nat) (n : Nat) (ep : List Nat)
    (hn : n ≤ doc.length) (hb : ∀ j, j < n → doc.getD j 0 < 256) :
    (List.range n).map (fun j => (stageMem doc n ep).byte (docBase + j)) =
      (docU8 doc n).map UInt8.toNat := by
  have hmap : (List.range n).map (fun j => (stageMem doc n ep).byte (docBase + j)) =
      (List.range n).map (fun j => doc.getD j 0) := by
    apply List.map_congr_left
    intro j hj
    exact (stageMem_byte doc n ep j (List.mem_range.mp hj) (hb j (List.mem_range.mp hj))).1
  have hdocU8 : (List.range n).map (fun j => doc.getD j 0) =
      (docU8 doc n).map UInt8.toNat := by
    unfold docU8
    rw [List.map_map]
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hn]
    · intro i hi1 hi2
      have hi : i < n := by simpa [List.length_take, Nat.min_eq_left hn] using hi1
      have hid : i < doc.length := Nat.lt_of_lt_of_le hi hn
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_take]
      rw [show (UInt8.ofNat doc[i]).toNat = doc[i] % 256 from rfl, Nat.mod_eq_of_lt]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid]
        rfl
      · have := hb i hi
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid] at this
  rw [hmap, hdocU8]

/-- Reading every entry word in order recovers the entry array. -/
theorem stageMem_ep (doc : List Nat) (n : Nat) (ep : List Nat)
    (hn : n ≤ epBase) (hb : ∀ j, j < ep.length → ep.getD j 0 < 2 ^ 32) :
    (List.range ep.length).map (fun j => (stageMem doc n ep).word32 (epBase + 4 * j)) =
      ep := by
  apply List.ext_getElem
  · simp [List.length_map]
  · intro i hi1 hi2
    have hi' : i < ep.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [stageMem_word32 doc n ep i hn hi' (hb i hi')]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl

/-! ## Encoding witnesses -/

#guard (leByte 300 1) == 1

example : leByte 300 0 + 256 * leByte 300 1 + 65536 * leByte 300 2 +
    16777216 * leByte 300 3 = 300 := by decide
example : leByte 0 0 + 256 * leByte 0 1 + 65536 * leByte 0 2 +
    16777216 * leByte 0 3 = 0 := by decide

example : (stageMem [0x7B, 0x7D] 2 [0, 1]).byte 0 = 0x7B := by decide
example : (stageMem [0x7B, 0x7D] 2 [0, 1]).byte 1 = 0x7D := by decide

example : (stageMem [0x7B, 0x7D] 2 [0, 1]).word32 (epBase + 4 * 0) = 0 := by decide
example : (stageMem [0x7B, 0x7D] 2 [0, 1]).word32 (epBase + 4 * 1) = 1 := by decide

example : (List.range 2).map
    (fun j => (stageMem [0x7B, 0x7D] 2 [0, 1]).byte (docBase + j)) =
      (docU8 [0x7B, 0x7D] 2).map UInt8.toNat := by decide

example : (List.range 2).map
    (fun j => (stageMem [0x7B, 0x7D] 2 [0, 1]).word32 (epBase + 4 * j)) =
      [0, 1] := by decide

#print axioms word32_digits
#print axioms stageMem_byte
#print axioms stageMem_word32
#print axioms stageMem_doc
#print axioms stageMem_ep

end Zjson.ParserProof.Compiled
