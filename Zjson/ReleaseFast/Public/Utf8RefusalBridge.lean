/-
# The bad-UTF-8 staging refusal, derived from the reference parser

The staging bad-UTF-8 branch fires exactly when the adapter's whole logical input
fails the UTF-8 gate (`utf8Ok`), while the reference parser validates UTF-8 only
where the grammar reads it: inside string bodies.  This module proves the bridge
the boundary composition was missing: **a document the whole-buffer gate rejects
is not accepted by the reference parser**.

The proof runs through the accepted-language relation.  A successful
`parseBytes` is a `ValidDocument` (`parseBytes_sound`), hence an `RfcText`
derivation; every byte such a derivation reads is either ASCII (structural bytes,
whitespace, literals, numbers) or a complete RFC 3629 character inside a string
body (`Utf8Char`).  A left-to-right UTF-8 scan therefore accepts the whole
document.  Contrapositively, `utf8Ok` false implies `parseBytes` refuses.

The refusal is stated as an arbitrary `ParseError`, not as `.invalid`: the
reference's outcome priority is length, byte-order mark, syntax and depth (with
depth checked at a container's opening byte), then capacity, so a deep ASCII
prefix can exhaust the depth limit before the parser reaches a malformed byte.
The lexical refusal rows (`.invalid ...`) are one case, not the only one.  The
boundary consumer only needs some refusal, so this is the exact statement the
`AdapterReplay` row was standing in for.
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.Scan
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.StringBytes.Utf8Units

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.StringBytes

/-! ## The whole-buffer gate on the reference carrier -/

/-- UTF-8 acceptance of the staging gate, read on the reference carrier.  The
adapter's logical input is `bs.toList.map UInt8.toNat`, so this is exactly the
`utf8Ok` the staging branch tests. -/
def utf8OkB (bs : Bytes) : Bool :=
  utf8Ok (bs.toList.map UInt8.toNat)

/-- An all-ASCII byte string is a fixed point of the UTF-8 scan. -/
theorem utf8Ok_ascii {l : List Nat} (h : ∀ x ∈ l, x < 0x80) : utf8Ok l = true := by
  induction l with
  | nil => simp
  | cons b t ih =>
      rw [utf8Ok_cons_ascii (h b (by simp))]
      exact ih (fun x hx => h x (by simp [hx]))

/-- An accepting raw unit depends only on the bytes it reads, so a suffix does
not change it. -/
theorem rawUnit_append_ok {b cp w : Nat} {t u : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b t = .ok cp w) :
    rawUnit b (t ++ u) = .ok cp w := by
  obtain ⟨hw2, hw4⟩ := rawUnit_ok_width hb hu
  have hw : w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hw with rfl | rfl | rfl
  · rcases rawUnit_ok_two_shape hb hu with ⟨b1, rest1, ht, hA1, hA2, h1a, h1b, hcp⟩
    rw [ht]
    simp only [List.cons_append]
    rw [rawUnit_two (b := b) (b1 := b1) (rest := rest1 ++ u) ⟨hA1, hA2⟩ ⟨h1a, h1b⟩, hcp]
  · rcases rawUnit_ok_three_shape hb hu with
      ⟨rfl, b1, b2, rest2, ht, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, rest2, ht, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨rfl, b1, b2, rest2, ht, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, rest2, ht, h1a, h1b, h2a, h2b, hcp⟩
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_e0 (b1 := b1) (b2 := b2) (rest := rest2 ++ u) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩, hcp]
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_e1ec (b := b) (b1 := b1) (b2 := b2) (rest := rest2 ++ u)
          ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩, hcp]
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_ed (b1 := b1) (b2 := b2) (rest := rest2 ++ u) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩, hcp]
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_eeef (b := b) (b1 := b1) (b2 := b2) (rest := rest2 ++ u)
          ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩, hcp]
  · rcases rawUnit_ok_four_shape hb hu with
      ⟨rfl, b1, b2, b3, rest3, ht, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, b3, rest3, ht, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
      ⟨rfl, b1, b2, b3, rest3, ht, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_f0 (b1 := b1) (b2 := b2) (b3 := b3) (rest := rest3 ++ u)
          ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩, hcp]
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_f1f3 (b := b) (b1 := b1) (b2 := b2) (b3 := b3) (rest := rest3 ++ u)
          ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩, hcp]
    · rw [ht]
      simp only [List.cons_append]
      rw [rawUnit_f4 (b1 := b1) (b2 := b2) (b3 := b3) (rest := rest3 ++ u)
          ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩, hcp]

/-- An accepting unit consumes at least its continuation bytes. -/
theorem rawUnit_ok_length {b cp w : Nat} {t : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b t = .ok cp w) : w - 1 ≤ t.length := by
  rcases rawUnit_ok_cases hb hu with
    ⟨b1, rest1, rfl, hA1, hA2, h1a, h1b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hB1, hB2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, rfl, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, rest2, rfl, hB1, hB2, h1a, h1b, h2a, h2b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, hB1, hB2, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩ |
    ⟨b1, b2, b3, rest3, rfl, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp, hw⟩
  all_goals (subst hw; simp)

/-- With a valid-UTF-8 prefix, the scan of the concatenation is the scan of the
suffix.  Well founded on the prefix's length, because a step lands on the unit's
suffix rather than on the tail. -/
theorem utf8Ok_append_of_true_aux :
    ∀ n, ∀ (x : List Nat), x.length = n → utf8Ok x = true →
      ∀ y : List Nat, utf8Ok (x ++ y) = utf8Ok y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro x hx hok y
      cases x with
      | nil => simp
      | cons b t =>
          simp only [List.length_cons] at hx
          by_cases hb : b < 0x80
          · have ht : utf8Ok t = true := by
              rw [utf8Ok_cons_ascii hb] at hok
              exact hok
            rw [List.cons_append, utf8Ok_cons_ascii hb]
            exact ih t.length (by omega) t rfl ht y
          · cases hu : rawUnit b t with
            | bad =>
                rw [utf8Ok_bad hb hu] at hok
                exact absurd hok (by simp)
            | ok cp w =>
                have ht : utf8Ok (t.drop (w - 1)) = true := by
                  rw [utf8Ok_utf8 hb hu] at hok
                  exact hok
                have hu' : rawUnit b (t ++ y) = .ok cp w := rawUnit_append_ok hb hu
                rw [List.cons_append, utf8Ok_utf8 hb hu']
                have hlen : w - 1 ≤ t.length := rawUnit_ok_length hb hu
                rw [List.drop_append_of_le_length hlen]
                exact ih (t.drop (w - 1)).length
                  (by rw [List.length_drop]; omega) (t.drop (w - 1)) rfl ht y

/-- A valid-UTF-8 prefix does not disturb the suffix's verdict. -/
theorem utf8Ok_append_of_true {x : List Nat} (h : utf8Ok x = true) (y : List Nat) :
    utf8Ok (x ++ y) = utf8Ok y :=
  utf8Ok_append_of_true_aux x.length x rfl h y

/-! ## Carrier-level composition -/

/-- The gate on an all-ASCII byte string. -/
theorem utf8OkB_ascii {bs : Bytes} (h : ∀ b ∈ bs.toList, b.toNat < 0x80) :
    utf8OkB bs = true := by
  unfold utf8OkB
  exact utf8Ok_ascii (fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact h b hb)

/-- ASCII bytes append without disturbing the suffix. -/
theorem utf8Ok_append_ascii {pre rest : List Nat} (h : ∀ x ∈ pre, x < 0x80) :
    utf8Ok (pre ++ rest) = utf8Ok rest := by
  induction pre with
  | nil => rfl
  | cons b t ih =>
      rw [List.cons_append, utf8Ok_cons_ascii (h b (by simp))]
      exact ih (fun x hx => h x (by simp [hx]))

/-- An ASCII prefix does not disturb the suffix. -/
theorem utf8OkB_append_ascii {pre : Bytes} (h : ∀ b ∈ pre.toList, b.toNat < 0x80)
    (rest : Bytes) : utf8OkB (pre ++ rest) = utf8OkB rest := by
  rw [utf8OkB, ByteString.toList_append, List.map_append]
  exact utf8Ok_append_ascii (fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact h b hb)

/-- The gate is preserved by a byte below `0x80`. -/
@[simp] theorem utf8OkB_cons_ascii {b : UInt8} {bs : Bytes} (h : b.toNat < 0x80) :
    utf8OkB (b +: bs) = utf8OkB bs := by
  simp [utf8OkB, utf8Ok_cons_ascii h]

/-- The gate's unfolding at a raw unit. -/
theorem utf8OkB_utf8_ok {b0 : UInt8} {bs : Bytes} {cp w : Nat}
    (hlead : ¬ b0.toNat < 0x80)
    (hu : rawUnit b0.toNat (bs.toList.map UInt8.toNat) = .ok cp w) :
    utf8OkB (b0 +: bs) = utf8Ok ((bs.toList.map UInt8.toNat).drop (w - 1)) := by
  simp [utf8OkB, utf8Ok_utf8 hlead hu]

/-- The list view of a literal. -/
theorem utf8OkB_literal (l : List UInt8) :
    utf8OkB (ByteString.literal l) = utf8Ok (l.map UInt8.toNat) := by
  simp [utf8OkB]

/-! ## ASCII membership and composition -/

/-- Every byte below `256` that the carrier holds below the index bound. -/
def AllAscii (bs : Bytes) : Prop :=
  ∀ k, k < bs.length → ∀ b, bs[k]? = some b → b.toNat < 0x80

theorem allAscii_of_mem {bs : Bytes} (h : AllAscii bs) {b : UInt8} (hb : b ∈ bs.toList) :
    b.toNat < 0x80 := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
  have hk' : k < bs.length := by simpa using hk
  have hlookup : bs[k]? = some b := by
    rw [← ByteString.toList_getElem?_eq_getElem?]
    rw [List.getElem?_eq_getElem hk, hget]
  exact h k hk' b hlookup

theorem utf8OkB_of_allAscii {bs : Bytes} (h : AllAscii bs) : utf8OkB bs = true :=
  utf8OkB_ascii (fun _ hb => allAscii_of_mem h hb)

theorem utf8OkB_append_of_allAscii {pre : Bytes} (h : AllAscii pre) (rest : Bytes) :
    utf8OkB (pre ++ rest) = utf8OkB rest :=
  utf8OkB_append_ascii (fun _ hb => allAscii_of_mem h hb) rest

theorem allAscii_empty : AllAscii (ByteString.empty : Bytes) := by
  intro k hk
  rw [ByteString.length_empty] at hk
  exact False.elim (absurd hk (by omega))

theorem allAscii_cons {b : UInt8} {bs : Bytes} (hb : b.toNat < 0x80) (h : AllAscii bs) :
    AllAscii (b +: bs) := by
  intro k hk x hx
  rw [ByteString.length_cons] at hk
  cases k with
  | zero =>
      rw [ByteString.getElem?_cons_zero] at hx
      injection hx with hxx
      subst hxx
      exact hb
  | succ k =>
      rw [ByteString.getElem?_cons_succ] at hx
      exact h k (by omega) x hx

theorem allAscii_append {a b : Bytes} (ha : AllAscii a) (hb : AllAscii b) :
    AllAscii (a ++ b) := by
  intro k hk x hx
  rw [ByteString.length_append] at hk
  rw [ByteString.getElem?_append] at hx
  split at hx
  · rename_i hlt
    exact ha k (by rw [ByteString.length_eq_size]; exact hlt) x hx
  · rename_i hlt
    exact hb (k - a.size) (by
      have := (ByteString.getElem?_eq_some_iff.mp hx).1
      rwa [ByteString.length_eq_size]) x hx

theorem allAscii_literal_of_all {l : List UInt8}
    (h : l.all (fun x => x.toNat < 0x80) = true) :
    AllAscii (ByteString.literal l) := by
  intro k hk b hb
  rw [ByteString.getElem?_literal] at hb
  obtain ⟨hkl, hbk⟩ := List.getElem?_eq_some_iff.mp hb
  subst hbk
  have hx := of_decide_eq_true (List.all_eq_true.mp h (l[k]'hkl) (List.getElem_mem hkl))
  simpa using hx

/-! ## Byte classification: every grammar byte is ASCII -/

theorem spaceB_lt {b : UInt8} (h : IsSpaceB b = true) : b.toNat < 0x80 := by
  have hcheck : (List.range 256).all (fun n =>
      decide (IsSpaceB (UInt8.ofNat n) = true → (UInt8.ofNat n).toNat < 0x80)) = true := by
    decide
  have h' := of_decide_eq_true
    (List.all_eq_true.mp hcheck b.toNat (List.mem_range.mpr (UInt8.toNat_lt_size b)))
  rw [UInt8.ofNat_toNat] at h'
  exact h' h

theorem digitB_lt {b : UInt8} (h : IsDigitB b = true) : b.toNat < 0x80 := by
  have hcheck : (List.range 256).all (fun n =>
      decide (IsDigitB (UInt8.ofNat n) = true → (UInt8.ofNat n).toNat < 0x80)) = true := by
    decide
  have h' := of_decide_eq_true
    (List.all_eq_true.mp hcheck b.toNat (List.mem_range.mpr (UInt8.toNat_lt_size b)))
  rw [UInt8.ofNat_toNat] at h'
  exact h' h

theorem numConstituent_lt {b : UInt8} (h : NumConstituent b = true) : b.toNat < 0x80 := by
  have hcheck : (List.range 256).all (fun n =>
      decide (NumConstituent (UInt8.ofNat n) = true → (UInt8.ofNat n).toNat < 0x80)) = true := by
    decide
  have h' := of_decide_eq_true
    (List.all_eq_true.mp hcheck b.toNat (List.mem_range.mpr (UInt8.toNat_lt_size b)))
  rw [UInt8.ofNat_toNat] at h'
  exact h' h

theorem escVal_lt {e : UInt8} {c : Nat} (h : EscVal e = some c) : e.toNat < 0x80 := by
  have hcheck : (List.range 256).all (fun n =>
      decide (EscVal (UInt8.ofNat n) = none ∨ (UInt8.ofNat n).toNat < 0x80)) = true := by
    decide
  have h' := of_decide_eq_true
    (List.all_eq_true.mp hcheck e.toNat (List.mem_range.mpr (UInt8.toNat_lt_size e)))
  rw [UInt8.ofNat_toNat] at h'
  rcases h' with hnone | hlt
  · rw [hnone] at h
    cases h
  · exact hlt

theorem hexVal_lt {b : UInt8} {x : Nat} (h : HexVal b = some x) : b.toNat < 0x80 := by
  have hcheck : (List.range 256).all (fun n =>
      decide (HexVal (UInt8.ofNat n) = none ∨ (UInt8.ofNat n).toNat < 0x80)) = true := by
    decide
  have h' := of_decide_eq_true
    (List.all_eq_true.mp hcheck b.toNat (List.mem_range.mpr (UInt8.toNat_lt_size b)))
  rw [UInt8.ofNat_toNat] at h'
  rcases h' with hnone | hlt
  · rw [hnone] at h
    cases h
  · exact hlt

theorem hex4_lt {a b c d : UInt8} {x : Nat} (h : Hex4 a b c d = some x) :
    a.toNat < 0x80 ∧ b.toNat < 0x80 ∧ c.toNat < 0x80 ∧ d.toNat < 0x80 := by
  unfold Hex4 at h
  cases ha : HexVal a with
  | none => simp [ha] at h
  | some xa =>
      cases hb : HexVal b with
      | none => simp [ha, hb] at h
      | some xb =>
          cases hc : HexVal c with
          | none => simp [ha, hb, hc] at h
          | some xc =>
              cases hd : HexVal d with
              | none => simp [ha, hb, hc, hd] at h
              | some xd => exact ⟨hexVal_lt ha, hexVal_lt hb, hexVal_lt hc, hexVal_lt hd⟩

/-! ## String characters -/

theorem utf8Char_length_lt {b : Bytes} {c : Nat} {rest : Bytes} (h : Utf8Char b c rest) :
    rest.length < b.length := by
  cases h <;> simp only [ByteString.length_eq_size, ByteString.size_cons] <;> omega

/-- An RFC 3629 character steps the whole-buffer scan. -/
theorem utf8OkB_utf8Char {b : Bytes} {c : Nat} {rest : Bytes} (h : Utf8Char b c rest) :
    ∀ tail : Bytes, utf8OkB (b ++ tail) = utf8OkB (rest ++ tail) := by
  cases h with
  | one hlt =>
      intro tail
      rw [ByteString.cons_append, utf8OkB_cons_ascii (UInt8.lt_iff_toNat_lt.mp hlt)]
  | @two b0 b1 _ h0 h0' h1 h1' =>
      intro tail
      have h0n : (0xC2 : Nat) ≤ b0.toNat := by simpa using UInt8.le_iff_toNat_le.mp h0
      have h0n' : b0.toNat ≤ 0xDF := by simpa using UInt8.le_iff_toNat_le.mp h0'
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have hu : rawUnit b0.toNat ((b1 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) 2 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_two ⟨h0n, h0n'⟩ ⟨h1n, h1n'⟩
      rw [ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := b0) (bs := b1 +: (rest ++ tail)) (w := 2) (by omega) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @three₀ b1 b2 _ h1 h1' h2 h2' =>
      intro tail
      have h1n : (0xA0 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have hu : rawUnit (0xE0 : UInt8).toNat ((b1 +: b2 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) 3 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_e0 ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := 0xE0) (bs := b1 +: b2 +: (rest ++ tail)) (w := 3) (by decide) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @three₁ b0 b1 b2 _ h0 h0' h1 h1' h2 h2' =>
      intro tail
      have h0n : (0xE1 : Nat) ≤ b0.toNat := by simpa using UInt8.le_iff_toNat_le.mp h0
      have h0n' : b0.toNat ≤ 0xEC := by simpa using UInt8.le_iff_toNat_le.mp h0'
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have hu : rawUnit b0.toNat ((b1 +: b2 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) 3 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_e1ec ⟨h0n, h0n'⟩ ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := b0) (bs := b1 +: b2 +: (rest ++ tail)) (w := 3) (by omega) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @three₂ b1 b2 _ h1 h1' h2 h2' =>
      intro tail
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0x9F := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have hu : rawUnit (0xED : UInt8).toNat ((b1 +: b2 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) 3 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_ed ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := 0xED) (bs := b1 +: b2 +: (rest ++ tail)) (w := 3) (by decide) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @three₃ b0 b1 b2 _ h0 h0' h1 h1' h2 h2' =>
      intro tail
      have h0n : (0xEE : Nat) ≤ b0.toNat := by simpa using UInt8.le_iff_toNat_le.mp h0
      have h0n' : b0.toNat ≤ 0xEF := by simpa using UInt8.le_iff_toNat_le.mp h0'
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have hu : rawUnit b0.toNat ((b1 +: b2 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) 3 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_eeef ⟨h0n, h0n'⟩ ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := b0) (bs := b1 +: b2 +: (rest ++ tail)) (w := 3) (by omega) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @four₀ b1 b2 b3 _ h1 h1' h2 h2' h3 h3' =>
      intro tail
      have h1n : (0x90 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have h3n : (0x80 : Nat) ≤ b3.toNat := by simpa using UInt8.le_iff_toNat_le.mp h3
      have h3n' : b3.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h3'
      have hu : rawUnit (0xF0 : UInt8).toNat ((b1 +: b2 +: b3 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) 4 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_f0 ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩ ⟨h3n, h3n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := 0xF0) (bs := b1 +: b2 +: b3 +: (rest ++ tail)) (w := 4) (by decide) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @four₁ b0 b1 b2 b3 _ h0 h0' h1 h1' h2 h2' h3 h3' =>
      intro tail
      have h0n : (0xF1 : Nat) ≤ b0.toNat := by simpa using UInt8.le_iff_toNat_le.mp h0
      have h0n' : b0.toNat ≤ 0xF3 := by simpa using UInt8.le_iff_toNat_le.mp h0'
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have h3n : (0x80 : Nat) ≤ b3.toNat := by simpa using UInt8.le_iff_toNat_le.mp h3
      have h3n' : b3.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h3'
      have hu : rawUnit b0.toNat ((b1 +: b2 +: b3 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) 4 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_f1f3 ⟨h0n, h0n'⟩ ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩ ⟨h3n, h3n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := b0) (bs := b1 +: b2 +: b3 +: (rest ++ tail)) (w := 4) (by omega) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
  | @four₂ b1 b2 b3 _ h1 h1' h2 h2' h3 h3' =>
      intro tail
      have h1n : (0x80 : Nat) ≤ b1.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
      have h1n' : b1.toNat ≤ 0x8F := by simpa using UInt8.le_iff_toNat_le.mp h1'
      have h2n : (0x80 : Nat) ≤ b2.toNat := by simpa using UInt8.le_iff_toNat_le.mp h2
      have h2n' : b2.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h2'
      have h3n : (0x80 : Nat) ≤ b3.toNat := by simpa using UInt8.le_iff_toNat_le.mp h3
      have h3n' : b3.toNat ≤ 0xBF := by simpa using UInt8.le_iff_toNat_le.mp h3'
      have hu : rawUnit (0xF4 : UInt8).toNat ((b1 +: b2 +: b3 +: (rest ++ tail)).toList.map UInt8.toNat) =
          .ok (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) 4 := by
        simp only [ByteString.toList_cons, List.map_cons]
        exact rawUnit_f4 ⟨h1n, h1n'⟩ ⟨h2n, h2n'⟩ ⟨h3n, h3n'⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        utf8OkB_utf8_ok (b0 := 0xF4) (bs := b1 +: b2 +: b3 +: (rest ++ tail)) (w := 4) (by decide) hu]
      simp [utf8OkB, ByteString.toList_cons, List.map_cons, List.drop_succ_cons]
theorem strChar_length_lt {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) : mid.length < b.length := by
  cases h with
  | unescaped hu _ _ _ _ => exact utf8Char_length_lt hu
  | short _ => simp only [ByteString.length_eq_size, ByteString.size_cons]; omega
  | escU _ _ _ => simp only [ByteString.length_eq_size, ByteString.size_cons]; omega
  | escPair _ _ _ _ _ _ => simp only [ByteString.length_eq_size, ByteString.size_cons]; omega
  | escLone _ _ _ => simp only [ByteString.length_eq_size, ByteString.size_cons]; omega

/-- A string character steps the whole-buffer scan. -/
theorem utf8OkB_strChar {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) :
    ∀ tail : Bytes, utf8OkB (b ++ tail) = utf8OkB (mid ++ tail) := by
  cases h with
  | unescaped hu _ _ _ _ => exact utf8OkB_utf8Char hu
  | short hv =>
      intro tail
      rw [ByteString.cons_append, ByteString.cons_append,
        utf8OkB_cons_ascii (by decide), utf8OkB_cons_ascii (escVal_lt hv)]
  | escU hx _ _ =>
      intro tail
      obtain ⟨h0, h1, h2, h3⟩ := hex4_lt hx
      simp only [ByteString.cons_append]
      rw [utf8OkB_cons_ascii (by decide), utf8OkB_cons_ascii (by decide),
        utf8OkB_cons_ascii h0, utf8OkB_cons_ascii h1,
        utf8OkB_cons_ascii h2, utf8OkB_cons_ascii h3]
  | escPair hx hy _ _ _ _ =>
      intro tail
      obtain ⟨h0, h1, h2, h3⟩ := hex4_lt hx
      obtain ⟨l0, l1, l2, l3⟩ := hex4_lt hy
      simp only [ByteString.cons_append]
      rw [utf8OkB_cons_ascii (by decide), utf8OkB_cons_ascii (by decide),
        utf8OkB_cons_ascii h0, utf8OkB_cons_ascii h1,
        utf8OkB_cons_ascii h2, utf8OkB_cons_ascii h3,
        utf8OkB_cons_ascii (by decide), utf8OkB_cons_ascii (by decide),
        utf8OkB_cons_ascii l0, utf8OkB_cons_ascii l1,
        utf8OkB_cons_ascii l2, utf8OkB_cons_ascii l3]
  | escLone _ hx _ =>
      intro tail
      obtain ⟨h0, h1, h2, h3⟩ := hex4_lt hx
      simp only [ByteString.cons_append]
      rw [utf8OkB_cons_ascii (by decide), utf8OkB_cons_ascii (by decide),
        utf8OkB_cons_ascii h0, utf8OkB_cons_ascii h1,
        utf8OkB_cons_ascii h2, utf8OkB_cons_ascii h3]

theorem strChars_length_lt {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : rest.length < b.length := by
  induction h with
  | nil => simp only [ByteString.length_eq_size, ByteString.size_cons]; omega
  | cons hc hr ih => exact Nat.lt_of_le_of_lt (Nat.le_of_lt ih) (strChar_length_lt hc)

/-- A string literal steps the whole-buffer scan. -/
theorem utf8OkB_strChars {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) :
    ∀ tail : Bytes, utf8OkB (b ++ tail) = utf8OkB (rest ++ tail) := by
  induction h with
  | nil =>
      intro tail
      rw [ByteString.cons_append, utf8OkB_cons_ascii (by decide)]
  | cons hc hr ih =>
      intro tail
      rw [utf8OkB_strChar hc tail]
      exact ih tail

theorem utf8OkB_stringAt {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) :
    i < j ∧ utf8OkB (bs.drop i) = utf8OkB (bs.drop j) := by
  obtain ⟨hq, rest, hsc, hdj⟩ := h
  have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hq).1
  have hcons : bs.drop i = 0x22 +: bs.drop (i + 1) := ByteString.drop_eq_getElem_cons hq
  have hstep : utf8OkB (bs.drop i) = utf8OkB (bs.drop (i + 1)) := by
    rw [hcons, utf8OkB_cons_ascii (by decide)]
  have hsc' : utf8OkB (bs.drop (i + 1)) = utf8OkB rest := by
    have := utf8OkB_strChars hsc (ByteString.empty : Bytes)
    simpa [ByteString.append_empty] using this
  have hdj' : utf8OkB (bs.drop j) = utf8OkB rest := by rw [hdj]
  have hlt : rest.length < (bs.drop (i + 1)).length := strChars_length_lt hsc
  have hjlen : (bs.drop j).length = rest.length := by rw [hdj]
  have hlen₁ : (bs.drop (i + 1)).length = bs.length - (i + 1) :=
    ByteString.length_drop bs (i + 1)
  have hlen₂ : (bs.drop j).length = bs.length - j := ByteString.length_drop bs j
  refine ⟨?_, hstep.trans (hsc'.trans hdj'.symm)⟩
  omega

/-! ## The number lexeme is ASCII -/

theorem digits_allAscii {bs : Bytes} (h : Digits bs) : AllAscii bs := by
  induction h with
  | one hb => exact allAscii_cons (digitB_lt hb) allAscii_empty
  | more hb _ ih => exact allAscii_cons (digitB_lt hb) ih

theorem digits0_allAscii {bs : Bytes} (h : Digits0 bs) : AllAscii bs := by
  induction h with
  | nil => exact allAscii_empty
  | more hb _ ih => exact allAscii_cons (digitB_lt hb) ih

theorem intPart_allAscii {bs : Bytes} (h : IntPart bs) : AllAscii bs := by
  induction h with
  | zero => exact allAscii_cons (by decide) allAscii_empty
  | lead h1 h2 hr =>
      refine allAscii_cons ?_ (digits0_allAscii hr)
      have h1' := UInt8.le_iff_toNat_le.mp h1
      have h2' := UInt8.le_iff_toNat_le.mp h2
      simp only [UInt8.toNat_ofNat] at h1' h2'
      omega

theorem expPart_allAscii {bs : Bytes} (h : ExpPart bs) : AllAscii bs := by
  induction h with
  | mk he hs hd =>
      refine allAscii_cons ?_ ?_
      · rcases he with rfl | rfl <;> decide
      · rcases hs with hs | hs | hs
        · rw [hs]
          simpa [ByteString.empty_append] using digits_allAscii hd
        · rw [hs]
          show AllAscii ((0x2B +: ByteString.empty) ++ _)
          rw [ByteString.cons_append, ByteString.empty_append]
          exact allAscii_cons (by decide) (digits_allAscii hd)
        · rw [hs]
          show AllAscii ((0x2D +: ByteString.empty) ++ _)
          rw [ByteString.cons_append, ByteString.empty_append]
          exact allAscii_cons (by decide) (digits_allAscii hd)

theorem numBody_allAscii {bs : Bytes} (h : NumBody bs) : AllAscii bs := by
  induction h with
  | plain hi => exact intPart_allAscii hi
  | frac hi hf =>
      exact allAscii_append (intPart_allAscii hi)
        (allAscii_cons (by decide) (digits_allAscii hf))
  | exp hi he => exact allAscii_append (intPart_allAscii hi) (expPart_allAscii he)
  | fracExp hi hf he =>
      exact allAscii_append
        (allAscii_append (intPart_allAscii hi)
          (allAscii_cons (by decide) (digits_allAscii hf)))
        (expPart_allAscii he)

theorem rfcNumber_allAscii {bs : Bytes} (h : RfcNumber bs) : AllAscii bs := by
  induction h with
  | pos hb => exact numBody_allAscii hb
  | neg hb => exact allAscii_cons (by decide) (numBody_allAscii hb)

theorem allAscii_drop_take_space {bs : Bytes} {i j : Nat} (h : SpaceAt bs i j) :
    AllAscii ((bs.drop i).take (j - i)) := by
  obtain ⟨hij, hall⟩ := h
  intro k hk b hb
  have hklt : k < j - i := by
    have hk' := hk
    rw [ByteString.length_take, ByteString.length_drop] at hk'
    exact Nat.lt_of_lt_of_le hk' (Nat.min_le_left _ _)
  have hlookup : (bs.drop i)[k]? = some b := by
    have htake : ((bs.drop i).take (j - i))[k]? = (bs.drop i)[k]? := by
      rw [ByteString.getElem?_take]
      exact ite_eq_left hklt
    rw [← htake]
    exact hb
  have habs : bs[i + k]? = some b := by
    rw [← ByteString.getElem?_drop]
    exact hlookup
  exact spaceB_lt (hall (i + k) b (by omega) (by omega) habs)

theorem utf8OkB_drop_space {bs : Bytes} {i j : Nat} (h : SpaceAt bs i j) :
    utf8OkB (bs.drop i) = utf8OkB (bs.drop j) := by
  obtain ⟨hij, hall⟩ := h
  have hdrop : (bs.drop i).drop (j - i) = bs.drop j := by
    rw [ByteString.drop_drop]
    congr 1
    omega
  have hsplit : bs.drop i = (bs.drop i).take (j - i) ++ bs.drop j := by
    calc bs.drop i
        = (bs.drop i).take (j - i) ++ (bs.drop i).drop (j - i) :=
          (ByteString.take_append_drop (bs.drop i) (j - i)).symm
      _ = (bs.drop i).take (j - i) ++ bs.drop j := by rw [hdrop]
  rw [hsplit]
  exact utf8OkB_append_of_allAscii (allAscii_drop_take_space ⟨hij, hall⟩) _

/-! ## Segment composition -/

/-- A byte range whose endpoints satisfy the scan equality. -/
def SegmentOK (bs : Bytes) (i j : Nat) : Prop :=
  i ≤ j ∧ utf8OkB (bs.drop i) = utf8OkB (bs.drop j)

theorem segmentOK_refl (bs : Bytes) (i : Nat) : SegmentOK bs i i :=
  ⟨Nat.le_refl _, rfl⟩

theorem segmentOK_trans {bs : Bytes} {i j k : Nat}
    (h1 : SegmentOK bs i j) (h2 : SegmentOK bs j k) : SegmentOK bs i k :=
  ⟨Nat.le_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem segmentOK_space {bs : Bytes} {i j : Nat} (h : SpaceAt bs i j) : SegmentOK bs i j :=
  ⟨h.1, utf8OkB_drop_space h⟩

theorem utf8OkB_drop_cons_ascii {bs : Bytes} {i : Nat} {a : UInt8}
    (h : bs[i]? = some a) (ha : a.toNat < 0x80) :
    utf8OkB (bs.drop i) = utf8OkB (bs.drop (i + 1)) := by
  rw [ByteString.drop_eq_getElem_cons h]
  exact utf8OkB_cons_ascii ha

theorem segmentOK_byte {bs : Bytes} {i : Nat} {a : UInt8}
    (h : bs[i]? = some a) (ha : a.toNat < 0x80) : SegmentOK bs i (i + 1) :=
  ⟨by omega, utf8OkB_drop_cons_ascii h ha⟩

theorem literal_append_drop {bs : Bytes} {i : Nat} {l : List UInt8}
    (h : HasPrefix bs i (ByteString.literal l)) (hne : 0 < l.length) :
    bs.drop i = ByteString.literal l ++ bs.drop (i + l.length) := by
  have hle : i + l.length ≤ bs.length := by
    have := hasPrefix_le h (by simpa using hne)
    simpa using this
  have hsplit : bs.drop i = (bs.drop i).take l.length ++ (bs.drop i).drop l.length :=
    (ByteString.take_append_drop (bs.drop i) l.length).symm
  have htake : (bs.drop i).take l.length = ByteString.literal l := by
    have := h
    unfold HasPrefix at this
    simpa [ByteString.length_eq_size, ByteString.size_literal] using this
  have hdrop : (bs.drop i).drop l.length = bs.drop (i + l.length) :=
    ByteString.drop_drop bs (i := l.length) (j := i)
  rw [hsplit, htake, hdrop]

theorem segmentOK_literal {bs : Bytes} {i : Nat} {l : List UInt8}
    (hne : 0 < l.length) (h : HasPrefix bs i (ByteString.literal l))
    (ha : l.all (fun x => x.toNat < 0x80) = true) :
    SegmentOK bs i (i + l.length) := by
  refine ⟨by omega, ?_⟩
  rw [literal_append_drop h hne]
  exact utf8OkB_append_of_allAscii (allAscii_literal_of_all ha) _

theorem segmentOK_number {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    SegmentOK bs i j := by
  obtain ⟨hij, hrfc⟩ := h
  refine ⟨hij, ?_⟩
  have hpre : AllAscii ((bs.drop i).take (j - i)) := rfcNumber_allAscii hrfc
  have hsplit : bs.drop i =
      (bs.drop i).take (j - i) ++ (bs.drop i).drop (j - i) :=
    (ByteString.take_append_drop (bs.drop i) (j - i)).symm
  have hdrop : (bs.drop i).drop (j - i) = bs.drop j := by
    rw [ByteString.drop_drop]
    congr 1
    omega
  calc utf8OkB (bs.drop i)
      = utf8OkB ((bs.drop i).take (j - i) ++ (bs.drop i).drop (j - i)) :=
        congrArg utf8OkB hsplit
    _ = utf8OkB ((bs.drop i).drop (j - i)) := utf8OkB_append_of_allAscii hpre _
    _ = utf8OkB (bs.drop j) := by rw [hdrop]

theorem hasPrefix_start_lt {bs : Bytes} {i : Nat} {p : Bytes} (h : HasPrefix bs i p)
    (hne : 0 < p.length) : i < bs.length := by
  have := hasPrefix_le h hne
  omega

theorem stringAt_start_lt {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i < bs.length :=
  (ByteString.getElem?_eq_some_iff.mp h.1).1

theorem numberAt_start_lt {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) : i < bs.length := by
  obtain ⟨hij, hrfc⟩ := h
  by_cases hlt : i < bs.length
  · exact hlt
  · have hi : bs.length ≤ i := Nat.le_of_not_lt hlt
    have hpos := rfcNumber_nonempty hrfc
    have hlen := ByteString.length_take (bs.drop i) (j - i)
    rw [ByteString.length_drop] at hlen
    rw [Nat.sub_eq_zero_of_le hi] at hlen
    rw [Nat.min_eq_right (Nat.zero_le _)] at hlen
    omega

theorem valueAt_start_lt {m : Strictness} {bs : Bytes} {i : Nat} {v : JSON.Value} {j : Nat}
    (h : ValueAt m bs i v j) : i < bs.length := by
  cases h with
  | null hp => exact hasPrefix_start_lt hp (by decide)
  | true hp => exact hasPrefix_start_lt hp (by decide)
  | false hp => exact hasPrefix_start_lt hp (by decide)
  | number hn => exact numberAt_start_lt hn
  | string hs => exact stringAt_start_lt hs
  | array hl _ _ => exact (ByteString.getElem?_eq_some_iff.mp hl).1
  | object hl _ _ => exact (ByteString.getElem?_eq_some_iff.mp hl).1

theorem member_start_lt {m : Strictness} {bs : Bytes} {i : Nat}
    {mem : List Nat × JSON.Value} {j : Nat} (h : Member m bs i mem j) : i < bs.length := by
  cases h with
  | @mk _ _ _ _ _ _ _ hk _ _ _ _ => exact stringAt_start_lt hk

/-! ## Grammar spans

The six mutually defined span relations are proved together, fuelled by a
`Nat` argument; each theorem's hypothesis is a bound on the span's measure
`(bs.length - i) * 8 + kind`.  The equal-span descents run `ArrBody → Elems →
ValueAt` and `ObjBody → Members → Member → ValueAt`, each lowering `kind`; every
other constructor consumes bytes, so its span strictly decreases.  Carrying the
bound as a function argument keeps the recursion on data rather than on an
erased proof. -/

mutual
theorem valueAt_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {v : JSON.Value} {j : Nat} (h : ValueAt m bs i v j) :
    (bs.length - i) * 8 < fuel → SegmentOK bs i j := by
  cases h with
  | null hp =>
      intro _
      simpa using segmentOK_literal (l := [0x6E, 0x75, 0x6C, 0x6C]) (by decide) hp (by decide)
  | true hp =>
      intro _
      simpa using segmentOK_literal (l := [0x74, 0x72, 0x75, 0x65]) (by decide) hp (by decide)
  | false hp =>
      intro _
      simpa using segmentOK_literal (l := [0x66, 0x61, 0x6C, 0x73, 0x65])
        (by decide) hp (by decide)
  | number hn => intro _; exact segmentOK_number hn
  | string hs =>
      intro _
      obtain ⟨hij, heq⟩ := utf8OkB_stringAt hs
      exact ⟨Nat.le_of_lt hij, heq⟩
  | @array _ k vs hl hb hr =>
      intro hm
      have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hl).1
      have hs1 : i + 1 ≤ skipFrom bs (i + 1) := skipFrom_ge bs (i + 1)
      have hs2 : skipFrom bs (i + 1) ≤ bs.length :=
        skipFrom_le_length bs (i + 1) (by omega)
      have harr : SegmentOK bs (skipFrom bs (i + 1)) k :=
        arrBody_seg ((bs.length - skipFrom bs (i + 1)) * 8 + 3) hb (by omega)
      exact segmentOK_trans
        (segmentOK_trans
          (segmentOK_trans (segmentOK_byte hl (by decide))
            (segmentOK_space (skipFrom_space bs (i + 1)))) harr)
        (segmentOK_byte hr (by decide))
  | @object _ k vs hl hb hr =>
      intro hm
      have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hl).1
      have hs1 : i + 1 ≤ skipFrom bs (i + 1) := skipFrom_ge bs (i + 1)
      have hs2 : skipFrom bs (i + 1) ≤ bs.length :=
        skipFrom_le_length bs (i + 1) (by omega)
      have hobj : SegmentOK bs (skipFrom bs (i + 1)) k :=
        objBody_seg ((bs.length - skipFrom bs (i + 1)) * 8 + 4) hb (by omega)
      exact segmentOK_trans
        (segmentOK_trans
          (segmentOK_trans (segmentOK_byte hl (by decide))
            (segmentOK_space (skipFrom_space bs (i + 1)))) hobj)
        (segmentOK_byte hr (by decide))
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)

theorem arrBody_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {vs : List JSON.Value} {k : Nat} (h : ArrBody m bs i vs k) :
    (bs.length - i) * 8 + 2 < fuel → SegmentOK bs i k := by
  cases h with
  | empty _ => intro _; exact segmentOK_refl bs i
  | @elems _ _ vs he hc =>
      intro hm
      exact elems_seg ((bs.length - i) * 8 + 2) he (by omega)
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)

theorem elems_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {vs : List JSON.Value} {k : Nat} (h : Elems m bs i vs k) :
    (bs.length - i) * 8 + 1 < fuel → SegmentOK bs i k := by
  cases h with
  | last hv hw =>
      intro hm
      exact segmentOK_trans
        (valueAt_seg ((bs.length - i) * 8 + 1) hv (by omega))
        (segmentOK_space hw)
  | @cons _ j1 j2 j3 _ _ _ hv hw1 hc hw2 hr =>
      intro hm
      have hi : i < bs.length := valueAt_start_lt hv
      have hval := valueAt_seg ((bs.length - i) * 8 + 1) hv (by omega)
      have hj1 : i ≤ j1 := hval.1
      have hj12 : j1 ≤ j2 := hw1.1
      have hj23 : j2 + 1 ≤ j3 := hw2.1
      have htail : SegmentOK bs j3 k :=
        elems_seg ((bs.length - j3) * 8 + 2) hr (by omega)
      exact segmentOK_trans
        (segmentOK_trans
          (segmentOK_trans
            (segmentOK_trans hval (segmentOK_space hw1))
            (segmentOK_byte hc (by decide)))
          (segmentOK_space hw2))
        htail
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)

theorem member_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {mem : List Nat × JSON.Value} {j : Nat} (h : Member m bs i mem j) :
    (bs.length - i) * 8 + 1 < fuel → SegmentOK bs i j := by
  cases h with
  | @mk _ j1 j2 j3 _ _ _ hk hw1 hc hw2 hv =>
      intro hm
      have hi : i < bs.length := stringAt_start_lt hk
      have hstr := utf8OkB_stringAt hk
      have hj1 : i ≤ j1 := Nat.le_of_lt hstr.1
      have hj12 : j1 ≤ j2 := hw1.1
      have hj23 : j2 + 1 ≤ j3 := hw2.1
      have hval : SegmentOK bs j3 j :=
        valueAt_seg ((bs.length - j3) * 8 + 1) hv (by omega)
      exact segmentOK_trans
        (segmentOK_trans
          (segmentOK_trans
            (segmentOK_trans ⟨hj1, hstr.2⟩ (segmentOK_space hw1))
            (segmentOK_byte hc (by decide)))
          (segmentOK_space hw2))
        hval
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)

theorem members_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {lm : List (List Nat × JSON.Value)} {k : Nat} (h : Members m bs i lm k) :
    (bs.length - i) * 8 + 2 < fuel → SegmentOK bs i k := by
  cases h with
  | last hm' hw =>
      intro hm
      exact segmentOK_trans
        (member_seg ((bs.length - i) * 8 + 2) hm' (by omega))
        (segmentOK_space hw)
  | @cons _ j1 j2 j3 _ _ _ hm' hw1 hc hw2 hr =>
      intro hm
      have hi : i < bs.length := member_start_lt hm'
      have hmem := member_seg ((bs.length - i) * 8 + 2) hm' (by omega)
      have hj1 : i ≤ j1 := hmem.1
      have hj12 : j1 ≤ j2 := hw1.1
      have hj23 : j2 + 1 ≤ j3 := hw2.1
      have htail : SegmentOK bs j3 k :=
        members_seg ((bs.length - j3) * 8 + 3) hr (by omega)
      exact segmentOK_trans
        (segmentOK_trans
          (segmentOK_trans
            (segmentOK_trans hmem (segmentOK_space hw1))
            (segmentOK_byte hc (by decide)))
          (segmentOK_space hw2))
        htail
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)

theorem objBody_seg (fuel : Nat) {m : Strictness} {bs : Bytes} {i : Nat}
    {lm : List (List Nat × JSON.Value)} {k : Nat} (h : ObjBody m bs i lm k) :
    (bs.length - i) * 8 + 3 < fuel → SegmentOK bs i k := by
  cases h with
  | empty _ => intro _; exact segmentOK_refl bs i
  | @members _ _ ms hm' hc =>
      intro hm
      exact members_seg ((bs.length - i) * 8 + 3) hm' (by omega)
termination_by fuel
decreasing_by all_goals (simp_wf; simp only [ByteString.length_eq_size] at *; omega)
end

/-! ## The whole document -/

/-- The leading whitespace run is ASCII. -/
theorem allAscii_take_of_space {bs : Bytes} {i : Nat} (h : SpaceAt bs 0 i) :
    AllAscii (bs.take i) := by
  obtain ⟨hi0, hall⟩ := h
  intro k hk b hb
  have hk' : k < i := by
    have := hk
    rw [ByteString.length_take] at this
    exact Nat.lt_of_lt_of_le this (Nat.min_le_left _ _)
  have htake : (bs.take i)[k]? = bs[k]? := by
    rw [ByteString.getElem?_take]
    exact ite_eq_left hk'
  exact spaceB_lt (hall k b (by omega) hk' (by rw [← htake]; exact hb))

/-- A trailing whitespace run is ASCII. -/
theorem allAscii_drop_of_space {bs : Bytes} {i : Nat} (h : SpaceAt bs i (bs.length)) :
    AllAscii (bs.drop i) := by
  obtain ⟨-, hall⟩ := h
  intro k hk b hb
  have hlookup : bs[i + k]? = some b := by
    rw [← ByteString.getElem?_drop]
    exact hb
  have hpos : i + k < bs.length := by
    have := hk
    rw [ByteString.length_drop] at this
    omega
  exact spaceB_lt (hall (i + k) b (by omega) hpos hlookup)

/-- The reference's whole-document relation has a valid UTF-8 byte view: every
byte it reads is ASCII or a complete RFC 3629 character in a string body. -/
theorem utf8OkB_of_textAt {m : Strictness} {bs : Bytes} {v : JSON.Value}
    (h : TextAt m bs v) : utf8OkB bs = true := by
  obtain ⟨i, j, hskip, hval, hskip2⟩ := h
  have hi_le : i ≤ bs.length := by
    rw [← hskip]
    exact skipFrom_le_length bs 0 (by omega)
  have hj_le : j ≤ bs.length := by
    rw [← hskip2]
    exact skipFrom_ge bs j
  have hspace₁ : SpaceAt bs 0 i := by rw [← hskip]; exact skipFrom_space bs 0
  have hspace₂ : SpaceAt bs j bs.length := by rw [← hskip2]; exact skipFrom_space bs j
  have hlead : utf8OkB (bs.take i) = true :=
    utf8OkB_of_allAscii (allAscii_take_of_space hspace₁)
  have hseg := valueAt_seg ((bs.length - i) * 8 + 1) hval (by omega)
  have hsplit₁ : bs = bs.take i ++ bs.drop i := (ByteString.take_append_drop bs i).symm
  have hstep₁ : utf8OkB bs = utf8OkB (bs.drop i) := by
    calc utf8OkB bs = utf8OkB (bs.take i ++ bs.drop i) := congrArg utf8OkB hsplit₁
      _ = utf8OkB (bs.drop i) := utf8OkB_append_of_allAscii (allAscii_take_of_space hspace₁) _
  have htail : utf8OkB (bs.drop j) = true :=
    utf8OkB_of_allAscii (allAscii_drop_of_space hspace₂)
  rw [hstep₁, hseg.2, htail]

/-- The accepted language has a valid UTF-8 byte view. -/
theorem utf8OkB_of_validDocument {bs : Bytes} {v : JSON.Value}
    (h : ValidDocument bs v) : utf8OkB bs = true :=
  utf8OkB_of_textAt h.1

/-- **The refusal bridge.**  If the staging gate rejects the input's UTF-8 then
the reference parser refuses it.  The refusal may be lexical or a limit
outcome; the reference's own outcome priority decides which. -/
theorem utf8OkB_false_refuses {bs : Bytes} (h : utf8OkB bs = false) :
    ∃ err : ParseError, parseBytes Limits.default bs = .error err := by
  cases hr : parseBytes Limits.default bs with
  | ok t =>
      obtain ⟨-, v, hvalid, -⟩ := (parseBytes_sound Limits.default bs).1 t hr
      have ht : utf8OkB bs = true := utf8OkB_of_validDocument hvalid
      rw [h] at ht
      cases ht
  | error err => exact ⟨err, rfl⟩

#print axioms utf8Ok_append_of_true
#print axioms rawUnit_append_ok
#print axioms utf8OkB_utf8Char
#print axioms utf8OkB_strChars
#print axioms utf8OkB_stringAt
#print axioms rfcNumber_allAscii
#print axioms valueAt_seg
#print axioms utf8OkB_of_textAt
#print axioms utf8OkB_of_validDocument
#print axioms utf8OkB_false_refuses

end Zjson.ReleaseFast.Public
