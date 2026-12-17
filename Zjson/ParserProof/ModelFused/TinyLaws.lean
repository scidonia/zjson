/-
# Tiny builder laws

The tiny builder accepts only strict grammar texts.  This module proves the
recursive correspondence for its five mutually recursive scans and the three
leaves, then assembles `tiny_sound_of`.
-/
import Zjson.ParserProof.ModelFused.Tiny
import Zjson.JsonCodec.Laws
import Zjson.ParserProof.ModelFused.CoreContracts
import Zjson.ParserProof.ModelFused.BoundsLaws

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## Byte plumbing -/

/-- A lookup that found a byte: the drop splits it off. -/
private theorem getElem?_of_drop_cons {bs : Bytes} {i : Nat} {a : UInt8} {r : Bytes}
    (h : bs.drop i = a +: r) : bs[i]? = some a := by
  rw [← ByteString.head?_drop, h, ByteString.head?_cons]

/-- The list view of a drop, split at its first byte. -/
theorem toList_drop_tail {bs : Bytes} {i : Nat} {a : UInt8}
    (h : bs[i]? = some a) :
    (bs.drop (i + 1)).toList =
      (bs.drop i).toList.tail := by
  rw [ByteString.drop_eq_getElem_cons h, ByteString.toList_cons]
  rfl

/-- A drop's list beginning with a byte splits into that byte and the next drop. -/
theorem toList_drop_inv {bs : Bytes} {i : Nat} {a : UInt8} {rest : List UInt8}
    (h : (bs.drop i).toList = a :: rest) : rest = (bs.drop (i + 1)).toList := by
  have hget : bs[i]? = some a := by
    have h1 : (bs.drop i).toList[0]? = some a := by rw [h]; rfl
    rw [ByteString.toList_drop, List.getElem?_drop] at h1
    rwa [ByteString.toList_getElem?_eq_getElem?] at h1
  have hdrop : bs.drop i = a +: bs.drop (i + 1) :=
    ByteString.drop_eq_getElem_cons hget
  have hlist : (bs.drop i).toList = a :: (bs.drop (i + 1)).toList := by
    rw [hdrop, ByteString.toList_cons]
  rw [hlist] at h
  exact (List.cons.inj h).2.symm

/-- Taking one byte after a found lookup is the singleton literal. -/
theorem take_one_literal {bs : Bytes} {i : Nat} {a : UInt8}
    (h : bs[i]? = some a) : (bs.drop i).take 1 = literal [a] := by
  rw [ByteString.drop_eq_getElem_cons h]
  apply ByteString.eq_of_toList_eq
  simp [ByteString.toList_take, ByteString.toList_cons]

/-- Taking a successor after a found lookup splits off the byte. -/
theorem take_succ_drop {bs : Bytes} {i n : Nat} {a : UInt8}
    (h : bs[i]? = some a) :
    (bs.drop i).take (n + 1) = a +: (bs.drop (i + 1)).take n := by
  rw [ByteString.drop_eq_getElem_cons h]
  exact ByteString.take_succ_cons a (bs.drop (i + 1)) n

/-- A take of a dropped suffix splits at an intermediate index. -/
theorem take_drop_split (bs : Bytes) {i n m : Nat} (hin : i ≤ n) (hnm : n ≤ m) :
    (bs.drop i).take (m - i) =
      (bs.drop i).take (n - i) ++ (bs.drop n).take (m - n) := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_drop, ByteString.toList_append]
  have hsum : (n - i) + (m - n) = m - i := by omega
  rw [← hsum, List.take_add, List.drop_drop, Nat.add_sub_of_le hin]

/-- A drop of a take at the taken length is empty. -/
theorem drop_take_self (bs : Bytes) (n : Nat) : (bs.take n).drop n = empty := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_take, List.drop_take,
    Nat.sub_self, ByteString.toList_empty]
  rfl

/-- The empty literal is the empty byte string; `rfl` does not identify them. -/
theorem empty_eq_literal_nil : (empty : Bytes) = literal ([] : List UInt8) := by
  apply ByteString.eq_of_toList_eq
  simp

/-! ## UTF-8 characters -/

theorem utf8Char_length_lt {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : rest.length < b.length := by
  cases h <;> simp only [ByteString.length_cons] <;> omega

theorem utf8Char_length_le {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : rest.length ≤ b.length :=
  Nat.le_of_lt (utf8Char_length_lt h)

theorem utf8Char_scalar {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : IsScalar c := by
  unfold IsScalar
  cases h <;>
    simp_all only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] <;>
    constructor <;> omega

theorem utf8Char_charAllowed {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) (hnc : IsNoncharacter c = false) : CharAllowed c :=
  ⟨utf8Char_scalar h, hnc⟩

/-! ## Step builders -/

theorem utf8Char_one_of {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) (hb : b < 0x80) :
    Utf8Char (bs.drop i) b.toNat (bs.drop (i + 1)) := by
  rw [ByteString.drop_eq_getElem_cons h]
  exact Utf8Char.one hb

theorem utf8Char_two_of {bs : Bytes} {i : Nat} {b0 b1 : UInt8}
    (h0 : bs[i]? = some b0) (h1 : bs[i + 1]? = some b1)
    (g0 : 0xC2 ≤ b0) (g0' : b0 ≤ 0xDF)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) (bs.drop (i + 2)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1]
  exact Utf8Char.two g0 g0' g1 g1'

theorem utf8Char_three₀_of {bs : Bytes} {i : Nat} {b1 b2 : UInt8}
    (h0 : bs[i]? = some 0xE0) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2)
    (g1 : 0xA0 ≤ b1) (g1' : b1 ≤ 0xBF)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) (bs.drop (i + 3)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2]
  exact Utf8Char.three₀ g1 g1' g2 g2'

theorem utf8Char_three₁_of {bs : Bytes} {i : Nat} {b0 b1 b2 : UInt8}
    (h0 : bs[i]? = some b0) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2)
    (g0 : 0xE1 ≤ b0) (g0' : b0 ≤ 0xEC)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0xBF)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
        (b2.toNat - 0x80)) (bs.drop (i + 3)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2]
  exact Utf8Char.three₁ g0 g0' g1 g1' g2 g2'

theorem utf8Char_three₂_of {bs : Bytes} {i : Nat} {b1 b2 : UInt8}
    (h0 : bs[i]? = some 0xED) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0x9F)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
      (bs.drop (i + 3)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2]
  exact Utf8Char.three₂ g1 g1' g2 g2'

theorem utf8Char_three₃_of {bs : Bytes} {i : Nat} {b0 b1 b2 : UInt8}
    (h0 : bs[i]? = some b0) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2)
    (g0 : 0xEE ≤ b0) (g0' : b0 ≤ 0xEF)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0xBF)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
        (b2.toNat - 0x80)) (bs.drop (i + 3)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2]
  exact Utf8Char.three₃ g0 g0' g1 g1' g2 g2'

theorem utf8Char_four₀_of {bs : Bytes} {i : Nat} {b1 b2 b3 : UInt8}
    (h0 : bs[i]? = some 0xF0) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2) (h3 : bs[i + 3]? = some b3)
    (g1 : 0x90 ≤ b1) (g1' : b1 ≤ 0xBF)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF)
    (g3 : 0x80 ≤ b3) (g3' : b3 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
        (b3.toNat - 0x80)) (bs.drop (i + 4)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2,
    ByteString.drop_eq_getElem_cons h3]
  exact Utf8Char.four₀ g1 g1' g2 g2' g3 g3'

theorem utf8Char_four₁_of {bs : Bytes} {i : Nat} {b0 b1 b2 b3 : UInt8}
    (h0 : bs[i]? = some b0) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2) (h3 : bs[i + 3]? = some b3)
    (g0 : 0xF1 ≤ b0) (g0' : b0 ≤ 0xF3)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0xBF)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF)
    (g3 : 0x80 ≤ b3) (g3' : b3 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
        (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) (bs.drop (i + 4)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2,
    ByteString.drop_eq_getElem_cons h3]
  exact Utf8Char.four₁ g0 g0' g1 g1' g2 g2' g3 g3'

theorem utf8Char_four₂_of {bs : Bytes} {i : Nat} {b1 b2 b3 : UInt8}
    (h0 : bs[i]? = some 0xF4) (h1 : bs[i + 1]? = some b1)
    (h2 : bs[i + 2]? = some b2) (h3 : bs[i + 3]? = some b3)
    (g1 : 0x80 ≤ b1) (g1' : b1 ≤ 0x8F)
    (g2 : 0x80 ≤ b2) (g2' : b2 ≤ 0xBF)
    (g3 : 0x80 ≤ b3) (g3' : b3 ≤ 0xBF) :
    Utf8Char (bs.drop i)
      (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
        (b3.toNat - 0x80)) (bs.drop (i + 4)) := by
  rw [ByteString.drop_eq_getElem_cons h0,
    ByteString.drop_eq_getElem_cons h1,
    ByteString.drop_eq_getElem_cons h2,
    ByteString.drop_eq_getElem_cons h3]
  exact Utf8Char.four₂ g1 g1' g2 g2' g3 g3'

/-! ## The step relation -/

/-- A successful strict step is one strict character, moves by its width, and
has a width between one and four. -/
theorem utf8Step_char {bs : Bytes} {i stop c k : Nat}
    (h : utf8Step bs i stop = some (c, k)) :
    Utf8Char (bs.drop i) c ((bs.drop i).drop k) ∧ i + k ≤ stop ∧ 1 ≤ k ∧ k ≤ 4 := by
  unfold utf8Step at h
  have hi : i < stop := by
    by_cases hni : i < stop
    · exact hni
    · exfalso
      rw [dite_eq_right hni] at h
      simp at h
  rw [dite_eq_left hi] at h
  cases hb0 : bs[i]? with
  | none => simp [hb0] at h
  | some b0 =>
      simp only [hb0] at h
      by_cases hlt : b0 < 0x80
      · rw [if_pos hlt] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hc, hk⟩ := h
        subst hc
        subst hk
        rw [ByteString.drop_drop]
        exact ⟨utf8Char_one_of hb0 hlt, by omega, by omega, by omega⟩
      · rw [if_neg hlt] at h
        by_cases hc2 : (0xC2 ≤ b0 ∧ b0 ≤ 0xDF)
        · rw [if_pos hc2] at h
          cases hb1 : bs[i + 1]? with
          | none => simp [hb1] at h
          | some b1 =>
              simp only [hb1] at h
              by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ i + 2 ≤ stop)
              · rw [if_pos g] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨hc, hk⟩ := h
                subst hc
                subst hk
                rw [ByteString.drop_drop]
                exact ⟨utf8Char_two_of hb0 hb1 hc2.1 hc2.2 g.1 g.2.1,
                  g.2.2, by omega, by omega⟩
              · rw [if_neg g] at h
                simp at h
        · rw [if_neg hc2] at h
          by_cases he0 : b0 = 0xE0
          · subst he0
            rw [if_pos rfl] at h
            cases hb1 : bs[i + 1]? with
            | none => simp [hb1] at h
            | some b1 =>
                simp only [hb1] at h
                cases hb2 : bs[i + 2]? with
                | none => simp [hb1, hb2] at h
                | some b2 =>
                    simp only [hb2] at h
                    by_cases g : (0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧
                        b2 ≤ 0xBF ∧ i + 3 ≤ stop)
                    · rw [if_pos g] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨hc, hk⟩ := h
                      subst hc
                      subst hk
                      rw [ByteString.drop_drop]
                      exact ⟨utf8Char_three₀_of hb0 hb1 hb2 g.1 g.2.1 g.2.2.1 g.2.2.2.1,
                        g.2.2.2.2, by omega, by omega⟩
                    · rw [if_neg g] at h
                      simp at h
          · rw [if_neg he0] at h
            by_cases he1 : (0xE1 ≤ b0 ∧ b0 ≤ 0xEC)
            · rw [if_pos he1] at h
              cases hb1 : bs[i + 1]? with
              | none => simp [hb1] at h
              | some b1 =>
                  simp only [hb1] at h
                  cases hb2 : bs[i + 2]? with
                  | none => simp [hb1, hb2] at h
                  | some b2 =>
                      simp only [hb2] at h
                      by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧
                          b2 ≤ 0xBF ∧ i + 3 ≤ stop)
                      · rw [if_pos g] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨hc, hk⟩ := h
                        subst hc
                        subst hk
                        rw [ByteString.drop_drop]
                        exact ⟨utf8Char_three₁_of hb0 hb1 hb2 he1.1 he1.2
                          g.1 g.2.1 g.2.2.1 g.2.2.2.1, g.2.2.2.2, by omega, by omega⟩
                      · rw [if_neg g] at h
                        simp at h
            · rw [if_neg he1] at h
              by_cases he2 : b0 = 0xED
              · subst he2
                rw [if_pos rfl] at h
                cases hb1 : bs[i + 1]? with
                | none => simp [hb1] at h
                | some b1 =>
                    simp only [hb1] at h
                    cases hb2 : bs[i + 2]? with
                    | none => simp [hb1, hb2] at h
                    | some b2 =>
                        simp only [hb2] at h
                        by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧
                            b2 ≤ 0xBF ∧ i + 3 ≤ stop)
                        · rw [if_pos g] at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨hc, hk⟩ := h
                          subst hc
                          subst hk
                          rw [ByteString.drop_drop]
                          exact ⟨utf8Char_three₂_of hb0 hb1 hb2 g.1 g.2.1
                            g.2.2.1 g.2.2.2.1, g.2.2.2.2, by omega, by omega⟩
                        · rw [if_neg g] at h
                          simp at h
              · rw [if_neg he2] at h
                by_cases he3 : (0xEE ≤ b0 ∧ b0 ≤ 0xEF)
                · rw [if_pos he3] at h
                  cases hb1 : bs[i + 1]? with
                  | none => simp [hb1] at h
                  | some b1 =>
                      simp only [hb1] at h
                      cases hb2 : bs[i + 2]? with
                      | none => simp [hb1, hb2] at h
                      | some b2 =>
                          simp only [hb2] at h
                          by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧
                              b2 ≤ 0xBF ∧ i + 3 ≤ stop)
                          · rw [if_pos g] at h
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨hc, hk⟩ := h
                            subst hc
                            subst hk
                            rw [ByteString.drop_drop]
                            exact ⟨utf8Char_three₃_of hb0 hb1 hb2 he3.1 he3.2
                              g.1 g.2.1 g.2.2.1 g.2.2.2.1, g.2.2.2.2, by omega, by omega⟩
                          · rw [if_neg g] at h
                            simp at h
                · rw [if_neg he3] at h
                  by_cases hf0 : b0 = 0xF0
                  · subst hf0
                    rw [if_pos rfl] at h
                    cases hb1 : bs[i + 1]? with
                    | none => simp [hb1] at h
                    | some b1 =>
                        simp only [hb1] at h
                        cases hb2 : bs[i + 2]? with
                        | none => simp [hb1, hb2] at h
                        | some b2 =>
                            simp only [hb2] at h
                            cases hb3 : bs[i + 3]? with
                            | none => simp [hb1, hb2, hb3] at h
                            | some b3 =>
                                simp only [hb3] at h
                                by_cases g : (0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧
                                    0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧
                                    b3 ≤ 0xBF ∧ i + 4 ≤ stop)
                                · rw [if_pos g] at h
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                  obtain ⟨hc, hk⟩ := h
                                  subst hc
                                  subst hk
                                  rw [ByteString.drop_drop]
                                  exact ⟨utf8Char_four₀_of hb0 hb1 hb2 hb3
                                    g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1
                                    g.2.2.2.2.2.1, g.2.2.2.2.2.2, by omega, by omega⟩
                                · rw [if_neg g] at h
                                  simp at h
                  · rw [if_neg hf0] at h
                    by_cases hf1 : (0xF1 ≤ b0 ∧ b0 ≤ 0xF3)
                    · rw [if_pos hf1] at h
                      cases hb1 : bs[i + 1]? with
                      | none => simp [hb1] at h
                      | some b1 =>
                          simp only [hb1] at h
                          cases hb2 : bs[i + 2]? with
                          | none => simp [hb1, hb2] at h
                          | some b2 =>
                              simp only [hb2] at h
                              cases hb3 : bs[i + 3]? with
                              | none => simp [hb1, hb2, hb3] at h
                              | some b3 =>
                                  simp only [hb3] at h
                                  by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧
                                      0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧
                                      b3 ≤ 0xBF ∧ i + 4 ≤ stop)
                                  · rw [if_pos g] at h
                                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                                    obtain ⟨hc, hk⟩ := h
                                    subst hc
                                    subst hk
                                    rw [ByteString.drop_drop]
                                    exact ⟨utf8Char_four₁_of hb0 hb1 hb2 hb3
                                      hf1.1 hf1.2 g.1 g.2.1 g.2.2.1 g.2.2.2.1
                                      g.2.2.2.2.1 g.2.2.2.2.2.1, g.2.2.2.2.2.2,
                                      by omega, by omega⟩
                                  · rw [if_neg g] at h
                                    simp at h
                    · rw [if_neg hf1] at h
                      by_cases hf2 : b0 = 0xF4
                      · subst hf2
                        rw [if_pos rfl] at h
                        cases hb1 : bs[i + 1]? with
                        | none => simp [hb1] at h
                        | some b1 =>
                            simp only [hb1] at h
                            cases hb2 : bs[i + 2]? with
                            | none => simp [hb1, hb2] at h
                            | some b2 =>
                                simp only [hb2] at h
                                cases hb3 : bs[i + 3]? with
                                | none => simp [hb1, hb2, hb3] at h
                                | some b3 =>
                                    simp only [hb3] at h
                                    by_cases g : (0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧
                                        0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧
                                        b3 ≤ 0xBF ∧ i + 4 ≤ stop)
                                    · rw [if_pos g] at h
                                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨hc, hk⟩ := h
                                      subst hc
                                      subst hk
                                      rw [ByteString.drop_drop]
                                      exact ⟨utf8Char_four₂_of hb0 hb1 hb2 hb3
                                        g.1 g.2.1 g.2.2.1 g.2.2.2.1
                                        g.2.2.2.2.1 g.2.2.2.2.2.1, g.2.2.2.2.2.2,
                                        by omega, by omega⟩
                                    · rw [if_neg g] at h
                                      simp at h
                      · rw [if_neg hf2] at h
                        simp at h

/-! ## Noncharacters below the noncharacter block -/

theorem isNoncharacter_false_of_lt {n : Nat} (h : n < 0xFDD0) :
    IsNoncharacter n = false := by
  unfold IsNoncharacter
  rw [show n % 0x10000 = n from Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬ (0xFDD0 ≤ n) := by omega
  have h2 : n ≠ 0xFFFE := by omega
  have h3 : n ≠ 0xFFFF := by omega
  simp [h1, h2, h3]

/-! ## Literals -/

/-- The prefix check is the grammar's `HasPrefix`. -/
theorem literalPrefixOk_hasPrefix (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (l : List UInt8),
      literalPrefixOk bs start e l = true → HasPrefix bs (start + e) (literal l) := by
  intro e l
  induction l generalizing e with
  | nil =>
      intro _
      unfold HasPrefix
      rfl
  | cons b t ih =>
      intro h
      unfold literalPrefixOk at h
      cases hlook : bs[start + e]? with
      | none => simp [hlook] at h
      | some c =>
        simp only [hlook] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hrec⟩ := h
        have hrec' := ih (e + 1) hrec
        unfold HasPrefix at hrec' ⊢
        rw [ByteString.drop_eq_getElem_cons hlook]
        rw [ByteString.literal_cons, ByteString.length_cons]
        rw [show start + e + 1 = start + (e + 1) by omega]
        rw [ByteString.take_succ_cons]
        rw [hrec']

/-- The literal helper's two outcomes. -/
theorem tinyLit_spec {bs : Bytes} {start : Nat} {text : List UInt8} {v0 v : Value}
    {next : Nat} (h : tinyLit bs start text v0 = some (v, next)) :
    v = v0 ∧ HasPrefix bs start (literal text) ∧ next = start + text.length := by
  unfold tinyLit at h
  by_cases hp : literalPrefixOk bs start 0 text = true
  · rw [if_pos hp] at h
    cases ha : bs[start + text.length]? with
    | none =>
        simp only [ha] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, literalPrefixOk_hasPrefix bs start 0 text hp, by omega⟩
    | some c =>
        simp only [ha] at h
        by_cases hr : isRunEnd c = true
        · rw [if_pos hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, literalPrefixOk_hasPrefix bs start 0 text hp, by omega⟩
        · rw [if_neg hr] at h
          simp at h
  · rw [if_neg hp] at h
    simp at h

/-- A successful literal is the grammar's literal at that start. -/
theorem tinyLiteral_sound {bs : Bytes} {start : Nat} {v : Value} {next : Nat}
    (h : tinyLiteral bs start = some (v, next)) :
    ValueAt .strict bs start v next := by
  unfold tinyLiteral at h
  cases hb : bs[start]? with
  | none => simp [hb] at h
  | some c =>
      simp only [hb] at h
      by_cases h74 : c = 0x74
      · subst h74
        simp only at h
        obtain ⟨hv, hp, hn⟩ := tinyLit_spec h
        rw [hv, hn]
        exact ValueAt.true hp
      · by_cases h66 : c = 0x66
        · subst h66
          simp only at h
          obtain ⟨hv, hp, hn⟩ := tinyLit_spec h
          rw [hv, hn]
          exact ValueAt.false hp
        · by_cases h6e : c = 0x6E
          · subst h6e
            simp only at h
            obtain ⟨hv, hp, hn⟩ := tinyLit_spec h
            rw [hv, hn]
            exact ValueAt.null hp
          · simp [hb, h74, h66, h6e] at h

/-! ## UTF-8 lead bytes and multibyte code points -/

theorem utf8Char_cp_ge_0x80_of_lead {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) {b0 : UInt8} (hb : b.head? = some b0) (hge : 0x80 ≤ b0) :
    0x80 ≤ c := by
  cases h <;>
    simp_all only [ByteString.head?_cons, Option.some.injEq,
      UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] <;>
    omega

/-! ## List splitting -/

theorem toList_drop_split (bs : Bytes) (i k : Nat) :
    ((bs.drop i).take k).toList ++ (bs.drop (i + k)).toList = (bs.drop i).toList := by
  have h := congrArg ByteArray.toList (ByteString.take_append_drop (bs.drop i) k)
  simpa [ByteString.toList_append, ByteString.drop_drop] using h

theorem take_length_of_le {bs : Bytes} {i k : Nat} (hk : k ≤ (bs.drop i).length) :
    ((bs.drop i).take k).length = k := by
  rw [ByteString.length_take, ByteString.length_drop]
  exact Nat.min_eq_left (by rwa [ByteString.length_drop] at hk)

theorem exists_two_of_length {l : List UInt8} (h : l.length = 2) :
    ∃ x y, l = [x, y] := by
  cases l with
  | nil => simp at h
  | cons x l1 =>
      cases l1 with
      | nil => simp at h
      | cons y l2 =>
          cases l2 with
          | nil => exact ⟨x, y, rfl⟩
          | cons z l3 => simp at h

theorem exists_three_of_length {l : List UInt8} (h : l.length = 3) :
    ∃ x y z, l = [x, y, z] := by
  cases l with
  | nil => simp at h
  | cons x l1 =>
      cases l1 with
      | nil => simp at h
      | cons y l2 =>
          cases l2 with
          | nil => simp at h
          | cons z l3 =>
              cases l3 with
              | nil => exact ⟨x, y, z, rfl⟩
              | cons w l4 => simp at h

theorem exists_four_of_length {l : List UInt8} (h : l.length = 4) :
    ∃ x y z w, l = [x, y, z, w] := by
  cases l with
  | nil => simp at h
  | cons x l1 =>
      cases l1 with
      | nil => simp at h
      | cons y l2 =>
          cases l2 with
          | nil => simp at h
          | cons z l3 =>
              cases l3 with
              | nil => simp at h
              | cons w l4 =>
                  cases l4 with
                  | nil => exact ⟨x, y, z, w, rfl⟩
                  | cons v l5 => simp at h

/-! ## The string body loop -/

theorem tinyStringGo_spec (bs : Bytes) :
    ∀ (rest : List UInt8) (i : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
      rest = (bs.drop i).toList →
      tinyStringGo bs i acc rest = some (cs, e) →
        i ≤ e ∧ e ≤ bs.length ∧
          ∃ (body : List Nat) (r : Bytes),
            StrChars .strict (bs.drop i) body r ∧
            cs = acc.reverse ++ body ∧ bs.drop e = r := by
  have main : ∀ n, ∀ (rest : List UInt8), rest.length = n →
      ∀ (i : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
        rest = (bs.drop i).toList →
        tinyStringGo bs i acc rest = some (cs, e) →
          i ≤ e ∧ e ≤ bs.length ∧
            ∃ (body : List Nat) (r : Bytes),
              StrChars .strict (bs.drop i) body r ∧
              cs = acc.reverse ++ body ∧ bs.drop e = r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
        intro rest hlen i acc cs e hrest hgo
        cases rest with
        | nil => simp [tinyStringGo] at hgo
        | cons b t =>
            have hrest' : (bs.drop i).toList = b :: t := hrest.symm
            have ht : t = (bs.drop (i + 1)).toList := toList_drop_inv hrest'
            have hb : bs[i]? = some b := by
              rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
              rfl
            have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hb).1
            have hlen_t : t.length < n := by
              rw [List.length_cons] at hlen
              omega
            simp only [tinyStringGo] at hgo
            by_cases hq : b = 0x22
            · rw [if_pos hq] at hgo
              simp only [Option.some.injEq, Prod.mk.injEq] at hgo
              obtain ⟨hc, he⟩ := hgo
              subst hc
              subst he
              refine ⟨by omega, by omega, [], bs.drop (i + 1), ?_, by simp, rfl⟩
              rw [ByteString.drop_eq_getElem_cons hb, hq]
              exact StrChars.nil
            · rw [if_neg hq] at hgo
              by_cases hbs : (b == 0x5C || decide (b < 0x20)) = true
              · rw [if_pos hbs] at hgo
                simp at hgo
              · rw [if_neg hbs] at hgo
                by_cases hlt : b < 0x80
                · rw [if_pos hlt] at hgo
                  obtain ⟨hie, hele, body, r, hstr, hcs, hdrop⟩ :=
                    ih t.length hlen_t t rfl (i + 1) (b.toNat :: acc) cs e ht hgo
                  have hbctrl : 0x20 ≤ b.toNat := by
                    have h1 : ¬ (b < 0x20) := by
                      intro hlt'
                      exact hbs (by simp [decide_eq_true hlt'])
                    have h2 : (0x20 : UInt8) ≤ b := by
                      rw [UInt8.le_iff_toNat_le]
                      exact Nat.not_lt.mp (by simpa [UInt8.lt_iff_toNat_lt] using h1)
                    simpa [UInt8.le_iff_toNat_le] using h2
                  have hneq22 : b.toNat ≠ 0x22 := by
                    intro hh
                    exact hq ((UInt8.toNat_inj).mp (by simpa using hh))
                  have hneq5c : b.toNat ≠ 0x5C := by
                    intro hh
                    have hb5c : b = 0x5C := (UInt8.toNat_inj).mp (by simpa using hh)
                    exact hbs (by simp [hb5c])
                  have hnc : IsNoncharacter b.toNat = false := by
                    apply isNoncharacter_false_of_lt
                    have : b.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
                    omega
                  have hm : ModeAllows .strict b.toNat := by
                    show CharAllowed b.toNat
                    refine ⟨?_, hnc⟩
                    unfold IsScalar
                    have : b.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
                    constructor <;> omega
                  refine ⟨by omega, hele, b.toNat :: body, r, ?_, ?_, hdrop⟩
                  · rw [ByteString.drop_eq_getElem_cons hb]
                    exact StrChars.cons
                      (StrChar.unescaped (Utf8Char.one hlt) hbctrl hneq22 hneq5c hm) hstr
                  · rw [hcs]
                    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                · rw [if_neg hlt] at hgo
                  cases hu : utf8Step bs i bs.length with
                  | none =>
                      rw [hu] at hgo
                      simp at hgo
                  | some p =>
                      obtain ⟨cp, k⟩ := p
                      simp only [hu] at hgo
                      by_cases hncT : IsNoncharacter cp = true
                      · rw [if_pos hncT] at hgo
                        simp at hgo
                      · rw [if_neg hncT] at hgo
                        have hnc : IsNoncharacter cp = false := by
                          cases hh : IsNoncharacter cp <;> simp_all
                        obtain ⟨hchar, hbound, hk1, hk4⟩ := utf8Step_char hu
                        have hlead : (0x80 : UInt8) ≤ b := by
                          rw [UInt8.le_iff_toNat_le]
                          exact Nat.not_lt.mp (by simpa [UInt8.lt_iff_toNat_lt] using hlt)
                        have hhead : (bs.drop i).head? = some b := by
                          rw [ByteString.head?_drop, hb]
                        have hkle : k ≤ (bs.drop i).length := by
                          rw [ByteString.length_drop]
                          omega
                        have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                        rcases hk with rfl | rfl | rfl | rfl
                        · simp at hgo
                        · obtain ⟨x, y, hxy⟩ := exists_two_of_length
                            (by rw [ByteString.toList_length]; exact take_length_of_le hkle)
                          have hdec : b :: t =
                              ((bs.drop i).take 2).toList ++ (bs.drop (i + 2)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxy] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht2
                          rw [ht2] at hgo
                          simp only at hgo
                          have hltm : (bs.drop (i + 2)).toList.length < n := by
                            have h1 : (bs.drop (i + 2)).toList.length = bs.length - (i + 2) := by
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 2)
                            have h2 : t.length = bs.length - (i + 1) := by
                              rw [ht]
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 1)
                            have hlen' : t.length + 1 = n := by
                              rw [List.length_cons] at hlen
                              exact hlen
                            omega
                          obtain ⟨hie, hele, body, r, hstr, hcs, hdrop⟩ :=
                            ih (bs.drop (i + 2)).toList.length hltm
                              (bs.drop (i + 2)).toList rfl (i + 2) (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop i) cp (bs.drop (i + 2)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          have hge : 0x80 ≤ cp :=
                            utf8Char_cp_ge_0x80_of_lead hchar' hhead hlead
                          have hm : ModeAllows .strict cp := by
                            show CharAllowed cp
                            exact ⟨utf8Char_scalar hchar', hnc⟩
                          refine ⟨by omega, hele, cp :: body, r, ?_, ?_, hdrop⟩
                          · exact StrChars.cons
                              (StrChar.unescaped hchar' (by omega) (by omega) (by omega) hm) hstr
                          · rw [hcs]
                            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                        · obtain ⟨x, y, z, hxyz⟩ := exists_three_of_length
                            (by rw [ByteString.toList_length]; exact take_length_of_le hkle)
                          have hdec : b :: t =
                              ((bs.drop i).take 3).toList ++ (bs.drop (i + 3)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyz] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht3
                          rw [ht3] at hgo
                          simp only at hgo
                          have hltm : (bs.drop (i + 3)).toList.length < n := by
                            have h1 : (bs.drop (i + 3)).toList.length = bs.length - (i + 3) := by
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 3)
                            have h2 : t.length = bs.length - (i + 1) := by
                              rw [ht]
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 1)
                            have hlen' : t.length + 1 = n := by
                              rw [List.length_cons] at hlen
                              exact hlen
                            omega
                          obtain ⟨hie, hele, body, r, hstr, hcs, hdrop⟩ :=
                            ih (bs.drop (i + 3)).toList.length hltm
                              (bs.drop (i + 3)).toList rfl (i + 3) (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop i) cp (bs.drop (i + 3)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          have hge : 0x80 ≤ cp :=
                            utf8Char_cp_ge_0x80_of_lead hchar' hhead hlead
                          have hm : ModeAllows .strict cp := by
                            show CharAllowed cp
                            exact ⟨utf8Char_scalar hchar', hnc⟩
                          refine ⟨by omega, hele, cp :: body, r, ?_, ?_, hdrop⟩
                          · exact StrChars.cons
                              (StrChar.unescaped hchar' (by omega) (by omega) (by omega) hm) hstr
                          · rw [hcs]
                            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                        · obtain ⟨x, y, z, w, hxyzw⟩ := exists_four_of_length
                            (by rw [ByteString.toList_length]; exact take_length_of_le hkle)
                          have hdec : b :: t =
                              ((bs.drop i).take 4).toList ++ (bs.drop (i + 4)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyzw] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht4
                          rw [ht4] at hgo
                          simp only at hgo
                          have hltm : (bs.drop (i + 4)).toList.length < n := by
                            have h1 : (bs.drop (i + 4)).toList.length = bs.length - (i + 4) := by
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 4)
                            have h2 : t.length = bs.length - (i + 1) := by
                              rw [ht]
                              simpa [ByteString.toList_length] using ByteString.length_drop bs (i + 1)
                            have hlen' : t.length + 1 = n := by
                              rw [List.length_cons] at hlen
                              exact hlen
                            omega
                          obtain ⟨hie, hele, body, r, hstr, hcs, hdrop⟩ :=
                            ih (bs.drop (i + 4)).toList.length hltm
                              (bs.drop (i + 4)).toList rfl (i + 4) (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop i) cp (bs.drop (i + 4)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          have hge : 0x80 ≤ cp :=
                            utf8Char_cp_ge_0x80_of_lead hchar' hhead hlead
                          have hm : ModeAllows .strict cp := by
                            show CharAllowed cp
                            exact ⟨utf8Char_scalar hchar', hnc⟩
                          refine ⟨by omega, hele, cp :: body, r, ?_, ?_, hdrop⟩
                          · exact StrChars.cons
                              (StrChar.unescaped hchar' (by omega) (by omega) (by omega) hm) hstr
                          · rw [hcs]
                            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  intro rest i acc cs e
  exact main rest.length rest rfl i acc cs e

/-! ## Number scans -/

/-- The zero-or-more digit run, at the list level. -/
inductive Digits0L : List UInt8 → Prop where
  | nil : Digits0L []
  | cons {b : UInt8} {t : List UInt8} (hb : IsDigitB b = true) (hr : Digits0L t) :
      Digits0L (b :: t)

theorem digits_of_digits0L : ∀ (l : List UInt8), Digits0L l → l ≠ [] → Digits (literal l)
  | [], _, hne => absurd rfl hne
  | [b], h, _ => by
      cases h with
      | cons hb _ =>
          rw [ByteString.literal_cons]
          simpa [empty_eq_literal_nil] using Digits.one hb
  | b :: c :: u, h, _ => by
      cases h with
      | cons hb hr =>
          rw [ByteString.literal_cons]
          exact Digits.more hb (digits_of_digits0L (c :: u) hr (by simp))

theorem scanMantGo_digits (bs : Bytes) :
    ∀ (i : Nat) (st : NumState) (rest : List UInt8) (st' : NumState) (j : Nat),
      rest = (bs.drop i).toList →
      scanMantGo i st rest = (st', j) →
        i ≤ j ∧ ∃ l : List UInt8,
          (bs.drop i).take (j - i) = literal l ∧ Digits0L l := by
  intro i st rest
  induction rest generalizing i st with
  | nil =>
      intro st' j hrest h
      simp only [scanMantGo, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩
  | cons b t ih =>
      intro st' j hrest h
      have hrest' : (bs.drop i).toList = b :: t := hrest.symm
      have ht : t = (bs.drop (i + 1)).toList := toList_drop_inv hrest'
      have hb : bs[i]? = some b := by
        rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
        rfl
      simp only [scanMantGo] at h
      by_cases hd : isDigit b = true
      · rw [if_pos hd] at h
        obtain ⟨hie, l, htake, hdig⟩ :=
          ih (i + 1) (stepMant st (b.toNat - 0x30)) st' j ht h
        refine ⟨by omega, b :: l, ?_, ?_⟩
        · rw [show j - i = (j - (i + 1)) + 1 by omega, take_succ_drop hb, htake,
            ByteString.literal_cons]
        · exact Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) hdig
      · rw [if_neg hd] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩

theorem scanFracGo_digits (bs : Bytes) :
    ∀ (i : Nat) (st : NumState) (rest : List UInt8) (st' : NumState) (j : Nat),
      rest = (bs.drop i).toList →
      scanFracGo i st rest = (st', j) →
        i ≤ j ∧ ∃ l : List UInt8,
          (bs.drop i).take (j - i) = literal l ∧ Digits0L l := by
  intro i st rest
  induction rest generalizing i st with
  | nil =>
      intro st' j hrest h
      simp only [scanFracGo, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩
  | cons b t ih =>
      intro st' j hrest h
      have hrest' : (bs.drop i).toList = b :: t := hrest.symm
      have ht : t = (bs.drop (i + 1)).toList := toList_drop_inv hrest'
      have hb : bs[i]? = some b := by
        rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
        rfl
      simp only [scanFracGo] at h
      by_cases hd : isDigit b = true
      · rw [if_pos hd] at h
        obtain ⟨hie, l, htake, hdig⟩ :=
          ih (i + 1) (stepFrac st (b.toNat - 0x30)) st' j ht h
        refine ⟨by omega, b :: l, ?_, ?_⟩
        · rw [show j - i = (j - (i + 1)) + 1 by omega, take_succ_drop hb, htake,
            ByteString.literal_cons]
        · exact Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) hdig
      · rw [if_neg hd] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩

theorem scanExpGo_digits (bs : Bytes) :
    ∀ (i : Nat) (e : Nat) (big : Bool) (rest : List UInt8) (e' : Nat) (big' : Bool)
      (j : Nat),
      rest = (bs.drop i).toList →
      scanExpGo i e big rest = (e', big', j) →
        i ≤ j ∧ ∃ l : List UInt8,
          (bs.drop i).take (j - i) = literal l ∧ Digits0L l := by
  intro i e big rest
  induction rest generalizing i e big with
  | nil =>
      intro e' big' j hrest h
      simp only [scanExpGo, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩
  | cons b t ih =>
      intro e' big' j hrest h
      have hrest' : (bs.drop i).toList = b :: t := hrest.symm
      have ht : t = (bs.drop (i + 1)).toList := toList_drop_inv hrest'
      have hb : bs[i]? = some b := by
        rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
        rfl
      simp only [scanExpGo] at h
      by_cases hd : isDigit b = true
      · rw [if_pos hd] at h
        have hdigit : Digits0L [b] :=
          Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) Digits0L.nil
        by_cases hbig : big = true
        · rw [if_pos hbig] at h
          obtain ⟨hie, l, htake, hdig⟩ :=
            ih (i + 1) e true e' big' j ht h
          refine ⟨by omega, b :: l, ?_, ?_⟩
          · rw [show j - i = (j - (i + 1)) + 1 by omega, take_succ_drop hb, htake,
              ByteString.literal_cons]
          · exact Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) hdig
        · rw [if_neg hbig] at h
          by_cases he : e < 100000
          · rw [if_pos he] at h
            obtain ⟨hie, l, htake, hdig⟩ :=
              ih (i + 1) (e * 10 + (b.toNat - 0x30)) false e' big' j ht h
            refine ⟨by omega, b :: l, ?_, ?_⟩
            · rw [show j - i = (j - (i + 1)) + 1 by omega, take_succ_drop hb, htake,
                ByteString.literal_cons]
            · exact Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) hdig
          · rw [if_neg he] at h
            obtain ⟨hie, l, htake, hdig⟩ :=
              ih (i + 1) e true e' big' j ht h
            refine ⟨by omega, b :: l, ?_, ?_⟩
            · rw [show j - i = (j - (i + 1)) + 1 by omega, take_succ_drop hb, htake,
                ByteString.literal_cons]
            · exact Digits0L.cons (by simpa [isDigit, IsDigitB] using hd) hdig
      · rw [if_neg hd] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨Nat.le_refl _, [], by simp only [show i - i = 0 by omega, ByteString.take_zero, empty_eq_literal_nil], Digits0L.nil⟩

theorem digits0_of_digits0L : ∀ (l : List UInt8), Digits0L l → Digits0 (literal l)
  | [], _ => empty_eq_literal_nil ▸ Digits0.nil
  | b :: t, h => by
      cases h with
      | cons hb hr =>
          rw [ByteString.literal_cons]
          exact Digits0.more hb (digits0_of_digits0L t hr)

theorem digits_cons_of_digits0L (b : UInt8) (hb : IsDigitB b = true) {l : List UInt8}
    (h : Digits0L l) : Digits (literal (b :: l)) := by
  rw [ByteString.literal_cons]
  by_cases hl : l = []
  · subst hl
    simpa [empty_eq_literal_nil] using Digits.one hb
  · exact Digits.more hb (digits_of_digits0L l h hl)

theorem isDigit_of_bounds {c : UInt8} (h1 : 0x31 ≤ c) (h2 : c ≤ 0x39) :
    isDigit c = true := by
  have h30 : (0x30 : UInt8) ≤ c := by
    rw [UInt8.le_iff_toNat_le] at h1 ⊢
    simp only [UInt8.toNat_ofNat] at h1 ⊢
    omega
  simp [isDigit, IsDigitB, h30, h2]

theorem tinyIntScan_spec {bs : Bytes} {j0 : Nat} {c0 : UInt8} {st1 : NumState} {j1 : Nat}
    (h0 : bs[j0]? = some c0)
    (h : tinyIntScan bs j0 c0 = some (st1, j1)) :
    j0 < j1 ∧ ∃ ip : Bytes, IntPart ip ∧ (bs.drop j0).take (j1 - j0) = ip := by
  unfold tinyIntScan at h
  by_cases hz : c0 = 0x30
  · rw [if_pos hz] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hj⟩ := h
    rw [← hj]
    have h030 : bs[j0]? = some 0x30 := by rwa [hz] at h0
    refine ⟨by omega, 0x30 +: empty, IntPart.zero, ?_⟩
    rw [show j0 + 1 - j0 = 1 by omega, take_one_literal h030]
    rfl
  · rw [if_neg hz] at h
    by_cases hle : (0x31 ≤ c0 ∧ c0 ≤ 0x39)
    · rw [if_pos hle] at h
      simp only [Option.some.injEq] at h
      have hscan : scanMant bs j0
          { mant := 0, nd := 0, overflow := false, frac := 0 } = (st1, j1) := h
      rw [scanMant] at hscan
      have hlist : (bs.drop j0).toList = c0 :: (bs.drop (j0 + 1)).toList := by
        rw [ByteString.drop_eq_getElem_cons h0, ByteString.toList_cons]
      rw [hlist] at hscan
      have hd : isDigit c0 = true := isDigit_of_bounds hle.1 hle.2
      simp only [scanMantGo] at hscan
      rw [if_pos hd] at hscan
      obtain ⟨hie, l, htake, hdig⟩ :=
        scanMantGo_digits bs (j0 + 1) _ (bs.drop (j0 + 1)).toList st1 j1 rfl hscan
      refine ⟨by omega, c0 +: literal l, IntPart.lead hle.1 hle.2 (digits0_of_digits0L l hdig), ?_⟩
      rw [show j1 - j0 = (j1 - (j0 + 1)) + 1 by omega, take_succ_drop h0, htake]
    · rw [if_neg hle] at h
      simp at h

theorem tinyFracScan_spec {bs : Bytes} {st1 : NumState} {j1 : Nat} {st2 : NumState} {j2 : Nat}
    (h : tinyFracScan bs st1 j1 = some (st2, j2)) :
    j2 = j1 ∨ ∃ fs : Bytes, j1 < j2 ∧
      (bs.drop j1).take (j2 - j1) = 0x2E +: fs ∧ Digits fs := by
  unfold tinyFracScan at h
  cases hlook : bs[j1]? with
  | none =>
      simp only [hlook] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl h.2.symm
  | some c =>
      split at h
      · rename_i xv heq
        have hc : c = 0x2E := by
          rw [hlook] at heq
          exact Option.some.inj heq
        subst hc
        cases hk : bs[j1 + 1]? with
        | none => simp [hk] at h
        | some b =>
            simp only [hk] at h
            by_cases hd : isDigit b = true
            · rw [if_pos hd] at h
              simp only [Option.some.injEq] at h
              have hscan : scanFrac bs (j1 + 1) st1 = (st2, j2) := h
              rw [scanFrac] at hscan
              have hlist : (bs.drop (j1 + 1)).toList = b :: (bs.drop (j1 + 2)).toList := by
                rw [ByteString.drop_eq_getElem_cons hk, ByteString.toList_cons]
              rw [hlist] at hscan
              simp only [scanFracGo] at hscan
              rw [if_pos hd] at hscan
              obtain ⟨hie, l, htake, hdig⟩ :=
                scanFracGo_digits bs (j1 + 2) _ (bs.drop (j1 + 2)).toList st2 j2 rfl hscan
              refine Or.inr ⟨literal (b :: l), by omega, ?_,
                digits_cons_of_digits0L b (by simpa [isDigit, IsDigitB] using hd) hdig⟩
              rw [show j2 - j1 = (j2 - (j1 + 1)) + 1 by omega, take_succ_drop hlook,
                show j2 - (j1 + 1) = (j2 - (j1 + 2)) + 1 by omega, take_succ_drop hk, htake,
                ByteString.literal_cons]
            · rw [if_neg hd] at h
              simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl h.2.symm

theorem scanExpGo_tail {bs : Bytes} {K : Nat} {b : UInt8} {e0 : Nat} {big0 : Bool} {k2 : Nat}
    (hk : bs[K]? = some b) (hd : isDigit b = true)
    (hs : scanExpGo K 0 false (bs.drop K).toList = (e0, big0, k2)) :
    scanExpGo (K + 1) (b.toNat - 0x30) false (bs.drop (K + 1)).toList = (e0, big0, k2) := by
  have hlist : (bs.drop K).toList = b :: (bs.drop (K + 1)).toList := by
    rw [ByteString.drop_eq_getElem_cons hk, ByteString.toList_cons]
  rw [hlist] at hs
  simp only [scanExpGo] at hs
  rw [if_pos hd] at hs
  simpa using hs

theorem tinyExpScan_spec {bs : Bytes} {j2 : Nat} {j3 : Nat} {expI : Int} {big : Bool}
    {hasExp : Bool} (h : tinyExpScan bs j2 = some (j3, expI, big, hasExp)) :
    (hasExp = false ∧ j3 = j2) ∨ ∃ es : Bytes, j2 < j3 ∧
      (bs.drop j2).take (j3 - j2) = es ∧ ExpPart es := by
  unfold tinyExpScan at h
  cases hlook : bs[j2]? with
  | none =>
      simp only [hlook] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.2.2.symm, h.1.symm⟩
  | some eb =>
      simp only [hlook] at h
      by_cases he : (eb = 0x65 ∨ eb = 0x45)
      · rw [if_pos he] at h
        cases hk0 : bs[j2 + 1]? with
        | none => simp [hk0] at h
        | some x =>
            by_cases hp : x = 0x2B
            · subst hp
              simp only [hk0] at h
              cases hk : bs[j2 + 2]? with
              | none => simp [hk] at h
              | some b =>
                  simp only [hk] at h
                  by_cases hd : isDigit b = true
                  · rw [if_pos hd] at h
                    cases hs : scanExpGo (j2 + 2) 0 false (bs.drop (j2 + 2)).toList with
                    | mk e0 rest =>
                        obtain ⟨big0, k2⟩ := rest
                        simp only [hs] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨hj3, _, _, _⟩ := h
                        rw [← hj3]
                        have htail := scanExpGo_tail hk hd hs
                        obtain ⟨hie, l, htake, hdig⟩ :=
                          scanExpGo_digits bs (j2 + 3) _ _ (bs.drop (j2 + 3)).toList _ _ _
                            rfl htail
                        refine Or.inr ⟨eb +: ((0x2B +: empty) ++ literal (b :: l)), by omega, ?_,
                          ExpPart.mk he (Or.inr (Or.inl rfl))
                            (digits_cons_of_digits0L b (by simpa [isDigit, IsDigitB] using hd)
                              hdig)⟩
                        rw [show k2 - j2 = (k2 - (j2 + 1)) + 1 by omega, take_succ_drop hlook,
                          show k2 - (j2 + 1) = (k2 - (j2 + 2)) + 1 by omega,
                          take_succ_drop hk0,
                          show (bs.drop (j2 + 2)).take (k2 - (j2 + 2)) = literal (b :: l) by
                            rw [show k2 - (j2 + 2) = (k2 - (j2 + 3)) + 1 by omega,
                              take_succ_drop hk, htake, ByteString.literal_cons],
                          ByteString.cons_append, ByteString.empty_append]
                  · rw [if_neg hd] at h
                    simp at h
            · by_cases hm : x = 0x2D
              · subst hm
                simp only [hk0] at h
                cases hk : bs[j2 + 2]? with
                | none => simp [hk] at h
                | some b =>
                    simp only [hk] at h
                    by_cases hd : isDigit b = true
                    · rw [if_pos hd] at h
                      cases hs : scanExpGo (j2 + 2) 0 false (bs.drop (j2 + 2)).toList with
                      | mk e0 rest =>
                          obtain ⟨big0, k2⟩ := rest
                          simp only [hs] at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨hj3, _, _, _⟩ := h
                          rw [← hj3]
                          have htail := scanExpGo_tail hk hd hs
                          obtain ⟨hie, l, htake, hdig⟩ :=
                            scanExpGo_digits bs (j2 + 3) _ _ (bs.drop (j2 + 3)).toList _ _ _
                              rfl htail
                          refine Or.inr ⟨eb +: ((0x2D +: empty) ++ literal (b :: l)), by omega, ?_,
                            ExpPart.mk he (Or.inr (Or.inr rfl))
                              (digits_cons_of_digits0L b (by simpa [isDigit, IsDigitB] using hd)
                                hdig)⟩
                          rw [show k2 - j2 = (k2 - (j2 + 1)) + 1 by omega, take_succ_drop hlook,
                            show k2 - (j2 + 1) = (k2 - (j2 + 2)) + 1 by omega,
                            take_succ_drop hk0,
                            show (bs.drop (j2 + 2)).take (k2 - (j2 + 2)) = literal (b :: l) by
                              rw [show k2 - (j2 + 2) = (k2 - (j2 + 3)) + 1 by omega,
                                take_succ_drop hk, htake, ByteString.literal_cons],
                            ByteString.cons_append, ByteString.empty_append]
                    · rw [if_neg hd] at h
                      simp at h
              · simp only [hk0] at h
                split at h
                · rename_i xv c heq
                  by_cases hd : isDigit c = true
                  · rw [if_pos hd] at h
                    split at h
                    · simp_all
                    · simp_all
                    · split at heq
                      · simp_all
                      · simp_all
                      · have hcx : c = x := by
                          rw [hk0] at heq
                          exact (Option.some.inj heq).symm
                        rw [hcx] at hd
                        cases hs : scanExpGo (j2 + 1) 0 false (bs.drop (j2 + 1)).toList with
                        | mk e0 rest =>
                            obtain ⟨big0, k2⟩ := rest
                            simp only [hs] at h
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨hj3, _, _, _⟩ := h
                            rw [← hj3]
                            have htail := scanExpGo_tail hk0 hd hs
                            obtain ⟨hie, l, htake, hdig⟩ :=
                              scanExpGo_digits bs (j2 + 2) _ _ (bs.drop (j2 + 2)).toList _ _ _
                                rfl htail
                            refine Or.inr ⟨eb +: literal (x :: l), by omega, ?_,
                              ExpPart.mk he (Or.inl rfl)
                                (digits_cons_of_digits0L x (by simpa [isDigit, IsDigitB] using hd)
                                  hdig)⟩
                            rw [show k2 - j2 = (k2 - (j2 + 1)) + 1 by omega, take_succ_drop hlook,
                              show (bs.drop (j2 + 1)).take (k2 - (j2 + 1)) = literal (x :: l) by
                                rw [show k2 - (j2 + 1) = (k2 - (j2 + 2)) + 1 by omega,
                                  take_succ_drop hk0, htake, ByteString.literal_cons]]
                  · rw [if_neg hd] at h
                    simp at h
                · simp at h
      · rw [if_neg he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.2.2.2.symm, h.1.symm⟩

theorem number_body_grammar {bs : Bytes} {j0 j1 j2 j3 : Nat} {ip : Bytes}
    (hip : IntPart ip) (hj0j1 : j0 < j1) (h12 : j1 ≤ j2) (h23 : j2 ≤ j3)
    (htakeIp : (bs.drop j0).take (j1 - j0) = ip)
    (hfs : j2 = j1 ∨ ∃ fs : Bytes, j1 < j2 ∧
      (bs.drop j1).take (j2 - j1) = 0x2E +: fs ∧ Digits fs)
    (hes : j3 = j2 ∨ ∃ es : Bytes, j2 < j3 ∧
      (bs.drop j2).take (j3 - j2) = es ∧ ExpPart es) :
    ∃ body : Bytes, NumBody body ∧ (bs.drop j0).take (j3 - j0) = body := by
  have hsplit1 := take_drop_split bs (i := j0) (n := j1) (m := j3) (by omega) (by omega)
  have hsplit2 := take_drop_split bs (i := j1) (n := j2) (m := j3) h12 h23
  rcases hfs with hj21 | ⟨fs, hj12, htakeF, hdigF⟩
  · subst hj21
    rcases hes with hj32 | ⟨es, hj23, htakeE, hexpE⟩
    · subst hj32
      refine ⟨ip, NumBody.plain hip, ?_⟩
      rw [hsplit1, hsplit2, htakeIp]
      simp [ByteString.take_zero, ByteString.append_empty]
    · refine ⟨ip ++ es, NumBody.exp hip hexpE, ?_⟩
      rw [hsplit1, hsplit2, htakeIp, htakeE]
      simp [ByteString.take_zero, ByteString.empty_append]
  · rcases hes with hj32 | ⟨es, hj23, htakeE, hexpE⟩
    · subst hj32
      refine ⟨ip ++ (0x2E +: fs), NumBody.frac hip hdigF, ?_⟩
      rw [hsplit1, hsplit2, htakeIp, htakeF]
      simp [ByteString.take_zero, ByteString.append_empty]
    · refine ⟨ip ++ (0x2E +: fs) ++ es, NumBody.fracExp hip hdigF hexpE, ?_⟩
      rw [hsplit1, hsplit2, htakeIp, htakeF, htakeE]
      exact (ByteString.append_assoc ip (0x2E +: fs) es).symm

theorem tinyNumber_finish_shape {bs : Bytes} {start : Nat} {j3 : Nat} {st2 : NumState}
    {expI : Int} {big hasExp : Bool} {v : Value} {next : Nat}
    (h : (if (st2.frac > 0 ∨ hasExp = true) then
            (if (st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
                 -22 ≤ expI - (st2.frac : Int) ∧ expI - (st2.frac : Int) ≤ 22)
             then some (.number ((bs.drop start).take (j3 - start)), j3) else none)
          else if st2.overflow then none
          else if (bs[start]? = some 0x2D) then
            (if st2.mant ≤ 2 ^ 63 then
              some (.number ((bs.drop start).take (j3 - start)), j3) else none)
          else some (.number ((bs.drop start).take (j3 - start)), j3)) = some (v, next)) :
    v = .number ((bs.drop start).take (j3 - start)) ∧ next = j3 := by
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · simp at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.symm⟩

theorem tinyNumber_sound {bs : Bytes} {start : Nat} {v : Value} {next : Nat}
    (h : tinyNumber bs start = some (v, next)) :
    ∃ lex : Bytes, v = .number lex ∧ ValueAt .strict bs start v next ∧ start < next := by
  simp only [tinyNumber] at h
  generalize hj0def : (if (bs[start]? = some 0x2D) then start + 1 else start) = j0 at h
  cases hb0 : bs[j0]? with
  | none => simp [hb0] at h
  | some c0 =>
      simp only [hb0] at h
      cases hint : tinyIntScan bs j0 c0 with
      | none => simp [hint] at h
      | some p1 =>
          obtain ⟨st1, j1⟩ := p1
          simp only [hint] at h
          cases hfrac : tinyFracScan bs st1 j1 with
          | none => simp [hfrac] at h
          | some p2 =>
              obtain ⟨st2, j2⟩ := p2
              simp only [hfrac] at h
              cases hexp : tinyExpScan bs j2 with
              | none => simp [hexp] at h
              | some p3 =>
                  obtain ⟨j3, expI, big, hasExp⟩ := p3
                  simp only [hexp] at h
                  obtain ⟨hj0j1, ip, hip, htakeIp⟩ := tinyIntScan_spec hb0 hint
                  have hfs := tinyFracScan_spec hfrac
                  have hes := tinyExpScan_spec hexp
                  have hj12 : j1 ≤ j2 := by
                    rcases hfs with h' | ⟨fs, h', -, -⟩ <;> omega
                  have hj23 : j2 ≤ j3 := by
                    rcases hes with ⟨-, h'⟩ | ⟨es, h', -, -⟩ <;> omega
                  have hj13 : j1 ≤ j3 := by omega
                  have hes' : j3 = j2 ∨ ∃ es : Bytes, j2 < j3 ∧
                      (bs.drop j2).take (j3 - j2) = es ∧ ExpPart es := by
                    rcases hes with ⟨-, h'⟩ | h'
                    · exact Or.inl h'
                    · exact Or.inr h'
                  obtain ⟨body, hbody, htakeBody⟩ :=
                    number_body_grammar hip hj0j1 hj12 hj23 htakeIp hfs hes'
                  have hfinish : v = .number ((bs.drop start).take (j3 - start)) ∧ next = j3 := by
                    cases hfin : bs[j3]? with
                    | none =>
                        simp only [hfin] at h
                        exact tinyNumber_finish_shape h
                    | some b =>
                        simp only [hfin] at h
                        by_cases hr : isRunEnd b = true
                        · rw [if_pos hr] at h
                          exact tinyNumber_finish_shape h
                        · rw [if_neg hr] at h
                          simp at h
                  have hRfc : RfcNumber ((bs.drop start).take (j3 - start)) := by
                    by_cases hneg : bs[start]? = some 0x2D
                    · have hj0 : j0 = start + 1 := by
                        rw [← hj0def, if_pos hneg]
                      have hlex : (bs.drop start).take (j3 - start) = 0x2D +: body := by
                        rw [show j3 - start = (j3 - (start + 1)) + 1 by omega,
                          take_succ_drop hneg, ← hj0, htakeBody]
                      rw [hlex]
                      exact RfcNumber.neg hbody
                    · have hj0 : j0 = start := by
                        rw [← hj0def, if_neg hneg]
                      have hlex : (bs.drop start).take (j3 - start) = body := by
                        rw [← hj0]
                        exact htakeBody
                      rw [hlex]
                      exact RfcNumber.pos hbody
                  have hnum : NumberAt bs start j3 := by
                    refine ⟨?_, hRfc⟩
                    by_cases hneg : bs[start]? = some 0x2D
                    · have hj0 : j0 = start + 1 := by rw [← hj0def, if_pos hneg]
                      omega
                    · have hj0 : j0 = start := by rw [← hj0def, if_neg hneg]
                      omega
                  have hadv : start < next := by
                    rw [hfinish.2]
                    by_cases hneg : bs[start]? = some 0x2D
                    · have hj0 : j0 = start + 1 := by
                        rw [← hj0def, if_pos hneg]
                      omega
                    · have hj0 : j0 = start := by
                        rw [← hj0def, if_neg hneg]
                      omega
                  refine ⟨(bs.drop start).take (j3 - start), hfinish.1, ?_, hadv⟩
                  rw [hfinish.1, hfinish.2]
                  exact ValueAt.number hnum

theorem strChar_length_lt {m : Strictness} {b : Bytes} {c : Nat} {rest : Bytes}
    (h : StrChar m b c rest) : rest.length < b.length := by
  cases h with
  | unescaped hu _ _ _ _ => exact utf8Char_length_lt hu
  | short _ => simp only [ByteString.length_cons]; omega
  | escU _ _ _ => simp only [ByteString.length_cons]; omega
  | escPair _ _ _ _ _ _ => simp only [ByteString.length_cons]; omega
  | escLone _ _ _ => simp only [ByteString.length_cons]; omega

theorem strChars_length_lt {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : rest.length < b.length := by
  induction h with
  | nil => simp only [ByteString.length_cons]; omega
  | cons hc hr ih =>
      have h1 := strChar_length_lt hc
      omega

theorem stringAt_le {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i ≤ j := by
  obtain ⟨hq, rest, hstr, hdrop⟩ := h
  have hlen := strChars_length_lt hstr
  rw [← hdrop] at hlen
  by_cases hjl : j ≤ bs.length
  · rw [ByteString.length_drop, ByteString.length_drop] at hlen
    have hqle : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hq).1
    omega
  · have hqle : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hq).1
    omega


/-- The value relation's span is ordered. -/
theorem valueAt_le {m : Strictness} {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt m bs i v j) : i ≤ j :=
  (valueAt_bounds h).1
theorem tinyString_sound {bs : Bytes} {q : Nat} {v : Value} {next : Nat}
    (hq : bs[q]? = some 0x22) (h : tinyString bs q = some (v, next)) :
    ∃ cs : List Nat, v = .string cs ∧ StringAt .strict bs q next cs ∧ q < next := by
  unfold tinyString at h
  cases hgo : tinyStringGo bs (q + 1) [] (bs.drop (q + 1)).toList with
  | none =>
      rw [hgo] at h
      simp at h
  | some p =>
      obtain ⟨cs, e⟩ := p
      rw [hgo] at h
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hv, hn⟩ := h
      obtain ⟨hie, hele, body, r, hstr, hcs, hdrop⟩ :=
        tinyStringGo_spec bs (bs.drop (q + 1)).toList (q + 1) [] cs e rfl hgo
      have hadv : q < next := by
        rw [← hn]
        have hlen := strChars_length_lt hstr
        rw [← hdrop] at hlen
        rw [ByteString.length_drop, ByteString.length_drop] at hlen
        have hqle : q < bs.length := (ByteString.getElem?_eq_some_iff.mp hq).1
        omega
      refine ⟨cs, hv.symm, ?_, hadv⟩
      refine ⟨hq, r, ?_, ?_⟩
      · rw [hcs]
        simpa using hstr
      · rw [← hn]
        exact hdrop

def TinyComponents (bs : Bytes) (fuel : Nat) : Prop :=
  (∀ (i : Nat) (v : Value) (next : Nat), tinyValue bs i fuel = some (v, next) →
      ValueAt .strict bs i v next) ∧
  (∀ (j : Nat) (v : Value) (next : Nat), tinyArray bs (j + 1) fuel = some (v, next) →
      bs[j]? = some 0x5B → ValueAt .strict bs j v next) ∧
  (∀ (j : Nat) (v : Value) (next : Nat), tinyObject bs (j + 1) fuel = some (v, next) →
      bs[j]? = some 0x7B → ValueAt .strict bs j v next) ∧
  (∀ (i : Nat) (acc : List Value) (val : Value) (next : Nat),
      tinyElems bs i fuel acc = some (val, next) →
        ∃ (vs : List Value) (k : Nat), val = .array vs ∧ next = k + 1 ∧
          (∃ tail, Elems .strict bs i tail k ∧ vs = acc.reverse ++ tail) ∧
          bs[k]? = some 0x5D) ∧
  (∀ (i : Nat) (acc : List (List Nat × Value)) (val : Value) (next : Nat),
      tinyMembers bs i fuel acc = some (val, next) →
        ∃ (vs : List (List Nat × Value)) (k : Nat), val = .object vs ∧ next = k + 1 ∧
          (∃ tail, Members .strict bs i tail k ∧ vs = acc.reverse ++ tail) ∧
          bs[k]? = some 0x7D)

theorem tinyComponents_all (bs : Bytes) : ∀ fuel, TinyComponents bs fuel := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i v next h; simp [tinyValue] at h
      · intro j v next h _; simp [tinyArray] at h
      · intro j v next h _; simp [tinyObject] at h
      · intro i acc val next h; simp [tinyElems] at h
      · intro i acc val next h; simp [tinyMembers] at h
  | succ m ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i v next h
        simp only [tinyValue] at h
        cases hb : bs[i]? with
        | none => simp [hb] at h
        | some c =>
            simp only [hb] at h
            by_cases h7b : c = 0x7B
            · subst h7b
              exact ih.2.2.1 i v next h hb
            · by_cases h5b : c = 0x5B
              · subst h5b
                exact ih.2.1 i v next h hb
              · by_cases h22 : c = 0x22
                · subst h22
                  obtain ⟨cs, hv, hstr, _⟩ := tinyString_sound hb h
                  rw [hv]
                  exact ValueAt.string hstr
                · by_cases h2d : c = 0x2D
                  · subst h2d
                    obtain ⟨lex, hv, hva, _⟩ := tinyNumber_sound h
                    exact hva
                  · simp only [hb] at h
                    by_cases hdig : isDigit c = true
                    · rw [if_pos hdig] at h
                      obtain ⟨lex, hv, hva, _⟩ := tinyNumber_sound h
                      exact hva
                    · rw [if_neg hdig] at h
                      by_cases hlit : (c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
                      · rw [if_pos hlit] at h
                        exact tinyLiteral_sound h
                      · rw [if_neg hlit] at h
                        simp at h
      · intro j v next h hj
        simp only [tinyArray] at h
        cases hj2 : bs[skipFrom bs (j + 1)]? with
        | some c =>
            by_cases h5d : c = 0x5D
            · subst h5d
              simp only [hj2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hval, hnext⟩ := h
              rw [← hval, ← hnext]
              exact ValueAt.array hj (ArrBody.empty hj2) hj2
            · simp only [hj2] at h
              split at h
              · rename_i hc5
                exact absurd (Option.some.inj hc5) h5d
              · obtain ⟨vs, k, hval, hnext, ⟨tail, helems, hvs⟩, hclose⟩ :=
                  ih.2.2.2.1 (skipFrom bs (j + 1)) [] v next h
                rw [hval, hnext]
                rw [show vs = tail by simpa using hvs]
                exact ValueAt.array hj (ArrBody.elems helems hclose) hclose
        | none =>
            simp only [hj2] at h
            obtain ⟨vs, k, hval, hnext, ⟨tail, helems, hvs⟩, hclose⟩ :=
              ih.2.2.2.1 (skipFrom bs (j + 1)) [] v next h
            rw [hval, hnext]
            rw [show vs = tail by simpa using hvs]
            exact ValueAt.array hj (ArrBody.elems helems hclose) hclose
      · intro j v next h hj
        simp only [tinyObject] at h
        cases hj2 : bs[skipFrom bs (j + 1)]? with
        | some c =>
            by_cases h7d : c = 0x7D
            · subst h7d
              simp only [hj2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hval, hnext⟩ := h
              rw [← hval, ← hnext]
              exact ValueAt.object hj (ObjBody.empty hj2) hj2
            · simp only [hj2] at h
              split at h
              · rename_i hc7
                exact absurd (Option.some.inj hc7) h7d
              · obtain ⟨vs, k, hval, hnext, ⟨tail, hmembers, hvs⟩, hclose⟩ :=
                  ih.2.2.2.2 (skipFrom bs (j + 1)) [] v next h
                rw [hval, hnext]
                rw [show vs = tail by simpa using hvs]
                exact ValueAt.object hj (ObjBody.members hmembers hclose) hclose
        | none =>
            simp only [hj2] at h
            obtain ⟨vs, k, hval, hnext, ⟨tail, hmembers, hvs⟩, hclose⟩ :=
              ih.2.2.2.2 (skipFrom bs (j + 1)) [] v next h
            rw [hval, hnext]
            rw [show vs = tail by simpa using hvs]
            exact ValueAt.object hj (ObjBody.members hmembers hclose) hclose
      · intro i acc val next h
        simp only [tinyElems] at h
        cases hv : tinyValue bs i m with
        | none => simp [hv] at h
        | some p =>
            obtain ⟨v, next0⟩ := p
            simp only [hv] at h
            cases hj : bs[skipFrom bs next0]? with
            | none => simp [hj] at h
            | some c =>
                by_cases h5d : c = 0x5D
                · subst h5d
                  simp only [hj] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨hval, hnext⟩ := h
                  refine ⟨(v :: acc).reverse, skipFrom bs next0, hval.symm, hnext.symm, ?_, hj⟩
                  refine ⟨[v], ?_, ?_⟩
                  · exact Elems.last (ih.1 i v next0 hv) (skipFrom_space bs next0)
                  · rw [List.reverse_cons]
                · by_cases h2c : c = 0x2C
                  · subst h2c
                    simp only [hj] at h
                    obtain ⟨vs, k, hval, hnext, ⟨tail, helems, hvs⟩, hclose⟩ :=
                      ih.2.2.2.1 (skipFrom bs (skipFrom bs next0 + 1)) (v :: acc) val next h
                    refine ⟨vs, k, hval, hnext, ⟨v :: tail, ?_, ?_⟩, hclose⟩
                    · exact Elems.cons (ih.1 i v next0 hv) (skipFrom_space bs next0) hj
                        (skipFrom_space bs (skipFrom bs next0 + 1)) helems
                    · rw [hvs]
                      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                  · simp [hj, h5d, h2c] at h
      · intro i acc val next h
        simp only [tinyMembers] at h
        cases hb : bs[i]? with
        | none => simp [hb] at h
        | some c =>
            by_cases h22 : c = 0x22
            · subst h22
              simp only [hb] at h
              cases hs : tinyString bs i with
              | none => simp [hs] at h
              | some ps =>
                  obtain ⟨sv, sn⟩ := ps
                  simp only [hs] at h
                  cases sv with
                  | string cs =>
                      cases hj : bs[skipFrom bs sn]? with
                      | none => simp [hj] at h
                      | some c2 =>
                          by_cases h3a : c2 = 0x3A
                          · subst h3a
                            simp only [hj] at h
                            cases hv : tinyValue bs (skipFrom bs (skipFrom bs sn + 1)) m with
                            | none => simp [hv] at h
                            | some pv =>
                                obtain ⟨v0, nv⟩ := pv
                                simp only [hv] at h
                                obtain ⟨cs', hsv, hstrAt, _⟩ := tinyString_sound hb hs
                                cases hsv
                                cases hm : bs[skipFrom bs nv]? with
                                | none => simp [hm] at h
                                | some c3 =>
                                    by_cases h7d : c3 = 0x7D
                                    · subst h7d
                                      simp only [hm] at h
                                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨hval, hnext⟩ := h
                                      refine ⟨((cs, v0) :: acc).reverse, skipFrom bs nv, hval.symm,
                                        hnext.symm, ?_, hm⟩
                                      refine ⟨[(cs, v0)], ?_, ?_⟩
                                      · exact Members.last
                                          (Member.mk hstrAt (skipFrom_space bs sn) hj
                                            (skipFrom_space bs (skipFrom bs sn + 1))
                                            (ih.1 (skipFrom bs (skipFrom bs sn + 1)) v0 nv hv))
                                          (skipFrom_space bs nv)
                                      · rw [List.reverse_cons]
                                    · by_cases h2c : c3 = 0x2C
                                      · subst h2c
                                        simp only [hm] at h
                                        obtain ⟨vs, k, hval, hnext, ⟨tail, hmembers, hvs⟩, hclose⟩ :=
                                          ih.2.2.2.2 (skipFrom bs (skipFrom bs nv + 1))
                                            ((cs, v0) :: acc) val next h
                                        refine ⟨vs, k, hval, hnext, ⟨(cs, v0) :: tail, ?_, ?_⟩, hclose⟩
                                        · exact Members.cons
                                            (Member.mk hstrAt (skipFrom_space bs sn) hj
                                              (skipFrom_space bs (skipFrom bs sn + 1))
                                              (ih.1 (skipFrom bs (skipFrom bs sn + 1)) v0 nv hv))
                                            (skipFrom_space bs nv) hm
                                            (skipFrom_space bs (skipFrom bs nv + 1)) hmembers
                                        · rw [hvs]
                                          simp only [List.reverse_cons, List.append_assoc,
                                            List.singleton_append]
                                      · simp [hm, h7d, h2c] at h
                          · simp [hj, h3a] at h
                  | null => simp at h
                  | bool b => simp at h
                  | number lex => simp at h
                  | array es => simp at h
                  | object ms => simp at h
            · simp [hb, h22] at h

theorem tinyAccept_sound {bs : Bytes} {v : Value} (h : tinyAccept bs = some v) :
    StrictText bs v ∧ Value.depth v ≤ maxDepth := by
  unfold tinyAccept at h
  by_cases hb : (0 < bs.length ∧ bs.length ≤ tinyBound)
  · rw [if_pos hb] at h
    dsimp only at h
    generalize hidef : skipFrom bs 0 = i at h
    cases hv : tinyValue bs i (docFuel bs) with
    | none => simp [hv] at h
    | some p =>
        obtain ⟨val, j⟩ := p
        simp only [hv] at h
        by_cases hs : skipFrom bs j = bs.length
        · rw [if_pos hs] at h
          simp only [Option.some.injEq] at h
          subst val
          have hva := (tinyComponents_all bs (docFuel bs)).1 i v j hv
          refine ⟨⟨i, j, hidef, hva, hs⟩, ?_⟩
          have hd := valueAt_depth_le hva
          have hij := valueAt_le hva
          have hile : i ≤ bs.length := by
            rw [← hidef]
            exact skipFrom_le_length bs 0 (Nat.zero_le _)
          have hjle : j ≤ bs.length := by
            have := skipFrom_ge bs j
            rw [hs] at this
            omega
          have h64 : bs.length ≤ 64 := by simpa [tinyBound] using hb.2
          show Value.depth v ≤ 1024
          omega
        · rw [if_neg hs] at h
          simp at h
  · rw [if_neg hb] at h
    simp at h

theorem tiny_sound_of (hComplete : FusedComplete) : TinySound := by
  intro bs v h
  obtain ⟨hstrict, hdepth⟩ := tinyAccept_sound h
  exact hComplete bs v hstrict hdepth

example : tinyAccept (literal [0x5B, 0x5D]) = some (.array []) := by decide +kernel
example : tinyAccept (literal [0x5B, 0x31, 0x2C, 0x32, 0x5D]) =
    some (.array [.number (literal [0x31]), .number (literal [0x32])]) := by decide +kernel
example : tinyAccept (literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]) =
    some (.object [([0x61], .number (literal [0x31]))]) := by decide +kernel
example : tinyAccept (literal [0x22, 0x61, 0x62, 0x63, 0x22]) =
    some (.string [0x61, 0x62, 0x63]) := by decide +kernel
example : tinyAccept (literal [0x74, 0x72, 0x75, 0x65]) = some (.bool true) := by decide +kernel
example : tinyAccept (literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) = none := by decide +kernel
example : tinyAccept (literal [0x30, 0x31]) = none := by decide +kernel
example : tinyAccept (literal [0x31, 0x65, 0x34, 0x30, 0x30]) = none := by decide +kernel

#print axioms tinyAccept_sound
#print axioms tiny_sound_of

end Zjson.ParserProof.ModelFused
