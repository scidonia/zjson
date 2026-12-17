/-
# Strict-UTF-8 windows

Three byte facts the refusal classification needs from strict UTF-8: inside a
character's own encoding every byte after the first is a continuation byte, so
an ASCII byte is a character boundary and a span splits there; and a stopping
quote is ASCII, so a body or escape window ending at one agrees with the
whole-document parse.
-/
import Zjson.ParserProof.ModelFused.Statements
import Zjson.ParserProof.ModelFused.Utf8Laws
import Zjson.ParserProof.ModelFused.Utf8Bridge
import Zjson.ParserProof.ModelFused.StringLaws

set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## UInt8 and refusal helpers -/

private theorem uint8_le_toNat {a b : UInt8} (h : a ≤ b) : a.toNat ≤ b.toNat :=
  UInt8.le_iff_toNat_le.mp h

private theorem cont_bounds {x : UInt8} (hlo : 0x80 ≤ x) (hhi : x ≤ 0xBF) :
    0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF := by
  constructor
  · simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hlo
  · simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hhi

private theorem cont_bounds_a0 {x : UInt8} (hlo : 0xA0 ≤ x) (hhi : x ≤ 0xBF) :
    0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF :=
  cont_bounds (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xA0) hlo) hhi

private theorem cont_bounds_90 {x : UInt8} (hlo : 0x90 ≤ x) (hhi : x ≤ 0xBF) :
    0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF :=
  cont_bounds (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0x90) hlo) hhi

private theorem cont_bounds_80_9f {x : UInt8} (hlo : 0x80 ≤ x) (hhi : x ≤ 0x9F) :
    0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF := by
  refine ⟨?_, ?_⟩
  · simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hlo
  · have h : x.toNat ≤ (0x9F : Nat) := by
      simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hhi
    omega

private theorem cont_bounds_80_8f {x : UInt8} (hlo : 0x80 ≤ x) (hhi : x ≤ 0x8F) :
    0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF := by
  refine ⟨?_, ?_⟩
  · simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hlo
  · have h : x.toNat ≤ (0x8F : Nat) := by
      simpa only [UInt8.toNat_ofNat] using uint8_le_toNat hhi
    omega

private theorem step_bad_ne {α : Type} {r s : Refusal} (h : r ≠ s) :
    (.bad r : Step α) ≠ .bad s := by
  intro he
  injection he with hr
  exact h hr

private theorem refusal_unexpectedEnd_ne_badUtf8 {q o : Nat} :
    (⟨RefusalReason.unexpectedEnd, q⟩ : Refusal) ≠ ⟨.badUtf8, o⟩ := by
  intro h
  injection h with hreason _
  cases hreason

private theorem refusal_controlCharacter_ne_badUtf8 {i o : Nat} :
    (⟨RefusalReason.controlCharacter, i⟩ : Refusal) ≠ ⟨.badUtf8, o⟩ := by
  intro h
  injection h with hreason _
  cases hreason

private theorem refusal_noncharacter_ne_badUtf8 {k o : Nat} :
    (⟨RefusalReason.noncharacter, k⟩ : Refusal) ≠ ⟨.badUtf8, o⟩ := by
  intro h
  injection h with hreason _
  cases hreason

private theorem refusal_badEscape_ne_badUtf8 {k o : Nat} :
    (⟨RefusalReason.badEscape, k⟩ : Refusal) ≠ ⟨.badUtf8, o⟩ := by
  intro h
  injection h with hreason _
  cases hreason

private theorem refusal_unpairedSurrogate_ne_badUtf8 {k o : Nat} :
    (⟨RefusalReason.unpairedSurrogate, k⟩ : Refusal) ≠ ⟨.badUtf8, o⟩ := by
  intro h
  injection h with hreason _
  cases hreason


private theorem step_map_bad {α β : Type} {f : α → β} {s : Step α} {r : Refusal}
    (h : Step.map f s = .bad r) : s = .bad r := by
  cases s with
  | done a => rw [Step.map] at h; cases h
  | bad r' => rw [Step.map] at h; injection h with hr; rw [hr]
  | depth o => rw [Step.map] at h; cases h
  | exhausted => rw [Step.map] at h; cases h


/-! ## Interior bytes of one character -/

/-- Beyond its first byte, a character's encoding is continuation bytes: for
`0 < j` inside the character's own byte length, the byte at `j` lies in
`0x80..0xBF`. -/
theorem utf8Char_interior_continuation {b : Bytes} {c : Nat} {r : Bytes}
    (h : Utf8Char b c r) {j : Nat} (hj0 : 0 < j) (hj : j < b.length - r.length)
    {q : UInt8} (hq : b[j]? = some q) :
    0x80 ≤ q.toNat ∧ q.toNat ≤ 0xBF := by
  cases h with
  | one hlt =>
      exfalso
      simp only [ByteString.length_cons] at hj
      omega
  | @two b0 b1 _ h0 h0' h1 h1' =>
      have hw : (b0 +: b1 +: r).length - r.length = 2 := by
        rw [ByteString.length_cons, ByteString.length_cons]
        omega
      rw [hw] at hj
      have hj1 : j = 1 := by omega
      subst hj1
      have hb : (b0 +: b1 +: r)[1]? = some b1 := by
        rw [show (1 : Nat) = 0 + 1 from rfl,
          ByteString.getElem?_cons_succ b0 (b1 +: r) 0,
          ByteString.getElem?_cons_zero]
      rw [hb] at hq
      simp only [Option.some.injEq] at hq
      subst hq
      exact cont_bounds h1 h1'
  | @three₀ b1 b2 _ h1 h1' h2 h2' =>
      have hw : (0xE0 +: b1 +: b2 +: r).length - r.length = 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 := by omega
      rcases hJ with hj1 | hj2
      · subst hj1
        have hb : (0xE0 +: b1 +: b2 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xE0 (b1 +: b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds_a0 h1 h1'
      · subst hj2
        have hb : (0xE0 +: b1 +: b2 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xE0 (b1 +: b2 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
  | @three₁ b0 b1 b2 _ h0 h0' h1 h1' h2 h2' =>
      have hw : (b0 +: b1 +: b2 +: r).length - r.length = 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 := by omega
      rcases hJ with hj1 | hj2
      · subst hj1
        have hb : (b0 +: b1 +: b2 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h1 h1'
      · subst hj2
        have hb : (b0 +: b1 +: b2 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
  | @three₂ b1 b2 _ h1 h1' h2 h2' =>
      have hw : (0xED +: b1 +: b2 +: r).length - r.length = 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 := by omega
      rcases hJ with hj1 | hj2
      · subst hj1
        have hb : (0xED +: b1 +: b2 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xED (b1 +: b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds_80_9f h1 h1'
      · subst hj2
        have hb : (0xED +: b1 +: b2 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xED (b1 +: b2 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
  | @three₃ b0 b1 b2 _ h0 h0' h1 h1' h2 h2' =>
      have hw : (b0 +: b1 +: b2 +: r).length - r.length = 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 := by omega
      rcases hJ with hj1 | hj2
      · subst hj1
        have hb : (b0 +: b1 +: b2 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h1 h1'
      · subst hj2
        have hb : (b0 +: b1 +: b2 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
  | @four₀ b1 b2 b3 _ h1 h1' h2 h2' h3 h3' =>
      have hw : (0xF0 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hJ with hj1 | hj2 | hj3
      · subst hj1
        have hb : (0xF0 +: b1 +: b2 +: b3 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF0 (b1 +: b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds_90 h1 h1'
      · subst hj2
        have hb : (0xF0 +: b1 +: b2 +: b3 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF0 (b1 +: b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
      · subst hj3
        have hb : (0xF0 +: b1 +: b2 +: b3 +: r)[3]? = some b3 := by
          rw [show (3 : Nat) = 2 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF0 (b1 +: b2 +: b3 +: r) 2,
            show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b2 (b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h3 h3'
  | @four₁ b0 b1 b2 b3 _ h0 h0' h1 h1' h2 h2' h3 h3' =>
      have hw : (b0 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hJ with hj1 | hj2 | hj3
      · subst hj1
        have hb : (b0 +: b1 +: b2 +: b3 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h1 h1'
      · subst hj2
        have hb : (b0 +: b1 +: b2 +: b3 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
      · subst hj3
        have hb : (b0 +: b1 +: b2 +: b3 +: r)[3]? = some b3 := by
          rw [show (3 : Nat) = 2 + 1 from rfl,
            ByteString.getElem?_cons_succ b0 (b1 +: b2 +: b3 +: r) 2,
            show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b2 (b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h3 h3'
  | @four₂ b1 b2 b3 _ h1 h1' h2 h2' h3 h3' =>
      have hw : (0xF4 +: b1 +: b2 +: b3 +: r).length - r.length = 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
        omega
      rw [hw] at hj
      have hJ : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hJ with hj1 | hj2 | hj3
      · subst hj1
        have hb : (0xF4 +: b1 +: b2 +: b3 +: r)[1]? = some b1 := by
          rw [show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF4 (b1 +: b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds_80_8f h1 h1'
      · subst hj2
        have hb : (0xF4 +: b1 +: b2 +: b3 +: r)[2]? = some b2 := by
          rw [show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF4 (b1 +: b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h2 h2'
      · subst hj3
        have hb : (0xF4 +: b1 +: b2 +: b3 +: r)[3]? = some b3 := by
          rw [show (3 : Nat) = 2 + 1 from rfl,
            ByteString.getElem?_cons_succ 0xF4 (b1 +: b2 +: b3 +: r) 2,
            show (2 : Nat) = 1 + 1 from rfl,
            ByteString.getElem?_cons_succ b1 (b2 +: b3 +: r) 1,
            show (1 : Nat) = 0 + 1 from rfl,
            ByteString.getElem?_cons_succ b2 (b3 +: r) 0,
            ByteString.getElem?_cons_zero]
        rw [hb] at hq
        simp only [Option.some.injEq] at hq
        subst hq
        exact cont_bounds h3 h3'

/-! ## Splitting a span at an ASCII byte -/

/-- One ASCII byte at the head of a strict span is one character, so the span
continues one byte later. -/
theorem utf8Spans_empty_step {bs : Bytes} {i : Nat} {c : UInt8}
    (hsp : Utf8Spans (bs.drop i) empty) (hget : bs[i]? = some c) (hc : c < 0x80) :
    Utf8Spans (bs.drop (i + 1)) empty := by
  have hi : i < bs.length := length_gt_of_getElem? hget
  rcases utf8Spans_cases hsp with hnil | ⟨b', c', hchar, hrest⟩
  · have hle : bs.length ≤ i := (drop_eq_empty_iff bs i).mp hnil.symm
    omega
  · obtain ⟨w, hw1, hlen, hdrop⟩ := utf8Char_shape hchar
    have hone : utf8Step bs i bs.length = some (c.toNat, 1) :=
      utf8Step_one hget hc hi
    have hstep : utf8Step bs i bs.length = some (c', w) := by
      refine utf8Step_of_utf8Char (k := w) ?_ ?_ ?_
      · rw [hdrop]; exact hchar
      · rw [ByteString.length_drop] at hlen; omega
      · rw [ByteString.length_drop] at hlen; omega
    rw [hone] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨-, hw⟩ := hstep
    have hw' : w = 1 := hw.symm
    subst hw'
    have hdd : (bs.drop i).drop 1 = bs.drop (i + 1) :=
      ByteString.drop_drop bs (i := 1) (j := i)
    rw [← hdrop, hdd] at hrest
    exact hrest

/-- A run of ASCII bytes inside a strict span stays on the span: each byte is
one character, so the parse reaches the far end of the run. -/
private theorem utf8Spans_empty_ascii_run_aux {bs : Bytes} :
    ∀ d, ∀ (i j : Nat), j - i ≤ d →
      Utf8Spans (bs.drop i) empty → i ≤ j →
      (∀ k, i ≤ k → k < j → ∃ b : UInt8, bs[k]? = some b ∧ b < 0x80) →
      Utf8Spans (bs.drop j) empty := by
  intro d
  induction d with
  | zero =>
      intro i j hd hsp hij hall
      have hji : j ≤ i := by omega
      have heq : i = j := by omega
      subst heq
      exact hsp
  | succ d ih =>
      intro i j hd hsp hij hall
      by_cases heq : i = j
      · subst heq
        exact hsp
      · have hlt : i < j := by omega
        obtain ⟨b, hb, hb80⟩ := hall i (Nat.le_refl i) hlt
        have hsp1 : Utf8Spans (bs.drop (i + 1)) empty :=
          utf8Spans_empty_step hsp hb hb80
        have hle : j - (i + 1) ≤ d := by omega
        exact ih (i + 1) j hle hsp1 (by omega)
          (fun k hk1 hkj => hall k (by omega) hkj)

/-- A run of ASCII bytes inside a strict span stays on the span. -/
theorem utf8Spans_empty_ascii_run {bs : Bytes} {i j : Nat}
    (hsp : Utf8Spans (bs.drop i) empty) (hij : i ≤ j)
    (hall : ∀ k, i ≤ k → k < j → ∃ b : UInt8, bs[k]? = some b ∧ b < 0x80) :
    Utf8Spans (bs.drop j) empty :=
  utf8Spans_empty_ascii_run_aux (j - i) i j (Nat.le_refl _) hsp hij hall

/-- An ASCII byte inside a strict span is a character boundary: the bytes before
it are complete characters, and the bytes after it are a span to the same tail. -/
private theorem utf8Spans_ascii_split_aux (m : Nat) :
    ∀ {b r : Bytes}, b.length ≤ m → Utf8Spans b r →
    ∀ (n : Nat) (q : UInt8), n ≤ b.length - r.length → b[n]? = some q → q < 0x80 →
      (∃ cs, Utf8Reads (b.take n) cs) ∧ Utf8Spans (b.drop n) r := by
  induction m with
  | zero =>
      intro b r hb h n q hn hget hq
      have hblen : b.length = 0 := by omega
      have hlt : n < b.length := length_gt_of_getElem? hget
      omega
  | succ m ih =>
      intro b r hb h n q hn hget hq
      rcases utf8Spans_cases h with hnil | ⟨b', c, hchar, hrest⟩
      · rw [hnil] at hn ⊢
        have hn0 : n = 0 := by
          simp only [Nat.sub_self] at hn
          omega
        subst hn0
        refine ⟨?_, ?_⟩
        · exact ⟨[], by simpa [ByteString.take_zero] using Utf8Reads.nil⟩
        · simpa [ByteString.drop_zero] using Utf8Spans.nil b
      · obtain ⟨w, hw1, hlen, hdrop⟩ := utf8Char_shape hchar
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨?_, ?_⟩
          · exact ⟨[], by simpa [ByteString.take_zero] using Utf8Reads.nil⟩
          · simpa [ByteString.drop_zero] using Utf8Spans.char hchar hrest
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          by_cases hnw : n < w
          · exfalso
            have hcase : n < b.length - b'.length := by
              rw [hlen]; omega
            have hcont := utf8Char_interior_continuation hchar hnpos hcase hget
            have hqnat : q.toNat < 0x80 := by
              simpa only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] using hq
            omega
          · have hwn : w ≤ n := by omega
            have hget' : b'[n - w]? = some q := by
              rw [← hdrop, ByteString.getElem?_drop, Nat.add_sub_of_le hwn]
              exact hget
            have hn' : n - w ≤ b'.length - r.length := by
              rw [hlen] at hn
              have hle := utf8Spans_rest_le hrest
              omega
            have hb' : b'.length ≤ m := by
              have := utf8Char_length hchar
              omega
            obtain ⟨⟨cs, hreads⟩, hspan⟩ := ih hb' hrest (n - w) q hn' hget' hq
            refine ⟨⟨c :: cs, ?_⟩, ?_⟩
            · have htake := utf8Char_take hchar w n hlen hwn
              have hwindow : (b.take n).drop w = b'.take (n - w) := by
                rw [take_drop_window b hwn, hdrop]
              refine Utf8Reads.cons (rest := (b.take n).drop w) ?_ ?_
              · exact htake
              · rw [hwindow]; exact hreads
            · have hdn : b.drop n = b'.drop (n - w) := by
                rw [← hdrop, ByteString.drop_drop, Nat.add_sub_of_le hwn]
              rwa [hdn]

/-- From a strict span, an ASCII byte at a position inside the span is a
character boundary: the prefix reads as complete characters and the suffix is a
span to the same tail. -/
theorem utf8Spans_ascii_split {b r : Bytes} (h : Utf8Spans b r)
    (n : Nat) (q : UInt8) (hn : n ≤ b.length - r.length) (hget : b[n]? = some q)
    (hq : q < 0x80) :
    (∃ cs, Utf8Reads (b.take n) cs) ∧ Utf8Spans (b.drop n) r :=
  utf8Spans_ascii_split_aux b.length (Nat.le_refl _) h n q hn hget hq

/-! ## The one-character step at a boundary -/

/-- At a character boundary inside the document, the whole-document step is a
character: the boundary's span starts with one. -/
private theorem utf8Spans_step_of_lt {bs : Bytes} {i : Nat}
    (hsp : Utf8Spans (bs.drop i) empty) (hi : i < bs.length) :
    ∃ (c k : Nat), utf8Step bs i bs.length = some (c, k) ∧ 1 ≤ k ∧
      Utf8Spans (bs.drop (i + k)) empty := by
  rcases utf8Spans_cases hsp with hnil | ⟨b', c, hchar, hrest⟩
  · have hle : bs.length ≤ i := (drop_eq_empty_iff bs i).mp hnil.symm
    omega
  · obtain ⟨w, hw1, hlen, hdrop⟩ := utf8Char_shape hchar
    have hstep : utf8Step bs i bs.length = some (c, w) := by
      refine utf8Step_of_utf8Char (k := w) ?_ ?_ ?_
      · rw [hdrop]; exact hchar
      · rw [ByteString.length_drop] at hlen; omega
      · rw [ByteString.length_drop] at hlen; omega
    refine ⟨c, w, hstep, hw1, ?_⟩
    have hdd : (bs.drop i).drop w = bs.drop (i + w) :=
      ByteString.drop_drop bs (i := w) (j := i)
    rw [← hdrop, hdd] at hrest
    exact hrest

/-- A stopping quote cannot be a continuation byte, so the character starting at
a boundary ends at or before it: the windowed step equals the whole-document
step. -/
theorem utf8Step_eq_of_ascii_stop {bs : Bytes} {i to : Nat} {q : UInt8}
    (hsp : Utf8Spans (bs.drop i) empty) (hlt : i < to)
    (hget : bs[to]? = some q) (hq : q < 0x80) :
    utf8Step bs i to = utf8Step bs i bs.length := by
  have htolen : to < bs.length := length_gt_of_getElem? hget
  rcases utf8Spans_cases hsp with hnil | ⟨b', c, hchar, hrest⟩
  · have hle : bs.length ≤ i := (drop_eq_empty_iff bs i).mp hnil.symm
    omega
  · obtain ⟨w, hw1, hlen, hdrop⟩ := utf8Char_shape hchar
    have hwle : w ≤ to - i := by
      by_cases hcon : w ≤ to - i
      · exact hcon
      · exfalso
        have hltw : to - i < w := by omega
        have hpos : 0 < to - i := by omega
        have hcase : to - i < (bs.drop i).length - b'.length := by
          rw [hlen]; omega
        have hget' : (bs.drop i)[to - i]? = some q := by
          rw [ByteString.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          exact hget
        have hcont := utf8Char_interior_continuation hchar hpos hcase hget'
        have hqnat : q.toNat < 0x80 := by
          simpa only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] using hq
        omega
    have hstop : i + w ≤ to := by omega
    have hlen2 : i + w ≤ bs.length := by
      have hld := ByteString.length_drop bs i
      omega
    have hstep_to : utf8Step bs i to = some (c, w) := by
      refine utf8Step_of_utf8Char (k := w) ?_ hstop hlen2
      rw [hdrop]; exact hchar
    have hstep_len : utf8Step bs i bs.length = some (c, w) := by
      refine utf8Step_of_utf8Char (k := w) ?_ hlen2 hlen2
      rw [hdrop]; exact hchar
    rw [hstep_to, hstep_len]

/-! ## The body window -/

/-- Under strict UTF-8, a body that starts at a character boundary and stops at
an ASCII quote decodes. -/
theorem decodeBody_ne_none_of_strictUtf8_quote_boundary {bs : Bytes} {lo to : Nat}
    (_hs : strictUtf8 bs = true) (hlo : Utf8Spans (bs.drop lo) empty)
    (hto : bs[to]? = some 0x22) :
    decodeBody bs lo to ≠ none := by
  intro hnone
  have htolen : to < bs.length := length_gt_of_getElem? hto
  by_cases hle : to ≤ lo
  · have h0 : to - lo = 0 := Nat.sub_eq_zero_of_le hle
    unfold decodeBody at hnone
    rw [h0] at hnone
    unfold decodeBodyFrom at hnone
    rw [if_pos hle] at hnone
    cases hnone
  · have hlt : lo < to := by omega
    have hget : (bs.drop lo)[to - lo]? = some 0x22 := by
      rw [ByteString.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      exact hto
    have hbound : to - lo ≤ (bs.drop lo).length - empty.length := by
      rw [ByteString.length_drop, ByteString.length_empty]
      omega
    obtain ⟨⟨cs, hreads⟩, -⟩ :=
      utf8Spans_ascii_split hlo (to - lo) 0x22 hbound hget (by decide)
    have hdecode : decodeBody bs lo to = some cs :=
      (decodeBody_spec_fixed bs lo to cs (Nat.le_of_lt htolen)).mpr hreads
    rw [hdecode] at hnone
    cases hnone

/-- The body after an opening quote decodes: the quote is a character boundary
and the closing quote is ASCII, so no character is cut. -/
theorem decodeBody_ne_none_of_strictUtf8_quote {bs : Bytes} {q to : Nat}
    (hs : strictUtf8 bs = true) (hq : bs[q]? = some 0x22) (hto : bs[to]? = some 0x22) :
    decodeBody bs (q + 1) to ≠ none := by
  have hchars : Utf8Spans bs empty := (strictUtf8_iff_holds bs).mp hs
  have hqle : q ≤ bs.length - empty.length := by
    rw [ByteString.length_empty]
    have := length_gt_of_getElem? hq
    omega
  obtain ⟨-, hspq⟩ := utf8Spans_ascii_split hchars q 0x22 hqle hq (by decide)
  have hsp1 : Utf8Spans (bs.drop (q + 1)) empty :=
    utf8Spans_empty_step hspq hq (by decide)
  exact decodeBody_ne_none_of_strictUtf8_quote_boundary hs hsp1 hto

/-! ## The escape window -/

/-- The hex-digit scan never reports a `badUtf8` refusal. -/
private theorem hex4At_ne_badUtf8 (bs : Bytes) (q qpos o : Nat) :
    ∀ (k cp idx : Nat), hex4At bs q qpos k cp idx ≠ .bad ⟨.badUtf8, o⟩ := by
  intro k
  induction k with
  | zero =>
      intro cp idx h
      unfold hex4At at h
      cases h
  | succ k ih =>
      intro cp idx h
      unfold hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · exact step_bad_ne (refusal_badEscape_ne_badUtf8) h
      · exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h

/-- The low-surrogate hex-digit scan never reports a `badUtf8` refusal. -/
private theorem hex4LowAt_ne_badUtf8 (bs : Bytes) (q qpos o : Nat) :
    ∀ (k lo idx : Nat), hex4LowAt bs q qpos k lo idx ≠ .bad ⟨.badUtf8, o⟩ := by
  intro k
  induction k with
  | zero =>
      intro lo idx h
      unfold hex4LowAt at h
      cases h
  | succ k ih =>
      intro lo idx h
      unfold hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · exact step_bad_ne (refusal_unpairedSurrogate_ne_badUtf8) h
      · exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h

/-- One escape never reports a `badUtf8` refusal. -/
private theorem escapeAt_ne_badUtf8 (bs : Bytes) (q qpos : Nat) (e : UInt8) (o : Nat) :
    escapeAt bs q qpos e ≠ .bad ⟨.badUtf8, o⟩ := by
  intro h
  unfold escapeAt at h
  cases he : EscVal e with
  | some c =>
      rw [he] at h
      dsimp only at h
      cases h
  | none =>
      rw [he] at h
      dsimp only at h
      by_cases he75 : e = 0x75
      · rw [if_pos he75] at h
        cases hx : hex4At bs q qpos 4 0 (qpos + 2) with
        | done p =>
            obtain ⟨cp, next⟩ := p
            rw [hx] at h
            dsimp only at h
            by_cases hsur : (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)
            · rw [if_pos hsur] at h
              by_cases hdc : 0xDC00 ≤ cp
              · rw [if_pos hdc] at h
                exact step_bad_ne (refusal_unpairedSurrogate_ne_badUtf8) h
              · rw [if_neg hdc] at h
                cases hb1 : bs[next]? with
                | none =>
                    rw [hb1] at h
                    dsimp only at h
                    exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h
                | some b1 =>
                    rw [hb1] at h
                    dsimp only at h
                    by_cases hb1ne : b1 ≠ 0x5C
                    · rw [if_pos hb1ne] at h
                      exact step_bad_ne (refusal_unpairedSurrogate_ne_badUtf8) h
                    · rw [if_neg hb1ne] at h
                      cases hb2 : bs[next + 1]? with
                      | none =>
                          rw [hb2] at h
                          dsimp only at h
                          exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h
                      | some b2 =>
                          rw [hb2] at h
                          dsimp only at h
                          by_cases hb2ne : b2 ≠ 0x75
                          · rw [if_pos hb2ne] at h
                            exact step_bad_ne (refusal_unpairedSurrogate_ne_badUtf8) h
                          · rw [if_neg hb2ne] at h
                            cases hy : hex4LowAt bs q qpos 4 0 (next + 2) with
                            | done p2 =>
                                obtain ⟨lo, next2⟩ := p2
                                rw [hy] at h
                                dsimp only at h
                                by_cases hrng : (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
                                · rw [if_pos hrng] at h
                                  by_cases hnc : IsNoncharacter
                                      (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                  · rw [if_pos hnc] at h
                                    exact step_bad_ne (refusal_noncharacter_ne_badUtf8) h
                                  · rw [if_neg hnc] at h
                                    cases h
                                · rw [if_neg hrng] at h
                                  exact step_bad_ne (refusal_unpairedSurrogate_ne_badUtf8) h
                            | bad r =>
                                rw [hy] at h
                                dsimp only at h
                                have hbad : hex4LowAt bs q qpos 4 0 (next + 2) =
                                    .bad ⟨.badUtf8, o⟩ := by
                                  rw [hy]; exact h
                                exact absurd hbad
                                  (hex4LowAt_ne_badUtf8 bs q qpos o 4 0 (next + 2))
                            | depth o' => rw [hy] at h; dsimp only at h; cases h
                            | exhausted => rw [hy] at h; dsimp only at h; cases h
            · rw [if_neg hsur] at h
              by_cases hnc : IsNoncharacter cp = true
              · rw [if_pos hnc] at h
                exact step_bad_ne (refusal_noncharacter_ne_badUtf8) h
              · rw [if_neg hnc] at h
                cases h
        | bad r =>
            rw [hx] at h
            dsimp only at h
            have hbad : hex4At bs q qpos 4 0 (qpos + 2) = .bad ⟨.badUtf8, o⟩ := by
              rw [hx]; exact h
            exact absurd hbad (hex4At_ne_badUtf8 bs q qpos o 4 0 (qpos + 2))
        | depth o' => rw [hx] at h; dsimp only at h; cases h
        | exhausted => rw [hx] at h; dsimp only at h; cases h
      · rw [if_neg he75] at h
        exact step_bad_ne (refusal_badEscape_ne_badUtf8) h

/-- A successful escape consumes only ASCII bytes, so it stays on the character
boundary its start was on. -/
private theorem escapeAt_done_spans {bs : Bytes} {i q : Nat} {e : UInt8} {cp next : Nat}
    (hsp : Utf8Spans (bs.drop i) empty) (hb0 : bs[i]? = some 0x5C)
    (hb1 : bs[i + 1]? = some e)
    (hes : escapeAt bs q i e = .done (cp, next)) :
    Utf8Spans (bs.drop next) empty := by
  rcases escapeAt_done_inv hes with ⟨c', hev, -, hnext⟩ | ⟨he75, hcase⟩
  · subst hnext
    refine utf8Spans_empty_ascii_run hsp (by omega) ?_
    intro k hk0 hk2
    have hk : k = i ∨ k = i + 1 := by omega
    rcases hk with rfl | rfl
    · exact ⟨0x5C, hb0, by decide⟩
    · exact ⟨e, hb1, escVal_lt hev⟩
  · have hb1' : bs[i + 1]? = some 0x75 := by rw [he75] at hb1; exact hb1
    rcases hcase with hexU | hexPair
    · obtain ⟨h0, h1, h2, h3, hb2, hb3, hb4, hb5, hHex, -, -, hnext⟩ := hexU
      subst hnext
      obtain ⟨e0, e1, e2, e3⟩ := hex4_lt hHex
      refine utf8Spans_empty_ascii_run hsp (by omega) ?_
      intro k hk0 hk6
      have hk : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5 := by
        omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0x5C, hb0, by decide⟩
      · exact ⟨0x75, hb1', by decide⟩
      · exact ⟨h0, hb2, e0⟩
      · exact ⟨h1, hb3, e1⟩
      · exact ⟨h2, hb4, e2⟩
      · exact ⟨h3, hb5, e3⟩
    · obtain ⟨h0, h1, h2, h3, l0, l1, l2, l3, hi, lo, hb2, hb3, hb4, hb5,
        hb6, hb7, hb8, hb9, hb10, hb11, hHex, hHex2, -, -, -, -, -, -, hnext⟩ := hexPair
      subst hnext
      obtain ⟨e0, e1, e2, e3⟩ := hex4_lt hHex
      obtain ⟨f0, f1, f2, f3⟩ := hex4_lt hHex2
      refine utf8Spans_empty_ascii_run hsp (by omega) ?_
      intro k hk0 hk12
      have hk : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5 ∨
          k = i + 6 ∨ k = i + 7 ∨ k = i + 8 ∨ k = i + 9 ∨ k = i + 10 ∨ k = i + 11 := by
        omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0x5C, hb0, by decide⟩
      · exact ⟨0x75, hb1', by decide⟩
      · exact ⟨h0, hb2, e0⟩
      · exact ⟨h1, hb3, e1⟩
      · exact ⟨h2, hb4, e2⟩
      · exact ⟨h3, hb5, e3⟩
      · exact ⟨0x5C, hb6, by decide⟩
      · exact ⟨0x75, hb7, by decide⟩
      · exact ⟨l0, hb8, f0⟩
      · exact ⟨l1, hb9, f1⟩
      · exact ⟨l2, hb10, f2⟩
      · exact ⟨l3, hb11, f3⟩

/-- Under strict UTF-8, an escape scan that runs backwards from a character
boundary and stops at a quote never reports `badUtf8`. -/
theorem decodeEscapedFrom_ne_badUtf8 {bs : Bytes} {q close : Nat}
    (hs : strictUtf8 bs = true) (hclose : bs[close]? = some 0x22) :
    ∀ (i fuel : Nat), Utf8Spans (bs.drop i) empty →
      ∀ o : Nat, decodeEscapedFrom bs q close i fuel ≠ .bad ⟨.badUtf8, o⟩ := by
  have hchars : Utf8Spans bs empty := (strictUtf8_iff_holds bs).mp hs
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro hsp o h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h
  | succ f ih =>
      intro hsp o h
      unfold decodeEscapedFrom at h
      by_cases hic : i ≥ close
      · rw [if_pos hic] at h
        cases h
      · rw [if_neg hic] at h
        have hilt : i < close := by omega
        have hilen : i < bs.length := by
          have := length_gt_of_getElem? hclose
          omega
        cases hbi : bs[i]? with
        | none =>
            rw [hbi] at h
            dsimp only at h
            exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h
        | some c0 =>
            rw [hbi] at h
            dsimp only at h
            by_cases hc0 : c0 < 0x20
            · rw [if_pos hc0] at h
              exact step_bad_ne (refusal_controlCharacter_ne_badUtf8) h
            · rw [if_neg hc0] at h
              by_cases hbsl : c0 = 0x5C
              · rw [if_pos hbsl] at h
                have hb0 : bs[i]? = some 0x5C := by rw [hbsl] at hbi; exact hbi
                cases hbi1 : bs[i + 1]? with
                | none =>
                    rw [hbi1] at h
                    dsimp only at h
                    exact step_bad_ne (refusal_unexpectedEnd_ne_badUtf8) h
                | some e =>
                    rw [hbi1] at h
                    dsimp only at h
                    cases hes : escapeAt bs q i e with
                    | done p =>
                        obtain ⟨cp, next⟩ := p
                        rw [hes] at h
                        dsimp only at h
                        have hrec : decodeEscapedFrom bs q close next f =
                            .bad ⟨.badUtf8, o⟩ := step_map_bad h
                        have hspnext : Utf8Spans (bs.drop next) empty :=
                          escapeAt_done_spans hsp hb0 hbi1 hes
                        exact ih next hspnext o hrec
                    | bad r =>
                        rw [hes] at h
                        dsimp only at h
                        injection h with hr
                        rw [hr] at hes
                        exact absurd hes (escapeAt_ne_badUtf8 bs q i e o)
                    | depth o' => rw [hes] at h; dsimp only at h; cases h
                    | exhausted => rw [hes] at h; dsimp only at h; cases h
              · rw [if_neg hbsl] at h
                by_cases hlt80 : c0 < 0x80
                · rw [if_pos hlt80] at h
                  have hrec : decodeEscapedFrom bs q close (i + 1) f =
                      .bad ⟨.badUtf8, o⟩ := step_map_bad h
                  have hsp1 : Utf8Spans (bs.drop (i + 1)) empty :=
                    utf8Spans_empty_step hsp hbi hlt80
                  exact ih (i + 1) hsp1 o hrec
                · rw [if_neg hlt80] at h
                  obtain ⟨c', k', hstep, hk1, hspk⟩ := utf8Spans_step_of_lt hsp hilen
                  have heq : utf8Step bs i close = utf8Step bs i bs.length :=
                    utf8Step_eq_of_ascii_stop hsp hilt hclose (by decide)
                  rw [heq] at h
                  rw [hstep] at h
                  dsimp only at h
                  have hrec : decodeEscapedFrom bs q close (i + k') f =
                      .bad ⟨.badUtf8, o⟩ := step_map_bad h
                  exact ih (i + k') hspk o hrec

/-- Under strict UTF-8 and a closing quote, the escape-body decoder never reports
`badUtf8`: the body after the opening quote is a boundary, and every window it
walks stops at the closing quote. -/
theorem decodeEscaped_ne_badUtf8 {bs : Bytes} {q close : Nat}
    (hs : strictUtf8 bs = true) (hq : bs[q]? = some 0x22) (hclose : bs[close]? = some 0x22) :
    ∀ o : Nat, decodeEscaped bs q (q + 1) close ≠ .bad ⟨.badUtf8, o⟩ := by
  have hchars : Utf8Spans bs empty := (strictUtf8_iff_holds bs).mp hs
  have hqle : q ≤ bs.length - empty.length := by
    rw [ByteString.length_empty]
    have := length_gt_of_getElem? hq
    omega
  obtain ⟨-, hspq⟩ := utf8Spans_ascii_split hchars q 0x22 hqle hq (by decide)
  have hsp1 : Utf8Spans (bs.drop (q + 1)) empty :=
    utf8Spans_empty_step hspq hq (by decide)
  intro o h
  unfold decodeEscaped at h
  cases hde : decodeEscapedFrom bs q close (q + 1) (close - (q + 1)) with
  | done cs =>
      rw [hde] at h
      dsimp only at h
      cases hbn : bodyNonchar bs (q + 1) close with
      | some k =>
          rw [hbn] at h
          dsimp only at h
          exact step_bad_ne (refusal_noncharacter_ne_badUtf8) h
      | none =>
          rw [hbn] at h
          dsimp only at h
          cases h
  | bad r =>
      rw [hde] at h
      dsimp only at h
      injection h with hr
      rw [hr] at hde
      exact absurd hde (decodeEscapedFrom_ne_badUtf8 hs hclose (q + 1) (close - (q + 1))
        hsp1 o)
  | depth o' => rw [hde] at h; dsimp only at h; cases h
  | exhausted => rw [hde] at h; dsimp only at h; cases h

/-! ## Witnesses -/

/-- A two-byte character's second byte is a continuation byte. -/
example : 0x80 ≤ (0xA9 : UInt8).toNat ∧ (0xA9 : UInt8).toNat ≤ 0xBF :=
  utf8Char_interior_continuation (b := 0xC3 +: 0xA9 +: ByteString.empty) (c := 0xE9)
    (r := ByteString.empty) (j := 1) (q := 0xA9)
    (Utf8Char.two (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

/-- The body after the opening quote of `"é"` decodes. -/
example : decodeBody (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 1 3 = some [0xE9] := by
  decide +kernel

example : decodeBody (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 1 3 ≠ none :=
  decodeBody_ne_none_of_strictUtf8_quote (q := 0) (to := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A body start is a character boundary, not merely inside the document: the
same document read from the continuation byte of `é` decodes to nothing. -/
example : strictUtf8 (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) = true ∧
    (ByteString.literal [0x22, 0xC3, 0xA9, 0x22])[3]? = some 0x22 ∧
    decodeBody (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 2 3 = none := by
  decide +kernel

#print axioms utf8Char_interior_continuation
#print axioms utf8Spans_ascii_split
#print axioms utf8Step_eq_of_ascii_stop
#print axioms decodeBody_ne_none_of_strictUtf8_quote_boundary
#print axioms decodeBody_ne_none_of_strictUtf8_quote
#print axioms decodeEscapedFrom_ne_badUtf8
#print axioms decodeEscaped_ne_badUtf8

end Zjson.ParserProof.ModelFused
