/-
# The grammar-to-UTF-8 bridge

Every document the strict grammar derives is strict UTF-8.  The strict grammar
of `ModelFused.Statements` reads bytes as code points in exactly the places
RFC 3629's `UTF8-octets` admits them: a string's raw character is one
`Utf8Char`, and every other byte a production consumes — whitespace, digits and
number punctuation, the literal and structural bytes, and the bytes of the
escape forms — is ASCII, hence a one-byte `Utf8Char`.  The unpaired-surrogate
escape is the one clause the strict mode never derives.

The two top theorems are `strictText_utf8` (the grammar's document is
`Utf8Chars`) and `strictUtf8_of_strictText` (the byte decision agrees with it,
through `Utf8Laws.strictUtf8_iff_holds`).  The value recursion is proved by
strong induction on the bytes remaining, mirroring the shape of
`CompleteLaws.grammar_le`: a container body starts strictly past its opening
bracket, so the recursive calls live at a smaller remaining-input measure.
-/
import Zjson.ParserProof.ModelFused.Statements
import Zjson.ParserProof.ModelFused.Utf8Laws

set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## Span algebra -/

/-- Two spans compose. -/
theorem utf8Spans_trans {b m t : Bytes} (h1 : Utf8Spans b m) (h2 : Utf8Spans m t) :
    Utf8Spans b t := by
  revert h2
  induction h1 with
  | nil => intro h2; exact h2
  | char hc hr ih => intro h2; exact Utf8Spans.char hc (ih h2)

/-- Three spans compose. -/
theorem utf8Spans_trans3 {a b c d : Bytes} (h1 : Utf8Spans a b) (h2 : Utf8Spans b c)
    (h3 : Utf8Spans c d) : Utf8Spans a d :=
  utf8Spans_trans h1 (utf8Spans_trans h2 h3)

/-- Four spans compose. -/
theorem utf8Spans_trans4 {a b c d e : Bytes} (h1 : Utf8Spans a b) (h2 : Utf8Spans b c)
    (h3 : Utf8Spans c d) (h4 : Utf8Spans d e) : Utf8Spans a e :=
  utf8Spans_trans h1 (utf8Spans_trans h2 (utf8Spans_trans h3 h4))

/-- A character consumes at least one byte. -/
theorem utf8Char_length {b : Bytes} {c : Nat} {r : Bytes} (h : Utf8Char b c r) :
    r.length + 1 ≤ b.length := by
  cases h with
  | one hb => simp only [ByteString.length_cons]; omega
  | two h0 h0' h1 h1' => simp only [ByteString.length_cons]; omega
  | three₀ h1 h1' h2 h2' => simp only [ByteString.length_cons]; omega
  | three₁ h0 h0' h1 h1' h2 h2' => simp only [ByteString.length_cons]; omega
  | three₂ h1 h1' h2 h2' => simp only [ByteString.length_cons]; omega
  | three₃ h0 h0' h1 h1' h2 h2' => simp only [ByteString.length_cons]; omega
  | four₀ h1 h1' h2 h2' h3 h3' => simp only [ByteString.length_cons]; omega
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' => simp only [ByteString.length_cons]; omega
  | four₂ h1 h1' h2 h2' h3 h3' => simp only [ByteString.length_cons]; omega

/-- A span's tail is no longer than its head. -/
theorem utf8Spans_rest_le {b rest : Bytes} (h : Utf8Spans b rest) :
    rest.length ≤ b.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | char hc hr ih =>
      have := utf8Char_length hc
      omega

/-- Ascii bytes over a whole string are a span to nothing. -/
theorem utf8Spans_literal_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 0x80) :
    Utf8Spans (ByteString.literal l) empty := by
  induction l with
  | nil => exact Utf8Spans.nil empty
  | cons b rest ih =>
      rw [ByteString.literal_cons]
      exact Utf8Spans.char (Utf8Char.one (h b (by simp)))
        (ih (fun c hc => h c (by simp [hc])))

/-- A character followed, in its own encoding, by more bytes extends a span. -/
theorem utf8Char_append {b : Bytes} {c : Nat} {b' : Bytes} {r : Bytes}
    (h : Utf8Char b c b') (hr : Utf8Spans (b' ++ r) r) : Utf8Spans (b ++ r) r := by
  cases h with
  | one hb =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.one hb) hr
  | two h0 h0' h1 h1' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.two h0 h0' h1 h1') hr
  | three₀ h1 h1' h2 h2' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.three₀ h1 h1' h2 h2') hr
  | three₁ h0 h0' h1 h1' h2 h2' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.three₁ h0 h0' h1 h1' h2 h2') hr
  | three₂ h1 h1' h2 h2' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.three₂ h1 h1' h2 h2') hr
  | three₃ h0 h0' h1 h1' h2 h2' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.three₃ h0 h0' h1 h1' h2 h2') hr
  | four₀ h1 h1' h2 h2' h3 h3' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.four₀ h1 h1' h2 h2' h3 h3') hr
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3') hr
  | four₂ h1 h1' h2 h2' h3 h3' =>
      simp only [ByteString.cons_append]
      exact Utf8Spans.char (Utf8Char.four₂ h1 h1' h2 h2' h3 h3') hr

/-- A span to nothing extends into any suffix. -/
theorem utf8Spans_append {p r : Bytes} (h : Utf8Spans p empty) :
    Utf8Spans (p ++ r) r := by
  have key : ∀ {p t : Bytes}, Utf8Spans p t → t = empty → Utf8Spans (p ++ r) r := by
    intro p t hs
    induction hs with
    | nil u =>
        intro hu
        subst hu
        rw [ByteString.empty_append]
        exact Utf8Spans.nil r
    | char hc hr ih =>
        intro ht
        exact utf8Char_append hc (ih ht)
  exact key h rfl

/-- A string is its taken prefix followed by its drop. -/
theorem eq_append_drop_of_take_eq {r p : Bytes} {n : Nat} (h : r.take n = p) :
    r = p ++ r.drop n := by
  calc r = r.take n ++ r.drop n := (ByteString.take_append_drop r n).symm
    _ = p ++ r.drop n := by rw [h]

/-- A checked literal prefix is a span from its start to its end. -/
theorem hasPrefix_utf8Spans {bs : Bytes} {i : Nat} {l : List UInt8}
    (h : HasPrefix bs i (ByteString.literal l)) (ha : ∀ b ∈ l, b < 0x80) :
    Utf8Spans (bs.drop i) (bs.drop (i + (ByteString.literal l).length)) := by
  unfold HasPrefix at h
  have heq : bs.drop i =
      ByteString.literal l ++ (bs.drop i).drop (ByteString.literal l).length :=
    eq_append_drop_of_take_eq h
  rw [← ByteString.drop_drop]
  have h2 : Utf8Spans (ByteString.literal l ++ (bs.drop i).drop (ByteString.literal l).length)
      ((bs.drop i).drop (ByteString.literal l).length) :=
    utf8Spans_append (utf8Spans_literal_ascii l ha)
  rwa [← heq] at h2

/-- One ASCII byte is a span of length one. -/
theorem utf8Spans_single {bs : Bytes} {k : Nat} {b : UInt8}
    (hb : bs[k]? = some b) (hlt : b < 0x80) :
    Utf8Spans (bs.drop k) (bs.drop (k + 1)) := by
  have hd := ByteString.drop_eq_getElem_cons (bs := bs) (i := k) (a := b) hb
  rw [hd]
  exact Utf8Spans.char (Utf8Char.one hlt) (Utf8Spans.nil _)

/-- An ASCII byte extends a span. -/
theorem utf8Spans_cons_ascii {b : UInt8} {r t : Bytes} (hb : b < 0x80)
    (hr : Utf8Spans r t) : Utf8Spans (b +: r) t :=
  Utf8Spans.char (Utf8Char.one hb) hr

/-! ## Byte bounds for the grammar's ASCII bytes -/

/-- Whitespace is ASCII. -/
theorem isSpaceB_lt {b : UInt8} (h : IsSpaceB b = true) : b < 0x80 := by
  have hb : b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D := by
    simpa only [IsSpaceB, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h
  rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- A digit is ASCII. -/
theorem isDigitB_lt {b : UInt8} (h : IsDigitB b = true) : b < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt]
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h80]
  simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [UInt8.le_iff_toNat_le] at h1 h2
  have e30 : (0x30 : UInt8).toNat = 48 := by decide
  have e39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [e30] at h1
  rw [e39] at h2
  omega

/-- A short escape's byte is ASCII. -/
theorem escVal_lt {e : UInt8} {c : Nat} (h : EscVal e = some c) : e < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt]
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h80]
  unfold EscVal at h
  split at h <;>
    (first
      | (simp_all only [Option.some.injEq]; subst_vars; decide)
      | simp_all)

/-- A hex digit is ASCII. -/
theorem hexVal_lt {b : UInt8} {v : Nat} (h : HexVal b = some v) : b < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt]
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h80]
  unfold HexVal at h
  split at h
  · rename_i hd
    simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.toNat_ofNat] at hd
    omega
  · rename_i hd
    split at h
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        UInt8.toNat_ofNat] at hu
      omega
    · split at h
      · rename_i hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          UInt8.toNat_ofNat] at hl
        omega
      · simp at h

/-- The four hex digits of a `\u` escape are ASCII. -/
theorem hex4_lt {h0 h1 h2 h3 : UInt8} {c : Nat} (h : Hex4 h0 h1 h2 h3 = some c) :
    h0 < 0x80 ∧ h1 < 0x80 ∧ h2 < 0x80 ∧ h3 < 0x80 := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w hx hy hz hw
    exact ⟨hexVal_lt hx, hexVal_lt hy, hexVal_lt hz, hexVal_lt hw⟩
  · simp at h

/-! ## The whitespace run is a `ws` range -/

/-- Every byte of the leading whitespace run is whitespace. -/
theorem spaceRun_all (bs : Bytes) (k : Nat) (b : UInt8)
    (hk : k < spaceRun bs) (hget : bs[k]? = some b) : IsSpaceB b = true := by
  revert k b
  refine ByteString.induction_on
    (C := fun bs => ∀ (k : Nat) (b : UInt8), k < spaceRun bs → bs[k]? = some b →
      IsSpaceB b = true) bs ?_ ?_
  · intro k b hk _
    rw [spaceRun_empty] at hk
    omega
  · intro a rest ih k b hk hget
    rw [spaceRun_cons] at hk
    split at hk
    · rename_i ha
      cases k with
      | zero =>
          rw [ByteString.getElem?_cons_zero] at hget
          injection hget with hb
          subst hb
          exact ha
      | succ k =>
          rw [ByteString.getElem?_cons_succ] at hget
          exact ih k b (by omega) hget
    · omega

/-- The leading whitespace run is a `ws` range. -/
theorem spaceRun_space (bs : Bytes) : SpaceAt bs 0 (spaceRun bs) := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro k b _ hk hget
  exact spaceRun_all bs k b hk hget

/-- A whitespace range in a dropped list is the same range shifted by the drop. -/
theorem spaceAt_drop {bs : Bytes} {i j : Nat} (h : SpaceAt (bs.drop i) 0 j) :
    SpaceAt bs i (i + j) := by
  obtain ⟨_, hall⟩ := h
  refine ⟨by omega, ?_⟩
  intro k b hi hk hget
  have hbase : i + (k - i) = k := Nat.add_sub_of_le hi
  have hget' : (bs.drop i)[k - i]? = some b := by
    rw [ByteString.getElem?_drop, hbase]
    exact hget
  have hlt : k - i < j := by
    rw [← hbase] at hk
    exact Nat.lt_of_add_lt_add_left hk
  show IsSpaceB b = true
  exact hall (k - i) b (Nat.zero_le _) hlt hget'

/-- The skipped range is whitespace. -/
theorem skipFrom_space (bs : Bytes) (i : Nat) : SpaceAt bs i (skipFrom bs i) := by
  rw [skipFrom_def]
  exact spaceAt_drop (spaceRun_space (bs.drop i))

/-- The skip never moves backwards. -/
theorem skipFrom_ge (bs : Bytes) (i : Nat) : i ≤ skipFrom bs i := by
  rw [skipFrom_def]
  omega

/-- A whitespace range is a span: every byte in it is a one-byte character. -/
theorem spaceAt_utf8Spans_aux (bs : Bytes) :
    ∀ n, ∀ (i j : Nat), j - i ≤ n → SpaceAt bs i j →
      Utf8Spans (bs.drop i) (bs.drop j) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hle hsp
    by_cases hij : i = j
    · subst hij
      exact Utf8Spans.nil (bs.drop i)
    · have hlt : i < j := by have := hsp.1; omega
      by_cases hiL : i < bs.length
      · have hget : bs[i]? = some bs[i] := ByteString.getElem?_eq_getElem hiL
        have hspace : IsSpaceB (bs[i]) = true :=
          hsp.2 i (bs[i]) (Nat.le_refl i) hlt hget
        have hb80 : bs[i] < 0x80 := isSpaceB_lt hspace
        have hd : bs.drop i = bs[i] +: bs.drop (i + 1) :=
          ByteString.drop_eq_getElem_cons hget
        have hsp' : SpaceAt bs (i + 1) j :=
          ⟨by omega, fun k b hk1 hkj hbk => hsp.2 k b (by omega) hkj hbk⟩
        have hrec := ih (j - (i + 1)) (by omega) (i + 1) j (Nat.le_refl _) hsp'
        rw [hd]
        exact Utf8Spans.char (Utf8Char.one hb80) hrec
      · have hdi : bs.drop i = empty := (drop_eq_empty_iff bs i).mpr (by omega)
        have hdj : bs.drop j = empty := (drop_eq_empty_iff bs j).mpr (by omega)
        rw [hdi, hdj]
        exact Utf8Spans.nil empty

/-- A whitespace range is a span. -/
theorem spaceAt_utf8Spans (bs : Bytes) (i j : Nat) (h : SpaceAt bs i j) :
    Utf8Spans (bs.drop i) (bs.drop j) :=
  spaceAt_utf8Spans_aux bs (j - i) i j (Nat.le_refl _) h

/-- An ASCII window is a span.  The per-byte fact is asked for inside the input
only: past the end there is no byte to read, and the drop is empty there. -/
theorem utf8Spans_window (bs : Bytes) :
    ∀ n, ∀ (i j : Nat), bs.length - i ≤ n → i ≤ j →
      (∀ k, i ≤ k → k < j → k < bs.length →
        ∃ b : UInt8, bs[k]? = some b ∧ b < 0x80) →
      Utf8Spans (bs.drop i) (bs.drop j) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hi hij hall
    by_cases hge : bs.length ≤ i
    · have hdi : bs.drop i = empty := (drop_eq_empty_iff bs i).mpr hge
      have hdj : bs.drop j = empty := (drop_eq_empty_iff bs j).mpr (by omega)
      rw [hdi, hdj]
      exact Utf8Spans.nil empty
    · have hiL : i < bs.length := by omega
      by_cases heq : i = j
      · subst heq
        exact Utf8Spans.nil (bs.drop i)
      · have hlt : i < j := by omega
        obtain ⟨b, hb, hb80⟩ := hall i (Nat.le_refl i) hlt hiL
        have hd : bs.drop i = b +: bs.drop (i + 1) := ByteString.drop_eq_getElem_cons hb
        have hrec := ih (bs.length - (i + 1)) (by omega) (i + 1) j
          (Nat.le_refl _) (by omega)
          (fun k hk1 hkj hkL => hall k (by omega) hkj hkL)
        rw [hd]
        exact Utf8Spans.char (Utf8Char.one hb80) hrec

/-! ## Numbers are ASCII -/

/-- Every byte of a string is present and ASCII. -/
def AsciiBytes (r : Bytes) : Prop :=
  ∀ m, m < r.length → ∃ b, r[m]? = some b ∧ b < 0x80

theorem ascii_empty : AsciiBytes empty := by
  intro m hm
  rw [ByteString.length_empty] at hm
  omega

theorem ascii_cons {b : UInt8} {r : Bytes} (hb : b < 0x80) (hr : AsciiBytes r) :
    AsciiBytes (b +: r) := by
  intro m hm
  cases m with
  | zero => exact ⟨b, ByteString.getElem?_cons_zero b r, hb⟩
  | succ k =>
      have hk : k < r.length := by
        rw [ByteString.length_cons] at hm
        omega
      obtain ⟨c, hc, hc80⟩ := hr k hk
      exact ⟨c, by rw [ByteString.getElem?_cons_succ]; exact hc, hc80⟩

theorem ascii_append {a r : Bytes} (ha : AsciiBytes a) (hr : AsciiBytes r) :
    AsciiBytes (a ++ r) := by
  intro m hm
  rw [ByteString.length_append] at hm
  by_cases hma : m < a.length
  · obtain ⟨b, hb, hb80⟩ := ha m hma
    refine ⟨b, ?_, hb80⟩
    have hsize : m < a.size := by rwa [ByteString.length_eq_size] at hma
    rw [ByteString.getElem?_append, if_pos hsize]
    exact hb
  · obtain ⟨b, hb, hb80⟩ := hr (m - a.length) (by omega)
    refine ⟨b, ?_, hb80⟩
    have hsize : ¬ m < a.size := by rwa [ByteString.length_eq_size] at hma
    rw [ByteString.getElem?_append, if_neg hsize]
    exact hb

theorem digits_ascii {b : Bytes} (h : Digits b) : AsciiBytes b := by
  induction h with
  | one hd => exact ascii_cons (isDigitB_lt hd) ascii_empty
  | more hd hr ih => exact ascii_cons (isDigitB_lt hd) ih

theorem digits0_ascii {b : Bytes} (h : Digits0 b) : AsciiBytes b := by
  induction h with
  | nil => exact ascii_empty
  | more hd hr ih => exact ascii_cons (isDigitB_lt hd) ih

/-- The leading digit of an `int` is ASCII. -/
theorem lead_digit_lt {b : UInt8} (h1 : 0x31 ≤ b) (h2 : b ≤ 0x39) : b < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt]
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h80]
  rw [UInt8.le_iff_toNat_le] at h1 h2
  have e39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [e39] at h2
  omega

theorem intPart_ascii {b : Bytes} (h : IntPart b) : AsciiBytes b := by
  cases h with
  | zero => exact ascii_cons (by decide) ascii_empty
  | lead h1 h2 hr => exact ascii_cons (lead_digit_lt h1 h2) (digits0_ascii hr)

theorem expPart_ascii {b : Bytes} (h : ExpPart b) : AsciiBytes b := by
  cases h with
  | mk he hs hd =>
      have hd' := digits_ascii hd
      rcases he with rfl | rfl
      · rcases hs with rfl | rfl | rfl
        · rw [ByteString.empty_append]
          exact ascii_cons (by decide) hd'
        · exact ascii_cons (by decide)
            (ascii_append (ascii_cons (by decide) ascii_empty) hd')
        · exact ascii_cons (by decide)
            (ascii_append (ascii_cons (by decide) ascii_empty) hd')
      · rcases hs with rfl | rfl | rfl
        · rw [ByteString.empty_append]
          exact ascii_cons (by decide) hd'
        · exact ascii_cons (by decide)
            (ascii_append (ascii_cons (by decide) ascii_empty) hd')
        · exact ascii_cons (by decide)
            (ascii_append (ascii_cons (by decide) ascii_empty) hd')

theorem numBody_ascii {b : Bytes} (h : NumBody b) : AsciiBytes b := by
  cases h with
  | plain hi => exact intPart_ascii hi
  | frac hi hf =>
      exact ascii_append (intPart_ascii hi) (ascii_cons (by decide) (digits_ascii hf))
  | exp hi he => exact ascii_append (intPart_ascii hi) (expPart_ascii he)
  | fracExp hi hf he =>
      exact ascii_append
        (ascii_append (intPart_ascii hi) (ascii_cons (by decide) (digits_ascii hf)))
        (expPart_ascii he)

theorem rfcNumber_ascii {b : Bytes} (h : RfcNumber b) : AsciiBytes b := by
  cases h with
  | pos hb => exact numBody_ascii hb
  | neg hb => exact ascii_cons (by decide) (numBody_ascii hb)

/-- The number lexeme is ASCII. -/
theorem numberAt_ascii {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    AsciiBytes ((bs.drop i).take (j - i)) :=
  rfcNumber_ascii h.2

/-- A number's bytes are a span. -/
theorem numberAt_utf8Spans {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    Utf8Spans (bs.drop i) (bs.drop j) := by
  apply utf8Spans_window bs (bs.length - i) i j (Nat.le_refl _) h.1
  intro k hik hkj hkL
  have hlex := numberAt_ascii h
  have hm : k - i < ((bs.drop i).take (j - i)).length := by
    rw [ByteString.length_take, ByteString.length_drop]
    omega
  obtain ⟨b, hb, hb80⟩ := hlex (k - i) hm
  refine ⟨b, ?_, hb80⟩
  rw [ByteString.getElem?_take] at hb
  rw [if_pos (by omega)] at hb
  rw [ByteString.getElem?_drop] at hb
  rwa [Nat.add_sub_of_le hik] at hb

/-- A number lexeme is nonempty. -/
theorem intPart_length_pos {b : Bytes} (h : IntPart b) : 0 < b.length := by
  cases h with
  | zero => simp only [ByteString.length_cons, ByteString.length_empty]; omega
  | lead h1 h2 hr => simp only [ByteString.length_cons]; omega

theorem numBody_length_pos {b : Bytes} (h : NumBody b) : 0 < b.length := by
  cases h with
  | plain hi => exact intPart_length_pos hi
  | frac hi hf =>
      have := intPart_length_pos hi
      rw [ByteString.length_append]; omega
  | exp hi he =>
      have := intPart_length_pos hi
      rw [ByteString.length_append]; omega
  | fracExp hi hf he =>
      have := intPart_length_pos hi
      rw [ByteString.length_append, ByteString.length_append]; omega

theorem rfcNumber_length_pos {b : Bytes} (h : RfcNumber b) : 0 < b.length := by
  cases h with
  | pos hb => exact numBody_length_pos hb
  | neg hb => simp only [ByteString.length_cons]; omega

/-- A number starts inside the input. -/
theorem numberAt_lt_length {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    i < bs.length := by
  obtain ⟨hij, hn⟩ := h
  have hpos : 0 < ((bs.drop i).take (j - i)).length := rfcNumber_length_pos hn
  have hmin : 0 < min (j - i) (bs.drop i).length := by
    rw [← ByteString.length_take]
    exact hpos
  have hd : 0 < (bs.drop i).length := Nat.lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  rw [ByteString.length_drop] at hd
  omega

/-! ## Length facts for the grammar's nodes -/

/-- A byte found at an index is inside the input. -/
theorem length_gt_of_getElem? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : i < bs.length := by
  have h' : bs.toList[i]? = some b := by
    rw [ByteString.toList_getElem?_eq_getElem?]
    exact h
  have := (List.getElem?_eq_some_iff.mp h').1
  rw [ByteString.length_eq_size, ← ByteString.toList_length]
  exact this

/-- The literal's first byte. -/
theorem hasPrefix_head {bs : Bytes} {i : Nat} {b : UInt8} {p : Bytes}
    (h : HasPrefix bs i (b +: p)) : bs[i]? = some b := by
  unfold HasPrefix at h
  have h1 : ByteString.head? ((bs.drop i).take (b +: p).length) = some b := by
    rw [h]; exact ByteString.head?_cons b p
  rw [ByteString.head?_take] at h1
  simp only [ByteString.length_cons] at h1
  rw [if_neg (by omega)] at h1
  rwa [ByteString.head?_drop] at h1

/-- `hasPrefix_head` at the grammar's literal spelling. -/
theorem hasPrefix_head_lit {bs : Bytes} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : HasPrefix bs i (ByteString.literal (b :: l))) : bs[i]? = some b := by
  rw [ByteString.literal_cons] at h
  exact hasPrefix_head h

/-- A string starts inside the input. -/
theorem stringAt_lt_length {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i < bs.length :=
  length_gt_of_getElem? h.1

/-- A character consumes at least one byte of the body. -/
theorem strChar_rest_le {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) : mid.length + 1 ≤ b.length := by
  cases h with
  | unescaped hc _ _ _ _ => exact utf8Char_length hc
  | short he => simp only [ByteString.length_cons]; omega
  | escU hx hs hm => simp only [ByteString.length_cons]; omega
  | escPair hhi hlo hh hl hc hm => simp only [ByteString.length_cons]; omega
  | escLone hm hx hs => simp only [ByteString.length_cons]; omega

/-- A string body's remainder is shorter than the body. -/
theorem strChars_rest_le {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : rest.length + 1 ≤ b.length := by
  induction h with
  | nil => simp only [ByteString.length_cons]; omega
  | cons hc hr ih =>
      have h1 := strChar_rest_le hc
      omega

/-- A string's end is at or after its start. -/
theorem stringAt_le_end {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i ≤ j := by
  obtain ⟨h0, rest, hstr, hdrop⟩ := h
  have hlen := strChars_rest_le hstr
  have hi : i < bs.length := length_gt_of_getElem? h0
  rw [← hdrop, ByteString.length_drop, ByteString.length_drop] at hlen
  omega

/-- A value starts inside the input. -/
theorem valueAt_lt_length {bs : Bytes} {i j : Nat} {v : Value}
    (h : ValueAt .strict bs i v j) : i < bs.length := by
  cases h with
  | null hp => exact length_gt_of_getElem? (hasPrefix_head_lit hp)
  | true hp => exact length_gt_of_getElem? (hasPrefix_head_lit hp)
  | false hp => exact length_gt_of_getElem? (hasPrefix_head_lit hp)
  | number hn => exact numberAt_lt_length hn
  | string hs => exact stringAt_lt_length hs
  | array hl hb hr => exact length_gt_of_getElem? hl
  | object hl hb hr => exact length_gt_of_getElem? hl

/-- A member starts inside the input. -/
theorem member_lt_length {bs : Bytes} {i j : Nat} {mem : List Nat × Value}
    (h : Member .strict bs i mem j) : i < bs.length := by
  cases h with
  | mk hk hw1 hc hw2 hv => exact stringAt_lt_length hk

/-! ## The string productions -/

/-- One strict string character is a span. -/
theorem strChar_utf8Spans {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar .strict b c mid) : Utf8Spans b mid := by
  cases h with
  | unescaped hc hctrl hq hb hm =>
      exact Utf8Spans.char hc (Utf8Spans.nil mid)
  | short he =>
      have helt : _ < 0x80 := escVal_lt he
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii helt
      exact Utf8Spans.nil mid
  | escU hx hs hm =>
      obtain ⟨hh0, hh1, hh2, hh3⟩ := hex4_lt hx
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii hh0
      apply utf8Spans_cons_ascii hh1
      apply utf8Spans_cons_ascii hh2
      apply utf8Spans_cons_ascii hh3
      exact Utf8Spans.nil mid
  | escPair hhi hlo hh hl hc hm =>
      obtain ⟨hh0, hh1, hh2, hh3⟩ := hex4_lt hhi
      obtain ⟨hl0, hl1, hl2, hl3⟩ := hex4_lt hlo
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii hh0
      apply utf8Spans_cons_ascii hh1
      apply utf8Spans_cons_ascii hh2
      apply utf8Spans_cons_ascii hh3
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii (by decide)
      apply utf8Spans_cons_ascii hl0
      apply utf8Spans_cons_ascii hl1
      apply utf8Spans_cons_ascii hl2
      apply utf8Spans_cons_ascii hl3
      exact Utf8Spans.nil mid
  | escLone hm hx hs =>
      exact absurd hm (by decide)

/-- The strict string body is a span. -/
theorem strChars_utf8Spans {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars .strict b cs rest) : Utf8Spans b rest := by
  induction h with
  | nil => exact Utf8Spans.char (Utf8Char.one (by decide)) (Utf8Spans.nil _)
  | cons hc hr ih =>
      exact utf8Spans_trans (strChar_utf8Spans hc) ih

/-- A string literal is a span. -/
theorem stringAt_utf8Spans {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt .strict bs i j cs) : Utf8Spans (bs.drop i) (bs.drop j) := by
  obtain ⟨hq, rest, hchars, hdrop⟩ := h
  have hd : bs.drop i = 0x22 +: bs.drop (i + 1) := ByteString.drop_eq_getElem_cons hq
  rw [hd, hdrop]
  exact Utf8Spans.char (Utf8Char.one (by decide)) (strChars_utf8Spans hchars)

/-! ## Decompositions of the container tails -/

/-- The first element of an element list, with its value's span end, its trailing
whitespace, and either the end of the list or the separator and the tail. -/
theorem elems_decomp {bs : Bytes} {i k : Nat} {vs : List Value}
    (h : Elems .strict bs i vs k) :
    ∃ (v : Value) (j1 j2 j3 : Nat) (rest : List Value),
      vs = v :: rest ∧ ValueAt .strict bs i v j1 ∧ SpaceAt bs j1 j2 ∧
      ((rest = [] ∧ j2 = k) ∨
        (bs[j2]? = some 0x2C ∧ j2 + 1 ≤ j3 ∧ SpaceAt bs (j2 + 1) j3 ∧
          Elems .strict bs j3 rest k)) := by
  cases h with
  | last hv hw =>
      exact ⟨_, _, _, k, [], rfl, hv, hw, Or.inl ⟨rfl, rfl⟩⟩
  | cons hv hw1 hc hw2 hr =>
      exact ⟨_, _, _, _, _, rfl, hv, hw1, Or.inr ⟨hc, hw2.1, hw2, hr⟩⟩

/-- The single member production's indices are all named. -/
theorem member_decomp {bs : Bytes} {i j : Nat} {mem : List Nat × Value}
    (h : Member .strict bs i mem j) :
    ∃ (cs : List Nat) (v : Value) (j1 j2 j3 : Nat),
      mem = (cs, v) ∧ StringAt .strict bs i j1 cs ∧ SpaceAt bs j1 j2 ∧
      bs[j2]? = some 0x3A ∧ SpaceAt bs (j2 + 1) j3 ∧ ValueAt .strict bs j3 v j := by
  cases h with
  | mk hk hw1 hc hw2 hv =>
      exact ⟨_, _, _, _, _, rfl, hk, hw1, hc, hw2, hv⟩

/-- The first member of a member list, with its span end, the whitespace, and
either the end of the list or the separator and the tail. -/
theorem members_decomp {bs : Bytes} {i k : Nat} {ms : List (List Nat × Value)}
    (h : Members .strict bs i ms k) :
    ∃ (mem : List Nat × Value) (j1 j2 j3 : Nat) (rest : List (List Nat × Value)),
      ms = mem :: rest ∧ Member .strict bs i mem j1 ∧ SpaceAt bs j1 j2 ∧
      ((rest = [] ∧ j2 = k) ∨
        (bs[j2]? = some 0x2C ∧ SpaceAt bs (j2 + 1) j3 ∧
          Members .strict bs j3 rest k)) := by
  cases h with
  | last hm hw =>
      exact ⟨_, _, _, k, [], rfl, hm, hw, Or.inl ⟨rfl, rfl⟩⟩
  | cons hm hw1 hc hw2 hr =>
      exact ⟨_, _, _, _, _, rfl, hm, hw1, Or.inr ⟨hc, hw2, hr⟩⟩

/-! ## The value recursion -/

/-- The value, element and member relations each span a strict-UTF-8 range of
the document.  The strong induction's measure is the bytes remaining at the
relation's start; every recursive call starts strictly further in. -/
theorem valueSpans_pack (bs : Bytes) :
    ∀ n, ∀ i, bs.length - i ≤ n →
      (∀ (v : Value) (j : Nat), ValueAt .strict bs i v j →
          Utf8Spans (bs.drop i) (bs.drop j)) ∧
      (∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k →
          Utf8Spans (bs.drop i) (bs.drop k)) ∧
      (∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i ms k →
          Utf8Spans (bs.drop i) (bs.drop k)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    have ihv : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (v : Value) (j : Nat), ValueAt .strict bs i' v j →
          Utf8Spans (bs.drop i') (bs.drop j) := by
      intro i' hlt hiL v j hv
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).1 v j hv
    have ihe : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (vs : List Value) (k : Nat), Elems .strict bs i' vs k →
          Utf8Spans (bs.drop i') (bs.drop k) := by
      intro i' hlt hiL vs k he
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).2.1 vs k he
    have ihm : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i' ms k →
          Utf8Spans (bs.drop i') (bs.drop k) := by
      intro i' hlt hiL ms k hm
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).2.2 ms k hm
    have valueAtHere : ∀ (v : Value) (j : Nat), ValueAt .strict bs i v j →
        Utf8Spans (bs.drop i) (bs.drop j) := by
      intro v j hv
      cases hv with
      | null hp =>
          have ha : ∀ b ∈ ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8), b < 0x80 := by
            intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> decide
          simpa using hasPrefix_utf8Spans hp ha
      | true hp =>
          have ha : ∀ b ∈ ([0x74, 0x72, 0x75, 0x65] : List UInt8), b < 0x80 := by
            intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> decide
          simpa using hasPrefix_utf8Spans hp ha
      | false hp =>
          have ha : ∀ b ∈ ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8), b < 0x80 := by
            intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
          simpa using hasPrefix_utf8Spans hp ha
      | number hn => exact numberAt_utf8Spans hn
      | string hs => exact stringAt_utf8Spans hs
      | array hl hb hr =>
          have hiL : i < bs.length := length_gt_of_getElem? hl
          have h0 : Utf8Spans (bs.drop i) (bs.drop (i + 1)) :=
            utf8Spans_single hl (by decide)
          have h1 : Utf8Spans (bs.drop (i + 1)) (bs.drop (skipFrom bs (i + 1))) :=
            spaceAt_utf8Spans bs (i + 1) (skipFrom bs (i + 1)) (skipFrom_space bs (i + 1))
          have hlt : i < skipFrom bs (i + 1) := by
            have hg := skipFrom_ge bs (i + 1)
            omega
          cases hb with
          | empty he =>
              have h2 : Utf8Spans (bs.drop (skipFrom bs (i + 1)))
                  (bs.drop (skipFrom bs (i + 1) + 1)) :=
                utf8Spans_single he (by decide)
              exact utf8Spans_trans3 h0 h1 h2
          | elems he hk =>
              have h2 := ihe (skipFrom bs (i + 1)) hlt hiL _ _ he
              have h3 := utf8Spans_single hk (by decide)
              exact utf8Spans_trans4 h0 h1 h2 h3
      | object hl hb hr =>
          have hiL : i < bs.length := length_gt_of_getElem? hl
          have h0 : Utf8Spans (bs.drop i) (bs.drop (i + 1)) :=
            utf8Spans_single hl (by decide)
          have h1 : Utf8Spans (bs.drop (i + 1)) (bs.drop (skipFrom bs (i + 1))) :=
            spaceAt_utf8Spans bs (i + 1) (skipFrom bs (i + 1)) (skipFrom_space bs (i + 1))
          have hlt : i < skipFrom bs (i + 1) := by
            have hg := skipFrom_ge bs (i + 1)
            omega
          cases hb with
          | empty he =>
              have h2 : Utf8Spans (bs.drop (skipFrom bs (i + 1)))
                  (bs.drop (skipFrom bs (i + 1) + 1)) :=
                utf8Spans_single he (by decide)
              exact utf8Spans_trans3 h0 h1 h2
          | members hm hk =>
              have h2 := ihm (skipFrom bs (i + 1)) hlt hiL _ _ hm
              have h3 := utf8Spans_single hk (by decide)
              exact utf8Spans_trans4 h0 h1 h2 h3
    have memberHere : ∀ (mem : List Nat × Value) (j : Nat),
        Member .strict bs i mem j → Utf8Spans (bs.drop i) (bs.drop j) := by
      intro mem j hm
      obtain ⟨cs, v, j1, j2, j3, hmem, hk, hw1, hc, hw2, hv⟩ := member_decomp hm
      have h1 : Utf8Spans (bs.drop i) (bs.drop j1) := stringAt_utf8Spans hk
      have h2 : Utf8Spans (bs.drop j1) (bs.drop j2) := spaceAt_utf8Spans bs j1 j2 hw1
      have h3 : Utf8Spans (bs.drop j2) (bs.drop (j2 + 1)) :=
        utf8Spans_single hc (by decide)
      have h4 : Utf8Spans (bs.drop (j2 + 1)) (bs.drop j3) :=
        spaceAt_utf8Spans bs (j2 + 1) j3 hw2
      have hiL : i < bs.length := stringAt_lt_length hk
      have hle1 : i ≤ j1 := stringAt_le_end hk
      have hlt : i < j3 := by
        have a := hw1.1
        have b := hw2.1
        omega
      have h5 : Utf8Spans (bs.drop j3) (bs.drop j) := ihv j3 hlt hiL v j hv
      exact utf8Spans_trans4 h1 h2 h3 (utf8Spans_trans h4 h5)
    have elemsHere : ∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k →
        Utf8Spans (bs.drop i) (bs.drop k) := by
      intro vs k he
      obtain ⟨v, j1, j2, j3, rest, rfl, hv, hw1, hcont⟩ := elems_decomp he
      have h1 : Utf8Spans (bs.drop i) (bs.drop j1) := valueAtHere v j1 hv
      have h2 : Utf8Spans (bs.drop j1) (bs.drop j2) := spaceAt_utf8Spans bs j1 j2 hw1
      rcases hcont with ⟨hrestnil, hj2k⟩ | ⟨hcomma, hle, hw2, hrest⟩
      · subst hrestnil
        subst hj2k
        exact utf8Spans_trans h1 h2
      · have h3 : Utf8Spans (bs.drop j2) (bs.drop (j2 + 1)) :=
          utf8Spans_single hcomma (by decide)
        have h4 : Utf8Spans (bs.drop (j2 + 1)) (bs.drop j3) :=
          spaceAt_utf8Spans bs (j2 + 1) j3 hw2
        have hiL : i < bs.length := valueAt_lt_length hv
        have hle1 : i ≤ j1 := by
          have h' := utf8Spans_rest_le h1
          rw [ByteString.length_drop, ByteString.length_drop] at h'
          omega
        have hlt : i < j3 := by
          have a := hw1.1
          omega
        have h5 : Utf8Spans (bs.drop j3) (bs.drop k) := ihe j3 hlt hiL rest k hrest
        exact utf8Spans_trans h1 (utf8Spans_trans h2
          (utf8Spans_trans h3 (utf8Spans_trans h4 h5)))
    have membersHere : ∀ (ms : List (List Nat × Value)) (k : Nat),
        Members .strict bs i ms k → Utf8Spans (bs.drop i) (bs.drop k) := by
      intro ms k hm
      obtain ⟨mem, j1, j2, j3, rest, rfl, hmem, hw1, hcont⟩ := members_decomp hm
      have h1 : Utf8Spans (bs.drop i) (bs.drop j1) := memberHere mem j1 hmem
      have h2 : Utf8Spans (bs.drop j1) (bs.drop j2) := spaceAt_utf8Spans bs j1 j2 hw1
      rcases hcont with ⟨hrestnil, hj2k⟩ | ⟨hcomma, hw2, hrest⟩
      · subst hrestnil
        subst hj2k
        exact utf8Spans_trans h1 h2
      · have h3 : Utf8Spans (bs.drop j2) (bs.drop (j2 + 1)) :=
          utf8Spans_single hcomma (by decide)
        have h4 : Utf8Spans (bs.drop (j2 + 1)) (bs.drop j3) :=
          spaceAt_utf8Spans bs (j2 + 1) j3 hw2
        have hiL : i < bs.length := member_lt_length hmem
        have hle1 : i ≤ j1 := by
          have h' := utf8Spans_rest_le h1
          rw [ByteString.length_drop, ByteString.length_drop] at h'
          omega
        have hlt : i < j3 := by
          have a := hw1.1
          have b := hw2.1
          omega
        have h5 : Utf8Spans (bs.drop j3) (bs.drop k) := ihm j3 hlt hiL rest k hrest
        exact utf8Spans_trans h1 (utf8Spans_trans h2
          (utf8Spans_trans h3 (utf8Spans_trans h4 h5)))
    exact ⟨valueAtHere, elemsHere, membersHere⟩

/-- A value's span is strict UTF-8. -/
theorem valueAt_utf8Spans {bs : Bytes} {i j : Nat} {v : Value}
    (h : ValueAt .strict bs i v j) : Utf8Spans (bs.drop i) (bs.drop j) :=
  (valueSpans_pack bs (bs.length - i) i (Nat.le_refl _)).1 v j h

/-- An element list's span is strict UTF-8. -/
theorem elems_utf8Spans {bs : Bytes} {i k : Nat} {vs : List Value}
    (h : Elems .strict bs i vs k) : Utf8Spans (bs.drop i) (bs.drop k) :=
  (valueSpans_pack bs (bs.length - i) i (Nat.le_refl _)).2.1 vs k h

/-- A member list's span is strict UTF-8. -/
theorem members_utf8Spans {bs : Bytes} {i k : Nat} {ms : List (List Nat × Value)}
    (h : Members .strict bs i ms k) : Utf8Spans (bs.drop i) (bs.drop k) :=
  (valueSpans_pack bs (bs.length - i) i (Nat.le_refl _)).2.2 ms k h

/-! ## The document -/

/-- A strict text is strict UTF-8: the leading whitespace, the value, and the
trailing whitespace are spans, and they compose to the whole document. -/
theorem textAt_utf8Chars {bs : Bytes} {v : Value} (h : TextAt .strict bs v) :
    Utf8Chars bs := by
  obtain ⟨i, j, hskip0, hv, hskipj⟩ := h
  have hsp0 : Utf8Spans (bs.drop 0) (bs.drop i) := by
    rw [← hskip0]
    exact spaceAt_utf8Spans bs 0 (skipFrom bs 0) (skipFrom_space bs 0)
  have hspv : Utf8Spans (bs.drop i) (bs.drop j) := valueAt_utf8Spans hv
  have hspj : Utf8Spans (bs.drop j) (bs.drop bs.length) := by
    rw [← hskipj]
    exact spaceAt_utf8Spans bs j (skipFrom bs j) (skipFrom_space bs j)
  have h1 : Utf8Spans (bs.drop 0) (bs.drop j) := utf8Spans_trans hsp0 hspv
  have h2 : Utf8Spans (bs.drop 0) (bs.drop bs.length) := utf8Spans_trans h1 hspj
  rw [ByteString.drop_zero, ByteString.drop_length] at h2
  exact h2

/-- Every strict JSON text is strict UTF-8. -/
theorem strictText_utf8 {bs : Bytes} {v : Value} (h : StrictText bs v) :
    Utf8Chars bs :=
  textAt_utf8Chars h

/-- The byte decision accepts every strict JSON text. -/
theorem strictUtf8_of_strictText {bs : Bytes} {v : Value} (h : StrictText bs v) :
    strictUtf8 bs = true :=
  (strictUtf8_iff_holds bs).mpr (strictText_utf8 h)

#print axioms strChars_utf8Spans
#print axioms stringAt_utf8Spans
#print axioms valueAt_utf8Spans
#print axioms elems_utf8Spans
#print axioms members_utf8Spans
#print axioms textAt_utf8Chars
#print axioms strictText_utf8
#print axioms strictUtf8_of_strictText

/-! ## Witnesses -/

/-- The empty array is a strict text. -/
theorem nilArrayStrict : StrictText (ByteString.literal [0x5B, 0x5D]) (.array []) :=
  ⟨0, skipFrom (ByteString.literal [0x5B, 0x5D]) (0 + 1) + 1,
    by decide +kernel,
    ValueAt.array (by decide +kernel) (ArrBody.empty (by decide +kernel))
      (by decide +kernel),
    by decide +kernel⟩

example : Utf8Chars (ByteString.literal [0x5B, 0x5D]) := strictText_utf8 nilArrayStrict

example : strictUtf8 (ByteString.literal [0x5B, 0x5D]) = true :=
  strictUtf8_of_strictText nilArrayStrict

example : strictUtf8 (ByteString.literal [0x5B, 0x31, 0x5D]) = true := by decide +kernel

example : strictUtf8
    (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]) = true := by
  decide +kernel

example : strictUtf8 (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) = true := by decide +kernel

example : strictUtf8
    (ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) = true := by decide +kernel

end Zjson.ParserProof.ModelFused
