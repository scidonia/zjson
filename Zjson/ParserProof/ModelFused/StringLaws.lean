/-
# The string leaf's laws

`findClose` is the first unescaped quote, `decodeEscaped` and the raw body path
read the body as `StrChars`, and `stringAt` is the grammar's string at a quote.

The definitions are in `ModelFused/Bytes.lean` and `ModelFused/Strings.lean`.
-/
import Zjson.ParserProof.ModelFused.Statements
import Zjson.ParserProof.ModelFused.LeafContracts
import Zjson.ParserProof.ModelFused.Utf8Laws

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString
open Zjson.ParserProof.StringBytes

/-! ## Closing-quote scan -/

/-- A lookup that found a byte is inside the list. -/
theorem findCloseFrom_get : ∀ (l : List UInt8) (k r : Nat),
    findCloseFrom l k = some r → l[r - k]? = some 0x22 := by
  have key : ∀ n, ∀ l : List UInt8, l.length = n →
      ∀ k r, findCloseFrom l k = some r → l[r - k]? = some 0x22 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro l hl k r h
      cases l with
      | nil => simp [findCloseFrom] at h
      | cons b t =>
        by_cases hqb : b = 0x22
        · unfold findCloseFrom at h
          simp [hqb] at h
          have hr : r = k := h.symm
          subst hr
          simp [hqb]
        · by_cases hbs : b = 0x5C
          · cases t with
            | nil =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
            | cons x t' =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
                have hlt : t'.length < n := by simp only [List.length_cons] at hl; omega
                have h' := ih t'.length hlt t' rfl (k + 2) r h
                have hge : k + 2 ≤ r := findCloseFrom_ge t' (k + 2) r h
                have hidx : r - k = (r - (k + 2)) + 2 := by omega
                rw [hidx]
                simpa using h'
          · unfold findCloseFrom at h
            simp [hqb, hbs] at h
            have hlt : t.length < n := by simp only [List.length_cons] at hl; omega
            have h' := ih t.length hlt t rfl (k + 1) r h
            have hge : k + 1 ≤ r := findCloseFrom_ge t (k + 1) r h
            have hidx : r - k = (r - (k + 1)) + 1 := by omega
            rw [hidx]
            simpa using h'
  intro l k r h
  exact key l.length l rfl k r h

/-- A successful scan ends inside the list. -/
theorem findCloseFrom_lt : ∀ (l : List UInt8) (k r : Nat),
    findCloseFrom l k = some r → r < k + l.length := by
  have key : ∀ n, ∀ l : List UInt8, l.length = n →
      ∀ k r, findCloseFrom l k = some r → r < k + l.length := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro l hl k r h
      cases l with
      | nil => simp [findCloseFrom] at h
      | cons b t =>
        by_cases hqb : b = 0x22
        · unfold findCloseFrom at h
          simp [hqb] at h
          have hr : r = k := h.symm
          subst hr
          simp
        · by_cases hbs : b = 0x5C
          · cases t with
            | nil =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
            | cons x t' =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
                have hlt : t'.length < n := by simp only [List.length_cons] at hl; omega
                have h' := ih t'.length hlt t' rfl (k + 2) r h
                simp only [List.length_cons]
                omega
          · unfold findCloseFrom at h
            simp [hqb, hbs] at h
            have hlt : t.length < n := by simp only [List.length_cons] at hl; omega
            have h' := ih t.length hlt t rfl (k + 1) r h
            simp only [List.length_cons]
            omega
  intro l k r h
  exact key l.length l rfl k r h

/-- An ordinary byte advances the scan by one. -/
theorem findCloseFrom_ordinary {b : UInt8} {t : List UInt8} {k : Nat}
    (hq : b ≠ 0x22) (hbs : b ≠ 0x5C) :
    findCloseFrom (b :: t) k = findCloseFrom t (k + 1) := by
  rw [findCloseFrom.eq_def]
  simp [hq, hbs]

/-- A backslash escapes the next byte, so the pair advances the scan by two. -/
theorem findCloseFrom_escape {e : UInt8} {t : List UInt8} {k : Nat} :
    findCloseFrom (0x5C :: e :: t) k = findCloseFrom t (k + 2) := by
  rw [findCloseFrom.eq_def]
  simp

/-- A quote at a scan position is that position's result. -/
theorem findCloseFrom_quote {t : List UInt8} {k : Nat} :
    findCloseFrom (0x22 :: t) k = some k := by
  unfold findCloseFrom
  simp

/-- No quote sits at a scan position before the result: a quote strictly before
the result is the second byte of an escape. -/
theorem findCloseFrom_noQuote : ∀ (l : List UInt8) (k r : Nat),
    findCloseFrom l k = some r →
    ∀ j, k ≤ j → j < r → l[j - k]? = some 0x22 →
      k < j ∧ l[j - k - 1]? = some 0x5C := by
  have key : ∀ n, ∀ l : List UInt8, l.length = n →
      ∀ k r, findCloseFrom l k = some r →
      ∀ j, k ≤ j → j < r → l[j - k]? = some 0x22 →
        k < j ∧ l[j - k - 1]? = some 0x5C := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro l hl k r h j hkj hjr hq
      cases l with
      | nil => simp [findCloseFrom] at h
      | cons b t =>
        by_cases hqb : b = 0x22
        · unfold findCloseFrom at h
          simp [hqb] at h
          have hr : r = k := h.symm
          omega
        · by_cases hbs : b = 0x5C
          · cases t with
            | nil =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
            | cons x t' =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
                have hlt : t'.length < n := by simp only [List.length_cons] at hl; omega
                by_cases hjk : j = k
                · subst hjk
                  simp at hq
                  exact absurd hq hqb
                by_cases hjk1 : j = k + 1
                · subst hjk1
                  refine ⟨by omega, ?_⟩
                  rw [show k + 1 - k - 1 = 0 by omega]
                  simp only [List.getElem?_cons_zero]
                  exact congrArg some hbs
                · have hj2 : k + 2 ≤ j := by omega
                  have hq' : t'[j - (k + 2)]? = some 0x22 := by
                    have hidx : j - k = (j - (k + 2)) + 2 := by omega
                    rw [hidx] at hq
                    simpa using hq
                  have h' := ih t'.length hlt t' rfl (k + 2) r h j hj2 hjr hq'
                  refine ⟨by omega, ?_⟩
                  have hm : 1 ≤ j - (k + 2) := by omega
                  have hidx : j - k - 1 = (j - (k + 2) - 1) + 2 := by omega
                  rw [hidx]
                  simpa using h'.2
          · unfold findCloseFrom at h
            simp [hqb, hbs] at h
            have hlt : t.length < n := by simp only [List.length_cons] at hl; omega
            by_cases hjk : j = k
            · subst hjk
              simp at hq
              exact absurd hq hqb
            · have hj1 : k + 1 ≤ j := by omega
              have hq' : t[j - (k + 1)]? = some 0x22 := by
                have hidx : j - k = (j - (k + 1)) + 1 := by omega
                rw [hidx] at hq
                simpa using hq
              have h' := ih t.length hlt t rfl (k + 1) r h j hj1 hjr hq'
              refine ⟨by omega, ?_⟩
              by_cases hjk1 : j = k + 1
              · omega
              · have hpos : 1 ≤ j - (k + 1) := by omega
                have hidx : j - k - 1 = (j - (k + 1) - 1) + 1 := by omega
                rw [hidx]
                simpa using h'.2
  intro l k r h
  exact key l.length l rfl k r h

/-! ## Scanning an encoding -/

/-- A byte at or above `0x80` is neither the quote nor the backslash. -/
theorem ne_quote_backslash_of_ge80 {b : UInt8} (h : 0x80 ≤ b) :
    b ≠ 0x22 ∧ b ≠ 0x5C := by
  constructor
  · intro hb; subst hb; exact absurd h (by decide)
  · intro hb; subst hb; exact absurd h (by decide)

/-- Two ordinary bytes advance the scan by two. -/
theorem findCloseFrom_pair {b0 b1 : UInt8} {r : Bytes} {k : Nat}
    (h0 : b0 ≠ 0x22) (h0' : b0 ≠ 0x5C) (h1 : b1 ≠ 0x22) (h1' : b1 ≠ 0x5C) :
    findCloseFrom (b0 +: b1 +: r).toList k = findCloseFrom r.toList (k + 2) := by
  simp only [ByteString.toList_cons]
  rw [findCloseFrom_ordinary h0 h0', findCloseFrom_ordinary h1 h1']

/-- Three ordinary bytes advance the scan by three. -/
theorem findCloseFrom_three {b0 b1 b2 : UInt8} {r : Bytes} {k : Nat}
    (h0 : b0 ≠ 0x22) (h0' : b0 ≠ 0x5C) (h1 : b1 ≠ 0x22) (h1' : b1 ≠ 0x5C)
    (h2 : b2 ≠ 0x22) (h2' : b2 ≠ 0x5C) :
    findCloseFrom (b0 +: b1 +: b2 +: r).toList k = findCloseFrom r.toList (k + 3) := by
  simp only [ByteString.toList_cons]
  rw [findCloseFrom_ordinary h0 h0', findCloseFrom_ordinary h1 h1',
    findCloseFrom_ordinary h2 h2']

/-- Four ordinary bytes advance the scan by four. -/
theorem findCloseFrom_four {b0 b1 b2 b3 : UInt8} {r : Bytes} {k : Nat}
    (h0 : b0 ≠ 0x22) (h0' : b0 ≠ 0x5C) (h1 : b1 ≠ 0x22) (h1' : b1 ≠ 0x5C)
    (h2 : b2 ≠ 0x22) (h2' : b2 ≠ 0x5C) (h3 : b3 ≠ 0x22) (h3' : b3 ≠ 0x5C) :
    findCloseFrom (b0 +: b1 +: b2 +: b3 +: r).toList k =
      findCloseFrom r.toList (k + 4) := by
  simp only [ByteString.toList_cons]
  rw [findCloseFrom_ordinary h0 h0', findCloseFrom_ordinary h1 h1',
    findCloseFrom_ordinary h2 h2', findCloseFrom_ordinary h3 h3']

/-- A backslash pair advances the scan by two. -/
theorem findCloseFrom_esc2 {e : UInt8} {r : Bytes} {k : Nat} :
    findCloseFrom (0x5C +: e +: r).toList k = findCloseFrom r.toList (k + 2) := by
  simp only [ByteString.toList_cons]
  exact findCloseFrom_escape

/-- A hex digit with a value is neither the quote nor the backslash. -/
theorem hexVal_ne {b : UInt8} {x : Nat} (h : HexVal b = some x) :
    b ≠ 0x22 ∧ b ≠ 0x5C := by
  constructor
  · intro hb; subst hb; simp [HexVal, IsDigitB] at h
  · intro hb; subst hb; simp [HexVal, IsDigitB] at h

/-- The `\u` escape advances the scan by six when its digits are hex digits. -/
theorem findCloseFrom_esc6 {h0 h1 h2 h3 : UInt8} {r : Bytes} {k : Nat}
    (h0q : h0 ≠ 0x22) (h0b : h0 ≠ 0x5C) (h1q : h1 ≠ 0x22) (h1b : h1 ≠ 0x5C)
    (h2q : h2 ≠ 0x22) (h2b : h2 ≠ 0x5C) (h3q : h3 ≠ 0x22) (h3b : h3 ≠ 0x5C) :
    findCloseFrom (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: r).toList k =
      findCloseFrom r.toList (k + 6) := by
  simp only [ByteString.toList_cons]
  rw [findCloseFrom_escape]
  rw [findCloseFrom_ordinary h0q h0b, findCloseFrom_ordinary h1q h1b,
    findCloseFrom_ordinary h2q h2b, findCloseFrom_ordinary h3q h3b]

/-- The surrogate-pair escape advances the scan by twelve when its digits are
hex digits. -/
theorem findCloseFrom_esc12 {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8} {r : Bytes} {k : Nat}
    (h0q : h0 ≠ 0x22) (h0b : h0 ≠ 0x5C) (h1q : h1 ≠ 0x22) (h1b : h1 ≠ 0x5C)
    (h2q : h2 ≠ 0x22) (h2b : h2 ≠ 0x5C) (h3q : h3 ≠ 0x22) (h3b : h3 ≠ 0x5C)
    (l0q : l0 ≠ 0x22) (l0b : l0 ≠ 0x5C) (l1q : l1 ≠ 0x22) (l1b : l1 ≠ 0x5C)
    (l2q : l2 ≠ 0x22) (l2b : l2 ≠ 0x5C) (l3q : l3 ≠ 0x22) (l3b : l3 ≠ 0x5C) :
    findCloseFrom (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
      0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: r).toList k =
      findCloseFrom r.toList (k + 12) := by
  simp only [ByteString.toList_cons]
  rw [findCloseFrom_escape]
  rw [findCloseFrom_ordinary h0q h0b, findCloseFrom_ordinary h1q h1b,
    findCloseFrom_ordinary h2q h2b, findCloseFrom_ordinary h3q h3b]
  rw [findCloseFrom_escape]
  rw [findCloseFrom_ordinary l0q l0b, findCloseFrom_ordinary l1q l1b,
    findCloseFrom_ordinary l2q l2b, findCloseFrom_ordinary l3q l3b]

/-- A one-byte character advances the scan by one. -/
theorem findCloseFrom_byte1 {b : UInt8} {r : Bytes} {k : Nat}
    (hq : b ≠ 0x22) (hb : b ≠ 0x5C) :
    findCloseFrom (b +: r).toList k = findCloseFrom r.toList (k + 1) := by
  simp only [ByteString.toList_cons]
  exact findCloseFrom_ordinary hq hb

/-! ## The character encodings -/

/-- A character's bytes split off from the remainder, and the same constructor
applies to any remainder. -/
theorem string_utf8Char_append {b : Bytes} {c : Nat} {r : Bytes} (h : Utf8Char b c r) :
    ∃ cb : Bytes, b = cb ++ r ∧ ∀ r' : Bytes, Utf8Char (cb ++ r') c r' := by
  cases h with
  | @one u r0 hlt =>
      refine ⟨u +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append] using Utf8Char.one hlt
  | @two b0 b1 r0 h0 h0' h1 h1' =>
      refine ⟨b0 +: b1 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.two h0 h0' h1 h1'
  | @three₀ b1 b2 r0 h1 h1' h2 h2' =>
      refine ⟨0xE0 +: b1 +: b2 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.three₀ h1 h1' h2 h2'
  | @three₁ b0 b1 b2 r0 h0 h0' h1 h1' h2 h2' =>
      refine ⟨b0 +: b1 +: b2 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.three₁ h0 h0' h1 h1' h2 h2'
  | @three₂ b1 b2 r0 h1 h1' h2 h2' =>
      refine ⟨0xED +: b1 +: b2 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.three₂ h1 h1' h2 h2'
  | @three₃ b0 b1 b2 r0 h0 h0' h1 h1' h2 h2' =>
      refine ⟨b0 +: b1 +: b2 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.three₃ h0 h0' h1 h1' h2 h2'
  | @four₀ b1 b2 b3 r0 h1 h1' h2 h2' h3 h3' =>
      refine ⟨0xF0 +: b1 +: b2 +: b3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.four₀ h1 h1' h2 h2' h3 h3'
  | @four₁ b0 b1 b2 b3 r0 h0 h0' h1 h1' h2 h2' h3 h3' =>
      refine ⟨b0 +: b1 +: b2 +: b3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3'
  | @four₂ b1 b2 b3 r0 h1 h1' h2 h2' h3 h3' =>
      refine ⟨0xF4 +: b1 +: b2 +: b3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro r'
        simpa [ByteString.cons_append, ByteString.empty_append]
          using Utf8Char.four₂ h1 h1' h2 h2' h3 h3'

/-- A string character's bytes split off from the remainder, and the same
character applies to any remainder. -/
theorem strChar_append {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) :
    ∃ cb : Bytes, b = cb ++ mid ∧ ∀ rest : Bytes, StrChar m (cb ++ rest) c rest := by
  cases h with
  | @unescaped bb cc mid0 hu hctrl hq hb hm =>
      obtain ⟨cb, hb', hall⟩ := string_utf8Char_append hu
      exact ⟨cb, hb', fun rest => StrChar.unescaped (hall rest) hctrl hq hb hm⟩
  | @short e cc mid0 he =>
      refine ⟨0x5C +: e +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro rest
        simpa [ByteString.cons_append, ByteString.empty_append]
          using StrChar.short (m := m) he
  | @escU h0 h1 h2 h3 cc mid0 hx hs hm =>
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro rest
        simpa [ByteString.cons_append, ByteString.empty_append]
          using StrChar.escU (m := m) hx hs hm
  | @escPair h0 h1 h2 h3 l0 l1 l2 l3 hi lo cc mid0 hhi hlo hh hl hc hm =>
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
        0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro rest
        simpa [ByteString.cons_append, ByteString.empty_append]
          using StrChar.escPair (m := m) hhi hlo hh hl hc hm
  | @escLone h0 h1 h2 h3 cc mid0 hm hx hs =>
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: empty, ?_, ?_⟩
      · simp [ByteString.cons_append, ByteString.empty_append]
      · intro rest
        simpa [ByteString.cons_append, ByteString.empty_append]
          using StrChar.escLone (m := m) hm hx hs

/-- A string reading splits into the body's bytes and the closing quote; the same
code points read against any tail. -/
theorem strChars_decomp {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) :
    ∃ body : Bytes, b = body ++ (0x22 +: rest) ∧
      ∀ rest' : Bytes, StrChars m (body ++ (0x22 +: rest')) cs rest' := by
  induction h with
  | @nil rr =>
      refine ⟨empty, ?_, ?_⟩
      · rw [ByteString.empty_append]
      · intro rest'; rw [ByteString.empty_append]; exact StrChars.nil
  | @cons bb cc mm rr cs' hchar hrest ih =>
      obtain ⟨cb, hb, hcharall⟩ := strChar_append hchar
      obtain ⟨bodyR, hmid, hrestall⟩ := ih
      refine ⟨cb ++ bodyR, ?_, ?_⟩
      · rw [hb, hmid, ByteString.append_assoc]
      · intro rest'
        rw [ByteString.append_assoc]
        exact StrChars.cons (hcharall (bodyR ++ (0x22 +: rest'))) (hrestall rest')

/-- Each character consumes bytes. -/
theorem strChar_length_le {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) : mid.length ≤ b.length := by
  obtain ⟨cb, hb, -⟩ := strChar_append h
  have := congrArg ByteString.length hb
  rw [ByteString.length_append] at this
  omega

/-- A string reading has its quote after its body. -/
theorem strChars_length {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : rest.length + 1 ≤ b.length := by
  obtain ⟨body, hb, -⟩ := strChars_decomp h
  have := congrArg ByteString.length hb
  rw [ByteString.length_append, ByteString.length_cons] at this
  omega

/-- A four-digit hex value has each digit valued. -/
theorem hex4_vals {a b c d : UInt8} {x : Nat} (h : Hex4 a b c d = some x) :
    (∃ w, HexVal a = some w) ∧ (∃ w, HexVal b = some w) ∧
      (∃ w, HexVal c = some w) ∧ (∃ w, HexVal d = some w) := by
  unfold Hex4 at h
  cases ha : HexVal a with
  | none => rw [ha] at h; simp at h
  | some va =>
    cases hb : HexVal b with
    | none => rw [ha, hb] at h; simp at h
    | some vb =>
      cases hc : HexVal c with
      | none => rw [ha, hb, hc] at h; simp at h
      | some vc =>
        cases hd : HexVal d with
        | none => rw [ha, hb, hc, hd] at h; simp at h
        | some vd => exact ⟨⟨va, rfl⟩, ⟨vb, rfl⟩, ⟨vc, rfl⟩, ⟨vd, rfl⟩⟩

/-- A byte below a lead byte's range is neither the quote nor the backslash. -/
theorem ne_quote_backslash_of_le {b : UInt8} {n : UInt8} (h : n ≤ b)
    (hq : ¬ n ≤ 0x22) (hb : ¬ n ≤ 0x5C) : b ≠ 0x22 ∧ b ≠ 0x5C := by
  constructor
  · intro hh; subst hh; exact absurd h hq
  · intro hh; subst hh; exact absurd h hb

/-- A UTF-8 character advances the closing-quote scan by its encoding's
length; the quote and backslash exclusions are those of the `unescaped`
character clause. -/
theorem findCloseFrom_utf8Char {b : Bytes} {c : Nat} {r : Bytes}
    (h : Utf8Char b c r) (k : Nat) (hq : c ≠ 0x22) (hb : c ≠ 0x5C) :
    findCloseFrom b.toList k = findCloseFrom r.toList (k + (b.length - r.length)) := by
  cases h with
  | one hlt =>
      rename_i u
      have huq : u ≠ 0x22 := by intro hh; apply hq; simp [hh]
      have hub : u ≠ 0x5C := by intro hh; apply hb; simp [hh]
      rw [findCloseFrom_byte1 huq hub]
      congr 1
      simp only [ByteString.length_cons]; omega
  | two h0 h0' h1 h1' =>
      have n0 := ne_quote_backslash_of_le h0 (by decide) (by decide)
      have n1 := ne_quote_backslash_of_ge80 h1
      rw [findCloseFrom_pair n0.1 n0.2 n1.1 n1.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | three₀ h1 h1' h2 h2' =>
      have n0 := ne_quote_backslash_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xE0)
      have n1 := ne_quote_backslash_of_ge80
        (Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xA0) h1)
      have n2 := ne_quote_backslash_of_ge80 h2
      rw [findCloseFrom_three n0.1 n0.2 n1.1 n1.2 n2.1 n2.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | three₁ h0 h0' h1 h1' h2 h2' =>
      have n0 := ne_quote_backslash_of_le h0 (by decide) (by decide)
      have n1 := ne_quote_backslash_of_ge80 h1
      have n2 := ne_quote_backslash_of_ge80 h2
      rw [findCloseFrom_three n0.1 n0.2 n1.1 n1.2 n2.1 n2.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | three₂ h1 h1' h2 h2' =>
      have n0 := ne_quote_backslash_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xED)
      have n1 := ne_quote_backslash_of_ge80 h1
      have n2 := ne_quote_backslash_of_ge80 h2
      rw [findCloseFrom_three n0.1 n0.2 n1.1 n1.2 n2.1 n2.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | three₃ h0 h0' h1 h1' h2 h2' =>
      have n0 := ne_quote_backslash_of_le h0 (by decide) (by decide)
      have n1 := ne_quote_backslash_of_ge80 h1
      have n2 := ne_quote_backslash_of_ge80 h2
      rw [findCloseFrom_three n0.1 n0.2 n1.1 n1.2 n2.1 n2.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | four₀ h1 h1' h2 h2' h3 h3' =>
      have n0 := ne_quote_backslash_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xF0)
      have n1 := ne_quote_backslash_of_ge80
        (Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0x90) h1)
      have n2 := ne_quote_backslash_of_ge80 h2
      have n3 := ne_quote_backslash_of_ge80 h3
      rw [findCloseFrom_four n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      have n0 := ne_quote_backslash_of_le h0 (by decide) (by decide)
      have n1 := ne_quote_backslash_of_ge80 h1
      have n2 := ne_quote_backslash_of_ge80 h2
      have n3 := ne_quote_backslash_of_ge80 h3
      rw [findCloseFrom_four n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | four₂ h1 h1' h2 h2' h3 h3' =>
      have n0 := ne_quote_backslash_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xF4)
      have n1 := ne_quote_backslash_of_ge80 h1
      have n2 := ne_quote_backslash_of_ge80 h2
      have n3 := ne_quote_backslash_of_ge80 h3
      rw [findCloseFrom_four n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2]
      congr 1
      simp only [ByteString.length_cons]; omega

/-- One string character advances the closing-quote scan by its encoding's
length. -/
theorem findCloseFrom_strChar {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) (k : Nat) :
    findCloseFrom b.toList k = findCloseFrom mid.toList (k + (b.length - mid.length)) := by
  cases h with
  | unescaped hu hctrl hq hb hm =>
      exact findCloseFrom_utf8Char hu k hq hb
  | short he =>
      rw [findCloseFrom_esc2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | escU hx hs hm =>
      obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
      have n0 := hexVal_ne hv0
      have n1 := hexVal_ne hv1
      have n2 := hexVal_ne hv2
      have n3 := hexVal_ne hv3
      rw [findCloseFrom_esc6 n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | escPair hhi hlo hh hl hc hm =>
      obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hhi
      obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ := hex4_vals hlo
      have n0 := hexVal_ne hv0
      have n1 := hexVal_ne hv1
      have n2 := hexVal_ne hv2
      have n3 := hexVal_ne hv3
      have m0 := hexVal_ne hw0
      have m1 := hexVal_ne hw1
      have m2 := hexVal_ne hw2
      have m3 := hexVal_ne hw3
      rw [findCloseFrom_esc12 n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2
        m0.1 m0.2 m1.1 m1.2 m2.1 m2.2 m3.1 m3.2]
      congr 1
      simp only [ByteString.length_cons]; omega
  | escLone hm hx hs =>
      obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
      have n0 := hexVal_ne hv0
      have n1 := hexVal_ne hv1
      have n2 := hexVal_ne hv2
      have n3 := hexVal_ne hv3
      rw [findCloseFrom_esc6 n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2]
      congr 1
      simp only [ByteString.length_cons]; omega

/-- A whole string reading advances the closing-quote scan past its body. -/
theorem findCloseFrom_strChars {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) (k : Nat) :
    findCloseFrom b.toList k = some (k + (b.length - rest.length - 1)) := by
  induction h generalizing k with
  | @nil rr =>
      rw [show (0x22 +: rr).length - rr.length - 1 = 0 by
        simp only [ByteString.length_cons]; omega]
      simp only [ByteString.toList_cons]
      exact findCloseFrom_quote
  | @cons bb cc mm rr cs' hchar hrest ih =>
      rw [findCloseFrom_strChar hchar k, ih (k + (bb.length - mm.length))]
      congr 1
      have hle : mm.length ≤ bb.length := strChar_length_le hchar
      have hlt : rr.length + 1 ≤ mm.length := strChars_length hrest
      omega

/-- A reading of `bs[q+1..]` puts its closing quote at `bs.length - rest.length - 1`. -/
theorem findClose_spec {bs : Bytes} {q : Nat} {cs : List Nat} {rest : Bytes}
    (hq : bs[q]? = some 0x22)
    (h : StrChars .strict (bs.drop (q + 1)) cs rest) :
    findClose bs q = some (bs.length - rest.length - 1) ∧
      bs.drop (bs.length - rest.length - 1) = 0x22 +: rest := by
  obtain ⟨body, hb, -⟩ := strChars_decomp h
  have hb' : (bs.drop (q + 1)) = body ++ (0x22 +: rest) := hb
  have hlen : (bs.drop (q + 1)).length = bs.length - (q + 1) :=
    ByteString.length_drop bs (q + 1)
  have hrest : rest.length + 1 ≤ bs.length - (q + 1) := by
    have := congrArg ByteString.length hb'
    rw [ByteString.length_append, ByteString.length_cons, hlen] at this
    omega
  have hblen : body.length = bs.length - (q + 1) - rest.length - 1 := by
    have := congrArg ByteString.length hb'
    rw [ByteString.length_append, ByteString.length_cons, hlen] at this
    omega
  have hge : q + 1 ≤ bs.length := by
    have hpos : 0 < (bs.drop (q + 1)).length := by
      rw [hb']
      simp only [ByteString.length_append, ByteString.length_cons]
      omega
    omega
  constructor
  · unfold findClose
    rw [findCloseFrom_strChars h (q + 1)]
    congr 1
    have hle : rest.length + 1 ≤ (bs.drop (q + 1)).length := strChars_length h
    omega
  · have hdrop : (bs.drop (q + 1)).drop body.length = 0x22 +: rest := by
      rw [hb']
      exact ByteString.drop_left body (0x22 +: rest)
    have hidx : bs.length - rest.length - 1 = (q + 1) + body.length := by omega
    rw [hidx]
    rw [← ByteString.drop_drop (bs := bs) (i := body.length) (j := q + 1)]
    exact hdrop

/-- The closing-quote scan's result is the quote at that index, with no
unescaped quote before it. -/
theorem findClose_closed {bs : Bytes} {q close : Nat}
    (hq : bs[q]? = some 0x22) (h : findClose bs q = some close) :
    close < bs.length ∧ bs[close]? = some 0x22 ∧
      ∀ j, q + 1 ≤ j → j < close → bs[j]? = some 0x22 → bs[j - 1]? = some 0x5C := by
  have h' : findCloseFrom (bs.drop (q + 1)).toList (q + 1) = some close := h
  have hge : q + 1 ≤ close := findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close h'
  have hget := findCloseFrom_get (bs.drop (q + 1)).toList (q + 1) close h'
  have hlist : bs.toList[close]? = some 0x22 := by
    have hdrop : (bs.drop (q + 1)).toList = bs.toList.drop (q + 1) := by
      simp
    rw [hdrop, List.getElem?_drop] at hget
    rwa [show q + 1 + (close - (q + 1)) = close by omega] at hget
  have hbclose : bs[close]? = some 0x22 := by
    rwa [ByteString.toList_getElem?_eq_getElem?] at hlist
  have hlt : close < bs.length := by
    obtain ⟨hlen', -⟩ := List.getElem?_eq_some_iff.mp hlist
    simpa using hlen'
  refine ⟨hlt, hbclose, ?_⟩
  intro j hj1 hj2 hbj
  have hbj' : bs.toList[j]? = some 0x22 := by
    rwa [ByteString.toList_getElem?_eq_getElem?]
  have hlj : (bs.drop (q + 1)).toList[j - (q + 1)]? = some 0x22 := by
    have hdrop : (bs.drop (q + 1)).toList = bs.toList.drop (q + 1) := by
      simp
    rw [hdrop, List.getElem?_drop]
    rw [show q + 1 + (j - (q + 1)) = j by omega]
    exact hbj'
  have hno := findCloseFrom_noQuote (bs.drop (q + 1)).toList (q + 1) close h'
    j hj1 hj2 hlj
  have hgt : q + 1 < j := hno.1
  have hprev : (bs.drop (q + 1)).toList[j - (q + 1) - 1]? = some 0x5C := hno.2
  have hprev' : bs.toList[j - 1]? = some 0x5C := by
    have hdrop : (bs.drop (q + 1)).toList = bs.toList.drop (q + 1) := by
      simp
    rw [hdrop, List.getElem?_drop] at hprev
    rwa [show q + 1 + (j - (q + 1) - 1) = j - 1 by omega] at hprev
  rwa [ByteString.toList_getElem?_eq_getElem?] at hprev'

/-! ## Byte-string and scan plumbing -/

private theorem list_append_cancel_right {α : Type} {l1 l2 r : List α}
    (h : l1 ++ r = l2 ++ r) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons b bs =>
          simp only [List.nil_append, List.cons_append] at h
          have hl := congrArg List.length h
          simp only [List.length_cons, List.length_append] at hl
          omega
  | cons a as ih =>
      cases l2 with
      | nil =>
          simp only [List.nil_append, List.cons_append] at h
          have hl := congrArg List.length h
          simp only [List.length_cons, List.length_append] at hl
          omega
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨heq, htail⟩ := h
          rw [heq, ih htail]

/-- Appending the same suffix on the right is injective. -/
theorem append_right_cancel {a b c : Bytes} (h : a ++ c = b ++ c) : a = b := by
  apply ByteString.eq_of_toList_eq
  have h' := congrArg (fun x : Bytes => x.toList) h
  rw [ByteString.toList_append, ByteString.toList_append] at h'
  exact list_append_cancel_right h'

private theorem list_take_split {α : Type} {l : List α} {n w : Nat} (h : w ≤ n) :
    l.take n = l.take w ++ (l.drop w).take (n - w) := by
  induction w generalizing n l with
  | zero => simp
  | succ w ih =>
      cases l with
      | nil => simp
      | cons a t =>
          cases n with
          | zero => omega
          | succ n =>
              rw [List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons,
                ih (l := t) (n := n) (by omega), List.cons_append]
              congr 1
              rw [show n - w = (n + 1) - (w + 1) by omega]

/-- A prefix split off a take. -/
theorem string_take_split {bs : Bytes} {n w : Nat} (h : w ≤ n) :
    bs.take n = bs.take w ++ (bs.drop w).take (n - w) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_append, ByteString.toList_take,
    ByteString.toList_take, ByteString.toList_drop]
  exact list_take_split h

/-- The same split at a suffix. -/
theorem drop_take_split {bs : Bytes} {i n w : Nat} (h : w ≤ n) :
    (bs.drop i).take n = (bs.drop i).take w ++ (bs.drop (i + w)).take (n - w) := by
  rw [string_take_split h]
  rw [ByteString.drop_drop (bs := bs) (i := w) (j := i)]

private theorem list_take_left {α : Type} : ∀ (l1 l2 : List α),
    (l1 ++ l2).take l1.length = l1
  | [], _ => rfl
  | a :: t, l2 => by
      simp only [List.cons_append, List.length_cons, List.take_succ_cons]
      rw [list_take_left t l2]

/-- Taking a prefix's own length returns the prefix. -/
theorem take_left (a b : Bytes) : (a ++ b).take a.length = a := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_append, ByteString.length_eq_size,
    ← ByteString.toList_length]
  exact list_take_left a.toList b.toList

/-- A two-byte take of a cons chain. -/
theorem take_two_cons (a b : UInt8) (r : Bytes) :
    (a +: b +: r).take 2 = a +: b +: empty := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_cons, ByteString.toList_empty]
  rfl

/-- The closing quote splits the suffix from a body start. -/
theorem drop_eq_slice_quote {bs : Bytes} {i close : Nat} (hi : i ≤ close)
    (hq : bs[close]? = some 0x22) :
    bs.drop i =
      (bs.drop i).take (close - i) ++ (0x22 +: bs.drop (close + 1)) := by
  conv => lhs; rw [← ByteString.take_append_drop (bs.drop i) (close - i)]
  congr 1
  rw [ByteString.drop_drop (bs := bs) (i := close - i) (j := i)]
  rw [show i + (close - i) = close by omega]
  exact ByteString.drop_eq_getElem_cons hq

/-! ## Character-policy helpers -/

/-- A `Utf8Char`'s code point is a Unicode scalar value. -/
theorem utf8Char_scalar' {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : IsScalar c := by
  unfold IsScalar
  cases h <;>
    simp_all only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] <;>
    constructor <;> omega

/-- A code point below `0x80` is not a noncharacter. -/
theorem isNoncharacter_false_of_lt_80 {n : Nat} (h : n < 0x80) :
    IsNoncharacter n = false := by
  unfold IsNoncharacter
  rw [show n % 0x10000 = n from Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬ 0xFDD0 ≤ n := by omega
  have h2 : n ≠ 0xFFFE := by omega
  have h3 : n ≠ 0xFFFF := by omega
  simp [h1, h2, h3]

/-- An ASCII code point at or above `0x20` is an allowed string character. -/
theorem charAllowed_of_byte {c : Nat} (hc : c < 0x80) (hctrl : 0x20 ≤ c) :
    CharAllowed c := by
  refine ⟨?_, isNoncharacter_false_of_lt_80 hc⟩
  unfold IsScalar
  constructor
  · omega
  · intro hs
    omega

/-- Every short escape's value is an allowed string character. -/
theorem charAllowed_escVal {e : UInt8} {c : Nat} (h : EscVal e = some c) :
    CharAllowed c := by
  unfold EscVal at h
  split at h <;>
    first
    | (simp only [Option.some.injEq] at h; subst h; decide)
    | (simp at h)

/-! ## Hex digits -/

/-- The decoder's hex digit is the vendor's. -/
theorem hexDigit_eq_HexVal (b : UInt8) : hexDigit b = HexVal b := by
  simp only [hexDigit, HexVal, IsDigitB, Bool.and_eq_true, decide_eq_true_eq]

/-- A hex digit's byte value is below `0xED`. -/
theorem hexVal_toNat_lt_ed {b : UInt8} {v : Nat} (h : HexVal b = some v) :
    b.toNat < 0xED := by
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

/-- A hex digit has a value at most fifteen. -/
theorem hexVal_le' {b : UInt8} {v : Nat} (h : HexVal b = some v) : v ≤ 15 := by
  unfold HexVal at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h
    subst h
    simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.toNat_ofNat] at hd
    omega
  · rename_i hd
    split at h
    · rename_i hu
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        UInt8.toNat_ofNat] at hu
      omega
    · split at h
      · rename_i hl
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          UInt8.toNat_ofNat] at hl
        omega
      · simp at h

/-- A four-digit hex value is at most `0xFFFF`. -/
theorem hex4_le' {a b c d : UInt8} {n : Nat} (h : Hex4 a b c d = some n) :
    n ≤ 0xFFFF := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w hx hy hz hw
    simp only [Option.some.injEq] at h
    subst h
    have hx' := hexVal_le' hx
    have hy' := hexVal_le' hy
    have hz' := hexVal_le' hz
    have hw' := hexVal_le' hw
    omega
  · simp at h

/-- The positional value of four hex digits is the nested shift value. -/
theorem hex4_value_eq {v0 v1 v2 v3 : Nat} :
    ((v0 * 16 + v1) * 16 + v2) * 16 + v3 =
      v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 := by
  omega

/-! ## The hex-digit lookaheads -/

/-- One step of `hex4At`. -/
theorem hex4At_step {bs : Bytes} {q qpos k cp idx : Nat} :
    hex4At bs q qpos (k + 1) cp idx =
      (match bs[idx]? with
       | some b =>
           match hexDigit b with
           | some v => hex4At bs q qpos k (cp * 16 + v) (idx + 1)
           | none => .bad ⟨.badEscape, qpos⟩
       | none => .bad ⟨.unexpectedEnd, q⟩) := by
  rw [hex4At]
  rfl

/-- One step of `hex4LowAt`. -/
theorem hex4LowAt_step {bs : Bytes} {q qpos k cp idx : Nat} :
    hex4LowAt bs q qpos (k + 1) cp idx =
      (match bs[idx]? with
       | some b =>
           match hexDigit b with
           | some v => hex4LowAt bs q qpos k (cp * 16 + v) (idx + 1)
           | none => .bad ⟨.unpairedSurrogate, qpos⟩
       | none => .bad ⟨.unexpectedEnd, q⟩) := by
  rw [hex4LowAt]
  rfl

/-- Four hex digits produce their nested value. -/
theorem hex4At_done_of {bs : Bytes} {q qpos : Nat} {h0 h1 h2 h3 : UInt8}
    {v0 v1 v2 v3 : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hv0 : hexDigit h0 = some v0) (hv1 : hexDigit h1 = some v1)
    (hv2 : hexDigit h2 = some v2) (hv3 : hexDigit h3 = some v3) :
    hex4At bs q qpos 4 0 (qpos + 2) =
      .done (((v0 * 16 + v1) * 16 + v2) * 16 + v3, qpos + 6) := by
  rw [show (4 : Nat) = 3 + 1 from rfl, hex4At_step, hb0]
  simp only [hv0]
  rw [show (3 : Nat) = 2 + 1 from rfl, hex4At_step, hb1]
  simp only [hv1]
  rw [show (2 : Nat) = 1 + 1 from rfl, hex4At_step, hb2]
  simp only [hv2]
  rw [show (1 : Nat) = 0 + 1 from rfl, hex4At_step, hb3]
  simp only [hv3]
  rw [hex4At]
  congr 1
  simp only [Nat.zero_mul, Nat.zero_add]

/-- Four hex digits produce their reference value. -/
theorem hex4At_done_of_Hex4 {bs : Bytes} {q qpos : Nat} {h0 h1 h2 h3 : UInt8}
    {x : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some x) :
    hex4At bs q qpos 4 0 (qpos + 2) = .done (x, qpos + 6) := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
  have d0 : hexDigit h0 = some v0 := (hexDigit_eq_HexVal h0).trans hv0
  have d1 : hexDigit h1 = some v1 := (hexDigit_eq_HexVal h1).trans hv1
  have d2 : hexDigit h2 = some v2 := (hexDigit_eq_HexVal h2).trans hv2
  have d3 : hexDigit h3 = some v3 := (hexDigit_eq_HexVal h3).trans hv3
  rw [hex4At_done_of hb0 hb1 hb2 hb3 d0 d1 d2 d3]
  congr 1
  simp only [Prod.mk.injEq]
  constructor
  · unfold Hex4 at hx
    rw [hv0, hv1, hv2, hv3] at hx
    simp only [Option.some.injEq] at hx
    rw [hex4_value_eq]
    exact hx
  · trivial

/-- The four-digit low lookahead produces its nested value. -/
theorem hex4LowAt_done_of {bs : Bytes} {q qpos : Nat} {h0 h1 h2 h3 : UInt8}
    {v0 v1 v2 v3 : Nat}
    (hb0 : bs[qpos + 8]? = some h0) (hb1 : bs[qpos + 9]? = some h1)
    (hb2 : bs[qpos + 10]? = some h2) (hb3 : bs[qpos + 11]? = some h3)
    (hv0 : hexDigit h0 = some v0) (hv1 : hexDigit h1 = some v1)
    (hv2 : hexDigit h2 = some v2) (hv3 : hexDigit h3 = some v3) :
    hex4LowAt bs q qpos 4 0 (qpos + 8) =
      .done (((v0 * 16 + v1) * 16 + v2) * 16 + v3, qpos + 12) := by
  rw [show (4 : Nat) = 3 + 1 from rfl, hex4LowAt_step, hb0]
  simp only [hv0]
  rw [show (3 : Nat) = 2 + 1 from rfl, hex4LowAt_step, hb1]
  simp only [hv1]
  rw [show (2 : Nat) = 1 + 1 from rfl, hex4LowAt_step, hb2]
  simp only [hv2]
  rw [show (1 : Nat) = 0 + 1 from rfl, hex4LowAt_step, hb3]
  simp only [hv3]
  rw [hex4LowAt]
  congr 1
  simp only [Nat.zero_mul, Nat.zero_add]

/-- The four-digit low lookahead produces its reference value. -/
theorem hex4LowAt_done_of_Hex4 {bs : Bytes} {q qpos : Nat}
    {h0 h1 h2 h3 : UInt8} {x : Nat}
    (hb0 : bs[qpos + 8]? = some h0) (hb1 : bs[qpos + 9]? = some h1)
    (hb2 : bs[qpos + 10]? = some h2) (hb3 : bs[qpos + 11]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some x) :
    hex4LowAt bs q qpos 4 0 (qpos + 8) = .done (x, qpos + 12) := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
  have d0 : hexDigit h0 = some v0 := (hexDigit_eq_HexVal h0).trans hv0
  have d1 : hexDigit h1 = some v1 := (hexDigit_eq_HexVal h1).trans hv1
  have d2 : hexDigit h2 = some v2 := (hexDigit_eq_HexVal h2).trans hv2
  have d3 : hexDigit h3 = some v3 := (hexDigit_eq_HexVal h3).trans hv3
  rw [hex4LowAt_done_of hb0 hb1 hb2 hb3 d0 d1 d2 d3]
  congr 1
  simp only [Prod.mk.injEq]
  constructor
  · unfold Hex4 at hx
    rw [hv0, hv1, hv2, hv3] at hx
    simp only [Option.some.injEq] at hx
    rw [hex4_value_eq]
    exact hx
  · trivial

/-- One successful `hex4At` step peels its byte. -/
theorem hex4At_succ_done_inv {bs : Bytes} {q qpos k cp idx x next : Nat}
    (h : hex4At bs q qpos (k + 1) cp idx = .done (x, next)) :
    ∃ b v, bs[idx]? = some b ∧ hexDigit b = some v ∧
      hex4At bs q qpos k (cp * 16 + v) (idx + 1) = .done (x, next) := by
  rw [hex4At_step] at h
  cases hb : bs[idx]? with
  | none => simp only [hb] at h; simp at h
  | some b =>
      cases hv : hexDigit b with
      | none => simp only [hb, hv] at h; simp at h
      | some v =>
          refine ⟨b, v, rfl, hv, ?_⟩
          simpa only [hb, hv] using h

/-- One successful `hex4LowAt` step peels its byte. -/
theorem hex4LowAt_succ_done_inv {bs : Bytes} {q qpos k cp idx x next : Nat}
    (h : hex4LowAt bs q qpos (k + 1) cp idx = .done (x, next)) :
    ∃ b v, bs[idx]? = some b ∧ hexDigit b = some v ∧
      hex4LowAt bs q qpos k (cp * 16 + v) (idx + 1) = .done (x, next) := by
  rw [hex4LowAt_step] at h
  cases hb : bs[idx]? with
  | none => simp only [hb] at h; simp at h
  | some b =>
      cases hv : hexDigit b with
      | none => simp only [hb, hv] at h; simp at h
      | some v =>
          refine ⟨b, v, rfl, hv, ?_⟩
          simpa only [hb, hv] using h

/-- What a successful `hex4At` says about its four bytes. -/
theorem hex4At_done_inv {bs : Bytes} {q qpos x next : Nat}
    (h : hex4At bs q qpos 4 0 (qpos + 2) = .done (x, next)) :
    next = qpos + 6 ∧
      ∃ h0 h1 h2 h3 : UInt8,
        bs[qpos + 2]? = some h0 ∧ bs[qpos + 3]? = some h1 ∧
        bs[qpos + 4]? = some h2 ∧ bs[qpos + 5]? = some h3 ∧
        Hex4 h0 h1 h2 h3 = some x := by
  obtain ⟨h0, v0, hb0, hv0, s1⟩ := hex4At_succ_done_inv h
  obtain ⟨h1, v1, hb1, hv1, s2⟩ := hex4At_succ_done_inv s1
  obtain ⟨h2, v2, hb2, hv2, s3⟩ := hex4At_succ_done_inv s2
  obtain ⟨h3, v3, hb3, hv3, s4⟩ := hex4At_succ_done_inv s3
  rw [hex4At] at s4
  injection s4 with hpair
  injection hpair with hval hnext
  have hb1' : bs[qpos + 3]? = some h1 := by
    rwa [show (qpos + 2) + 1 = qpos + 3 by omega] at hb1
  have hb2' : bs[qpos + 4]? = some h2 := by
    rwa [show (qpos + 2) + 1 + 1 = qpos + 4 by omega] at hb2
  have hb3' : bs[qpos + 5]? = some h3 := by
    rwa [show (qpos + 2) + 1 + 1 + 1 = qpos + 5 by omega] at hb3
  have e0 : HexVal h0 = some v0 := (hexDigit_eq_HexVal h0).symm.trans hv0
  have e1 : HexVal h1 = some v1 := (hexDigit_eq_HexVal h1).symm.trans hv1
  have e2 : HexVal h2 = some v2 := (hexDigit_eq_HexVal h2).symm.trans hv2
  have e3 : HexVal h3 = some v3 := (hexDigit_eq_HexVal h3).symm.trans hv3
  refine ⟨hnext.symm, h0, h1, h2, h3, hb0, hb1', hb2', hb3', ?_⟩
  unfold Hex4
  rw [e0, e1, e2, e3]
  simp only []
  simp only [Nat.zero_mul, Nat.zero_add] at hval
  rw [← hex4_value_eq]
  rw [hval]

/-- What a successful `hex4LowAt` says about its four bytes. -/
theorem hex4LowAt_done_inv {bs : Bytes} {q qpos x next : Nat}
    (h : hex4LowAt bs q qpos 4 0 (qpos + 8) = .done (x, next)) :
    next = qpos + 12 ∧
      ∃ h0 h1 h2 h3 : UInt8,
        bs[qpos + 8]? = some h0 ∧ bs[qpos + 9]? = some h1 ∧
        bs[qpos + 10]? = some h2 ∧ bs[qpos + 11]? = some h3 ∧
        Hex4 h0 h1 h2 h3 = some x := by
  obtain ⟨h0, v0, hb0, hv0, s1⟩ := hex4LowAt_succ_done_inv h
  obtain ⟨h1, v1, hb1, hv1, s2⟩ := hex4LowAt_succ_done_inv s1
  obtain ⟨h2, v2, hb2, hv2, s3⟩ := hex4LowAt_succ_done_inv s2
  obtain ⟨h3, v3, hb3, hv3, s4⟩ := hex4LowAt_succ_done_inv s3
  rw [hex4LowAt] at s4
  injection s4 with hpair
  injection hpair with hval hnext
  have hb1' : bs[qpos + 9]? = some h1 := by
    rwa [show (qpos + 8) + 1 = qpos + 9 by omega] at hb1
  have hb2' : bs[qpos + 10]? = some h2 := by
    rwa [show (qpos + 8) + 1 + 1 = qpos + 10 by omega] at hb2
  have hb3' : bs[qpos + 11]? = some h3 := by
    rwa [show (qpos + 8) + 1 + 1 + 1 = qpos + 11 by omega] at hb3
  have e0 : HexVal h0 = some v0 := (hexDigit_eq_HexVal h0).symm.trans hv0
  have e1 : HexVal h1 = some v1 := (hexDigit_eq_HexVal h1).symm.trans hv1
  have e2 : HexVal h2 = some v2 := (hexDigit_eq_HexVal h2).symm.trans hv2
  have e3 : HexVal h3 = some v3 := (hexDigit_eq_HexVal h3).symm.trans hv3
  refine ⟨hnext.symm, h0, h1, h2, h3, hb0, hb1', hb2', hb3', ?_⟩
  unfold Hex4
  rw [e0, e1, e2, e3]
  simp only []
  simp only [Nat.zero_mul, Nat.zero_add] at hval
  rw [← hex4_value_eq]
  rw [hval]

/-! ## The escape lookahead -/

/-- A short escape's step. -/
theorem escapeAt_short {bs : Bytes} {q qpos : Nat} {e : UInt8} {c : Nat}
    (he : EscVal e = some c) :
    escapeAt bs q qpos e = .done (c, qpos + 2) := by
  unfold escapeAt
  rw [he]

/-- A `\u` escape with a scalar, allowed code point. -/
theorem escapeAt_escU_done {bs : Bytes} {q qpos : Nat} {h0 h1 h2 h3 : UInt8}
    {c : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some c)
    (hs : ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF))
    (hnc : IsNoncharacter c = false) :
    escapeAt bs q qpos 0x75 = .done (c, qpos + 6) := by
  unfold escapeAt
  rw [show EscVal (0x75 : UInt8) = none from rfl]
  simp only []
  rw [if_pos trivial]
  rw [hex4At_done_of_Hex4 hb0 hb1 hb2 hb3 hx]
  simp only []
  rw [if_neg hs]
  have hnc' : IsNoncharacter c ≠ true := by rw [hnc]; simp
  rw [if_neg hnc']

/-- A surrogate-pair escape. -/
theorem escapeAt_escPair_done {bs : Bytes} {q qpos : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8} {hi lo c : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hb4 : bs[qpos + 6]? = some 0x5C) (hb5 : bs[qpos + 7]? = some 0x75)
    (hb6 : bs[qpos + 8]? = some l0) (hb7 : bs[qpos + 9]? = some l1)
    (hb8 : bs[qpos + 10]? = some l2) (hb9 : bs[qpos + 11]? = some l3)
    (hhi : Hex4 h0 h1 h2 h3 = some hi) (hlo : Hex4 l0 l1 l2 l3 = some lo)
    (hhigh : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hlow : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hc : c = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))
    (hnc : IsNoncharacter c = false) :
    escapeAt bs q qpos 0x75 = .done (c, qpos + 12) := by
  unfold escapeAt
  rw [show EscVal (0x75 : UInt8) = none from rfl]
  simp only []
  rw [if_pos trivial]
  rw [hex4At_done_of_Hex4 hb0 hb1 hb2 hb3 hhi]
  simp only []
  rw [if_pos (show 0xD800 ≤ hi ∧ hi ≤ 0xDFFF from ⟨hhigh.1, by omega⟩)]
  rw [if_neg (by omega : ¬ 0xDC00 ≤ hi)]
  rw [hb4]
  simp only []
  rw [if_neg (by decide : ¬ ((0x5C : UInt8) ≠ 0x5C))]
  rw [hb5]
  simp only []
  rw [if_neg (by decide : ¬ ((0x75 : UInt8) ≠ 0x75))]
  rw [hex4LowAt_done_of_Hex4 hb6 hb7 hb8 hb9 hlo]
  simp only []
  rw [if_pos hlow]
  have hnc' : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) ≠ true := by
    rw [← hc]; rw [hnc]; simp
  rw [if_neg hnc']
  rw [← hc]


/-! ## Inverting a successful escape -/

/-- What a successful escape step means. -/
theorem escapeAt_done_inv {bs : Bytes} {q qpos : Nat} {e : UInt8} {c next : Nat}
    (h : escapeAt bs q qpos e = .done (c, next)) :
    (∃ c', EscVal e = some c' ∧ c = c' ∧ next = qpos + 2) ∨
    (e = 0x75 ∧
      ((∃ h0 h1 h2 h3 : UInt8,
          bs[qpos + 2]? = some h0 ∧ bs[qpos + 3]? = some h1 ∧
          bs[qpos + 4]? = some h2 ∧ bs[qpos + 5]? = some h3 ∧
          Hex4 h0 h1 h2 h3 = some c ∧
          ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF) ∧ IsNoncharacter c = false ∧ next = qpos + 6) ∨
       (∃ h0 h1 h2 h3 l0 l1 l2 l3 : UInt8, ∃ hi lo : Nat,
          bs[qpos + 2]? = some h0 ∧ bs[qpos + 3]? = some h1 ∧
          bs[qpos + 4]? = some h2 ∧ bs[qpos + 5]? = some h3 ∧
          bs[qpos + 6]? = some 0x5C ∧ bs[qpos + 7]? = some 0x75 ∧
          bs[qpos + 8]? = some l0 ∧ bs[qpos + 9]? = some l1 ∧
          bs[qpos + 10]? = some l2 ∧ bs[qpos + 11]? = some l3 ∧
          Hex4 h0 h1 h2 h3 = some hi ∧ Hex4 l0 l1 l2 l3 = some lo ∧
          0xD800 ≤ hi ∧ hi ≤ 0xDBFF ∧ 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF ∧
          c = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) ∧
          IsNoncharacter c = false ∧ next = qpos + 12))) := by
  unfold escapeAt at h
  cases he : EscVal e with
  | some c' =>
      simp only [he] at h
      injection h with hpair
      injection hpair with hc hn
      exact Or.inl ⟨c', rfl, hc.symm, hn.symm⟩
  | none =>
      simp only [he] at h
      by_cases he75 : e = 0x75
      · rw [if_pos he75] at h
        cases hx : hex4At bs q qpos 4 0 (qpos + 2) with
        | done p =>
            obtain ⟨cp0, next0⟩ := p
            simp only [hx] at h
            by_cases hs1 : (0xD800 ≤ cp0 ∧ cp0 ≤ 0xDFFF)
            · rw [if_pos hs1] at h
              by_cases hs2 : 0xDC00 ≤ cp0
              · rw [if_pos hs2] at h
                simp at h
              · rw [if_neg hs2] at h
                obtain ⟨hnext0, h0, h1, h2, h3, hb0, hb1, hb2, hb3, hHex⟩ :=
                  hex4At_done_inv hx
                rw [hnext0] at h
                rw [show qpos + 6 + 1 = qpos + 7 by omega,
                  show qpos + 6 + 2 = qpos + 8 by omega] at h
                have hb4q : bs[qpos + 6]? = some 0x5C := by
                  cases hb : bs[qpos + 6]? with
                  | none => rw [hb] at h; simp at h
                  | some b1 =>
                      by_cases hc1 : b1 = 0x5C
                      · subst hc1; rfl
                      · simp only [hb] at h; rw [if_pos hc1] at h; simp at h
                rw [hb4q] at h
                simp only [] at h
                have hb5q : bs[qpos + 7]? = some 0x75 := by
                  cases hb : bs[qpos + 7]? with
                  | none => rw [hb] at h; simp at h
                  | some b2 =>
                      by_cases hc2 : b2 = 0x75
                      · subst hc2; rfl
                      · simp only [hb] at h; rw [if_pos hc2] at h; simp at h
                rw [hb5q] at h
                simp only [] at h
                cases hy : hex4LowAt bs q qpos 4 0 (qpos + 8) with
                | done p2 =>
                    obtain ⟨lo, next2⟩ := p2
                    simp only [hy] at h
                    by_cases hl : (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
                    · rw [if_pos hl] at h
                      by_cases hnc : IsNoncharacter
                          (0x10000 + (cp0 - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                      · rw [if_pos hnc] at h; simp at h
                      · rw [if_neg hnc] at h
                        obtain ⟨hnext2, l0, l1, l2, l3, hb6, hb7, hb8, hb9, hHex2⟩ :=
                          hex4LowAt_done_inv hy
                        injection h with hpairp
                        injection hpairp with hvalp hnextp
                        have hnc' : IsNoncharacter c = false := by
                          cases hh : IsNoncharacter c with
                          | false => rfl
                          | true => exact absurd (by rw [hvalp]; exact hh) hnc
                        refine Or.inr ⟨he75, Or.inr ⟨h0, h1, h2, h3, l0, l1, l2, l3,
                          cp0, lo, hb0, hb1, hb2, hb3, hb4q, hb5q, hb6, hb7, hb8, hb9,
                          hHex, hHex2, hs1.1, by omega, hl.1, hl.2, hvalp.symm, hnc',
                          hnextp.symm.trans hnext2⟩⟩
                    · rw [if_neg hl] at h; simp at h
                | bad r => simp only [hy] at h; simp at h
                | depth o => simp only [hy] at h; simp at h
                | exhausted => simp only [hy] at h; simp at h
            · rw [if_neg hs1] at h
              by_cases hnc : IsNoncharacter cp0 = true
              · rw [if_pos hnc] at h; simp at h
              · rw [if_neg hnc] at h
                injection h with hpair
                injection hpair with hc hn
                obtain ⟨hnext0, h0, h1, h2, h3, hb0, hb1, hb2, hb3, hHex⟩ :=
                  hex4At_done_inv hx
                have hHexc : Hex4 h0 h1 h2 h3 = some c := by
                  rw [← hc]; exact hHex
                have hnc' : IsNoncharacter c = false := by
                  cases hh : IsNoncharacter c with
                  | false => rfl
                  | true => exact absurd (by rw [hc]; exact hh) hnc
                exact Or.inr ⟨he75, Or.inl ⟨h0, h1, h2, h3, hb0, hb1, hb2, hb3,
                  hHexc, (by rw [← hc]; exact hs1), hnc',
                  hn.symm.trans hnext0⟩⟩
        | bad r => simp only [hx] at h; simp at h
        | depth o => simp only [hx] at h; simp at h
        | exhausted => simp only [hx] at h; simp at h
      · rw [if_neg he75] at h
        simp at h

/-! ## Byte takes and drops for the escape shapes -/

theorem take_six_cons (a b c d e f : UInt8) (r : Bytes) :
    (a +: b +: c +: d +: e +: f +: r).take 6 =
      a +: b +: c +: d +: e +: f +: empty := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_cons, ByteString.toList_empty]
  rfl

theorem take_twelve_cons (a b c d e f g h i j k l : UInt8) (r : Bytes) :
    (a +: b +: c +: d +: e +: f +: g +: h +: i +: j +: k +: l +: r).take 12 =
      a +: b +: c +: d +: e +: f +: g +: h +: i +: j +: k +: l +: empty := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_cons, ByteString.toList_empty]
  rfl

/-! ## Suffix-scan invariants -/

/-- A successful suffix scan finds its byte. -/
theorem findCloseFrom_head_some {bs : Bytes} {i close : Nat}
    (h : findCloseFrom (bs.drop i).toList i = some close) (hi : i < close) :
    ∃ b, bs[i]? = some b := by
  cases hb : bs[i]? with
  | some b => exact ⟨b, rfl⟩
  | none =>
      have hge : bs.length ≤ i := ge_of_getElem?_eq_none hb
      have hd : bs.drop i = empty := by
        apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_drop, ByteString.toList_empty]
        exact List.drop_eq_nil_of_le (by simpa using hge)
      rw [hd] at h
      simp [findCloseFrom] at h

/-- A scan position before the result is not a quote. -/
theorem findCloseFrom_head_ne_quote {bs : Bytes} {i close : Nat}
    (h : findCloseFrom (bs.drop i).toList i = some close) (hi : i < close) :
    ∀ b, bs[i]? = some b → b ≠ 0x22 := by
  intro b hb hq
  have hd : (bs.drop i).toList = 0x22 :: (bs.drop (i + 1)).toList := by
    rw [show bs.drop i = b +: bs.drop (i + 1) from ByteString.drop_eq_getElem_cons hb, hq,
      ByteString.toList_cons]
  have h' := h
  rw [hd, findCloseFrom_quote] at h'
  injection h' with hh
  omega

/-- A suffix scan's result is a quote. -/
theorem findCloseFrom_close_get {bs : Bytes} {i close : Nat}
    (h : findCloseFrom (bs.drop i).toList i = some close) :
    bs[close]? = some 0x22 := by
  have hget := findCloseFrom_get (bs.drop i).toList i close h
  have hge := findCloseFrom_ge (bs.drop i).toList i close h
  rw [ByteString.toList_drop, List.getElem?_drop] at hget
  rwa [show i + (close - i) = close by omega,
    ByteString.toList_getElem?_eq_getElem?] at hget

/-- A raw UTF-8 unit advances the suffix scan. -/
theorem scan_advance_utf8 {bs : Bytes} {i close c k : Nat} {r : Bytes}
    (hscan : findCloseFrom (bs.drop i).toList i = some close)
    (hchar : Utf8Char (bs.drop i) c r) (hdrop : r = bs.drop (i + k))
    (hlen : (bs.drop i).length = r.length + k)
    (hq : c ≠ 0x22) (hb : c ≠ 0x5C) :
    findCloseFrom (bs.drop (i + k)).toList (i + k) = some close := by
  have h := findCloseFrom_utf8Char hchar i hq hb
  rw [hscan] at h
  rw [hdrop] at h
  have h1 : (bs.drop (i + k)).length = (bs.drop i).length - k := by
    rw [← ByteString.drop_drop (bs := bs) (i := k) (j := i)]
    exact ByteString.length_drop (bs.drop i) k
  rw [show (bs.drop i).length - (bs.drop (i + k)).length = k from by omega] at h
  exact h.symm

/-- An escape pair advances the suffix scan. -/
theorem scan_advance_esc2 {bs : Bytes} {i close : Nat} {e : UInt8}
    (hscan : findCloseFrom (bs.drop i).toList i = some close)
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some e) :
    findCloseFrom (bs.drop (i + 2)).toList (i + 2) = some close := by
  have hd : (bs.drop i).toList = 0x5C :: e :: (bs.drop (i + 2)).toList := by
    have h0 : bs.drop i = 0x5C +: bs.drop (i + 1) := ByteString.drop_eq_getElem_cons hb0
    have h1 : bs.drop (i + 1) = e +: bs.drop (i + 2) := ByteString.drop_eq_getElem_cons hb1
    rw [h0, h1, ByteString.toList_cons, ByteString.toList_cons]
  have h := hscan
  rw [show bs.drop i = 0x5C +: e +: bs.drop (i + 2) from by
    rw [ByteString.drop_eq_getElem_cons hb0, ByteString.drop_eq_getElem_cons hb1]] at h
  rw [findCloseFrom_esc2] at h
  exact h

/-- A six-byte escape shape as a drop identity. -/
theorem drop_six_eq {bs : Bytes} {i : Nat} {a b c d e f : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: b +: c +: d +: e +: f +: r) : bs.drop (i + 6) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 6) (j := i), hd]
  rfl

/-- A twelve-byte escape shape as a drop identity. -/
theorem drop_twelve_eq {bs : Bytes} {i : Nat}
    {a b c d e f g h i2 j k l : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: b +: c +: d +: e +: f +: g +: h +: i2 +: j +: k +: l +: r) :
    bs.drop (i + 12) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 12) (j := i), hd]
  rfl

/-- The six-byte hex shape of a `\u` escape. -/
theorem drop_six_hex {bs : Bytes} {i : Nat} {h0 h1 h2 h3 : UInt8}
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3) :
    bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: bs.drop (i + 6) := by
  rw [ByteString.drop_eq_getElem_cons hb0]
  rw [ByteString.drop_eq_getElem_cons hb1]
  rw [show i + 1 + 1 = i + 2 by omega]
  rw [ByteString.drop_eq_getElem_cons hb2]
  rw [show i + 2 + 1 = i + 3 by omega]
  rw [ByteString.drop_eq_getElem_cons hb3]
  rw [show i + 3 + 1 = i + 4 by omega]
  rw [ByteString.drop_eq_getElem_cons hb4]
  rw [show i + 4 + 1 = i + 5 by omega]
  rw [ByteString.drop_eq_getElem_cons hb5]

/-- The twelve-byte surrogate-pair shape. -/
theorem drop_twelve_hex {bs : Bytes} {i : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8}
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3)
    (hb6 : bs[i + 6]? = some 0x5C) (hb7 : bs[i + 7]? = some 0x75)
    (hb8 : bs[i + 8]? = some l0) (hb9 : bs[i + 9]? = some l1)
    (hb10 : bs[i + 10]? = some l2) (hb11 : bs[i + 11]? = some l3) :
    bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
      0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: bs.drop (i + 12) := by
  rw [ByteString.drop_eq_getElem_cons hb0]
  rw [ByteString.drop_eq_getElem_cons hb1]
  rw [show i + 1 + 1 = i + 2 by omega]
  rw [ByteString.drop_eq_getElem_cons hb2]
  rw [show i + 2 + 1 = i + 3 by omega]
  rw [ByteString.drop_eq_getElem_cons hb3]
  rw [show i + 3 + 1 = i + 4 by omega]
  rw [ByteString.drop_eq_getElem_cons hb4]
  rw [show i + 4 + 1 = i + 5 by omega]
  rw [ByteString.drop_eq_getElem_cons hb5]
  rw [show i + 5 + 1 = i + 6 by omega]
  rw [ByteString.drop_eq_getElem_cons hb6]
  rw [show i + 6 + 1 = i + 7 by omega]
  rw [ByteString.drop_eq_getElem_cons hb7]
  rw [show i + 7 + 1 = i + 8 by omega]
  rw [ByteString.drop_eq_getElem_cons hb8]
  rw [show i + 8 + 1 = i + 9 by omega]
  rw [ByteString.drop_eq_getElem_cons hb9]
  rw [show i + 9 + 1 = i + 10 by omega]
  rw [ByteString.drop_eq_getElem_cons hb10]
  rw [show i + 10 + 1 = i + 11 by omega]
  rw [ByteString.drop_eq_getElem_cons hb11]

/-- A `\u` escape advances the suffix scan. -/
theorem scan_advance_esc6 {bs : Bytes} {i close : Nat} {h0 h1 h2 h3 : UInt8} {v : Nat}
    (hscan : findCloseFrom (bs.drop i).toList i = some close)
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some v) :
    findCloseFrom (bs.drop (i + 6)).toList (i + 6) = some close := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
  have n0 := hexVal_ne hv0
  have n1 := hexVal_ne hv1
  have n2 := hexVal_ne hv2
  have n3 := hexVal_ne hv3
  rw [drop_six_hex hb0 hb1 hb2 hb3 hb4 hb5] at hscan
  rw [findCloseFrom_esc6 n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2] at hscan
  exact hscan

/-- A surrogate-pair escape advances the suffix scan. -/
theorem scan_advance_esc12 {bs : Bytes} {i close : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8} {hi lo : Nat}
    (hscan : findCloseFrom (bs.drop i).toList i = some close)
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3)
    (hb6 : bs[i + 6]? = some 0x5C) (hb7 : bs[i + 7]? = some 0x75)
    (hb8 : bs[i + 8]? = some l0) (hb9 : bs[i + 9]? = some l1)
    (hb10 : bs[i + 10]? = some l2) (hb11 : bs[i + 11]? = some l3)
    (hhi : Hex4 h0 h1 h2 h3 = some hi) (hlo : Hex4 l0 l1 l2 l3 = some lo) :
    findCloseFrom (bs.drop (i + 12)).toList (i + 12) = some close := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hhi
  obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ := hex4_vals hlo
  have n0 := hexVal_ne hv0
  have n1 := hexVal_ne hv1
  have n2 := hexVal_ne hv2
  have n3 := hexVal_ne hv3
  have m0 := hexVal_ne hw0
  have m1 := hexVal_ne hw1
  have m2 := hexVal_ne hw2
  have m3 := hexVal_ne hw3
  rw [drop_twelve_hex hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11] at hscan
  rw [findCloseFrom_esc12 n0.1 n0.2 n1.1 n1.2 n2.1 n2.2 n3.1 n3.2
    m0.1 m0.2 m1.1 m1.2 m2.1 m2.2 m3.1 m3.2] at hscan
  exact hscan

/-! ## The body policy scan through the decoder -/

/-- The body slice's mapped list view. -/
theorem slice_map_eq {bs : Bytes} {lo to : Nat} :
    ((bs.drop lo).take (to - lo)).toList.map UInt8.toNat =
      List.take (to - lo) (List.drop lo (List.map UInt8.toNat (ByteArray.toList bs))) := by
  rw [ByteString.toList_take, List.map_take, ByteString.toList_drop, List.map_drop]

/-- `bodyNonchar` reports `none` exactly when the slice scan's flag is clear. -/
theorem bodyNonchar_eq_none_iff {bs : Bytes} {lo to : Nat} :
    bodyNonchar bs lo to = none ↔
      (twScanFrom (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0).nonchar
        = false := by
  unfold bodyNonchar
  change (if (twBodyScan (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)).nonchar = true
      then some (lo + (twBodyScan (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)).nc)
      else none) = none ↔
    (twScanFrom (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0).nonchar
      = false
  split <;> simp_all [twBodyScan]

/-- `bodyNonchar` reports a value exactly when the slice scan's flag is set. -/
theorem bodyNonchar_ne_none_iff {bs : Bytes} {lo to : Nat} :
    bodyNonchar bs lo to ≠ none ↔
      (twScanFrom (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0).nonchar
        = true := by
  constructor
  · intro hne
    cases hf : (twScanFrom (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)
        0 false 0).nonchar with
    | true => rfl
    | false => exact absurd ((bodyNonchar_eq_none_iff).2 hf) hne
  · intro ht heq
    rw [(bodyNonchar_eq_none_iff).1 heq] at ht
    exact absurd ht (by simp)

/-- The noncharacter flag of an `if` is the `if` of the flags. -/
@[simp] theorem TwScan.nonchar_ite {c : Prop} [Decidable c] {a b : TwScan} :
    (if c then a else b).nonchar = if c then a.nonchar else b.nonchar := by
  by_cases h : c <;> simp [h]

/-- The scan's noncharacter flag does not depend on its starting base. -/
theorem twScanFrom_nonchar_base {L : List Nat} (b1 b2 : Nat) :
    (twScanFrom L b1 false 0).nonchar = (twScanFrom L b2 false 0).nonchar := by
  have key : ∀ n, ∀ L : List Nat, L.length = n → ∀ b1 b2,
      (twScanFrom L b1 false 0).nonchar = (twScanFrom L b2 false 0).nonchar := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro L hlen b1 b2
      cases L with
      | nil => simp [twScanFrom, twScanFrom_nil]
      | cons b t =>
        by_cases h1 : b < 0xED
        · rw [twScanFrom_skip h1, twScanFrom_skip h1]
          exact ih t.length (by simp only [List.length_cons] at hlen; omega) t rfl (b1 + 1) (b2 + 1)
        · by_cases h2 : b = 0xED
          · subst h2
            cases t with
            | nil => simp [twScanFrom, twScanFrom_nil]
            | cons b1' t1 =>
                by_cases hs : 0xA0 ≤ b1' ∧ b1' ≤ 0xBF
                · rw [twScanFrom_ed_sur hs.1 hs.2, twScanFrom_ed_sur hs.1 hs.2]
                · rw [twScanFrom_ed_nosur hs, twScanFrom_ed_nosur hs]
                  exact ih (t1.drop 1).length (by
                    simp only [List.length_cons] at hlen
                    simp only [List.length_drop]; omega) (t1.drop 1) rfl (b1 + 3) (b2 + 3)
          · by_cases h3 : b < 0xF0
            · cases t with
              | nil => simp [twScanFrom, twScanFrom_nil]
              | cons b1' t1 =>
                  cases t1 with
                  | nil => simp [twScanFrom, twScanFrom_nil]
                  | cons b2' t2 =>
                      rw [twScanFrom_three (by omega) h2 h3, twScanFrom_three (by omega) h2 h3]
                      by_cases hnc : IsNoncharacter (cp3 b b1' b2') = true
                      · rw [if_pos hnc, if_pos hnc]
                        have e1 : (twScanFrom t2 (b1 + 3) true b1).nonchar = true :=
                          ((twScanFrom_state t2 (b1 + 3) true b1).1 rfl).1
                        have e2 : (twScanFrom t2 (b2 + 3) true b2).nonchar = true :=
                          ((twScanFrom_state t2 (b2 + 3) true b2).1 rfl).1
                        simp only [Bool.false_eq_true, if_false, e1, e2]
                      · rw [if_neg hnc, if_neg hnc]
                        exact ih t2.length (by simp only [List.length_cons] at hlen; omega) t2 rfl
                          (b1 + 3) (b2 + 3)
            · by_cases h4 : b < 0xF5
              · cases t with
                | nil => simp [twScanFrom, twScanFrom_nil]
                | cons b1' t1 =>
                    cases t1 with
                    | nil => simp [twScanFrom, twScanFrom_nil]
                    | cons b2' t2 =>
                        cases t2 with
                        | nil => simp [twScanFrom, twScanFrom_nil]
                        | cons b3' t3 =>
                            rw [twScanFrom_four (by omega) h2 (by omega) h4,
                              twScanFrom_four (by omega) h2 (by omega) h4]
                            by_cases hsur : IsSurrogateCp (cp4 b b1' b2' b3')
                            · rw [if_pos hsur, if_pos hsur]
                            · rw [if_neg hsur, if_neg hsur]
                              by_cases hnc : IsNoncharacter (cp4 b b1' b2' b3') = true
                              · rw [if_pos hnc, if_pos hnc]
                                have e1 : (twScanFrom t3 (b1 + 4) true b1).nonchar = true :=
                                  ((twScanFrom_state t3 (b1 + 4) true b1).1 rfl).1
                                have e2 : (twScanFrom t3 (b2 + 4) true b2).nonchar = true :=
                                  ((twScanFrom_state t3 (b2 + 4) true b2).1 rfl).1
                                simp only [Bool.false_eq_true, if_false, e1, e2]
                              · rw [if_neg hnc, if_neg hnc]
                                exact ih t3.length (by simp only [List.length_cons] at hlen; omega) t3 rfl
                                  (b1 + 4) (b2 + 4)
              · rw [twScanFrom_five (b0 := b) (t := t) (base := b1) (found := false)
                    (nc := 0) (by omega),
                  twScanFrom_five (b0 := b) (t := t) (base := b2) (found := false)
                    (nc := 0) (by omega)]
                exact ih t.length (by simp only [List.length_cons] at hlen; omega) t rfl (b1 + 1) (b2 + 1)
  exact key L.length L rfl b1 b2

/-- A skipped byte prefix transfers `bodyNonchar`'s verdict. -/
theorem bodyNonchar_none_transfer {bs : Bytes} {i j close : Nat} {L : List Nat} {b : Nat}
    (hsplit : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      L ++ ((bs.drop j).take (close - j)).toList.map UInt8.toNat)
    (hscan : twScanFrom (L ++ ((bs.drop j).take (close - j)).toList.map UInt8.toNat)
        0 false 0 =
      twScanFrom (((bs.drop j).take (close - j)).toList.map UInt8.toNat) b false 0) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs j close = none := by
  rw [bodyNonchar_eq_none_iff, bodyNonchar_eq_none_iff, hsplit, hscan,
    twScanFrom_nonchar_base]

/-- A raw UTF-8 unit's noncharacter verdict transfers to its successor position. -/
theorem bodyNonchar_utf8_transfer {bs : Bytes} {i close c k : Nat}
    (hstep : utf8Step bs i close = some (c, k)) (hcn : IsNoncharacter c = false) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs (i + k) close = none := by
  obtain ⟨hstop, hk0, hchar, hlen⟩ := utf8Step_forward hstep
  obtain ⟨cb, hb, hall⟩ := string_utf8Char_append hchar
  have hd : (bs.drop i).drop k = bs.drop (i + k) :=
    ByteString.drop_drop (bs := bs) (i := k) (j := i)
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := k) (by omega)
  have hb' : bs.drop i = cb ++ bs.drop (i + k) := by
    rw [hb, hd]
  have hcblen : cb.length = k := by
    have h1 := congrArg ByteString.length hb
    rw [ByteString.length_append, ByteString.length_drop] at h1
    have h2 : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
    have h3 : (bs.drop (i + k)).length = bs.length - (i + k) :=
      ByteString.length_drop bs (i + k)
    have h4 : k ≤ bs.length - i := by omega
    have h5 : k ≤ bs.length := by omega
    rw [ByteString.length_drop] at h1
    omega
  have htake : (bs.drop i).take k = cb := by
    rw [hb']
    rw [show k = cb.length from hcblen.symm]
    exact take_left cb _
  have hdrop := drop_take_split (bs := bs) (i := i) (n := close - i) (w := k) (by omega)
  rw [htake, show close - i - k = close - (i + k) by omega] at hdrop
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      cb.toList.map UInt8.toNat ++
        ((bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat := by
    rw [hdrop, ByteString.toList_append, List.map_append]
  have hslicechar : Utf8Char (cb ++ (bs.drop (i + k)).take (close - (i + k))) c
      ((bs.drop (i + k)).take (close - (i + k))) := hall _
  obtain ⟨w, hw, heq⟩ := twScanFrom_utf8Char_advance 0 hslicechar hcn
  have hmap : ((cb ++ (bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat) =
      cb.toList.map UInt8.toNat ++
        ((bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat := by
    rw [ByteString.toList_append, List.map_append]
  rw [hmap] at heq
  refine bodyNonchar_none_transfer (j := i + k) (L := cb.toList.map UInt8.toNat)
    (b := w) hLi ?_
  simpa using heq

/-- A raw UTF-8 unit with a noncharacter code point is detected. -/
theorem bodyNonchar_utf8_detect {bs : Bytes} {i close c k : Nat}
    (hstep : utf8Step bs i close = some (c, k)) (hcn : IsNoncharacter c = true) :
    bodyNonchar bs i close ≠ none := by
  obtain ⟨hstop, hk0, hchar, hlen⟩ := utf8Step_forward hstep
  obtain ⟨cb, hb, hall⟩ := string_utf8Char_append hchar
  have hd : (bs.drop i).drop k = bs.drop (i + k) :=
    ByteString.drop_drop (bs := bs) (i := k) (j := i)
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := k) (by omega)
  have hb' : bs.drop i = cb ++ bs.drop (i + k) := by rw [hb, hd]
  have hcblen : cb.length = k := by
    have h1 := congrArg ByteString.length hb
    rw [ByteString.length_append, ByteString.length_drop] at h1
    have h2 : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
    have h3 : (bs.drop (i + k)).length = bs.length - (i + k) :=
      ByteString.length_drop bs (i + k)
    have h4 : k ≤ bs.length - i := by omega
    have h5 : k ≤ bs.length := by omega
    rw [ByteString.length_drop] at h1
    omega
  have htake : (bs.drop i).take k = cb := by
    rw [hb']
    rw [show k = cb.length from hcblen.symm]
    exact take_left cb _
  have hdrop := drop_take_split (bs := bs) (i := i) (n := close - i) (w := k) (by omega)
  rw [htake, show close - i - k = close - (i + k) by omega] at hdrop
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      cb.toList.map UInt8.toNat ++
        ((bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat := by
    rw [hdrop, ByteString.toList_append, List.map_append]
  have hslicechar : Utf8Char (cb ++ (bs.drop (i + k)).take (close - (i + k))) c
      ((bs.drop (i + k)).take (close - (i + k))) := hall _
  have hdet := twScanFrom_utf8Char_detect 0 hslicechar hcn
  have hmap : ((cb ++ (bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat) =
      cb.toList.map UInt8.toNat ++
        ((bs.drop (i + k)).take (close - (i + k))).toList.map UInt8.toNat := by
    rw [ByteString.toList_append, List.map_append]
  rw [hmap] at hdet
  rw [bodyNonchar_ne_none_iff, hLi]
  exact hdet

/-- A fully skipped two-byte escape transfers `bodyNonchar`. -/
theorem bodyNonchar_esc2 {bs : Bytes} {i close : Nat} {e : UInt8}
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some e)
    (he : e.toNat < 0xED) (h2 : i + 2 ≤ close) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs (i + 2) close = none := by
  have hd : bs.drop i = 0x5C +: e +: bs.drop (i + 2) := by
    rw [ByteString.drop_eq_getElem_cons hb0, ByteString.drop_eq_getElem_cons hb1]
  have htake : (bs.drop i).take 2 = 0x5C +: e +: empty := by
    rw [hd]; exact take_two_cons 0x5C e _
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := 2) (by omega)
  rw [htake, show close - i - 2 = close - (i + 2) by omega] at hsplit
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      [0x5C, e.toNat] ++
        ((bs.drop (i + 2)).take (close - (i + 2))).toList.map UInt8.toNat := by
    rw [hsplit, ByteString.toList_append, ByteString.toList_cons, ByteString.toList_cons,
      ByteString.toList_empty, List.map_append, List.map_cons, List.map_cons, List.map_nil]
    congr 1
  refine bodyNonchar_none_transfer (j := i + 2) (L := [0x5C, e.toNat]) (b := 2) hLi ?_
  simp only [List.cons_append, List.nil_append]
  rw [twScanFrom_esc2 he]

/-- A fully skipped `\u` escape transfers `bodyNonchar`. -/
theorem bodyNonchar_esc6 {bs : Bytes} {i close : Nat} {h0 h1 h2 h3 : UInt8} {v : Nat}
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some v) (h6 : i + 6 ≤ close) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs (i + 6) close = none := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hx
  have l0 := hexVal_toNat_lt_ed hv0
  have l1 := hexVal_toNat_lt_ed hv1
  have l2 := hexVal_toNat_lt_ed hv2
  have l3 := hexVal_toNat_lt_ed hv3
  have hd := drop_six_hex hb0 hb1 hb2 hb3 hb4 hb5
  have htake : (bs.drop i).take 6 = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: empty := by
    rw [hd]; exact take_six_cons 0x5C 0x75 h0 h1 h2 h3 _
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := 6) (by omega)
  rw [htake, show close - i - 6 = close - (i + 6) by omega] at hsplit
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      [0x5C, 0x75, h0.toNat, h1.toNat, h2.toNat, h3.toNat] ++
        ((bs.drop (i + 6)).take (close - (i + 6))).toList.map UInt8.toNat := by
    rw [hsplit, ByteString.toList_append, ByteString.toList_cons, ByteString.toList_cons,
      ByteString.toList_cons, ByteString.toList_cons, ByteString.toList_cons,
      ByteString.toList_cons, ByteString.toList_empty, List.map_append, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_nil]
    congr 1
  refine bodyNonchar_none_transfer (j := i + 6)
    (L := [0x5C, 0x75, h0.toNat, h1.toNat, h2.toNat, h3.toNat]) (b := 6) hLi ?_
  simp only [List.cons_append, List.nil_append]
  rw [twScanFrom_esc6 l0 l1 l2 l3]

/-- A fully skipped surrogate-pair escape transfers `bodyNonchar`. -/
theorem bodyNonchar_esc12 {bs : Bytes} {i close : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8} {hi lo : Nat}
    (hb0 : bs[i]? = some 0x5C) (hb1 : bs[i + 1]? = some 0x75)
    (hb2 : bs[i + 2]? = some h0) (hb3 : bs[i + 3]? = some h1)
    (hb4 : bs[i + 4]? = some h2) (hb5 : bs[i + 5]? = some h3)
    (hb6 : bs[i + 6]? = some 0x5C) (hb7 : bs[i + 7]? = some 0x75)
    (hb8 : bs[i + 8]? = some l0) (hb9 : bs[i + 9]? = some l1)
    (hb10 : bs[i + 10]? = some l2) (hb11 : bs[i + 11]? = some l3)
    (hhi : Hex4 h0 h1 h2 h3 = some hi) (hlo : Hex4 l0 l1 l2 l3 = some lo)
    (h12 : i + 12 ≤ close) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs (i + 12) close = none := by
  obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ := hex4_vals hhi
  obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ := hex4_vals hlo
  have l0' := hexVal_toNat_lt_ed hv0
  have l1' := hexVal_toNat_lt_ed hv1
  have l2' := hexVal_toNat_lt_ed hv2
  have l3' := hexVal_toNat_lt_ed hv3
  have m0' := hexVal_toNat_lt_ed hw0
  have m1' := hexVal_toNat_lt_ed hw1
  have m2' := hexVal_toNat_lt_ed hw2
  have m3' := hexVal_toNat_lt_ed hw3
  have hd := drop_twelve_hex hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11
  have htake : (bs.drop i).take 12 =
      0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
        0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: empty := by
    rw [hd]; exact take_twelve_cons 0x5C 0x75 h0 h1 h2 h3 0x5C 0x75 l0 l1 l2 l3 _
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := 12) (by omega)
  rw [htake, show close - i - 12 = close - (i + 12) by omega] at hsplit
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      [0x5C, 0x75, h0.toNat, h1.toNat, h2.toNat, h3.toNat,
        0x5C, 0x75, l0.toNat, l1.toNat, l2.toNat, l3.toNat] ++
        ((bs.drop (i + 12)).take (close - (i + 12))).toList.map UInt8.toNat := by
    rw [hsplit, ByteString.toList_append]
    simp only [ByteString.toList_cons, ByteString.toList_empty, List.map_append,
      List.map_cons, List.map_nil]
    rw [show ((0x5C : UInt8).toNat) = 0x5C by decide,
      show ((0x75 : UInt8).toNat) = 0x75 by decide]
  refine bodyNonchar_none_transfer (j := i + 12)
    (L := [0x5C, 0x75, h0.toNat, h1.toNat, h2.toNat, h3.toNat,
      0x5C, 0x75, l0.toNat, l1.toNat, l2.toNat, l3.toNat]) (b := 12) hLi ?_
  simp only [List.cons_append, List.nil_append]
  rw [twScanFrom_esc12 l0' l1' l2' l3' m0' m1' m2' m3']

/-! ## Fuel adequacy of the escape decoder -/

/-- The decoder has already finished when its position is at the close. -/
theorem decodeEscapedFrom_ge {bs : Bytes} {q close i fuel : Nat} (h : i ≥ close) :
    decodeEscapedFrom bs q close i fuel = .done [] := by
  cases fuel with
  | zero => rw [decodeEscapedFrom, ite_eq_left h]
  | succ f => rw [decodeEscapedFrom, ite_eq_left h]

/-- Every successful escape advances its position. -/
theorem escapeAt_next_ge {bs : Bytes} {q qpos : Nat} {e : UInt8} {c next : Nat}
    (h : escapeAt bs q qpos e = .done (c, next)) : qpos + 1 ≤ next := by
  rcases escapeAt_done_inv h with ⟨c', _, _, hn⟩ | ⟨he75, hcase⟩
  · omega
  · rcases hcase with ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, hn⟩ | hpair
    · omega
    · rcases hpair with
        ⟨h0, h1, h2, h3, l0, l1, l2, l3, hi, lo,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩
      omega


/-! ## Closing and raw-body inversions -/

/-- A multi-byte character's code point is at least `0x80`. -/
theorem utf8Char_cp_ge80 {b : Bytes} {c : Nat} {rest : Bytes} (h : Utf8Char b c rest)
    (hhead : ∀ b0, b.toList.head? = some b0 → 0x80 ≤ b0) : 0x80 ≤ c := by
  cases h with
  | one hlt =>
      rename_i b1
      have h0 : 0x80 ≤ b1 := hhead b1 (by simp [ByteString.toList_cons])
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h0 hlt
      omega
  | two h0 h0' h1 h1' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h1
      omega
  | three₀ h1 h1' h2 h2' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2
      omega
  | three₁ h0 h0' h1 h1' h2 h2' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h1 h2
      omega
  | three₂ h1 h1' h2 h2' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2
      omega
  | three₃ h0 h0' h1 h1' h2 h2' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h1 h2
      omega
  | four₀ h1 h1' h2 h2' h3 h3' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2 h3
      omega
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h1 h2 h3
      omega
  | four₂ h1 h1' h2 h2' h3 h3' =>
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h2 h3
      omega

/-- A one-byte take of a cons. -/
theorem take_one_cons (a : UInt8) (r : Bytes) :
    (a +: r).take 1 = a +: empty := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_cons, ByteString.toList_empty]
  rfl

/-- An ordinary byte advances the suffix scan by one. -/
theorem scan_advance_byte {bs : Bytes} {i close : Nat} {b0 : UInt8}
    (hscan : findCloseFrom (bs.drop i).toList i = some close)
    (hb0 : bs[i]? = some b0) (hq : b0 ≠ 0x22) (hb : b0 ≠ 0x5C) :
    findCloseFrom (bs.drop (i + 1)).toList (i + 1) = some close := by
  have h := hscan
  rw [show bs.drop i = b0 +: bs.drop (i + 1) from ByteString.drop_eq_getElem_cons hb0] at h
  rw [findCloseFrom_byte1 hq hb] at h
  exact h

/-- A fully skipped ordinary byte transfers `bodyNonchar`. -/
theorem bodyNonchar_byte {bs : Bytes} {i close : Nat} {b0 : UInt8}
    (hb0 : bs[i]? = some b0) (hlt : b0.toNat < 0xED) (hclose : i + 1 ≤ close) :
    bodyNonchar bs i close = none ↔ bodyNonchar bs (i + 1) close = none := by
  have hd : bs.drop i = b0 +: bs.drop (i + 1) := ByteString.drop_eq_getElem_cons hb0
  have htake : (bs.drop i).take 1 = b0 +: empty := by
    rw [hd]; exact take_one_cons b0 _
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := 1) (by omega)
  rw [htake, show close - i - 1 = close - (i + 1) by omega] at hsplit
  have hLi : ((bs.drop i).take (close - i)).toList.map UInt8.toNat =
      [b0.toNat] ++ ((bs.drop (i + 1)).take (close - (i + 1))).toList.map UInt8.toNat := by
    rw [hsplit, ByteString.toList_append, ByteString.toList_cons, ByteString.toList_empty,
      List.map_append, List.map_cons, List.map_nil]
  refine bodyNonchar_none_transfer (j := i + 1) (L := [b0.toNat]) (b := 1) hLi ?_
  simp only [List.cons_append, List.nil_append]
  rw [twScanFrom_skip hlt]

/-! ## Quote inversion and step plumbing -/

/-- A character never starts with a raw quote: no `StrChar` clause has `0x22`
as its first byte. -/
theorem strChar_quote_false {m : Strictness} {rest : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m (0x22 +: rest) c mid) : False := by
  generalize hB : (0x22 +: rest) = B at h
  cases h with
  | unescaped hu hctrl hq hb hm =>
      cases hu with
      | one hlt =>
          have hh := (ByteString.cons_inj.mp hB).1
          exact hq (by rw [← hh]; decide)
      | two h0 h0' h1 h1' =>
          have hh := (ByteString.cons_inj.mp hB).1
          subst hh
          exact absurd h0 (by decide)
      | three₀ h1 h1' h2 h2' =>
          have hh := (ByteString.cons_inj.mp hB).1
          exact absurd hh (by decide)
      | three₁ h0 h0' h1 h1' h2 h2' =>
          have hh := (ByteString.cons_inj.mp hB).1
          subst hh
          exact absurd h0 (by decide)
      | three₂ h1 h1' h2 h2' =>
          have hh := (ByteString.cons_inj.mp hB).1
          exact absurd hh (by decide)
      | three₃ h0 h0' h1 h1' h2 h2' =>
          have hh := (ByteString.cons_inj.mp hB).1
          subst hh
          exact absurd h0 (by decide)
      | four₀ h1 h1' h2 h2' h3 h3' =>
          have hh := (ByteString.cons_inj.mp hB).1
          exact absurd hh (by decide)
      | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
          have hh := (ByteString.cons_inj.mp hB).1
          subst hh
          exact absurd h0 (by decide)
      | four₂ h1 h1' h2 h2' h3 h3' =>
          have hh := (ByteString.cons_inj.mp hB).1
          exact absurd hh (by decide)
  | short he =>
      have hh := (ByteString.cons_inj.mp hB).1
      exact absurd hh (by decide)
  | escU hx hs hm =>
      have hh := (ByteString.cons_inj.mp hB).1
      exact absurd hh (by decide)
  | escPair hhi hlo hh' hl hc hm =>
      have hh := (ByteString.cons_inj.mp hB).1
      exact absurd hh (by decide)
  | escLone hm hx hs =>
      have hh := (ByteString.cons_inj.mp hB).1
      exact absurd hh (by decide)

/-- A string reading whose input is a raw quote reads nothing and consumes only
that quote. -/
theorem strChars_quote_nil {m : Strictness} {rest : Bytes} {cs : List Nat}
    {rest' : Bytes} (h : StrChars m (0x22 +: rest) cs rest') :
    cs = [] ∧ rest' = rest := by
  generalize hB : (0x22 +: rest) = B at h
  cases h with
  | nil =>
      exact ⟨rfl, ((ByteString.cons_inj.mp hB).2).symm⟩
  | cons hchar hrest =>
      rw [← hB] at hchar
      exact (strChar_quote_false hchar).elim

/-- Inverting `Step.map`: a mapped step that is done was a done step whose value
maps to the result. -/
theorem Step.map_done_iff {α β : Type} (f : α → β) (s : Step α) (b : β) :
    Step.map f s = .done b ↔ ∃ a, s = .done a ∧ f a = b := by
  cases s <;> simp [Step.map]

/-- A `Utf8Char` consumes at least one byte. -/
theorem string_utf8Char_length_lt {b : Bytes} {c : Nat} {mid : Bytes}
    (h : Utf8Char b c mid) : mid.length < b.length := by
  cases h <;> simp only [ByteString.length_cons] <;> omega

/-- A character consumes at least one byte: its remainder is strictly shorter
than its input. -/
theorem string_strChar_length_lt {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) : mid.length < b.length := by
  cases h with
  | unescaped hu _ _ _ _ => exact string_utf8Char_length_lt hu
  | short he => simp only [ByteString.length_cons]; omega
  | escU hx hs hm => simp only [ByteString.length_cons]; omega
  | escPair hhi hlo hh hl hc hm => simp only [ByteString.length_cons]; omega
  | escLone hm hx hs => simp only [ByteString.length_cons]; omega

/-- Taking `a.length + m` bytes of a concatenation splits off the left part. -/
theorem take_append_take (a b : Bytes) (m : Nat) :
    (a ++ b).take (a.length + m) = a ++ b.take m := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_append, ByteString.toList_append,
    ByteString.toList_take, ByteString.length_eq_size, ← ByteString.toList_length]
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

/-- A `StrChars` decomposition fixes the take of the body slice. -/
theorem take_slice_eq {bs : Bytes} {i close : Nat} {body rest : Bytes}
    (h : bs.drop i = body ++ (0x22 +: rest))
    (hclose : close = i + body.length) :
    (bs.drop i).take (close - i) = body := by
  subst hclose
  rw [h, show i + body.length - i = body.length by omega, take_left]

/-- A string reading over the suffix at `i` puts the closing-quote scan at
`close`, once the rest is the document tail after `close`. -/
theorem strChars_scan {bs : Bytes} {i close : Nat} {cs : List Nat} {rest : Bytes}
    (hclose : close < bs.length) (hi : i ≤ close)
    (hrest : rest = bs.drop (close + 1))
    (h : StrChars .strict (bs.drop i) cs rest) :
    findCloseFrom (bs.drop i).toList i = some close := by
  subst hrest
  have hs := findCloseFrom_strChars h i
  rw [hs]
  congr 1
  rw [ByteString.length_drop, ByteString.length_drop]
  omega

/-! ## The decoder's soundness -/

/-- One character of a reading composes with the reading of its remainder. -/
theorem strChars_step {bs : Bytes} {i next close : Nat} {c : Nat} {cs : List Nat}
    (hchar : StrChar .strict (bs.drop i) c (bs.drop next))
    (hnext : next ≤ close) (hnextLen : next ≤ bs.length)
    (hrest : ∀ rest : Bytes,
      StrChars .strict ((bs.drop next).take (close - next) ++ (0x22 +: rest)) cs rest) :
    ∀ rest : Bytes,
      StrChars .strict ((bs.drop i).take (close - i) ++ (0x22 +: rest)) (c :: cs) rest := by
  obtain ⟨cb, hdrop, hall⟩ := strChar_append hchar
  have hp : (bs.drop next).length < (bs.drop i).length := string_strChar_length_lt hchar
  have hp' : bs.length - next < bs.length - i := by
    rw [ByteString.length_drop, ByteString.length_drop] at hp
    exact hp
  have hlen : cb.length = next - i := by
    have h := congrArg ByteString.length hdrop
    rw [ByteString.length_append, ByteString.length_drop, ByteString.length_drop] at h
    omega
  have hin : i ≤ next := by omega
  intro rest
  have hsplit : (bs.drop i).take (close - i) =
      cb ++ (bs.drop next).take (close - next) := by
    rw [hdrop, show close - i = cb.length + (close - next) by omega]
    exact take_append_take cb (bs.drop next) (close - next)
  rw [hsplit, ByteString.append_assoc]
  exact StrChars.cons
    (hall ((bs.drop next).take (close - next) ++ (0x22 +: rest)))
    (hrest rest)

/-- A two-character escape's escaped byte is below `0xED`. -/
theorem escVal_toNat_lt {e : UInt8} {c : Nat} (h : EscVal e = some c) :
    e.toNat < 0xED := by
  unfold EscVal at h
  split at h <;> simp_all <;> decide

/-- A sub-`0x80` code point is allowed in strict mode. -/
theorem charAllowed_of_lt80 {c : Nat} (h : c < 0x80) : ModeAllows .strict c := by
  unfold ModeAllows CharAllowed IsScalar
  exact ⟨⟨by omega, by omega⟩, isNoncharacter_false_of_lt_80 h⟩

/-- A successful suffix scan closes inside the document. -/
theorem findCloseFrom_close_lt {bs : Bytes} {i close : Nat}
    (h : findCloseFrom (bs.drop i).toList i = some close) : close < bs.length := by
  have hlt := findCloseFrom_lt (bs.drop i).toList i close h
  have hlen : (bs.drop i).toList.length = bs.length - i := by
    rw [ByteString.toList_length]
    exact ByteString.length_drop bs i
  have hib : i < bs.length := by
    by_cases hii : i < bs.length
    · exact hii
    · exfalso
      have hle : bs.length ≤ i := by omega
      have hempty : bs.drop i = empty := (drop_eq_empty_iff bs i).2 hle
      rw [hempty] at h
      simp [findCloseFrom] at h
  rw [hlen] at hlt
  omega

/-- The escape decoder's soundness: a successful `decodeEscapedFrom` reads its
body slice as strict `StrChars`, whatever follows the closing quote. -/
theorem decodeEscapedFrom_sound :
    ∀ (fuel : Nat) (bs : Bytes) (q close i : Nat) (cs : List Nat),
      decodeEscapedFrom bs q close i fuel = .done cs →
      bodyNonchar bs i close = none →
      findCloseFrom (bs.drop i).toList i = some close →
      ∀ rest : Bytes,
        StrChars .strict ((bs.drop i).take (close - i) ++ (0x22 +: rest)) cs rest := by
  intro fuel
  induction fuel with
  | zero =>
      intro bs q close i cs hdone hbn hscan
      have hge := findCloseFrom_ge (bs.drop i).toList i close hscan
      rw [decodeEscapedFrom] at hdone
      by_cases hic : i ≥ close
      · rw [if_pos hic] at hdone
        cases hdone
        intro rest
        rw [Nat.sub_eq_zero_of_le hic, ByteString.take_zero, ByteString.empty_append]
        exact StrChars.nil
      · rw [if_neg hic] at hdone
        exact absurd hdone (by simp)
  | succ f ih =>
      intro bs q close i cs hdone hbn hscan
      have hge := findCloseFrom_ge (bs.drop i).toList i close hscan
      rw [decodeEscapedFrom] at hdone
      by_cases hic : i ≥ close
      · rw [if_pos hic] at hdone
        cases hdone
        intro rest
        rw [Nat.sub_eq_zero_of_le hic, ByteString.take_zero, ByteString.empty_append]
        exact StrChars.nil
      · rw [if_neg hic] at hdone
        have hilt : i < close := by omega
        have hclen : close < bs.length := findCloseFrom_close_lt hscan
        cases hbi : bs[i]? with
        | none =>
            rw [hbi] at hdone
            simp at hdone
        | some c0 =>
            simp only [hbi] at hdone
            by_cases hc0 : c0 < 0x20
            · rw [if_pos hc0] at hdone
              simp at hdone
            · rw [if_neg hc0] at hdone
              by_cases hbsl : c0 = 0x5C
              · -- the backslash introduces an escape
                rw [if_pos hbsl] at hdone
                have hb0 : bs[i]? = some 0x5C := by
                  rw [hbsl] at hbi
                  exact hbi
                cases hbi1 : bs[i+1]? with
                | none =>
                    rw [hbi1] at hdone
                    simp at hdone
                | some e =>
                    simp only [hbi1] at hdone
                    cases hes : escapeAt bs q i e with
                    | done p =>
                        obtain ⟨cp, next⟩ := p
                        simp only [hes] at hdone
                        obtain ⟨cs', hrec, hcs⟩ := (Step.map_done_iff _ _ _).1 hdone
                        subst hcs
                        rcases escapeAt_done_inv hes with
                          ⟨c', hev, hcp, hnextEq⟩ | ⟨he75, hcase⟩
                        · -- a two-character escape
                          subst hcp
                          subst hnextEq
                          have hev' : e.toNat < 0xED := escVal_toNat_lt hev
                          have hchar : StrChar .strict (bs.drop i) cp (bs.drop (i + 2)) := by
                            rw [ByteString.drop_eq_getElem_cons hb0,
                              ByteString.drop_eq_getElem_cons hbi1]
                            exact StrChar.short hev
                          have hscan' := scan_advance_esc2 hscan hb0 hbi1
                          have hnext : i + 2 ≤ close := by
                            have := findCloseFrom_ge (bs.drop (i + 2)).toList (i + 2) close hscan'
                            omega
                          have hbn' : bodyNonchar bs (i + 2) close = none :=
                            (bodyNonchar_esc2 hb0 hbi1 hev' hnext).1 hbn
                          have hrec' := ih bs q close (i + 2) cs' hrec hbn' hscan'
                          exact strChars_step hchar hnext (by omega) hrec'
                        · -- a `\u` escape
                          obtain ⟨h0, h1, h2, h3, hb2, hb3, hb4, hb5, hx, hns, hnc, hnextEq⟩ |
                            ⟨h0, h1, h2, h3, l0, l1, l2, l3, hi, lo,
                              hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11,
                              hhi, hlo, hhi1, hhi2, hlo1, hlo2, hcval, hnc, hnextEq⟩ := hcase
                          · -- scalar escape
                            subst hnextEq
                            have hb1 : bs[i+1]? = some 0x75 := by
                              rw [he75] at hbi1
                              exact hbi1
                            have hle : cp ≤ 0xFFFF := hex4_le' hx
                            have hchar : StrChar .strict (bs.drop i) cp (bs.drop (i + 6)) := by
                              rw [drop_six_hex hb0 hb1 hb2 hb3 hb4 hb5]
                              exact StrChar.escU hx ⟨by omega, hns⟩ ⟨⟨by omega, hns⟩, hnc⟩
                            have hscan' := scan_advance_esc6 hscan hb0 hb1 hb2 hb3 hb4 hb5 hx
                            have hnext : i + 6 ≤ close := by
                              have := findCloseFrom_ge (bs.drop (i + 6)).toList (i + 6) close hscan'
                              omega
                            have hbn' : bodyNonchar bs (i + 6) close = none :=
                              (bodyNonchar_esc6 hb0 hb1 hb2 hb3 hb4 hb5 hx hnext).1 hbn
                            have hrec' := ih bs q close (i + 6) cs' hrec hbn' hscan'
                            exact strChars_step hchar hnext (by omega) hrec'
                          · -- surrogate pair
                            subst hnextEq
                            have hb1 : bs[i+1]? = some 0x75 := by
                              rw [he75] at hbi1
                              exact hbi1
                            have hchar : StrChar .strict (bs.drop i) cp (bs.drop (i + 12)) := by
                              rw [drop_twelve_hex hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11]
                              refine StrChar.escPair hhi hlo ?_ ?_ hcval ⟨⟨by omega, by omega⟩, hnc⟩
                              · exact ⟨hhi1, hhi2⟩
                              · exact ⟨hlo1, hlo2⟩
                            have hscan' := scan_advance_esc12 hscan hb0 hb1 hb2 hb3 hb4 hb5
                              hb6 hb7 hb8 hb9 hb10 hb11 hhi hlo
                            have hnext : i + 12 ≤ close := by
                              have := findCloseFrom_ge (bs.drop (i + 12)).toList (i + 12) close hscan'
                              omega
                            have hbn' : bodyNonchar bs (i + 12) close = none :=
                              (bodyNonchar_esc12 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11
                                hhi hlo hnext).1 hbn
                            have hrec' := ih bs q close (i + 12) cs' hrec hbn' hscan'
                            exact strChars_step hchar hnext (by omega) hrec'
                    | bad r =>
                        rw [hes] at hdone
                        simp at hdone
                    | depth o =>
                        rw [hes] at hdone
                        simp at hdone
                    | exhausted =>
                        rw [hes] at hdone
                        simp at hdone
              · -- a raw character or a multi-byte unit
                rw [if_neg hbsl] at hdone
                by_cases hc80 : c0 < 0x80
                · -- a one-byte character
                  rw [if_pos hc80] at hdone
                  obtain ⟨cs', hrec, hcs⟩ := (Step.map_done_iff _ _ _).1 hdone
                  subst hcs
                  have hq22 : c0 ≠ 0x22 := by
                    intro hc
                    have hq_i : findCloseFrom (bs.drop i).toList i = some i := by
                      rw [ByteString.drop_eq_getElem_cons hbi, hc]
                      simpa using (findCloseFrom_quote (t := (bs.drop (i + 1)).toList) (k := i))
                    rw [hq_i] at hscan
                    injection hscan with hci
                    omega
                  have hctrl : 0x20 ≤ c0.toNat := by
                    have h : ¬ c0.toNat < 0x20 := by
                      rw [UInt8.lt_iff_toNat_lt] at hc0
                      simpa using hc0
                    omega
                  have hq : c0.toNat ≠ 0x22 := by
                    intro h
                    exact hq22 (UInt8.toNat_inj.mp (by simpa using h))
                  have hb : c0.toNat ≠ 0x5C := by
                    intro h
                    exact hbsl (UInt8.toNat_inj.mp (by simpa using h))
                  have hc80' : c0.toNat < 0x80 := by
                    have h := hc80
                    rw [UInt8.lt_iff_toNat_lt] at h
                    simpa using h
                  have hchar : StrChar .strict (bs.drop i) c0.toNat (bs.drop (i + 1)) := by
                    rw [ByteString.drop_eq_getElem_cons hbi]
                    exact StrChar.unescaped (Utf8Char.one hc80) hctrl hq hb
                      (charAllowed_of_lt80 hc80)
                  have hscan' := scan_advance_byte hscan hbi hq22 hbsl
                  have hnext : i + 1 ≤ close := by
                    have := findCloseFrom_ge (bs.drop (i + 1)).toList (i + 1) close hscan'
                    omega
                  have hbn' : bodyNonchar bs (i + 1) close = none :=
                    (bodyNonchar_byte hbi (by omega) hnext).1 hbn
                  have hrec' := ih bs q close (i + 1) cs' hrec hbn' hscan'
                  exact strChars_step hchar hnext (by omega) hrec'
                · -- a multi-byte unit
                  rw [if_neg hc80] at hdone
                  cases hu : utf8Step bs i close with
                  | none =>
                      rw [hu] at hdone
                      simp at hdone
                  | some p =>
                      obtain ⟨u, k⟩ := p
                      simp only [hu] at hdone
                      obtain ⟨cs', hrec, hcs⟩ := (Step.map_done_iff _ _ _).1 hdone
                      subst hcs
                      obtain ⟨hstop, hk0, huchar, hlenbs⟩ := utf8Step_forward hu
                      have hc0_ge : 0x80 ≤ c0 := by
                        have h : ¬ c0.toNat < 0x80 := by
                          have hh := hc80
                          rw [UInt8.lt_iff_toNat_lt] at hh
                          simpa using hh
                        exact UInt8.le_iff_toNat_le.mpr (by simpa using Nat.le_of_not_lt h)
                      have hhead : ∀ b0, (bs.drop i).toList.head? = some b0 → 0x80 ≤ b0 := by
                        intro b0 hb0
                        have hd : (bs.drop i).toList.head? = some c0 := by
                          rw [ByteString.drop_eq_getElem_cons hbi, ByteString.toList_cons]
                          rfl
                        rw [hd] at hb0
                        injection hb0 with hbc
                        subst hbc
                        exact hc0_ge
                      have hcp80 : 0x80 ≤ u := utf8Char_cp_ge80 huchar hhead
                      have hdropk : (bs.drop i).drop k = bs.drop (i + k) :=
                        ByteString.drop_drop (bs := bs) (i := k) (j := i)
                      have hchar0 : Utf8Char (bs.drop i) u (bs.drop (i + k)) := by
                        rw [← hdropk]
                        exact huchar
                      have hnc : IsNoncharacter u = false := by
                        cases hn : IsNoncharacter u with
                        | false => rfl
                        | true => exact (bodyNonchar_utf8_detect hu hn hbn).elim
                      have hchar : StrChar .strict (bs.drop i) u (bs.drop (i + k)) :=
                        StrChar.unescaped hchar0 (by omega) (by omega) (by omega)
                          ⟨utf8Char_scalar' hchar0, hnc⟩
                      have hklen : k ≤ bs.length - i := by
                        omega
                      have hkdrop : k ≤ (bs.drop i).length := by
                        rw [ByteString.length_drop]
                        exact hklen
                      have hlenEq : (bs.drop i).length =
                          ((bs.drop i).drop k).length + k := by
                        rw [ByteString.length_drop (bs.drop i) k]
                        exact (Nat.sub_add_cancel hkdrop).symm
                      have hscan' := scan_advance_utf8 hscan huchar hdropk hlenEq
                        (by omega) (by omega)
                      have hnext : i + k ≤ close := by
                        have := findCloseFrom_ge (bs.drop (i + k)).toList (i + k) close hscan'
                        omega
                      have hbn' : bodyNonchar bs (i + k) close = none :=
                        (bodyNonchar_utf8_transfer hu hnc).1 hbn
                      have hrec' := ih bs q close (i + k) cs' hrec hbn' hscan'
                      exact strChars_step hchar hnext (by omega) hrec'

/-- A cons-shaped drop reads its head at the index. -/
theorem drop_head {bs : Bytes} {i : Nat} {a : UInt8} {r : Bytes}
    (h : bs.drop i = a +: r) : bs[i]? = some a := by
  rw [← ByteString.head?_drop bs i, h, ByteString.head?_cons]

/-- Dropping a cons-shaped suffix continues one byte in. -/
theorem drop_tail {bs : Bytes} {i : Nat} {a : UInt8} {r : Bytes}
    (h : bs.drop i = a +: r) : bs.drop (i + 1) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 1) (j := i), h,
    ByteString.drop_succ_cons, ByteString.drop_zero]

/-- The explicit shapes of a string character, independent of the syntax of the
input byte string. -/
inductive StrCharShape (m : Strictness) (B : Bytes) (c : Nat) (mid : Bytes) : Prop where
  | one (u : UInt8)
      (hlt : u < 0x80) (hc : c = u.toNat) (hrow : B = u +: mid)
      (hctrl : 0x20 ≤ c) (hq : c ≠ 0x22) (hb : c ≠ 0x5C) (hm : ModeAllows m c) :
      StrCharShape m B c mid
  | two (b0 b1 : UInt8)
      (h0 : 0xC2 ≤ b0) (h0' : b0 ≤ 0xDF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
      (hc : c = (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80))
      (hrow : B = b0 +: b1 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | three0 (b1 b2 : UInt8)
      (h1 : 0xA0 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (hc : c = (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
      (hrow : B = 0xE0 +: b1 +: b2 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | three1 (b0 b1 b2 : UInt8)
      (h0 : 0xE1 ≤ b0) (h0' : b0 ≤ 0xEC) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
      (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
        (b2.toNat - 0x80))
      (hrow : B = b0 +: b1 +: b2 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | three2 (b1 b2 : UInt8)
      (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0x9F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (hc : c = 0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
      (hrow : B = 0xED +: b1 +: b2 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | three3 (b0 b1 b2 : UInt8)
      (h0 : 0xEE ≤ b0) (h0' : b0 ≤ 0xEF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
      (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
        (b2.toNat - 0x80))
      (hrow : B = b0 +: b1 +: b2 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | four0 (b1 b2 b3 : UInt8)
      (h1 : 0x90 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
      (hc : c = (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
        (b3.toNat - 0x80))
      (hrow : B = 0xF0 +: b1 +: b2 +: b3 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | four1 (b0 b1 b2 b3 : UInt8)
      (h0 : 0xF1 ≤ b0) (h0' : b0 ≤ 0xF3) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
      (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF) (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
      (hc : c = (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
        (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80))
      (hrow : B = b0 +: b1 +: b2 +: b3 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | four2 (b1 b2 b3 : UInt8)
      (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0x8F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
      (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
      (hc : c = 0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
        (b3.toNat - 0x80))
      (hrow : B = 0xF4 +: b1 +: b2 +: b3 +: mid) (hm : ModeAllows m c) : StrCharShape m B c mid
  | short (e : UInt8)
      (he : EscVal e = some c) (hrow : B = 0x5C +: e +: mid) : StrCharShape m B c mid
  | escU (h0 h1 h2 h3 : UInt8)
      (hx : Hex4 h0 h1 h2 h3 = some c) (hs : IsScalar c) (hm : ModeAllows m c)
      (hrow : B = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid) : StrCharShape m B c mid
  | escPair (h0 h1 h2 h3 l0 l1 l2 l3 : UInt8) {hi lo : Nat}
      (hhi : Hex4 h0 h1 h2 h3 = some hi) (hlo : Hex4 l0 l1 l2 l3 = some lo)
      (hh : IsHighSurrogate hi) (hl : IsLowSurrogate lo)
      (hc : c = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))
      (hm : ModeAllows m c)
      (hrow : B = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: 0x5C +: 0x75 +:
        l0 +: l1 +: l2 +: l3 +: mid) : StrCharShape m B c mid
  | escLone (h0 h1 h2 h3 : UInt8) (hm : m = .rfc) (hx : Hex4 h0 h1 h2 h3 = some c)
      (hs : ¬ IsScalar c)
      (hrow : B = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid) : StrCharShape m B c mid

/-- Every string character has one of the explicit shapes. -/
theorem strChar_shape {m : Strictness} {B : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m B c mid) : StrCharShape m B c mid := by
  cases h with
  | unescaped hu hctrl hq hb hm =>
      cases hu with
      | one hlt =>
          rename_i u
          exact StrCharShape.one u hlt rfl rfl hctrl hq hb hm
      | two h0 h0' h1 h1' =>
          rename_i b0 b1
          exact StrCharShape.two b0 b1 h0 h0' h1 h1' rfl rfl hm
      | three₀ h1 h1' h2 h2' =>
          rename_i b1 b2
          exact StrCharShape.three0 b1 b2 h1 h1' h2 h2' rfl rfl hm
      | three₁ h0 h0' h1 h1' h2 h2' =>
          rename_i b0 b1 b2
          exact StrCharShape.three1 b0 b1 b2 h0 h0' h1 h1' h2 h2' rfl rfl hm
      | three₂ h1 h1' h2 h2' =>
          rename_i b1 b2
          exact StrCharShape.three2 b1 b2 h1 h1' h2 h2' rfl rfl hm
      | three₃ h0 h0' h1 h1' h2 h2' =>
          rename_i b0 b1 b2
          exact StrCharShape.three3 b0 b1 b2 h0 h0' h1 h1' h2 h2' rfl rfl hm
      | four₀ h1 h1' h2 h2' h3 h3' =>
          rename_i b1 b2 b3
          exact StrCharShape.four0 b1 b2 b3 h1 h1' h2 h2' h3 h3' rfl rfl hm
      | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
          rename_i b0 b1 b2 b3
          exact StrCharShape.four1 b0 b1 b2 b3 h0 h0' h1 h1' h2 h2' h3 h3' rfl rfl hm
      | four₂ h1 h1' h2 h2' h3 h3' =>
          rename_i b1 b2 b3
          exact StrCharShape.four2 b1 b2 b3 h1 h1' h2 h2' h3 h3' rfl rfl hm
  | short he =>
      rename_i e
      exact StrCharShape.short e he rfl
  | escU hx hs hm =>
      rename_i h0 h1 h2 h3
      exact StrCharShape.escU h0 h1 h2 h3 hx hs hm rfl
  | escPair hhi hlo hh hl hc hm =>
      rename_i h0 h1 h2 h3 l0 l1 l2 l3 hi lo
      exact StrCharShape.escPair h0 h1 h2 h3 l0 l1 l2 l3 hhi hlo hh hl hc hm rfl
  | escLone hm hx hs =>
      rename_i h0 h1 h2 h3
      exact StrCharShape.escLone h0 h1 h2 h3 hm hx hs rfl

/-- A string reading is empty at a leading quote, or a character and a shorter
reading. -/
theorem strChars_cases {m : Strictness} {B : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m B cs rest) :
    (cs = [] ∧ ∃ rest' : Bytes, B = 0x22 +: rest' ∧ rest = rest') ∨
    (∃ (c : Nat) (cs' : List Nat) (mid : Bytes),
      cs = c :: cs' ∧ StrChar m B c mid ∧ StrChars m mid cs' rest) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, _, rfl, rfl⟩
  | cons hchar hrest => exact Or.inr ⟨_, _, _, rfl, hchar, hrest⟩

/-! ## The decoder's completeness -/

/-- The escape decoder's completeness: a strict `StrChars` reading of a body that
ends at the document's closing quote is what `decodeEscapedFrom` returns. -/
theorem decodeEscapedFrom_complete_aux :
    ∀ n, ∀ (B : Bytes) (cs : List Nat) (rest : Bytes),
      B.length = n → StrChars .strict B cs rest →
      ∀ (bs : Bytes) (q i close : Nat),
        B = bs.drop i → rest = bs.drop (close + 1) →
          i ≤ close → close < bs.length → bs[close]? = some 0x22 →
            ∀ extra, decodeEscapedFrom bs q close i (close - i + extra) = .done cs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro B cs rest hBlen h bs q i close hB hrestEq hi hlen hq extra
      rcases strChars_cases h with ⟨rfl, rest', hBnil, hrestnil⟩ |
        ⟨c, cs', mid, rfl, hchar, htail⟩
      · -- the reading is empty: the cursor is already at the close
        subst hrestnil
        have hdrop : bs.drop i = bs.drop close := by
          rw [← hB, hBnil, ByteString.drop_eq_getElem_cons hq, ← hrestEq]
        have hidx : i = close := by
          have hl := congrArg ByteString.length hdrop
          rw [ByteString.length_drop, ByteString.length_drop] at hl
          omega
        subst hidx
        cases extra with
        | zero => simp [decodeEscapedFrom]
        | succ e => simp [decodeEscapedFrom]
      · -- one character, then a shorter reading
        obtain ⟨cb, hBcb, hall⟩ := strChar_append hchar
        have hdi : bs.drop i = cb ++ mid := hB.symm.trans hBcb
        have hmid_lt : mid.length < n := by
          have := string_strChar_length_lt hchar
          omega
        have hBlen2 : B.length = cb.length + mid.length := by
          rw [hBcb, ByteString.length_append]
        have hmid0 : mid = bs.drop (i + cb.length) := by
          calc mid = (cb ++ mid).drop cb.length := (ByteString.drop_left cb mid).symm
            _ = (bs.drop i).drop cb.length := by rw [hdi]
            _ = bs.drop (i + cb.length) := ByteString.drop_drop bs
        have h' : StrChars .strict (bs.drop i) (c :: cs') rest := by rw [← hB]; exact h
        have hscan := strChars_scan hlen hi hrestEq h'
        have hwidth : (bs.drop i).length - mid.length = cb.length := by
          rw [hdi, ByteString.length_append]
          omega
        have hchar_scan := findCloseFrom_strChar hchar i
        rw [hB, hscan] at hchar_scan
        rw [hwidth] at hchar_scan
        have hscan_mid : findCloseFrom (bs.drop (i + cb.length)).toList (i + cb.length) =
            some close := by
          rw [← hmid0]
          exact hchar_scan.symm
        have hnext : i + cb.length ≤ close := findCloseFrom_ge _ _ _ hscan_mid
        cases strChar_shape hchar with
        | one u hlt hc hrow hctrl hq' hb' hm =>
            subst hc
            have hk : cb.length = 1 := by
              have hl := congrArg ByteString.length hrow
              rw [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 1) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 1 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = u +: mid := by rw [← hB]; exact hrow
            have hb0 : bs[i]? = some u := drop_head hd
            have hnot20 : ¬ u < 0x20 := by
              intro hh
              have h1 : u.toNat < 0x20 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              omega
            have hnotb : ¬ u = 0x5C := by
              intro hh
              subst hh
              exact hb' (by decide)
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => u.toNat :: cs)
                  (decodeEscapedFrom bs q close (i + 1) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg hnot20, if_neg hnotb, if_pos hlt]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 1) + extra := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 1) close
              hmid' hrestEq hn hlen hq extra]
            rfl
        | two b0 b1 h0 h0' h1 h1' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 2 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 2) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 2 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: mid := drop_tail hd
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hnot20 : ¬ b0 < 0x20 := by
              intro hh
              have h1' : b0.toNat < 0x20 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2 : 0xC2 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hnotb : ¬ b0 = 0x5C := by
              intro hh
              subst hh
              exact absurd h0 (by decide)
            have hnot80 : ¬ b0 < 0x80 := by
              intro hh
              have h1' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2 : 0xC2 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80), 2) :=
              utf8Step_two hd h0 h0' h1 h1' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 2) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg hnot20, if_neg hnotb, if_neg hnot80]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 2) + (extra + 1) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 2) close
              hmid' hrestEq hn hlen hq (extra + 1)]
            rfl
        | three0 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xE0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some 0xE0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80), 3) :=
              utf8Step_three0 hd (by decide) rfl h1 h1' h2 h2' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 3) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0xE0 : UInt8) < 0x20),
                if_neg (by decide : ¬ (0xE0 : UInt8) = 0x5C),
                if_neg (by decide : ¬ (0xE0 : UInt8) < 0x80)]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 3) + (extra + 2) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 3) close
              hmid' hrestEq hn hlen hq (extra + 2)]
            rfl
        | three1 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hnot20 : ¬ b0 < 0x20 := by
              intro hh
              have h1' : b0.toNat < 0x20 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xE1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hnotb : ¬ b0 = 0x5C := by
              intro hh
              subst hh
              exact absurd h0 (by decide)
            have hnot80 : ¬ b0 < 0x80 := by
              intro hh
              have h1' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xE1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80), 3) :=
              utf8Step_three1 hd h0 h0' h1 h1' h2 h2' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 3) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg hnot20, if_neg hnotb, if_neg hnot80]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 3) + (extra + 2) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 3) close
              hmid' hrestEq hn hlen hq (extra + 2)]
            rfl
        | three2 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xED +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some 0xED := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80), 3) :=
              utf8Step_three2 hd (by decide) rfl h1 h1' h2 h2' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => (0xD000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 3) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0xED : UInt8) < 0x20),
                if_neg (by decide : ¬ (0xED : UInt8) = 0x5C),
                if_neg (by decide : ¬ (0xED : UInt8) < 0x80)]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 3) + (extra + 2) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 3) close
              hmid' hrestEq hn hlen hq (extra + 2)]
            rfl
        | three3 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hnot20 : ¬ b0 < 0x20 := by
              intro hh
              have h1' : b0.toNat < 0x20 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xEE ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hnotb : ¬ b0 = 0x5C := by
              intro hh
              subst hh
              exact absurd h0 (by decide)
            have hnot80 : ¬ b0 < 0x80 := by
              intro hh
              have h1' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xEE ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80), 3) :=
              utf8Step_three3 hd h0 h0' h1 h1' h2 h2' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 3) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg hnot20, if_neg hnotb, if_neg hnot80]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 3) + (extra + 2) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 3) close
              hmid' hrestEq hn hlen hq (extra + 2)]
            rfl
        | four0 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xF0 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some 0xF0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hu : utf8Step bs i close =
                some ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80), 4) :=
              utf8Step_four0 hd (by decide) rfl h1 h1' h2 h2' h3 h3' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 4) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0xF0 : UInt8) < 0x20),
                if_neg (by decide : ¬ (0xF0 : UInt8) = 0x5C),
                if_neg (by decide : ¬ (0xF0 : UInt8) < 0x80)]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 4) + (extra + 3) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 4) close
              hmid' hrestEq hn hlen hq (extra + 3)]
            rfl
        | four1 b0 b1 b2 b3 h0 h0' h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hnot20 : ¬ b0 < 0x20 := by
              intro hh
              have h1' : b0.toNat < 0x20 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xF1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hnotb : ¬ b0 = 0x5C := by
              intro hh
              subst hh
              exact absurd h0 (by decide)
            have hnot80 : ¬ b0 < 0x80 := by
              intro hh
              have h1' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hh
              have h2' : 0xF1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              omega
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), 4) :=
              utf8Step_four1 hd h0 h0' h1 h1' h2 h2' h3 h3' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 4) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg hnot20, if_neg hnotb, if_neg hnot80]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 4) + (extra + 3) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 4) close
              hmid' hrestEq hn hlen hq (extra + 3)]
            rfl
        | four2 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc]
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xF4 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some 0xF4 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hu : utf8Step bs i close =
                some (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80), 4) :=
              utf8Step_four2 hd (by decide) rfl h1 h1' h2 h2' h3 h3' rfl hn
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => (0x100000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) :: cs)
                  (decodeEscapedFrom bs q close (i + 4) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0xF4 : UInt8) < 0x20),
                if_neg (by decide : ¬ (0xF4 : UInt8) = 0x5C),
                if_neg (by decide : ¬ (0xF4 : UInt8) < 0x80)]
              simp only [hu]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 4) + (extra + 3) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 4) close
              hmid' hrestEq hn hlen hq (extra + 3)]
            rfl
        | short e he hrow =>
            have hk : cb.length = 2 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 2) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 2 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: e +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = e +: mid := drop_tail hd
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some e := drop_head hd1
            have hes : escapeAt bs q i e = .done (c, i + 2) := escapeAt_short he
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => c :: cs)
                  (decodeEscapedFrom bs q close (i + 2) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0x5C : UInt8) < 0x20), if_pos trivial]
              simp only [hb1, hes]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 2) + (extra + 1) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 2) close
              hmid' hrestEq hn hlen hq (extra + 1)]
            rfl
        | escU h0 h1 h2 h3 hx hs hm hrow =>
            have hk : cb.length = 6 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 6) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 6 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid := by
              rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = 0x75 +: h0 +: h1 +: h2 +: h3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = h0 +: h1 +: h2 +: h3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = h1 +: h2 +: h3 +: mid := drop_tail hd2
            have hd4 : bs.drop (i + 4) = h2 +: h3 +: mid := drop_tail hd3
            have hd5 : bs.drop (i + 5) = h3 +: mid := drop_tail hd4
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some 0x75 := drop_head hd1
            have hb2 : bs[i + 2]? = some h0 := drop_head hd2
            have hb3 : bs[i + 3]? = some h1 := drop_head hd3
            have hb4 : bs[i + 4]? = some h2 := drop_head hd4
            have hb5 : bs[i + 5]? = some h3 := drop_head hd5
            have hes : escapeAt bs q i 0x75 = .done (c, i + 6) :=
              escapeAt_escU_done hb2 hb3 hb4 hb5 hx hs.2 hm.2
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => c :: cs)
                  (decodeEscapedFrom bs q close (i + 6) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0x5C : UInt8) < 0x20), if_pos trivial]
              simp only [hb1, hes]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 6) + (extra + 5) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 6) close
              hmid' hrestEq hn hlen hq (extra + 5)]
            rfl
        | escPair h0 h1 h2 h3 l0 l1 l2 l3 hhi hlo hh hl hc hm hrow =>
            have hk : cb.length = 12 := by
              have hl' := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl'
              omega
            have hmid' : mid = bs.drop (i + 12) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 12 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := by
              rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = 0x75 +: h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd2
            have hd4 : bs.drop (i + 4) = h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd3
            have hd5 : bs.drop (i + 5) = h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd4
            have hd6 : bs.drop (i + 6) = 0x5C +:
                0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd5
            have hd7 : bs.drop (i + 7) = 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd6
            have hd8 : bs.drop (i + 8) = l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd7
            have hd9 : bs.drop (i + 9) = l1 +: l2 +: l3 +: mid := drop_tail hd8
            have hd10 : bs.drop (i + 10) = l2 +: l3 +: mid := drop_tail hd9
            have hd11 : bs.drop (i + 11) = l3 +: mid := drop_tail hd10
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some 0x75 := drop_head hd1
            have hb2 : bs[i + 2]? = some h0 := drop_head hd2
            have hb3 : bs[i + 3]? = some h1 := drop_head hd3
            have hb4 : bs[i + 4]? = some h2 := drop_head hd4
            have hb5 : bs[i + 5]? = some h3 := drop_head hd5
            have hb6 : bs[i + 6]? = some 0x5C := drop_head hd6
            have hb7 : bs[i + 7]? = some 0x75 := drop_head hd7
            have hb8 : bs[i + 8]? = some l0 := drop_head hd8
            have hb9 : bs[i + 9]? = some l1 := drop_head hd9
            have hb10 : bs[i + 10]? = some l2 := drop_head hd10
            have hb11 : bs[i + 11]? = some l3 := drop_head hd11
            have hes : escapeAt bs q i 0x75 = .done (c, i + 12) :=
              escapeAt_escPair_done hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11
                hhi hlo hh hl hc hm.2
            have hfuel_eq : close - i + extra = (close - i + extra - 1) + 1 := by omega
            have hstep : decodeEscapedFrom bs q close i (close - i + extra) =
                Step.map (fun cs => c :: cs)
                  (decodeEscapedFrom bs q close (i + 12) ((close - i + extra) - 1)) := by
              rw [hfuel_eq, decodeEscapedFrom, if_neg (by omega : ¬ i ≥ close)]
              simp only [hb0]
              rw [if_neg (by decide : ¬ (0x5C : UInt8) < 0x20), if_pos trivial]
              simp only [hb1, hes]
              rw [show close - i + extra - 1 + 1 - 1 = (close - i + extra) - 1 by omega]
            have hfe : (close - i + extra) - 1 = close - (i + 12) + (extra + 11) := by omega
            rw [hstep, hfe]
            rw [ih mid.length hmid_lt mid cs' rest rfl htail bs q (i + 12) close
              hmid' hrestEq hn hlen hq (extra + 11)]
            rfl
        | escLone h0 h1 h2 h3 hm hx hs hrow =>
            exact absurd hm (by decide)

/-- An empty body has no noncharacter. -/
theorem bodyNonchar_empty {bs : Bytes} {lo to : Nat} (h : to ≤ lo) :
    bodyNonchar bs lo to = none := by
  unfold bodyNonchar
  rw [show (bs.drop lo).take (to - lo) = empty by
    rw [Nat.sub_eq_zero_of_le h, ByteString.take_zero]]
  simp [twBodyScan, twScanFrom, twScanFrom_nil]

/-- A strict character reading of a body ending at the closing quote has no raw
noncharacter. -/
theorem strChars_bodyNonchar_none_aux :
    ∀ n, ∀ (B : Bytes) (cs : List Nat) (rest : Bytes),
      B.length = n → StrChars .strict B cs rest →
      ∀ (bs : Bytes) (i close : Nat),
        B = bs.drop i → rest = bs.drop (close + 1) →
          i ≤ close → close < bs.length → bs[close]? = some 0x22 →
            bodyNonchar bs i close = none := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro B cs rest hBlen h bs i close hB hrestEq hi hlen hq
      rcases strChars_cases h with ⟨rfl, rest', hBnil, hrestnil⟩ |
        ⟨c, cs', mid, rfl, hchar, htail⟩
      · subst hrestnil
        have hdrop : bs.drop i = bs.drop close := by
          rw [← hB, hBnil, ByteString.drop_eq_getElem_cons hq, ← hrestEq]
        have hidx : i = close := by
          have hl := congrArg ByteString.length hdrop
          rw [ByteString.length_drop, ByteString.length_drop] at hl
          omega
        rw [hidx]
        exact bodyNonchar_empty (Nat.le_refl close)
      · obtain ⟨cb, hBcb, hall⟩ := strChar_append hchar
        have hdi : bs.drop i = cb ++ mid := hB.symm.trans hBcb
        have hmid_lt : mid.length < n := by
          have := string_strChar_length_lt hchar
          omega
        have hBlen2 : B.length = cb.length + mid.length := by
          rw [hBcb, ByteString.length_append]
        have hmid0 : mid = bs.drop (i + cb.length) := by
          calc mid = (cb ++ mid).drop cb.length := (ByteString.drop_left cb mid).symm
            _ = (bs.drop i).drop cb.length := by rw [hdi]
            _ = bs.drop (i + cb.length) := ByteString.drop_drop bs
        have h' : StrChars .strict (bs.drop i) (c :: cs') rest := by rw [← hB]; exact h
        have hscan := strChars_scan hlen hi hrestEq h'
        have hwidth : (bs.drop i).length - mid.length = cb.length := by
          rw [hdi, ByteString.length_append]
          omega
        have hchar_scan := findCloseFrom_strChar hchar i
        rw [hB, hscan] at hchar_scan
        rw [hwidth] at hchar_scan
        have hscan_mid : findCloseFrom (bs.drop (i + cb.length)).toList (i + cb.length) =
            some close := by
          rw [← hmid0]
          exact hchar_scan.symm
        have hnext : i + cb.length ≤ close := findCloseFrom_ge _ _ _ hscan_mid
        cases strChar_shape hchar with
        | one u hlt hc hrow hctrl hq' hb' hm =>
            subst hc
            have hk : cb.length = 1 := by
              have hl := congrArg ByteString.length hrow
              rw [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 1) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 1 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = u +: mid := by rw [← hB]; exact hrow
            have hb0 : bs[i]? = some u := drop_head hd
            have hlt' : u.toNat < 0xED := by
              have h : u.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
              omega
            exact (bodyNonchar_byte hb0 hlt' hn).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 1) close
                hmid' hrestEq hn hlen hq)
        | two b0 b1 h0 h0' h1 h1' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 2 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 2) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 2 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: mid := drop_tail hd
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80), 2) :=
              utf8Step_two hd h0 h0' h1 h1' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 2) close
                hmid' hrestEq hn hlen hq)
        | three0 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xE0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some 0xE0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80), 3) :=
              utf8Step_three0 hd (by decide) rfl h1 h1' h2 h2' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 3) close
                hmid' hrestEq hn hlen hq)
        | three1 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80), 3) :=
              utf8Step_three1 hd h0 h0' h1 h1' h2 h2' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 3) close
                hmid' hrestEq hn hlen hq)
        | three2 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xED +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some 0xED := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80), 3) :=
              utf8Step_three2 hd (by decide) rfl h1 h1' h2 h2' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 3) close
                hmid' hrestEq hn hlen hq)
        | three3 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 3 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 3) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 3 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: mid := drop_tail hd1
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                  (b2.toNat - 0x80), 3) :=
              utf8Step_three3 hd h0 h0' h1 h1' h2 h2' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 3) close
                hmid' hrestEq hn hlen hq)
        | four0 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xF0 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some 0xF0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hu : utf8Step bs i close =
                some ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80), 4) :=
              utf8Step_four0 hd (by decide) rfl h1 h1' h2 h2' h3 h3' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 4) close
                hmid' hrestEq hn hlen hq)
        | four1 b0 b1 b2 b3 h0 h0' h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some b0 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hu : utf8Step bs i close =
                some ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                  (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), 4) :=
              utf8Step_four1 hd h0 h0' h1 h1' h2 h2' h3 h3' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 4) close
                hmid' hrestEq hn hlen hq)
        | four2 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            rw [hc] at hm
            have hk : cb.length = 4 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 4) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 4 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0xF4 +: b1 +: b2 +: b3 +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = b2 +: b3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = b3 +: mid := drop_tail hd2
            have hb0 : bs[i]? = some 0xF4 := drop_head hd
            have hb1 : bs[i + 1]? = some b1 := drop_head hd1
            have hb2 : bs[i + 2]? = some b2 := drop_head hd2
            have hb3 : bs[i + 3]? = some b3 := drop_head hd3
            have hu : utf8Step bs i close =
                some (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80), 4) :=
              utf8Step_four2 hd (by decide) rfl h1 h1' h2 h2' h3 h3' rfl hn
            exact (bodyNonchar_utf8_transfer hu hm.2).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 4) close
                hmid' hrestEq hn hlen hq)
        | short e he hrow =>
            have hk : cb.length = 2 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 2) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 2 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: e +: mid := by rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = e +: mid := drop_tail hd
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some e := drop_head hd1
            exact (bodyNonchar_esc2 hb0 hb1 (escVal_toNat_lt he) hn).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 2) close
                hmid' hrestEq hn hlen hq)
        | escU h0 h1 h2 h3 hx hs hm hrow =>
            have hk : cb.length = 6 := by
              have hl := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl
              omega
            have hmid' : mid = bs.drop (i + 6) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 6 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid := by
              rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = 0x75 +: h0 +: h1 +: h2 +: h3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = h0 +: h1 +: h2 +: h3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = h1 +: h2 +: h3 +: mid := drop_tail hd2
            have hd4 : bs.drop (i + 4) = h2 +: h3 +: mid := drop_tail hd3
            have hd5 : bs.drop (i + 5) = h3 +: mid := drop_tail hd4
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some 0x75 := drop_head hd1
            have hb2 : bs[i + 2]? = some h0 := drop_head hd2
            have hb3 : bs[i + 3]? = some h1 := drop_head hd3
            have hb4 : bs[i + 4]? = some h2 := drop_head hd4
            have hb5 : bs[i + 5]? = some h3 := drop_head hd5
            exact (bodyNonchar_esc6 hb0 hb1 hb2 hb3 hb4 hb5 hx hn).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 6) close
                hmid' hrestEq hn hlen hq)
        | escPair h0 h1 h2 h3 l0 l1 l2 l3 hhi hlo hh hl hc hm hrow =>
            have hk : cb.length = 12 := by
              have hl' := congrArg ByteString.length hrow
              simp only [ByteString.length_cons] at hl'
              omega
            have hmid' : mid = bs.drop (i + 12) := by rw [hk] at hmid0; exact hmid0
            have hn : i + 12 ≤ close := by rw [hk] at hnext; exact hnext
            have hd : bs.drop i = 0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := by
              rw [← hB]; exact hrow
            have hd1 : bs.drop (i + 1) = 0x75 +: h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd
            have hd2 : bs.drop (i + 2) = h0 +: h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd1
            have hd3 : bs.drop (i + 3) = h1 +: h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd2
            have hd4 : bs.drop (i + 4) = h2 +: h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd3
            have hd5 : bs.drop (i + 5) = h3 +:
                0x5C +: 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd4
            have hd6 : bs.drop (i + 6) = 0x5C +:
                0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd5
            have hd7 : bs.drop (i + 7) = 0x75 +: l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd6
            have hd8 : bs.drop (i + 8) = l0 +: l1 +: l2 +: l3 +: mid := drop_tail hd7
            have hd9 : bs.drop (i + 9) = l1 +: l2 +: l3 +: mid := drop_tail hd8
            have hd10 : bs.drop (i + 10) = l2 +: l3 +: mid := drop_tail hd9
            have hd11 : bs.drop (i + 11) = l3 +: mid := drop_tail hd10
            have hb0 : bs[i]? = some 0x5C := drop_head hd
            have hb1 : bs[i + 1]? = some 0x75 := drop_head hd1
            have hb2 : bs[i + 2]? = some h0 := drop_head hd2
            have hb3 : bs[i + 3]? = some h1 := drop_head hd3
            have hb4 : bs[i + 4]? = some h2 := drop_head hd4
            have hb5 : bs[i + 5]? = some h3 := drop_head hd5
            have hb6 : bs[i + 6]? = some 0x5C := drop_head hd6
            have hb7 : bs[i + 7]? = some 0x75 := drop_head hd7
            have hb8 : bs[i + 8]? = some l0 := drop_head hd8
            have hb9 : bs[i + 9]? = some l1 := drop_head hd9
            have hb10 : bs[i + 10]? = some l2 := drop_head hd10
            have hb11 : bs[i + 11]? = some l3 := drop_head hd11
            exact (bodyNonchar_esc12 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11
              hhi hlo hn).2
              (ih mid.length hmid_lt mid cs' rest rfl htail bs (i + 12) close
                hmid' hrestEq hn hlen hq)
        | escLone h0 h1 h2 h3 hm hx hs hrow =>
            exact absurd hm (by decide)

/-- The closing quote of a successful scan is the quote at its result. -/
theorem findClose_get_quote {bs : Bytes} {q close : Nat}
    (h : findClose bs q = some close) : bs[close]? = some 0x22 := by
  have h' : findCloseFrom (bs.drop (q + 1)).toList (q + 1) = some close := h
  have hge := findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close h'
  have hget := findCloseFrom_get (bs.drop (q + 1)).toList (q + 1) close h'
  have hdrop : (bs.drop (q + 1)).toList = bs.toList.drop (q + 1) := by simp
  rw [hdrop, List.getElem?_drop] at hget
  rw [show q + 1 + (close - (q + 1)) = close by omega] at hget
  rwa [ByteString.toList_getElem?_eq_getElem?] at hget

/-- The escaped-string contract: the decoder returns the strict reading of the
body exactly when the whole body is strict, whatever follows the closing
quote. -/
theorem decodeEscaped_spec_holds : decodeEscaped_spec := by
  intro bs q bodyStart close cs hbody hfind
  subst hbody
  have hqclose : bs[close]? = some 0x22 := findClose_get_quote hfind
  have hclen : close < bs.length := findCloseFrom_close_lt hfind
  have hge : q + 1 ≤ close := findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close hfind
  constructor
  · intro hdec
    unfold decodeEscaped at hdec
    cases hdf : decodeEscapedFrom bs q close (q + 1) (close - (q + 1)) with
    | done dcs =>
        simp only [hdf] at hdec
        cases hbn : bodyNonchar bs (q + 1) close with
        | some k =>
            rw [hbn] at hdec
            simp at hdec
        | none =>
            rw [hbn] at hdec
            cases hdec
            refine ⟨hge, hclen, ?_⟩
            intro rest
            exact decodeEscapedFrom_sound (close - (q + 1)) bs q close (q + 1) cs
              hdf hbn hfind rest
    | bad r => simp [hdf] at hdec
    | depth o => simp [hdf] at hdec
    | exhausted => simp [hdf] at hdec
  · rintro ⟨hle, hclen', hstr⟩
    have hsplit := drop_eq_slice_quote (bs := bs) (i := q + 1) (close := close) hle hqclose
    have hstr0 : StrChars .strict (bs.drop (q + 1)) cs (bs.drop (close + 1)) := by
      rw [hsplit]
      exact hstr (bs.drop (close + 1))
    have hdf : decodeEscapedFrom bs q close (q + 1) (close - (q + 1)) = .done cs := by
      have := decodeEscapedFrom_complete_aux (bs.drop (q + 1)).length (bs.drop (q + 1)) cs
        (bs.drop (close + 1)) rfl hstr0 bs q (q + 1) close rfl rfl hle hclen' hqclose 0
      simpa using this
    have hbn : bodyNonchar bs (q + 1) close = none :=
      strChars_bodyNonchar_none_aux (bs.drop (q + 1)).length (bs.drop (q + 1)) cs
        (bs.drop (close + 1)) rfl hstr0 bs (q + 1) close rfl rfl hle hclen' hqclose
    unfold decodeEscaped
    simp only [hdf]
    rw [hbn]

/-- Left cancellation of byte concatenation. -/
theorem append_left_cancel {a b c : Bytes} (h : a ++ b = a ++ c) : b = c := by
  apply ByteString.eq_of_toList_eq
  have h' := congrArg (fun x : Bytes => x.toList) h
  rw [ByteString.toList_append, ByteString.toList_append] at h'
  exact List.append_cancel_left h'

/-- A byte list with no special byte has every byte above the control range and
away from the backslash. -/
private theorem hasSpecialFrom_false {l : List UInt8} (h : hasSpecialFrom l = false) :
    ∀ (i : Nat) (b : UInt8), l[i]? = some b → b ≠ 0x5C ∧ ¬ b < 0x20 := by
  induction l with
  | nil =>
      intro i b hb
      simp at hb
  | cons a t ih =>
      intro i b hb
      have h' : (a == 0x5C || decide (a < 0x20) || hasSpecialFrom t) = false := h
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h'
      obtain ⟨⟨ha, hctrl⟩, ht⟩ := h'
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          refine ⟨?_, ?_⟩
          · intro hc
            rw [hc] at ha
            simp at ha
          · simpa using hctrl
      | succ i =>
          rw [List.getElem?_cons_succ] at hb
          exact ih ht i b hb

/-- A byte of a slice without special bytes is neither the backslash nor a
control byte. -/
theorem hasSpecial_false_byte {bs : Bytes} {lo hi j : Nat} {b : UInt8}
    (h : hasSpecial bs lo hi = false) (hj : lo ≤ j) (hlt : j < hi)
    (hb : bs[j]? = some b) : b ≠ 0x5C ∧ ¬ b < 0x20 := by
  unfold hasSpecial at h
  have hlist : ((bs.drop lo).take (hi - lo)).toList[j - lo]? = some b := by
    rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_take]
    rw [if_pos (by omega)]
    rw [ByteString.getElem?_drop]
    rw [show lo + (j - lo) = j by omega]
    exact hb
  exact hasSpecialFrom_false h (j - lo) b hlist

/-- An `one`-byte character's head byte is the code point. -/
theorem utf8Char_ascii {b0 : UInt8} {rest : Bytes} {c : Nat} {mid : Bytes}
    (h : Utf8Char (b0 +: rest) c mid) (hlt : b0 < 0x80) :
    c = b0.toNat ∧ mid = rest := by
  generalize hB : (b0 +: rest) = B at h
  cases h with
  | one hlt' =>
      rename_i u
      have hh := ByteString.cons_inj.mp hB
      exact ⟨by rw [← hh.1], hh.2.symm⟩
  | two h0 h0' h1 h1' =>
      rename_i b1 b2
      have hh := ByteString.cons_inj.mp hB
      rw [← hh.1] at h0
      have h1' : 0xC2 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
      have h2' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
      omega
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hh := ByteString.cons_inj.mp hB
      rw [hh.1] at hlt
      exact absurd hlt (by decide)
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i b1 b2 b3
      have hh := ByteString.cons_inj.mp hB
      rw [← hh.1] at h0
      have h1' : 0xE1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
      have h2' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
      omega
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hh := ByteString.cons_inj.mp hB
      rw [hh.1] at hlt
      exact absurd hlt (by decide)
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i b1 b2 b3
      have hh := ByteString.cons_inj.mp hB
      rw [← hh.1] at h0
      have h1' : 0xEE ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
      have h2' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
      omega
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hh := ByteString.cons_inj.mp hB
      rw [hh.1] at hlt
      exact absurd hlt (by decide)
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3 b4
      have hh := ByteString.cons_inj.mp hB
      rw [← hh.1] at h0
      have h1' : 0xF1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
      have h2' : b0.toNat < 0x80 := by simpa [UInt8.lt_iff_toNat_lt] using hlt
      omega
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hh := ByteString.cons_inj.mp hB
      rw [hh.1] at hlt
      exact absurd hlt (by decide)

/-- No quote sits inside a closing-quote scan's range unless it is escaped, and
an unescaped slice has no backslash. -/
theorem no_quote_of_findClose {bs : Bytes} {q close j : Nat}
    (hq : bs[q]? = some 0x22) (hfind : findClose bs q = some close)
    (hsp : hasSpecial bs (q + 1) close = false)
    (hj1 : q + 1 ≤ j) (hj2 : j < close) : bs[j]? ≠ some 0x22 := by
  intro hbj
  have hclosed := findClose_closed hq hfind
  have hprev := hclosed.2.2 j hj1 hj2 hbj
  by_cases hjq : j = q + 1
  · subst hjq
    rw [show q + 1 - 1 = q by omega] at hprev
    rw [hq] at hprev
    simp at hprev
  · have hj1' : q + 1 ≤ j - 1 := by omega
    have hj2' : j - 1 < close := by omega
    exact (hasSpecial_false_byte hsp hj1' hj2' hprev).1 rfl

/-- The empty byte string has size zero. -/
@[simp] theorem size_empty_bytes : (ByteString.empty : Bytes).size = 0 := by
  rw [show (ByteString.empty : Bytes) = ByteString.literal [] from rfl,
    ByteString.size_literal]
  rfl

/-- The remainder of a sliced character is the next slice. -/
theorem tail_of_char {bs : Bytes} {i close k : Nat} {cb r : Bytes}
    (hslice : (bs.drop i).take (close - i) = cb ++ r)
    (hk : cb.length = k) (hkclose : k ≤ close - i) :
    (bs.drop (i + k)).take (close - (i + k)) = r := by
  have hsplit := drop_take_split (bs := bs) (i := i) (n := close - i) (w := k) hkclose
  have hXlen : k ≤ (bs.drop i).length := by
    have h := congrArg ByteString.length hslice
    rw [ByteString.length_take, ByteString.length_append] at h
    have h1 : k ≤ min (close - i) (bs.drop i).length := by
      rw [h, ← hk]
      omega
    exact Nat.le_trans h1 (Nat.min_le_right _ _)
  have htake : (bs.drop i).take k = cb := by
    have h1 : cb ++ r = (bs.drop i).take k ++
        (bs.drop (i + k)).take (close - i - k) := by
      rw [← hslice, ← hsplit]
    have h2 := congrArg (fun z : Bytes => z.take k) h1
    have hcb : (cb ++ r).take k = cb := by
      rw [← hk]
      exact take_left cb r
    have hlen : ((bs.drop i).take k).length = k := by
      rw [ByteString.length_take, Nat.min_eq_left hXlen]
    have hxk : ((bs.drop i).take k ++
        (bs.drop (i + k)).take (close - i - k)).take k = (bs.drop i).take k := by
      have h := take_left ((bs.drop i).take k)
        ((bs.drop (i + k)).take (close - i - k))
      rw [hlen] at h
      exact h
    rw [hcb, hxk] at h2
    exact h2.symm
  rw [htake, show close - i - k = close - (i + k) by omega] at hsplit
  have heq : cb ++ r = cb ++ (bs.drop (i + k)).take (close - (i + k)) := by
    rw [← hslice]
    exact hsplit
  exact (append_left_cancel heq).symm

/-- A strict raw `Utf8Reads` of a slice with no special bytes is a strict
`StrChars` of that slice before the closing quote. -/
theorem strChars_of_utf8Reads :
    ∀ n, ∀ (B : Bytes) (cs : List Nat), B.length = n → Utf8Reads B cs →
    ∀ (bs : Bytes) (i close : Nat),
      (bs.drop i).take (close - i) = B →
      i ≤ close → close < bs.length →
      (∀ (j : Nat) (b : UInt8), i ≤ j → j < close → bs[j]? = some b →
        b ≠ 0x5C ∧ ¬ b < 0x20) →
      (∀ j, i ≤ j → j < close → bs[j]? ≠ some 0x22) →
      (∀ c ∈ cs, IsNoncharacter c = false) →
      ∀ rest, StrChars .strict (B ++ (0x22 +: rest)) cs rest := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro B cs hlen hreads bs i close hslice hi hclen hbyte hnoq hnc rest
      cases cs with
      | nil =>
          have hB : B = empty := utf8Reads_nil_tail hreads rfl
          rw [hB, ByteString.empty_append]
          exact StrChars.nil
      | cons c cs0 =>
          obtain ⟨r, hchar, hrest⟩ := utf8Reads_cons_inv hreads
          have hsl : B.length = close - i := by
            rw [← hslice, ByteString.length_take, ByteString.length_drop]
            rw [Nat.min_eq_left (by omega)]
          have hr_lt : r.length < n := by
            have := string_utf8Char_length_lt hchar
            omega
          have hnc' : ∀ x ∈ cs0, IsNoncharacter x = false :=
            fun x hx => hnc x (List.mem_cons_of_mem _ hx)
          cases hchar with
          | one hlt =>
              rename_i u
              have hkclose : 1 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) = (u +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 1)).take (close - (i + 1)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have hi_lt : i < close := by omega
              have hb0 : bs[i]? = some u := by
                have h1 : ((bs.drop i).take (close - i))[0]? = some u := by
                  rw [hslice]
                  exact ByteString.getElem?_cons_zero u r
                rw [ByteString.getElem?_take] at h1
                rw [if_pos (by omega : 0 < close - i)] at h1
                rw [ByteString.getElem?_drop] at h1
                simpa using h1
              have hbytei := hbyte i u (Nat.le_refl i) hi_lt hb0
              have hltn : u.toNat < 0x80 := by
                simpa [UInt8.lt_iff_toNat_lt] using hlt
              have hctrl : 0x20 ≤ u.toNat := by
                have h1 : ¬ u.toNat < 0x20 := by
                  simpa [UInt8.lt_iff_toNat_lt] using hbytei.2
                omega
              have hu22 : u ≠ 0x22 := by
                intro hc
                exact hnoq i (Nat.le_refl i) hi_lt (by rw [hb0, hc])
              have hq : u.toNat ≠ 0x22 := by
                intro hc
                exact hu22 (UInt8.toNat_inj.mp (by simpa using hc))
              have hb5c : u.toNat ≠ 0x5C := by
                intro hc
                exact hbytei.1 (UInt8.toNat_inj.mp (by simpa using hc))
              have hm : ModeAllows .strict u.toNat := charAllowed_of_byte hltn hctrl
              rw [ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.one hlt) hctrl hq hb5c hm)
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 1) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | two h0 h0' h1 h1' =>
              rename_i b0 b1
              have hkclose : 2 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) = (b0 +: b1 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 2)).take (close - (i + 2)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h0n : 0xC2 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              rw [ByteString.cons_append, ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.two h0 h0' h1 h1')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.two h0 h0' h1 h1' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 2) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | three₀ h1 h1' h2 h2' =>
              rename_i b1 b2
              have hkclose : 3 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (0xE0 +: b1 +: b2 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 3)).take (close - (i + 3)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h1n : 0xA0 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.three₀ h1 h1' h2 h2')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.three₀ h1 h1' h2 h2' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 3) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | three₁ h0 h0' h1 h1' h2 h2' =>
              rename_i b0 b1 b2
              have hkclose : 3 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (b0 +: b1 +: b2 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 3)).take (close - (i + 3)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h0n : 0xE1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.three₁ h0 h0' h1 h1' h2 h2')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.three₁ h0 h0' h1 h1' h2 h2' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 3) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | three₂ h1 h1' h2 h2' =>
              rename_i b1 b2
              have hkclose : 3 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (0xED +: b1 +: b2 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 3)).take (close - (i + 3)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.three₂ h1 h1' h2 h2')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.three₂ h1 h1' h2 h2' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 3) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | three₃ h0 h0' h1 h1' h2 h2' =>
              rename_i b0 b1 b2
              have hkclose : 3 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (b0 +: b1 +: b2 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 3)).take (close - (i + 3)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h0n : 0xEE ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.three₃ h0 h0' h1 h1' h2 h2')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.three₃ h0 h0' h1 h1' h2 h2' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 3) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | four₀ h1 h1' h2 h2' h3 h3' =>
              rename_i b1 b2 b3
              have hkclose : 4 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (0xF0 +: b1 +: b2 +: b3 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.cons_append, ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 4)).take (close - (i + 4)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h1n : 0x90 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              have h3n : 0x80 ≤ b3.toNat := by simpa [UInt8.le_iff_toNat_le] using h3
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.four₀ h1 h1' h2 h2' h3 h3')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.four₀ h1 h1' h2 h2' h3 h3' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 4) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
              rename_i b0 b1 b2 b3
              have hkclose : 4 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (b0 +: b1 +: b2 +: b3 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.cons_append, ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 4)).take (close - (i + 4)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h0n : 0xF1 ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using h0
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              have h3n : 0x80 ≤ b3.toNat := by simpa [UInt8.le_iff_toNat_le] using h3
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 4) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)
          | four₂ h1 h1' h2 h2' h3 h3' =>
              rename_i b1 b2 b3
              have hkclose : 4 ≤ close - i := by
                rw [← hsl]
                simp only [ByteString.length_cons]
                omega
              have hslice1 : (bs.drop i).take (close - i) =
                  (0xF4 +: b1 +: b2 +: b3 +: empty) ++ r := by
                rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                  ByteString.cons_append, ByteString.empty_append]
                exact hslice
              have htail : (bs.drop (i + 4)).take (close - (i + 4)) = r :=
                tail_of_char hslice1 (by simp [ByteString.size_cons, size_empty_bytes]) hkclose
              have h1n : 0x80 ≤ b1.toNat := by simpa [UInt8.le_iff_toNat_le] using h1
              have h2n : 0x80 ≤ b2.toNat := by simpa [UInt8.le_iff_toNat_le] using h2
              have h3n : 0x80 ≤ b3.toNat := by simpa [UInt8.le_iff_toNat_le] using h3
              rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
                ByteString.cons_append]
              exact StrChars.cons
                (StrChar.unescaped (Utf8Char.four₂ h1 h1' h2 h2' h3 h3')
                  (by omega) (by omega) (by omega)
                  (by
                    refine ⟨utf8Char_scalar' (Utf8Char.four₂ h1 h1' h2 h2' h3 h3' (rest := r)), ?_⟩
                    exact hnc _ (by simp)))
                (ih r.length hr_lt r cs0 rfl hrest bs (i + 4) close htail
                  (by omega) hclen
                  (fun j b' hj1 hj2 hb => hbyte j b' (by omega) hj2 hb)
                  (fun j hj1 hj2 => hnoq j (by omega) hj2)
                  hnc' rest)

/-- Peeling a non-quote head byte off a body before the closing quote. -/
theorem peel_head {body rest : Bytes} {hd : UInt8} {mid : Bytes}
    (h : body ++ (0x22 +: rest) = hd +: mid) (hh : hd ≠ 0x22) :
    ∃ body' : Bytes, body = hd +: body' ∧ mid = body' ++ (0x22 +: rest) := by
  rcases ByteString.eq_empty_or_cons body with hnil | ⟨b, t, hbody⟩
  · rw [hnil, ByteString.empty_append] at h
    have hh' := (ByteString.cons_inj.mp h).1
    exact (hh hh'.symm).elim
  · rw [hbody, ByteString.cons_append] at h
    obtain ⟨hb, ht⟩ := ByteString.cons_inj.mp h
    exact ⟨t, by rw [hbody, hb], ht.symm⟩

/-- A per-position byte property transfers to the tail after a drop. -/
theorem ne_of_drop {body body' : Bytes} {k : Nat} {x : UInt8}
    (hdrop : body.drop k = body')
    (h : ∀ j, j < body.length → body[j]? ≠ some x) :
    ∀ j, j < body'.length → body'[j]? ≠ some x := by
  intro j hj hb
  have hlen : body'.length = body.length - k := by
    rw [← hdrop, ByteString.length_drop]
  have hkj : k + j < body.length := by omega
  have hget : body[k + j]? = some x := by
    rw [← ByteString.getElem?_drop (bs := body) (n := k) (i := j), hdrop]
    exact hb
  exact h (k + j) hkj hget

/-- A strict `StrChars` of a body with no raw quote or backslash reads the body
as strict UTF-8. -/
theorem utf8Reads_of_strChars :
    ∀ n, ∀ (body : Bytes) (cs : List Nat) (rest : Bytes),
      body.length = n → StrChars .strict (body ++ (0x22 +: rest)) cs rest →
      (∀ j, j < body.length → body[j]? ≠ some 0x5C) →
      (∀ j, j < body.length → body[j]? ≠ some 0x22) →
      Utf8Reads body cs := by
  set_option maxRecDepth 1000000 in
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro body cs rest hlen h hno5c hnoq
      rcases strChars_cases h with ⟨rfl, rest', hBnil, hrestnil⟩ |
        ⟨c, cs', mid, rfl, hchar, htail⟩
      · rcases ByteString.eq_empty_or_cons body with hnil | ⟨b, t, hbody⟩
        · rw [hnil]
          exact Utf8Reads.nil
        · rw [hbody, ByteString.cons_append] at hBnil
          have hb : b = 0x22 := (ByteString.cons_inj.mp hBnil).1
          have hcontra : body[0]? = some 0x22 := by
            rw [hbody, hb]
            exact ByteString.getElem?_cons_zero 0x22 t
          exact absurd hcontra
            (hnoq 0 (by rw [hbody, ByteString.length_cons]; omega))
      · cases strChar_shape hchar with
        | one u hlt hc hrow hctrl hq' hb' hm =>
            subst hc
            have hne : u ≠ 0x22 := by
              intro hh
              exact hq' (by rw [hh]; decide)
            obtain ⟨body', hbody, hmid⟩ := peel_head hrow hne
            have hdrop : body.drop 1 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 1 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.one hlt)
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | two b0 b1 h0 h0' h1 h1' hc hrow hm =>
            subst hc
            have hne0 : b0 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h0 (by decide)
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨body', hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            have hbody : body = b0 +: b1 +: body' := by rw [hbody1, hbody2]
            have hdrop : body.drop 2 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 2 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid2]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.two h0 h0' h1 h1')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | three0 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            subst hc
            have hne0 : (0xE0 : UInt8) ≠ 0x22 := by decide
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨body', hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            have hbody : body = 0xE0 +: b1 +: b2 +: body' := by rw [hbody1, hbody2, hbody3]
            have hdrop : body.drop 3 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 3 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid3]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.three₀ h1 h1' h2 h2')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | three1 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            subst hc
            have hne0 : b0 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h0 (by decide)
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨body', hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            have hbody : body = b0 +: b1 +: b2 +: body' := by rw [hbody1, hbody2, hbody3]
            have hdrop : body.drop 3 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 3 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid3]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.three₁ h0 h0' h1 h1' h2 h2')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | three2 b1 b2 h1 h1' h2 h2' hc hrow hm =>
            subst hc
            have hne0 : (0xED : UInt8) ≠ 0x22 := by decide
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨body', hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            have hbody : body = 0xED +: b1 +: b2 +: body' := by rw [hbody1, hbody2, hbody3]
            have hdrop : body.drop 3 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 3 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid3]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.three₂ h1 h1' h2 h2')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | three3 b0 b1 b2 h0 h0' h1 h1' h2 h2' hc hrow hm =>
            subst hc
            have hne0 : b0 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h0 (by decide)
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨body', hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            have hbody : body = b0 +: b1 +: b2 +: body' := by rw [hbody1, hbody2, hbody3]
            have hdrop : body.drop 3 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 3 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid3]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.three₃ h0 h0' h1 h1' h2 h2')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | four0 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            subst hc
            have hne0 : (0xF0 : UInt8) ≠ 0x22 := by decide
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            have hne3 : b3 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h3 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨t3, hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            obtain ⟨body', hbody4, hmid4⟩ := peel_head hmid3.symm hne3
            have hbody : body = 0xF0 +: b1 +: b2 +: b3 +: body' := by
              rw [hbody1, hbody2, hbody3, hbody4]
            have hdrop : body.drop 4 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 4 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid4]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.four₀ h1 h1' h2 h2' h3 h3')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | four1 b0 b1 b2 b3 h0 h0' h1 h1' h2 h2' h3 h3' hc hrow hm =>
            subst hc
            have hne0 : b0 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h0 (by decide)
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            have hne3 : b3 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h3 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨t3, hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            obtain ⟨body', hbody4, hmid4⟩ := peel_head hmid3.symm hne3
            have hbody : body = b0 +: b1 +: b2 +: b3 +: body' := by
              rw [hbody1, hbody2, hbody3, hbody4]
            have hdrop : body.drop 4 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 4 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid4]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | four2 b1 b2 b3 h1 h1' h2 h2' h3 h3' hc hrow hm =>
            subst hc
            have hne0 : (0xF4 : UInt8) ≠ 0x22 := by decide
            have hne1 : b1 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h1 (by decide)
            have hne2 : b2 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h2 (by decide)
            have hne3 : b3 ≠ 0x22 := by
              intro hh; subst hh; exact absurd h3 (by decide)
            obtain ⟨t1, hbody1, hmid1⟩ := peel_head hrow hne0
            obtain ⟨t2, hbody2, hmid2⟩ := peel_head hmid1.symm hne1
            obtain ⟨t3, hbody3, hmid3⟩ := peel_head hmid2.symm hne2
            obtain ⟨body', hbody4, hmid4⟩ := peel_head hmid3.symm hne3
            have hbody : body = 0xF4 +: b1 +: b2 +: b3 +: body' := by
              rw [hbody1, hbody2, hbody3, hbody4]
            have hdrop : body.drop 4 = body' := by
              rw [hbody, ByteString.drop_succ_cons, ByteString.drop_succ_cons,
                ByteString.drop_succ_cons, ByteString.drop_succ_cons, ByteString.drop_zero]
            have hlen' : body'.length < n := by
              have : body.length = body'.length + 4 := by rw [hbody]; simp only [ByteString.length_cons]
              omega
            have hno5c' := ne_of_drop hdrop hno5c
            have hnoq' := ne_of_drop hdrop hnoq
            have htail' : StrChars .strict (body' ++ (0x22 +: rest)) cs' rest := by
              rw [← hmid4]; exact htail
            rw [hbody]
            exact Utf8Reads.cons (Utf8Char.four₂ h1 h1' h2 h2' h3 h3')
              (ih body'.length hlen' body' cs' rest rfl htail' hno5c' hnoq')
        | short e he hrow =>
            obtain ⟨body', hbody, -⟩ := peel_head hrow (by decide : (0x5C : UInt8) ≠ 0x22)
            have hcontra : body[0]? = some 0x5C := by
              rw [hbody]
              exact ByteString.getElem?_cons_zero 0x5C body'
            exact absurd hcontra (hno5c 0 (by rw [hbody, ByteString.length_cons]; omega))
        | escU h0 h1 h2 h3 hx hs hm hrow =>
            obtain ⟨body', hbody, -⟩ := peel_head hrow (by decide : (0x5C : UInt8) ≠ 0x22)
            have hcontra : body[0]? = some 0x5C := by
              rw [hbody]
              exact ByteString.getElem?_cons_zero 0x5C body'
            exact absurd hcontra (hno5c 0 (by rw [hbody, ByteString.length_cons]; omega))
        | escPair h0 h1 h2 h3 l0 l1 l2 l3 hhi hlo hh hl hc hm hrow =>
            obtain ⟨body', hbody, -⟩ := peel_head hrow (by decide : (0x5C : UInt8) ≠ 0x22)
            have hcontra : body[0]? = some 0x5C := by
              rw [hbody]
              exact ByteString.getElem?_cons_zero 0x5C body'
            exact absurd hcontra (hno5c 0 (by rw [hbody, ByteString.length_cons]; omega))
        | escLone h0 h1 h2 h3 hm hx hs hrow =>
            exact absurd hm (by decide)

/-- A successful string scan is the grammar's string at the opening quote. -/
theorem stringAt_sound (bs : Bytes) : StringSound bs := by
  intro q p hq hrun
  unfold stringAt at hrun
  split at hrun
  · cases hrun
  · rename_i close hfind
    dsimp only at hrun
    have hqclose : bs[close]? = some 0x22 := findClose_get_quote hfind
    have hclen : close < bs.length := findCloseFrom_close_lt hfind
    have hge : q + 1 ≤ close :=
      findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close hfind
    by_cases hsp : hasSpecial bs (q + 1) close
    · rw [if_pos hsp] at hrun
      cases hdec : decodeEscaped bs q (q + 1) close with
      | done cs =>
          simp only [hdec] at hrun
          cases hrun
          refine ⟨cs, rfl, ?_⟩
          have hspec := (decodeEscaped_spec_holds bs q (q + 1) close cs rfl hfind).1 hdec
          obtain ⟨hle, -, hstr⟩ := hspec
          have hsplit := drop_eq_slice_quote (bs := bs) (i := q + 1) (close := close) hle hqclose
          refine ⟨hq, bs.drop (close + 1), ?_, rfl⟩
          rw [hsplit]
          exact hstr (bs.drop (close + 1))
      | bad r => simp [hdec] at hrun
      | depth o => simp [hdec] at hrun
      | exhausted => simp [hdec] at hrun
    · have hspf : hasSpecial bs (q + 1) close = false := by
        rw [Bool.eq_false_iff]
        exact hsp
      rw [if_neg hsp] at hrun
      cases hdec : decodeBody bs (q + 1) close with
      | none => simp [hdec] at hrun
      | some cs =>
          simp only [hdec] at hrun
          cases hbn : bodyNonchar bs (q + 1) close with
          | some k => simp [hbn] at hrun
          | none =>
              simp only [hbn] at hrun
              cases hrun
              refine ⟨cs, rfl, ?_⟩
              have hreads : Utf8Reads ((bs.drop (q + 1)).take (close - (q + 1))) cs :=
                (decodeBody_spec_fixed bs (q + 1) close cs (by omega)).1 hdec
              have hnc : ∀ c ∈ cs, IsNoncharacter c = false :=
                (bodyNonchar_spec_holds bs (q + 1) close cs 0 hdec).1.1 hbn
              have hbyte : ∀ (j : Nat) (b : UInt8), q + 1 ≤ j → j < close →
                  bs[j]? = some b → b ≠ 0x5C ∧ ¬ b < 0x20 :=
                fun j b hj1 hj2 hb => hasSpecial_false_byte hspf hj1 hj2 hb
              have hnoq : ∀ j, q + 1 ≤ j → j < close → bs[j]? ≠ some 0x22 :=
                fun j hj1 hj2 => no_quote_of_findClose hq hfind hspf hj1 hj2
              have hstr := strChars_of_utf8Reads
                ((bs.drop (q + 1)).take (close - (q + 1))).length
                ((bs.drop (q + 1)).take (close - (q + 1))) cs rfl hreads
                bs (q + 1) close rfl (by omega) hclen hbyte hnoq hnc (bs.drop (close + 1))
              have hsplit := drop_eq_slice_quote (bs := bs) (i := q + 1) (close := close) hge hqclose
              refine ⟨hq, bs.drop (close + 1), ?_, rfl⟩
              rw [hsplit]
              exact hstr

/-- The scan at a known closing quote is the decoded branch of its definition. -/
private theorem stringAt_some_eq {bs : Bytes} {q close : Nat}
    (hfind : findClose bs q = some close) :
    stringAt bs q =
      (if hasSpecial bs (q + 1) close then
        (match decodeEscaped bs q (q + 1) close with
         | .done cs => .done ⟨.string cs, close + 1, by
             have hge : q + 1 ≤ close :=
               findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                 simpa [findClose] using hfind)
             omega⟩
         | .bad r => .bad r
         | .depth o => .depth o
         | .exhausted => .exhausted)
       else
        (match decodeBody bs (q + 1) close with
         | none => .bad ⟨.badUtf8, bs.length⟩
         | some cs =>
             match bodyNonchar bs (q + 1) close with
             | some k => .bad ⟨.noncharacter, k⟩
             | none => .done ⟨.string cs, close + 1, by
                 have hge : q + 1 ≤ close :=
                   findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                     simpa [findClose] using hfind)
                 omega⟩)) := by
  unfold stringAt
  split
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone
  · rename_i close' hclose'
    rw [hfind] at hclose'
    have hc : close' = close := (Option.some.inj hclose').symm
    subst hc
    rfl

/-- A grammar string is the scan's result at the same opening quote and end. -/
theorem stringAt_complete (bs : Bytes) : StringComplete bs := by
  intro q cs j hsat hj
  obtain ⟨hq, rest, hchars, hdrop⟩ := hsat
  have hfc := findClose_spec hq hchars
  let close := bs.length - rest.length - 1
  have hfind : findClose bs q = some close := hfc.1
  have hqclose : bs[close]? = some 0x22 := findClose_get_quote hfind
  have hclen : close < bs.length := findCloseFrom_close_lt hfind
  have hge : q + 1 ≤ close :=
    findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close hfind
  have htaildrop : bs.drop close = 0x22 +: rest := hfc.2
  have hdrop2 : bs.drop (close + 1) = bs.drop j := by
    have h1 : (bs.drop close).drop 1 = (0x22 +: bs.drop j).drop 1 := by
      rw [htaildrop, hdrop]
    rw [ByteString.drop_drop, ByteString.drop_succ_cons, ByteString.drop_zero] at h1
    exact h1
  have hj_eq : j = close + 1 := by
    have hl := congrArg ByteString.length hdrop2
    rw [ByteString.length_drop, ByteString.length_drop] at hl
    omega
  subst hj_eq
  have hchars2 : StrChars .strict (bs.drop (q + 1)) cs (bs.drop (close + 1)) := by
    rw [hdrop]
    exact hchars
  have hsplit := drop_eq_slice_quote (bs := bs) (i := q + 1) (close := close) hge hqclose
  have hchars' : StrChars .strict
      (((bs.drop (q + 1)).take (close - (q + 1))) ++ (0x22 +: bs.drop (close + 1)))
      cs (bs.drop (close + 1)) := by
    rw [← hsplit]
    exact hchars2
  refine ⟨⟨.string cs, close + 1, by omega⟩, ?_, rfl, rfl⟩
  rw [stringAt_some_eq hfind]
  by_cases hsp : hasSpecial bs (q + 1) close
  · rw [if_pos hsp]
    have hstr : ∀ rest' : Bytes,
        StrChars .strict (((bs.drop (q + 1)).take (close - (q + 1))) ++ (0x22 +: rest'))
          cs rest' := by
      intro rest'
      obtain ⟨body, hbody, hall⟩ := strChars_decomp hchars2
      have hmin : min (close - (q + 1)) (bs.drop (q + 1)).length = close - (q + 1) :=
        Nat.min_eq_left (by rw [ByteString.length_drop]; omega)
      have hX1 : bs.length - (q + 1) =
          body.length + ((bs.drop (close + 1)).length + 1) := by
        have := congrArg ByteString.length hbody
        rw [ByteString.length_append, ByteString.length_cons, ByteString.length_drop] at this
        exact this
      have hX2 : bs.length - (q + 1) =
          (close - (q + 1)) + ((bs.drop (close + 1)).length + 1) := by
        have := congrArg ByteString.length hsplit
        rw [ByteString.length_append, ByteString.length_cons, ByteString.length_drop,
          ByteString.length_take, hmin] at this
        exact this
      have hlenbody : close - (q + 1) = body.length := by
        have hs : body.length + ((bs.drop (close + 1)).length + 1) =
            (close - (q + 1)) + ((bs.drop (close + 1)).length + 1) := by
          rw [← hX1, hX2]
        exact (Nat.add_right_cancel hs).symm
      have htake : (bs.drop (q + 1)).take (close - (q + 1)) = body := by
        rw [hbody, hlenbody, take_left]
      rw [htake]
      exact hall rest'
    have hdec : decodeEscaped bs q (q + 1) close = .done cs :=
      (decodeEscaped_spec_holds bs q (q + 1) close cs rfl hfind).2 ⟨hge, hclen, hstr⟩
    simp only [hdec]
  · have hspf : hasSpecial bs (q + 1) close = false := by
      rw [Bool.eq_false_iff]
      exact hsp
    rw [if_neg hsp]
    have h5c : ∀ j', j' < ((bs.drop (q + 1)).take (close - (q + 1))).length →
        ((bs.drop (q + 1)).take (close - (q + 1)))[j']? ≠ some 0x5C := by
      intro j' hj' hb
      have hget : bs[(q + 1) + j']? = some 0x5C := by
        have h1 : ((bs.drop (q + 1)).take (close - (q + 1)))[j']? = some 0x5C := hb
        rw [ByteString.getElem?_take] at h1
        rw [if_pos (by
          have hlen : ((bs.drop (q + 1)).take (close - (q + 1))).length ≤
              close - (q + 1) := by
            rw [ByteString.length_take]
            exact Nat.min_le_left _ _
          omega)] at h1
        rw [ByteString.getElem?_drop] at h1
        exact h1
      have hj1 : q + 1 ≤ (q + 1) + j' := by omega
      have hj2 : (q + 1) + j' < close := by
        have hlen : ((bs.drop (q + 1)).take (close - (q + 1))).length ≤
            close - (q + 1) := by
          rw [ByteString.length_take]
          exact Nat.min_le_left _ _
        omega
      exact (hasSpecial_false_byte hspf hj1 hj2 hget).1 rfl
    have h22 : ∀ j', j' < ((bs.drop (q + 1)).take (close - (q + 1))).length →
        ((bs.drop (q + 1)).take (close - (q + 1)))[j']? ≠ some 0x22 := by
      intro j' hj' hb
      have hget : bs[(q + 1) + j']? = some 0x22 := by
        have h1 : ((bs.drop (q + 1)).take (close - (q + 1)))[j']? = some 0x22 := hb
        rw [ByteString.getElem?_take] at h1
        rw [if_pos (by
          have hlen : ((bs.drop (q + 1)).take (close - (q + 1))).length ≤
              close - (q + 1) := by
            rw [ByteString.length_take]
            exact Nat.min_le_left _ _
          omega)] at h1
        rw [ByteString.getElem?_drop] at h1
        exact h1
      have hjlt : (q + 1) + j' < close := by
        have hlen : ((bs.drop (q + 1)).take (close - (q + 1))).length ≤
            close - (q + 1) := by
          rw [ByteString.length_take]
          exact Nat.min_le_left _ _
        omega
      exact no_quote_of_findClose hq hfind hspf (by omega) hjlt hget
    have hreads : Utf8Reads ((bs.drop (q + 1)).take (close - (q + 1))) cs :=
      utf8Reads_of_strChars ((bs.drop (q + 1)).take (close - (q + 1))).length
        ((bs.drop (q + 1)).take (close - (q + 1))) cs (bs.drop (close + 1)) rfl
        hchars' h5c h22
    have hdec : decodeBody bs (q + 1) close = some cs :=
      (decodeBody_spec_fixed bs (q + 1) close cs (by omega)).2 hreads
    have hbn : bodyNonchar bs (q + 1) close = none :=
      strChars_bodyNonchar_none_aux (bs.drop (q + 1)).length (bs.drop (q + 1)) cs
        (bs.drop (close + 1)) rfl hchars2 bs (q + 1) close rfl rfl hge hclen hqclose
    simp only [hdec]
    simp only [hbn]

/-! ## The unbounded cursor is not the scan's cursor -/

example : (match stringAt (ByteString.literal [0x22, 0x61, 0x22]) 0 with
    | .done p => p.next
    | .bad _ => 0
    | .depth o => o
    | .exhausted => 0) = 3 := by
  decide +kernel

example : StringAt .strict (ByteString.literal [0x22, 0x61, 0x22]) 0 4 [0x61] := by
  refine ⟨rfl, ByteString.empty, ?_, ?_⟩
  · have hd : (ByteString.literal [0x22, 0x61, 0x22]).drop 1 =
        ByteString.literal [0x61, 0x22] := by decide
    rw [hd]
    exact StrChars.cons
      (StrChar.unescaped (b := 0x61 +: 0x22 +: ByteString.empty)
        (Utf8Char.one (by decide)) (by decide) (by decide) (by decide) (by decide))
      StrChars.nil
  · decide


/-- The string leaf's soundness contract. -/
theorem stringSound_holds (bs : Bytes) : StringSound bs := stringAt_sound bs

/-- The string leaf's completeness contract. -/
theorem stringComplete_holds (bs : Bytes) : StringComplete bs := stringAt_complete bs

/-! ## Witnesses for the string leaf -/

-- "abc": a plain body.
example : (match stringAt (ByteString.literal [0x22, 0x61, 0x62, 0x63, 0x22]) 0 with
    | .done p => p.next
    | .bad _ => 0
    | .depth o => o
    | .exhausted => 0) = 5 := by
  decide +kernel

-- "a\nb": a short escape.
example : (match stringAt (ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) 0 with
    | .done p => p.next
    | .bad _ => 0
    | .depth o => o
    | .exhausted => 0) = 6 := by
  decide +kernel

-- "\uD83D\uDE00": a surrogate pair.
example : (match stringAt
    (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
      0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22]) 0 with
    | .done p => p.next
    | .bad _ => 0
    | .depth o => o
    | .exhausted => 0) = 14 := by
  decide +kernel

-- "\uD800": an unpaired high surrogate is refused.
example : (match stringAt
    (ByteString.literal [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) 0 with
    | .done _ => RefusalReason.unexpectedByte
    | .bad r => r.reason
    | .depth _ => RefusalReason.unexpectedByte
    | .exhausted => RefusalReason.unexpectedByte) = .unpairedSurrogate := by
  decide +kernel

-- A raw noncharacter (U+FDD0) is refused.
example : (match stringAt
    (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 0 with
    | .done _ => RefusalReason.unexpectedByte
    | .bad r => r.reason
    | .depth _ => RefusalReason.unexpectedByte
    | .exhausted => RefusalReason.unexpectedByte) = .noncharacter := by
  decide +kernel

-- A stray continuation byte is refused as bad UTF-8.
example : (match stringAt (ByteString.literal [0x22, 0x80, 0x22]) 0 with
    | .done _ => RefusalReason.unexpectedByte
    | .bad r => r.reason
    | .depth _ => RefusalReason.unexpectedByte
    | .exhausted => RefusalReason.unexpectedByte) = .badUtf8 := by
  decide +kernel

-- An unterminated string is refused at the opening quote.
example : (match stringAt (ByteString.literal [0x22, 0x61]) 0 with
    | .done _ => RefusalReason.unexpectedByte
    | .bad r => r.reason
    | .depth _ => RefusalReason.unexpectedByte
    | .exhausted => RefusalReason.unexpectedByte) = .unexpectedEnd := by
  decide +kernel

#print axioms findClose_closed
#print axioms findClose_spec
#print axioms escapeAt_done_inv
#print axioms bodyNonchar_none_transfer
#print axioms decodeEscapedFrom_ge
#print axioms decodeEscaped_spec_holds
#print axioms stringAt_sound
#print axioms stringAt_complete

end Zjson.ParserProof.ModelFused
