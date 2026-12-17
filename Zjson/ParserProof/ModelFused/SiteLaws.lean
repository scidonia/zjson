/-
# Refusal-site laws of the fused parser

The four L1-20/L1-21 offset statements: a refusal names an index inside the
document, a depth verdict names an opening bracket inside it, an unterminated
string is reported at its opening quote, and the whole-document UTF-8 recheck
overrides only a verdict on non-UTF-8 input.

Every site is produced by the same value recursion, so the proof is one
induction on the shared path fuel carrying a single predicate: a step result's
successful cursor is inside the document, every refusal offset is inside it, an
`unexpectedEnd` refusal is reported at a quote, a `badUtf8` refusal at the
document's end, and a depth verdict at a `{` or `[` byte.  The leaves are
discharged separately: the literal scan stops at the first absent or mismatching
byte, the number scan at the lexeme's end, and the string scan at its closing
quote, an escape, or the document's end.

The same predicate carries each refusal reason's own site: the byte condition
the parser tested at the reported offset.  A literal refusal keeps the attempted
word, its matching prefix, and the byte that broke it (or the document's end);
a number refusal keeps the document's end, a byte that is not a digit, or the
digit that follows the lexeme's leading zero; an escape refusal the
backslash and the failed short escape or four-hex run; a control refusal the
byte below `0x20`; a noncharacter refusal the body window the policy scan
flagged, or the escaped code point; an unpaired-surrogate refusal the lone low
unit or the high unit with no valid low escape; and the colon, comma, and
unexpected-byte refusals the byte that failed their test.
-/
import Zjson.ParserProof.ModelFused.CoreContracts
import Zjson.ParserProof.ModelFused.Utf8Window
import LeanLLVM.JSON.Scan

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Lookup and whitespace arithmetic -/

/-- A lookup that found a byte is inside the document. -/
private theorem site_get_lt {bs : Bytes} {i : Nat} {b : UInt8} (h : bs[i]? = some b) :
    i < bs.length :=
  (ByteString.getElem?_eq_some_iff.mp h).1

/-- In-range form of `site_get_lt`. -/
private theorem site_get_le {bs : Bytes} {i : Nat} {b : UInt8} (h : bs[i]? = some b) :
    i ≤ bs.length :=
  Nat.le_of_lt (site_get_lt h)

/-- A lookup that found nothing is at or past the document's end. -/
private theorem site_none_ge {bs : Bytes} {i : Nat} (h : bs[i]? = none) :
    bs.length ≤ i :=
  ge_of_getElem?_eq_none h

/-- The whitespace skip of an in-range cursor stays inside the document. -/
private theorem site_skip_le {bs : Bytes} {i : Nat} (h : i ≤ bs.length) :
    skipFrom bs i ≤ bs.length :=
  skipFrom_le_length bs i h

/-! ## The site predicate -/

/-- The per-reason site each refusal reason owes at its offset.  Every reason
the value recursion can report other than `badUtf8`, `unexpectedEnd` and
`trailingData` has its own byte condition; the three document-level reasons are
covered by the offset facts the same predicate already carries. -/
private def SiteOK (bs : Bytes) (r : Refusal) : Prop :=
  match r.reason with
  | .expectedColon => bs[r.offset]? ≠ some 0x3A
  | .expectedComma => bs[r.offset]? ≠ some 0x2C
  | .badLiteral => BadLiteralSite bs r.offset
  | .badNumber => BadNumberSite bs r.offset
  | .badEscape => BadEscapeSite bs r.offset
  | .controlCharacter => ∃ b : UInt8, bs[r.offset]? = some b ∧ b < 0x20
  | .noncharacter => NoncharSite bs r.offset
  | .unpairedSurrogate => SurrogateSite bs r.offset
  | .unexpectedByte =>
      bs[r.offset]? = none ∨ ∃ b : UInt8, bs[r.offset]? = some b ∧ b ≠ 0x22
  | _ => True

/-- Every refusal a step result can return satisfies its reason's own site. -/
private def BadSiteOK (bs : Bytes) {α : Type} (s : Step α) : Prop :=
  ∀ r : Refusal, s = .bad r → SiteOK bs r

private theorem siteOK_unexpectedEnd (bs : Bytes) (off : Nat) :
    SiteOK bs ⟨.unexpectedEnd, off⟩ := by
  simp [SiteOK]

private theorem siteOK_badUtf8 (bs : Bytes) (off : Nat) :
    SiteOK bs ⟨.badUtf8, off⟩ := by
  simp [SiteOK]

private theorem siteOK_expectedColon {bs : Bytes} {off : Nat} (h : bs[off]? ≠ some 0x3A) :
    SiteOK bs ⟨.expectedColon, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_expectedComma {bs : Bytes} {off : Nat} (h : bs[off]? ≠ some 0x2C) :
    SiteOK bs ⟨.expectedComma, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_badNumber {bs : Bytes} {off : Nat} (h : BadNumberSite bs off) :
    SiteOK bs ⟨.badNumber, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_badEscape {bs : Bytes} {off : Nat} (h : BadEscapeSite bs off) :
    SiteOK bs ⟨.badEscape, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_nonchar {bs : Bytes} {off : Nat} (h : NoncharSite bs off) :
    SiteOK bs ⟨.noncharacter, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_surrogate {bs : Bytes} {off : Nat} (h : SurrogateSite bs off) :
    SiteOK bs ⟨.unpairedSurrogate, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_control {bs : Bytes} {off : Nat} {b : UInt8}
    (h : bs[off]? = some b) (hlt : b < 0x20) :
    SiteOK bs ⟨.controlCharacter, off⟩ := by
  simpa [SiteOK] using (show ∃ c : UInt8, bs[off]? = some c ∧ c < 0x20 from ⟨b, h, hlt⟩)

private theorem siteOK_unexpectedByte {bs : Bytes} {off : Nat}
    (h : bs[off]? = none ∨ ∃ b : UInt8, bs[off]? = some b ∧ b ≠ 0x22) :
    SiteOK bs ⟨.unexpectedByte, off⟩ := by
  simpa [SiteOK] using h

private theorem siteOK_colon {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .expectedColon) : bs[r.offset]? ≠ some 0x3A := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_comma {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .expectedComma) : bs[r.offset]? ≠ some 0x2C := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_literal {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .badLiteral) : BadLiteralSite bs r.offset := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_number {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .badNumber) : BadNumberSite bs r.offset := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_escape {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .badEscape) : BadEscapeSite bs r.offset := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_controlReason {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .controlCharacter) :
    ∃ b : UInt8, bs[r.offset]? = some b ∧ b < 0x20 := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_noncharReason {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .noncharacter) : NoncharSite bs r.offset := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_surrogateReason {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .unpairedSurrogate) : SurrogateSite bs r.offset := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem siteOK_unexpectedReason {bs : Bytes} {r : Refusal} (h : SiteOK bs r)
    (hr : r.reason = .unexpectedByte) :
    bs[r.offset]? = none ∨ ∃ b : UInt8, bs[r.offset]? = some b ∧ b ≠ 0x22 := by
  unfold SiteOK at h
  rw [hr] at h
  exact h

private theorem badSiteOK_done {bs : Bytes} {α : Type} {a : α} :
    BadSiteOK bs (α := α) (.done a) := by
  intro r hr
  cases hr

private theorem badSiteOK_bad {bs : Bytes} {α : Type} {r : Refusal}
    (h : SiteOK bs r) : BadSiteOK bs (α := α) (.bad r) := by
  intro r' hr
  cases hr
  exact h

private theorem badSiteOK_depth {bs : Bytes} {α : Type} {o : Nat} :
    BadSiteOK bs (α := α) (.depth o) := by
  intro r hr
  cases hr

private theorem badSiteOK_exhausted {bs : Bytes} {α : Type} :
    BadSiteOK bs (α := α) (.exhausted) := by
  intro r hr
  cases hr

/-- `Step.map` preserves a result's sites. -/
private theorem Step.map_badSiteOK {bs : Bytes} {α β : Type} {f : α → β}
    {s : Step α} (h : BadSiteOK bs s) : BadSiteOK bs (Step.map f s) := by
  intro r hr
  cases s with
  | done a => simp [Step.map] at hr
  | bad r' => exact h r (by simpa [Step.map] using hr)
  | depth o => simp [Step.map] at hr
  | exhausted => simp [Step.map] at hr

/-- The binding and site facts a step result owes.  They mention only the
`done`, `bad` and `depth` constructors, so one predicate covers the value
recursion, its two tails, and every leaf. -/
private structure StepSite (bs : Bytes) {α : Type} (nextOf : α → Nat) (s : Step α) : Prop where
  /-- A successful result's cursor is inside the document. -/
  done_le : ∀ a : α, s = .done a → nextOf a ≤ bs.length
  /-- Every refusal offset is inside the document. -/
  bad_le : ∀ r : Refusal, s = .bad r → r.offset ≤ bs.length
  /-- An unterminated-string refusal is reported at a quote. -/
  bad_end : ∀ r : Refusal, s = .bad r → r.reason = .unexpectedEnd →
    bs[r.offset]? = some 0x22
  /-- A `badUtf8` refusal is reported at the document's end. -/
  bad_utf8 : ∀ r : Refusal, s = .bad r → r.reason = .badUtf8 → r.offset = bs.length
  /-- Under strict UTF-8 the step reports no `badUtf8` refusal. -/
  bad_utf8_strict : ∀ r : Refusal, s = .bad r → strictUtf8 bs = true → r.reason ≠ .badUtf8
  /-- A parse refusal is never trailing data. -/
  bad_trail : ∀ r : Refusal, s = .bad r → r.reason ≠ .trailingData
  /-- Every refusal carries its reason's own site at its offset. -/
  bad_site : ∀ r : Refusal, s = .bad r → SiteOK bs r
  /-- A depth verdict is reported at an opening bracket inside the document. -/
  depth_site : ∀ o : Nat, s = .depth o →
    o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B)

private theorem stepSite_done {bs : Bytes} {α : Type} {nextOf : α → Nat} {a : α}
    (h : nextOf a ≤ bs.length) : StepSite bs nextOf (.done a) where
  done_le a' ha := by cases ha; exact h
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  bad_site _ hr := by cases hr
  depth_site _ ho := by cases ho

private theorem stepSite_bad {bs : Bytes} {α : Type} {nextOf : α → Nat} {r : Refusal}
    (hle : r.offset ≤ bs.length)
    (hend : r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22)
    (hutf : r.reason = .badUtf8 → r.offset = bs.length)
    (hstrict : strictUtf8 bs = true → r.reason ≠ .badUtf8)
    (htrail : r.reason ≠ .trailingData)
    (hsite : SiteOK bs r) :
    StepSite bs nextOf (.bad r) where
  done_le _ ha := by cases ha
  bad_le r' hr := by cases hr; exact hle
  bad_end r' hr := by cases hr; exact hend
  bad_utf8 r' hr := by cases hr; exact hutf
  bad_utf8_strict r' hr := by cases hr; exact hstrict
  bad_trail r' hr := by cases hr; exact htrail
  bad_site r' hr := by cases hr; exact hsite
  depth_site _ ho := by cases ho

private theorem stepSite_depth {bs : Bytes} {α : Type} {nextOf : α → Nat} {o : Nat}
    (hlt : o < bs.length) (hb : bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B) :
    StepSite bs nextOf (.depth o) where
  done_le _ ha := by cases ha
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  bad_site _ hr := by cases hr
  depth_site o' ho := by cases ho; exact ⟨hlt, hb⟩

private theorem stepSite_exhausted {bs : Bytes} {α : Type} {nextOf : α → Nat} :
    StepSite bs nextOf (.exhausted) where
  done_le _ ha := by cases ha
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  bad_site _ hr := by cases hr
  depth_site _ ho := by cases ho

/-- The three refusal facts a `bad` result owes, as one package. -/
private theorem StepSite.bad_pack {bs : Bytes} {α : Type} {nextOf : α → Nat}
    {s : Step α} (h : StepSite bs nextOf s) {r : Refusal} (hr : s = .bad r) :
    r.offset ≤ bs.length ∧
      (r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22) ∧
      (r.reason = .badUtf8 → r.offset = bs.length) :=
  ⟨h.bad_le r hr, h.bad_end r hr, h.bad_utf8 r hr⟩

/-- A leaf's refusal facts: offsets inside the document, `unexpectedEnd` at `q`,
and `badUtf8` at the document's end. -/
private def BadOK (bs : Bytes) (q : Nat) {α : Type} (s : Step α) : Prop :=
  (∀ r : Refusal, s = .bad r → r.offset ≤ bs.length) ∧
  (∀ r : Refusal, s = .bad r → r.reason = .unexpectedEnd → r.offset = q) ∧
  (∀ r : Refusal, s = .bad r → r.reason = .badUtf8 → r.offset = bs.length)

private theorem badOK_done {bs : Bytes} {q : Nat} {α : Type} {a : α} :
    BadOK (α := α) bs q (.done a) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

private theorem badOK_bad {bs : Bytes} {q : Nat} {α : Type} {r : Refusal}
    (h1 : r.offset ≤ bs.length) (h2 : r.reason = .unexpectedEnd → r.offset = q)
    (h3 : r.reason = .badUtf8 → r.offset = bs.length) : BadOK (α := α) bs q (.bad r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r' hr; cases hr; exact h1
  · intro r' hr; cases hr; exact h2
  · intro r' hr; cases hr; exact h3

private theorem badOK_depth {bs : Bytes} {q : Nat} {α : Type} {o : Nat} :
    BadOK (α := α) bs q (.depth o) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

private theorem badOK_exhausted {bs : Bytes} {q : Nat} {α : Type} :
    BadOK (α := α) bs q (.exhausted) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

/-- The three fields of a `bad` result, as one package. -/
private theorem BadOK.bad_pack {bs : Bytes} {q : Nat} {α : Type} {s : Step α}
    (h : BadOK bs q s) {r : Refusal} (hr : s = .bad r) :
    r.offset ≤ bs.length ∧
      (r.reason = .unexpectedEnd → r.offset = q) ∧
      (r.reason = .badUtf8 → r.offset = bs.length) :=
  ⟨h.1 r hr, h.2.1 r hr, h.2.2 r hr⟩

/-- `Step.map` preserves a leaf's refusal facts. -/
private theorem Step.map_badOK {bs : Bytes} {q : Nat} {α β : Type} {f : α → β}
    {s : Step α} (h : BadOK bs q s) : BadOK bs q (Step.map f s) := by
  cases s with
  | done a => exact badOK_done
  | bad r => exact badOK_bad (h.1 r rfl) (h.2.1 r rfl) (h.2.2 r rfl)
  | depth o => exact badOK_depth
  | exhausted => exact badOK_exhausted

/-- `Step.map` preserves the absence of a depth verdict. -/
private theorem Step.map_ne_depth {α β : Type} (f : α → β) {s : Step α} {o : Nat}
    (h : s ≠ .depth o) : Step.map f s ≠ .depth o := by
  intro hh
  cases s with
  | done a => simp [Step.map] at hh
  | bad r => simp [Step.map] at hh
  | depth o' => exact h (by simpa [Step.map] using hh)
  | exhausted => simp [Step.map] at hh

/-- `Step.map` preserves a refusal other than a given one. -/
private theorem Step.map_ne_bad {α β : Type} (f : α → β) {s : Step α} {r : Refusal}
    (h : s ≠ .bad r) : Step.map f s ≠ .bad r := by
  intro hh
  cases s with
  | done a => simp [Step.map] at hh
  | bad r' => exact h (by simpa [Step.map] using hh)
  | depth o' => simp [Step.map] at hh
  | exhausted => simp [Step.map] at hh

/-! ## The literal leaf -/

/-- The literal scan's failure index is the first absent or mismatching byte, so
it lies inside the document, and a scan that consumed the whole pattern ends at
or before the document's end. -/
private theorem literalCheck_bound (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8), start + e ≤ bs.length →
      (∀ off, literalCheck bs start e text = some off → off ≤ bs.length) ∧
      (literalCheck bs start e text = none → start + e + text.length ≤ bs.length) := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro hb
      refine ⟨?_, ?_⟩
      · intro off h
        unfold literalCheck at h
        cases h
      · intro _
        simpa using hb
  | cons b t ih =>
      intro hb
      refine ⟨?_, ?_⟩
      · intro off h
        unfold literalCheck at h
        split at h
        · rename_i _o c hsome
          split at h
          · exact (ih (e + 1) (by have := site_get_lt hsome; omega)).1 off h
          · injection h with hoff
            rw [← hoff]
            exact Nat.le_of_lt (site_get_lt hsome)
        · rename_i _o hnone
          injection h with hoff
          rw [← hoff]
          omega
      · intro hn
        unfold literalCheck at hn
        split at hn
        · rename_i _o c hsome
          split at hn
          · have hrec := (ih (e + 1) (by have := site_get_lt hsome; omega)).2 hn
            simp only [List.length_cons]
            omega
          · cases hn
        · cases hn

/-- The literal scan's failure index, with the prefix it matched and the byte
that broke it. -/
private theorem literalCheck_some_getElem? (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8) (off : Nat),
      literalCheck bs start e text = some off →
      ∃ k : Nat, off = start + e + k ∧ k < text.length ∧
        (∀ j : Nat, j < k → bs[start + e + j]? = some (text.getD j 0)) ∧
        (bs[off]? = none ∨
          ∃ b : UInt8, bs[off]? = some b ∧ b ≠ text.getD k 0) := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro off h
      simp [literalCheck] at h
  | cons x t ih =>
      intro off h
      simp only [literalCheck] at h
      split at h
      · rename_i opt c hc
        by_cases hcx : c = x
        · rw [ite_eq_left hcx] at h
          obtain ⟨k, hoff, hk, hpre, hlast⟩ := ih (e + 1) off h
          subst hcx
          refine ⟨k + 1, by omega, by simpa using hk, ?_, ?_⟩
          · intro j hj
            cases j with
            | zero =>
                simpa using hc
            | succ j =>
                simp only [List.getD_cons_succ]
                rw [show start + e + (j + 1) = start + (e + 1) + j by omega]
                exact hpre j (by omega)
          · simpa only [List.getD_cons_succ] using hlast
        · rw [ite_eq_right hcx] at h
          injection h with hoff
          refine ⟨0, ?_, by simp, ?_, ?_⟩
          · rw [hoff]; omega
          · intro j hj; simp at hj
          · right
            refine ⟨c, ?_, ?_⟩
            · rw [← hoff]
              exact hc
            · simpa using hcx
      · rename_i hnone
        injection h with hoff
        refine ⟨0, ?_, by simp, ?_, ?_⟩
        · rw [hoff]; omega
        · intro j hj; simp at hj
        · left
          rw [← hoff]
          exact hnone

/-- A literal scan that starts on a matching byte fails at least one byte later. -/
private theorem literalCheck_some_pos {bs : Bytes} {start : Nat} {text : List UInt8}
    {off : Nat} (h0 : bs[start]? = some (text.getD 0 0))
    (h : literalCheck bs start 0 text = some off) :
    ∃ k : Nat, 0 < k ∧ off = start + k ∧ k < text.length ∧
      (∀ j : Nat, j < k → bs[start + j]? = some (text.getD j 0)) ∧
      (bs[off]? = none ∨
        ∃ b : UInt8, bs[off]? = some b ∧ b ≠ text.getD k 0) := by
  obtain ⟨k, hoff, hklt, hpre, hlast⟩ :=
    literalCheck_some_getElem? bs start 0 text off h
  by_cases hk : k = 0
  · exfalso
    subst hk
    have hoff' : off = start := by omega
    rcases hlast with hnone | ⟨b, hb, hne⟩
    · rw [hoff', h0] at hnone
      cases hnone
    · rw [hoff', h0] at hb
      exact hne (Option.some.inj hb).symm
  · exact ⟨k, Nat.pos_of_ne_zero hk, by omega, hklt, hpre, hlast⟩

/-- A prefix index below the list's length reads the `getD` default-free value. -/
private theorem list_getElem?_getD {l : List UInt8} {j : Nat} (hj : j < l.length) :
    l[j]? = some (l.getD j 0) := by
  rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp

/-- A successful prefix test matches the pattern byte for byte. -/
private theorem literalCheck_none_match (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8), literalCheck bs start e text = none →
      ∀ (k : Nat) (b : UInt8), k < text.length → text[k]? = some b →
        bs[start + e + k]? = some b := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro _ k b hk _
      exact absurd hk (by simp)
  | cons x t ih =>
      intro h k b hk htext
      simp only [literalCheck] at h
      split at h
      · rename_i opt c heq
        by_cases hc : c = x
        · rw [ite_eq_left hc] at h
          cases k with
          | zero =>
              rw [List.getElem?_cons_zero] at htext
              have hbx : x = b := Option.some.inj htext
              simpa [Nat.add_zero, heq, hc, hbx]
          | succ k =>
              rw [List.getElem?_cons_succ] at htext
              have hk' : k < t.length := by simpa using hk
              have harith : start + e + (k + 1) = start + (e + 1) + k := by omega
              rw [harith]
              exact ih (e + 1) h k b hk' htext
        · rw [ite_eq_right hc] at h
          exact absurd h (by simp)
      · simp at h

/-- A literal word's result owes the site facts. -/
private theorem literalWord_site (bs : Bytes) (start : Nat) (text : List UInt8)
    (v : Value) (hne : text ≠ [])
    (hmem : text = [0x74, 0x72, 0x75, 0x65] ∨
      text = [0x66, 0x61, 0x6C, 0x73, 0x65] ∨
      text = [0x6E, 0x75, 0x6C, 0x6C])
    (hfirst : bs[start]? = some (text.getD 0 0))
    (hi : start ≤ bs.length) (s : Step (Parsed start))
    (h : literalWord bs start text v hne = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold literalWord at h
  cases hck : literalCheck bs start 0 text with
  | some off =>
      rw [hck] at h
      dsimp only at h
      rw [← h]
      obtain ⟨k, hkpos, hoff, hklt, hpre, hlast⟩ := literalCheck_some_pos hfirst hck
      refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) ?_
      · exact (literalCheck_bound bs start 0 text hi).1 off hck
      · refine ⟨start, text, k, hmem, ?_, hkpos, by omega, ?_, Or.inr ⟨hklt, hlast⟩⟩
        · dsimp only
          omega
        · intro j hj
          simpa using hpre j hj
  | none =>
      rw [hck] at h
      dsimp only at h
      cases hb : bs[start + text.length]? with
      | none =>
          rw [hb] at h
          dsimp only at h
          rw [← h]
          refine stepSite_done ?_
          have hbound := (literalCheck_bound bs start 0 text hi).2 hck
          have := site_none_ge hb
          omega
      | some c =>
          rw [hb] at h
          dsimp only at h
          by_cases hrun : isRunEnd c = true
          · rw [ite_eq_left hrun] at h
            rw [← h]
            exact stepSite_done ((literalCheck_bound bs start 0 text hi).2 hck)
          · rw [ite_eq_right hrun] at h
            rw [← h]
            have hbound := (literalCheck_bound bs start 0 text hi).2 hck
            refine stepSite_bad hbound (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he) ?_
            have hrunf : isRunEnd c = false := by
              cases hh : isRunEnd c <;> simp_all
            have hpos : 0 < text.length := by
              rcases hmem with h | h | h <;> simp [h]
            refine ⟨start, text, text.length, hmem, by simp, hpos, by omega, ?_,
              Or.inl ⟨rfl, c, hb, hrunf⟩⟩
            intro j hj
            simpa using
              literalCheck_none_match bs start 0 text hck j (text.getD j 0) hj
                (list_getElem?_getD hj)

/-- The literal dispatch owes the site facts.  The dispatch's fallback byte is
never a quote: a quote has its own branch. -/
private theorem literalAt_site (bs : Bytes) (start : Nat) (hi : start ≤ bs.length)
    (hq : bs[start]? ≠ some 0x22)
    (s : Step (Parsed start)) (h : literalAt bs start = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold literalAt at h
  split at h
  · exact literalWord_site bs start [0x74, 0x72, 0x75, 0x65] (.bool true) (by simp)
      (Or.inl rfl) (by assumption) hi s h
  · exact literalWord_site bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) (by simp)
      (Or.inr (Or.inl rfl)) (by assumption) hi s h
  · exact literalWord_site bs start [0x6E, 0x75, 0x6C, 0x6C] .null (by simp)
      (Or.inr (Or.inr rfl)) (by assumption) hi s h
  · rw [← h]
    refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
      (fun _ he => by cases he) (fun he => by cases he) ?_
    cases hb : bs[start]? with
    | none => exact siteOK_unexpectedByte (Or.inl hb)
    | some b =>
        exact siteOK_unexpectedByte (Or.inr ⟨b, hb, fun hb22 => hq (by rw [hb, hb22])⟩)

/-- The literal word never returns a depth verdict. -/
private theorem literalWord_ne_depth (bs : Bytes) (start : Nat) (text : List UInt8)
    (v : Value) (hne : text ≠ []) (o : Nat) :
    literalWord bs start text v hne ≠ .depth o := by
  intro h
  unfold literalWord at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h

/-- The literal dispatch never returns a depth verdict. -/
private theorem literalAt_ne_depth (bs : Bytes) (start : Nat) (o : Nat) :
    literalAt bs start ≠ .depth o := by
  intro h
  unfold literalAt at h
  split at h
  · exact literalWord_ne_depth bs start [0x74, 0x72, 0x75, 0x65] (.bool true) (by simp) o h
  · exact literalWord_ne_depth bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) (by simp) o h
  · exact literalWord_ne_depth bs start [0x6E, 0x75, 0x6C, 0x6C] .null (by simp) o h
  · cases h

/-! ## The number leaf -/

/-- A run of digits is no longer than the list carrying it. -/
private theorem digitRunLen_le : ∀ l : List UInt8, digitRunLen l ≤ l.length
  | [] => by simp [digitRunLen]
  | b :: t => by
      unfold digitRunLen
      split
      · have := digitRunLen_le t
        simp only [List.length_cons]
        omega
      · simp

/-- The digit run after `k` fits the document. -/
private theorem site_digitRun_le (bs : Bytes) {k : Nat} (hk : k ≤ bs.length) :
    k + digitRunLen ((bs.drop k).toList) ≤ bs.length := by
  have h1 := digitRunLen_le ((bs.drop k).toList)
  have h2 : ((bs.drop k).toList).length = bs.length - k := by
    rw [ByteString.toList_length]
    exact ByteString.length_drop bs k
  omega

/-- A digit at a position starts a nonempty digit run. -/
private theorem site_digitRun_pos {bs : Bytes} {j0 : Nat} {c0 : UInt8}
    (hs : bs[j0]? = some c0) (hd : isDigit c0 = true) :
    0 < digitRunLen ((bs.drop j0).toList) := by
  have hdrop : bs.drop j0 = c0 +: bs.drop (j0 + 1) :=
    ByteString.drop_eq_getElem_cons hs
  have hlist : (bs.drop j0).toList = c0 :: (bs.drop (j0 + 1)).toList := by
    rw [hdrop, ByteString.toList_cons]
  rw [hlist]
  simp [digitRunLen, hd]

/-- The digit test holds for a byte between `0x31` and `0x39`. -/
private theorem site_isDigit_of_bounds {c : UInt8} (h1 : (0x31 : UInt8) ≤ c)
    (h2 : c ≤ 0x39) : isDigit c = true := by
  have h30 : (0x30 : UInt8) ≤ c := by
    have h49 : 49 ≤ c.toNat :=
      (UInt8.ofNat_le_iff (n := c) (m := 49) (by decide)).mp h1
    have h48 : 48 ≤ c.toNat := by omega
    exact (UInt8.ofNat_le_iff (n := c) (m := 48) (by decide)).mpr h48
  simp [isDigit, h30, h2]

/-- The digit test fails for a byte outside the decimal range. -/
private theorem site_isDigit_false {c : UInt8} (h : ¬ ((0x30 : UInt8) ≤ c ∧ c ≤ 0x39)) :
    isDigit c = false := by
  cases hd : isDigit c with
  | false => rfl
  | true =>
      exfalso
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact h hd

/-- The byte after a maximal digit run is not a digit. -/
private theorem digitRunLen_not_digit :
    ∀ (l : List UInt8) (b : UInt8), l[digitRunLen l]? = some b → isDigit b = false := by
  intro l
  induction l with
  | nil =>
      intro b h
      simp [digitRunLen] at h
  | cons x t ih =>
      intro b h
      unfold digitRunLen at h
      split at h
      · rename_i hx
        rw [List.getElem?_cons_succ] at h
        exact ih b h
      · rename_i hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        rw [← h]
        cases hh : isDigit x <;> simp_all

/-- The list view of a dropped document at an offset is the document at the summed
offset. -/
private theorem drop_toList_getElem? {bs : Bytes} {k j : Nat} {b : UInt8} :
    (bs.drop k).toList[j]? = some b ↔ bs[k + j]? = some b := by
  rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop]

/-- The position after a maximal digit run satisfies the number site. -/
private theorem numberRunEnd_site (bs : Bytes) (k : Nat) :
    BadNumberSite bs (k + digitRunLen (bs.drop k).toList) := by
  cases hend : bs[k + digitRunLen (bs.drop k).toList]? with
  | none => exact Or.inl hend
  | some c =>
      refine Or.inr (Or.inl ⟨c, hend, ?_⟩)
      have hlist : (bs.drop k).toList[digitRunLen ((bs.drop k).toList)]? = some c := by
        rw [drop_toList_getElem?]
        simpa using hend
      exact digitRunLen_not_digit _ c hlist

/-- The position just after a lexeme's leading zero satisfies the number site. -/
private theorem numberZero_end_site (bs : Bytes) (j0 : Nat) (h0 : bs[j0]? = some 0x30) :
    BadNumberSite bs (j0 + 1) := by
  cases hb : bs[j0 + 1]? with
  | none => exact Or.inl hb
  | some b =>
      by_cases hd : isDigit b = true
      · refine Or.inr (Or.inr ⟨b, hb, hd, by omega, ?_⟩)
        rw [show j0 + 1 - 1 = j0 by omega]
        exact h0
      · refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
        cases hh : isDigit b <;> simp_all

/-- A finished number lexeme owes the site facts. -/
private theorem numberDone_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (hb : BadNumberSite bs j) (s : Step (Parsed start))
    (h : numberDone bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberDone at h
  split at h
  · rename_i _o b hbj
    split at h
    · rw [← h]
      exact stepSite_done hj
    · rw [← h]
      exact stepSite_bad hj (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) hb
  · rename_i _o hnone
    rw [← h]
    refine stepSite_done ?_
    have := site_none_ge hnone
    omega

/-- The exponent tail owes the site facts. -/
private theorem numberFinishExp_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (hb : BadNumberSite bs j) (s : Step (Parsed start))
    (h : numberFinishExp bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberFinishExp at h
  split at h
  · rename_i _o e hsome
    have hjlt : j < bs.length := site_get_lt hsome
    split at h
    · -- an exponent follows
      dsimp only at h
      by_cases hsign : (bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D)
      · simp only [ite_eq_left hsign] at h
        have hj1 : j + 1 < bs.length := by
          rcases hsign with hplus | hminus
          · exact site_get_lt hplus
          · exact site_get_lt hminus
        split at h
        · rename_i _o b hbj
          split at h
          · exact numberDone_site bs start (j + 1 + 1 + digitRunLen ((bs.drop (j + 1 + 1)).toList))
              (by omega) (site_digitRun_le bs (by omega))
              (numberRunEnd_site bs (j + 1 + 1)) s h
          · rw [← h]
            refine stepSite_bad (show j + 1 + 1 ≤ bs.length from by omega)
              (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he) ?_
            have hdigf : isDigit b = false := by
              cases hh : isDigit b <;> simp_all
            exact Or.inr (Or.inl ⟨b, hbj, hdigf⟩)
        · rename_i _o hnone
          rw [← h]
          refine stepSite_bad (show j + 1 + 1 ≤ bs.length from by
              have := site_none_ge hnone; omega)
            (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he) ?_
          exact Or.inl hnone
      · simp only [ite_eq_right hsign] at h
        split at h
        · rename_i _o b hbj
          split at h
          · exact numberDone_site bs start (j + 1 + digitRunLen ((bs.drop (j + 1)).toList))
              (by omega) (site_digitRun_le bs (by omega))
              (numberRunEnd_site bs (j + 1)) s h
          · rw [← h]
            refine stepSite_bad (show j + 1 ≤ bs.length from by omega)
              (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he) ?_
            have hdigf : isDigit b = false := by
              cases hh : isDigit b <;> simp_all
            exact Or.inr (Or.inl ⟨b, hbj, hdigf⟩)
        · rename_i _o hnone
          rw [← h]
          refine stepSite_bad (show j + 1 ≤ bs.length from by
              have := site_none_ge hnone; omega)
            (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he) ?_
          exact Or.inl hnone
    · exact numberDone_site bs start j hp hj hb s h
  · rename_i _o hnone
    exact numberDone_site bs start j hp hj hb s h

/-- The fraction tail owes the site facts. -/
private theorem numberFinish_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (hb : BadNumberSite bs j) (s : Step (Parsed start))
    (h : numberFinish bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberFinish at h
  split at h
  · rename_i _o hdot
    have hjlt : j < bs.length := site_get_lt hdot
    dsimp only at h
    split at h
    · rename_i _o b hbj
      split at h
      · exact numberFinishExp_site bs start (j + 1 + digitRunLen ((bs.drop (j + 1)).toList))
          (by omega) (site_digitRun_le bs (by omega))
          (numberRunEnd_site bs (j + 1)) s h
      · rw [← h]
        refine stepSite_bad (show j + 1 ≤ bs.length from by omega)
          (fun he => by cases he) (fun he => by cases he)
          (fun _ he => by cases he) (fun he => by cases he) ?_
        have hdigf : isDigit b = false := by
          cases hh : isDigit b <;> simp_all
        exact Or.inr (Or.inl ⟨b, hbj, hdigf⟩)
    · rename_i _o hnone
      rw [← h]
      refine stepSite_bad (show j + 1 ≤ bs.length from by
          have := site_none_ge hnone; omega)
        (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) ?_
      exact Or.inl hnone
  · rename_i _o _hne
    exact numberFinishExp_site bs start j hp hj hb s h

/-- The first significant byte's dispatch owes the site facts. -/
private theorem numberFirst_site (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hs : bs[j0]? = some c0) (hj : start ≤ j0) (s : Step (Parsed start))
    (h : numberFirst bs start j0 c0 hs hj = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  have hj0lt : j0 < bs.length := site_get_lt hs
  unfold numberFirst at h
  split at h
  · rename_i h30
    exact numberFinish_site bs start (j0 + 1) (by omega) (by omega)
      (numberZero_end_site bs j0 (by simpa [h30] using hs)) s h
  · rename_i hnot30
    split at h
    · rename_i hdigit
      have hd : isDigit c0 = true := site_isDigit_of_bounds hdigit.1 hdigit.2
      have hpos : 0 < digitRunLen ((bs.drop j0).toList) := site_digitRun_pos hs hd
      exact numberFinish_site bs start (j0 + digitRunLen ((bs.drop j0).toList))
        (by omega) (site_digitRun_le bs (Nat.le_of_lt hj0lt))
        (numberRunEnd_site bs j0) s h
    · rename_i hnotdigit
      rw [← h]
      refine stepSite_bad (Nat.le_of_lt hj0lt) (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) ?_
      have hprem : ¬ ((0x30 : UInt8) ≤ c0 ∧ c0 ≤ 0x39) := by
        intro hb0
        obtain ⟨h30le, h39le⟩ := hb0
        by_cases hc : c0 = 0x30
        · exact hnot30 hc
        · apply hnotdigit
          constructor
          · rw [UInt8.le_iff_toNat_le] at h30le ⊢
            simp only [UInt8.toNat_ofNat] at h30le ⊢
            have hne : c0.toNat ≠ 48 := by
              intro h48
              exact hc (UInt8.toNat_inj.mp (by simpa using h48))
            omega
          · exact h39le
      exact siteOK_badNumber (Or.inr (Or.inl ⟨c0, hs, site_isDigit_false hprem⟩))

/-- The number dispatch owes the site facts. -/
private theorem numberAt_site (bs : Bytes) (start : Nat) (hi : start ≤ bs.length)
    (s : Step (Parsed start)) (h : numberAt bs start = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberAt at h
  split at h
  · rename_i hneg
    have hlt : start < bs.length := site_get_lt hneg
    split at h
    · rename_i hnone
      rw [← h]
      refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) ?_
      · show start + 1 ≤ bs.length
        have := site_none_ge hnone
        omega
      · exact siteOK_badNumber (Or.inl hnone)
    · rename_i c0 hsome
      exact numberFirst_site bs start (start + 1) c0 hsome (by omega) s h
  · rename_i _hne
    split at h
    · rename_i hnone
      rw [← h]
      refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he) ?_
      exact siteOK_badNumber (Or.inl hnone)
    · rename_i c0 hsome
      exact numberFirst_site bs start start c0 hsome (Nat.le_refl _) s h

/-- A finished number lexeme never returns a depth verdict. -/
private theorem numberDone_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberDone bs start j hp ≠ .depth o := by
  intro h
  unfold numberDone at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h

/-- The exponent tail never returns a depth verdict. -/
private theorem numberFinishExp_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberFinishExp bs start j hp ≠ .depth o := by
  intro h
  unfold numberFinishExp at h
  split at h
  · rename_i _o e hsome
    split at h
    · dsimp only at h
      by_cases hsign : (bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D)
      · simp only [ite_eq_left hsign] at h
        split at h
        · split at h
          · exact numberDone_ne_depth bs start _ _ o h
          · cases h
        · cases h
      · simp only [ite_eq_right hsign] at h
        split at h
        · split at h
          · exact numberDone_ne_depth bs start _ _ o h
          · cases h
        · cases h
    · exact numberDone_ne_depth bs start j _ o h
  · exact numberDone_ne_depth bs start j _ o h

/-- The fraction tail never returns a depth verdict. -/
private theorem numberFinish_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberFinish bs start j hp ≠ .depth o := by
  intro h
  unfold numberFinish at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · exact numberFinishExp_ne_depth bs start _ _ o h
      · cases h
    · cases h
  · exact numberFinishExp_ne_depth bs start j _ o h

/-- The first-byte dispatch never returns a depth verdict. -/
private theorem numberFirst_ne_depth (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hs : bs[j0]? = some c0) (hj : start ≤ j0) (o : Nat) :
    numberFirst bs start j0 c0 hs hj ≠ .depth o := by
  intro h
  unfold numberFirst at h
  split at h
  · exact numberFinish_ne_depth bs start _ _ o h
  · split at h
    · dsimp only at h
      exact numberFinish_ne_depth bs start _ _ o h
    · cases h

/-- The number dispatch never returns a depth verdict. -/
private theorem numberAt_ne_depth (bs : Bytes) (start : Nat) (o : Nat) :
    numberAt bs start ≠ .depth o := by
  intro h
  unfold numberAt at h
  split at h
  · split at h
    · cases h
    · exact numberFirst_ne_depth bs start _ _ _ _ o h
  · split at h
    · cases h
    · exact numberFirst_ne_depth bs start _ _ _ _ o h

/-! ## The string leaf -/

/-- A successful close scan ends inside the scanned list. -/
private theorem findCloseFrom_lt_list : ∀ (l : List UInt8) (k r : Nat),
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

/-- A successful close scan ends before the document's end, for a cursor inside
the document. -/
private theorem findClose_lt {bs : Bytes} {q close : Nat}
    (h : findClose bs q = some close) (hq : q + 1 ≤ bs.length) :
    close < bs.length := by
  have h' : findCloseFrom (bs.drop (q + 1)).toList (q + 1) = some close := by
    simpa [findClose] using h
  have hlt := findCloseFrom_lt_list (bs.drop (q + 1)).toList (q + 1) close h'
  have hlen : ((bs.drop (q + 1)).toList).length = bs.length - (q + 1) := by
    rw [ByteString.toList_length]
    exact ByteString.length_drop bs (q + 1)
  omega

/-- A body noncharacter's index is before the body's end. -/
private theorem bodyNonchar_lt (bs : Bytes) (lo to : Nat) (k : Nat)
    (h : bodyNonchar bs lo to = some k) : k < to := by
  unfold bodyNonchar at h
  dsimp only at h
  split at h
  · rename_i hnc
    injection h with hk
    rw [← hk]
    have hdef :
        Zjson.ParserProof.StringBytes.twBodyScan
            (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) =
          Zjson.ParserProof.StringBytes.twScanFrom
            (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0 := rfl
    rw [hdef] at hnc ⊢
    have hbnd := Zjson.ParserProof.StringBytes.twScanFrom_bounds
      (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0
      (by intro hf; cases hf)
    have hnclt := hbnd.1 hnc
    have hlen : (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat).length ≤ to - lo := by
      simp only [List.length_map, ByteString.toList_length]
      show ((bs.drop lo).take (to - lo)).length ≤ to - lo
      rw [ByteString.length_take]
      exact Nat.min_le_left _ _
    omega
  · cases h

/-- A body noncharacter's index is at or after the body's start. -/
private theorem bodyNonchar_ge (bs : Bytes) (lo to k : Nat)
    (h : bodyNonchar bs lo to = some k) : lo ≤ k := by
  unfold bodyNonchar at h
  dsimp only at h
  split at h
  · rename_i hnc
    injection h with hk
    rw [← hk]
    omega
  · cases h

/-- Four hex digits owe the refusal facts. -/
private theorem hex4At_bad (bs : Bytes) (q qpos : Nat) (hq : q ≤ bs.length)
    (hqp : qpos ≤ bs.length) :
    ∀ (k cp idx : Nat) (s : Step (Nat × Nat)),
      hex4At bs q qpos k cp idx = s → BadOK bs q s := by
  intro k
  induction k with
  | zero =>
      intro cp idx s h
      unfold hex4At at h
      rw [← h]
      exact badOK_done
  | succ k ih =>
      intro cp idx s h
      unfold hex4At at h
      split at h
      · rename_i _o b hb
        split at h
        · exact ih _ _ s h
        · rw [← h]
          refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
      · rw [← h]
        refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)

/-- Low-surrogate hex digits owe the refusal facts. -/
private theorem hex4LowAt_bad (bs : Bytes) (q qpos : Nat) (hq : q ≤ bs.length)
    (hqp : qpos ≤ bs.length) :
    ∀ (k lo idx : Nat) (s : Step (Nat × Nat)),
      hex4LowAt bs q qpos k lo idx = s → BadOK bs q s := by
  intro k
  induction k with
  | zero =>
      intro lo idx s h
      unfold hex4LowAt at h
      rw [← h]
      exact badOK_done
  | succ k ih =>
      intro lo idx s h
      unfold hex4LowAt at h
      split at h
      · rename_i _o b hb
        split at h
        · exact ih _ _ s h
        · rw [← h]
          refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
      · rw [← h]
        refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)

/-- A failed hex digit inside the four-digit window is the escape's site. -/
private theorem badEscapeSite_of_window {bs : Bytes} {qpos idx : Nat} {c : UInt8}
    (hbs : bs[qpos]? = some 0x5C) (hu : bs[qpos + 1]? = some 0x75)
    (hlo : qpos + 2 ≤ idx) (hhi : idx < qpos + 6)
    (hb : bs[idx]? = some c) (hv : hexDigit c = none) :
    BadEscapeSite bs qpos := by
  refine ⟨hbs, Or.inr ⟨hu, idx - (qpos + 2), c, by omega, ?_, ?_⟩⟩
  · rw [show qpos + 2 + (idx - (qpos + 2)) = idx by omega]
    exact hb
  · rw [← hexDigit_eq_HexVal]
    exact hv

/-- A failed four-hex run at the escape's call shape owes the escape site. -/
private theorem hex4At_bad_site (bs : Bytes) (q qpos : Nat)
    (hbs : bs[qpos]? = some 0x5C) (hu : bs[qpos + 1]? = some 0x75) :
    ∀ (k cp idx : Nat), k ≤ 4 → idx = qpos + 2 + (4 - k) →
      ∀ s : Step (Nat × Nat), hex4At bs q qpos k cp idx = s → BadSiteOK bs s := by
  intro k
  induction k with
  | zero =>
      intro cp idx _ _ s h
      unfold hex4At at h
      rw [← h]
      exact badSiteOK_done
  | succ k ih =>
      intro cp idx hk hidx s h
      rw [hex4At_step] at h
      cases hb : bs[idx]? with
      | none =>
          simp only [hb] at h
          intro r hr
          rw [← h] at hr
          cases hr
          exact siteOK_unexpectedEnd bs q
      | some b =>
          cases hv : hexDigit b with
          | none =>
              simp only [hb, hv] at h
              intro r hr
              rw [← h] at hr
              cases hr
              exact siteOK_badEscape
                (badEscapeSite_of_window hbs hu (by omega) (by omega) hb hv)
          | some v =>
              simp only [hb, hv] at h
              exact ih (cp * 16 + v) (idx + 1) (by omega) (by omega) s h

/-- The failed four-hex run owes the escape site. -/
private theorem hex4At_site (bs : Bytes) (q qpos : Nat)
    (hbs : bs[qpos]? = some 0x5C) (hu : bs[qpos + 1]? = some 0x75) :
    ∀ s : Step (Nat × Nat), hex4At bs q qpos 4 0 (qpos + 2) = s → BadSiteOK bs s :=
  fun s h => hex4At_bad_site bs q qpos hbs hu 4 0 (qpos + 2) (by omega) (by omega) s h

/-- A non-hex digit at the failing position leaves no valid low escape. -/
private theorem not_lowHex_of_fail {bs : Bytes} {qpos idx : Nat} {c : UInt8}
    (hb : bs[idx]? = some c) (hv : hexDigit c = none)
    (hlo : qpos + 8 ≤ idx) (hhi : idx < qpos + 12) :
    ¬ ∃ (l0 l1 l2 l3 : UInt8) (lo : Nat),
        bs[qpos + 8]? = some l0 ∧ bs[qpos + 9]? = some l1 ∧
        bs[qpos + 10]? = some l2 ∧ bs[qpos + 11]? = some l3 ∧
        Hex4 l0 l1 l2 l3 = some lo ∧ IsLowSurrogate lo := by
  intro hex
  obtain ⟨l0, l1, l2, l3, lo, hL0, hL1, hL2, hL3, hlx, _⟩ := hex
  obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ := hex4_vals hlx
  have hValj : HexVal c = none := by
    rw [← hexDigit_eq_HexVal]
    exact hv
  have hcase : idx = qpos + 8 ∨ idx = qpos + 8 + 1 ∨ idx = qpos + 8 + 2 ∨
      idx = qpos + 8 + 3 := by omega
  rcases hcase with h | h | h | h
  · rw [h] at hb
    have : c = l0 := Option.some.inj (hb.symm.trans hL0)
    rw [this, hw0] at hValj
    cases hValj
  · rw [h, show qpos + 8 + 1 = qpos + 9 by omega] at hb
    have : c = l1 := Option.some.inj (hb.symm.trans hL1)
    rw [this, hw1] at hValj
    cases hValj
  · rw [h, show qpos + 8 + 2 = qpos + 10 by omega] at hb
    have : c = l2 := Option.some.inj (hb.symm.trans hL2)
    rw [this, hw2] at hValj
    cases hValj
  · rw [h, show qpos + 8 + 3 = qpos + 11 by omega] at hb
    have : c = l3 := Option.some.inj (hb.symm.trans hL3)
    rw [this, hw3] at hValj
    cases hValj

/-- A failed low half owes the surrogate site, given the high half. -/
private theorem hex4LowAt_bad_site (bs : Bytes) (q qpos : Nat)
    (hbs : bs[qpos]? = some 0x5C) (hu : bs[qpos + 1]? = some 0x75)
    {h0 h1 h2 h3 : UInt8} {cp : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some cp) (hcp : IsHighSurrogate cp) :
    ∀ (k lo idx : Nat), k ≤ 4 → idx = qpos + 8 + (4 - k) →
      ∀ s : Step (Nat × Nat), hex4LowAt bs q qpos k lo idx = s → BadSiteOK bs s := by
  intro k
  induction k with
  | zero =>
      intro lo idx _ _ s h
      unfold hex4LowAt at h
      rw [← h]
      exact badSiteOK_done
  | succ k ih =>
      intro lo idx hk hidx s h
      rw [hex4LowAt_step] at h
      cases hb : bs[idx]? with
      | none =>
          simp only [hb] at h
          intro r hr
          rw [← h] at hr
          cases hr
          exact siteOK_unexpectedEnd bs q
      | some b =>
          cases hv : hexDigit b with
          | none =>
              simp only [hb, hv] at h
              intro r hr
              rw [← h] at hr
              cases hr
              have hs : SurrogateSite bs qpos :=
                ⟨hbs, hu, h0, h1, h2, h3, cp, hb0, hb1, hb2, hb3, hx,
                  Or.inr ⟨hcp, by
                    intro hex
                    obtain ⟨l0, l1, l2, l3, lo', _, _, hL0, hL1, hL2, hL3, hlx, hlow⟩ :=
                      hex
                    exact not_lowHex_of_fail (qpos := qpos) (idx := idx) hb hv
                      (by omega) (by omega)
                      ⟨l0, l1, l2, l3, lo', hL0, hL1, hL2, hL3, hlx, hlow⟩⟩⟩
              exact siteOK_surrogate hs
          | some v =>
              simp only [hb, hv] at h
              exact ih (lo * 16 + v) (idx + 1) (by omega) (by omega) s h

/-- The failed low half owes the surrogate site. -/
private theorem hex4LowAt_site (bs : Bytes) (q qpos : Nat)
    (hbs : bs[qpos]? = some 0x5C) (hu : bs[qpos + 1]? = some 0x75)
    {h0 h1 h2 h3 : UInt8} {cp : Nat}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = some cp) (hcp : IsHighSurrogate cp) :
    ∀ s : Step (Nat × Nat),
      hex4LowAt bs q qpos 4 0 (qpos + 8) = s → BadSiteOK bs s :=
  fun s h =>
    hex4LowAt_bad_site bs q qpos hbs hu hb0 hb1 hb2 hb3 hx hcp
      4 0 (qpos + 8) (by omega) (by omega) s h

/-- One escape owes the refusal facts and the reason's own site. -/
private theorem escapeAt_bad (bs : Bytes) (q qpos : Nat) (e : UInt8)
    (hq : q ≤ bs.length) (hqp : qpos ≤ bs.length)
    (hbs : bs[qpos]? = some 0x5C) (he : bs[qpos + 1]? = some e)
    (s : Step (Nat × Nat))
    (h : escapeAt bs q qpos e = s) : BadOK bs q s ∧ BadSiteOK bs s := by
  unfold escapeAt at h
  cases hv : EscVal e with
  | some c =>
      rw [hv] at h
      dsimp only at h
      rw [← h]
      exact ⟨badOK_done, badSiteOK_done⟩
  | none =>
      rw [hv] at h
      dsimp only at h
      by_cases he75 : e = 0x75
      · rw [ite_eq_left he75] at h
        cases hx : hex4At bs q qpos 4 0 (qpos + 2) with
        | done p =>
            obtain ⟨cp, next⟩ := p
            rw [hx] at h
            dsimp only at h
            obtain ⟨hnext, g0, g1, g2, g3, hg0, hg1, hg2, hg3, hx4⟩ :=
              hex4At_done_inv hx
            subst hnext
            by_cases hs1 : (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)
            · rw [ite_eq_left hs1] at h
              by_cases hs2 : 0xDC00 ≤ cp
              · rw [ite_eq_left hs2] at h
                rw [← h]
                refine ⟨badOK_bad hqp (fun he => by cases he) (fun he => by cases he), ?_⟩
                exact badSiteOK_bad
                  (siteOK_surrogate ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp,
                    hg0, hg1, hg2, hg3, hx4, Or.inl ⟨hs2, hs1.2⟩⟩)
              · rw [ite_eq_right hs2] at h
                have hcp : IsHighSurrogate cp := ⟨hs1.1, by omega⟩
                cases hb1 : bs[qpos + 6]? with
                | none =>
                    rw [hb1] at h
                    dsimp only at h
                    rw [← h]
                    exact ⟨badOK_bad hq (fun _ => rfl) (fun he => by cases he),
                      badSiteOK_bad (siteOK_unexpectedEnd bs q)⟩
                | some b1 =>
                    rw [hb1] at h
                    dsimp only at h
                    by_cases hb1c : b1 ≠ 0x5C
                    · rw [ite_eq_left hb1c] at h
                      rw [← h]
                      refine ⟨badOK_bad hqp (fun he => by cases he)
                        (fun he => by cases he), ?_⟩
                      refine badSiteOK_bad (siteOK_surrogate (off := qpos)
                        ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp, hg0, hg1, hg2, hg3, hx4,
                          Or.inr ⟨hcp, ?_⟩⟩)
                      intro hex
                      obtain ⟨l0, l1, l2, l3, lo, h6, _⟩ := hex
                      exact hb1c (Option.some.inj (hb1.symm.trans h6))
                    · rw [ite_eq_right hb1c] at h
                      have hb1q : bs[qpos + 6]? = some 0x5C := by
                        rw [hb1]
                        simpa using hb1c
                      cases hb2 : bs[qpos + 7]? with
                      | none =>
                          rw [hb2] at h
                          dsimp only at h
                          rw [← h]
                          exact ⟨badOK_bad hq (fun _ => rfl) (fun he => by cases he),
                            badSiteOK_bad (siteOK_unexpectedEnd bs q)⟩
                      | some b2 =>
                          rw [hb2] at h
                          dsimp only at h
                          by_cases hb2c : b2 ≠ 0x75
                          · rw [ite_eq_left hb2c] at h
                            rw [← h]
                            refine ⟨badOK_bad hqp (fun he => by cases he)
                              (fun he => by cases he), ?_⟩
                            refine badSiteOK_bad (siteOK_surrogate (off := qpos)
                              ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp, hg0, hg1, hg2, hg3,
                                hx4, Or.inr ⟨hcp, ?_⟩⟩)
                            intro hex
                            obtain ⟨l0, l1, l2, l3, lo, _, h7, _⟩ := hex
                            exact hb2c (Option.some.inj (hb2.symm.trans h7))
                          · rw [ite_eq_right hb2c] at h
                            have hb2q : bs[qpos + 7]? = some 0x75 := by
                              rw [hb2]
                              simpa using hb2c
                            cases hl : hex4LowAt bs q qpos 4 0 (qpos + 8) with
                            | done p2 =>
                                obtain ⟨lo, next2⟩ := p2
                                rw [hl] at h
                                dsimp only at h
                                obtain ⟨hnext2, l0, l1, l2, l3, hl0, hl1, hl2, hl3, hxlo⟩ :=
                                  hex4LowAt_done_inv hl
                                subst hnext2
                                by_cases hlow : (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
                                · rw [ite_eq_left hlow] at h
                                  by_cases hnc :
                                      IsNoncharacter
                                        (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                  · rw [ite_eq_left hnc] at h
                                    rw [← h]
                                    refine ⟨badOK_bad hqp (fun he => by cases he)
                                      (fun he => by cases he), ?_⟩
                                    exact badSiteOK_bad (siteOK_nonchar (Or.inr
                                      ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp, hg0, hg1, hg2,
                                        hg3, hx4, Or.inr ⟨hcp, l0, l1, l2, l3, lo, hb1q, hb2q,
                                          hl0, hl1, hl2, hl3, hxlo, hlow, hnc⟩⟩))
                                  · rw [ite_eq_right hnc] at h
                                    rw [← h]
                                    exact ⟨badOK_done, badSiteOK_done⟩
                                · rw [ite_eq_right hlow] at h
                                  rw [← h]
                                  refine ⟨badOK_bad hqp (fun he => by cases he)
                                    (fun he => by cases he), ?_⟩
                                  refine badSiteOK_bad (siteOK_surrogate (off := qpos)
                                    ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp, hg0, hg1, hg2,
                                      hg3, hx4, Or.inr ⟨hcp, ?_⟩⟩)
                                  intro hex
                                  obtain ⟨k0, k1, k2, k3, lo', _h6, _h7, hk0, hk1, hk2, hk3,
                                    hkx, hlow'⟩ := hex
                                  have e0 : k0 = l0 := Option.some.inj (hk0.symm.trans hl0)
                                  have e1 : k1 = l1 := Option.some.inj (hk1.symm.trans hl1)
                                  have e2 : k2 = l2 := Option.some.inj (hk2.symm.trans hl2)
                                  have e3 : k3 = l3 := Option.some.inj (hk3.symm.trans hl3)
                                  have hx' : Hex4 l0 l1 l2 l3 = some lo' := by
                                    simpa [e0, e1, e2, e3] using hkx
                                  have hloeq : lo' = lo := Option.some.inj (hx'.symm.trans hxlo)
                                  rw [hloeq] at hlow'
                                  exact hlow hlow'
                            | bad r =>
                                rw [hl] at h
                                dsimp only at h
                                rw [← h]
                                exact ⟨hex4LowAt_bad bs q qpos hq hqp 4 0 _ _ hl,
                                  hex4LowAt_site bs q qpos hbs (he75 ▸ he) hg0 hg1 hg2 hg3
                                    hx4 hcp (.bad r) hl⟩
                            | depth o =>
                                rw [hl] at h
                                dsimp only at h
                                rw [← h]
                                exact ⟨badOK_depth, badSiteOK_depth⟩
                            | exhausted =>
                                rw [hl] at h
                                dsimp only at h
                                rw [← h]
                                exact ⟨badOK_exhausted, badSiteOK_exhausted⟩
            · rw [ite_eq_right hs1] at h
              by_cases hnc : IsNoncharacter cp = true
              · rw [ite_eq_left hnc] at h
                rw [← h]
                refine ⟨badOK_bad hqp (fun he => by cases he) (fun he => by cases he), ?_⟩
                exact badSiteOK_bad (siteOK_nonchar (Or.inr
                  ⟨hbs, he75 ▸ he, g0, g1, g2, g3, cp, hg0, hg1, hg2, hg3, hx4,
                    Or.inl hnc⟩))
              · rw [ite_eq_right hnc] at h
                rw [← h]
                exact ⟨badOK_done, badSiteOK_done⟩
        | bad r =>
            rw [hx] at h
            dsimp only at h
            rw [← h]
            exact ⟨hex4At_bad bs q qpos hq hqp 4 0 (qpos + 2) (.bad r) hx,
              hex4At_site bs q qpos hbs (he75 ▸ he) (.bad r) hx⟩
        | depth o =>
            rw [hx] at h
            dsimp only at h
            rw [← h]
            exact ⟨badOK_depth, badSiteOK_depth⟩
        | exhausted =>
            rw [hx] at h
            dsimp only at h
            rw [← h]
            exact ⟨badOK_exhausted, badSiteOK_exhausted⟩
      · rw [ite_eq_right he75] at h
        rw [← h]
        refine ⟨badOK_bad hqp (fun he => by cases he) (fun he => by cases he), ?_⟩
        exact badSiteOK_bad (siteOK_badEscape ⟨hbs, Or.inl ⟨e, he, hv, he75⟩⟩)

/-- The escape decoder owes the refusal facts and the reason's own site. -/
private theorem decodeEscapedFrom_bad (bs : Bytes) (q close : Nat) (hq : q ≤ bs.length)
    (hc : close ≤ bs.length) :
    ∀ (i fuel : Nat) (s : Step (List Nat)),
      decodeEscapedFrom bs q close i fuel = s → BadOK bs q s ∧ BadSiteOK bs s := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro s h
      unfold decodeEscapedFrom at h
      by_cases hge : i ≥ close
      · rw [ite_eq_left hge] at h
        rw [← h]
        exact ⟨badOK_done, badSiteOK_done⟩
      · rw [ite_eq_right hge] at h
        rw [← h]
        exact ⟨badOK_bad hq (fun _ => rfl) (fun he => by cases he),
          badSiteOK_bad (siteOK_unexpectedEnd bs q)⟩
  | succ fuel ih =>
      intro s h
      unfold decodeEscapedFrom at h
      by_cases hge : i ≥ close
      · rw [ite_eq_left hge] at h
        rw [← h]
        exact ⟨badOK_done, badSiteOK_done⟩
      · rw [ite_eq_right hge] at h
        cases hbi : bs[i]? with
        | none =>
            rw [hbi] at h
            rw [← h]
            exact ⟨badOK_bad hq (fun _ => rfl) (fun he => by cases he),
              badSiteOK_bad (siteOK_unexpectedEnd bs q)⟩
        | some c =>
            rw [hbi] at h
            dsimp only at h
            by_cases hctl : c < 0x20
            · rw [ite_eq_left hctl] at h
              rw [← h]
              refine ⟨badOK_bad (site_get_le hbi) (fun he => by cases he)
                (fun he => by cases he), ?_⟩
              exact badSiteOK_bad (siteOK_control hbi hctl)
            · rw [ite_eq_right hctl] at h
              by_cases hbs : c = 0x5C
              · rw [ite_eq_left hbs] at h
                cases hbe : bs[i + 1]? with
                | none =>
                    rw [hbe] at h
                    rw [← h]
                    exact ⟨badOK_bad hq (fun _ => rfl) (fun he => by cases he),
                      badSiteOK_bad (siteOK_unexpectedEnd bs q)⟩
                | some e =>
                    rw [hbe] at h
                    dsimp only at h
                    cases hesc : escapeAt bs q i e with
                    | done p =>
                        obtain ⟨cp, next⟩ := p
                        rw [hesc] at h
                        rw [← h]
                        exact ⟨Step.map_badOK (ih next _ rfl).1,
                          Step.map_badSiteOK (ih next _ rfl).2⟩
                    | bad r =>
                        rw [hesc] at h
                        dsimp only at h
                        rw [← h]
                        obtain ⟨hb, hsj⟩ :=
                          escapeAt_bad bs q i e hq (site_get_le hbi) (hbs ▸ hbi) hbe
                            (.bad r) hesc
                        refine ⟨badOK_bad (hb.1 r rfl) (hb.2.1 r rfl) (hb.2.2 r rfl), ?_⟩
                        intro r' hr'
                        cases hr'
                        exact hsj r rfl
                    | depth o =>
                        rw [hesc] at h
                        rw [← h]
                        exact ⟨badOK_depth, badSiteOK_depth⟩
                    | exhausted =>
                        rw [hesc] at h
                        rw [← h]
                        exact ⟨badOK_exhausted, badSiteOK_exhausted⟩
              · rw [ite_eq_right hbs] at h
                by_cases hascii : c < 0x80
                · rw [ite_eq_left hascii] at h
                  rw [← h]
                  exact ⟨Step.map_badOK (ih (i + 1) _ rfl).1,
                    Step.map_badSiteOK (ih (i + 1) _ rfl).2⟩
                · rw [ite_eq_right hascii] at h
                  cases hutf : utf8Step bs i close with
                  | some p =>
                      obtain ⟨cp, k⟩ := p
                      rw [hutf] at h
                      rw [← h]
                      exact ⟨Step.map_badOK (ih (i + k) _ rfl).1,
                        Step.map_badSiteOK (ih (i + k) _ rfl).2⟩
                  | none =>
                      rw [hutf] at h
                      rw [← h]
                      exact ⟨badOK_bad (Nat.le_refl _) (fun he => by cases he)
                        (fun _ => rfl), badSiteOK_bad (siteOK_badUtf8 bs bs.length)⟩

/-- The escape decoder with the body policy owes the refusal facts and the
reason's own site. -/
private theorem decodeEscaped_bad (bs : Bytes) (q bodyStart close : Nat)
    (hq : q ≤ bs.length) (hc : close ≤ bs.length) (s : Step (List Nat))
    (h : decodeEscaped bs q bodyStart close = s) : BadOK bs q s ∧ BadSiteOK bs s := by
  unfold decodeEscaped at h
  cases hdf : decodeEscapedFrom bs q close bodyStart (close - bodyStart) with
  | done cs =>
      rw [hdf] at h
      dsimp only at h
      cases hbn : bodyNonchar bs bodyStart close with
      | some k =>
          rw [hbn] at h
          dsimp only at h
          rw [← h]
          refine ⟨badOK_bad ?_ (fun he => by cases he) (fun he => by cases he), ?_⟩
          · exact Nat.le_trans (Nat.le_of_lt (bodyNonchar_lt bs bodyStart close k hbn)) hc
          · exact badSiteOK_bad (siteOK_nonchar (Or.inl
              ⟨bodyStart, close, bodyNonchar_ge bs bodyStart close k hbn,
                bodyNonchar_lt bs bodyStart close k hbn, hc, hbn⟩))
      | none =>
          rw [hbn] at h
          dsimp only at h
          rw [← h]
          exact ⟨badOK_done, badSiteOK_done⟩
  | bad r =>
      rw [hdf] at h
      rw [← h]
      exact decodeEscapedFrom_bad bs q close hq hc bodyStart (close - bodyStart)
        (.bad r) hdf
  | depth o =>
      rw [hdf] at h
      rw [← h]
      exact ⟨badOK_depth, badSiteOK_depth⟩
  | exhausted =>
      rw [hdf] at h
      rw [← h]
      exact ⟨badOK_exhausted, badSiteOK_exhausted⟩

/-- The four hex digits never return a depth verdict. -/
private theorem hex4At_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k cp idx : Nat), hex4At bs q qpos k cp idx ≠ .depth o := by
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
        · cases h
      · cases h

/-- The low-surrogate hex digits never return a depth verdict. -/
private theorem hex4LowAt_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k lo idx : Nat), hex4LowAt bs q qpos k lo idx ≠ .depth o := by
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
        · cases h
      · cases h

/-- One escape never returns a depth verdict. -/
private theorem escapeAt_ne_depth (bs : Bytes) (q qpos : Nat) (e : UInt8) (o : Nat) :
    escapeAt bs q qpos e ≠ .depth o := by
  intro h
  unfold escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · cases h
                    · exact absurd (by assumption) (hex4LowAt_ne_depth bs q qpos _ 4 0 _)
                    · cases h
        · split at h
          · cases h
          · cases h
      · cases h
      · exact absurd (by assumption) (hex4At_ne_depth bs q qpos _ 4 0 (qpos + 2))
      · cases h
    · cases h

/-- The escape decoder never returns a depth verdict. -/
private theorem decodeEscapedFrom_ne_depth (bs : Bytes) (q close : Nat) (o : Nat) :
    ∀ (i fuel : Nat), decodeEscapedFrom bs q close i fuel ≠ .depth o := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact Step.map_ne_depth _ (ih _) h
                · cases h
                · exact absurd (by assumption) (escapeAt_ne_depth bs q i _ _)
                · cases h
            · split at h
              · exact Step.map_ne_depth _ (ih (i + 1)) h
              · split at h
                · exact Step.map_ne_depth _ (ih _) h
                · cases h

/-- The escape decoder with the body policy never returns a depth verdict. -/
private theorem decodeEscaped_ne_depth (bs : Bytes) (q bodyStart close : Nat) (o : Nat) :
    decodeEscaped bs q bodyStart close ≠ .depth o := by
  intro h
  unfold decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h
  · rename_i _st o' hd
    exact absurd hd (decodeEscapedFrom_ne_depth bs q close o' bodyStart (close - bodyStart))
  · cases h

/-- The four hex digits never report trailing data. -/
private theorem hex4At_ne_trailing (bs : Bytes) (q qpos o : Nat) :
    ∀ (k cp idx : Nat), hex4At bs q qpos k cp idx ≠ .bad ⟨.trailingData, o⟩ := by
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
        · cases h
      · cases h

/-- The low-surrogate hex digits never report trailing data. -/
private theorem hex4LowAt_ne_trailing (bs : Bytes) (q qpos o : Nat) :
    ∀ (k lo idx : Nat), hex4LowAt bs q qpos k lo idx ≠ .bad ⟨.trailingData, o⟩ := by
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
        · cases h
      · cases h

/-- One escape never reports trailing data. -/
private theorem escapeAt_ne_trailing (bs : Bytes) (q qpos : Nat) (e : UInt8) (o : Nat) :
    escapeAt bs q qpos e ≠ .bad ⟨.trailingData, o⟩ := by
  intro h
  unfold escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · rename_i hr
                      injection h with hr'
                      subst hr'
                      exact absurd hr (hex4LowAt_ne_trailing bs q qpos o 4 0 _)
                    · cases h
                    · cases h
        · split at h
          · cases h
          · cases h
      · rename_i hr
        injection h with hr'
        subst hr'
        exact absurd hr (hex4At_ne_trailing bs q qpos o 4 0 (qpos + 2))
      · cases h
      · cases h
    · cases h

/-- The escape decoder never reports trailing data. -/
private theorem decodeEscapedFrom_ne_trailing (bs : Bytes) (q close : Nat) (o : Nat) :
    ∀ (i fuel : Nat), decodeEscapedFrom bs q close i fuel ≠ .bad ⟨.trailingData, o⟩ := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact Step.map_ne_bad _ (ih _) h
                · rename_i hr
                  injection h with hr'
                  subst hr'
                  exact absurd hr (escapeAt_ne_trailing bs q i _ o)
                · cases h
                · cases h
            · split at h
              · exact Step.map_ne_bad _ (ih (i + 1)) h
              · split at h
                · exact Step.map_ne_bad _ (ih _) h
                · cases h

/-- The escape decoder with the body policy never reports trailing data. -/
private theorem decodeEscaped_ne_trailing (bs : Bytes) (q bodyStart close : Nat) (o : Nat) :
    decodeEscaped bs q bodyStart close ≠ .bad ⟨.trailingData, o⟩ := by
  intro h
  unfold decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · rename_i hr
    injection h with hr'
    subst hr'
    exact absurd hr (decodeEscapedFrom_ne_trailing bs q close o bodyStart (close - bodyStart))
  · cases h
  · cases h

/-- A successful string leaf is always a string value. -/
private theorem stringAt_done_isString {bs : Bytes} {q : Nat} {p : Parsed q}
    (h : stringAt bs q = .done p) : ∃ cs : List Nat, p.value = .string cs := by
  unfold stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    split at h
    · split at h
      · injection h with hp
        rw [← hp]
        exact ⟨_, rfl⟩
      · cases h
      · cases h
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with hp
          rw [← hp]
          exact ⟨_, rfl⟩

/-- The string leaf owes the site facts. -/
private theorem stringAt_site (bs : Bytes) (q : Nat) (hq : bs[q]? = some 0x22)
    (s : Step (Parsed q)) (h : stringAt bs q = s) :
    StepSite bs (fun p : Parsed q => p.next) s := by
  have hqle : q ≤ bs.length := site_get_le hq
  have hqlt : q < bs.length := site_get_lt hq
  unfold stringAt at h
  split at h
  · rw [← h]
    refine stepSite_bad hqle (fun _ => hq) (fun he => by cases he)
      (fun _ he => by cases he) (fun he => by cases he) (siteOK_unexpectedEnd bs q)
  · rename_i close hclose
    dsimp only at h
    have hcl : close < bs.length := findClose_lt hclose (by omega)
    have hcq : bs[close]? = some 0x22 := findClose_get_quote hclose
    split at h
    · split at h
      · rw [← h]
        exact stepSite_done (show close + 1 ≤ bs.length from by omega)
      · rename_i _st r hr
        rw [← h]
        obtain ⟨hb, hs⟩ :=
          decodeEscaped_bad bs q (q + 1) close hqle (Nat.le_of_lt hcl) (.bad r) hr
        rcases hb.bad_pack rfl with ⟨h1, h2, h3⟩
        refine stepSite_bad h1 ?_ h3 ?_ ?_ ?_
        · intro he
          rw [h2 he]
          exact hq
        · intro hs' he
          refine decodeEscaped_ne_badUtf8 hs' hq hcq r.offset ?_
          cases r with
          | mk reason off =>
            cases he
            exact hr
        · intro ht
          refine decodeEscaped_ne_trailing bs q (q + 1) close r.offset ?_
          cases r with
          | mk reason off =>
            cases ht
            exact hr
        · exact hs r rfl
      · exact absurd (by assumption) (decodeEscaped_ne_depth bs q (q + 1) close _)
      · rw [← h]
        exact stepSite_exhausted
    · split at h
      · rename_i hdn
        rw [← h]
        refine stepSite_bad (Nat.le_refl _) (fun he => by cases he) (fun _ => rfl)
          (fun hs he => (decodeBody_ne_none_of_strictUtf8_quote hs hq hcq) hdn)
          (fun he => by cases he) (siteOK_badUtf8 bs bs.length)
      · split at h
        · rw [← h]
          refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he) ?_
          · exact Nat.le_trans
              (Nat.le_of_lt (bodyNonchar_lt bs (q + 1) close _ (by assumption)))
              (Nat.le_of_lt hcl)
          · exact siteOK_nonchar (Or.inl
              ⟨q + 1, close, bodyNonchar_ge bs (q + 1) close _ (by assumption),
                bodyNonchar_lt bs (q + 1) close _ (by assumption),
                Nat.le_of_lt hcl, by assumption⟩)
        · rw [← h]
          exact stepSite_done (show close + 1 ≤ bs.length from by omega)

/-- The string leaf never returns a depth verdict. -/
private theorem stringAt_ne_depth (bs : Bytes) (q : Nat) (o : Nat) :
    stringAt bs q ≠ .depth o := by
  intro h
  unfold stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
      · exact absurd (by assumption) (decodeEscaped_ne_depth bs q (q + 1) close _)
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h

/-! ## The value recursion, one fuel at a time -/

/-- The site facts at a fixed fuel, for the value recursion and its two tails. -/
private def SiteAt (bs : Bytes) (fuel : Nat) : Prop :=
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (Parsed i),
      parseValue bs i d fuel = s → StepSite bs (fun p : Parsed i => p.next) s) ∧
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (ElemsTail i),
      parseElemsTail bs i d fuel = s → StepSite bs (fun t : ElemsTail i => t.next) s) ∧
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (MembersTail i),
      parseMembersTail bs i d fuel = s → StepSite bs (fun t : MembersTail i => t.next) s)

/-- The sites at every fuel.  Strong induction on the shared path fuel: a value
spends one unit on its tail, and a tail spends one on its value or on itself. -/
private theorem siteAt_all (bs : Bytes) : ∀ fuel : Nat, SiteAt bs fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    rcases fuel with _ | f
    · refine ⟨?_, ?_, ?_⟩
      · intro i d hi s h
        simp only [parseValue] at h
        rw [← h]
        exact stepSite_exhausted
      · intro i d hi s h
        simp only [parseElemsTail] at h
        rw [← h]
        exact stepSite_exhausted
      · intro i d hi s h
        simp only [parseMembersTail] at h
        rw [← h]
        exact stepSite_exhausted
    · obtain ⟨ihv, ihe, ihm⟩ := ih f (by omega)
      refine ⟨?_, ?_, ?_⟩
      · -- one value at `f + 1`
        intro i d hi s h
        simp only [parseValue] at h
        split at h
        · -- an absent byte
          rename_i _o hb
          rw [← h]
          refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he) ?_
          · show i ≤ bs.length
            have := site_none_ge hb
            omega
          · exact siteOK_unexpectedByte (Or.inl hb)
        · -- `{`
          rename_i _o hb
          split at h
          · rw [← h]
            exact stepSite_depth (site_get_lt hb) (Or.inr hb)
          · split at h
            · rename_i _o2 hclose
              rw [← h]
              exact stepSite_done (show skipFrom bs (i + 1) + 1 ≤ bs.length from by
                have := site_get_lt hclose; omega)
            · rename_i _o2 _hne
              have hilt : i < bs.length := site_get_lt hb
              have hskip : skipFrom bs (i + 1) ≤ bs.length := site_skip_le (by omega)
              split at h
              · rename_i _st t ht
                rw [← h]
                exact stepSite_done
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.done t) ht).done_le t rfl)
              · rename_i _st r hr
                rw [← h]
                rcases (ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_pack rfl with
                  ⟨h1, h2, h3⟩
                exact stepSite_bad h1 h2 h3
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_utf8_strict r rfl)
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_trail r rfl)
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_site r rfl)
              · rename_i _st o ho
                rw [← h]
                have hsite := ihm (skipFrom bs (i + 1)) (d + 1) hskip (.depth o) ho
                exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
              · rw [← h]
                exact stepSite_exhausted
        · -- `[`
          rename_i _o hb
          split at h
          · rw [← h]
            exact stepSite_depth (site_get_lt hb) (Or.inl hb)
          · split at h
            · rename_i _o2 hclose
              rw [← h]
              exact stepSite_done (show skipFrom bs (i + 1) + 1 ≤ bs.length from by
                have := site_get_lt hclose; omega)
            · rename_i _o2 _hne
              have hilt : i < bs.length := site_get_lt hb
              have hskip : skipFrom bs (i + 1) ≤ bs.length := site_skip_le (by omega)
              split at h
              · rename_i _st t ht
                rw [← h]
                exact stepSite_done
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.done t) ht).done_le t rfl)
              · rename_i _st r hr
                rw [← h]
                rcases (ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_pack rfl with
                  ⟨h1, h2, h3⟩
                exact stepSite_bad h1 h2 h3
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_utf8_strict r rfl)
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_trail r rfl)
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_site r rfl)
              · rename_i _st o ho
                rw [← h]
                have hsite := ihe (skipFrom bs (i + 1)) (d + 1) hskip (.depth o) ho
                exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
              · rw [← h]
                exact stepSite_exhausted
        · -- `"`
          rename_i _o hb
          exact stringAt_site bs i hb s h
        · -- `-`
          rename_i _o _hb
          exact numberAt_site bs i hi s h
        · -- a digit or a literal's first byte
          rename_i _xo b d1 d2 d3 d4 heq
          have hb22 : bs[i]? ≠ some 0x22 := by
            intro h22
            rw [heq] at h22
            exact d3 (Option.some.inj h22)
          split at h
          · exact numberAt_site bs i hi s h
          · split at h
            · exact literalAt_site bs i hi hb22 s h
            · rw [← h]
              refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
                (fun _ he => by cases he) (fun he => by cases he) ?_
              exact siteOK_unexpectedByte (Or.inr ⟨b, heq, d3⟩)
      · -- one element tail at `f + 1`
        intro i d hi s h
        simp only [parseElemsTail] at h
        split at h
        · rename_i _st p hp
          have hpnext : p.next ≤ bs.length := (ihv i d hi (.done p) hp).done_le p rfl
          have hskip : skipFrom bs p.next ≤ bs.length := site_skip_le hpnext
          split at h
          · rename_i _o hclose
            rw [← h]
            exact stepSite_done (show skipFrom bs p.next + 1 ≤ bs.length from by
              have := site_get_lt hclose; omega)
          · rename_i _o hcomma
            have hskip2 : skipFrom bs (skipFrom bs p.next + 1) ≤ bs.length :=
              site_skip_le (by have := site_get_lt hcomma; omega)
            split at h
            · rename_i _st t ht
              rw [← h]
              exact stepSite_done
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.done t) ht).done_le t rfl)
            · rename_i _st r hr
              rw [← h]
              rcases (ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_pack rfl with
                ⟨h1, h2, h3⟩
              exact stepSite_bad h1 h2 h3
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_utf8_strict r rfl)
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_trail r rfl)
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_site r rfl)
            · rename_i _st o ho
              rw [← h]
              have hsite := ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.depth o) ho
              exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
            · rw [← h]
              exact stepSite_exhausted
          · rename_i _o _n1 _n2
            rw [← h]
            refine stepSite_bad hskip (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he) ?_
            exact siteOK_expectedComma _n2
        · rename_i _st r hr
          rw [← h]
          rcases (ihv i d hi (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
          exact stepSite_bad h1 h2 h3
            ((ihv i d hi (.bad r) hr).bad_utf8_strict r rfl)
            ((ihv i d hi (.bad r) hr).bad_trail r rfl)
            ((ihv i d hi (.bad r) hr).bad_site r rfl)
        · rename_i _st o ho
          rw [← h]
          have hsite := ihv i d hi (.depth o) ho
          exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
        · rw [← h]
          exact stepSite_exhausted
      · -- one member tail at `f + 1`
        intro i d hi s h
        simp only [parseMembersTail] at h
        split at h
        · rename_i _o hq
          split at h
          · rename_i _st kp hkp
            have hkpnext : kp.next ≤ bs.length :=
              (stringAt_site bs i hq (.done kp) hkp).done_le kp rfl
            have hskip : skipFrom bs kp.next ≤ bs.length := site_skip_le hkpnext
            split at h
            · rename_i _v cs hval
              split at h
              · rename_i _o hcolon
                have hskip2 : skipFrom bs (skipFrom bs kp.next + 1) ≤ bs.length :=
                  site_skip_le (by have := site_get_lt hcolon; omega)
                split at h
                · rename_i _st v hv
                  have hvnext : v.next ≤ bs.length :=
                    (ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2 (.done v) hv).done_le v rfl
                  split at h
                  · rename_i _o hclose
                    rw [← h]
                    exact stepSite_done (show skipFrom bs v.next + 1 ≤ bs.length from by
                      have := site_get_lt hclose; omega)
                  · rename_i _o hcomma
                    have hskip3 : skipFrom bs (skipFrom bs v.next + 1) ≤ bs.length :=
                      site_skip_le (by have := site_get_lt hcomma; omega)
                    split at h
                    · rename_i _st t ht
                      rw [← h]
                      exact stepSite_done
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3 (.done t) ht).done_le t rfl)
                    · rename_i _st r hr
                      rw [← h]
                      rcases (ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                        (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
                      exact stepSite_bad h1 h2 h3
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                          (.bad r) hr).bad_utf8_strict r rfl)
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                          (.bad r) hr).bad_trail r rfl)
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                          (.bad r) hr).bad_site r rfl)
                    · rename_i _st o ho
                      rw [← h]
                      have hsite := ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                        (.depth o) ho
                      exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
                    · rw [← h]
                      exact stepSite_exhausted
                  · rename_i _o _n1 _n2
                    rw [← h]
                    refine stepSite_bad (site_skip_le hvnext) (fun he => by cases he)
                      (fun he => by cases he)
                      (fun _ he => by cases he) (fun he => by cases he) ?_
                    exact siteOK_expectedComma _n2
                · rename_i _st r hr
                  rw [← h]
                  rcases (ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                    (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
                  exact stepSite_bad h1 h2 h3
                    ((ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                      (.bad r) hr).bad_utf8_strict r rfl)
                    ((ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                      (.bad r) hr).bad_trail r rfl)
                    ((ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                      (.bad r) hr).bad_site r rfl)
                · rename_i _st o ho
                  rw [← h]
                  have hsite := ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                    (.depth o) ho
                  exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
                · rw [← h]
                  exact stepSite_exhausted
              · rename_i _o _n1
                rw [← h]
                refine stepSite_bad hskip (fun he => by cases he) (fun he => by cases he)
                  (fun _ he => by cases he) (fun he => by cases he) ?_
                exact siteOK_expectedColon _n1
            · rename_i _v _hne
              rw [← h]
              refine stepSite_bad (site_get_le hq) (fun he => by cases he) (fun he => by cases he)
                (fun _ he => by cases he) (fun he => by cases he) ?_
              obtain ⟨cs, hcs⟩ := stringAt_done_isString hkp
              exact absurd hcs (_hne cs)
          · rename_i _st r hr
            rw [← h]
            rcases (stringAt_site bs i hq (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
            exact stepSite_bad h1 h2 h3
              ((stringAt_site bs i hq (.bad r) hr).bad_utf8_strict r rfl)
              ((stringAt_site bs i hq (.bad r) hr).bad_trail r rfl)
              ((stringAt_site bs i hq (.bad r) hr).bad_site r rfl)
          · rename_i _st o ho
            rw [← h]
            have hsite := stringAt_site bs i hq (.depth o) ho
            exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
          · rw [← h]
            exact stepSite_exhausted
        · rename_i _o _hne
          rw [← h]
          refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he) ?_
          cases hbi : bs[i]? with
          | none => exact siteOK_unexpectedByte (Or.inl hbi)
          | some b =>
              exact siteOK_unexpectedByte
                (Or.inr ⟨b, hbi, fun hb22 => _hne (by rw [hbi, hb22])⟩)

/-! ## The four laws -/

theorem parse_refusal_offset_bound_holds : parse_refusal_offset_bound := by
  intro bs r h
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr]
        show skipFrom bs p.next ≤ bs.length
        omega
      · injection h with hr
        rw [← hr]
        exact Nat.le_refl _
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h
    · injection h with hr
      rw [← hr]
      exact (hv (.bad r') hp).bad_le r' rfl
    · injection h with hr
      rw [← hr]
      exact Nat.le_refl _
  · rename_i o ho
    unfold resolveDepth at h
    split at h
    · cases h
    · injection h with hr
      rw [← hr]
      exact Nat.le_refl _
  · cases h

theorem parse_depth_offset_site_holds : parse_depth_offset_site := by
  intro bs o h
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h <;> cases h
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h <;> cases h
  · rename_i o' ho
    unfold resolveDepth at h
    split at h
    · rename_i hstrict
      injection h with ho'
      rw [← ho']
      exact (hv (.depth o') ho).depth_site o' rfl
    · cases h
  · cases h

theorem parse_unexpected_end_site_holds : parse_unexpected_end_site := by
  intro bs r h hreason
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr] at hreason
        cases hreason
      · injection h with hr
        rw [← hr] at hreason
        cases hreason
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h
    · rename_i hstrict
      injection h with hr
      rw [← hr] at hreason ⊢
      exact (hv (.bad r') hp).bad_end r' rfl hreason
    · injection h with hr
      rw [← hr] at hreason
      cases hreason
  · rename_i o ho
    unfold resolveDepth at h
    split at h
    · cases h
    · rename_i hstrict
      injection h with hr
      rw [← hr] at hreason
      cases hreason
  · cases h

/-- The UTF-8 precedence law, conditional on the whole-document recheck being
the `Utf8Chars` relation.  The assembly instantiates it with the proved
`strictUtf8_iff` slice. -/
theorem parse_utf8_precedence_of (hUtf8 : StrictUtf8Iff) : parse_utf8_precedence := by
  refine ⟨?_, ?_, ?_⟩
  · intro bs r h hne
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · rename_i hstrict
          exact (hUtf8 bs).mp hstrict
        · rename_i hstrict
          injection h with hr
          rw [← hr] at hne
          exact absurd rfl hne
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · rename_i hstrict
        exact (hUtf8 bs).mp hstrict
      · rename_i hstrict
        injection h with hr
        rw [← hr] at hne
        exact absurd rfl hne
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · injection h with hr
        rw [← hr] at hne
        exact absurd rfl hne
    · cases h
  · intro bs r h hbad
    have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
    have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · injection h with hr
          rw [← hr] at hbad
          cases hbad
        · injection h with hr
          rw [← hr]
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr] at hbad ⊢
        exact (hv (.bad r') hp).bad_utf8 r' rfl hbad
      · injection h with hr
        rw [← hr]
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · injection h with hr
        rw [← hr]
    · cases h
  · intro bs o h
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h <;> cases h
    · rename_i o' ho
      unfold resolveDepth at h
      split at h
      · rename_i hstrict
        injection h with ho'
        exact (hUtf8 bs).mp hstrict
      · cases h
    · cases h

/-- The full refusal classification, conditional on the whole-document recheck
being the `Utf8Chars` relation.  `badUtf8` is the whole-document verdict and
nothing else; an `unexpectedEnd` is reported at a quote and trailing data
before the document's end, while every other reason carries an in-document
offset; a depth verdict needs a document that is UTF-8.  Beyond the observable
pair, each parse reason states the site the parser tested at its offset: the
literal prefix and its breaking byte, the number's document end or non-digit
byte or the digit after its lexeme's leading zero, the backslash escape, the
control byte, the body or escape noncharacter, the unpaired surrogate unit, and
the missing colon, comma, or value byte. -/
theorem refusal_classification_of (hUtf8 : StrictUtf8Iff) : refusal_classification := by
  refine ⟨?_, parse_depth_offset_site_holds, ?_⟩
  · intro bs r h
    have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
    have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · rename_i hstrict
          injection h with hr
          rw [← hr]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro hbad; cases hbad
            · intro hnc; exact absurd ((hUtf8 bs).mp hstrict) hnc
          · intro hbad; cases hbad
          · intro hend; cases hend
          · intro _; exact htrail
          · intro _; exact ⟨hstrict, Nat.le_of_lt htrail⟩
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
        · rename_i hstrict
          injection h with hr
          rw [← hr]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
            · intro _; rfl
          · intro _; rfl
          · intro hend; cases hend
          · intro htr; cases htr
          · intro hne; exact absurd rfl hne
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
          · intro hx; cases hx
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        have hsite := hv (.bad r') hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro hbad; exact absurd hbad (hsite.bad_utf8_strict r' rfl hstrict)
          · intro hnc; exact absurd ((hUtf8 bs).mp hstrict) hnc
        · intro hbad; exact hsite.bad_utf8 r' rfl hbad
        · intro hend; exact hsite.bad_end r' rfl hend
        · intro htr; exact absurd htr (hsite.bad_trail r' rfl)
        · intro _; exact ⟨hstrict, hsite.bad_le r' rfl⟩
        · intro hx; exact siteOK_colon (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_comma (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_literal (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_number (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_escape (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_controlReason (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_noncharReason (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_surrogateReason (hsite.bad_site r' rfl) hx
        · intro hx; exact siteOK_unexpectedReason (hsite.bad_site r' rfl) hx
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
          · intro _; rfl
        · intro _; rfl
        · intro hend; cases hend
        · intro htr; cases htr
        · intro hne; exact absurd rfl hne
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
          · intro _; rfl
        · intro _; rfl
        · intro hend; cases hend
        · intro htr; cases htr
        · intro hne; exact absurd rfl hne
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
        · intro hx; cases hx
    · cases h
  · intro bs o hnc h
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h <;> cases h
    · rename_i o' ho
      unfold resolveDepth at h
      split at h
      · rename_i hstrict
        injection h with ho'
        exact hnc ((hUtf8 bs).mp hstrict)
      · cases h
    · cases h

/-! ## Concrete witnesses -/

/-- The leading-zero document `01` is refused at the byte after the zero. -/
theorem siteWitnessLeadingZero :
    (1 : Nat) ≤ (ByteString.literal [0x30, 0x31]).length :=
  parse_refusal_offset_bound_holds (ByteString.literal [0x30, 0x31]) ⟨.badNumber, 1⟩
    (by decide +kernel)

/-- The unterminated string `"a` is reported at its opening quote. -/
theorem siteWitnessUnterminated :
    (ByteString.literal [0x22, 0x61])[0]? = some 0x22 :=
  parse_unexpected_end_site_holds (ByteString.literal [0x22, 0x61]) ⟨.unexpectedEnd, 0⟩
    (by decide +kernel) rfl

/-- 1025 opening brackets hit the depth limit at the 1025th bracket.  The
fused verdict on the tower is a separate computation; this states the site
the law delivers for it. -/
theorem siteWitnessDepth_of
    (h : fusedParse (ByteString.literal (List.replicate 1025 (0x5B : UInt8))) =
      .depthExceeded 1024) :
    (1024 : Nat) < (ByteString.literal (List.replicate 1025 (0x5B : UInt8))).length ∧
      ((ByteString.literal (List.replicate 1025 (0x5B : UInt8)))[1024]? = some 0x5B ∨
       (ByteString.literal (List.replicate 1025 (0x5B : UInt8)))[1024]? = some 0x7B) :=
  parse_depth_offset_site_holds (ByteString.literal (List.replicate 1025 (0x5B : UInt8))) 1024 h

/-- A lone `0xFF` is refused as bad UTF-8 at the document's end. -/
theorem siteWitnessBadUtf8 :
    (fusedParse (ByteString.literal [0xFF])).offsetCode = 1 := by
  have h : fusedParse (ByteString.literal [0xFF]) = .invalid ⟨.badUtf8, 1⟩ := by
    decide +kernel
  rw [h]
  rfl

/-- The trailing-junk document `[]x` is refused at offset 2, the byte after the
value. -/
theorem siteWitnessTrailingData :
    fusedParse (ByteString.literal [0x5B, 0x5D, 0x78]) =
      .invalid ⟨.trailingData, 2⟩ := by
  decide +kernel

end Zjson.ParserProof.ModelFused

#print axioms Zjson.ParserProof.ModelFused.parse_refusal_offset_bound_holds
#print axioms Zjson.ParserProof.ModelFused.parse_depth_offset_site_holds
#print axioms Zjson.ParserProof.ModelFused.parse_unexpected_end_site_holds
#print axioms Zjson.ParserProof.ModelFused.parse_utf8_precedence_of
#print axioms Zjson.ParserProof.ModelFused.refusal_classification_of
#print axioms Zjson.ParserProof.ModelFused.siteWitnessLeadingZero
#print axioms Zjson.ParserProof.ModelFused.siteWitnessUnterminated
#print axioms Zjson.ParserProof.ModelFused.siteWitnessDepth_of
#print axioms Zjson.ParserProof.ModelFused.siteWitnessBadUtf8
#print axioms Zjson.ParserProof.ModelFused.siteWitnessTrailingData
