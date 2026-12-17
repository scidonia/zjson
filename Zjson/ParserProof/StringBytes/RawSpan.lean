/-
# Raw-byte string-body span

The full-byte-domain span predicate: `StringBody.SpanOk` without the ASCII
conjunct. The span is the delimiter scan's result over the first `n` bytes, the
opening byte is the quote, the region fits the input, and every covered first
`n` byte is a byte below `256`. No UTF-8 claim is made here; the raw decision
and the scanner bridge live in the later modules of this directory.

`rawSpanOk_spanOk_iff` records that `SpanOk` is exactly `RawSpanOk` plus the
ASCII body bound, so the raw domain is an extension of T13's domain rather than
a redefinition of it.
-/
import Zjson.ParserProof.StringBody.Domains

namespace Zjson.ParserProof.StringBytes

open Zjson.ParserProof.StringBody

/-- The span predicate over the full byte domain: `SpanOk` without the ASCII
conjunct. Every first-`n` byte is a byte (below 256); no UTF-8 claim is made. -/
def RawSpanOk (doc : List Nat) (n quote close : Nat) : Prop :=
  spanAt doc n quote = some close ∧
  doc.getD quote 0 = 0x22 ∧
  close < n ∧ n ≤ doc.length ∧
  (∀ j, j < n → doc.getD j 0 < 256)

/-- Every ASCII span is a raw span. -/
theorem spanOk_rawSpanOk {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) : RawSpanOk doc n quote close := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- `SpanOk` is exactly `RawSpanOk` plus the ASCII body bound. -/
theorem rawSpanOk_spanOk_iff {doc : List Nat} {n quote close : Nat} :
    RawSpanOk doc n quote close ∧
      (∀ k, k < close - (quote + 1) → doc.getD (quote + 1 + k) 0 < 0x80) ↔
    SpanOk doc n quote close := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h
    exact ⟨spanOk_rawSpanOk h, h.2.2.2.2.2⟩

/-! ## Non-triviality witnesses -/

/-- A non-ASCII body is inside the raw domain. -/
example : RawSpanOk [0x22, 0x80, 0x22] 3 0 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => omega

/-- The same span is outside T13's ASCII domain. -/
example : ¬ SpanOk [0x22, 0x80, 0x22] 3 0 2 := by
  intro h
  have hlt := h.2.2.2.2.2 0 (by decide)
  exact absurd hlt (by decide)

/-- A valid two-byte UTF-8 body is inside the raw domain. -/
example : RawSpanOk [0x22, 0xC3, 0xA9, 0x22] 4 0 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => omega

#print axioms spanOk_rawSpanOk
#print axioms rawSpanOk_spanOk_iff

end Zjson.ParserProof.StringBytes
