/-
# Reference scalar helpers, machine-independent

These are the reference-side number
and literal reductions, kept as a machine-independent interface. They speak only
about `parseNumber`, `parseLiteral`, `numRunFrom`, and `numLexB`; none mentions
`walkFull`, `FullOut`, or a fuel budget.
-/
import Zjson.ParserProof.ReferenceFull.Lex

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement

/-! ## Numbers -/

/-- A rejected number run is `.badNumber` at its own start. -/
theorem parseNumber_reject_at {bs : Bytes} {i : Nat}
    (h : ¬ numLexB (numRunFrom bs i) = true) :
    parseNumber bs i = .fail (.invalid (.badNumber i)) := by
  rw [parseNumber]
  rw [dif_neg h]

/-- An accepted number run is `.done` with `next` at the run's end. -/
theorem parseNumber_accept_at {bs : Bytes} {i : Nat}
    (h : numLexB (numRunFrom bs i) = true) :
    ∃ p : Parsed i, parseNumber bs i = .done p ∧
      p.next = i + (numRunFrom bs i).length := by
  rw [parseNumber, dif_pos h]
  exact ⟨_, rfl, rfl⟩

/-! ## Literals -/

/-- A satisfied literal prefix is `.done` with `next` after the keyword. -/
theorem parseLiteral_ok_at {bs : Bytes} {i : Nat} {lit : Bytes} {tag : LitTag}
    (hlit : 0 < lit.length) (h : HasPrefixB bs i lit = true) :
    ∃ p : Parsed i, parseLiteral bs i lit tag hlit = .done p ∧
      p.next = i + lit.length := by
  unfold parseLiteral
  rw [h]
  exact ⟨_, rfl, rfl⟩

/-- A failed literal prefix is `.badLiteral` at the keyword's start. -/
theorem parseLiteral_reject_at {bs : Bytes} {i : Nat} {lit : Bytes} {tag : LitTag}
    (hlit : 0 < lit.length) (h : HasPrefixB bs i lit = false) :
    parseLiteral bs i lit tag hlit = .fail (.invalid (.badLiteral i lit)) := by
  unfold parseLiteral
  rw [h]

/-- Concrete lexeme facts: `01`, `-`, `1.` are number constituents, and only
`1.`'s run is non-empty among the rejects. -/
theorem lexeme_01 : numRunFrom (bytesOf [0x30, 0x31]) 0 = bytesOf [0x30, 0x31] := by
  with_unfolding_all rfl

theorem lexeme_minus : numRunFrom (bytesOf [0x2D]) 0 = bytesOf [0x2D] := by
  with_unfolding_all rfl

theorem lexeme_one_dot : numRunFrom (bytesOf [0x31, 0x2E]) 0 = bytesOf [0x31, 0x2E] := by
  with_unfolding_all rfl

theorem numLex_reject_01 : numLexB (bytesOf [0x30, 0x31]) = false := by
  decide +kernel

theorem numLex_reject_minus : numLexB (bytesOf [0x2D]) = false := by
  decide +kernel

theorem numLex_reject_one_dot : numLexB (bytesOf [0x31, 0x2E]) = false := by
  decide +kernel

#print axioms parseNumber_reject_at
#print axioms parseNumber_accept_at
#print axioms parseLiteral_ok_at
#print axioms parseLiteral_reject_at
#print axioms lexeme_01
#print axioms lexeme_minus
#print axioms lexeme_one_dot
#print axioms numLex_reject_01
#print axioms numLex_reject_minus
#print axioms numLex_reject_one_dot

end Zjson.ParserProof.ReferenceFull
