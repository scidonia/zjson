/-
# Leaf contracts for the fused recursion proofs

The number, literal and string leaves are proved in their own modules.  The
value recursion's soundness and completeness proofs take these `Prop`s as
hypotheses, so they can be developed and checked independently of the leaf
proofs; the assembly module instantiates them.

Each contract is indexed by the document, because the leaves read it directly.
-/
import Zjson.ParserProof.ModelFused.Statements

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- A successful literal scan is the grammar's literal at that start, with the
value shape a scalar at the nesting limit needs, and the token run ends where
the grammar's follow begins. -/
def LiteralSound (bs : Bytes) : Prop :=
  ∀ (start : Nat) (p : Parsed start),
    literalAt bs start = .done p →
      ValueAt .strict bs start p.value p.next ∧
      (p.value = .bool true ∨ p.value = .bool false ∨ p.value = .null) ∧
      NumberStop bs p.next

/-- A successful number scan is the grammar's number, with the value shape a
scalar at the nesting limit needs, the fused lexeme, and its run-end boundary. -/
def NumberSound (bs : Bytes) : Prop :=
  ∀ (start : Nat) (p : Parsed start),
    numberAt bs start = .done p →
      ValueAt .strict bs start p.value p.next ∧
      (∃ lex : Bytes, p.value = .number lex) ∧
      NumberStop bs p.next

/-- A successful string scan at an opening quote is the grammar's string.  No
token-run boundary is claimed: a string ends at its quote, so the byte after it
may be a number constituent; the enclosing document's trailing-data check is what
refuses it.  The quote premise is load-bearing: `stringAt` reads `q + 1` as the
body start whatever byte sits at `q`. -/
def StringSound (bs : Bytes) : Prop :=
  ∀ (q : Nat) (p : Parsed q),
    bs[q]? = some 0x22 →
      stringAt bs q = .done p →
        ∃ cs : List Nat,
          p.value = .string cs ∧ StringAt .strict bs q p.next cs

/-- The byte after `j` ends the token run: end of input, or a token-run byte.
The fused leaves require this boundary, and the grammar's follow provides it. -/
def RunEndAt (bs : Bytes) (j : Nat) : Prop :=
  bs[j]? = none ∨ ∃ b : UInt8, bs[j]? = some b ∧ isRunEnd b = true

/-- Every grammar literal whose token run ends where the enclosing production
needs it is the literal scan's result, at the same end. -/
def LiteralComplete (bs : Bytes) : Prop :=
  ∀ (start : Nat) (v : Value) (j : Nat),
    ValueAt .strict bs start v j →
      (v = .bool true ∨ v = .bool false ∨ v = .null) →
        RunEndAt bs j →
          ∃ p : Parsed start,
            literalAt bs start = .done p ∧ p.value = v ∧ p.next = j

/-- Every grammar number whose end is inside the document and whose run ends where
the enclosing production needs it is the number scan's result, with the same
lexeme and end.  The `j ≤ bs.length` premise is load-bearing: `NumberAt` reads the
lexeme out of a clipped `take`, so an end past the document would otherwise name
the same lexeme at a different cursor than the scan returns. -/
def NumberComplete (bs : Bytes) : Prop :=
  ∀ (start : Nat) (lex : Bytes) (j : Nat),
    RfcNumber lex →
      NumberAt bs start j →
        lex = (bs.drop start).take (j - start) →
          j ≤ bs.length →
            RunEndAt bs j →
              ∃ p : Parsed start,
                numberAt bs start = .done p ∧ p.value = .number lex ∧ p.next = j

/-- Every grammar string ending inside the document is the string scan's result,
with the same code points and end.  The `j ≤ bs.length` premise is the same
forced bound as `NumberComplete`'s: `StringAt` can name an end past the input
through a clipped `drop`, while the scan returns the close's cursor. -/
def StringComplete (bs : Bytes) : Prop :=
  ∀ (q : Nat) (cs : List Nat) (j : Nat),
    StringAt .strict bs q j cs →
      j ≤ bs.length →
        ∃ p : Parsed q,
          stringAt bs q = .done p ∧ p.value = .string cs ∧ p.next = j

/-- The soundness leaves together. -/
def LeavesSound (bs : Bytes) : Prop :=
  LiteralSound bs ∧ NumberSound bs ∧ StringSound bs

/-- The completeness leaves together. -/
def LeavesComplete (bs : Bytes) : Prop :=
  LiteralComplete bs ∧ NumberComplete bs ∧ StringComplete bs

end Zjson.ParserProof.ModelFused
