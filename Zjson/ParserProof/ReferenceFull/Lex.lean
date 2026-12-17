/-
# Lexical bridges, machine-independent

These lemmas relate the model's scalar
end (`tokenEnd`), the reference's number lexeme (`numRunFrom`, `numLexB`,
`numScan`), and the literal comparison (`neLitRef` / `HasPrefixB`). None mentions
`walkFull` or a machine fuel, so they are independent of the machine and its fuel.

The scalar *run* is not the model's `scalarEnd`: on `1x` the reference lexeme is
`1` while the model's gap end is `2`. That difference is a named divergence in
`Divergences.lean`; here the two are related only where the token is a literal
or where the accessor is `numRunStop`/`tokenEnd` itself.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.Reference.Literal
import LeanLLVM.JSON.NumScan

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Reference

/-! ## Token ends -/

theorem tokenEnd_def (doc : List Nat) (n p : Nat) :
    tokenEnd doc n p =
      (let c := doc.getD p 0
       if c = 0x74 then p + 4 else if c = 0x66 then p + 5
       else if c = 0x6E then p + 4 else numRunStop doc n p) := rfl

theorem numRunStop_def (doc : List Nat) (n p : Nat) :
    numRunStop doc n p = p + (numRunFrom (docView doc n) p).length := rfl

theorem tokenEnd_true {doc : List Nat} {n p : Nat} (h : doc.getD p 0 = 0x74) :
    tokenEnd doc n p = p + 4 := by
  have h' : doc[p]?.getD 0 = 0x74 := by rw [← List.getD_eq_getElem?_getD]; exact h
  simp [tokenEnd, h']

theorem tokenEnd_false {doc : List Nat} {n p : Nat} (h : doc.getD p 0 = 0x66) :
    tokenEnd doc n p = p + 5 := by
  have h' : doc[p]?.getD 0 = 0x66 := by rw [← List.getD_eq_getElem?_getD]; exact h
  simp [tokenEnd, h']

theorem tokenEnd_null {doc : List Nat} {n p : Nat} (h : doc.getD p 0 = 0x6E) :
    tokenEnd doc n p = p + 4 := by
  have h' : doc[p]?.getD 0 = 0x6E := by rw [← List.getD_eq_getElem?_getD]; exact h
  simp [tokenEnd, h']

theorem tokenEnd_number {doc : List Nat} {n p c : Nat} (h : doc.getD p 0 = c)
    (h1 : c ≠ 0x74) (h2 : c ≠ 0x66) (h3 : c ≠ 0x6E) :
    tokenEnd doc n p = numRunStop doc n p := by
  have h' : doc[p]?.getD 0 = c := by rw [← List.getD_eq_getElem?_getD]; exact h
  simp [tokenEnd, h', h1, h2, h3]

/-- A literal token's end is its keyword length. -/
theorem tokenEnd_literal_len {doc : List Nat} {n p c : Nat} (h : doc.getD p 0 = c)
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    tokenEnd doc n p = p + literalLenOf c := by
  have h' : doc[p]?.getD 0 = c := by rw [← List.getD_eq_getElem?_getD]; exact h
  rcases hc with rfl | rfl | rfl
  · simp [tokenEnd, h', literalLenOf]
  · simp [tokenEnd, h', literalLenOf]
  · simp [tokenEnd, h', literalLenOf]

/-! ## The reference number scanner -/

/-- The reference's number scan is the validated lexeme and its end. -/
theorem lex_numScan (bs : Bytes) (i : Nat) :
    numScan bs i =
      if numLexB (numRunFrom bs i) then some (i + (numRunFrom bs i).length) else none :=
  numScan_eq bs i

/-! ## Literal comparison -/

/-- `neLitRef` on the literal word accepts exactly a matching prefix. -/
theorem neLit_accept_literal {q : List Nat} {c : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    (neLitRef (LitInput.mk false q (literalLenOf c) (literalWord c)
      (literalLenOf c))).1 = true ↔
      ∀ j, j < literalLenOf c → q.getD j 0 = (literalOf c).getD j 0 := by
  rw [neLitRef_accept_iff]
  constructor
  · rintro ⟨-, hall⟩ j hj
    have hj' : j < (literalOf c).length := by rw [literalOf_length]; exact hj
    rw [hall j hj, litByte_literalOf hj']
  · intro hall
    refine ⟨rfl, ?_⟩
    intro j hj
    have hj' : j < (literalOf c).length := by rw [literalOf_length]; exact hj
    rw [hall j hj, ← litByte_literalOf hj']

/-- The reference's literal byte string is the model's keyword byte list. -/
theorem lex_literalBytes_eq (c : Nat) : literalBytes c = bytesOf (literalOf c) :=
  literalBytes_eq c

#guard (numLexB (numRunFrom (bytesOf [0x31, 0x78]) 0)) == true
#guard (numRunFrom (bytesOf [0x31, 0x78]) 0).length == 1
#guard (numLexB (numRunFrom (bytesOf [0x30, 0x31]) 0)) == false
#guard numRunStop [0x31, 0x78] 2 0 == 1
#guard tokenEnd [0x31, 0x78] 2 0 == 1

#print axioms tokenEnd_true
#print axioms tokenEnd_false
#print axioms tokenEnd_null
#print axioms tokenEnd_number
#print axioms tokenEnd_literal_len
#print axioms lex_numScan
#print axioms neLit_accept_literal
/-- `true`: the token end is the literal length `4`. -/
theorem lex_witness_true : tokenEnd [0x74, 0x72, 0x75, 0x65] 4 0 = 4 := by
  decide +kernel

/-- `tru` (truncated): the literal end stays `4` even past the declared
length. -/
theorem lex_witness_tru : tokenEnd [0x74, 0x72, 0x75] 3 0 = 4 := by
  decide +kernel

/-- `1 `: a number token's end is its run end. -/
theorem lex_witness_one_space :
    tokenEnd [0x31, 0x20] 2 0 = numRunStop [0x31, 0x20] 2 0 := by
  decide +kernel

#print axioms tokenEnd_def
#print axioms numRunStop_def
#print axioms lex_literalBytes_eq
#print axioms lex_witness_true
#print axioms lex_witness_tru
#print axioms lex_witness_one_space

end Zjson.ParserProof.ReferenceFull
