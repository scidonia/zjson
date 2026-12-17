/-
# Reference literal tables

The reference parser's three literal branches compare against concrete
`ByteString.literal` lists and emit a concrete `Token`; the agreement model uses
`literalOf`, `literalLenOf`, `literalTag`, and `literalWord`. This module fixes
the two reference-side values the theorems name (`literalBytes`, `literalToken`)
and identifies the tables with the model's, one table entry at a time.
-/
import Zjson.ParserProof.Reference.Bytes
import LeanLLVM.JSON.Tape

namespace Zjson.ParserProof.Reference

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The reference's literal byte string and token -/

/-- The reference's keyword byte string: the concrete `ByteString.literal` list
`parseValue` uses at each of the three first bytes. -/
def literalBytes (c : Nat) : Bytes :=
  if c = 0x74 then ByteString.literal [0x74, 0x72, 0x75, 0x65]
  else if c = 0x66 then ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]
  else if c = 0x6E then ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]
  else ByteString.literal []

/-- The reference's keyword token at span `⟨0, literalLenOf c⟩`: `.bool true`
for `t`, `.bool false` for `f`, and `.null` for `n`. -/
def literalToken (c : Nat) : Token :=
  if c = 0x74 then Token.bool true ⟨0, 4⟩
  else if c = 0x66 then Token.bool false ⟨0, 5⟩
  else if c = 0x6E then Token.null ⟨0, 4⟩
  else Token.null ⟨0, 0⟩

/-! ## The table facts -/

/-- The reference keyword byte string is `bytesOf` of the keyword byte list. -/
theorem literalBytes_eq (c : Nat) : literalBytes c = bytesOf (literalOf c) := by
  by_cases h1 : c = 0x74
  · subst c
    apply ByteString.eq_of_data_toList_eq
    simp [literalBytes, literalOf, bytesOf]
  · by_cases h2 : c = 0x66
    · subst c
      apply ByteString.eq_of_data_toList_eq
      simp [literalBytes, literalOf, bytesOf]
    · by_cases h3 : c = 0x6E
      · subst c
        apply ByteString.eq_of_data_toList_eq
        simp [literalBytes, literalOf, bytesOf]
      · apply ByteString.eq_of_data_toList_eq
        simp [literalBytes, literalOf, bytesOf, h1, h2, h3]

/-- Mapping the reference keyword byte string to `Nat` gives the keyword byte
list — the form `pinError` compares with. -/
theorem literalBytes_toNat (c : Nat) :
    (literalBytes c).toList.map UInt8.toNat = literalOf c := by
  by_cases h1 : c = 0x74
  · subst c
    rw [literalBytes, if_pos rfl, ByteString.toList_eq_data_toList,
      ByteString.data_toList_literal]
    decide
  · by_cases h2 : c = 0x66
    · subst c
      rw [literalBytes, if_neg (by decide), if_pos rfl,
        ByteString.toList_eq_data_toList, ByteString.data_toList_literal]
      decide
    · by_cases h3 : c = 0x6E
      · subst c
        rw [literalBytes, if_neg (by decide), if_neg (by decide), if_pos rfl,
          ByteString.toList_eq_data_toList, ByteString.data_toList_literal]
        decide
      · rw [literalBytes, if_neg h1, if_neg h2, if_neg h3,
          ByteString.toList_eq_data_toList, ByteString.data_toList_literal]
        simp [literalOf, h1, h2, h3]

/-- The reference keyword byte string has the keyword's length. -/
theorem literalBytes_length (c : Nat) : (literalBytes c).length = literalLenOf c := by
  by_cases h1 : c = 0x74
  · subst c; simp [literalBytes, literalLenOf]
  · by_cases h2 : c = 0x66
    · subst c; simp [literalBytes, literalLenOf]
    · by_cases h3 : c = 0x6E
      · subst c; simp [literalBytes, literalLenOf]
      · simp [literalBytes, literalLenOf, h1, h2, h3]

/-- The model's keyword byte list has the keyword's length. -/
theorem literalOf_length (c : Nat) : (literalOf c).length = literalLenOf c := by
  by_cases h1 : c = 0x74
  · subst c; simp [literalOf, literalLenOf]
  · by_cases h2 : c = 0x66
    · subst c; simp [literalOf, literalLenOf]
    · by_cases h3 : c = 0x6E
      · subst c; simp [literalOf, literalLenOf]
      · simp [literalOf, literalLenOf, h1, h2, h3]

/-- Every keyword byte is nonzero. -/
theorem literalOf_ne_zero {c j : Nat} (hj : j < (literalOf c).length) :
    (literalOf c).getD j 0 ≠ 0 := by
  by_cases h1 : c = 0x74
  · subst c
    have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · by_cases h2 : c = 0x66
    · subst c
      have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
      rw [hO] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | k + 5, hk => omega
    · by_cases h3 : c = 0x6E
      · subst c
        have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
        rw [hO] at hj ⊢
        simp only [List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => decide
        | 1, _ => decide
        | 2, _ => decide
        | 3, _ => decide
        | k + 4, hk => omega
      · have hO : literalOf c = [] := by simp [literalOf, h1, h2, h3]
        rw [hO] at hj
        simp at hj

/-- No keyword byte is a JSON whitespace byte. -/
theorem literalByte_not_ws {c j : Nat} (hj : j < (literalOf c).length) :
    isWsSpace ((literalOf c).getD j 0) = false := by
  by_cases h1 : c = 0x74
  · subst c
    have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · by_cases h2 : c = 0x66
    · subst c
      have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
      rw [hO] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | k + 5, hk => omega
    · by_cases h3 : c = 0x6E
      · subst c
        have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
        rw [hO] at hj ⊢
        simp only [List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => decide
        | 1, _ => decide
        | 2, _ => decide
        | 3, _ => decide
        | k + 4, hk => omega
      · have hO : literalOf c = [] := by simp [literalOf, h1, h2, h3]
        rw [hO] at hj
        simp at hj

/-- A keyword byte is below 256. -/
theorem literalOf_getD_lt {c j : Nat} (hj : j < (literalOf c).length) :
    (literalOf c).getD j 0 < 256 := by
  by_cases h1 : c = 0x74
  · subst c
    have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · by_cases h2 : c = 0x66
    · subst c
      have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
      rw [hO] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | k + 5, hk => omega
    · by_cases h3 : c = 0x6E
      · subst c
        have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
        rw [hO] at hj ⊢
        simp only [List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => decide
        | 1, _ => decide
        | 2, _ => decide
        | 3, _ => decide
        | k + 4, hk => omega
      · have hO : literalOf c = [] := by simp [literalOf, h1, h2, h3]
        rw [hO] at hj
        simp at hj

/-- The pinned little-endian literal word's byte `j` is the keyword byte list's
byte `j`. -/
theorem litByte_literalOf {c j : Nat} (hj : j < (literalOf c).length) :
    litByte (literalWord c) j = (literalOf c).getD j 0 := by
  by_cases h1 : c = 0x74
  · subst c
    have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    have hW : literalWord 0x74 = LIT_TRUE := by decide
    rw [hO] at hj ⊢
    rw [hW] at ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · by_cases h2 : c = 0x66
    · subst c
      have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
      have hW : literalWord 0x66 = LIT_FALSE := by decide
      rw [hO] at hj ⊢
      rw [hW] at ⊢
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | k + 5, hk => omega
    · by_cases h3 : c = 0x6E
      · subst c
        have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
        have hW : literalWord 0x6E = LIT_NULL := by decide
        rw [hO] at hj ⊢
        rw [hW] at ⊢
        simp only [List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => decide
        | 1, _ => decide
        | 2, _ => decide
        | 3, _ => decide
        | k + 4, hk => omega
      · have hO : literalOf c = [] := by simp [literalOf, h1, h2, h3]
        rw [hO] at hj
        simp at hj

/-- Every byte of a little-endian word is below 256. -/
theorem litByte_lt (lit j : Nat) : litByte lit j < 256 := by
  unfold litByte
  exact Nat.mod_lt _ (by decide)

/-- The keyword length, tag, word, and token tables agree with the three
keywords at their three first bytes. -/
theorem literal_tables :
    literalLenOf 0x74 = 4 ∧ literalLenOf 0x66 = 5 ∧ literalLenOf 0x6E = 4 ∧
    literalTag 0x74 = TAG_TRUE ∧ literalTag 0x66 = TAG_FALSE ∧
    literalTag 0x6E = TAG_NULL ∧
    literalWord 0x74 = LIT_TRUE ∧ literalWord 0x66 = LIT_FALSE ∧
    literalWord 0x6E = LIT_NULL ∧
    literalToken 0x74 = (Token.bool true ⟨0, 4⟩) ∧
    literalToken 0x66 = (Token.bool false ⟨0, 5⟩) ∧
    literalToken 0x6E = (Token.null ⟨0, 4⟩) := by
  decide

/-- `neLitRef` accepts exactly when the gap length equals the keyword length and
every gap byte equals the keyword byte. -/
theorem neLitRef_accept_iff (i : LitInput) :
    (neLitRef i).1 = true ↔
      i.n = i.ln ∧ ∀ j, j < i.ln → i.q.getD j 0 = litByte i.lit j := by
  unfold neLitRef
  split
  · rename_i j heq
    simp only [Prod.fst]
    constructor
    · intro h; cases h
    · rintro ⟨hn, hall⟩
      obtain ⟨l₁, a, l₂, hsplit, hfa, hbefore⟩ := List.findSome?_eq_some_iff.mp heq
      have hamem : a ∈ List.range i.ln := by
        rw [hsplit]; simp
      have halt : a < i.ln := List.mem_range.mp hamem
      have hcond : a ≥ i.n ∨ i.q.getD a 0 ≠ litByte i.lit a := by
        by_cases hc : a ≥ i.n ∨ i.q.getD a 0 ≠ litByte i.lit a
        · exact hc
        · rw [if_neg hc] at hfa
          cases hfa
      rcases hcond with hge | hne
      · omega
      · exfalso; exact hne (hall a halt)
  · rename_i heq
    by_cases hn : i.n = i.ln
    · rw [if_pos hn]
      simp only [Prod.fst]
      constructor
      · intro _
        refine ⟨hn, ?_⟩
        intro j hj
        have hpred := List.findSome?_eq_none_iff.mp heq j (List.mem_range.mpr hj)
        by_cases hd : i.q.getD j 0 = litByte i.lit j
        · exact hd
        · exfalso
          rw [if_pos (Or.inr hd)] at hpred
          cases hpred
      · intro _; trivial
    · rw [if_neg hn]
      simp [hn]

/-- The packed word of the reference keyword token is the model's pushed word at
the same span. -/
theorem packedToken_literalToken {c : Nat} (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    packedToken (literalToken c) = packedWord (literalTag c) 0 (literalLenOf c) := by
  rcases hc with rfl | rfl | rfl <;> decide

#print axioms literalBytes_eq
#print axioms literalBytes_toNat
#print axioms literalBytes_length
#print axioms literalOf_length
#print axioms literalOf_ne_zero
#print axioms literalByte_not_ws
#print axioms litByte_literalOf
#print axioms litByte_lt
#print axioms literal_tables
#print axioms neLitRef_accept_iff
#print axioms packedToken_literalToken

end Zjson.ParserProof.Reference
