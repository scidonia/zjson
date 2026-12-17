/-
# Stage-1 contract: `Spec`, T5's first conjunct, and the refuted second

T5's stage-1 assumption was `StageContract doc n ep :=
ep.getD 0 0 = skipFrom (docView doc n) 0 ∧ ep.getD 1 0 = n`.  The first
conjunct is a theorem of the producer model (`spec_zero`).  The second is false
outside the one-entry class: a closed string, a container, and two scalars all
have a second real entry, so `ep.getD 1 0` is that entry and not `n`
(`not_one_eq_of_two`, with three concrete refutations).  It holds exactly when
the entry stream has at most one real entry (`entryArray_one_eq_n_iff`), which is
the literal-only class T5 actually parsed.

The replacement is therefore `Spec doc n ep := ep = entryArray doc n`: a total
relation to the pinned producer model, with the first conjunct derived and the
second neither assumed nor universal.  T5 and T14 must adopt `Spec` and drop
`StageContract`; T14's walk must keep the consumed cursor (`ep[r.k]`), not the
fixed `ep[1]`, because a one-entry document such as `truex` has the second
conjunct true while its trailing byte is exactly what the consumed cursor
rejects.  This module does not edit T5's or T14's files (neither is in this
tree); it records the successor decision here.
-/
import Zjson.ParserProof.Stage1.Filter
import Zjson.ParserProof.Agreement.Defs

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Agreement

/-! ## The replacement contract -/

/-- T5's stage-1 assumption, replaced by the producer model. -/
def Spec (doc : List Nat) (n : Nat) (ep : List Nat) : Prop := ep = entryArray doc n

theorem spec_witness (doc : List Nat) (n : Nat) : Spec doc n (entryArray doc n) := rfl
#print axioms spec_witness

/-- The model's literal is the agreement module's byte view. -/
theorem docBytes_literal_eq (doc : List Nat) (n : Nat) :
    ByteString.literal (docU8 doc n) = bytesOf (doc.take n) := rfl
#print axioms docBytes_literal_eq

/-- T5's first conjunct, universally. -/
theorem spec_zero (doc : List Nat) (n : Nat) (ep : List Nat)
    (hlen : n ≤ doc.length) (h : Spec doc n ep) :
    ep.getD 0 0 = skipFrom (ByteString.literal (docU8 doc n)) 0 := by
  rw [h]
  exact entryArray_getD_zero_eq_skipFrom doc n hlen
#print axioms spec_zero

/-! ## The second conjunct's exact extent -/

/-- At most one real entry means the second slot is the sentinel `n`. -/
private theorem getD_one_eq_of_length_le_one {L : List Nat} {n m : Nat}
    (hm1 : 1 < m) (hle : L.length ≤ 1) :
    (L ++ List.replicate m n).getD 1 0 = n := by
  cases L with
  | nil =>
      rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      rw [if_pos hm1]
      rfl
  | cons a t =>
      cases t with
      | nil =>
          rw [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            List.nil_append, List.getElem?_replicate]
          rw [if_pos (by omega)]
          rfl
      | cons b t' =>
          exact absurd hle (by simp)
#print axioms getD_one_eq_of_length_le_one

/-- Two or more real entries put a real position in the second slot. -/
private theorem getD_one_lt_of_two_le_real {L : List Nat} {n m : Nat}
    (hall : ∀ x ∈ L, x < n) (h2 : 2 ≤ L.length) :
    (L ++ List.replicate m n).getD 1 0 < n := by
  have h1 : 1 < L.length := by omega
  have hgd : (L ++ List.replicate m n).getD 1 0 = L.getD 1 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h1]
  rw [hgd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  exact hall _ (List.getElem_mem h1)
#print axioms getD_one_lt_of_two_le_real

theorem entryArray_one_eq_n_iff (doc : List Nat) (n : Nat) :
    (entryArray doc n).getD 1 0 = n ↔
      (stage1Positions (docU8 doc n)).length ≤ 1 := by
  have hLlen := stage1Positions_docU8_length_le doc n
  have hall : ∀ x ∈ stage1Positions (docU8 doc n), x < n :=
    fun x hx => stage1Positions_docU8_lt doc n hx
  constructor
  · intro h
    by_cases hle : (stage1Positions (docU8 doc n)).length ≤ 1
    · exact hle
    · exfalso
      have h2 : 2 ≤ (stage1Positions (docU8 doc n)).length := by omega
      have hlt : (entryArray doc n).getD 1 0 < n := by
        unfold entryArray entryArrayOf
        exact getD_one_lt_of_two_le_real hall h2
      omega
  · intro hle
    unfold entryArray entryArrayOf
    apply getD_one_eq_of_length_le_one (n := n)
    · omega
    · exact hle
#print axioms entryArray_one_eq_n_iff

theorem not_one_eq_of_two (doc : List Nat) (n : Nat)
    (h : 2 ≤ (stage1Positions (docU8 doc n)).length) :
    (entryArray doc n).getD 1 0 ≠ n := by
  intro heq
  have hle := (entryArray_one_eq_n_iff doc n).mp heq
  omega
#print axioms not_one_eq_of_two

/-! ## The refutations and the positive controls -/

theorem stageContract_second_refuted_closedString :
    (entryArray [0x22, 0x61, 0x62, 0x63, 0x22] 5).getD 1 0 ≠ 5 := by
  decide
#print axioms stageContract_second_refuted_closedString

theorem stageContract_second_refuted_array :
    (entryArray [0x5B, 0x30, 0x5D] 3).getD 1 0 ≠ 3 := by
  decide
#print axioms stageContract_second_refuted_array

theorem stageContract_second_refuted_twoScalars :
    (entryArray [0x31, 0x20, 0x32] 3).getD 1 0 ≠ 3 := by
  decide
#print axioms stageContract_second_refuted_twoScalars

theorem stageContract_second_true_literal :
    (entryArray [0x74, 0x72, 0x75, 0x65] 4).getD 1 0 = 4 := by
  decide
#print axioms stageContract_second_true_literal

theorem stageContract_second_true_truncated :
    (entryArray [0x74, 0x72, 0x75] 3).getD 1 0 = 3 := by
  decide
#print axioms stageContract_second_true_truncated

theorem stageContract_second_true_trailing :
    (entryArray [0x74, 0x72, 0x75, 0x65, 0x78] 5).getD 1 0 = 5 := by
  decide
#print axioms stageContract_second_true_trailing

theorem stageContract_second_true_empty :
    (entryArray [] 0).getD 1 0 = 0 := by
  decide
#print axioms stageContract_second_true_empty

theorem stageContract_second_true_spaces :
    (entryArray [0x20, 0x20] 2).getD 1 0 = 2 := by
  decide
#print axioms stageContract_second_true_spaces

end Zjson.ParserProof.Stage1
