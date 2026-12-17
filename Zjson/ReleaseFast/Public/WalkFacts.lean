/-
# Shared walk facts

The index and byte facts the ReleaseFast walk proof reads at both entry cursors:
the document-byte view and the staged entry array, the quote and backslash
predicates at an aligned byte, the escape-run parity after one or two bytes, and
the identification of the model entry cursor with the stage-1 entry position.

The declarations are the ones the branch derivation, the walk repair and the walk
geometry share.  The file is a leaf in the `Public` namespace: it imports nothing
from `Zjson.ReleaseFast.Body` and nothing from another `Public` module.
-/
import LeanLLVM.JSON.ScanBlock
import Zjson.ParserProof.ModelFull.Containers
import Zjson.ParserProof.Reference.Bytes
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Stage1.Filter
import Zjson.ParserProof.Stage1.Successors
import Zjson.ReleaseFast.Staging.Entry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Stage1
open Zjson.ReleaseFast.Staging

/-! ## Document-byte alignment -/

theorem docU8_getD {doc : List Nat} {n j : Nat} (hn : n ≤ doc.length) (hj : j < n) :
    (docU8 doc n).getD j 0 = UInt8.ofNat (doc.getD j 0) := by
  rw [List.getD_eq_getElem?_getD]
  unfold docU8
  have hj' : j < doc.length := by omega
  rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega : j < n),
    List.getElem?_eq_getElem hj']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

theorem alignByte_docU8 {doc : List Nat} {n j : Nat} (hn : n ≤ doc.length) (hj : j < n) :
    alignByte (docU8 doc n) j = UInt8.ofNat (doc.getD j 0) := by
  rw [alignByte_of_lt (bs := docU8 doc n) (j := j), docU8_getD hn hj]
  rw [docU8_length_eq doc n hn]
  exact hj

/-! ## Quote-byte alignment -/

theorem isQuoteB_alignByte_of_doc {doc : List Nat} {n j : Nat}
    (hn : n ≤ doc.length) (hj : j < n) (hb : doc.getD j 0 < 256) :
    IsQuoteB (alignByte (docU8 doc n) j) = true ↔ doc.getD j 0 = 0x22 := by
  rw [alignByte_docU8 hn hj]
  constructor
  · intro h
    have hq : UInt8.ofNat (doc.getD j 0) = (0x22 : UInt8) := of_decide_eq_true h
    have hq' : UInt8.ofNat (doc.getD j 0) = UInt8.ofNat 0x22 := by simpa using hq
    exact (Zjson.ParserProof.Reference.ofNat_eq_iff hb (by decide)).mp hq'
  · intro h
    rw [h]
    decide

/-! ## Odd-run after a non-backslash -/

theorem oddRun_succ_false_of_not_backslash {bs : List UInt8} {r : Nat}
    (hr : r < bs.length) (hb : IsBackslashB (alignByte bs r) = false) :
    (alignCarry bs (r + 1)).oddRun = false := by
  rw [alignCarry_succ bs hr]
  simp [Refinement.JsonScanSpec.classStep, hb]

/-! ## Odd-run after a backslash pair -/

theorem oddRun_add_two_false_of_backslash {bs : List UInt8} {r : Nat}
    (hr : r + 1 < bs.length)
    (hodd : (alignCarry bs r).oddRun = false)
    (hb : IsBackslashB (alignByte bs r) = true) :
    (alignCarry bs (r + 2)).oddRun = false := by
  have hstep1 : alignCarry bs (r + 1) =
      Refinement.JsonScanSpec.classStep (alignCarry bs r) (alignByte bs r) :=
    alignCarry_succ bs (by omega)
  rw [show r + 2 = (r + 1) + 1 by omega,
    alignCarry_succ bs (j := r + 1) (by omega), hstep1]
  simp [Refinement.JsonScanSpec.classStep, hb, hodd]

/-! ## Model entry position is the stage-1 entry position -/

theorem modelEpAt_eq_stage1_epAt (st : Staged) (k : Nat) :
    ModelFull.epAt (stagedBase st) k = Stage1.epAt st.ep st.n k := by
  by_cases hk : k < st.ep.length
  · unfold ModelFull.epAt Stage1.epAt stagedBase
    rw [ite_eq_left hk]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · unfold ModelFull.epAt Stage1.epAt stagedBase
    rw [ite_eq_right hk]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

/-! ## Entry-array cursor is the stage-1 position list -/

theorem entryArray_epAt_eq_stage1 (doc : List Nat) (n k : Nat)
    (hdoc : doc.length = n) :
    Stage1.epAt (entryArray doc n) n k =
      (stage1Positions (docU8 doc n)).getD k n := by
  have hlen : n ≤ doc.length := by omega
  by_cases hk : k < (entryArray doc n).length
  · have hk8 : k < n + 8 := by
      rw [← entryArray_length]
      exact hk
    have h := entryArray_epAt_eq_getD_length doc n k hlen hk8
    have hbs : (docU8 doc n).length = n := docU8_length_eq doc n hlen
    simpa [Stage1.epAt, hbs] using h
  · have hge : (entryArray doc n).length ≤ k := Nat.le_of_not_lt hk
    have hge8 : n + 8 ≤ k := by
      rw [← entryArray_length]
      exact hge
    have hgeS : (stage1Positions (docU8 doc n)).length ≤ k := by
      have := stage1Positions_docU8_length_le doc n
      omega
    unfold Stage1.epAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hgeS]

/-! ## Axiom report -/

#print axioms docU8_getD
#print axioms alignByte_docU8
#print axioms isQuoteB_alignByte_of_doc
#print axioms oddRun_succ_false_of_not_backslash
#print axioms oddRun_add_two_false_of_backslash
#print axioms modelEpAt_eq_stage1_epAt
#print axioms entryArray_epAt_eq_stage1

end Zjson.ReleaseFast.Public
