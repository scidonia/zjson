/-
# Entry-cursor alignment: the model's staged successor on the covered domain

`CoveredPre` fixes the entry array to the producer model (`Stage1.Spec`) and the
document's logical length.  On that domain, when the model's `epAt` read is
below the logical length it is a real stage-1 entry (`epAt_index_real`), and
the next entry is the stage-1 successor at the reference cursor:

* a delimiter resumes one past itself,
* a closing quote resumes one past itself,
* a scalar resumes at the whitespace skip of its run end,
* an opening quote spans its body: the next entry is strictly later, no entry
  lies between, and it is either the end of input or the body's closing quote.

The reference view is `docView` (`bytesOf (doc.take n)`), which is the byte
string the producer model reads (`Stage1.docBytes_literal_eq`).
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ModelFull.Containers
import Zjson.ParserProof.Stage1.Successors
import Zjson.ParserProof.Stage1.ScalarSuccessor
import Zjson.ParserProof.Stage1.QuoteOpen

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1

/-! ## The model's entry read against the producer -/

/-- In range, the model's staged read is the entry array's element. -/
theorem epAt_eq_getD {base : PhaseInput} {k : Nat} (hk : k < base.ep.length) :
    ModelFull.epAt base k = base.ep.getD k base.n := by
  rw [ModelFull.epAt_of_lt hk]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- Under `CoveredPre`, a real entry below the logical length indexes the
stage-1 position list, and its value there is its position. -/
theorem epAt_index_real {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n) :
    k < (stage1Positions (docU8 s.doc i.base.n)).length ∧
      (stage1Positions (docU8 s.doc i.base.n)).getD k 0 = p := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hLle := stage1Positions_docU8_length_le s.doc i.base.n
  by_cases hklt : k < i.base.ep.length
  · have hkn : k < i.base.n + 8 := by
      have hh := hklt
      rw [hspec, entryArray_length] at hh
      exact hh
    by_cases hkL : k < (stage1Positions (docU8 s.doc i.base.n)).length
    · refine ⟨hkL, ?_⟩
      have hval : (entryArray s.doc i.base.n).getD k 0 =
          (stage1Positions (docU8 s.doc i.base.n)).getD k 0 :=
        entryArray_getD_real s.doc i.base.n k hkL
      rw [ModelFull.epAt_of_lt hklt, hspec, hval] at hk
      exact hk
    · have hge : (stage1Positions (docU8 s.doc i.base.n)).length ≤ k := Nat.le_of_not_lt hkL
      have hsent : (entryArray s.doc i.base.n).getD k 0 = i.base.n :=
        entryArray_sentinel s.doc i.base.n k hge hkn
      rw [ModelFull.epAt_of_lt hklt, hspec, hsent] at hk
      omega
  · have hge : i.base.ep.length ≤ k := Nat.le_of_not_lt hklt
    rw [ModelFull.epAt_of_ge hge] at hk
    omega

/-- The value at that index, in the `getElem` form the stage-1 successors take. -/
theorem epAt_index_val {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hL : k < (stage1Positions (docU8 s.doc i.base.n)).length) :
    (stage1Positions (docU8 s.doc i.base.n))[k]'hL = p := by
  have hreal := (epAt_index_real h hk hp).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] at hreal
  simpa using hreal

/-! ## The four successor rows -/

/-- A delimiter entry: the next entry is the skip one past the delimiter. -/
theorem epAt_succ_of_delim {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) p) = true) :
    ModelFull.epAt i.base (k + 1) =
      skipFrom (docView s.doc i.base.n) (p + 1) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hlen := coveredPre_docLen h
  have hL := (epAt_index_real h hk hp).1
  have hv := epAt_index_val h hk hp hL
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  exact entryArray_succ_of_delim s.doc i.base.n k p hlen hL hv hdelim

/-- A closing-quote entry: the next entry is the skip one past the quote. -/
theorem epAt_succ_of_quoteClose {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hquote : IsQuoteB (alignByte (docU8 s.doc i.base.n) p) = true)
    (hinside : (alignCarry (docU8 s.doc i.base.n) p).inside = true) :
    ModelFull.epAt i.base (k + 1) =
      skipFrom (docView s.doc i.base.n) (p + 1) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hlen := coveredPre_docLen h
  have hL := (epAt_index_real h hk hp).1
  have hv := epAt_index_val h hk hp hL
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  exact entryArray_succ_of_quoteClose s.doc i.base.n k p hlen hL hv hquote hinside

/-- A scalar entry: the next entry is the skip of the scalar run's end. -/
theorem epAt_succ_of_scalar {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hscalar : docScalar (docU8 s.doc i.base.n) p = true) :
    ModelFull.epAt i.base (k + 1) =
      skipFrom (docView s.doc i.base.n)
        (scalarRunEnd (docU8 s.doc i.base.n) p) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hlen := coveredPre_docLen h
  have hL := (epAt_index_real h hk hp).1
  have hv := epAt_index_val h hk hp hL
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  exact entryArray_succ_of_scalar s.doc i.base.n k p hlen hL hv hscalar

/-- An opening-quote entry: the next entry is strictly later, no entry lies
between, and it is the end of input or the body's closing quote. -/
theorem epAt_succ_of_quoteOpen {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hquote : IsQuoteB (alignByte (docU8 s.doc i.base.n) p) = true)
    (houtside : (alignCarry (docU8 s.doc i.base.n) p).inside = false) :
    p < ModelFull.epAt i.base (k + 1) ∧
      (∀ j, p < j → j < ModelFull.epAt i.base (k + 1) →
        docEntry (docU8 s.doc i.base.n) j = false) ∧
      (ModelFull.epAt i.base (k + 1) = i.base.n ∨
        (IsQuoteB (alignByte (docU8 s.doc i.base.n) (ModelFull.epAt i.base (k + 1))) = true ∧
          docEntry (docU8 s.doc i.base.n) (ModelFull.epAt i.base (k + 1)) = true ∧
          (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base (k + 1))).inside = true)) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hlen := coveredPre_docLen h
  have hL := (epAt_index_real h hk hp).1
  have hv := epAt_index_val h hk hp hL
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  exact entryArray_succ_of_quoteOpen s.doc i.base.n k p hlen hL hv hquote houtside

end Zjson.ParserProof.ReferenceFull

#print axioms Zjson.ParserProof.ReferenceFull.epAt_eq_getD
#print axioms Zjson.ParserProof.ReferenceFull.epAt_index_real
#print axioms Zjson.ParserProof.ReferenceFull.epAt_index_val
#print axioms Zjson.ParserProof.ReferenceFull.epAt_succ_of_delim
#print axioms Zjson.ParserProof.ReferenceFull.epAt_succ_of_quoteClose
#print axioms Zjson.ParserProof.ReferenceFull.epAt_succ_of_scalar
#print axioms Zjson.ParserProof.ReferenceFull.epAt_succ_of_quoteOpen
