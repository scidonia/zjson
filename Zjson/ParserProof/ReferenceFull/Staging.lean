/-
# Staging wrappers over the stage-1 producer model

This module re-exports the machine-independent stage-1 facts under stable
names: the Stage1 `Spec` definition is imported, and
the entry-array length/sentinel/staging-link facts, the root skip, and the four
successor rows (delimiter, closing quote, scalar, opening quote) are
re-exported. Nothing here mentions a machine fuel or `walkFull`.
-/
import Zjson.ParserProof.Stage1.Successors
import Zjson.ParserProof.Stage1.ScalarSuccessor
import Zjson.ParserProof.Stage1.QuoteOpen
import Zjson.ParserProof.Stage1.StageContract

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Stage1

/-! ## The root and the entry array -/

/-- The root entry is the whitespace skip from `0`. -/
theorem staging_root_skip {doc : List Nat} {n : Nat} (hlen : n ≤ doc.length) :
    (entryArray doc n).getD 0 0 = skipFrom (ByteString.literal (docU8 doc n)) 0 :=
  entryArray_getD_zero_eq_skipFrom doc n hlen

/-- The producer entry array has exactly `n + 8` slots. -/
theorem staging_ep_length (doc : List Nat) (n : Nat) :
    (entryArray doc n).length = n + 8 :=
  entryArray_length doc n

/-- Past the real entries, the sentinel is `n`. -/
theorem staging_sentinel (doc : List Nat) (n k d : Nat)
    (hk : (stage1Positions (docU8 doc n)).length ≤ k) (hkn : k < n + 8) :
    (entryArray doc n).getD k d = n :=
  entryArray_sentinel_default doc n k d hk hkn

/-- The staged dispatcher's staging link. -/
theorem staging_link (doc : List Nat) (n k : Nat)
    (hk : k + 1 < (entryArray doc n).length) :
    Stage1.StagingLink n (entryArray doc n) k :=
  entryArray_stagingLink doc n k hk

/-! ## Successor rows -/

/-- After a delimiter entry the next entry is the whitespace skip. -/
theorem staging_succ_delim (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hdelim : IsDelimB (alignByte (docU8 doc n) p) = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n)) (p + 1) :=
  entryArray_succ_of_delim doc n k p hlen hk hp hdelim

/-- After a closing quote the next entry is the whitespace skip. -/
theorem staging_succ_quoteClose (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hquote : IsQuoteB (alignByte (docU8 doc n) p) = true)
    (hinside : (alignCarry (docU8 doc n) p).inside = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n)) (p + 1) :=
  entryArray_succ_of_quoteClose doc n k p hlen hk hp hquote hinside

/-- After a scalar entry the next entry is the whitespace skip from the scalar
run's end. -/
theorem staging_succ_scalar (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hscalar : docScalar (docU8 doc n) p = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n))
          (scalarRunEnd (docU8 doc n) p) :=
  entryArray_succ_of_scalar doc n k p hlen hk hp hscalar

/-- After an opening quote the next entry is strictly past `p`: the first
conjunct of the stage-1 quote-open row. The no-entry-between and closing-quote
conjuncts remain in `Stage1`; this wrapper proves only `p < q` for
`q = epAt (entryArray doc n) n (k + 1)`. -/
theorem staging_succ_quoteOpen (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hquote : IsQuoteB (alignByte (docU8 doc n) p) = true)
    (houtside : (alignCarry (docU8 doc n) p).inside = false) :
    let q := epAt (entryArray doc n) n (k + 1)
    p < q := by
  simpa only using (entryArray_succ_of_quoteOpen doc n k p hlen hk hp hquote houtside).1

/-! ## Concrete successor witnesses -/

/-- Delimiter row on `[1]`: the next entry after the opening bracket is the
skip from `1`. -/
theorem staging_witness_delim :
    epAt (entryArray [0x5B, 0x31, 0x5D] 3) 3 1 =
      skipFrom (ByteString.literal (docU8 [0x5B, 0x31, 0x5D] 3)) 1 := by
  have hlen : 3 ≤ ([0x5B, 0x31, 0x5D] : List Nat).length := by decide
  have hk : (0 : Nat) < (stage1Positions (docU8 [0x5B, 0x31, 0x5D] 3)).length := by
    decide +kernel
  have hp : ((stage1Positions (docU8 [0x5B, 0x31, 0x5D] 3)))[0]'hk = 0 := by
    have hgd : ((stage1Positions (docU8 [0x5B, 0x31, 0x5D] 3))).getD 0 0 = 0 := by decide +kernel
    have h1 : ((stage1Positions (docU8 [0x5B, 0x31, 0x5D] 3))).getD 0 0 = ((stage1Positions (docU8 [0x5B, 0x31, 0x5D] 3)))[0]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    exact h1.symm.trans hgd
  have hdelim : IsDelimB (alignByte (docU8 [0x5B, 0x31, 0x5D] 3) 0) = true := by
    decide +kernel
  simpa using staging_succ_delim (doc := [0x5B, 0x31, 0x5D]) (n := 3) (k := 0) (p := 0)
    hlen hk hp hdelim

/-- Closing-quote row on `"abc"`: the next entry after the closing quote is the
skip from `5`. -/
theorem staging_witness_quoteClose :
    epAt (entryArray [0x22, 0x61, 0x62, 0x63, 0x22] 5) 5 2 =
      skipFrom (ByteString.literal (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)) 5 := by
  have hlen : 5 ≤ ([0x22, 0x61, 0x62, 0x63, 0x22] : List Nat).length := by decide
  have hk : (1 : Nat) < (stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)).length := by
    decide +kernel
  have hp : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)))[1]'hk = 4 := by
    have hgd : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5))).getD 1 0 = 4 := by decide +kernel
    have h1 : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5))).getD 1 0 = ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)))[1]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    exact h1.symm.trans hgd
  have hquote : IsQuoteB (alignByte (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5) 4) = true := by
    decide +kernel
  have hinside : (alignCarry (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5) 4).inside = true := by
    decide +kernel
  simpa using staging_succ_quoteClose (doc := [0x22, 0x61, 0x62, 0x63, 0x22]) (n := 5)
    (k := 1) (p := 4) hlen hk hp hquote hinside

/-- Scalar row on `11`: the next entry after the scalar run is the skip from its
run end. -/
theorem staging_witness_scalar :
    epAt (entryArray [0x31, 0x31] 2) 2 1 =
      skipFrom (ByteString.literal (docU8 [0x31, 0x31] 2))
        (scalarRunEnd (docU8 [0x31, 0x31] 2) 0) := by
  have hlen : 2 ≤ ([0x31, 0x31] : List Nat).length := by decide
  have hk : (0 : Nat) < (stage1Positions (docU8 [0x31, 0x31] 2)).length := by
    decide +kernel
  have hp : ((stage1Positions (docU8 [0x31, 0x31] 2)))[0]'hk = 0 := by
    have hgd : ((stage1Positions (docU8 [0x31, 0x31] 2))).getD 0 0 = 0 := by decide +kernel
    have h1 : ((stage1Positions (docU8 [0x31, 0x31] 2))).getD 0 0 = ((stage1Positions (docU8 [0x31, 0x31] 2)))[0]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    exact h1.symm.trans hgd
  have hscalar : docScalar (docU8 [0x31, 0x31] 2) 0 = true := by
    decide +kernel
  simpa using staging_succ_scalar (doc := [0x31, 0x31]) (n := 2) (k := 0) (p := 0)
    hlen hk hp hscalar

/-- Opening-quote row on `"abc"`: the closing quote is strictly past the opening
quote. -/
theorem staging_witness_quoteOpen :
    (0 : Nat) < epAt (entryArray [0x22, 0x61, 0x62, 0x63, 0x22] 5) 5 1 := by
  have hlen : 5 ≤ ([0x22, 0x61, 0x62, 0x63, 0x22] : List Nat).length := by decide
  have hk : (0 : Nat) < (stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)).length := by
    decide +kernel
  have hp : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)))[0]'hk = 0 := by
    have hgd : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5))).getD 0 0 = 0 := by decide +kernel
    have h1 : ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5))).getD 0 0 = ((stage1Positions (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5)))[0]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    exact h1.symm.trans hgd
  have hquote : IsQuoteB (alignByte (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5) 0) = true := by
    decide +kernel
  have houtside : (alignCarry (docU8 [0x22, 0x61, 0x62, 0x63, 0x22] 5) 0).inside = false := by
    decide +kernel
  simpa using staging_succ_quoteOpen (doc := [0x22, 0x61, 0x62, 0x63, 0x22]) (n := 5)
    (k := 0) (p := 0) hlen hk hp hquote houtside

#print axioms staging_root_skip
#print axioms staging_ep_length
#print axioms staging_sentinel
#print axioms staging_link
#print axioms staging_succ_delim
#print axioms staging_succ_quoteClose
#print axioms staging_succ_scalar
#print axioms staging_succ_quoteOpen
#print axioms staging_witness_delim
#print axioms staging_witness_quoteClose
#print axioms staging_witness_scalar
#print axioms staging_witness_quoteOpen

end Zjson.ParserProof.ReferenceFull
