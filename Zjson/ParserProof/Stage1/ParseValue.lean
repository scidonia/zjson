/-
# Stage-1 dispatch: the staging link and the `valueAtToken` branch

The staged parse dispatcher `parseValueAtCore` tests, before it calls the
first-byte dispatch, that the cursor is in bounds, that the next entry fits the
document, and that the consumed entry precedes the next (or is the sentinel).
This module shows the model's entry array satisfies that guard at every
in-bounds cursor, so the dispatcher takes the `valueAtToken` branch rather than
the staging rejection.

`ParseInput`, `ValueInput`, and `EntryInput` are
`Zjson/ParserProof/Core/Phases.lean`'s records; `parseValueAtCore`,
`parseCore_val`, `valueInputAt`, and `rootParseInput` are
`Zjson/ParserProof/Agreement/ContractEntry.lean`'s read-only T2 vocabulary;
this module adds no theorem about the compiled Zig body.
-/
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Agreement.ContractEntry

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement

/-- The model entry array discharges the caller's `n + 8` slot precondition. -/
theorem entryArray_phasePre_epLen {doc : List Nat} {n : Nat} {ep : List Nat}
    (h : ep = entryArray doc n) : n + 8 ≤ ep.length := by
  rw [h]
  exact entryArray_epLen doc n
#print axioms entryArray_phasePre_epLen

/-- The dispatcher's staging-link guard, in the model array, at every in-bounds
cursor. -/
theorem stagingLink_of_entryArray (i : ParseInput) (s : PhaseState)
    (h : i.base.ep = entryArray s.doc i.base.n)
    (hk : i.k + 1 < i.base.ep.length) :
    i.k + 1 < i.base.ep.length ∧ i.base.ep.getD (i.k + 1) 0 ≤ i.base.n ∧
      (i.base.ep.getD i.k 0 < i.base.ep.getD (i.k + 1) 0 ∨
        i.base.n ≤ i.base.ep.getD i.k 0) := by
  rw [h] at hk ⊢
  exact entryArray_stagingLink _ _ _ hk
#print axioms stagingLink_of_entryArray

/-- The dispatcher takes the `valueAtToken` branch on the model entry array. -/
theorem parseCore_val_of_entryArray (i : ParseInput) (s : PhaseState)
    (h : i.base.ep = entryArray s.doc i.base.n)
    (hk : i.k + 1 < i.base.ep.length) :
    (parseValueAtCore i s).val = (valueAtTokenM (valueInputAt i) s).val := by
  have hlink := stagingLink_of_entryArray i s h hk
  have hpeek : (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
      ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
        i.base.n ≤ (peekEp i.base i.k).val) := by
    simpa [peekEp] using hlink.2
  rw [parseCore_val]
  rw [ite_eq_left ⟨hk, hpeek⟩]
#print axioms parseCore_val_of_entryArray

/-- The root parse dispatches to `valueAtToken` on the model entry array. -/
theorem rootParse_dispatches_of_entryArray (i : EntryInput) (s : PhaseState)
    (h : i.base.ep = entryArray s.doc i.base.n) :
    (parseValueAtCore (rootParseInput i) s).val =
      (valueAtTokenM (valueInputAt (rootParseInput i)) s).val := by
  have hlen : (entryArray s.doc i.base.n).length = i.base.n + 8 :=
    entryArray_length _ _
  have hk : (rootParseInput i).k + 1 < (rootParseInput i).base.ep.length := by
    show 0 + 1 < i.base.ep.length
    rw [h, hlen]
    omega
  exact parseCore_val_of_entryArray (rootParseInput i) s
    (by simpa [rootParseInput] using h) hk
#print axioms rootParse_dispatches_of_entryArray

end Zjson.ParserProof.Stage1
