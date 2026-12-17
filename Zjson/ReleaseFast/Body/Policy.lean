/-
# The policy scan against the reference

The pinned validate-only body scans the source span on the policy instance with
`any_hi` set and aborts when it reports a noncharacter. This module proves the
reference side of that abort: on a raw span, a policy noncharacter flag means
the reference scanner refuses the span.

The model's body verdict is not claimed to reject here. `ModelFull.bodyVerdict`
accepts a raw noncharacter, which is the named model/reference disagreement;
`Fixtures.lean` pins it.
-/
import Zjson.ReleaseFast.Body.Basic
import Zjson.ParserProof.StringBytes.RawOracle
import Zjson.ParserProof.StringBytes.RawBridge
import Zjson.ParserProof.ReferenceFull.Defs

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes

/-- **The pol policy-scan case against the reference.** On a raw span, a policy
noncharacter flag means the reference scanner refuses the span. -/
theorem policy_noncharacter_refuses {doc : List Nat} {n quote close : Nat}
    (hspan : RawSpanOk doc n quote close)
    (hnc : (twBodyScan (bodyList doc quote close)).nonchar = true) :
    ∃ e : ScanError,
      scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .error e := by
  have hspanKeep := hspan
  obtain ⟨-, -, hclosen, hlen, hbytes⟩ := hspan
  cases hsc : scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 with
  | error e => exact ⟨e, rfl⟩
  | ok p =>
    exfalso
    obtain ⟨cs, stop⟩ := p
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    have hstop := rawVerdict_scanCharsFrom_span_stop hspanKeep cs rest hfrom
    have hbs : (StringBody.docView doc n).size = n := docView_size hlen
    have hstopv : stop.val = close + 1 := by
      apply drop_index_eq stop.property (by omega)
      rw [hdrop, hstop]
    have hraw : rawVerdict doc quote close = none :=
      (rawVerdict_accept_iff_scanCharsEnd hspanKeep).mpr ⟨cs, stop, hsc, hstopv⟩
    have hbytes' : ∀ j, j < (bodyList doc quote close).length →
        (bodyList doc quote close).getD j 0 < 256 := by
      intro j hj
      have hlenb : (bodyList doc quote close).length = close - (quote + 1) := by
        unfold bodyList
        rw [List.length_take, List.length_drop]
        omega
      rw [bodyList_getD (by omega)]
      apply hbytes
      omega
    have hcomp :=
      (rawVerdictFrom_none_iff_components (bodyList doc quote close) (quote + 1) hbytes').mp
        (by simpa [rawVerdict] using hraw)
    have hclean : (twBodyScan (bodyList doc quote close)).nonchar = false := hcomp.2.2.1
    exact absurd hclean (by rw [hnc]; simp)

end Zjson.ReleaseFast.Body
