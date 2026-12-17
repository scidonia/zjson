/-
# The body oracle on a staged state

`ReferenceFull.BodyVerdictAt` is the verdict-level body relation: on an accepting
reference span the model's body verdict is `none` and the scan stops one past
the closing quote; on a refusing span the model's body verdict is some refusal.
On a `RawSpanOk` span whose body is valid UTF-8 and whose policy scan finds no
noncharacter, the two directions are:

* accepting: `rawVerdict` accepts, so `model_bodyVerdictAt_of_rawSpanOk_accept`
  closes;
* refusing: if the model's body verdict were `none`, the composition of the
  validator, the UTF-8 gate and the policy scan would make `rawVerdict` accept,
  contradicting the refusing reference scan.

The second direction is exactly where the two model/reference divergences are
excluded: a raw surrogate is invalid UTF-8, and a raw noncharacter is the policy
scan's flag. Neither is a staging or policy fact in general, so they are the
named premise.
-/
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Body.Clean
import Zjson.ParserProof.StringBytes.RawOracle
import Zjson.ParserProof.StringBytes.RawBridge
import Zjson.ParserProof.ReferenceFull.BodyBridge

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging

/-- On a raw span whose body is UTF-8-valid and carries no policy noncharacter,
the reference and the model agree at the verdict level. -/
theorem bodyVerdictAt_of_rawSpanOk_safe {doc : List Nat} {n quote close : Nat}
    (hspan : RawSpanOk doc n quote close)
    (hutf : utf8Ok (bodyList doc quote close) = true)
    (hnc : (twBodyScan (bodyList doc quote close)).nonchar = false) :
    ReferenceFull.BodyVerdictAt doc n quote close := by
  have hspanKeep := hspan
  obtain ⟨-, -, hclosen, hlen, hbytes⟩ := hspan
  by_cases hraw : rawVerdict doc quote close = none
  · exact model_bodyVerdictAt_of_rawSpanOk_accept hspanKeep hraw
  · obtain ⟨e, hsc⟩ := (rawVerdict_reject_iff_scanCharsEnd_error hspanKeep).mp hraw
    unfold ReferenceFull.BodyVerdictAt
    have hsc' : scanCharsEnd (ReferenceFull.docView doc n) (quote + 1) 0 = .error e := by
      simpa [StringBody.docView, ReferenceFull.docView] using hsc
    rw [if_pos hclosen, hsc']
    by_cases hmn : ModelFull.bodyVerdict doc quote close = none
    · exfalso
      have hsb : StringBody.bodyVerdict doc quote close = none :=
        (model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk hspanKeep).mp hmn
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
        (rawVerdictFrom_none_iff_components (bodyList doc quote close) (quote + 1) hbytes').mpr
          ⟨by simpa [StringBody.bodyVerdict] using hsb, hutf, hnc,
            twBodyScan_surrogate_false_of_utf8Ok hutf⟩
      have hraw' : rawVerdict doc quote close = none := by
        simpa [rawVerdict] using hcomp
      exact hraw hraw'
    · cases hb : ModelFull.bodyVerdict doc quote close with
      | none => exact absurd hb hmn
      | some x =>
        obtain ⟨r, o⟩ := x
        exact ⟨r, o, rfl⟩

/-- One read span: the staging facts plus the body-safety premise give the
verdict relation at the entry's span. -/
theorem bodyVerdictAt_of_stagedBodySafe {st : Staged}
    (hsafe : StagedBodySafe st)
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (ModelFull.epAt
      (stagedBase st) k)).inside = false)
    (hquote : st.doc.getD (ModelFull.epAt (stagedBase st) k) 0 = 0x22) :
    ReferenceFull.BodyVerdictAt st.doc st.n
      (ModelFull.epAt (stagedBase st) k)
      (ModelFull.epAt (stagedBase st) (k + 1)) :=
  bodyVerdictAt_of_rawSpanOk_safe
    (hsafe.span.spanOk k hk hcarry hquote)
    (hsafe.utf8 k hk hcarry hquote)
    (hsafe.noncharacter k hk hcarry hquote)

/-- **The body oracle under the named premise.** Every string-opening entry the
staged walk reads carries a body whose verdict agrees with the reference. No
unconditional form is claimed: a staged raw noncharacter document refutes it. -/
theorem bodyOracle_of_stagedBodySafe {st : Staged}
    (hsafe : StagedBodySafe st) :
    ReferenceFull.BodyOracle ⟨ReferenceFull.cfgCovered, stagedBase st⟩
      (stagedState st) := by
  intro k hk hcarry hquote
  simpa [stagedBase, stagedState] using
    bodyVerdictAt_of_stagedBodySafe hsafe hk hcarry hquote

end Zjson.ReleaseFast.Body
