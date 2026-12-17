/-
# The clean-or-refusal body split

On a staged body whose read spans are terminated and whose bodies are valid
UTF-8 (`StagedBodyClean`), every read entry's policy body step either equals the
existing model body step with the reference verdict relation holding, or refuses
with the recorded tape pair and the separate internal sink-abort offset while the
reference scan refuses the span.

On the skipping path the no-noncharacter fact is derived from the explicit
staging field `anyHi = false` and the named prefilter soundness
`StagedPrefilterSound`, never from escape-freedom or from a model verdict.
-/
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Body.Oracle
import Zjson.ReleaseFast.Body.Policy
import Zjson.ReleaseFast.Policy.Refusal
import Zjson.ReleaseFast.Policy.Adapter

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
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Pin

/-- The narrowed body premise: terminated raw spans and a UTF-8-valid body, with
no noncharacter field. -/
structure StagedBodyClean (st : Staged) : Prop where
  span : StagedBodySpan st
  utf8 : StagedBodyUtf8 st

/-- The body span's opening position at entry `k`. -/
def StagedBodyQuote (st : Staged) (k : Nat) : Nat :=
  ModelFull.epAt (stagedBase st) k

/-- The body span's closing position at entry `k`. -/
def StagedBodyClose (st : Staged) (k : Nat) : Nat :=
  ModelFull.epAt (stagedBase st) (k + 1)

/-- The policy body step on a clean read entry: it is the existing model body
step, and the span agrees with the reference at the verdict level. -/
def StagedBodyStepAgrees (st : Staged) (k : Nat) : Prop :=
  policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
      (stagedState st) =
    stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
      (stagedState st) ∧
  ReferenceFull.BodyVerdictAt st.doc st.n (StagedBodyQuote st k) (StagedBodyClose st k)

/-- The policy body step on a refusing read entry: the model accepts the body,
the policy scan flags a noncharacter at body-relative offset `at`, the step
aborts with the tape refusal pair `(noncharacter, quote+1+at)` and the separate
internal sink-abort offset `quote+1`, and the reference scan refuses the span. -/
def StagedBodyStepRefuses (st : Staged) (k : Nat) : Prop :=
  ModelFull.bodyVerdict st.doc (StagedBodyQuote st k) (StagedBodyClose st k) = none ∧
  ∃ («at» : Nat) (sur : Bool) (surIdx : Nat),
    policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k) =
        ⟨true, sur, «at», surIdx⟩ ∧
    policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st) =
      abortOut (stagedState st) k (StagedBodyQuote st k + 1 + «at»)
        (StagedBodyQuote st k + 1) ∧
    (policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st)).state.error =
      some ⟨.aborted, .sinkAbort, StagedBodyQuote st k + 1⟩ ∧
    (policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st)).state.refusal =
      some ⟨TAPE_REJECT_NONCHARACTER, StagedBodyQuote st k + 1 + «at»⟩ ∧
    ∃ e : ScanError, scanCharsEnd (StringBody.docView st.doc st.n)
      (StagedBodyQuote st k + 1) 0 = .error e

/-- The narrowed premise plus the no-noncharacter fact recovers the old
premise. -/
theorem stagedBodySafe_of_stagedBodyClean {st : Staged} (h : StagedBodyClean st)
    (hnc : StagedBodyNoNoncharacter st) : StagedBodySafe st :=
  ⟨h.span, h.utf8, hnc⟩

/-- The skip-path guard yields the no-noncharacter fact: the named prefilter
soundness applied to `anyHi = false`, with no verdict or escape fact. -/
theorem stagedBodyNoNoncharacter_of_skip {st : Staged}
    (hpref : StagedPrefilterSound st) (hany : st.anyHi = false) :
    StagedBodyNoNoncharacter st :=
  hpref hany

/-- `anyHi = false` dispatches to `.empty` or `.nopol`, never `.pol`. -/
theorem staged_dispatch_skip {a : AdapterInput} {st : Staged}
    (hrun : StageRun a (.staged st)) (hany : st.anyHi = false) :
    dispatchArm st.nxp st.anyHi = .empty ∨ dispatchArm st.nxp st.anyHi = .nopol := by
  by_cases hz : st.nxp = 0
  · exact Or.inl (staged_dispatch_empty hrun hz hany)
  · exact Or.inr (staged_dispatch_nopol hrun hz hany)

/-- On a raw span whose model body verdict is `some`, the reference scan is an
error, so `BodyVerdictAt` holds on the rejecting side too. -/
theorem bodyVerdictAt_of_rawSpanOk_reject {doc : List Nat} {n quote close : Nat}
    {reason : LoadsReason} {off : Nat}
    (hspan : RawSpanOk doc n quote close)
    (hb : ModelFull.bodyVerdict doc quote close = some (reason, off)) :
    ReferenceFull.BodyVerdictAt doc n quote close := by
  have hspanKeep := hspan
  obtain ⟨-, -, hclosen, hlen, -⟩ := hspan
  have hsbne : StringBody.bodyVerdict doc quote close ≠ none := by
    intro h
    have hmodel : ModelFull.bodyVerdict doc quote close = none :=
      (model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk hspanKeep).mpr h
    rw [hmodel] at hb
    exact absurd hb (by simp)
  have hbytes : ∀ j, j < n → doc.getD j 0 < 256 := hspanKeep.2.2.2.2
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
  have hrawne : rawVerdict doc quote close ≠ none := by
    intro h
    have hcomp :=
      (rawVerdictFrom_none_iff_components (bodyList doc quote close) (quote + 1) hbytes').mp
        (by simpa [rawVerdict] using h)
    exact hsbne hcomp.1
  obtain ⟨e, hsc⟩ := (rawVerdict_reject_iff_scanCharsEnd_error hspanKeep).mp hrawne
  have hsc' : scanCharsEnd (ReferenceFull.docView doc n) (quote + 1) 0 = .error e := by
    simpa [StringBody.docView, ReferenceFull.docView] using hsc
  unfold ReferenceFull.BodyVerdictAt
  rw [if_pos hclosen, hsc']
  exact ⟨reason, off, hb⟩

/-- **The per-entry clean-or-refusal split.** On a clean staged body, every read
entry's policy body step either equals the existing model body step with the
verdict relation holding, or refuses with the recorded pair while the reference
refuses the span. -/
theorem stagedBody_step_split {st : Staged} (hclean : StagedBodyClean st)
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22) :
    StagedBodyStepAgrees st k ∨ StagedBodyStepRefuses st k := by
  have hspan : RawSpanOk st.doc st.n (StagedBodyQuote st k) (StagedBodyClose st k) :=
    hclean.span.spanOk k hk hcarry hquote
  have hutf : utf8Ok (bodyList st.doc (StagedBodyQuote st k) (StagedBodyClose st k)) = true :=
    hclean.utf8 k hk hcarry hquote
  have hpos : StagedBodyClose st k < st.n := hspan.2.2.1
  cases hb : ModelFull.bodyVerdict st.doc (StagedBodyQuote st k) (StagedBodyClose st k) with
  | none =>
      by_cases hflag :
          (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = true
      · have hnc :
            (twBodyScan (bodyList st.doc (StagedBodyQuote st k)
              (StagedBodyClose st k))).nonchar = true := hflag
        refine Or.inr ⟨hb, ?_⟩
        generalize hscanEq :
          policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k) = sc
        cases sc with
        | mk nf sf ncv sv =>
            have hnf : nf = true := by
              have h := hflag
              rw [hscanEq] at h
              exact h
            subst hnf
            refine ⟨ncv, sf, sv, rfl, ?_, ?_, ?_, ?_⟩
            · exact policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq
            · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq]
              simp [abortOut]
            · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq]
              simp [abortOut]
            · exact policy_noncharacter_refuses hspan hnc
      · have hnc :
            (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = false := by
          cases h : (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar
          · rfl
          · exact absurd h hflag
        exact Or.inl ⟨policyBodyFull_of_clean (base := stagedBase st) (s := stagedState st)
          hspan hb hnc, bodyVerdictAt_of_rawSpanOk_safe hspan hutf hnc⟩
  | some x =>
      obtain ⟨reason, off⟩ := x
      refine Or.inl ⟨?_, ?_⟩
      · rw [policyBodyFull_of_invalid (base := stagedBase st) (s := stagedState st) hspan hb,
          stringCore_of_invalidBody (base := stagedBase st) (s := stagedState st)
            (p := StagedBodyQuote st k) hpos hb]
      · exact bodyVerdictAt_of_rawSpanOk_reject hspan hb

/-- Under `st.anyHi = true` the scored pol arm's body step is definitionally the
policy body step. -/
theorem stagedBody_pol_step {st : Staged} (hany : st.anyHi = true) (k : Nat) :
    policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
        (stagedState st) := by
  simp [policyArmBody, stagedCfgPol, hany]

end Zjson.ReleaseFast.Body
