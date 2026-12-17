/-
# The composed public refusal at the boundary

The policy arm's body step aborts on a raw noncharacter, and the model-side
adapter renders that abort as the public `invalid`/`noncharacter` error at the
byte offset `quote + 1 + at`. This module states that composition at the
boundary: the refusal record per read entry, the channel gate that exposes only
an aborted result, the internal-vs-public distinction, the composed walk's
no-abort over the enlarged (`StagedBodyClean`/`StagedPrefilterSound`) domain,
and the composed surface itself.

The refusal is a statement about `policyArmBody` and `adapterOut`, not about
`stagedWalk`: the walk's body step is still the existing model step on every
arm, so a walk-level public refusal is not claimed here.
-/
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ReleaseFast.Safety.Alloc

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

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
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.JsonSurface.Writer (packedWord)

/-- The boundary-level policy refusal at one read entry: `StagedBodyStepRefuses`
holds, the pol arm's body step aborts with the recorded refusal pair, the
internal error cell is the separate sink abort, the model-side adapter exposure
is the public invalid result at the refusal offset, and the reference scan
refuses the span. The body-relative `ncharAt` is existential because a `Prop`
cannot project a data field. -/
def PolicyRefusalBoundary (st : Staged) (k : Nat) : Prop :=
  ∃ (ncharAt : Nat) (sur : Bool) (surIdx : Nat),
    StagedBodyStepRefuses st k ∧
    policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k) =
      ⟨true, sur, ncharAt, surIdx⟩ ∧
    policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
      abortOut (stagedState st) k (StagedBodyQuote st k + 1 + ncharAt)
        (StagedBodyQuote st k + 1) ∧
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).res =
      .aborted ∧
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).state.error =
      some ⟨.aborted, .sinkAbort, StagedBodyQuote st k + 1⟩ ∧
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).state.refusal =
      some ⟨TAPE_REJECT_NONCHARACTER, StagedBodyQuote st k + 1 + ncharAt⟩ ∧
    adapterOut
        (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k) =
      some ⟨.invalid, .noncharacter, StagedBodyQuote st k + 1 + ncharAt⟩ ∧
    (∃ e : ScanError,
      scanCharsEnd (StringBody.docView st.doc st.n) (StagedBodyQuote st k + 1) 0 = .error e) ∧
    (stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
      (stagedState st)).res ≠ .invalid

/-- The body-relative refusal offset carried by `PolicyRefusalBoundary`, read
through `Classical.choose` because the record is a `Prop`. -/
noncomputable def PolicyRefusalBoundary.ncharAt {st : Staged} {k : Nat}
    (h : PolicyRefusalBoundary st k) : Nat :=
  Classical.choose h

/-- The model body step is never the public invalid on an accepting body: on a
terminated span whose model body verdict is `none`, `stringCoreFull` returns
`.ok` or `.aborted`, never `.invalid`. -/
theorem stringCoreFull_not_invalid_of_bodyVerdict_none {base : PhaseInput}
    {s : PhaseState} {p close k : Nat}
    (hc : close < base.n) (hb : ModelFull.bodyVerdict s.doc p close = none) :
    (stringCoreFull base p close k s).res ≠ .invalid := by
  intro h
  by_cases hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true
  · simp [stringCoreFull, hc, hb, hp, okOut] at h
  · simp [stringCoreFull, hc, hb, hp, abortOut] at h

/-- The public refusal on the scanning path, with the byte offset: for every
clean staged body with `anyHi = true` and every read entry satisfying the entry
guards and `StagedBodyStepRefuses`, the pol arm's body step aborts with the
recorded pair and the model-side exposure is
`some ⟨.invalid, .noncharacter, quote + 1 + at⟩`. -/
theorem scanPath_refusal_exposed {st : Staged} {k : Nat}
    (hclean : StagedBodyClean st) (hany : st.anyHi = true)
    (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22)
    (href : StagedBodyStepRefuses st k) :
    PolicyRefusalBoundary st k := by
  obtain ⟨hb, «at», sur, surIdx, hscan, habort, herr, hrefusal, hsc⟩ := href
  have hrefKeep : StagedBodyStepRefuses st k :=
    ⟨hb, «at», sur, surIdx, hscan, habort, herr, hrefusal, hsc⟩
  have hspan : RawSpanOk st.doc st.n (StagedBodyQuote st k) (StagedBodyClose st k) :=
    hclean.span.spanOk k hk hcarry hquote
  have hpol := stagedBody_pol_step hany k
  refine ⟨«at», sur, surIdx, hrefKeep, hscan, ?_, ?_, ?_, ?_, ?_, hsc, ?_⟩
  · rw [hpol]; exact habort
  · rw [hpol, habort]; simp [abortOut]
  · rw [hpol]; exact herr
  · rw [hpol]; exact hrefusal
  · rw [hpol]
    exact adapterOut_policyBodyFull (base := stagedBase st) (s := stagedState st) hspan hb hscan
  · exact stringCoreFull_not_invalid_of_bodyVerdict_none
      (base := stagedBase st) (s := stagedState st) hspan.2.2.1 hb

/-- The public exposure exists only on an aborted result: `adapterOut o = none`
whenever `o.res ≠ .aborted`, so the public invalid is a rendering of the abort
channel, never of an `.ok`/`.invalid`/`.limit` result. -/
theorem adapterOut_eq_none_of_not_aborted {o : FullOut} (h : o.res ≠ .aborted) :
    adapterOut o = none := by
  obtain ⟨s, k, r⟩ := o
  cases r <;> simp_all [adapterOut, publicRefusal]

/-- The internal abort and the public invalid remain distinct: the arm's
`.aborted` result with `some ⟨.aborted, .sinkAbort, quote+1⟩`, its non-`.invalid`
result, and the public `some ⟨.invalid, .noncharacter, quote+1+at⟩`, with numeric
offset separation when `at > 0`. -/
theorem policyRefusal_channels_distinct {st : Staged} {k : Nat}
    (h : PolicyRefusalBoundary st k) :
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).res =
        .aborted ∧
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).res ≠
        .invalid ∧
    (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k).state.error =
        some ⟨.aborted, .sinkAbort, StagedBodyQuote st k + 1⟩ ∧
    adapterOut
        (policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k) =
        some ⟨.invalid, .noncharacter, StagedBodyQuote st k + 1 + h.ncharAt⟩ ∧
    (0 < h.ncharAt →
      StagedBodyQuote st k + 1 ≠ StagedBodyQuote st k + 1 + h.ncharAt) := by
  rcases Classical.choose_spec h with
    ⟨sur, surIdx, hstep, hscan, harm, hres, herr, hrefusal, hexp, hsc, hmodel⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hres
  · rw [hres]; simp
  · simpa using herr
  · simpa [PolicyRefusalBoundary.ncharAt] using hexp
  · intro hat; omega

/-- The staged no-abort statement over the enlarged domain: under `AdapterPre`
and `StageRun` alone, the composed walk never aborts; no `StagedBodySafe`,
`StagedBodyClean` or split premise is used. -/
theorem stagedWalk_noAbort {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    (stagedWalk st).res ≠ .aborted := by
  simpa [stagedWalk] using
    staged_abort_free (a := a) (st := st) hpre hrun
      (armConfig (dispatchArm st.nxp st.anyHi))

/-- The composed boundary surface: the N2 narrowed split, with each scan-path
refusal carrying the public refusal pair, and the composed walk's no-abort over
the enlarged domain. -/
def ComposedBoundarySurface : Prop :=
  ∀ {a : AdapterInput} {st : Staged},
    AdapterPre a → StageRun a (.staged st) →
    StagedBodyClean st → StagedPrefilterSound st →
    (st.anyHi = false → PublicBoundary a st) ∧
    (st.anyHi = true →
      (stagedWalk st).res ≠ .aborted ∧
      ∀ k, k < st.ep.length →
        (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
        st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
        ((policyArmBody stagedCfgPol st (StagedBodyQuote st k) (StagedBodyClose st k) k =
            stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
              (stagedState st) ∧
          ReferenceFull.BodyVerdictAt st.doc st.n
            (StagedBodyQuote st k) (StagedBodyClose st k)) ∨
         PolicyRefusalBoundary st k))

/-- The composed boundary theorem: `ComposedBoundarySurface` holds, derived from
N2's `publicBoundary_split`, `scanPath_refusal_exposed` and
`stagedWalk_noAbort`. -/
theorem composedBoundary : ComposedBoundarySurface := by
  intro a st hpre hrun hclean hpref
  refine ⟨?_, ?_⟩
  · intro hany
    exact (publicBoundary_split hpre hrun hclean hpref).2 hany
  · intro hany
    refine ⟨stagedWalk_noAbort hpre hrun, ?_⟩
    intro k hk hcarry hquote
    rcases (publicBoundary_split hpre hrun hclean hpref).1 hany k hk hcarry hquote with h | h
    · exact Or.inl h
    · exact Or.inr (scanPath_refusal_exposed hclean hany hk hcarry hquote h.1)

end Zjson.ReleaseFast.Boundary
