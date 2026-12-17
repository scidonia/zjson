/-
# The composed ReleaseFast boundary theorem

Arm transport to the covered configuration, the selected-arm projection, the
composed boundary theorem over the three visible premises, the exact-rejection
statement on `TokenAligned`, and the early-refusal statement under the adapter.
-/
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Body.Oracle
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ParserProof.Diagnostics.Exact
import Zjson.ParserProof.ReferenceFull.Defs

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Diagnostics
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin

/-- The staged walk is independent of the arm configuration. -/
theorem walkFull_staged_cfg_irrel (st : Staged) (c₁ c₂ : WalkConfig) :
    walkFull (stagedEntryInput c₁ st) (stagedState st) =
      walkFull (stagedEntryInput c₂ st) (stagedState st) :=
  walkFull_cfg_irrel (stagedBase st) c₁ c₂ (stagedState st)

/-- The dispatched walk is the covered-configuration walk. -/
theorem stagedWalk_cfgCovered (st : Staged) :
    stagedWalk st = walkFull (stagedEntryInput cfgCovered st) (stagedState st) :=
  walkFull_staged_cfg_irrel st _ _

/-- Whichever arm the dispatch selects, the dispatched walk is that arm's walk. -/
theorem publicBoundary_selectedArm (st : Staged) :
    (dispatchArm st.nxp st.anyHi = .empty →
      stagedWalk st = walkFull (stagedEntryInput stagedCfgEmpty st) (stagedState st)) ∧
    (dispatchArm st.nxp st.anyHi = .pol →
      stagedWalk st = walkFull (stagedEntryInput stagedCfgPol st) (stagedState st)) ∧
    (dispatchArm st.nxp st.anyHi = .nopol →
      stagedWalk st = walkFull (stagedEntryInput stagedCfgNopol st) (stagedState st)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> unfold stagedWalk <;> rw [h] <;> rfl

/-- **The composed boundary theorem.**  From the adapter precondition, the
staged run, and the named body-safety premise, the dispatched walk agrees with
the pinned reference in both acceptance directions, carries the pinned success
projections, and maps its rejection classes onto the reference's. -/
theorem publicBoundary {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) (hsafe : StagedBodySafe st) :
    PublicBoundary a st := by
  have hscored := staged_scoredPre (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hbody := bodyOracle_of_stagedBodySafe hsafe
  refine ⟨hpre, hrun, hsafe, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stagedWalk, stagedEntryInput, stagedBase] using scored_accepts_iff hscored hbody
  · intro tape href
    have hok :
        (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
          (stagedState st)).res = .ok :=
      (scored_accepts_iff hscored hbody).mpr ⟨tape, href⟩
    obtain ⟨tape', href', htape, hcount, herr, hrefusal, hframe⟩ :=
      scored_accept_tape hscored hbody hok
    rw [show (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n = st.n
      from rfl] at href'
    rw [href] at href'
    cases href'
    exact ⟨by simpa [stagedWalk] using htape, hcount, herr, hrefusal, hframe⟩
  · simpa [stagedWalk, stagedEntryInput, stagedBase] using (scored_reject_class hscored hbody).1
  · simpa [stagedWalk, stagedEntryInput, stagedBase] using (scored_reject_class hscored hbody).2.1
  · simpa [stagedWalk] using (scored_reject_class hscored hbody).2.2

/-- **Exact rejection at the public boundary.**  On the token-aligned domain,
any arm configuration's rejecting walk exposes exactly the reference reason and
offset through `pinErrorFull`, with no adapter or staged-run premise. -/
theorem publicExactRejection {st : Staged} (cfg : WalkConfig)
    (h : TokenAligned (stagedEntryInput cfgCovered st) (stagedState st))
    (hinv : (walkFull (stagedEntryInput cfg st) (stagedState st)).res = .invalid) :
    ∃ reason off,
      (walkFull (stagedEntryInput cfg st) (stagedState st)).state.error =
        some ⟨.invalid, reason, off⟩ ∧
      ∃ e, parseBytes Limits.default (docBytes (stagedState st) st.n) = .error (.invalid e) ∧
        pinErrorFull st.doc st.n (.invalid e) = some ⟨.invalid, reason, off⟩ := by
  have heq := walkFull_staged_cfg_irrel st cfg cfgCovered
  rw [heq] at hinv
  obtain ⟨reason, off, herr, e, hparse, hpin⟩ := exact_rejection_reason_offset h hinv
  refine ⟨reason, off, ?_, e, ?_, ?_⟩
  · rw [heq]
    exact herr
  · simpa [stagedEntryInput, stagedBase, stagedState] using hparse
  · simpa [stagedEntryInput, stagedBase, stagedState] using hpin

/-- **Early refusal under the adapter.**  Under `AdapterPre` and the reference
replay premise, a staging outcome is staged, BOM, bad UTF-8, or one of the two
allocation outcomes; BOM is the reference's `byteOrderMark`; bad UTF-8 supplies
the reference invalid error together with its `expose` image; the allocation
outcomes carry no parse claim. -/
theorem earlyRefusal {a : AdapterInput} (hpre : AdapterPre a)
    (expose : ParseError → Option LoadsError) (hreplay : AdapterReplay a expose)
    {o : StageOutcome} (hrun : StageRun a o) :
    ((∃ st, o = .staged st) ∨ o = .byteOrderMark ∨ (∃ off, o = .badUtf8 off) ∨
      o = .allocFail ∨ o = .adapterNoMemory) ∧
    (o = .byteOrderMark →
      parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid .byteOrderMark)) ∧
    (∀ off, o = .badUtf8 off →
      ∃ e reason off',
        parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid e) ∧
          expose (.invalid e) = some ⟨.invalid, reason, off'⟩) := by
  refine ⟨stageRun_outcomes_of_adapterPre hpre hrun, ?_, ?_⟩
  · intro hb
    subst hb
    exact byteOrderMark_refuses hpre hrun
  · intro off hb
    subst hb
    obtain ⟨e, hP, reason, off', hQ⟩ := hreplay off hrun
    exact ⟨e, reason, off', hP, hQ⟩

/-- The boundary record's Reader, Writer and Caller projections composed. -/
theorem crossSurface {a : AdapterInput} {st : Staged} (h : PublicBoundary a st) :
    CrossSurface a st :=
  { reader := h.accepts
    writerTape := fun tape href => (h.success tape href).tapeEq
    writerCount := fun tape href => (h.success tape href).countEq
    callerPre := h.pre
    callerRun := h.run }

theorem publicBoundary_crossSurface {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) (hsafe : StagedBodySafe st) :
    CrossSurface a st :=
  crossSurface (publicBoundary hpre hrun hsafe)

end Zjson.ReleaseFast.Boundary
