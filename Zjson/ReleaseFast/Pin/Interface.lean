import Zjson.ReleaseFast.Pin.Entry
import Zjson.Externs.Basic
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.Stage1.StageContract
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ReferenceFull.BodyBridge
import Zjson.ParserProof.ReferenceFull.Agreement
import Zjson.ParserProof.Agreement.Defs
import LeanLLVM.JSON.Parse

namespace Zjson.ReleaseFast.Pin

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Externs
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Stage1

def ScoredPre (i : EntryInput) (s : PhaseState) : Prop :=
  walkContract.pre i s ∧
  Stage1.Spec s.doc i.base.n i.base.ep ∧
  i.base.depthLimit = Limits.default.maxDepth ∧
  i.base.n ≤ Limits.default.maxInput ∧
  Limits.default.maxTokens ≤ s.capacity ∧
  (∀ j, j < i.base.n → s.doc.getD j 0 < 256)

theorem coveredPre_iff_scoredPre {i : EntryInput} {s : PhaseState} :
    ReferenceFull.CoveredPre i s ↔
      ScoredPre i s ∧ i.cfg.paddedBase = false ∧ i.cfg.validateOnly = false ∧
        i.cfg.«empty» = false ∧ i.cfg.policy = true := by
  simp only [ScoredPre, ReferenceFull.CoveredPre]
  simp [and_assoc, and_left_comm, and_comm]

theorem walkFull_cfg_irrel (b : PhaseInput) (c₁ c₂ : WalkConfig) (s : PhaseState) :
    walkFull ⟨c₁, b⟩ s = walkFull ⟨c₂, b⟩ s := by
  rfl

set_option linter.unusedVariables false in
theorem scored_reduction {i : EntryInput} {s : PhaseState} (h : ScoredPre i s) :
    walkFull i s = walkFull ⟨cfgCovered, i.base⟩ s := by
  rfl

theorem scoredPre_covered {i : EntryInput} {s : PhaseState} (h : ScoredPre i s) :
    ReferenceFull.CoveredPre ⟨cfgCovered, i.base⟩ s := by
  exact ⟨h.1, rfl, rfl, rfl, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

theorem scored_accepts_iff {i : EntryInput} {s : PhaseState}
    (h : ScoredPre i s) (hbody : BodyOracle ⟨cfgCovered, i.base⟩ s) :
    (walkFull i s).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape := by
  rw [scored_reduction h]
  exact ReferenceFull.accepts_iff (scoredPre_covered h) hbody

theorem scored_accept_tape {i : EntryInput} {s : PhaseState}
    (h : ScoredPre i s) (hbody : BodyOracle ⟨cfgCovered, i.base⟩ s)
    (hok : (walkFull i s).res = .ok) :
    ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape ∧
      (walkFull i s).state.tape = s.tape ++ packedTokens tape.tokens ∧
      (walkFull i s).state.count = tape.tokens.length ∧
      (walkFull i s).state.error = some ⟨.ok, .none, 0⟩ ∧
      (walkFull i s).state.refusal = s.refusal ∧
      Frame s (walkFull i s).state := by
  simpa [scored_reduction h] using
    ReferenceFull.accept_tape (scoredPre_covered h) hbody hok

theorem scored_reject_class {i : EntryInput} {s : PhaseState}
    (h : ScoredPre i s) (hbody : BodyOracle ⟨cfgCovered, i.base⟩ s) :
    ((walkFull i s).res = .invalid →
        ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e)) ∧
    ((walkFull i s).res = .limit →
        parseBytes Limits.default (docBytes s i.base.n) = .error .depthExceeded) ∧
    (walkFull i s).res ≠ .aborted := by
  simpa [scored_reduction h] using
    ReferenceFull.reject_class (scoredPre_covered h) hbody

theorem scoredPre_inhabited :
    ∃ (i : EntryInput) (s : PhaseState), ScoredPre i s := by
  exact ⟨_, _, (coveredPre_iff_scoredPre.mp ReferenceFull.coveredPre_true).1⟩

theorem inputBound_compatible : Limits.default.maxInput ≤ inputBound := by
  decide

theorem default_limits_maxTokens : Limits.default.maxTokens = Limits.default.maxInput := by
  decide

theorem capacity_fallback_excluded {n : Nat} (hn : n ≤ Limits.default.maxInput) :
    ¬ n > Limits.default.maxTokens := by
  rw [default_limits_maxTokens]
  exact Nat.not_lt.mpr hn

structure ScoredEntryInterface where
  pinWellFormed : scoredSourcePin.wf = true
  referenceRevision : scoredSourcePin.theoremReference = "dcfcb07491d200cde9179b59e044a0f49a3db722"
  buildRecorded : scoredBuild.walkFlags = scoredWalkFlags
  stagingDerived : scoredStaging = StagingConfig.ofValidate true
  defaultLimits : Limits.default.maxTokens = Limits.default.maxInput
  capacityFallback : ∀ n, n ≤ Limits.default.maxInput → ¬ n > Limits.default.maxTokens
  dispatchTotal :
    ∀ nxp anyHi, dispatchArm nxp anyHi ∈ [WalkArm.empty, WalkArm.nopol, WalkArm.pol]
  exportsPinned :
    scoredExports.map (fun e => e.symbol) =
      [entrySymbol .walkValNopol, entrySymbol .walkValPol, entrySymbol .walkEmpty]
  branchTableTotal : ∀ id : BranchId, id ∈ branchRows.map (fun r => r.id)
  reduction :
    ∀ (i : EntryInput) (s : PhaseState), ScoredPre i s →
      walkFull i s = walkFull ⟨cfgCovered, i.base⟩ s
  agreement :
    ∀ (i : EntryInput) (s : PhaseState), ScoredPre i s →
      BodyOracle ⟨cfgCovered, i.base⟩ s →
        ((walkFull i s).res = .ok ↔
          ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape)

theorem scoredEntryInterface : ScoredEntryInterface :=
  { pinWellFormed := scoredSourcePin_wf
    referenceRevision := scoredSourcePin_reference
    buildRecorded := scoredBuild_walkFlags
    stagingDerived := scoredStaging_derivation
    defaultLimits := default_limits_maxTokens
    capacityFallback := fun n hn => capacity_fallback_excluded (n := n) hn
    dispatchTotal := by
      intro nxp anyHi
      cases h : dispatchArm nxp anyHi <;> simp
    exportsPinned := scoredExports_symbols
    branchTableTotal := branchRows_complete
    reduction := fun i s h => scored_reduction h
    agreement := fun i s h hb => scored_accepts_iff h hb }

end Zjson.ReleaseFast.Pin
