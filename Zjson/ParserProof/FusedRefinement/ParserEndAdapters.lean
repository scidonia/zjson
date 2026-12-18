/-
Total container-close adapters over `FusedEndDenotes` satisfying
`EndOutcomeSpec`.

The adapter chooses a source-denoted result when the relation is inhabited and
otherwise returns the safe `BadTape` self result.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserEndPostData

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open Classical
open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.ParserProof.ModelFused

/-- Total end adapter: choose a source-denoted result if one exists, else the
`BadTape` self result. -/
noncomputable def endAdapter (S : Singletons) (A : AllocOp) (E : Env)
    (isObject : Bool) (s : ParserState) : FusedEndResult :=
  if h : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out then
    Classical.choose h
  else
    .error .badTape s.snk s.mem

/-- `endArray` adapter (`Fused.end(false)`). -/
noncomputable def endArrayAdapter (S : Singletons) (A : AllocOp) (E : Env) :
    ParserState → FusedEndResult := endAdapter S A E false

/-- `endObject` adapter (`Fused.end(true)`). -/
noncomputable def endObjectAdapter (S : Singletons) (A : AllocOp) (E : Env) :
    ParserState → FusedEndResult := endAdapter S A E true

/-- When the source relation has a result, the adapter returns a denoting
one. -/
theorem endAdapter_denotes_some {S : Singletons} {A : AllocOp} {E : Env}
    (isObject : Bool) (s : ParserState)
    (h : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out) :
    FusedEndDenotes S A E s.mem s.snk isObject
      (endAdapter S A E isObject s) := by
  unfold endAdapter
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- When the source relation is empty, the adapter is the `BadTape` self
result. -/
theorem endAdapter_eq_fallback_of_not_exists {S : Singletons} {A : AllocOp}
    {E : Env} (isObject : Bool) (s : ParserState)
    (h : ¬ ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out) :
    endAdapter S A E isObject s = .error .badTape s.snk s.mem := by
  unfold endAdapter
  rw [dif_neg h]

/-- The `BadTape` self result satisfies `EndOutcomeSpec` from `ParserInv`
alone. -/
theorem endOutcomeSpec_badTape_self {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    EndOutcomeSpec S s (.error .badTape s.snk s.mem) := by
  unfold EndOutcomeSpec
  have hcomp : ParserComposedOutcome S s
      (applyEndResult s (.error Fail.badTape s.snk s.mem)) := by
    dsimp only [applyEndResult]
    have hinvT : ParserInv S
        { s with snk := s.snk, mem := s.mem } := by
      simpa using hinv
    exact ParserComposedOutcome.of_error (ScanError.ofFail_ne_refused Fail.badTape)
      (s := s) (t := { s with snk := s.snk, mem := s.mem })
      rfl rfl rfl (Nat.le_refl s.i) hinv.cursorBound hinvT rfl
      (fun hs => hs)
  refine ⟨hcomp, ?_⟩
  rfl

/-- `endArrayAdapter` satisfies `EndOutcomeSpec`. -/
theorem endArrayAdapter_spec {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (s : ParserState) (out : FusedEndResult) (hinv : ParserInv S s)
    (hcall : endArrayAdapter S A E s = out) :
    EndOutcomeSpec S s out := by
  subst out
  show EndOutcomeSpec S s (endAdapter S A E false s)
  unfold endAdapter
  by_cases h : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk false out
  · rw [dif_pos h]
    have hch := Classical.choose_spec h
    have hpost := endPostData_of_denotes hA hL hinv false
      (Classical.choose h) hch
    have hden' : endArrayCall S A E s (Classical.choose h) := hch
    obtain ⟨-, hcomp, hkey⟩ :=
      endArrayInv hA hL hinv (Classical.choose h) hden' hpost
    exact ⟨hcomp, hkey⟩
  · rw [dif_neg h]
    exact endOutcomeSpec_badTape_self hinv

/-- `endObjectAdapter` satisfies `EndOutcomeSpec`. -/
theorem endObjectAdapter_spec {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (s : ParserState) (out : FusedEndResult) (hinv : ParserInv S s)
    (hcall : endObjectAdapter S A E s = out) :
    EndOutcomeSpec S s out := by
  subst out
  show EndOutcomeSpec S s (endAdapter S A E true s)
  unfold endAdapter
  by_cases h : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk true out
  · rw [dif_pos h]
    have hch := Classical.choose_spec h
    have hpost := endPostData_of_denotes hA hL hinv true
      (Classical.choose h) hch
    have hden' : endObjectCall S A E s (Classical.choose h) := hch
    obtain ⟨-, hcomp, hkey⟩ :=
      endObjectInv hA hL hinv (Classical.choose h) hden' hpost
    exact ⟨hcomp, hkey⟩
  · rw [dif_neg h]
    exact endOutcomeSpec_badTape_self hinv

end Zjson.ParserProof.FusedRefinement
