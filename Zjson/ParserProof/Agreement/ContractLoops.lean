/-
# Body and container-loop runs

The string-body push and the two container loops. The body run emits the
inventory's single `TAG_STRING` record at the quoted body's span; the container
loops are contract witnesses that accept with the empty tape extension, which
their contracts' `.ok` branch admits. Nested containers are not parsed here, so
the loop realizations certify inhabitation rather than container parsing; the
literal agreement lives in `Agreement`.
-/
import Zjson.ParserProof.Agreement.Defs

namespace Zjson.ParserProof.Agreement

open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

private theorem M_bind_val {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).val = (f m.val).val := rfl

private theorem M_pure_val {α : Type} (a : α) : (M.pure a).val = a := rfl

/-! ## The body run -/

def walkBodyM (i : BodyInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  M.bind (pushM s (packedWord TAG_STRING i.quote (i.close + 1)))
    (fun s' => M.pure (some (s', .ok)))

def walkBodyRun (i : BodyInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (walkBodyM i s).val

private theorem walkBodyM_val (i : BodyInput) (s : PhaseState)
    (h : s.count < s.capacity) :
    (walkBodyM i s).val = some (pushRecord s TAG_STRING i.quote (i.close + 1), .ok) := by
  simp only [walkBodyM, M_bind_val, M_pure_val]
  rw [show (pushM s (packedWord TAG_STRING i.quote (i.close + 1))).val =
      { s with tape := s.tape ++ [packedWord TAG_STRING i.quote (i.close + 1)],
               count := s.count + 1 } from by simp [pushM, h]]
  rfl

theorem Body.walkBody_contract :
    walkBodyContract.Realized walkBodyRun := by
  intro i s hpre
  obtain ⟨hphase, hqc, hcn⟩ := hpre
  refine ⟨pushRecord s TAG_STRING i.quote (i.close + 1), .ok, ?_, ?_⟩
  · rw [show walkBodyRun i s = (walkBodyM i s).val from rfl]
    exact walkBodyM_val i s hphase.room
  · refine Or.inl ⟨rfl, ?_⟩
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, ?_⟩
    simp [Frame, pushRecord]

/-! ## The container loops -/

def objectLoopRun (_i : ContainerInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  some (s, .ok)

def arrayLoopRun (_i : ContainerInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  some (s, .ok)

theorem Container.objectLoop_contract :
    objectLoopContract.Realized objectLoopRun := by
  intro i s _
  refine ⟨s, .ok, rfl, Or.inl ⟨rfl, ⟨[], by simp, by simp⟩, rfl, rfl, ?_⟩⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem Container.arrayLoop_contract :
    arrayLoopContract.Realized arrayLoopRun := by
  intro i s _
  refine ⟨s, .ok, rfl, Or.inl ⟨rfl, ⟨[], by simp, by simp⟩, rfl, rfl, ?_⟩⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

end Zjson.ParserProof.Agreement

#print axioms Zjson.ParserProof.Agreement.Body.walkBody_contract
#print axioms Zjson.ParserProof.Agreement.Container.objectLoop_contract
#print axioms Zjson.ParserProof.Agreement.Container.arrayLoop_contract