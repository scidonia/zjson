/-
Allocation-only parser runs and the concrete fresh-cell parser.

A parser whose transition only allocates fresh cells preserves every cell that
existed before the call and adds at least one cell on `allocParser`; this gives
a non-identity witness satisfying `ParserAdmissible`.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-- Sequential fresh-cell allocation steps, as a right fold of `Mem.alloc`
taking the resulting memory. -/
def allocSteps (m : Mem) (steps : List (Nat × Owner)) : Mem :=
  steps.foldr (fun step acc => (acc.alloc step.1 step.2).2) m

private theorem Mem.alloc_cells_preserved {m : Mem} (hwf : m.WF)
    (extent : Nat) (owner : Owner) {id : AllocId} {c : Cell}
    (h : m.cells id = some c) :
    (m.alloc extent owner).2.cells id = some c := by
  cases hfl : m.freeList with
  | nil =>
      have hne : id ≠ m.nextId := by
        intro heq
        have hnone := hwf.beyond m.nextId (Nat.le_refl m.nextId)
        rw [← heq] at hnone
        rw [hnone] at h
        cases h
      simp [Mem.alloc, hfl, hne, h]
  | cons fid rest =>
      have hdead : m.cells fid = none := by
        apply hwf.freeList_dead
        simp [hfl]
      have hne : id ≠ fid := by
        intro heq
        rw [heq, hdead] at h
        cases h
      simp [Mem.alloc, hfl, hne, h]

theorem allocSteps_wf_and_preserves {m : Mem} (hwf : m.WF)
    (steps : List (Nat × Owner)) :
    (allocSteps m steps).WF ∧
      ∀ id c, m.cells id = some c → (allocSteps m steps).cells id = some c := by
  induction steps generalizing m with
  | nil => exact ⟨hwf, fun id c hc => hc⟩
  | cons step rest ih =>
      simp only [allocSteps, List.foldr_cons]
      obtain ⟨hwf_rest, hpres_rest⟩ := ih hwf
      refine ⟨Mem.alloc_wf hwf_rest step.1 step.2, ?_⟩
      intro id c hc
      exact Mem.alloc_cells_preserved hwf_rest step.1 step.2 (hpres_rest id c hc)

/-- A parser run whose every transition is a sequence of fresh allocations. -/
def AllocOnlyRun (run : Mem → Span → ParseResult × Mem) : Prop :=
  ∀ m span res m', m.WF → run m span = (res, m') →
    ∃ steps, m' = allocSteps m steps

theorem parserAdmissible_of_allocOnly {run : Mem → Span → ParseResult × Mem}
    (h : AllocOnlyRun run) : ParserAdmissible run := by
  intro m span res m' hwf hread hrun
  obtain ⟨steps, hsteps⟩ := h m span res m' hwf hrun
  rw [hsteps]
  exact allocSteps_wf_and_preserves hwf steps

/-- A concrete non-identity parser: it accepts and allocates one fresh cell. -/
def allocParser : Mem → Span → ParseResult × Mem :=
  fun m _ => (.accepted, (m.alloc 1 .cpython).2)

theorem allocParser_admissible : ParserAdmissible allocParser := by
  apply parserAdmissible_of_allocOnly
  intro m span res m' hwf hrun
  simp only [allocParser, Prod.mk.injEq] at hrun
  obtain ⟨_, hm⟩ := hrun
  subst hm
  exact ⟨[(1, .cpython)], rfl⟩

/-- `allocParser` is a concrete witness that `ParserAdmissible` is not vacuous. -/
theorem parserAdmissible_exists : ∃ run : Mem → Span → ParseResult × Mem,
    ParserAdmissible run :=
  ⟨allocParser, allocParser_admissible⟩

/-- `allocParser` is non-identity: on the concrete input-buffer witness memory
it creates the fresh cell at `nextId` while preserving the pre-existing cells. -/
theorem allocParser_nonidentity :
    ∃ (run : Mem → Span → ParseResult × Mem) (m : Mem) (span : Span)
      (res : ParseResult) (m' : Mem) (id : AllocId) (c : Cell),
      ParserAdmissible run ∧ run m span = (res, m') ∧
        m'.cells id = some c ∧ m.cells id = none := by
  refine ⟨allocParser, witnessMem, ⟨witnessInputPtr, 0⟩, .accepted, _, witnessMem.nextId,
    Cell.fresh 0 1 .cpython, allocParser_admissible, rfl, ?_, ?_⟩
  · simp [allocParser, witnessMem, Mem.alloc, Cell.fresh]
  · simp [witnessMem]

#print axioms Zjson.MemoryBridge.parserAdmissible_exists
#print axioms Zjson.MemoryBridge.allocParser_nonidentity

end Zjson.MemoryBridge
