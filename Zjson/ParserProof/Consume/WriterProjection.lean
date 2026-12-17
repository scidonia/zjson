/-
The writer projection: from the S3 postcondition alone, the abstract tape and
count update, the new slot's packed word, the earlier slots' preservation, and
the byte/initialisation frame. The pinned writer body is never unfolded; the
only S3 entry points used are `run_post` and the four `post_*` projections.
-/
import Zjson.ParserProof.Consume.Defs
import Zjson.Writer.Callers.Contract

namespace Zjson.ParserProof.Consume

open Zjson.Core
open Zjson.ParserProof.Core
open Zjson.Semantics.Model
open Zjson.Writer
open Zjson.Writer.Callers
open Zjson.JsonSurface.Writer (packedWord)
open Zjson.JsonSurface.DenoteExt (EEnv EConfig ESteps toEStmt)

/-- The heap-side projection of `PushRecPost`, no writer body unfolded: the count
cell advanced, the heap prefix spells the appended word list, the new slot reads
the packed word, earlier slots are unchanged, and every byte and initialisation
bit outside the slot and the count cell is framed. -/
theorem pushRec_heapProjection {h h' : Heap} {rec cnt : PtrDesc}
    {tag start stop k : Nat} {ws : List Nat}
    (hp : PushRecPost h h' rec cnt tag start stop k ws)
    (hpre : TapePrefix h rec ws) (hlen : ws.length = k) :
    TapePrefix h' rec (ws ++ [packedWord tag start stop]) ∧
    Ptr.read? cnt h' 0 = .ok (k + 1) ∧
    Ptr.read? rec h' k = .ok (packedWord tag start stop) ∧
    (∀ i, i < k → Ptr.read? rec h' i = Ptr.read? rec h i) ∧
    (∀ id off, ¬ (InElem rec k id off ∨ InElem cnt 0 id off) →
      h'.byte? id off = h.byte? id off ∧
      Heap.initialized h' id off = Heap.initialized h id off) :=
  ⟨hp.prefixRecords, post_count hp, post_slot hp hlen, post_prefix hp hpre hlen,
    post_frame hp⟩

/-- The abstract tape projection: at a linked pre-state whose tape is the
writer's prefix, any `TapePush` post-state is again linked to the post-heap. -/
theorem pushRec_tapeRep {h h' : Heap} {rec cnt : PtrDesc} {tag start stop k : Nat}
    {ws : List Nat} {s s' : PhaseState}
    (hp : PushRecPost h h' rec cnt tag start stop k ws) (hlen : ws.length = k)
    (hrep : TapeRep h rec s) (hws : s.tape = ws)
    (hpush : TapePush s s' tag start stop) : TapeRep h' rec s' := by
  obtain ⟨hprefix, hcount⟩ := hrep
  refine ⟨?_, ?_⟩
  · rw [hpush.1, hws]
    exact hp.prefixRecords
  · rw [hpush.1, hpush.2]
    simp only [List.length_append, List.length_singleton]
    omega

/-- The writer consumption theorem: from the S3 precondition the pinned entry
body runs to a normal void completion with the writer's postcondition, and the
abstract tape is linked at the post-state. The body is named only as the
`toEStmt` argument; it is never unfolded. -/
theorem pushRec_consume {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat} {s s' : PhaseState}
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws)
    (hrep : TapeRep h rec s) (hws : s.tape = ws)
    (hpush : TapePush s s' tag start stop) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody)) ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws ∧ TapeRep h' rec s' := by
  obtain ⟨n, h', hsteps, hpost⟩ := run_post hpre
  exact ⟨n, h', hsteps, hpost, pushRec_tapeRep hpost hpre.prefixLen hrep hws hpush⟩

#print axioms pushRec_heapProjection
#print axioms pushRec_tapeRep
#print axioms pushRec_consume

end Zjson.ParserProof.Consume
