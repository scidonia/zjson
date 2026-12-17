/-
The memory-safety interface at the source theory layer: a total-correctness
certificate ends in a normal return, so the run it describes reaches no
memory-fault terminal.

`TerminatesTo` and `SourceTotalCorrect` keep their own statements; this module
only reads the normal-return run they supply and hands it to
`Zjson.Semantics.Exec.MemSafe`. Nothing here claims safety for a JSON
document, a walk, a writer body, or a compiled program.
-/

import Zjson.Theory.Source.Basic
import Zjson.Semantics.Exec.MemSafe

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## The bridge -/

/-- A finite execution to a normal return is a run to a normal terminal. -/
theorem reachesNormal_of_terminatesTo {c : Config}
    {v : Zjson.Semantics.Exec.Value} {h : Heap}
    (ht : TerminatesTo c v h) : ReachesNormal c := by
  obtain ⟨n, l, hs⟩ := ht
  exact ⟨n, ⟨l, h, .ret v, []⟩, hs, Or.inr ⟨v, rfl⟩⟩

/-- A finite execution to a normal return has no memory-fault terminal. -/
theorem terminatesTo_noMemFault {c : Config}
    {v : Zjson.Semantics.Exec.Value} {h : Heap}
    (ht : TerminatesTo c v h) : NoMemFault c :=
  noMemFault_of_reachesNormal (reachesNormal_of_terminatesTo ht)

/-- Total correctness at a satisfied precondition entails memory safety. -/
theorem sourceTotalCorrect_noMemFault {c : Config} {pre : StateAssertion}
    {post : ResultAssertion} {R : AllocId → Alloc → Prop}
    (h : SourceTotalCorrect c pre post R) (hpre : pre c.locals c.heap) :
    NoMemFault c := by
  obtain ⟨v, h', ht, _⟩ := h hpre
  exact terminatesTo_noMemFault ht

/-! ## Non-triviality witnesses -/

/-- A normal return is a finite execution to itself. -/
example : TerminatesTo (⟨[], Heap.empty, .ret (.scalar (.u8 0)), []⟩ : Config)
    (.scalar (.u8 0)) Heap.empty :=
  ⟨0, [], Steps.zero _⟩

/-- The bridge at the zero-step execution. -/
example : NoMemFault (⟨[], Heap.empty, .ret (.scalar (.u8 0)), []⟩ : Config) :=
  terminatesTo_noMemFault ⟨0, [], Steps.zero _⟩

/-- `sourceTotalCorrect_noMemFault` at a vacuous total-correctness instance:
the heap is empty, so the frame condition cannot be violated. -/
example : NoMemFault (⟨[], Heap.empty, .ret (.scalar (.u8 0)), []⟩ : Config) :=
  sourceTotalCorrect_noMemFault
    (c := ⟨[], Heap.empty, .ret (.scalar (.u8 0)), []⟩)
    (pre := fun _ _ => True) (post := fun _ _ => True) (R := fun _ _ => True)
    (fun _ => ⟨.scalar (.u8 0), Heap.empty, ⟨0, [], Steps.zero _⟩, trivial, by
      intro id a _ hl
      simp [Heap.lookup, Heap.empty] at hl⟩)
    trivial

/-! ## Axiom census -/

#print axioms reachesNormal_of_terminatesTo
#print axioms terminatesTo_noMemFault
#print axioms sourceTotalCorrect_noMemFault
