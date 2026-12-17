import Zjson.Core.Alloc
import Zjson.Semantics.Model.Heap
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.DenoteExt.IR
import Zjson.JsonSurface.Writer.Contract
import Zjson.Writer.MemSafe
import Zjson.Writer.Callers.Defs
import Zjson.Writer.Callers.Contract
import Zjson.Writer.Callers.Witness

namespace Zjson.Writer.Callers

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.DenoteExt
open Zjson.JsonSurface.Writer (room)

/-!
# Memory safety at the writer's call sites

The two object callers of the pinned writer — `valueAtToken`'s opening-object
site (`walk.zig:453`) and `objectLoop`'s close/separator emitter (`walk.zig:511`,
`:538`, `:553`, `:559`) — carry the writer's no-memory-fault guarantee to the
configuration their call starts from, as corollaries of their recorded contracts.

Claimed: the writer body has no memory fault on any reachable configuration once
the caller has installed the writer's parameters. Not claimed: argument
evaluation, the call instruction, the enclosing frames, or the callers' own
`ep`/`xp`/`win`/`doc` accesses.
-/

/-- The opening-object call site (`walk.zig:453`) starts the writer body at a
configuration with no reachable memory fault. -/
theorem openObject_noMemFault {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {pu n k capacity : Nat} {ws : List Nat}
    (hs : CallerState env h rec cnt TAG_OPEN_OBJECT pu (pu + 1) k capacity ws)
    (hpu : pu < n) (hn : n < 2 ^ 30) (hroom : room k capacity) :
    ENoMemFault (EConfig.initial env h (toEStmt pushRecBody)) := by
  obtain ⟨nsteps, h', hsteps, _⟩ := openObject_contract hs hpu hn hroom
  exact enoMemFault_of_reachesNormal ⟨nsteps, ⟨env, h', .done, []⟩, hsteps, Or.inl rfl⟩

/-- The caller fixture is a state the opening-object corollary applies to. -/
theorem openObject_fixture_noMemFault :
    ENoMemFault
      (EConfig.initial Zjson.JsonSurface.Writer.writerLocals
        Zjson.JsonSurface.Writer.writerHeap (toEStmt pushRecBody)) :=
  openObject_noMemFault openObject_witness_state (n := 11) (by decide) (by decide)
    Zjson.JsonSurface.Writer.room_fixture

/-- The close/separator emitter site (`walk.zig:511`, `:538`, `:553`, `:559`)
starts the writer body at a configuration with no reachable memory fault. -/
theorem objectLoop_noMemFault {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag pu n k capacity : Nat} {ws : List Nat}
    (hs : CallerState env h rec cnt tag pu (pu + 1) k capacity ws)
    (htag : tag = TAG_CLOSE_OBJECT ∨ tag = TAG_COLON ∨ tag = TAG_COMMA)
    (hpu : pu < n) (hn : n < 2 ^ 30) (hroom : room k capacity) :
    ENoMemFault (EConfig.initial env h (toEStmt pushRecBody)) := by
  obtain ⟨nsteps, h', hsteps, _⟩ := objectLoop_contract hs htag hpu hn hroom
  exact enoMemFault_of_reachesNormal ⟨nsteps, ⟨env, h', .done, []⟩, hsteps, Or.inl rfl⟩

/-- The object-loop fixture is a state the emitter corollary applies to. -/
theorem objectLoop_fixture_noMemFault :
    ENoMemFault
      (EConfig.initial Zjson.Writer.Callers.closeObjectLocals
        Zjson.JsonSurface.Writer.writerHeap (toEStmt pushRecBody)) :=
  objectLoop_noMemFault objectLoop_witness_state (n := 41) (Or.inl rfl) (by decide)
    (by decide) Zjson.JsonSurface.Writer.room_fixture

/-! ## Axiom census -/

#print axioms openObject_noMemFault
#print axioms openObject_fixture_noMemFault
#print axioms objectLoop_noMemFault
#print axioms objectLoop_fixture_noMemFault
