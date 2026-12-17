/-
# The compiled-entry remainder

`stateRel_stage` relates the parser model to a record of the thirteen argument
words `leanllvm_json_stage2` receives. It does not say that a compiled object's
memory and registers are that record, nor that a run of the pinned entry
observes it: no Lean term in this repository denotes a compiled object, and no
C semantics or compiled-state relation exists.

This module states the form such a theorem must take. Three relations are
parameters — the compiled call's byte memory, its argument registers, and its
observed verdict and first public error — and `CompiledEntryRemainder` is the
statement that, on every covered entry, those relations hold of the canonical
ABI state and of the model's `walkFull` outcome. No relation is defined, no
inhabitant is constructed, and no theorem cites this definition; it is where the
compiled-state relation would be plugged in, not a claim that it exists.
-/
import Zjson.ParserProof.Compiled.ABI
import Zjson.ParserProof.ModelFull.GapTrailing

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull

/-- The three relations a compiled semantics would supply: the compiled call
state's byte memory, its argument registers, and its observed outcome. No term
in this repository denotes a compiled object, so all three are parameters. -/
structure CompiledSemantics where
  MemIs : Stage2ABI → Prop
  ArgsAre : Stage2ABI → Prop
  Observes : Stage2ABI → LoadsResult → Option LoadsError → Prop

/-- The remaining obligation, and the form the missing theorem must take: for
every covered entry, the compiled pinned `leanllvm_json_stage2` object's memory
is the canonical ABI state's (`MemIs`), its argument registers are that state's
`argWords` (`ArgsAre`), and its observed verdict and first public error are the
model's (`Observes`). No relation here is defined, no inhabitant is constructed,
and no theorem cites this definition; it is where the compiled-state relation
would be plugged in. -/
def CompiledEntryRemainder (cs : CompiledSemantics) : Prop :=
  ∀ i s, CoveredPre i s →
    cs.MemIs (stageABI i s 0) ∧ cs.ArgsAre (stageABI i s 0) ∧
    cs.Observes (stageABI i s 0) (walkFull i s).res (walkFull i s).state.error

end Zjson.ParserProof.Compiled
