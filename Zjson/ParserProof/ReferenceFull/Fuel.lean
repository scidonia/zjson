/-
# Fuel: the abstract bound interface and the historical old-bound witness

The fuel bound is `ModelFull.machineFuel`; this module defines no bound
constant of its own. It carries the abstract `FuelBound` interface over an
arbitrary schedule, and the settled fuel's definitional equation. The machine proof uses
`ModelFull.machineFuel` directly.

`FuelBound f` says the budget dominates the old entry-count budget, is positive,
and is monotone in the entry count and the declared depth limit.

The settled `machineFuel` is `2 * (ep.length + 1) + 4` (definitional
equality below). The old fuel's red — the zero branch returning
`.invalid .unexpectedByte 0` on 129 opens where the reference reports
`.depthExceeded` — is pinned by `ModelFull.Depth.old_fuel_129_truncates`; this
module does not restate the old machine outcome.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ModelFull.GapTrailing

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1

/-! ## The abstract bound interface -/

/-- A fuel schedule for the walk: at least the old entry budget, positive, and
monotone in the staged entry count and the declared depth limit. -/
def FuelBound (f : PhaseInput → Nat) : Prop :=
  (∀ base, base.ep.length + 1 ≤ f base) ∧
  (∀ base, 0 < f base) ∧
  (∀ base base', base.ep.length ≤ base'.ep.length →
    base.depthLimit ≤ base'.depthLimit → f base ≤ f base')

theorem FuelBound.ge_old {f : PhaseInput → Nat} (h : FuelBound f) (base : PhaseInput) :
    base.ep.length + 1 ≤ f base :=
  h.1 base

theorem FuelBound.pos {f : PhaseInput → Nat} (h : FuelBound f) (base : PhaseInput) :
    0 < f base :=
  h.2.1 base

theorem FuelBound.mono_entries {f : PhaseInput → Nat} (h : FuelBound f)
    {base base' : PhaseInput} (he : base.ep.length ≤ base'.ep.length)
    (hd : base.depthLimit ≤ base'.depthLimit) :
    f base ≤ f base' :=
  h.2.2 base base' he hd

/-! ## The settled fuel -/

/-- `machineFuel`, stated definitionally. -/
theorem machineFuel_eq (base : PhaseInput) : machineFuel base = 2 * (base.ep.length + 1) + 4 := rfl

#print axioms FuelBound.ge_old
#print axioms FuelBound.pos
#print axioms FuelBound.mono_entries
#print axioms machineFuel_eq

end Zjson.ParserProof.ReferenceFull
