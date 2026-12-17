/-
# Full walk model: totality, the push guard, and abort provenance

The six internal functions are structurally recursive on a `Nat` fuel and every
wrapper returns `some`; `all_runs_total` records the fifteen wrappers' totality.
The kernel's acceptance of the definitions is the termination proof; no
`partial` is used.

Fault-freedom is structural: no partial operation is used, every tape write goes
through `pushWord`, and every `abortOut` occurrence in the strings and container
modules is guarded by a failed push (or the scalar branch's equivalent
`count < capacity` test). `pushWord_fail_full` states the guard's failure
condition and `abort_branch_guarded` the abort record; the per-definition
branches are checked by the equation lemmas, not reconstructed from a result
(an inner loop may already have pushed records, so a result-only reconstruction
would over-approximate).

## Fuel and instrumentation (T14 successors, T17 status)

**Fuel adequacy.** The current bound is
`machineFuel base = 2 * (base.ep.length + 1) + 4`: two units per staged entry,
one for the value frame and one for the loop frame a spine step spends. What is
proved is the arithmetic part — `ModelFull.Depth.machineFuel_covers_nesting`
shows the bound is at least `2 * d + 2` for a `d`-deep array document under the
`n + 8` staging — together with the semantic limit witnesses in that module
(`over_limit_129`, `over_limit_129_padded`). `deep_100_accepted` is not a fuel
witness: the old fuel already accepted it, and that witness pins the root's
final entry read instead. A universal
spine/fuel-adequacy theorem, that no well-formed staged input below the depth
limit reaches the zero-fuel branch, is **not** proved. The pre-T17 equation
`base.ep.length + 1` is refuted by `ModelFull.old_fuel_129_truncates`: on the
counted staging of a 129-open document it returns `.invalid .unexpectedByte 0`
before the depth check. Reason the universal statement is open: the contract
preconditions do not constrain `ep` to a strictly increasing staging, so the
spine length needs a staging invariant that is not part of `PhaseContract`; the
exhaustion branch maps to `.invalid .unexpectedByte 0`, which satisfies every
contract's invalid branch, so the contract realizations are unconditional.

**Successor (b) — relation to T2's `M` fault instrumentation.** This model does
not reproduce the `Agreement.Model` monad's `fault` and `steps` channels. Reads
use total `List.getD`; tape writes use `pushWord`'s capacity guard. No
`M.fault` is defined and no statement is made about fault-freedom in the `M`
sense; the model's fault-freedom is structural totality plus the push guard.
Correspondence between the two instrumentation views is open, not claimed.

Never claimed: compiled-Zig correspondence, a differential run against the
pinned Zig binary, or that this Lean model is the parser's executable semantics.
The source anchors in the other modules are the only link.
-/
import Zjson.ParserProof.ModelFull.Contracts

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement

namespace Safety

open Contracts

/-! ## Totality -/

/-- The `M` projection distributes over an `if`. -/
private theorem val_ite {α : Type} (c : Prop) [Decidable c] (a b : M α) :
    (if c then a else b).val = if c then a.val else b.val := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]

/-- The scalar phase's T2 run is total: every branch of `scalarAtM` ends in a
`some`. The proof splits the dispatch's `if` tree and each gap-check match, and
closes each leaf with its own outcome pair. -/
private theorem scalarAtRun_total (i : ScalarInput) (s : PhaseState) :
    ∃ s1 r1, Agreement.scalarAtRun i s = some (s1, r1) := by
  rw [Agreement.scalarAtRun]
  simp only [Agreement.scalarAtM, Agreement.M.bind, Agreement.M.pure]
  generalize hee : (Agreement.gapEndM s i.p i.ip (i.ip - i.p)).val = ee
  rw [val_ite]
  by_cases hnum : (Agreement.peek s i.p).val = 0x2D ∨
      (0x30 ≤ (Agreement.peek s i.p).val ∧ (Agreement.peek s i.p).val ≤ 0x39)
  · rw [if_pos hnum]
    rw [val_ite]
    by_cases hg : (numGrammarRef (NumInput.mk false ((s.doc.drop i.p).take (ee - i.p)) (ee - i.p))).1 = true
    · rw [if_pos hg]
      dsimp only
      cases hf : (Agreement.gapCheckM s ee i.ip (i.ip - ee)).val with
      | some q =>
          dsimp only
          exact ⟨_, _, rfl⟩
      | none =>
          dsimp only
          exact ⟨_, _, rfl⟩
    · rw [if_neg hg]
      dsimp only
      exact ⟨_, _, rfl⟩
  · rw [if_neg hnum]
    rw [val_ite]
    by_cases hlit : (Agreement.peek s i.p).val = 0x74 ∨ (Agreement.peek s i.p).val = 0x66 ∨
        (Agreement.peek s i.p).val = 0x6E
    · rw [if_pos hlit]
      rw [val_ite]
      by_cases hnl : (neLitRef (LitInput.mk false ((s.doc.drop i.p).take (ee - i.p)) (ee - i.p) (Agreement.literalWord (Agreement.peek s i.p).val) (Agreement.literalLenOf (Agreement.peek s i.p).val))).1 = true
      · rw [if_pos hnl]
        dsimp only
        cases hf : (Agreement.gapCheckM s ee i.ip (i.ip - ee)).val with
        | some q =>
            dsimp only
            exact ⟨_, _, rfl⟩
        | none =>
            dsimp only
            exact ⟨_, _, rfl⟩
      · rw [if_neg hnl]
        dsimp only
        exact ⟨_, _, rfl⟩
    · rw [if_neg hlit]
      dsimp only
      exact ⟨_, _, rfl⟩

/-- All fifteen wrappers return a state and a result. -/
theorem all_runs_total :
    (∀ c s, ∃ s' r, Contracts.isWsRun c s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkInvalidRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkLimitRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.numGrammarRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.neLitRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkBodyRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.parseValueAtRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.valueAtTokenRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.stringValueAtRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.objectLoopRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.arrayLoopRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.scalarAtRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkNopolRun i s = some (s', r)) ∧
    (∀ i s, ∃ s' r, Contracts.walkPolRun i s = some (s', r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c s
    exact ⟨s, isWsSpace c, rfl⟩
  · intro i s
    exact ⟨_, .invalid, rfl⟩
  · intro i s
    exact ⟨_, .limit, rfl⟩
  · intro i s
    exact ⟨s, numGrammarRef i, rfl⟩
  · intro i s
    exact ⟨s, neLitRef i, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact scalarAtRun_total i s
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩
  · intro i s
    exact ⟨_, _, rfl⟩

/-! ## The push guard and abort provenance -/

theorem pushWord_fail_full (s : PhaseState) (w : Nat)
    (h : (pushWord s w).2 = false) :
    s.capacity ≤ s.count ∧ (pushWord s w).1 = s := by
  constructor
  · have hnot : ¬ s.count < s.capacity := by
      intro hlt
      have ht : (pushWord s w).2 = true := (pushWord_spec s w).1.mpr hlt
      rw [ht] at h
      exact absurd h (by simp)
    omega
  · exact (pushWord_spec s w).2.2 h

theorem abort_branch_guarded (s : PhaseState) (w : Nat) (k refuseOff errOff : Nat)
    (h : (pushWord s w).2 = false) :
    (abortOut s k refuseOff errOff).res = .aborted ∧
    (abortOut s k refuseOff errOff).state = { s with error := some ⟨.aborted, .sinkAbort, errOff⟩, refusal := some ⟨TAPE_REJECT_NONCHARACTER, refuseOff⟩ } := by
  exact ⟨rfl, rfl⟩

end Safety

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.Safety.val_ite
#print axioms Zjson.ParserProof.ModelFull.Safety.scalarAtRun_total
#print axioms Zjson.ParserProof.ModelFull.Safety.all_runs_total
#print axioms Zjson.ParserProof.ModelFull.Safety.pushWord_fail_full
#print axioms Zjson.ParserProof.ModelFull.Safety.abort_branch_guarded
