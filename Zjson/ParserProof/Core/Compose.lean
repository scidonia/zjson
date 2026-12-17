/-
# Composition of phase contracts

The one stated theorem of this item: two realized phase contracts over distinct
input records compose sequentially through an explicit adapter. The `Unit` and
`okParseContract`/`okValueContract` witnesses check the law is non-vacuous; the
`ParseInput → ValueInput` adapter is a shape witness for the pinned
`parseValueAt`→`valueAtToken` call, not a realization of those two contracts.
-/
import Zjson.ParserProof.Core.Phases

namespace Zjson.ParserProof.Core

/-- Sequential composition preserves realization. The composed precondition
carries the link between the first contract's postcondition and the second's
precondition, so no separate hypothesis is needed. -/
theorem PhaseContract.realized_seq {I₁ I₂ O : Type}
    {c₁ : PhaseContract I₁ O} {c₂ : PhaseContract I₂ O} {adapt : I₁ → I₂}
    {run₁ : I₁ → PhaseState → Option (PhaseState × O)}
    {run₂ : I₂ → PhaseState → Option (PhaseState × O)}
    (h₁ : c₁.Realized run₁) (h₂ : c₂.Realized run₂) :
    (c₁.seq c₂ adapt).Realized
      (fun i s => (run₁ i s).bind fun p => run₂ (adapt i) p.1) := by
  intro i s hpre
  obtain ⟨hpre₁, hlink⟩ := hpre
  obtain ⟨s₁, r₁, hrun₁, hpost₁⟩ := h₁ i s hpre₁
  obtain ⟨s₂, r₂, hrun₂, hpost₂⟩ := h₂ (adapt i) s₁ (hlink s₁ r₁ hpost₁)
  refine ⟨s₂, r₂, ?_, ?_⟩
  · simp [hrun₁, hrun₂]
  · show ∃ s'' r₁, c₁.post i s s'' r₁ ∧ c₂.post (adapt i) s'' s₂ r₂
    exact ⟨s₁, r₁, hpost₁, hpost₂⟩

/-! ## Non-vacuity witnesses -/

private def okContract : PhaseContract Unit LoadsResult :=
  { phase := .walk
    span := ⟨0, 0⟩
    pre := fun _ _ => True
    post := fun _ s s' r => s' = s ∧ r = .ok
    laterProof := "none"
    externs := [] }

private def okRun : Unit → PhaseState → Option (PhaseState × LoadsResult) :=
  fun _ s => some (s, .ok)

example : okContract.Realized okRun := by
  intro i s _
  refine ⟨s, .ok, rfl, ?_⟩
  constructor <;> rfl

example : (okContract.seq okContract id).Realized
      (fun i s => (okRun i s).bind fun p => okRun (id i) p.1) := by
  apply PhaseContract.realized_seq
  · intro i s _
    refine ⟨s, .ok, rfl, ?_⟩
    constructor <;> rfl
  · intro i s _
    refine ⟨s, .ok, rfl, ?_⟩
    constructor <;> rfl

private def adaptParse (i : ParseInput) : ValueInput :=
  { base := i.base
    p := i.base.ep.getD i.k 0
    depth := i.depth
    k := i.k + 1
    ip := i.base.ep.getD (i.k + 1) 0 }

-- The composed contract value at the pinned `parseValueAt`→`valueAtToken` call
-- shape. `p` is the pre-increment `ep[c.k]`; the dispatch is entered with
-- `c.k` already incremented and reads `ep[k]`. This is a shape witness, not a
-- realization claim.
example : PhaseContract ParseInput LoadsResult :=
  parseValueAtContract.seq valueAtTokenContract adaptParse

-- The adapter's entry index and entry value are the pinned post-increment
-- call's, so the second contract's index equation holds by construction.
example (i : ParseInput) :
    (adaptParse i).ip = (adaptParse i).base.ep.getD (adaptParse i).k 0 := rfl

private def okParseContract : PhaseContract ParseInput LoadsResult :=
  { phase := .parseValueAt
    span := ⟨413, 422⟩
    pre := fun _ _ => True
    post := fun _ s s' r => s' = s ∧ r = .ok
    laterProof := "none"
    externs := [] }

private def okValueContract : PhaseContract ValueInput LoadsResult :=
  { phase := .valueAtToken
    span := ⟨435, 484⟩
    pre := fun _ _ => True
    post := fun _ s s' r => s' = s ∧ r = .ok
    laterProof := "none"
    externs := [] }

private def okRunParse : ParseInput → PhaseState → Option (PhaseState × LoadsResult) :=
  fun _ s => some (s, .ok)

private def okRunValue : ValueInput → PhaseState → Option (PhaseState × LoadsResult) :=
  fun _ s => some (s, .ok)

example : okParseContract.Realized okRunParse := by
  intro i s _
  refine ⟨s, .ok, rfl, ?_⟩
  constructor <;> rfl

example : okValueContract.Realized okRunValue := by
  intro i s _
  refine ⟨s, .ok, rfl, ?_⟩
  constructor <;> rfl

example : (okParseContract.seq okValueContract adaptParse).Realized
      (fun i s => (okRunParse i s).bind fun p => okRunValue (adaptParse i) p.1) := by
  apply PhaseContract.realized_seq
  · intro i s _
    refine ⟨s, .ok, rfl, ?_⟩
    constructor <;> rfl
  · intro i s _
    refine ⟨s, .ok, rfl, ?_⟩
    constructor <;> rfl

#print axioms PhaseContract.realized_seq

end Zjson.ParserProof.Core
