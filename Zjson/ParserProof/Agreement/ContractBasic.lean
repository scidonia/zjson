/-
# Simple phase runs: whitespace, error helpers, grammar and literal scans

The whitespace test, the two error-writing helpers, the number grammar scan, and
the literal byte loop. Each run is the pinned helper itself (or a state write of
the helper's error record), so each contract is realized by construction; the
runs leave the phase state unchanged except where the pinned helper writes the
public error.
-/
import Zjson.ParserProof.Agreement.Defs

namespace Zjson.ParserProof.Agreement

open Zjson.ParserProof.Core

/-! ## Runs -/

def isWsRun (c : Nat) (s : PhaseState) : Option (PhaseState × Bool) :=
  some (s, isWsSpace c)

def walkInvalidRun (i : ErrorInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  some ({ s with error := some ⟨.invalid, i.reason, i.offset⟩ }, .invalid)

def walkLimitRun (i : ErrorInput) (s : PhaseState) : Option (PhaseState × LoadsResult) :=
  some ({ s with error := some ⟨.limit, i.reason, i.offset⟩ }, .limit)

def numGrammarRun (i : NumInput) (s : PhaseState) :
    Option (PhaseState × Bool × Option Nat) :=
  some (s, numGrammarRef i)

def neLitRun (i : LitInput) (s : PhaseState) :
    Option (PhaseState × Bool × Option Nat) :=
  some (s, neLitRef i)

/-! ## Realizations -/

theorem Helpers.isWs_contract : isWsContract.Realized isWsRun := by
  intro c s _
  exact ⟨s, isWsSpace c, rfl, rfl, rfl⟩

theorem Error.walkInvalid_contract :
    walkInvalidContract.Realized walkInvalidRun := by
  intro i s _
  exact ⟨_, .invalid, rfl, rfl, rfl⟩

theorem Error.walkLimit_contract :
    walkLimitContract.Realized walkLimitRun := by
  intro i s _
  exact ⟨_, .limit, rfl, rfl, rfl⟩

theorem Number.numGrammar_contract :
    numGrammarContract.Realized numGrammarRun := by
  intro i s _
  exact ⟨s, numGrammarRef i, rfl, rfl, rfl⟩

theorem Literal.neLit_contract :
    neLitContract.Realized neLitRun := by
  intro i s _
  exact ⟨s, neLitRef i, rfl, rfl, rfl⟩

end Zjson.ParserProof.Agreement

#print axioms Zjson.ParserProof.Agreement.Helpers.isWs_contract
#print axioms Zjson.ParserProof.Agreement.Error.walkInvalid_contract
#print axioms Zjson.ParserProof.Agreement.Error.walkLimit_contract
#print axioms Zjson.ParserProof.Agreement.Number.numGrammar_contract
#print axioms Zjson.ParserProof.Agreement.Literal.neLit_contract
