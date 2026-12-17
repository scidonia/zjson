/-
# Non-vacuity witnesses for the policy-walk completion

`divBytes` is the JSON string `"÷"`: a valid non-ASCII document whose encoded
body contains the candidate byte `0xB7`, so the produced staging takes the
modeled dispatch arm. Its staged payload is produced, its reference parse
accepts, and the pinned walk accepts, so `policyWalkComplete` and
`producedPremises_polRefines` are instantiated at it, and the guarded-entry
theorems locate its string body.

`eAcuteBytes` is the non-ASCII `"é"` payload of the skip arm. Its dispatch flag
is false (the body has no candidate byte), which is recorded at
`eAcute_anyHi_false` rather than assumed; the guarded-entry theorems are
instantiated at entry index 0 (the entry array has `n + 8` slots).
-/
import Zjson.ReleaseFast.Public.PolicyWalkComplete
import Zjson.ReleaseFast.Public.WalkWitnesses

set_option maxHeartbeats 4000000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Public
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Policy

namespace Zjson.ReleaseFast.Public

/-! ## The skip-arm payload `"é"` -/

/-- The skip-arm payload's dispatch flag is false: the document is non-ASCII
but its body carries no candidate byte. -/
theorem eAcute_anyHi_false : eAcuteStaged.anyHi = false :=
  eAcute_produced_anyHi

/-- At entry index 0 the payload has an opening quote outside a string. -/
theorem eAcute_guarded : StagedGuarded eAcuteStaged 0 := by
  refine ⟨by with_unfolding_all decide, ?_, by with_unfolding_all decide⟩
  show (alignCarry (docU8 eAcuteStaged.doc eAcuteStaged.n)
    (StagedBodyQuote eAcuteStaged 0)).inside = false
  with_unfolding_all decide

/-- The guarded entry is the opening quote of a strict string literal. -/
theorem eAcute_stringAt :
    ∃ j cs, StringAt .strict eAcuteBytes (StagedBodyQuote eAcuteStaged 0) j cs :=
  stringAt_of_guarded_refOk eAcute_staged eAcute_refOk (k := 0) eAcute_guarded

/-- The entry's reference body scan does not refuse. -/
theorem eAcute_scanCharsEnd_not_error :
    ∀ e : ScanError,
      scanCharsEnd (docView eAcuteStaged.doc eAcuteStaged.n)
        (StagedBodyQuote eAcuteStaged 0 + 1) 0 ≠ .error e := by
  obtain ⟨j, cs, hs⟩ := eAcute_stringAt
  exact scanCharsEnd_staged_not_error_of_stringAt eAcute_staged hs

/-! ## The modeled-arm payload `"÷"` -/

/-- The JSON string `"÷"`: valid UTF-8, non-ASCII, and its body contains the
candidate byte `0xB7`. -/
def divBytes : ByteArray := ByteString.literal [0x22, 0xC3, 0xB7, 0x22]

/-- The produced staged payload at `"÷"`. -/
def divStaged : Staged := stagedOf (adapterOf divBytes) (producedRuntime divBytes)

/-- The pinned call stages `"÷"`. -/
theorem div_staged :
    (producedExecution divBytes).staging = .staged divStaged := by
  change stageOutcomeOf (adapterOf divBytes) (producedRuntime divBytes) = _
  apply stageOutcomeOf_staged <;>
    (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses,
      stagingCheckPasses, allocPasses]) <;>
    with_unfolding_all decide

/-- The produced staging takes the modeled arm: the body carries a candidate
byte and the document is not ASCII. -/
theorem div_anyHi : divStaged.anyHi = true := by
  show (stagedOf (adapterOf divBytes) (producedRuntime divBytes)).anyHi = true
  rw [producedStaged_anyHi]
  with_unfolding_all decide

/-- The pinned walk accepts `"÷"`. -/
theorem div_ok : (pinnedWalk divStaged).res = .ok := by
  with_unfolding_all decide

/-- The reference parser accepts `"÷"`. -/
theorem div_refOk : refOk divBytes :=
  walkSound divBytes divStaged div_staged div_ok

/-- `policyWalkComplete` at a produced modeled-arm payload with an accepted
reference parse. -/
theorem div_policyWalkComplete : (pinnedWalk divStaged).res = .ok :=
  policyWalkComplete divBytes divStaged div_staged div_anyHi div_refOk

/-- The derived model acceptance at the same payload. -/
theorem div_policyRefines : ModelAccepts divStaged :=
  producedPremises_polRefines div_staged div_anyHi div_refOk

/-- At entry index 0 the payload has an opening quote outside a string. -/
theorem div_guarded : StagedGuarded divStaged 0 := by
  refine ⟨by with_unfolding_all decide, ?_, by with_unfolding_all decide⟩
  show (alignCarry (docU8 divStaged.doc divStaged.n)
    (StagedBodyQuote divStaged 0)).inside = false
  with_unfolding_all decide

/-- The guarded entry is the opening quote of a strict string literal. -/
theorem div_stringAt :
    ∃ j cs, StringAt .strict divBytes (StagedBodyQuote divStaged 0) j cs :=
  stringAt_of_guarded_refOk div_staged div_refOk (k := 0) div_guarded

/-- The entry's reference body scan does not refuse. -/
theorem div_scanCharsEnd_not_error :
    ∀ e : ScanError,
      scanCharsEnd (docView divStaged.doc divStaged.n)
        (StagedBodyQuote divStaged 0 + 1) 0 ≠ .error e := by
  obtain ⟨j, cs, hs⟩ := div_stringAt
  exact scanCharsEnd_staged_not_error_of_stringAt div_staged hs

#print axioms Zjson.ReleaseFast.Public.eAcute_anyHi_false
#print axioms Zjson.ReleaseFast.Public.eAcute_guarded
#print axioms Zjson.ReleaseFast.Public.eAcute_stringAt
#print axioms Zjson.ReleaseFast.Public.eAcute_scanCharsEnd_not_error
#print axioms Zjson.ReleaseFast.Public.div_staged
#print axioms Zjson.ReleaseFast.Public.div_anyHi
#print axioms Zjson.ReleaseFast.Public.div_ok
#print axioms Zjson.ReleaseFast.Public.div_refOk
#print axioms Zjson.ReleaseFast.Public.div_policyWalkComplete
#print axioms Zjson.ReleaseFast.Public.div_policyRefines
#print axioms Zjson.ReleaseFast.Public.div_guarded
#print axioms Zjson.ReleaseFast.Public.div_stringAt
#print axioms Zjson.ReleaseFast.Public.div_scanCharsEnd_not_error

end Zjson.ReleaseFast.Public
