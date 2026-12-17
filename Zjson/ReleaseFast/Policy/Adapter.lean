/-
# Model-side exposure of the policy refusal

`publicRefusal` and `adapterOut` model the pinned `fold_walk` aborted branch
model-side: the refusal pair of an aborted result rendered as the public
`invalid`/`noncharacter` error. They are not the compiled adapter's opaque
`expose`; the boundary composition owns that.
-/
import Zjson.ReleaseFast.Policy.Refusal
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.ModelFull.Strings

set_option autoImplicit false

namespace Zjson.ReleaseFast.Policy

open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.JsonSurface.Writer (packedWord)

/-- The refusal pair a policy abort exposes: the refusal cell of an aborted
result, or `none` otherwise. -/
def publicRefusal (o : FullOut) : Option Refusal :=
  match o.res with
  | .aborted => o.state.refusal
  | _ => none

/-- Render the tape refusal word `noncharacter` as the public invalid error with
reason `noncharacter` and the refusal offset. -/
def exposeNoncharacter (r : Refusal) : Option LoadsError :=
  if r.reason = TAPE_REJECT_NONCHARACTER then
    some ⟨.invalid, .noncharacter, r.offset⟩
  else none

/-- The model-side adapter exposure: the abort's refusal pair and its public
rendering. -/
def adapterOut (o : FullOut) : Option LoadsError :=
  (publicRefusal o).bind exposeNoncharacter

/-- The body step exposes the recorded refusal pair, not the internal offset. -/
theorem publicRefusal_policyBodyFull {base : PhaseInput} {s : PhaseState}
    {quote close k «at» surIdx : Nat} {sur : Bool}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hscan : policyScan s.doc quote close = ⟨true, sur, «at», surIdx⟩) :
    publicRefusal (policyBodyFull base quote close k s) =
      some ⟨TAPE_REJECT_NONCHARACTER, quote + 1 + «at»⟩ := by
  rw [policyBodyFull_of_noncharacter hspan hb hscan]
  simp [publicRefusal, abortOut]

/-- The model-side adapter exposes `invalid`, `noncharacter`, and the byte
offset `quote+1+at`. -/
theorem adapterOut_policyBodyFull {base : PhaseInput} {s : PhaseState}
    {quote close k «at» surIdx : Nat} {sur : Bool}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hscan : policyScan s.doc quote close = ⟨true, sur, «at», surIdx⟩) :
    adapterOut (policyBodyFull base quote close k s) =
      some ⟨.invalid, .noncharacter, quote + 1 + «at»⟩ := by
  rw [policyBodyFull_of_noncharacter hspan hb hscan]
  simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]

/-- With `at > 0` the internal sink-abort offset and the public refusal offset
are numerically distinct as well as living in different cells. -/
theorem policyBodyFull_internal_error_distinct {base : PhaseInput} {s : PhaseState}
    {quote close k «at» surIdx : Nat} {sur : Bool}
    (hspan : RawSpanOk s.doc base.n quote close)
    (hb : ModelFull.bodyVerdict s.doc quote close = none)
    (hscan : policyScan s.doc quote close = ⟨true, sur, «at», surIdx⟩)
    (hat : 0 < «at») :
    (policyBodyFull base quote close k s).state.error =
      some ⟨.aborted, .sinkAbort, quote + 1⟩ ∧
    (policyBodyFull base quote close k s).state.refusal =
      some ⟨TAPE_REJECT_NONCHARACTER, quote + 1 + «at»⟩ ∧
    quote + 1 ≠ quote + 1 + «at» := by
  obtain ⟨-, herr, href⟩ := policyBodyFull_noncharacter_outcome hspan hb hscan
  exact ⟨herr, href, by omega⟩

/-- The body step selected by the pinned compile-time `validate_only`/`policy`
flags and the runtime `any_hi` gate: the policy arm runs the new policy step,
the other arms the existing body step. -/
def policyArmBody (cfg : WalkConfig) (st : Staged) (quote close k : Nat) : FullOut :=
  if (cfg.validateOnly && cfg.policy && st.anyHi) = true then
    policyBodyFull (stagedBase st) quote close k (stagedState st)
  else
    stringCoreFull (stagedBase st) quote close k (stagedState st)

/-- On the scored validate-only policy arm the arm-dispatched body step reduces
to the policy abort at the recorded offsets, and the model-side adapter exposes
the public pair. -/
theorem policyArm_exposure {st : Staged} {quote close «at» surIdx : Nat} {sur : Bool}
    (harm : PolicyArm stagedCfgPol st)
    (hspan : RawSpanOk st.doc st.n quote close)
    (hb : ModelFull.bodyVerdict st.doc quote close = none)
    (hscan : policyScan st.doc quote close = ⟨true, sur, «at», surIdx⟩) :
    policyArmBody stagedCfgPol st quote close 0 =
      abortOut (stagedState st) 0 (quote + 1 + «at») (quote + 1) ∧
    adapterOut (policyArmBody stagedCfgPol st quote close 0) =
      some ⟨.invalid, .noncharacter, quote + 1 + «at»⟩ := by
  have harmBody : policyArmBody stagedCfgPol st quote close 0 =
      policyBodyFull (stagedBase st) quote close 0 (stagedState st) := by
    simp [policyArmBody, harm.validateOnly, harm.policyTrue, harm.anyHiTrue]
  have hmain : policyBodyFull (stagedBase st) quote close 0 (stagedState st) =
      abortOut (stagedState st) 0 (quote + 1 + «at») (quote + 1) := by
    refine policyBodyFull_of_noncharacter (sur := sur) (surIdx := surIdx) ?_ ?_ ?_
    · simpa [stagedBase, stagedState] using hspan
    · simpa [stagedState] using hb
    · simpa [stagedState] using hscan
  refine ⟨?_, ?_⟩
  · rw [harmBody, hmain]
  · rw [harmBody, hmain]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]

/-- A concrete `Staged` record inhabiting `PolicyArm stagedCfgPol`. -/
def stAtPos : Staged :=
  { n := atPosData.length, doc := atPosData, win := atPosData, ep := [], xp := [],
    nxp := 0, asciiOk := false, noncharHi := true, anyHi := true,
    capacity := atPosData.length + 1, depthLimit := 0 }

theorem policyArm_stAtPos : PolicyArm stagedCfgPol stAtPos := by
  exact policyArm_stagedCfgPol rfl

example :
    adapterOut (policyArmBody stagedCfgPol stAtPos 0 5 0) =
      some ⟨.invalid, .noncharacter, 2⟩ := by
  have hw := policyBodyFull_offset_separation_witness
  have hspan : RawSpanOk stAtPos.doc stAtPos.n 0 5 := by
    simpa [stAtPos, atPosBase, atPosData] using hw.1
  have hb : ModelFull.bodyVerdict stAtPos.doc 0 5 = none := by
    simpa [stAtPos] using hw.2.1
  have hscan : policyScan stAtPos.doc 0 5 =
      ⟨true, false, 1, 18446744073709551615⟩ := by
    simpa [stAtPos] using hw.2.2.1
  simpa using (policyArm_exposure (st := stAtPos) policyArm_stAtPos hspan hb hscan).2

end Zjson.ReleaseFast.Policy
