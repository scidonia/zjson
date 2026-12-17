/-
# The scored validate-only policy arm's body step

`policyScan`, `policyBodyFull` and `PolicyArm` define the body step the scored
validate-only policy export runs: the body verdict, then the source-body policy
scan, then the guarded `TAG_STRING` push, in the pinned order, selected by the
compiled validate-only/policy flags and the runtime `any_hi` gate.
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBody.Domains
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

/-- The policy scan over a body span: `tw_body_scan` on the span's body bytes. -/
def policyScan (doc : List Nat) (quote close : Nat) : TwScan :=
  twBodyScan (bodyList doc quote close)

/-- The validate-only policy body step: the body verdict, then the source-body
policy scan, then the guarded `TAG_STRING` push, in the pinned order. -/
def policyBodyFull (base : PhaseInput) (quote close k : Nat) (s : PhaseState) : FullOut :=
  if close < base.n then
    match ModelFull.bodyVerdict s.doc quote close with
    | some x => invOut s k x.1 x.2
    | none =>
        if (policyScan s.doc quote close).nonchar = true then
          abortOut s k (quote + 1 + (policyScan s.doc quote close).nc) (quote + 1)
        else if (pushWord s (packedWord TAG_STRING quote (close + 1))).2 = true then
          okOut (pushWord s (packedWord TAG_STRING quote (close + 1))).1 k
        else abortOut s k (quote + 1) (quote + 1)
  else invOut s k .unexpectedEnd quote

/-- The policy arm's reachability predicate: the compiled validate-only policy
flags and the runtime `any_hi` gate that selects `.pol`. -/
structure PolicyArm (cfg : WalkConfig) (st : Staged) : Prop where
  validateOnly : cfg.validateOnly = true
  emptyFalse : cfg.«empty» = false
  policyTrue : cfg.policy = true
  anyHiTrue : st.anyHi = true
  dispatchPol : dispatchArm st.nxp st.anyHi = .pol

/-- The policy export's configuration and runtime `any_hi` satisfy the
reachability predicate. -/
theorem policyArm_stagedCfgPol {st : Staged} (h : st.anyHi = true) :
    PolicyArm stagedCfgPol st := by
  refine ⟨rfl, rfl, rfl, h, ?_⟩
  rw [h]
  exact dispatchArm_true st.nxp

/-- The reachability predicate is exactly the runtime `any_hi` gate on the
policy export. -/
theorem policyArm_iff_anyHi {st : Staged} :
    PolicyArm stagedCfgPol st ↔ st.anyHi = true := by
  exact ⟨fun hp => hp.anyHiTrue, fun h => policyArm_stagedCfgPol h⟩

end Zjson.ReleaseFast.Policy
