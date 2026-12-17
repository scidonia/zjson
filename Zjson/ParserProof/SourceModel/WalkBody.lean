/-
The `walkBody` model: each of the six recorded extern calls' T3 precondition,
and its caller-view outcome, at the model's computed argument and memory values.

These theorems quantify over a `World`, the scalar representation, `WorldWF` and
the phase precondition; they take no site record as a hypothesis and use no
`BodyScanSite.nEq`.  The only extern trust is `ExternalAssumptions`.
-/
import Zjson.ParserProof.SourceModel.Sites
import Zjson.ParserProof.Consume.ExternPost

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.Consume

/-! ## Preconditions at the computed arguments -/

theorem validateBody_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ValidateBodyPre (World.mem W) (validateBodyArg W.env) :=
  validateBody_pre_of
    (by show W.quote < W.close; rw [hrep.quote, hrep.close]; exact hpre.2.1)
    (validateBodyMemPre_of_world W h)
#print axioms validateBody_model_contractPre

theorem bodyScan319_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    BodyScanPre (World.mem W) (bodyScan319Arg W.env) :=
  bodyScan319MemPre_of_world W h
#print axioms bodyScan319_model_contractPre

theorem bodyScan366_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    BodyScanPre (World.mem W) (bodyScan366Arg W.env) :=
  bodyScan366MemPre_of_world W h
#print axioms bodyScan366_model_contractPre

theorem bodyScan391_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    BodyScanPre (World.mem W) (bodyScan391Arg W.env) :=
  bodyScan391MemPre_of_world W h
#print axioms bodyScan391_model_contractPre

theorem stringBody_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    StringBodyPre (World.mem W) (stringBodyArg W.env) := by
  refine stringBody_pre_of
    (by show W.quote < W.close; rw [hrep.quote, hrep.close]; exact hpre.2.1)
    (by show W.close ≤ W.n; exact h.closeLeN) ⟨rfl, rfl⟩ ?_
  exact stringBodyMemPre_of_world W h
#print axioms stringBody_model_contractPre

theorem sourceOffset_model_contractPre (W : World) (i : BodyInput) {s : PhaseState}
    (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    SourceOffsetPre (World.mem W) (sourceOffsetArg W.env) :=
  sourceOffset_pre_of
    (by show W.quote < W.close; rw [hrep.quote, hrep.close]; exact hpre.2.1)
    (by show W.close ≤ W.n; exact h.closeLeN)
    (sourceOffsetMemPre_of_world W h)
#print axioms sourceOffset_model_contractPre

/-! ## Caller-view outcomes -/

theorem validateBody_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m' o, ValidateBodyOutcome (World.mem W) m' (validateBodyArg W.env) o :=
  validateBody_consume hA (validateBody_model_contractPre W i hrep h hpre)
#print axioms validateBody_model_outcome

theorem bodyScan319_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m o, BodyScanOutcome (World.mem W) m (bodyScan319Arg W.env) o :=
  bodyScan_consume hA (bodyScan319_model_contractPre W i hrep h hpre)
#print axioms bodyScan319_model_outcome

theorem bodyScan366_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m o, BodyScanOutcome (World.mem W) m (bodyScan366Arg W.env) o :=
  bodyScan_consume hA (bodyScan366_model_contractPre W i hrep h hpre)
#print axioms bodyScan366_model_outcome

theorem bodyScan391_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m o, BodyScanOutcome (World.mem W) m (bodyScan391Arg W.env) o :=
  bodyScan_consume hA (bodyScan391_model_contractPre W i hrep h hpre)
#print axioms bodyScan391_model_outcome

theorem stringBody_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m' o, StringBodyOutcome (World.mem W) m' (stringBodyArg W.env) o :=
  stringBody_consume hA (stringBody_model_contractPre W i hrep h hpre)
#print axioms stringBody_model_outcome

theorem sourceOffset_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    ∃ m' o, SourceOffsetOutcome (World.mem W) m' (sourceOffsetArg W.env) o :=
  sourceOffset_consume hA (sourceOffset_model_contractPre W i hrep h hpre)
#print axioms sourceOffset_model_outcome

/-! ## The six-site assembly, in table order -/

/-- All six recorded `walkBody` extern calls, one caller-view outcome per call,
at the model's computed arguments and memory, in table order:
`llzig_validate_body` 308, `llzig_body_scan` 319, `llzig_string_body` 347,
`llzig_body_scan` 366, `llzig_source_offset` 373, `llzig_body_scan` 391. -/
theorem walkBody_model_externOutcomes (hA : ExternalAssumptions) (W : World)
    (i : BodyInput) {s : PhaseState} (hrep : BodyWorldRep i W) (h : WorldWF W)
    (hpre : walkBodyContract.pre i s) :
    (∃ m₁ o₁, ValidateBodyOutcome (World.mem W) m₁ (validateBodyArg W.env) o₁) ∧
    (∃ m₂ o₂, BodyScanOutcome (World.mem W) m₂ (bodyScan319Arg W.env) o₂) ∧
    (∃ m₃ o₃, StringBodyOutcome (World.mem W) m₃ (stringBodyArg W.env) o₃) ∧
    (∃ m₄ o₄, BodyScanOutcome (World.mem W) m₄ (bodyScan366Arg W.env) o₄) ∧
    (∃ m₅ o₅, SourceOffsetOutcome (World.mem W) m₅ (sourceOffsetArg W.env) o₅) ∧
    (∃ m₆ o₆, BodyScanOutcome (World.mem W) m₆ (bodyScan391Arg W.env) o₆) :=
  ⟨validateBody_model_outcome hA W i hrep h hpre,
   bodyScan319_model_outcome hA W i hrep h hpre,
   stringBody_model_outcome hA W i hrep h hpre,
   bodyScan366_model_outcome hA W i hrep h hpre,
   sourceOffset_model_outcome hA W i hrep h hpre,
   bodyScan391_model_outcome hA W i hrep h hpre⟩
#print axioms walkBody_model_externOutcomes

end Zjson.ParserProof.SourceModel
