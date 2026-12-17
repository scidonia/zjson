/-
The `scalarAt` model: each of the three recorded `llzig_gap_recover` calls' T3
precondition and caller-view outcome at the model's computed argument and memory
values.

`k < nix` is derived from the ABI bound `ixLen < 2^64 - 1`, not taken as a free
site field.  The theorems quantify over a `World`, the representation,
`WorldWF` and the phase precondition; the only extern trust is
`ExternalAssumptions`.
-/
import Zjson.ParserProof.SourceModel.Sites
import Zjson.ParserProof.Consume.ExternPost

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.Consume

/-! ## Preconditions at the computed arguments -/

theorem gapRecover707_model_contractPre (W : World) (i : ScalarInput) {s : PhaseState}
    (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    GapRecoverPre (World.mem W) (gapRecover707Arg W.env) := by
  have hk : i.k < i.base.ep.length := hpre.2.2.1
  have hkmax : i.k < 18446744073709551615 := gapRecover_kLtNix hrep h hk
  refine gapRecover_pre_of
    (by show W.p < W.n; rw [hrep.p, hrep.n]; exact hpre.2.1)
    (by show W.k < 18446744073709551615; rw [hrep.k]; exact hkmax)
    (by show W.k < W.ixLen; rw [hrep.k, hrep.ixLen]; exact hk)
    (gapRecoverEntryPre_of_world W h .hasErr707 .gapOff707)
    (gapRecover707MemPre_of_world W h)
#print axioms gapRecover707_model_contractPre

theorem gapRecover735_model_contractPre (W : World) (i : ScalarInput) {s : PhaseState}
    (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    GapRecoverPre (World.mem W) (gapRecover735Arg W.env) := by
  have hk : i.k < i.base.ep.length := hpre.2.2.1
  have hkmax : i.k < 18446744073709551615 := gapRecover_kLtNix hrep h hk
  refine gapRecover_pre_of
    (by show W.p < W.n; rw [hrep.p, hrep.n]; exact hpre.2.1)
    (by show W.k < 18446744073709551615; rw [hrep.k]; exact hkmax)
    (by show W.k < W.ixLen; rw [hrep.k, hrep.ixLen]; exact hk)
    (gapRecoverEntryPre_of_world W h .hasErr735 .gapOff735)
    (gapRecover735MemPre_of_world W h)
#print axioms gapRecover735_model_contractPre

theorem gapRecover744_model_contractPre (W : World) (i : ScalarInput) {s : PhaseState}
    (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    GapRecoverPre (World.mem W) (gapRecover744Arg W.env) := by
  have hk : i.k < i.base.ep.length := hpre.2.2.1
  have hkmax : i.k < 18446744073709551615 := gapRecover_kLtNix hrep h hk
  refine gapRecover_pre_of
    (by show W.p < W.n; rw [hrep.p, hrep.n]; exact hpre.2.1)
    (by show W.k < 18446744073709551615; rw [hrep.k]; exact hkmax)
    (by show W.k < W.ixLen; rw [hrep.k, hrep.ixLen]; exact hk)
    (gapRecoverEntryPre_of_world W h .hasErr744 .gapOff744)
    (gapRecover744MemPre_of_world W h)
#print axioms gapRecover744_model_contractPre

/-! ## Caller-view outcomes -/

theorem gapRecover707_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : ScalarInput) {s : PhaseState} (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    ∃ m o, GapRecoverOutcome (World.mem W) m (gapRecover707Arg W.env) o :=
  gapRecover_consume hA (gapRecover707_model_contractPre W i hrep h hpre)
#print axioms gapRecover707_model_outcome

theorem gapRecover735_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : ScalarInput) {s : PhaseState} (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    ∃ m o, GapRecoverOutcome (World.mem W) m (gapRecover735Arg W.env) o :=
  gapRecover_consume hA (gapRecover735_model_contractPre W i hrep h hpre)
#print axioms gapRecover735_model_outcome

theorem gapRecover744_model_outcome (hA : ExternalAssumptions) (W : World)
    (i : ScalarInput) {s : PhaseState} (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    ∃ m o, GapRecoverOutcome (World.mem W) m (gapRecover744Arg W.env) o :=
  gapRecover_consume hA (gapRecover744_model_contractPre W i hrep h hpre)
#print axioms gapRecover744_model_outcome

/-! ## The three-site assembly, in table order -/

/-- All three recorded `scalarAt` `llzig_gap_recover` calls (707, 735, 744), one
caller-view outcome per call, at the model's computed arguments and memory. -/
theorem scalarAt_model_externOutcomes (hA : ExternalAssumptions) (W : World)
    (i : ScalarInput) {s : PhaseState} (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hpre : scalarAtContract.pre i s) :
    (∃ m₁ o₁, GapRecoverOutcome (World.mem W) m₁ (gapRecover707Arg W.env) o₁) ∧
    (∃ m₂ o₂, GapRecoverOutcome (World.mem W) m₂ (gapRecover735Arg W.env) o₂) ∧
    (∃ m₃ o₃, GapRecoverOutcome (World.mem W) m₃ (gapRecover744Arg W.env) o₃) :=
  ⟨gapRecover707_model_outcome hA W i hrep h hpre,
   gapRecover735_model_outcome hA W i hrep h hpre,
   gapRecover744_model_outcome hA W i hrep h hpre⟩
#print axioms scalarAt_model_externOutcomes

end Zjson.ParserProof.SourceModel
