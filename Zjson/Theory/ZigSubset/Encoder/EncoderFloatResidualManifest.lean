/-
Exact remaining float-realization manifest summary and the unrealizability of
the refined float wall at Lean's primitive operations.

`floatResidualManifest_exact` records the exact row counts of the remaining
wall manifests and the discharged X3 compiler boundary at `leanFloatOps`.
`not_zigFloatRealizationWall_leanFloatOps` transports the wall's
`ShortFormPolicy` along `shortForm_eq` to `zigShortFormBytes leanFloatOps` and
contradicts the refuted D1 short-form policy, so no `ZigFloatRealizationWall`
exists over the Lean primitive record.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.Encoder.RefinementWalls

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps

theorem floatResidualManifest_exact :
    Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 1 ∧
    Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 3 ∧
    Zjson.Theory.ZigSubset.Encoder.floatRealizationResidualGaps.length = 3 ∧
    Zjson.Theory.ZigSubset.Encoder.floatLoweringBlockers.length = 3 ∧
    Zjson.Theory.ZigSubset.Encoder.floatModelResiduals.length = 2 ∧
    FloatX3CompilerBoundary leanFloatOps :=
  ⟨r8Walls_length, floatRealizationGaps_length,
    floatRealizationResidualGaps_shape.1,
    floatLoweringBlockers_shape.1,
    floatModelResiduals_shape.1,
    ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩⟩

theorem not_zigFloatRealizationWall_leanFloatOps :
    ¬ ∃ (t : ZigRyu64Backend) (r : FloatRenderers),
      ZigFloatRealizationWall t leanFloatOps r := by
  intro h
  rcases h with ⟨t, r, hwall⟩
  apply not_shortFormPolicy_leanFloatOps
  rcases hwall.shortPolicy with
    ⟨h0, hneg, hbelow, hmax, hint, hsearch, hnone⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hwall.shortForm_eq 0 (by decide)]
    exact h0
  · rw [← hwall.shortForm_eq (-0.0) (by decide)]
    exact hneg
  · intro f hfin habs hlt
    rw [← hwall.shortForm_eq f hfin]
    exact hbelow f hfin habs hlt
  · intro f hfin hle
    rw [← hwall.shortForm_eq f hfin]
    exact hmax f hfin hle
  · intro f m hfin hle9 hlt hsel
    rw [← hwall.shortForm_eq f hfin]
    exact hint f m hfin hle9 hlt hsel
  · intro f k m hfin hle9 hlt hnof hk1 hk9 hsel hprev
    rw [← hwall.shortForm_eq f hfin]
    exact hsearch f k m hfin hle9 hlt hnof hk1 hk9 hsel hprev
  · intro f hfin hle9 hlt hnof hnosr
    rw [← hwall.shortForm_eq f hfin]
    exact hnone f hfin hle9 hlt hnof hnosr

example : FloatX3CompilerBoundary leanFloatOps :=
  ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩

example : Zjson.Theory.ZigSubset.Encoder.r8Walls.length = 1 :=
  r8Walls_length

example : Zjson.Theory.ZigSubset.Encoder.floatRealizationGaps.length = 3 :=
  floatRealizationGaps_length

example :
    Zjson.Theory.ZigSubset.Encoder.floatRealizationResidualGaps.length = 3 :=
  floatRealizationResidualGaps_shape.1

example :
    Zjson.Theory.ZigSubset.Encoder.floatLoweringBlockers.length = 3 :=
  floatLoweringBlockers_shape.1

example :
    Zjson.Theory.ZigSubset.Encoder.floatModelResiduals.length = 2 :=
  floatModelResiduals_shape.1

example :
    floatRealizationGaps.any (fun r => r.gap == "std-scientific-render") =
      true := by decide

example :
    floatRealizationResidualGaps.any
      (fun r => r.gap == "zig-ryu64-interval-roundtrip") = true := by decide

example :
    floatLoweringBlockers.any (fun r => r.gap == "f64-short-form") =
      true := by decide

example :
    floatModelResiduals.any (fun r => r.gap == "lean-float-round-opaque") =
      true := by decide

#print axioms floatResidualManifest_exact
#print axioms not_zigFloatRealizationWall_leanFloatOps

end Zjson.Theory.ZigSubset.Encoder
