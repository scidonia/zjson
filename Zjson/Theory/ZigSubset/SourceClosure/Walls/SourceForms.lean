/-
Comptime-table, method, pointer-field, SIMD and float source closures.

The two former float wall rows (`dumps.floatRenderScientific`,
`dumps.floatFromInt`) are retired and discharged at the named X3 boundary in
`FloatExternalDischarges.lean`:
`dumps_floatRenderScientific_x3_discharge` ties the scientific renderer row to
the pinned Zig 0.17.1 renderer source identity and compiler lowering boundary
(`StdFloatRenderBoundary`), and `dumps_floatFromInt_x3_discharge` ties the
int-to-f64 row to the compiler lowering assumption plus the stock
transcription and round-trip pins (`FloatFromIntBoundary`).  The remaining
closures (`Buffer.appendShortFloat`, fused status store, `owner.grow`,
`keyFloatText` parse) are source-encoded and denoted in their own closure
modules.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
-- Imported so the wall manifest's import closure carries the closed fused
-- `pow10` table's source denotation (`SourceFormsClosures.lean`).
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Zjson.Theory.ZigSubset.SourceClosure.BufferShortFloatClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.OwnerGrowClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdFmtParseIntClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

/-- No source-form slice remains walled: the two former float rows are
retired and discharged in `FloatExternalDischarges.lean`. -/
def wallRowsSourceForms : List WallRow := []

/-- The source-form family contributes no residual Z0 wall spans. -/
def wallRowSpansSourceForms : List WallRowSpan := []

/-- The source-form family contributes no residual feature rows. -/
def wallRowFeaturesSourceForms : List (String × List String) := []

theorem wallRowsSourceForms_empty : wallRowsSourceForms = [] := by rfl

theorem wallRowSpansSourceForms_empty : wallRowSpansSourceForms = [] := by rfl

theorem wallRowFeaturesSourceForms_empty :
    wallRowFeaturesSourceForms = [] := by rfl

end Zjson.Theory.ZigSubset.SourceClosure
