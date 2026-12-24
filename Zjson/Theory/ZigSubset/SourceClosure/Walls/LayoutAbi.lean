/-
Module, ABI, generic-type and layout source closures. The `callconv(.c)`
and `@export` ABI metadata forms are source-encoded and denoted in
`AbiExportClosure.lean`; the CPython DOM extern boundary
(`dom.PyUnicode_New`, X4) is discharged by `ExternalBoundaryDischarge` and
removed. The former module `@import` row `fused.stdImport` is retired and
discharged at the named X3 boundary in `FloatExternalDischarges.lean`
(`fused_stdImport_x3_discharge`, `StdImportBoundary`, which ties the row to
`zigCompilerLoweringAssumption`, `stockZigTranscription`,
`scanConstImport_rejected`, `Z0NoImportBuiltin`, and the pinned Zig 0.17.1
float source identity). No module, ABI, generic-type or layout row remains
walled.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.AtomicClosure
import Zjson.Theory.ZigSubset.SourceClosure.AbiExportClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

/-- No module, ABI, generic-type or layout slice remains walled: the former
`@import` row is retired and discharged in `FloatExternalDischarges.lean`. -/
def wallRowsLayoutAbi : List WallRow := []

/-- The layout/ABI family contributes no residual Z0 wall spans. -/
def wallRowSpansLayoutAbi : List WallRowSpan := []

/-- The layout/ABI family contributes no residual feature rows. -/
def wallRowFeaturesLayoutAbi : List (String × List String) := []

theorem wallRowsLayoutAbi_empty : wallRowsLayoutAbi = [] := by rfl

theorem wallRowSpansLayoutAbi_empty : wallRowSpansLayoutAbi = [] := by rfl

theorem wallRowFeaturesLayoutAbi_empty :
    wallRowFeaturesLayoutAbi = [] := by rfl

end Zjson.Theory.ZigSubset.SourceClosure
