/-
Module, ABI, generic-type and layout source-closure walls. The `callconv(.c)`
and `@export` ABI metadata forms are source-encoded and denoted in
`AbiExportClosure.lean`; the CPython DOM extern boundary
(`dom.PyUnicode_New`, X4) is discharged by `ExternalBoundaryDischarge` and
removed, so only the module `@import` row `fused.stdImport` remains.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.AtomicClosure
import Zjson.Theory.ZigSubset.SourceClosure.AbiExportClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsLayoutAbi : List WallRow :=
  [ -- G11/G12: module, ABI, type-generic and layout walls; atomic load/store are
    -- source-encoded and denoted in `AtomicClosure.lean`; `callconv(.c)` and
    -- `@export` metadata are source-encoded and denoted in `AbiExportClosure.lean`.
    -- The `dom.PyUnicode_New` extern boundary is discharged in
    -- `ExternalBoundaryDischarge.lean`; only the `@import` row remains.
    { kind := .importDirective
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const std = @import(\"std\");"
      status := "wall"
      reason := "@import and cross-file module resolution are compile-time forms outside Z0 source encoding; imported std-library semantics are unmodeled" } ]

def wallRowSpansLayoutAbi : List WallRowSpan :=
  [ ⟨"fused.stdImport", "python/src/zigolean_fused_ext.zig",
      "const std = @import(\"std\");", 48, 48⟩ ]

def wallRowFeaturesLayoutAbi : List (String × List String) :=
  [ ("fused.stdImport",
      ["import-directive", "cross-file-module-resolution",
       "compile-time-import-form", "std-library-semantics"]) ]

end Zjson.Theory.ZigSubset.SourceClosure
