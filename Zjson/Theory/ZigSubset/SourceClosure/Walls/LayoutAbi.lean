/-
Module, ABI, generic-type and layout source-closure walls. The `callconv(.c)`
and `@export` ABI metadata forms are source-encoded and denoted in
`AbiExportClosure.lean`; the remaining rows are module import and CPython DOM
extern boundaries.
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
    { kind := .importDirective
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const std = @import(\"std\");"
      status := "wall"
      reason := "@import and cross-file module resolution are compile-time forms outside Z0 source encoding; imported std-library semantics are unmodeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_dom.zig"
      lineAnchor := "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;"
      status := "wall"
      reason := "declaration is not source-encoded and CPython DOM extern-function boundary semantics are not modeled; PyUnicode_New's call and compact-string layout are part of the external X4 interpreter/ABI boundary (the PyObject record layout is source-derived in LayoutClosure)" } ]

end Zjson.Theory.ZigSubset.SourceClosure
