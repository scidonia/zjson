/-
Module, ABI, generic-type, layout and synchronization source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsLayoutAbi : List WallRow :=
  [ -- G11/G12: module, ABI, type-generic, layout and synchronization walls.
    { kind := .importDirective
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const std = @import(\"std\");"
      status := "wall"
      reason := "@import and cross-file module resolution are not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "callconv(.c)"
      status := "wall"
      reason := "the C calling convention and exported ABI boundary are outside both denotations" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@export(&materialize, .{"
      status := "wall"
      reason := "@export wiring and the exported symbol boundary are not modeled" },
    { kind := .anytypeParam
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "inline fn sinkFail(c: anytype, e: Fail) c_int {"
      status := "wall"
      reason := "anytype parameters are not modeled" },
    { kind := .comptimeType
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "fn Ctx(comptime S: type) type {"
      status := "wall"
      reason := "comptime type parameters and type-returning containers are not modeled" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_dom.zig"
      lineAnchor := "pub const PyObject = extern struct {"
      status := "wall"
      reason := "CPython extern struct layout declarations are not derived from source; Z0 supplies aggregate layout only through a LayoutTable for comptime checks" },
    { kind := .externBoundary
      source := "python/src/zigolean_dom.zig"
      lineAnchor := "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;"
      status := "wall"
      reason := "CPython DOM extern-function boundary semantics are not modeled" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "const S1Carry = extern struct {"
      status := "wall"
      reason := "extern struct C layout is not derived; Z0 supplies aggregate layout only through a LayoutTable for comptime checks" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (@sizeOf(S1Carry) != 24) @compileError(\"s1_carry layout\");"
      status := "wall"
      reason := "@sizeOf aggregate layout assertions are not verified from source declarations; only supplied LayoutTable facts are checked" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (@offsetOf(LoadsError, \"offset\") != 8) @compileError(\"loads_error offset\");"
      status := "wall"
      reason := "@offsetOf aggregate field offsets are not derived from source declarations; only supplied LayoutTable facts are checked" },
    { kind := .atomicAccess
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {"
      status := "wall"
      reason := "atomics and volatile synchronization are not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
