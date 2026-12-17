/-
Extern-boundary and missing-builtin source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsExternBuiltins : List WallRow :=
  [ -- G11: extern/CPython boundaries. The fused declarations are
    -- source-encoded as Z0 `ExternDecl`s in `ExternDecls`, but their call
    -- semantics remain the explicit `ExternOracle` boundary rather than a
    -- discharged model, so the boundary wall rows stay.
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;"
      status := "wall"
      reason := "declaration source-encoded as ExternDecl; extern/CPython call semantics remain the explicit ExternOracle boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "extern fn malloc(n: usize) ?*anyopaque;"
      status := "wall"
      reason := "allocator/extern boundary semantics are not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;"
      status := "wall"
      reason := "declaration source-encoded as ExternDecl; CPython object-boundary call semantics remain the explicit ExternOracle boundary" },
    -- G12: missing builtins and unsupported forms.
    { kind := .intFromBool
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@intFromBool(key)"
      status := "wall"
      reason := "@intFromBool is not modeled (not needed by the currently encoded predicate and options targets)" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@memset(raw[0..before], 0);"
      status := "wall"
      reason := "@memset executable semantics are not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@memcpy(raw[before .. before + len], doc[0..len]);"
      status := "wall"
      reason := "@memcpy executable semantics are not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const log2v: u32 = 63 - @clz(v | 1);"
      status := "wall"
      reason := "@clz is not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@memset(self.heads[0..], no_index);"
      status := "wall"
      reason := "@memset executable semantics are not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
