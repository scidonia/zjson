/-
Extern-boundary source-closure walls. The three pinned wall-row `@memset`/`@memcpy`
call sites are closed by `ExternBuiltinsClosure`; the three extern/CPython
declaration and call boundary rows remain.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ExternBuiltinsClosure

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
      reason := "declaration source-encoded as ExternDecl; CPython object-boundary call semantics remain the explicit ExternOracle boundary" } ]

end Zjson.Theory.ZigSubset.SourceClosure
