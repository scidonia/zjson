/-
Extern-boundary source-closure walls. The three pinned wall-row `@memset`/`@memcpy`
call sites are closed by `ExternBuiltinsClosure`; the three extern declaration
and call boundary rows remain: the LLVM UTF-8 helper, the allocator, and the
CPython object builder.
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
      reason := "declaration source-encoded as ExternDecl in ExternDecls; the LLVM UTF-8 helper call semantics remain the explicit ExternOracle boundary (X3 compiler/LLVM, not CPython)" },
    { kind := .externBoundary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "extern fn malloc(n: usize) ?*anyopaque;"
      status := "wall"
      reason := "malloc/free call and allocator semantics are not modeled; the dumps extern declarations are not source-encoded and remain the external X5 libc/allocator boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;"
      status := "wall"
      reason := "declaration source-encoded as ExternDecl in ExternDecls; CPython object-boundary call semantics remain the explicit ExternOracle boundary (X4 interpreter/ABI)" } ]

def wallRowSpansExternBuiltins : List WallRowSpan :=
  [ ⟨"fused.leanllvm_json_utf8", "python/src/zigolean_fused_ext.zig",
      "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;", 56, 56⟩,
    ⟨"dumps.malloc", "python/src/zigolean_dumps.zig",
      "extern fn malloc(n: usize) ?*anyopaque;", 17, 17⟩,
    ⟨"fused.zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64⟩ ]

def wallRowFeaturesExternBuiltins : List (String × List String) :=
  [ ("fused.leanllvm_json_utf8",
      ["extern-declaration-source-encoded", "extern-call-semantics",
       "externOracle-boundary", "llvm-utf8-helper", "x3-compiler-llvm"]),
    ("dumps.malloc",
      ["extern-declaration-not-source-encoded", "malloc-call-semantics",
       "free-call-semantics", "allocator-semantics",
       "buffer-growth-allocation-boundary", "x5-libc-allocator"]),
    ("fused.zigolean_tiny_materialize",
      ["extern-declaration-source-encoded", "extern-call-semantics",
       "externOracle-boundary", "cpython-object-builder-boundary",
       "x4-cpython-interpreter-abi"]) ]

end Zjson.Theory.ZigSubset.SourceClosure
