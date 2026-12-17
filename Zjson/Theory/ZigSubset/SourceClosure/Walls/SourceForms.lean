/-
Comptime-table, method, pointer-field, SIMD and float source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsSourceForms : List WallRow :=
  [ -- G3: aggregate/table global data is modeled, but its comptime block
    -- initializer is not executed or source-encoded.
    { kind := .comptimeBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const token_end: [256]bool = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the blk/@splat/for initializer is not executed by Z0" },
    { kind := .comptimeBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const hex_nibble: [256]u8 = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the blk/@splat/while/switch initializer is not executed by Z0" },
    { kind := .comptimeBlock
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const escape_table: [256][8]u8 = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the comptime block initializer is not source-encoded or executed" },
    -- G4: method receivers; scalar pointer-field writes are modeled, so the
    -- remaining pointer-field row is blocked by the other forms in
    -- materializeInner, not by the field write itself.
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "self.ensure(max_short_float);"
      status := "wall"
      reason := "the dumps Buffer method slice is not source-encoded; supplied-signature method-call lowering is modeled, but the slice also uses buffer/float forms outside the source subset" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse"
      status := "wall"
      reason := "function-pointer owner method call is not modeled" },
    { kind := .pointerFieldWrite
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "out.status = sink.status_ok;"
      status := "wall"
      reason := "the scalar pointer-field write form is encoded, but materializeInner also uses try/catch, defer, method calls, and extern calls that are not modeled" },
    -- G5: array `@splat` is modeled and witnessed (`Features.lean`), but the
    -- containing token_end comptime block is still unencoded; remaining SIMD
    -- forms are other SIMD uses (vector @ctz/@clz remain unmodeled).
    { kind := .simdVector
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "var t: [256]bool = @splat(false);"
      status := "wall"
      reason := "array @splat is modeled and witnessed, but the containing token_end comptime block initializer is not executed or source-encoded" },
    -- G6: float arithmetic, formatting, and tables.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
      status := "wall"
      reason := "float arithmetic, comparison, and std.fmt formatting are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;"
      status := "wall"
      reason := "float text parsing and formatting are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const pow10 = [_]f64{"
      status := "wall"
      reason := "f64 array literal and float lookup tables are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      status := "wall"
      reason := "float/integer conversion builtins are not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
