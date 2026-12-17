/-
Comptime-table, method, pointer-field, SIMD and float source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
-- Imported so the wall manifest's import closure carries the closed fused
-- `pow10` table's source denotation (`SourceFormsClosures.lean`).
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsSourceForms : List WallRow :=
  [ -- G3: the token_end, hex_nibble and escape_table blk initializers are
    -- source-encoded and executed by the comptime initializer model; their
    -- recorded table data equals the source initializer result.  The
    -- remaining rows are method, pointer-field-write and float forms.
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
    -- G6: float arithmetic, formatting, and conversion builtins.  The fused
    -- `pow10` f64 array table is source-encoded and denoted
    -- (`SourceFormsClosures.lean`), so its row is closed.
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
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      status := "wall"
      reason := "float/integer conversion builtins are not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
