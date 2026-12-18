/-
Comptime-table, method, pointer-field, SIMD and float source-closure walls.
The `Buffer.appendShortFloat` adapter slice is source-encoded and denoted in
`BufferShortFloatClosure.lean`, the fused status initialisation store is
source-encoded and proved in `SinkStatusStoreClosure.lean`, and the
function-pointer `owner.grow` orelse-return is source-encoded and proved in
`OwnerGrowClosure.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
-- Imported so the wall manifest's import closure carries the closed fused
-- `pow10` table's source denotation (`SourceFormsClosures.lean`).
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Zjson.Theory.ZigSubset.SourceClosure.BufferShortFloatClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.OwnerGrowClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsSourceForms : List WallRow :=
  [ -- G3: the token_end, hex_nibble and escape_table blk initializers are
    -- source-encoded and executed by the comptime initializer model; their
    -- recorded table data equals the source initializer result.  The
    -- remaining rows are float forms.
    -- G4: function-pointer owner method receiver call closed in OwnerGrowClosure.
    -- G6: float arithmetic, formatting, and conversion builtins.  The fused
    -- `pow10` f64 array table is source-encoded and denoted
    -- (`SourceFormsClosures.lean`), so its row is closed, and the fused
    -- `materializeInner` status store row is closed in
    -- `SinkStatusStoreClosure.lean`.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
      status := "wall"
      reason := "std.fmt.float.render scientific formatting is the open float-renderer boundary (EncoderFloatBoundary std-scientific-render/std-shortest-decimal gaps); Z0 carries f64 only as a bit pattern with no float arithmetic or comparison" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;"
      status := "wall"
      reason := "std.fmt.parseInt is std-library decimal parsing outside Z0; the signed scientific-exponent text parse is not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      status := "wall"
      reason := "@floatFromInt/@intFromFloat and f64 arithmetic/comparison are not modeled; Z0 carries f64 only as a bit pattern (EncoderFloatBoundary f64-short-form/zig-primitive-lowering gaps)" } ]

end Zjson.Theory.ZigSubset.SourceClosure
