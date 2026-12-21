/-
Comptime-table, method, pointer-field, SIMD and float source-closure walls.
The `Buffer.appendShortFloat` adapter slice is source-encoded and denoted in
`BufferShortFloatClosure.lean`, the fused status initialisation store is
source-encoded and proved in `SinkStatusStoreClosure.lean`, the
function-pointer `owner.grow` orelse-return is source-encoded and proved in
`OwnerGrowClosure.lean`, and the `keyFloatText` base-10 `std.fmt.parseInt`
statement is source-encoded and proved in `StdFmtParseIntClosure.lean`.
The two retained float rows (`dumps.floatRenderScientific`,
`dumps.floatFromInt`) remain exact with kernel-checked missing-premise
evidence in `RetainedSourceGaps.lean`: Z0 models `f64` only as a bit pattern,
without float arithmetic/comparison/formatting or numeric int-to-f64 conversion.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
-- Imported so the wall manifest's import closure carries the closed fused
-- `pow10` table's source denotation (`SourceFormsClosures.lean`).
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Zjson.Theory.ZigSubset.SourceClosure.BufferShortFloatClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.OwnerGrowClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdFmtParseIntClosure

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
    -- (`SourceFormsClosures.lean`), the fused `materializeInner` status store
    -- row is closed in `SinkStatusStoreClosure.lean`, and the keyFloatText
    -- base-10 `std.fmt.parseInt` statement is closed in
    -- `StdFmtParseIntClosure.lean`.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
      status := "wall"
      reason := "std.fmt.float.render scientific formatting is outside Z0 source encoding (std-library semantics unmodeled) and is the open float-renderer boundary (EncoderFloatBoundary std-scientific-render/std-shortest-decimal gaps); Z0 carries f64 only as a bit pattern with no float arithmetic or comparison" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      status := "wall"
      reason := "@floatFromInt/@intFromFloat, f64 arithmetic/comparison, and the surrounding `@as(f64, ...) / pow10_f64[k] == abs` round-trip check are not modeled; Z0 carries f64 only as a bit pattern (EncoderFloatBoundary f64-short-form gap; primitive lowering is discharged via EncoderFloatExternalBoundary)" } ]

def wallRowSpansSourceForms : List WallRowSpan :=
  [ ⟨"dumps.floatRenderScientific", "python/src/zigolean_dumps.zig",
      "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch", 274, 274⟩,
    ⟨"dumps.floatFromInt", "python/src/zigolean_dumps.zig",
      "@floatFromInt(m)", 518, 518⟩ ]

def wallRowFeaturesSourceForms : List (String × List String) :=
  [ ("dumps.floatRenderScientific",
      ["std-library-semantics", "std-fmt-float-render", "scientific-formatting",
       "std-scientific-render-gap", "std-shortest-decimal-gap",
       "f64-formatting-unmodeled", "f64-bit-pattern-only"]),
    ("dumps.floatFromInt",
      ["floatFromInt-builtin", "intFromFloat-builtin", "zig-primitive-lowering",
       "f64-arithmetic-comparison", "round-trip-scaling-check", "pow10-f64-table-index",
       "f64-short-form-gap", "f64-bit-pattern-only"]) ]

end Zjson.Theory.ZigSubset.SourceClosure
