/-
Std-library, pointer/alignment and control-form source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsStdPointer : List WallRow :=
  [ -- G7: std.* library semantics and module imports.
    { kind := .stdLibrary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.mem.order(u8, body, limit) != .gt;"
      status := "wall"
      reason := "std.mem semantics are not modeled" },
    { kind := .stdLibrary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "std.math.maxInt(u64)"
      status := "wall"
      reason := "std.math semantics are not modeled" },
    -- G8: pointer/alignment/address forms.
    { kind := .pointerAddress
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@intFromPtr(p) - @intFromPtr(p_in) + len;"
      status := "wall"
      reason := "pointer-to-integer address arithmetic is not modeled" },
    { kind := .alignmentCast
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@as(*align(1) u64, @ptrCast(self.p)).* = word;"
      status := "wall"
      reason := "aligned pointer cast and load/store semantics are not modeled" },
    { kind := .alignmentCast
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const p: [*]u32 = @ptrCast(@alignCast(bytes.ptr));"
      status := "wall"
      reason := "@alignCast pointer alignment coercion is not modeled" },
    -- G9: compound assignment, labelled blocks, slice for, while/switch
    -- control flow.
    { kind := .compoundAssignment
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "self.len += len;"
      status := "wall"
      reason := "scalar pointer-field compound assignment is modeled and witnessed, but the containing Buffer method slice is not source-encoded" },
    { kind := .compoundAssignment
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "self.i += 1;"
      status := "wall"
      reason := "scalar pointer-field compound assignment is modeled and lowered, but the containing parser method slice is not source-encoded" },
    { kind := .labelledBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "break :blk t;"
      status := "wall"
      reason := "labelled block break is not modeled" },
    { kind := .sliceFor
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "for (sci[i..e_pos]) |ch| {"
      status := "wall"
      reason := "slice for-loop is not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
