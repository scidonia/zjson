/-
JsonSurface extension-surface source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsJsonSurface : List WallRow :=
  [ -- G10: source-level error-set declarations are elaborated by
    -- `ErrorSets.lean` (`dom.Fail`, fused `ScanError = Fail ||
    -- error{Refused}`, and dumps `EncodeError`), which pins the exact
    -- declarations and proves the alias/inline flattening relation.
    -- G9: switch with integer-range patterns, while/continue and continue
    -- expressions are admitted by JsonSurface; the fused shortUtf8 slice is
    -- source-encoded and denoted (`ShortUtf8.lean`).
    -- G10: error unions, optionals, try and defer admitted by Z0 core but rejected by JsonSurface DenoteExt.
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "Fail!bool"
      status := "extension-surface-not-denoted"
      reason := "Z0 core represents finite error sets and error unions; JsonSurface DenoteExt rejects error unions and the validUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "?*PyObject"
      status := "extension-surface-not-denoted"
      reason := "Z0 core represents optional values; JsonSurface DenoteExt rejects optionals and the materialize source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.ensure(1);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits try; JsonSurface DenoteExt rejects try and the Buffer.appendByte source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "defer if (heap) |p| free(p);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits defer; JsonSurface DenoteExt rejects defer and the validUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "errdefer snk.stack_len = count;"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits errdefer; JsonSurface rejects errdefer and the fused parseLiteralRun source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "parser.run() catch |e| switch (e) {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch and switch on error values; JsonSurface DenoteExt rejects catch and the fused entry source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "c.sink.key(quote, close) catch |e| return sinkFail(c, e);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch on error unions; JsonSurface DenoteExt rejects catch and the sink object/array loop source slices are not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const obj: ?*PyObject = built catch null;"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch with nullable fallback; JsonSurface rejects optionals/catch and the fused valueAtToken source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "return self.heap orelse @as([*]u8, @ptrCast(&self.storage));"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits orelse on optionals; JsonSurface DenoteExt rejects orelse and the Buffer.base source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "if (heap) |p|"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits optional payload capture; JsonSurface rejects optional capture and the fused validUtf8 cleanup source slice is not encoded" },
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "inline for (0..ln) |e| {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits inlineFor over ranges; JsonSurface rejects inline for and the fused literalAt source slice is not encoded" } ]

end Zjson.Theory.ZigSubset.SourceClosure
