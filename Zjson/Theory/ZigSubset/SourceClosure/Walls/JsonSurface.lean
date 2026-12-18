/-
JsonSurface extension-surface source-closure walls. The `Buffer.base` slice is
now source-encoded and denoted in `BufferBaseClosure.lean`, the `Buffer.appendByte`
room and ensure paths are source-encoded and proved in `BufferAppendClosure.lean`,
the fused `materialize` adapter slice is source-encoded and denoted in
`MaterializeClosure.lean`, the validUtf8 deferred cleanup and optional
capture are source-encoded and proved in `ValidUtf8CleanupClosure.lean`, and
the errdefer and optional `catch null` forms are source-encoded and proved in
`JsonSurfaceErrorFlowClosure.lean`.  The sink key catch-return row remains
walled: `JsonSurfaceErrorFlowClosure` proves the catch-return control-flow
shape, but the receiver is a pointer to the generic `Ctx(S)` record whose
`*S` field and the containing sink loop are outside the present Z0 pointer
field model.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.BufferAppendClosure
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure
import Zjson.Theory.ZigSubset.SourceClosure.JsonSurfaceErrorFlowClosure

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
      lineAnchor := "parser.run() catch |e| switch (e) {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch and switch on error values; JsonSurface DenoteExt rejects catch and the fused entry source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "c.sink.key(quote, close) catch |e| return sinkFail(c, e);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch on error unions; JsonSurface DenoteExt rejects catch and the sink object/array loop source slices are not encoded" },
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "inline for (0..ln) |e| {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits inlineFor over ranges; JsonSurface rejects inline for and the fused literalAt source slice is not encoded" } ]

end Zjson.Theory.ZigSubset.SourceClosure
