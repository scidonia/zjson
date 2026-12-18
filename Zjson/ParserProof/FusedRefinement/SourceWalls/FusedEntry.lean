/-
Fused entry-point source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining fused entry-point slices outside Z0 denotation, each with the
exact source anchor and the source or semantic blocker.  The fused `materialize`
adapter slice is source-encoded and exhaustively denoted in
`SourceClosure.MaterializeClosure` with the adjacent `callconv(.c)`/`@export`
block in `SourceClosure.AbiExportClosure` (certified by
`ParserEntryClosures.materialize_source_closure`). -/
def parserSourceWallsFusedEntry : List ParserSourceWall :=
  [ ⟨"validUtf8", "python/src/zigolean_fused_ext.zig",
      "fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {", "externBoundary",
      "defer, optional-pointer capture, malloc/free, @memset/@memcpy and the extern UTF-8 call are not modeled"⟩,
    ⟨"materializeInner", "python/src/zigolean_fused_ext.zig",
      "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {", "pointerFieldWrite",
      "catch, defer, optional-pointer captures, extern/dom calls and sink/Fused initialization are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
