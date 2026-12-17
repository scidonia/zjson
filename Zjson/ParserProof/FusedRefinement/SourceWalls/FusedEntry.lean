/-
Fused entry-point source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The fused entry-point slices outside Z0 denotation, each with the exact
source anchor and the source or semantic blocker. -/
def parserSourceWallsFusedEntry : List ParserSourceWall :=
  [ ⟨"validUtf8", "python/src/zigolean_fused_ext.zig",
      "fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {", "externBoundary",
      "defer, optional-pointer capture, malloc/free, @memset/@memcpy and the extern UTF-8 call are not modeled"⟩,
    ⟨"materializeInner", "python/src/zigolean_fused_ext.zig",
      "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {", "pointerFieldWrite",
      "catch, defer, optional-pointer captures, extern/dom calls and sink/Fused initialization are not modeled"⟩,
    ⟨"materialize", "python/src/zigolean_fused_ext.zig",
      "fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {", "externBoundary",
      "C calling convention, exported ABI, optional pointer and catch are outside the source subset"⟩ ]

end Zjson.ParserProof.FusedRefinement
