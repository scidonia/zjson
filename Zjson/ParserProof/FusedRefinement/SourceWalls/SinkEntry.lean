/-
Sink entry and adapter source walls from `python/src/zigolean_sink.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining sink entry and adapter slices outside Z0 denotation, each
with the exact source anchor and the source or semantic blocker. The
`sink.Ctx`, `sink.sinkFail`, and `sink.materialize` rows are closed by
`SourceClosure.SinkEntryClosures`. -/
def parserSourceWallsSinkEntry : List ParserSourceWall :=
  [ ⟨"sink.ensureEntryTable", "python/src/zigolean_sink.zig",
      "fn ensureEntryTable() void {", "atomicAccess",
      "atomic load/store and the extern entry-table fill are not modeled"⟩,
    ⟨"sink.valueAtToken", "python/src/zigolean_sink.zig",
      "inline fn valueAtToken(", "jsonSurfaceErrorFlow",
      "anytype receiver, context fields, catch/optional handling, sink calls and recursion are not modeled"⟩,
    ⟨"sink.materializeWith", "python/src/zigolean_sink.zig",
      "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", "comptimeType",
      "comptime type parameters, anytype sink methods, catch/optional forms, extern calls and allocator operations are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
