/-
Sink walk and value-loop source walls from `python/src/zigolean_sink.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The sink walk and value-loop slices outside Z0 denotation, each with the
exact source anchor and the source or semantic blocker. -/
def parserSourceWallsSinkWalk : List ParserSourceWall :=
  [ ⟨"sink.walkBody", "python/src/zigolean_sink.zig",
      "inline fn walkBody(", "jsonSurfaceErrorFlow",
      "anytype/comptime parameters, extern calls, try/catch propagation and pointer/slice state are not modeled"⟩,
    ⟨"sink.stringValueAt", "python/src/zigolean_sink.zig",
      "inline fn stringValueAt(", "methodReceiver",
      "anytype/comptime parameters, sink calls and pointer/cursor operations are not modeled"⟩,
    ⟨"sink.parseValueAt", "python/src/zigolean_sink.zig",
      "fn parseValueAt(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.objectLoop", "python/src/zigolean_sink.zig",
      "fn objectLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.arrayLoop", "python/src/zigolean_sink.zig",
      "fn arrayLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.scalarAt", "python/src/zigolean_sink.zig",
      "inline fn scalarAt(", "jsonSurfaceErrorFlow",
      "anytype receiver, context fields, catch/optional handling, sink calls and extern gap recovery are not modeled"⟩,
    ⟨"sink.walk", "python/src/zigolean_sink.zig",
      "fn walk(", "externBoundary",
      "extern calls, pointer/slice state, catch/optional capture and sink calls are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
