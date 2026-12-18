/-
Sink walk and value-loop source walls from `python/src/zigolean_sink.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining sink walk and value-loop slices outside Z0 denotation, each
with the exact source anchor and the source or semantic blocker.  `walkBody`,
`stringValueAt` and `scalarAt` are closed by `SinkWalkClosure`; the shared
`isWs` helper is modeled there and already closed by `parserLeafSourceRefinement`. -/
def parserSourceWallsSinkWalk : List ParserSourceWall :=
  [ ⟨"sink.parseValueAt", "python/src/zigolean_sink.zig",
      "fn parseValueAt(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.objectLoop", "python/src/zigolean_sink.zig",
      "fn objectLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.arrayLoop", "python/src/zigolean_sink.zig",
      "fn arrayLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, catch/optional capture and recursion are not modeled"⟩,
    ⟨"sink.walk", "python/src/zigolean_sink.zig",
      "fn walk(", "externBoundary",
      "extern calls, pointer/slice state, catch/optional capture and sink calls are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
