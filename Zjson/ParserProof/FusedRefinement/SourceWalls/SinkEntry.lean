/-
Sink entry and adapter source walls from `python/src/zigolean_sink.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The sink entry and adapter slices outside Z0 denotation, each with the
exact source anchor and the source or semantic blocker. -/
def parserSourceWallsSinkEntry : List ParserSourceWall :=
  [ ⟨"sink.ensureEntryTable", "python/src/zigolean_sink.zig",
      "fn ensureEntryTable() void {", "atomicAccess",
      "atomic load/store and the extern entry-table fill are not modeled"⟩,
    ⟨"sink.Ctx", "python/src/zigolean_sink.zig",
      "fn Ctx(comptime S: type) type {", "comptimeType",
      "comptime type parameters and type-returning containers are not modeled"⟩,
    ⟨"sink.sinkFail", "python/src/zigolean_sink.zig",
      "inline fn sinkFail(c: anytype, e: Fail) c_int {", "anytypeParam",
      "anytype parameters and sink-error pointer writes are not modeled"⟩,
    ⟨"sink.valueAtToken", "python/src/zigolean_sink.zig",
      "inline fn valueAtToken(", "jsonSurfaceErrorFlow",
      "anytype receiver, context fields, catch/optional handling, sink calls and recursion are not modeled"⟩,
    ⟨"sink.materialize", "python/src/zigolean_sink.zig",
      "pub fn materialize(doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", "pointerFieldWrite",
      "exported adapter wrapper, catch/optional handling and sink calls are not modeled (scalar pointer-field writes are encoded)"⟩,
    ⟨"sink.materializeWith", "python/src/zigolean_sink.zig",
      "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", "comptimeType",
      "comptime type parameters, anytype sink methods, catch/optional forms, extern calls and allocator operations are not modeled"⟩ ]

end Zjson.ParserProof.FusedRefinement
