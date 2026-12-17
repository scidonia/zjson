/-
Fused builder source walls from `python/src/zigolean_dom.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsDomFused : List BuilderSourceWall :=
  [ ⟨"Fused.deinit", "python/src/zigolean_dom.zig",
      "pub fn deinit(self: *Fused) void {", 1551, 1569,
      "methodReceiver/pointerCapture/freeSlice/defer",
      "Fused.deinit: method receiver, optional pointer captures, releaseRange over the stack range, cache slots and root, free of cache/stack/scratch slices, and aggregate layout"⟩
  , ⟨"Fused.ensure", "python/src/zigolean_dom.zig",
      "fn ensure(self: *Fused, need: usize) Fail!void {", 1642, 1662,
      "methodReceiver/errorUnion/stdMem/allocFree",
      "Fused.ensure: method receiver, error union, std.mem.maxInt, error/realloc handling, @memcpy and alloc/free slices"⟩
  , ⟨"Fused.pushBuilt", "python/src/zigolean_dom.zig",
      "pub inline fn pushBuilt(self: *Fused, built: Fail!*PyObject) Fail!void {", 1689, 1695,
      "methodReceiver/errorUnion/tryCatch",
      "Fused.pushBuilt: method receiver, error union try/catch, optional unwrap and stack write"⟩
  , ⟨"Fused.reserve", "python/src/zigolean_dom.zig",
      "pub fn reserve(self: *Fused, need: usize) Fail!void {", 1700, 1702,
      "methodReceiver/errorUnion",
      "Fused.reserve: method receiver, error union and delegation to ensure"⟩
  , ⟨"Fused.pushCached", "python/src/zigolean_dom.zig",
      "pub inline fn pushCached(self: *Fused, obj: *PyObject) Fail!void {", 1708, 1718,
      "methodReceiver/optionalCapture/retainCachedCall",
      "Fused.pushCached: method receiver, optional pointer capture, try ensure before retain, retainCached at root or stack push"⟩
  , ⟨"Fused.push", "python/src/zigolean_dom.zig",
      "inline fn push(self: *Fused, value: ?*PyObject) Fail!void {", 1720, 1736,
      "methodReceiver/optionalUnwrap/errorUnion",
      "Fused.push: method receiver, optional argument unwrap, error union, stack/cache slot writes and trap/failure path"⟩
  , ⟨"Fused.end", "python/src/zigolean_dom.zig",
      "inline fn end(self: *Fused, is_object: bool) Fail!void {", 1764, 1782,
      "methodReceiver/optionalCapture/errorUnion",
      "Fused.end: method receiver, optional pointer captures, error unions, stack range releases and aggregate result writes"⟩
  , ⟨"KeyCache", "python/src/zigolean_dom.zig",
      "const KeyCache = struct {", 1490, 1497,
      "aggregateLayout/pointerFields",
      "KeyCache: array-of-optional-struct aggregate layout with pointer fields not derived from source; only supplied layout facts or encoded scalar fields would apply"⟩ ]

def builderInputWallZ0FeaturesDomFused : List (String × List String) :=
  [ ⟨"Fused.deinit",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "defer", "extern-call", "free-slice", "for-loop-over-pointer",
       "optional-unwrap"]⟩
  , ⟨"Fused.ensure",
      ["method-receiver", "try-stmt",
       "std-math-maxInt", "alloc-slice", "alloc-free", "memcpy",
       "slice-store", "while-loop", "field-store", "if-return"]⟩
  , ⟨"Fused.pushBuilt",
      ["method-receiver", "method-call", "try-catch",
       "optional-unwrap"]⟩
  , ⟨"Fused.reserve",
      ["method-receiver", "method-call", "try-stmt"]⟩
  , ⟨"Fused.pushCached",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "try-stmt", "field-store"]⟩
  , ⟨"Fused.push",
      ["method-receiver", "method-call", "optional-unwrap",
       "try-catch", "field-store", "extern-call"]⟩
  , ⟨"Fused.end",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "optional-unwrap", "array-field-read", "null-store",
       "try-stmt"]⟩
  , ⟨"KeyCache",
      ["aggregate-layout", "optional-array-field", "pointer-fields"]⟩ ]

end Zjson.MemoryBridge
