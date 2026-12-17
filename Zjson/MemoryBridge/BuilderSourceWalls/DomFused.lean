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
  , ⟨"Fused.end",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "optional-unwrap", "array-field-read", "null-store",
       "try-stmt"]⟩
  , ⟨"KeyCache",
      ["aggregate-layout", "optional-array-field", "pointer-fields"]⟩ ]

end Zjson.MemoryBridge
