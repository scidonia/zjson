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
  , ⟨"Fused.findKey", "python/src/zigolean_dom.zig",
      "pub fn findKey(self: *Fused, p: [*]const u8, len: usize) ?*PyObject {", 1573, 1595,
      "methodReceiver/optionalCapture/pointerIndexedArray",
      "Fused.findKey: method receiver, optional pointer captures, pointer-indexed optional cache arrays and std.mem.eql over cache slots"⟩
  , ⟨"Fused.rememberKey", "python/src/zigolean_dom.zig",
      "pub fn rememberKey(self: *Fused, p: [*]const u8, len: usize, obj: *PyObject) void {", 1600, 1609,
      "methodReceiver/pointerCapture/retainCachedCall",
      "Fused.rememberKey: method receiver, keyCache capture, cache-entry slot write and retainCached call"⟩
  , ⟨"Fused.keyCache", "python/src/zigolean_dom.zig",
      "fn keyCache(self: *Fused) ?*KeyCache {", 1611, 1621,
      "methodReceiver/optionalPointerCapture",
      "Fused.keyCache: method receiver, conditional optional pointer capture over Fused fields and result optional"⟩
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
  , ⟨"Fused.findKey",
      ["method-receiver", "orelse-early-return", "optional-pointer-capture",
       "pointer-capture", "std-mem-eql", "while-loop",
       "optional-unwrap", "pointer-indexed-array", "int-cast"]⟩
  , ⟨"Fused.rememberKey",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "while-loop", "struct-literal", "slot-store", "int-cast"]⟩
  , ⟨"Fused.keyCache",
      ["method-receiver", "optional-pointer-capture",
       "alloc-slice", "memset", "optional-return"]⟩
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
