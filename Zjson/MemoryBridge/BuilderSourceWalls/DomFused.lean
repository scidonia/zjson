/-
Fused builder source walls from `python/src/zigolean_dom.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsDomFused : List BuilderSourceWall :=
  [ ⟨"KeyCache", "python/src/zigolean_dom.zig",
      "const KeyCache = struct {", 1490, 1497,
      "aggregateLayout/pointerFields",
      "KeyCache: array-of-optional-struct aggregate layout with pointer fields not derived from source; only supplied layout facts or encoded scalar fields would apply"⟩ ]

def builderInputWallZ0FeaturesDomFused : List (String × List String) :=
  [ ⟨"KeyCache",
      ["aggregate-layout", "optional-array-field", "pointer-fields"]⟩ ]

end Zjson.MemoryBridge
