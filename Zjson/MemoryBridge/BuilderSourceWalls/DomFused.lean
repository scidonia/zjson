/-
Fused builder source walls from `python/src/zigolean_dom.zig`.

The `KeyCache` aggregate row is closed by exact source pins, the supplied
x86-64 declaration layout fact, the document-relative pointer codec, the
byte-level initialization and scalar/slot validity model, the layout-level
allocation/findKey/rememberKey/deinit simulations and concrete M1 witnesses in
`KeyCacheClosure`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsDomFused : List BuilderSourceWall := []

def builderInputWallZ0FeaturesDomFused : List (String × List String) := []

end Zjson.MemoryBridge
