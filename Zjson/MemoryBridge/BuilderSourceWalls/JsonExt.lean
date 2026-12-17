/-
JSON-extension source walls from `python/src/zigolean_json_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

/-- The six `zigolean_json_ext.zig` rows are closed by exact source pins,
derived layout, denotations and memory/reference contracts in
`JsonExtSourceContracts`. -/
def builderInputWallsJsonExt : List BuilderSourceWall := []

def builderInputWallZ0FeaturesJsonExt : List (String × List String) := []

end Zjson.MemoryBridge
