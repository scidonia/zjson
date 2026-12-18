/-
Builder DOM constructor source walls from `python/src/zigolean_dom.zig`.

The `newBigInt`, `newFloatLexeme` and `newUtf8String` rows are closed by exact
source pins, source-level byte contracts, oracle/image provenance and concrete
M1-backed witnesses in `BuilderByteSourceContracts`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zjson.MemoryBridge

def builderInputWallsDomConstructors : List BuilderSourceWall := []

def builderInputWallZ0FeaturesDomConstructors : List (String × List String) := []

end Zjson.MemoryBridge
