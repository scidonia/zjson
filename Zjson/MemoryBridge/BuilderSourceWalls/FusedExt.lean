/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.

The `zigolean_tiny_materialize` row is closed by the complete tiny-builder
source semantics, ownership/lifetime obligations and concrete accepting
witnesses in `BuilderSourceWalls/TinyRunClosure.lean`
(`tinyBuilderWall_closed`).  No residual source features remain.  The extern
declaration pin (`python/src/zigolean_fused_ext.zig:64`), the call-site guard
(`zigolean_tiny_materialize_call_guard`), the wider-offer guard
(`zigolean_tiny_materialize_wider_offer`), the ABI match
(`tiny_materialize_abi_match`) and the modeled contract
(`zigolean_tiny_materialize_contract` over `TinyMaterializeOps.Admissible`)
remain recorded in `FusedExtSourceContracts` as source-pin context.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
set_option autoImplicit false
namespace Zjson.MemoryBridge
/-- No fused-extension source wall rows remain. -/
def builderInputWallsFusedExt : List BuilderSourceWall := []
/-- No fused-extension residual source features remain. -/
def builderInputWallZ0FeaturesFusedExt : List (String × List String) := []
end Zjson.MemoryBridge
