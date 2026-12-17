/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
set_option autoImplicit false
namespace Zjson.MemoryBridge
/-- The `zigolean_tiny_materialize` row remains: `FusedExtSourceContracts`
records the conditional ABI and guarded call contract over
`TinyMaterializeOps.Admissible`, but that premise is not discharged for the
shipped `zigolean_tiny_ext.zig` builder body, which has no residual source row
in the parser wall manifest. -/
def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest"⟩ ]
def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]
end Zjson.MemoryBridge
