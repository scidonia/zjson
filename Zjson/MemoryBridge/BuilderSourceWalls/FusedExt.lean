/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
set_option autoImplicit false
namespace Zjson.MemoryBridge
/-- The `zigolean_tiny_materialize` row remains because the shipped builder body
is not covered by a complete source, memory, or ownership model.
`FusedExtSourceContracts` records only a conditional ABI and call contract over
`TinyMaterializeOps.Admissible`, and that premise is not discharged for the
shipped `python/src/zigolean_tiny_ext.zig` builder body. The SourceClosure
modules encode and denote only its leaf predicates, the `Tiny` field block, and
`Tiny.skipWs`; `Tiny.run`, `value`, `array`, `object`, `string`,
`escapedString`, `literal`, `number`, the tiny file's `hex4At`, `hex_nibble`,
`pow10`, and the `materializeTiny` body have no source encoding or denotation.
The pure `tinyAccept` model rejects escaped strings, unlike the shipped
`escapedString` path, and does not model the source float arithmetic or Python
object construction. No M1 memory or ownership model covers the builder's fixed
local slot arrays (`items`, `codes`), its `errdefer` release paths,
trailing-junk release, composed CPython-constructor ownership, or
`dom.clearError`. The existing key-cache contracts over `KeyCacheValid` and
`Invocation.MultiSafe` are not connected or composed with the tiny builder
(`Tiny`) or `TinyMaterializeOps.call`, nor with arbitrary M1 `Mem`/`Ptr`
transitions. The only `TinyMaterializeOps.Admissible` witness is the always-null
fallback, not the shipped builder. -/
def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest"⟩ ]
def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]
end Zjson.MemoryBridge
