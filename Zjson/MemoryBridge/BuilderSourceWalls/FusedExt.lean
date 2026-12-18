/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
set_option autoImplicit false
namespace Zjson.MemoryBridge
/-- The `zigolean_tiny_materialize` row remains because the shipped builder body
is not covered by a complete source, memory, or ownership model.  Core
enrichment (`TinyBuilderCore`, `TinyLiteralPilot`) supplies the reusable
source-state invariant, M1 document/handle frame, slot/errdefer ownership
composition, CPython-constructor portfolio vocabulary, and a first
source-pinned slice (`Tiny.literal`, the literal-dispatch restriction of
`Tiny.run`/`Tiny.value`, and the `materializeTiny` wrapper)
with an admissible non-fallback `TinyMaterializeOps` witness.  The remaining
tiny methods (`array`, `object`, `string`, `escapedString`, `number`), the
tiny file's `hex4At`/`hex_nibble`/`pow10` source denotations, the exported
key-cache composition with the tiny builder, and the complete `Tiny.run`/`materializeTiny` source encoding
are still open, so the shipped builder premise is not discharged for the
whole `python/src/zigolean_tiny_ext.zig` body.  `FusedExtSourceContracts`
still records only a conditional ABI and call contract over
`TinyMaterializeOps.Admissible`; the pure `tinyAccept` model rejects escaped
strings and does not model source float arithmetic or Python object
construction, and the existing key-cache contracts are not yet composed with
the full tiny builder. -/
def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest"⟩ ]
def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]
end Zjson.MemoryBridge
