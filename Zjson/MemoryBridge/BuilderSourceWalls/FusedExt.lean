/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.Types
set_option autoImplicit false
namespace Zjson.MemoryBridge
/-- The `zigolean_tiny_materialize` row remains for the narrowed 13-feature
builder-body residual: the shipped builder body is not covered by a complete
source, memory, or ownership model.  Core enrichment (`TinyBuilderCore`,
`TinyLiteralPilot`) supplies the reusable source-state invariant, M1
document/handle frame, slot/errdefer ownership composition,
CPython-constructor portfolio vocabulary, and a first source-pinned slice
(`Tiny.literal`, the literal-dispatch restriction of `Tiny.run`/`Tiny.value`).
The separate `TinyLiteralPilot` proves an accepting witness for the literal
`true`, but that witness is literal-pilot-only (not a claim that `true` is the
only accepted literal) and is not a full builder/`materializeTiny` wrapper
witness.

The extern declaration pin and ABI match (`tiny_materialize_abi_match`), the
call-site guard (`zigolean_tiny_materialize_call_guard`), the wider-offer guard
(`zigolean_tiny_materialize_wider_offer`), and the modeled contract
(`zigolean_tiny_materialize_contract`, over `TinyMaterializeOps.Admissible`)
are recorded in `FusedExtSourceContracts`: well-formed post-memory,
document-cell preservation, and for a successful abstract call a returned
pointer whose allocation ID differs from the document allocation ID and whose
matching-generation cell exists in post-call memory.  The abstract call model
omits error/clearError and `none` continuation outcomes; partial `clearError`
results exist separately.  `TinyCoreClient` closes the exported
`materializeTiny` entry guard and `zigolean_keycache_begin(n)` contract
(`tinyMaterializeKeyBegin_contract`), the non-empty-frame key-store invariant
(`tinyKeyStore_invariant_nonempty`) bridged to
`TinyKeyCache.tinyCacheStore_invariant`, and the exact keyed ASCII string
lookup/retain/store branch (`tinyStringKeyedAsciiStep_contract`) conditional on
the explicit `TinyAsciiStringClientSound` constructor boundary.

The retired census features are `extern-fn-decl`, `extern-call`,
`abi-boundary`, `tiny-keycache-begin`, `tiny-keycache-lookup-retain-store`, and
`tiny-keycache-nonempty-frame-hkeep`.  The remaining residual source anchors
are the tiny method bodies at
`python/src/zigolean_tiny_ext.zig:139-171,173-214,221-270,273-388,390-412,
417-525`, the wrapper `527-537`, and the scalar helpers `43-97`.  Full
concrete builder method semantics (`Tiny.array`, `Tiny.object`,
`Tiny.string`/`escapedString`, `Tiny.number`), full `Tiny.value` dispatch and
`Tiny.run` composition, concrete `dom.newAsciiString(body, len)` realization
and constructor integration, recursive item-frame framing, full
error/errdefer/clearError composition, and full wrapper result
ownership/lifetime remain open.  The `TinyMaterializeOps` witness from
`TinyLiteralPilot` is an admissible literal-slice witness accepting `true`,
distinguished from the all-fallback `TinyRunCore` witness; neither is a full
source-faithful builder witness.  Standalone source denotations for the scalar
helpers `hex4At`, `hex_nibble`, and `pow10` exist in `TinySourcePilot`, but
their integration into full method semantics remains open. -/
def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "tiny-builder-source-semantics",
      "zigolean_tiny_materialize: full tiny-builder body/wrapper residual called from materializeInner; " ++
      "residual source anchors: method bodies zigolean_tiny_ext.zig:139-171,173-214,221-270,273-388,390-412,417-525, wrapper 527-537, helpers 43-97; " ++
      "the extern declaration pin, ABI match, call-site guard, and wider-offer contract are covered by FusedExtSourceContracts (zigolean_tiny_materialize_contract over TinyMaterializeOps.Admissible), " ++
      "and the key-cache begin entry guard, non-empty-frame store invariant, and keyed ASCII lookup/retain/store branch are closed by TinyCoreClient (tinyMaterializeKeyBegin_contract, tinyKeyStore_invariant_nonempty, tinyStringKeyedAsciiStep_contract); " ++
      "full concrete method semantics/wrapper/ownership and the TinyAsciiStringClientSound constructor boundary remain open"⟩ ]
def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["tiny-materialize-full-wrapper",
       "tiny-run-full-source-composition",
       "tiny-value-method-dispatch-composition",
       "tiny-array-full-method",
       "tiny-object-full-method",
       "tiny-string-full-method",
       "tiny-escaped-string-full-method",
       "tiny-number-full-method",
       "tiny-helper-denotation-integration",
       "tiny-method-to-constructor-composition",
       "tiny-recursive-item-frame",
       "tiny-error-unwind-clearError-composition",
       "tiny-materialize-result-ownership-lifetime"]⟩ ]
end Zjson.MemoryBridge
