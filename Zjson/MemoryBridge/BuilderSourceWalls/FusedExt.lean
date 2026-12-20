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
`Tiny.run`/`Tiny.value`).  The separate `TinyLiteralPilot` proves an accepting
witness for the literal `true`, but that witness is literal-pilot-only (not a
claim that `true` is the only accepted literal) and is not a full
builder/`materializeTiny` wrapper witness.  `FusedExtSourceContracts` proves
ABI agreement unconditionally and the call guard for offers outside
`0 < n ≤ 64`; its contract, assuming `TinyMaterializeOps.Admissible`, `m.WF`,
readable input bytes (`∀ i, i < n → doc.Readable m i`), and a nonempty offer
of at most 64 bytes (`0 < n` and `n ≤ 64`), guarantees well-formed post-memory,
document-cell preservation, and for successful abstract calls that the
returned allocation ID differs from the document allocation ID and a
matching-generation cell exists in post-call memory.  These abstract
guarantees do not discharge the full-builder `zigolean_tiny_materialize`
wall row, which remains the full-builder descriptor; partial `clearError`
results exist separately.  The available
`TinyMaterializeOps` witness is not only fallback-only: `TinyLiteralPilot`
provides an admissible literal-slice witness accepting `true`, distinguished
from the all-fallback `TinyRunCore` witness; the literal-slice witness is not
a full source-faithful builder witness, and neither establishes a
source-faithful accepting builder body.  The model has no explicit error state
and does not prove source error clearing.  Standalone
source denotations for the scalar helpers `hex4At`, `hex_nibble`, and `pow10`
already exist in `TinySourcePilot`, but their integration into full method
semantics remains open.  The remaining tiny methods (`array`, `object`,
`string`, `escapedString`, `number`) lack full source denotation/body pins and
source-faithful composition; the exported key-cache composition with the tiny
builder is still open.  `FusedExtSourceContracts` records unconditional ABI
agreement and the out-of-range (`¬ (0 < n ∧ n ≤ 64)`) call-guard fallback,
plus post-call memory/result guarantees; those further assume
`TinyMaterializeOps.Admissible`, `m.WF`, readable input bytes
(`∀ i, i < n → doc.Readable m i`), and a nonempty offer of at most 64 bytes
(`0 < n` and `n ≤ 64`): well-formed post-memory, document-cell preservation,
and for a successful result pointer that its allocation ID differs from the
document allocation ID and its matching-generation cell exists in post-call
memory.  These are properties of
an abstract call, not a source-faithful accepting realization, and do not
discharge the full-builder wall row; partial `clearError` results exist
separately.  The abstract call model itself omits error/clearError and
`none` continuation outcomes.  Cache-free abstract `TinyRunCore` composition exists, but it does
not include the full source methods or key-cache integration; the full
`Tiny.run`/`materializeTiny` body semantics, full-builder source-faithful
error/clearError composition, and source-level ownership/lifetime composition
remain open.  `TinyCoreClient` proves a `clearError` contract and
`TinyLiteralPilot` composes it into an admissible literal-slice operation
accepting `true`; that literal-only witness is not a full source-faithful
builder witness and remains distinct from the all-fallback `TinyRunCore`
witness.  The pure `tinyAccept` model rejects escaped strings and does not
model source float arithmetic or Python object construction, and the existing
key-cache contracts are not yet composed with the full tiny builder. -/
def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest; " ++
      "conditional ABI/call-guard and post-call WF, document-preservation, and fresh-live-success guarantees exist only under the abstract TinyMaterializeOps.Admissible contract; no source-faithful accepting realization or explicit error/clearError model is derived; " ++
      "the complete body/source semantics of Tiny.array, Tiny.object, Tiny.string, Tiny.escapedString, and Tiny.number is open, TinyRunCore is cache-free, key-cache begin/lookup/retain/store and non-empty-frame hkeep are not linked into those methods"⟩ ]
def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary",
       "tiny-materialize-full-wrapper",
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
       "tiny-keycache-begin",
       "tiny-keycache-lookup-retain-store",
       "tiny-keycache-nonempty-frame-hkeep",
       "tiny-error-unwind-clearError-composition",
       "tiny-materialize-result-ownership-lifetime"]⟩ ]
end Zjson.MemoryBridge
