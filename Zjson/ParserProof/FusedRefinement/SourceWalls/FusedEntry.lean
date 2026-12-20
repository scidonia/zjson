/-
Fused entry-point source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- The remaining fused entry-point slice outside Z0 denotation, with the exact
source anchor and the source or semantic blocker.  The fused `validUtf8` slice
is closed by `ValidUtf8SourceClosure`.  The fused `materialize` adapter slice
is source-encoded and exhaustively denoted in
`SourceClosure.MaterializeClosure` with the adjacent `callconv(.c)`/`@export`
block in `SourceClosure.AbiExportClosure` (certified by
`ParserEntryClosures.materialize_source_closure`). -/
def parserSourceWallsFusedEntry : List ParserSourceWall :=
  [ ⟨"materializeInner", "python/src/zigolean_fused_ext.zig",
      "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {", 1490, 1575, "pointerFieldWrite",
      "catch, defer, optional-pointer captures, extern/dom calls and sink/Fused initialization are not modeled"⟩ ]

/-- The residual feature census for the fused entry-point wall row. -/
def parserSourceWallZ0FeaturesFusedEntry : List (String × List String) :=
  [ ("materializeInner",
      ["pointerFieldWrite", "error-union-catch-switch", "defer-snk-deinit",
       "optional-pointer-captures", "extern-call-zigolean_tiny_materialize",
       "extern-call-leanllvm_json_utf8-via-validUtf8",
       "dom-constructor-and-Fused-setup-deinit-finishValue-calls",
       "outcome-pointer-field-writes", "tiny-form-pre-scan-and-BOM-refusal",
       "whole-document-UTF8-recheck-refusal-mapping",
       "ownership-lifetime-of-snk-and-document"]) ]

end Zjson.ParserProof.FusedRefinement
