/-
Fused entry-point source closures from `python/src/zigolean_fused_ext.zig`.

The fused `validUtf8` slice is closed by `ValidUtf8SourceClosure`; the fused
`materialize` adapter slice is source-encoded and exhaustively denoted in
`SourceClosure.MaterializeClosure` with the adjacent `callconv(.c)`/`@export`
block in `SourceClosure.AbiExportClosure` (certified by
`ParserEntryClosures.materialize_source_closure`); the fused
`materializeInner` slice is source-modeled and witnessed in
`SourceWalls/MaterializeInnerSource.lean`
(`materializeInner_source_denotation`, `materializeInner_witnesses`, with the
bounded exact-form agreement helpers `MaterializeFrameContent`,
`MaterializeFrameLemmas`, `MaterializeInnerSource`). No fused entry-point slice
remains walled.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- No fused entry-point slice remains walled. -/
def parserSourceWallsFusedEntry : List ParserSourceWall := []

theorem parserSourceWallsFusedEntry_empty :
    parserSourceWallsFusedEntry = [] := by rfl

/-- The fused entry-point family contributes no residual feature rows. -/
def parserSourceWallZ0FeaturesFusedEntry :
    List (String × List String) := []

theorem parserSourceWallZ0FeaturesFusedEntry_empty :
    parserSourceWallZ0FeaturesFusedEntry = [] := by rfl

end Zjson.ParserProof.FusedRefinement
