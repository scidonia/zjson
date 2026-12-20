/-
Sink walk and value-loop source walls from `python/src/zigolean_sink.zig`.

All four owned slices (`parseValueAt`, `objectLoop`, `arrayLoop` and `walk`)
are closed by `SinkWalkRecursiveClosure`, which also models the shared
`valueAtToken` dispatch used by those slices; the `sink.valueAtToken` manifest
row remains owned by `SinkEntry`. The closure provides exact source pins, the
fuel-indexed mutual model over `SinkCtx`/`SinkOps`/`SinkWalkExterns`/
`SinkGapRecoverOp`, branch denotations, frame/cursor monotonicity, width and
sentinel-band adequacy and non-vacuity witnesses for every branch.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- No sink walk or value-loop slice remains walled. -/
def parserSourceWallsSinkWalk : List ParserSourceWall := []

theorem parserSourceWallsSinkWalk_empty :
    parserSourceWallsSinkWalk = [] := rfl

/-- The SinkWalk row family contributes no residual feature rows. -/
def parserSourceWallZ0FeaturesSinkWalk : List (String × List String) := []

theorem parserSourceWallZ0FeaturesSinkWalk_empty :
    parserSourceWallZ0FeaturesSinkWalk = [] := by rfl

end Zjson.ParserProof.FusedRefinement
