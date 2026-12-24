/-
Umbrella module for `sink.materializeWith`: re-exports the source-level
denotation contract (`SinkMaterializeCore`) and the concrete non-vacuity
witnesses (`SinkMaterializeWitnesses`).
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeCore
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeWitnesses

open Zjson.ParserProof.FusedRefinement

#print axioms sinkMaterializeWith_source_pins
#print axioms sinkMaterializeWith_source_denotation
#print axioms sinkMaterializeWith_witnesses
