/-
The source/memory model for the extern call identity: the pinned-call argument
AST, the concrete layout memory and its T3 `Mem` bridge, the site constructions
and derived memory preconditions, the `walkBody`/`scalarAt` model pre/outcome
theorems, and the concrete witness.

This module only imports the others; it declares nothing.
-/
import Zjson.ParserProof.SourceModel.Ast
import Zjson.ParserProof.SourceModel.Layout
import Zjson.ParserProof.SourceModel.Sites
import Zjson.ParserProof.SourceModel.WalkBody
import Zjson.ParserProof.SourceModel.ScalarAt
import Zjson.ParserProof.SourceModel.Witness
