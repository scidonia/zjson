/-
Shared types for the Z0 source-closure wall manifest family modules.
-/
set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

/-- The kinds of source feature recorded in the wall manifest. -/
inductive WallKind
  | bitwiseOps | scalarGlobal
  | simdVector | globalTable | comptimeBlock | methodReceiver
  | pointerAddress | alignmentCast | pointerFieldWrite | floatFormat
  | stdLibrary | externBoundary | compoundAssignment | labelledBlock
  | sliceFor | intFromBool | builtinUnsupported | comptimeType
  | errorSetUnionSource | jsonSurfaceControl | jsonSurfaceErrorFlow
  | importDirective | anytypeParam | aggregateLayout | atomicAccess
deriving Repr, BEq, DecidableEq

/-- One wall row: its kind, the repository-relative source file, an exact
anchor text occurring in that file, the disposition status, and the reason. -/
structure WallRow where
  kind : WallKind
  source : String
  lineAnchor : String
  status : String
  reason : String
deriving Repr, DecidableEq

end Zjson.Theory.ZigSubset.SourceClosure
