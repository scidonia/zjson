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

structure WallRowSpan where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
deriving Repr, DecidableEq

def wallRowSpanMatches (s : WallRowSpan) (symbol source lineAnchor : String)
    (startLine endLine : Nat) : Bool :=
  s.symbol == symbol && s.source == source && s.lineAnchor == lineAnchor &&
    s.startLine == startLine && s.endLine == endLine

def z0FeatureRowMatches (p : String × List String) (symbol : String)
    (features : List String) : Bool :=
  p.1 == symbol && p.2 == features

end Zjson.Theory.ZigSubset.SourceClosure
