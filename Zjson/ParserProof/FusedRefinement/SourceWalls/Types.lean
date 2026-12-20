/-
Shared types for the parser source wall manifest family modules.
-/
set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- One parser source slice outside Z0 denotation, with its exact blocking
source form or semantic wall. -/
structure ParserSourceWall where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
  blocker : String
  reason : String
deriving Repr, DecidableEq

def parserSourceWallMatches (w : ParserSourceWall) (symbol source lineAnchor blocker : String)
    (startLine endLine : Nat) : Bool :=
  w.symbol == symbol && w.source == source && w.lineAnchor == lineAnchor &&
    w.startLine == startLine && w.endLine == endLine && w.blocker == blocker

def featureRowMatches (p : String × List String) (symbol : String)
    (features : List String) : Bool :=
  p.1 == symbol && p.2 == features

end Zjson.ParserProof.FusedRefinement
