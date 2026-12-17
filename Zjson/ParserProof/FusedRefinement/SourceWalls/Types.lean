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
  blocker : String
  reason : String
deriving Repr, DecidableEq

end Zjson.ParserProof.FusedRefinement
