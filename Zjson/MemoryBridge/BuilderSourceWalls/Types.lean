/-
Shared types for the builder/input source wall family modules.
-/
set_option autoImplicit false

namespace Zjson.MemoryBridge

structure BuilderSourceWall where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
  blocker : String
  reason : String
deriving Repr, DecidableEq

end Zjson.MemoryBridge
