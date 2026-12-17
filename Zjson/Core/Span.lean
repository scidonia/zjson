/-
Source spans for the admitted core: an inclusive byte start and an exclusive
byte stop.
-/

namespace Zjson.Core

/-- A source span. `start` is the inclusive byte offset and `stop` the
exclusive byte offset. -/
structure Span where
  start : Nat
  stop  : Nat
deriving Repr, DecidableEq, Inhabited

/-- A span is well formed when its start does not exceed its stop. -/
def Span.wf (s : Span) : Bool := decide (s.start ≤ s.stop)

/-- Propositional form of `Span.wf`. -/
def Span.WF (s : Span) : Prop := s.wf = true

/-- The number of bytes covered by a span. -/
def Span.length (s : Span) : Nat := s.stop - s.start

/-- A span is well formed exactly when its start does not exceed its stop. -/
theorem Span.wf_iff (s : Span) : s.wf = true ↔ s.start ≤ s.stop := by
  simp [Span.wf]

end Zjson.Core
