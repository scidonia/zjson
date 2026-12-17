/-
Half-open byte spans into a parsed source string.

A span is a pair of byte offsets `[start, stop)` into the UTF-8 encoding of the
source. Offsets count bytes, not characters, so a multi-byte character shifts
every later span by its UTF-8 length.
-/

namespace Zjson.Surface

structure Span where
  /-- First byte of the range. -/
  start : Nat
  /-- One past the last byte of the range. -/
  stop : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Span

/-- The half-open range `[start, stop)`. -/
def of (start stop : Nat) : Span := ⟨start, stop⟩

/-- The range from the first range's start to the second range's stop.
Callers pass the two ranges in source order. -/
def join (a b : Span) : Span := ⟨a.start, b.stop⟩

/-- Number of bytes covered by the range. -/
def size (s : Span) : Nat := s.stop - s.start

end Span

end Zjson.Surface
