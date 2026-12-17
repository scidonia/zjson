/-
The writer's contract, stated over `Nat` alone.

The packed tape word and the caller's room condition are the writer's own
facts. They are stated here as pure arithmetic, importing nothing, so that a
change to an evaluator's OR or shift cannot silently move the expected word:
the fixture compares the machine's stored word against `packedWord`, and the
caller's bounds test against `room`.
-/

namespace Zjson.JsonSurface.Writer

/-- The packed tape record: the kind in bits 0-3, the start offset shifted to
bits 4-33, and the stop offset shifted to bits 34-63. -/
def packedWord (tag start stop : Nat) : Nat :=
  tag ||| (start <<< 4) ||| (stop <<< 34)

/-- The caller's room condition: the current count is within the tape capacity,
so the next record has a slot to occupy. -/
def room (count capacity : Nat) : Prop := count < capacity

/-- The open-object fixture record (`tag = 2`, `start = 10`, `stop = 11`) is
`188978561186` (`0x2C000000A2`). -/
theorem packedWord_fixture : packedWord 2 10 11 = 188978561186 := by decide

/-- The fixture's initial count of 1 is inside a four-word tape. -/
theorem room_fixture : room 1 4 := by unfold room; decide

end Zjson.JsonSurface.Writer
