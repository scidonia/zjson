/-
# Parser phase state and contract vocabulary

The abstract per-phase state, the caller's precondition, the tape and frame
postconditions, and the `PhaseContract` composition law. The tape vocabulary is
the S3 writer postcondition projected onto the abstract tape list and count.
-/
import Zjson.ParserProof.Core.Inventory
import Zjson.JsonSurface.Writer.Contract

namespace Zjson.ParserProof.Core

open Zjson.JsonSurface.Writer

/-! ## Public result and error representation -/

/-- The walk's public result, `loads_error.result`. -/
inductive LoadsResult where
  | ok
  | invalid
  | limit
  | aborted
deriving Repr, DecidableEq

/-- The C `result` code of a `LoadsResult`. -/
def LoadsResult.toCInt : LoadsResult → Nat
  | .ok => 0
  | .invalid => 1
  | .limit => 2
  | .aborted => 3

/-- The walk's refusal reason, `loads_error.reason`. -/
inductive LoadsReason where
  | none
  | unexpectedEnd
  | unexpectedByte
  | badLiteral
  | badNumber
  | badEscape
  | unpairedSurrogate
  | controlCharacter
  | expectedColon
  | expectedComma
  | trailingData
  | noncharacter
  | depthExceeded
  | sinkAbort
deriving Repr, DecidableEq

/-- The C `reason` code of a `LoadsReason`. -/
def LoadsReason.toCInt : LoadsReason → Nat
  | .none => 0
  | .unexpectedEnd => 1
  | .unexpectedByte => 2
  | .badLiteral => 3
  | .badNumber => 4
  | .badEscape => 6
  | .unpairedSurrogate => 8
  | .controlCharacter => 9
  | .expectedColon => 10
  | .expectedComma => 11
  | .trailingData => 14
  | .noncharacter => 16
  | .depthExceeded => 18
  | .sinkAbort => 20

/-- The public `loads_error` record. -/
structure LoadsError where
  result : LoadsResult
  reason : LoadsReason
  offset : Nat
deriving Repr, DecidableEq

/-- The tape's refusal pair (`refuse_reason`, `refuse_offset`). -/
structure Refusal where
  reason : Nat
  offset : Nat
deriving Repr, DecidableEq

/-! ## State and precondition -/

/-- The read and tape surface a phase sees. `doc` and `win` provide the same
logical input bytes on the first `n` bytes (the phase input's `n`); padded
bytes outside that surface are not part of this abstract surface, and the two
lists need not agree there. The cursor, entry index, and depth are per-phase
inputs, not state. -/
structure PhaseState where
  doc : List Nat
  win : List Nat
  scratch : List Nat
  tape : List Nat
  count : Nat
  capacity : Nat
  anyHi : Bool
  error : Option LoadsError
  refusal : Option Refusal
deriving Repr, DecidableEq

/-- The caller-supplied input geometry. -/
structure PhaseInput where
  n : Nat
  ep : List Nat
  xp : List Nat
  nxp : Nat
  depthLimit : Nat
deriving Repr, DecidableEq

/-- The caller's invariant: the tape is exactly the initialized prefix, a slot
remains, the input fits the document and padded window, their first n bytes
denote the same logical read surface, the entry array has at least n + 8 slots
(the staging allocation, not the counted prefix), the escape list has nxp
readable entries, and the depth limit is within the pinned bound. Padding
outside that n-byte surface is not represented here; `doc` and `win` may differ
beyond `n`. -/
structure PhasePre (i : PhaseInput) (s : PhaseState) : Prop where
  tapeCount : s.count = s.tape.length
  room : s.count < s.capacity
  docLen : i.n ≤ s.doc.length
  winLen : i.n ≤ s.win.length
  surfaceAgree : s.doc.take i.n = s.win.take i.n
  epLen : i.n + 8 ≤ i.ep.length
  xpLen : i.nxp ≤ i.xp.length
  depthBound : i.depthLimit ≤ maxDepthBound

/-! ## Tape, frame, and result postconditions -/

/-- The tape and count are unchanged. -/
def TapeFrame (s s' : PhaseState) : Prop :=
  s'.tape = s.tape ∧ s'.count = s.count

/-- One record was emitted at the end of the tape, and the count advanced by
one. This is the tape/count projection of S3's
`Zjson.Writer.PushRecPost`: the pinned writer body writes one packed word at
the cursor and increments the count, and `TapePush` records exactly that prefix
and count effect without unfolding the writer. -/
def TapePush (s s' : PhaseState) (tag start stop : Nat) : Prop :=
  s'.tape = s.tape ++ [packedWord tag start stop] ∧ s'.count = s.count + 1

/-- The tape gained some records at its end, and the count advanced by their
number. -/
def TapeExtends (s s' : PhaseState) : Prop :=
  ∃ extra : List Nat, s'.tape = s.tape ++ extra ∧ s'.count = s.count + extra.length

/-- The read surface is untouched. -/
def Frame (s s' : PhaseState) : Prop :=
  s'.doc = s.doc ∧ s'.win = s.win ∧ s'.capacity = s.capacity ∧ s'.anyHi = s.anyHi

/-- Accept with one record: the tape pushed, and error, refusal, scratch, and
the read surface preserved. -/
def AcceptPush (s s' : PhaseState) (tag start stop : Nat) : Prop :=
  TapePush s s' tag start stop ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧
    s'.scratch = s.scratch ∧ Frame s s'

/-- Accept with one body record. The expander may have written `scratch`, so
the scratch bytes are not fixed here. -/
def AcceptPushBody (s s' : PhaseState) (tag start stop : Nat) : Prop :=
  TapePush s s' tag start stop ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧
    Frame s s'

/-- Accept with no state change. -/
def AcceptClean (s s' : PhaseState) : Prop := s' = s

/-- Accept with the inherited records: the tape extends and the read surface is
preserved. -/
def OkExtends (s s' : PhaseState) : Prop :=
  TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s'

/-- The root's final success: the incoming tape and count are empty (the walk
resets the count without reading it), the emitted records become the tape, and
the error is reset to `0/none/0`. -/
def AcceptFinal (s s' : PhaseState) (records : List Nat) : Prop :=
  s.tape = [] ∧ s.count = 0 ∧ s'.tape = records ∧ s'.count = records.length ∧
    s'.error = some ⟨.ok, .none, 0⟩ ∧ s'.refusal = s.refusal ∧ Frame s s'

/-- Reject: the public error is written, any records already emitted stay as a
tape extension, the refusal cells are not written (the pinned invalid and
limit helpers write only `loads_error`), and the read surface is preserved.
`scratch` is deliberately free: a body that ran before a nested rejection may
have written it. -/
def Reject (s s' : PhaseState) (result : LoadsResult) (reason : LoadsReason) (off : Nat) : Prop :=
  s'.error = some ⟨result, reason, off⟩ ∧ s'.refusal = s.refusal ∧
    TapeExtends s s' ∧ Frame s s'

/-- Reject without any scratch write. -/
def RejectClean (s s' : PhaseState) (result : LoadsResult) (reason : LoadsReason) (off : Nat) : Prop :=
  Reject s s' result reason off ∧ s'.scratch = s.scratch

/-- A tape refusal: the aborted error, the refusal pair, an extending tape, and
the preserved read surface. -/
def Abort (s s' : PhaseState) (refuseOff errOff : Nat) : Prop :=
  s'.error = some ⟨.aborted, .sinkAbort, errOff⟩ ∧
    s'.refusal = some ⟨TAPE_REJECT_NONCHARACTER, refuseOff⟩ ∧
    TapeExtends s s' ∧ Frame s s'

/-! ## The contract value and composition -/

/-- One phase contract: the pinned phase and span, the precondition over the
phase's input record and state, the result/tape postcondition, the later proof
that realizes it, and the externs it calls. -/
structure PhaseContract (Input Output : Type) where
  phase : PhaseId
  span : LineSpan
  pre : Input → PhaseState → Prop
  post : Input → PhaseState → PhaseState → Output → Prop
  laterProof : String
  externs : List String

/-- A run function realizes a contract when every state satisfying the
precondition produces a result satisfying the postcondition. -/
def PhaseContract.Realized {Input Output : Type} (c : PhaseContract Input Output)
    (run : Input → PhaseState → Option (PhaseState × Output)) : Prop :=
  ∀ i s, c.pre i s → ∃ s' r, run i s = some (s', r) ∧ c.post i s s' r

/-- Sequential composition of two contracts over distinct input records through
an explicit adapter. The precondition carries the link: every state the first
contract may produce must satisfy the second's precondition for the adapted
input. -/
def PhaseContract.seq {I₁ I₂ O : Type} (c₁ : PhaseContract I₁ O)
    (c₂ : PhaseContract I₂ O) (adapt : I₁ → I₂) : PhaseContract I₁ O :=
  { phase := c₂.phase
    span := ⟨c₁.span.start, c₂.span.stop⟩
    pre := fun i s => c₁.pre i s ∧ ∀ s' r, c₁.post i s s' r → c₂.pre (adapt i) s'
    post := fun i s s' r => ∃ s'' r₁, c₁.post i s s'' r₁ ∧ c₂.post (adapt i) s'' s' r
    laterProof := c₂.laterProof
    externs := c₁.externs ++ c₂.externs }

/-! ## Result and reason code guards -/

#guard (LoadsResult.toCInt .ok) == 0
#guard (LoadsResult.toCInt .invalid) == 1
#guard (LoadsResult.toCInt .limit) == 2
#guard (LoadsResult.toCInt .aborted) == 3

#guard (LoadsReason.toCInt .none) == 0
#guard (LoadsReason.toCInt .unexpectedEnd) == 1
#guard (LoadsReason.toCInt .unexpectedByte) == 2
#guard (LoadsReason.toCInt .badLiteral) == 3
#guard (LoadsReason.toCInt .badNumber) == 4
#guard (LoadsReason.toCInt .badEscape) == 6
#guard (LoadsReason.toCInt .unpairedSurrogate) == 8
#guard (LoadsReason.toCInt .controlCharacter) == 9
#guard (LoadsReason.toCInt .expectedColon) == 10
#guard (LoadsReason.toCInt .expectedComma) == 11
#guard (LoadsReason.toCInt .trailingData) == 14
#guard (LoadsReason.toCInt .noncharacter) == 16
#guard (LoadsReason.toCInt .depthExceeded) == 18
#guard (LoadsReason.toCInt .sinkAbort) == 20

end Zjson.ParserProof.Core
