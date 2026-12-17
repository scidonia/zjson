/-
# Per-phase input records and contracts

Fifteen `PhaseContract` values, one per inventoried parser function, plus the
pre-inhabitation witnesses that show each precondition can hold. A contract
value is a specification target: its `laterProof` names the T2 realization, and
this module states no theorem.

`isWs` takes the byte itself, so its contract is over `Nat` rather than a
phase input record.
-/
import Zjson.ParserProof.Core.State

namespace Zjson.ParserProof.Core

open Zjson.JsonSurface.Writer

/-! ## Phase input records -/

/-- Input for `walkInvalid` and `walkLimit`. -/
structure ErrorInput where
  reason : LoadsReason
  offset : Nat
deriving Repr, DecidableEq

/-- Input for `numGrammar`. The written index is the contract's second output
component, not an input field. -/
structure NumInput where
  fastNum : Bool
  p : List Nat
  n : Nat
deriving Repr, DecidableEq

/-- Input for `neLit`. -/
structure LitInput where
  paddedBase : Bool
  q : List Nat
  n : Nat
  lit : Nat
  ln : Nat
deriving Repr, DecidableEq

/-- Input for `walkBody`. -/
structure BodyInput where
  base : PhaseInput
  quote : Nat
  close : Nat
  isKey : Bool
deriving Repr, DecidableEq

/-- Input for `parseValueAt`. -/
structure ParseInput where
  base : PhaseInput
  depth : Nat
  k : Nat
deriving Repr, DecidableEq

/-- Input for `valueAtToken`. `ip` is the entry `ep[k]`; its contract
precondition also bounds that entry by the logical input length. -/
structure ValueInput where
  base : PhaseInput
  p : Nat
  depth : Nat
  k : Nat
  ip : Nat
deriving Repr, DecidableEq

/-- Input for `stringValueAt`. -/
structure StringInput where
  base : PhaseInput
  p : Nat
  close : Nat
deriving Repr, DecidableEq

/-- Input for `objectLoop` and `arrayLoop`. -/
structure ContainerInput where
  base : PhaseInput
  depth : Nat
deriving Repr, DecidableEq

/-- Input for `scalarAt`. `ip` is the entry `ep[k]`; its contract precondition
also bounds that entry by the logical input length. -/
structure ScalarInput where
  base : PhaseInput
  p : Nat
  ip : Nat
  k : Nat
deriving Repr, DecidableEq

/-- Input for `walk`, `walkNopol`, and `walkPol`. -/
structure EntryInput where
  cfg : WalkConfig
  base : PhaseInput
deriving Repr, DecidableEq

/-- The whitespace test of `walk.zig:187-189` over the byte's code. -/
def isWsSpace (c : Nat) : Bool :=
  c == 32 || c == 10 || c == 13 || c == 9

/-- The number's scanned end, mirroring `walk.zig:694-699`: `ip` when the gap
is nonempty and its last byte is not whitespace, otherwise the first
whitespace at or after `p` before `ip`, or `ip` when there is none, or `p`
when `ip ≤ p`. -/
def scalarEnd (s : PhaseState) (p ip : Nat) : Nat :=
  if ip > p ∧ (isWsSpace (s.doc.getD (ip - 1) 0) = false) then
    ip
  else if p < ip then
    ((List.range (ip - p)).findSome?
      (fun j => if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none)).getD ip
  else
    p

/-- `0`-`9` as a byte test. -/
def numDigit (c : Nat) : Bool := decide (0x30 ≤ c ∧ c ≤ 0x39)

/-- The digit run from `i`, capped at `n` (`while i < n and p[i]` is a digit). -/
def numDigitRun (p : List Nat) (n i : Nat) : Nat :=
  ((List.range (n - i)).takeWhile (fun j => numDigit (p.getD (i + j) 0))).length

/-- `.` fraction step (`walk.zig:239-245`): `.error idx` is the index written
through `errp`; `.ok j` is the position after the step. -/
def numFracStep (p : List Nat) (n j : Nat) : Except Nat Nat :=
  if j < n ∧ p.getD j 0 = 0x2E then
    if j + 1 ≥ n ∨ numDigit (p.getD (j + 1) 0) = false then .error (j + 1)
    else .ok (j + 1 + numDigitRun p n (j + 1))
  else .ok j

/-- Exponent step (`walk.zig:246-255`). -/
def numExpStep (p : List Nat) (n j : Nat) : Except Nat Nat :=
  if j < n ∧ (p.getD j 0 = 0x65 ∨ p.getD j 0 = 0x45) then
    let j1 := if j + 1 < n ∧ (p.getD (j + 1) 0 = 0x2B ∨ p.getD (j + 1) 0 = 0x2D)
      then j + 2 else j + 1
    if j1 ≥ n ∨ numDigit (p.getD j1 0) = false then .error j1
    else .ok (j1 + numDigitRun p n j1)
  else .ok j

/-- The tail of the grammar scan: fraction, exponent, then the end check
(`walk.zig:256` writes `i` when `i ≠ n`). -/
def numGrammarTail (p : List Nat) (n j : Nat) : Bool × Option Nat :=
  match numFracStep p n j with
  | .error idx => (false, some idx)
  | .ok j1 =>
    match numExpStep p n j1 with
    | .error idx => (false, some idx)
    | .ok j2 => if j2 = n then (true, none) else (false, some j2)

/-- The pinned `num_grammar` grammar path (`walk.zig:221-259`) as the reference
the contract names: the accepted flag and the index written through `errp`
(`none` on the accept path). The `FLAT_FAST_NUM` prefix (`walk.zig:212-220`)
only short-circuits an acceptance the grammar path also reaches and writes
nothing, so it leaves both components unchanged. -/
def numGrammarRef (i : NumInput) : Bool × Option Nat :=
  let p := i.p
  let n := i.n
  let j0 := if 0 < n ∧ p.getD 0 0 = 0x2D then 1 else 0
  if j0 < n then
    if p.getD j0 0 = 0x30 then numGrammarTail p n (j0 + 1)
    else if 0x31 ≤ p.getD j0 0 ∧ p.getD j0 0 ≤ 0x39 then
      numGrammarTail p n (j0 + numDigitRun p n j0)
    else (false, some j0)
  else (false, some j0)

/-- The little-endian byte `j` of the pinned literal word. -/
def litByte (lit : Nat) (j : Nat) : Nat := (lit / 256 ^ j) % 256

/-- The pinned `ne_lit` byte loop (`walk.zig:270-287`) as the reference the
contract names: `some j` is the first position whose byte is missing or
differs, `none` is acceptance. The padded word comparison
(`walk.zig:265-269`) only short-circuits an acceptance the loop also reaches
and writes nothing. -/
def neLitRef (i : LitInput) : Bool × Option Nat :=
  match (List.range i.ln).findSome?
      (fun j => if j ≥ i.n ∨ i.q.getD j 0 ≠ litByte i.lit j then some j else none) with
  | some j => (false, some j)
  | none => if i.n = i.ln then (true, none) else (false, some i.ln)

/-! ## Per-phase contracts -/

/-- `isWs` (`walk.zig:187-189`). -/
def isWsContract : PhaseContract Nat Bool :=
  { phase := .isWs
    span := ⟨187, 189⟩
    pre := fun c _ => c < 256
    post := fun c s s' r => s' = s ∧ r = isWsSpace c
    laterProof := "Zjson.ParserProof.Agreement.Helpers.isWs_contract"
    externs := [] }

/-- `walkInvalid` (`walk.zig:191-196`). -/
def walkInvalidContract : PhaseContract ErrorInput LoadsResult :=
  { phase := .walkInvalid
    span := ⟨191, 196⟩
    pre := fun _ _ => True
    post := fun i s s' r =>
      r = .invalid ∧ s' = { s with error := some ⟨.invalid, i.reason, i.offset⟩ }
    laterProof := "Zjson.ParserProof.Agreement.Error.walkInvalid_contract"
    externs := [] }

/-- `walkLimit` (`walk.zig:198-203`). -/
def walkLimitContract : PhaseContract ErrorInput LoadsResult :=
  { phase := .walkLimit
    span := ⟨198, 203⟩
    pre := fun _ _ => True
    post := fun i s s' r =>
      r = .limit ∧ s' = { s with error := some ⟨.limit, i.reason, i.offset⟩ }
    laterProof := "Zjson.ParserProof.Agreement.Error.walkLimit_contract"
    externs := [] }

/-- `numGrammar` (`walk.zig:209-260`). The post names the pinned grammar scan
as the reference: `none` on acceptance (the accept path returns before the
`errp` store) and `some idx` for the first offending index on rejection. -/
def numGrammarContract : PhaseContract NumInput (Bool × Option Nat) :=
  { phase := .numGrammar
    span := ⟨209, 260⟩
    pre := fun i _ => i.n ≤ i.p.length
    post := fun i s s' r => s' = s ∧ r = numGrammarRef i
    laterProof := "Zjson.ParserProof.Agreement.Number.numGrammar_contract"
    externs := [] }

/-- `neLit` (`walk.zig:264-288`). The post names the pinned byte loop as the
reference: `none` on acceptance (the accept paths return before the `ei`
store) and `some idx` for the first missing or differing position on
rejection. -/
def neLitContract : PhaseContract LitInput (Bool × Option Nat) :=
  { phase := .neLit
    span := ⟨264, 288⟩
    pre := fun i _ => i.n ≤ i.q.length ∧ i.ln ≤ 5
    post := fun i s s' r => s' = s ∧ r = neLitRef i
    laterProof := "Zjson.ParserProof.Agreement.Literal.neLit_contract"
    externs := [] }

/-- `walkBody` (`walk.zig:292-408`). -/
def walkBodyContract : PhaseContract BodyInput LoadsResult :=
  { phase := .walkBody
    span := ⟨292, 408⟩
    pre := fun i s => PhasePre i.base s ∧ i.quote < i.close ∧ i.close < i.base.n
    post := fun i s s' r =>
      (r = .ok ∧ AcceptPushBody s s' TAG_STRING i.quote (i.close + 1)) ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .aborted ∧ ∃ at_, Abort s s' (i.quote + 1 + at_) (i.quote + 1))
    laterProof := "Zjson.ParserProof.Agreement.Body.walkBody_contract"
    externs := ["llzig_validate_body", "llzig_body_scan", "llzig_string_body",
      "llzig_source_offset"] }

/-- `parseValueAt` (`walk.zig:413-422`). -/
def parseValueAtContract : PhaseContract ParseInput LoadsResult :=
  { phase := .parseValueAt
    span := ⟨413, 422⟩
    pre := fun i s => PhasePre i.base s ∧ i.k < i.base.ep.length ∧
      i.depth ≤ i.base.depthLimit
    post := fun i s s' r =>
      (r = .ok ∧ TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧
        Frame s s') ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Entry.parseValueAt_contract"
    externs := [] }

/-- `valueAtToken` (`walk.zig:435-484`). The container branches push their
opening record before the nested call, so a rejecting nested call may leave a
tape extension; the string branch's accept record is `AcceptPushBody`. An
`.ok` result requires `p < n` (the pinned `pu >= n` rejection, `walk.zig:449`),
an opening record requires `depth < depthLimit` (the pinned check before each
push, `walk.zig:452-453, 462-464`), the string branch requires `p < ip < n`
(`stringValueAt`'s close check, `walk.zig:489-490`, against the body's
`close - quote - 1`, `walk.zig:340`), and the scalar branches require
`p < ip` (the `ee` scan `walk.zig:694-699` leaves a nonempty lexeme). The
precondition orders the caller's two entries: the consumed value position
precedes the entry the dispatch reads as its close or scalar end (`p < ip`),
and a position at or past `n` keeps the pinned `.unexpectedByte` rejection
without reading an entry (`base.n ≤ p`). -/
def valueAtTokenContract : PhaseContract ValueInput LoadsResult :=
  { phase := .valueAtToken
    span := ⟨435, 484⟩
    pre := fun i s => PhasePre i.base s ∧ i.depth ≤ i.base.depthLimit ∧
      i.k < i.base.ep.length ∧ i.ip = i.base.ep.getD i.k 0 ∧
      i.ip ≤ i.base.n ∧ (i.p < i.ip ∨ i.base.n ≤ i.p)
    post := fun i s s' r =>
      (r = .ok ∧ i.p < i.base.n ∧
        (((i.depth < i.base.depthLimit ∧ s.doc[i.p]? = some 0x7B) ∧
            ∃ extra : List Nat,
              s'.tape = s.tape ++ [packedWord TAG_OPEN_OBJECT i.p (i.p + 1)] ++ extra ∧
              s'.count = s.count + 1 + extra.length ∧
              s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
         ((i.depth < i.base.depthLimit ∧ s.doc[i.p]? = some 0x5B) ∧
            ∃ extra : List Nat,
              s'.tape = s.tape ++ [packedWord TAG_OPEN_ARRAY i.p (i.p + 1)] ++ extra ∧
              s'.count = s.count + 1 + extra.length ∧
              s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
         ((s.doc[i.p]? = some 0x22) ∧ i.p < i.ip ∧ i.ip < i.base.n ∧
            AcceptPushBody s s' TAG_STRING i.p (i.ip + 1)) ∨
         (i.p < i.ip ∧ (∃ c, s.doc[i.p]? = some c ∧
              (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39))) ∧
            AcceptPush s s' TAG_NUMBER i.p (scalarEnd s i.p i.ip)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x74 ∧ AcceptPush s s' TAG_TRUE i.p (i.p + 4)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x66 ∧ AcceptPush s s' TAG_FALSE i.p (i.p + 5)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x6E ∧ AcceptPush s s' TAG_NULL i.p (i.p + 4)))) ∨
      (r = .invalid ∧
        ((i.p ≥ i.base.n ∧ RejectClean s s' .invalid .unexpectedByte i.p) ∨
         (∃ reason off, Reject s s' .invalid reason off))) ∨
      (r = .limit ∧
        ((i.p < i.base.n ∧ i.depth ≥ i.base.depthLimit ∧
            RejectClean s s' .limit .depthExceeded i.p) ∨
         (∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off))) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Value.valueAtToken_contract"
    externs := [] }

/-- `stringValueAt` (`walk.zig:488-492`). The caller passes the opening quote
position and the next entry as the closing quote; a closing position not after
the opening is not a caller-valid body, because the pinned body computes
`close - quote - 1` (`walk.zig:340`), so the precondition requires
`p < close`. A close at or past `n` remains admissible: it is the pinned
`.unexpectedEnd` rejection (`walk.zig:489-490`), and `p < n ≤ close` already
implies `p < close`. -/
def stringValueAtContract : PhaseContract StringInput LoadsResult :=
  { phase := .stringValueAt
    span := ⟨488, 492⟩
    pre := fun i s => PhasePre i.base s ∧ i.p < i.base.n ∧ i.p < i.close
    post := fun i s s' r =>
      (i.close < i.base.n ∧
        ((r = .ok ∧ AcceptPushBody s s' TAG_STRING i.p (i.close + 1)) ∨
         (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
         (r = .aborted ∧ ∃ at_, Abort s s' (i.p + 1 + at_) (i.p + 1)))) ∨
      (i.close ≥ i.base.n ∧ r = .invalid ∧
        RejectClean s s' .invalid .unexpectedEnd i.p)
    laterProof := "Zjson.ParserProof.Agreement.Value.stringValueAt_contract"
    externs := [] }

/-- `objectLoop` (`walk.zig:497-568`). The loop's own sites write
`.unexpectedByte`/`.unexpectedEnd`/`.expectedColon`/`.expectedComma` (508, 516,
525, 536, 537, 550, 558, 563, 564); the `.invalid` branch is unrestricted in
`reason` because the nested `walkBody` (`walk.zig:528-530`) and `valueAtToken`
(`walk.zig:543-544`) propagations carry their own reasons. -/
def objectLoopContract : PhaseContract ContainerInput LoadsResult :=
  { phase := .objectLoop
    span := ⟨497, 568⟩
    pre := fun i s => PhasePre i.base s ∧ i.depth ≤ i.base.depthLimit ∧ 0 < s.count
    post := fun i s s' r =>
      (r = .ok ∧ TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧
        Frame s s') ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Container.objectLoop_contract"
    externs := [] }

/-- `arrayLoop` (`walk.zig:573-676`). The loop's own sites write
`.unexpectedByte`/`.expectedComma` (600, 619, 659, 671); the `.invalid` branch
is unrestricted in `reason` because the nested `objectLoop` (`walk.zig:627-628`),
`stringValueAt` (`walk.zig:643-645`), and `scalarAt` (`walk.zig:648-649`)
propagations carry their own reasons. The loop's own depth checks are the
`walkLimit` calls at `vu` (`walk.zig:622-623, 632-633`). -/
def arrayLoopContract : PhaseContract ContainerInput LoadsResult :=
  { phase := .arrayLoop
    span := ⟨573, 676⟩
    pre := fun i s => PhasePre i.base s ∧ i.depth ≤ i.base.depthLimit ∧ 0 < s.count
    post := fun i s s' r =>
      (r = .ok ∧ TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧
        Frame s s') ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Container.arrayLoop_contract"
    externs := [] }

/-- `scalarAt` (`walk.zig:681-765`). The accepted lexeme gap `[p, ip)` is
nonempty: a digit, `-`, or a literal's first byte is not whitespace, so the
`ee` scan that chooses the number or literal span never returns `p`
(`walk.zig:694-699`), and the pinned grammar and literal helpers then read a
nonempty gap. A rejecting input with `ip ≤ p` stays admissible through the
invalid branch. -/
def scalarAtContract : PhaseContract ScalarInput LoadsResult :=
  { phase := .scalarAt
    span := ⟨681, 765⟩
    pre := fun i s => PhasePre i.base s ∧ i.p < i.base.n ∧
      i.k < i.base.ep.length ∧ i.ip = i.base.ep.getD i.k 0 ∧
      i.ip ≤ i.base.n
    post := fun i s s' r =>
      (r = .ok ∧
        (i.p < i.ip ∧ (∃ c, s.doc[i.p]? = some c ∧
            (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39))) ∧
          AcceptPush s s' TAG_NUMBER i.p (scalarEnd s i.p i.ip)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x74 ∧ AcceptPush s s' TAG_TRUE i.p (i.p + 4)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x66 ∧ AcceptPush s s' TAG_FALSE i.p (i.p + 5)) ∨
         (i.p < i.ip ∧ s.doc[i.p]? = some 0x6E ∧ AcceptPush s s' TAG_NULL i.p (i.p + 4))) ∨
      (r = .invalid ∧ ∃ reason off,
        (reason = .badNumber ∨ reason = .unexpectedByte ∨ reason = .badLiteral) ∧
        RejectClean s s' .invalid reason off)
    laterProof := "Zjson.ParserProof.Agreement.Value.scalarAt_contract"
    externs := ["llzig_gap_recover"] }

/-- `walk` (`walk.zig:767-831`). -/
def walkContract : PhaseContract EntryInput LoadsResult :=
  { phase := .walk
    span := ⟨767, 831⟩
    pre := fun i s => PhasePre i.base s ∧ s.tape = [] ∧ s.count = 0 ∧
      s.error = none ∧ s.refusal = none
    post := fun i s s' r =>
      (r = .ok ∧ ∃ records, AcceptFinal s s' records) ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Entry.walk_contract"
    externs := [] }

/-- `walkNopol` (`walk.zig:839-856`). -/
def walkNopolContract : PhaseContract EntryInput LoadsResult :=
  { phase := .walkNopol
    span := ⟨839, 856⟩
    pre := fun i s => PhasePre i.base s ∧ s.tape = [] ∧ s.count = 0 ∧
      s.error = none ∧ s.refusal = none ∧ i.cfg.policy = false
    post := fun i s s' r =>
      (r = .ok ∧ ∃ records, AcceptFinal s s' records) ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Entry.walkNopol_contract"
    externs := [] }

/-- `walkPol` (`walk.zig:858-875`). The empty-and-policy instance is rejected
by the Zig `@compileError` at `walk.zig:836-837`. -/
def walkPolContract : PhaseContract EntryInput LoadsResult :=
  { phase := .walkPol
    span := ⟨858, 875⟩
    pre := fun i s => PhasePre i.base s ∧ s.tape = [] ∧ s.count = 0 ∧
      s.error = none ∧ s.refusal = none ∧ ¬(i.cfg.empty ∧ i.cfg.policy)
    post := fun i s s' r =>
      (r = .ok ∧ ∃ records, AcceptFinal s s' records) ∨
      (r = .invalid ∧ ∃ reason off, Reject s s' .invalid reason off) ∨
      (r = .limit ∧ ∃ off, off < i.base.n ∧ Reject s s' .limit .depthExceeded off) ∨
      (r = .aborted ∧ ∃ refuseOff errOff, Abort s s' refuseOff errOff)
    laterProof := "Zjson.ParserProof.Agreement.Entry.walkPol_contract"
    externs := [] }

/-! ## Documentation lists -/

/-- The direct reject reasons `walkBody` can name. The body validator's reasons
are T3's to classify. -/
def bodyRejectReasons : List LoadsReason :=
  [.badEscape, .unpairedSurrogate, .controlCharacter, .noncharacter]

/-- The fifteen contract values. -/
def contractNames : List String :=
  ["isWsContract", "walkInvalidContract", "walkLimitContract", "numGrammarContract",
   "neLitContract", "walkBodyContract", "parseValueAtContract", "valueAtTokenContract",
   "stringValueAtContract", "objectLoopContract", "arrayLoopContract",
   "scalarAtContract", "walkContract", "walkNopolContract", "walkPolContract"]

#guard contractNames.length == 15

/-! ## Pre-inhabitation witnesses

Each example shows only that the contract's precondition is satisfiable at the
plan's witness values. It is not a realization claim; realization is T2's.
-/

private def witnessState : PhaseState :=
  { doc := [0x31, 0x32, 0x33, 0x34]
    win := [0x31, 0x32, 0x33, 0x34]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def valueWitnessState : PhaseState :=
  { doc := [0x7B]
    win := [0x7B]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def objectWitnessState : PhaseState :=
  { doc := [0x7D]
    win := [0x7D]
    scratch := []
    tape := [packedWord TAG_OPEN_OBJECT 0 1]
    count := 1
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def arrayWitnessState : PhaseState :=
  { doc := [0x5D]
    win := [0x5D]
    scratch := []
    tape := [packedWord TAG_OPEN_ARRAY 0 1]
    count := 1
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def scalarWitnessState : PhaseState :=
  { doc := [0x31, 0x20]
    win := [0x31, 0x20]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def witnessInput : PhaseInput :=
  { n := 4, ep := [0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], xp := [0], nxp := 1,
    depthLimit := 520 }

private def valueBase : PhaseInput :=
  { n := 1, ep := [1, 1, 1, 1, 1, 1, 1, 1, 1], xp := [0], nxp := 1,
    depthLimit := 520 }

private def containerBase : PhaseInput :=
  { n := 1, ep := [1, 1, 1, 1, 1, 1, 1, 1, 1], xp := [], nxp := 0,
    depthLimit := 520 }

private def scalarBase : PhaseInput :=
  { n := 2, ep := [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], xp := [0], nxp := 1,
    depthLimit := 520 }

private def entryBase : PhaseInput :=
  { n := 1, ep := [0, 1, 1, 1, 1, 1, 1, 1, 1], xp := [0], nxp := 1,
    depthLimit := 520 }

private def entryCfg : WalkConfig :=
  { validateOnly := false, empty := false, policy := false, paddedBase := false, fastNum := false }

private def witnessPre : PhasePre witnessInput witnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

private def valuePre : PhasePre valueBase valueWitnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

private def objectPre : PhasePre containerBase objectWitnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

private def arrayPre : PhasePre containerBase arrayWitnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

private def scalarPre : PhasePre scalarBase scalarWitnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

private def entryPre : PhasePre entryBase witnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

example : ∃ c : Nat, isWsContract.pre c witnessState :=
  ⟨32, by show (32 : Nat) < 256; decide⟩

example : ∃ i : ErrorInput, walkInvalidContract.pre i witnessState :=
  ⟨{ reason := .unexpectedEnd, offset := 0 }, trivial⟩

example : ∃ i : ErrorInput, walkLimitContract.pre i witnessState :=
  ⟨{ reason := .depthExceeded, offset := 1 }, trivial⟩

example : ∃ i : NumInput, numGrammarContract.pre i witnessState :=
  ⟨{ fastNum := false, p := [0x31], n := 1 },
   by show (1 : Nat) ≤ 1; decide⟩

example : ∃ i : LitInput, neLitContract.pre i witnessState :=
  ⟨{ paddedBase := false, q := [0x74, 0x72, 0x75, 0x65], n := 4,
     lit := LIT_TRUE, ln := 4 },
   by show (4 : Nat) ≤ 4 ∧ (4 : Nat) ≤ 5; decide⟩

example : ∃ i : BodyInput, walkBodyContract.pre i witnessState :=
  ⟨{ base := witnessInput, quote := 0, close := 2, isKey := false },
   by
     show PhasePre witnessInput witnessState ∧ (0 : Nat) < 2 ∧ (2 : Nat) < 4
     exact ⟨witnessPre, by decide, by decide⟩⟩

example : ∃ i : ParseInput, parseValueAtContract.pre i witnessState :=
  ⟨{ base := witnessInput, depth := 0, k := 0 },
   by
     show PhasePre witnessInput witnessState ∧ (0 : Nat) < 12 ∧ (0 : Nat) ≤ 520
     exact ⟨witnessPre, by decide, by decide⟩⟩

example : ∃ i : ValueInput, valueAtTokenContract.pre i valueWitnessState :=
  ⟨{ base := valueBase, p := 0, depth := 0, k := 0, ip := 1 },
   by
     show PhasePre valueBase valueWitnessState ∧ (0 : Nat) ≤ 520 ∧
       (0 : Nat) < 9 ∧ (1 : Nat) = valueBase.ep.getD 0 0 ∧
       (1 : Nat) ≤ 1 ∧ ((0 : Nat) < 1 ∨ (1 : Nat) ≤ 0)
     exact ⟨valuePre, by decide, by decide, by decide, by decide, by decide⟩⟩

example : ∃ i : StringInput, stringValueAtContract.pre i witnessState :=
  ⟨{ base := witnessInput, p := 0, close := 2 },
   by
     show PhasePre witnessInput witnessState ∧ (0 : Nat) < 4 ∧ (0 : Nat) < 2
     exact ⟨witnessPre, by decide, by decide⟩⟩

example : ∃ i : ContainerInput, objectLoopContract.pre i objectWitnessState :=
  ⟨{ base := containerBase, depth := 0 },
   by
     show PhasePre containerBase objectWitnessState ∧ (0 : Nat) ≤ 520 ∧ (0 : Nat) < 1
     exact ⟨objectPre, by decide, by decide⟩⟩

example : ∃ i : ContainerInput, arrayLoopContract.pre i arrayWitnessState :=
  ⟨{ base := containerBase, depth := 0 },
   by
     show PhasePre containerBase arrayWitnessState ∧ (0 : Nat) ≤ 520 ∧ (0 : Nat) < 1
     exact ⟨arrayPre, by decide, by decide⟩⟩

example : ∃ i : ScalarInput, scalarAtContract.pre i scalarWitnessState :=
  ⟨{ base := scalarBase, p := 0, ip := 1, k := 0 },
   by
     show PhasePre scalarBase scalarWitnessState ∧ (0 : Nat) < 2 ∧
       (0 : Nat) < 10 ∧ (1 : Nat) = scalarBase.ep.getD 0 0 ∧
       (1 : Nat) ≤ 2
     exact ⟨scalarPre, by decide, by decide, by decide, by decide⟩⟩

example : ∃ i : EntryInput, walkContract.pre i witnessState :=
  ⟨{ cfg := entryCfg, base := entryBase },
   by
     show PhasePre entryBase witnessState ∧ witnessState.tape = [] ∧
       witnessState.count = 0 ∧ witnessState.error = none ∧
       witnessState.refusal = none
     exact ⟨entryPre, rfl, rfl, rfl, rfl⟩⟩

example : ∃ i : EntryInput, walkNopolContract.pre i witnessState :=
  ⟨{ cfg := entryCfg, base := entryBase },
   by
     show PhasePre entryBase witnessState ∧ witnessState.tape = [] ∧
       witnessState.count = 0 ∧ witnessState.error = none ∧
       witnessState.refusal = none ∧ entryCfg.policy = false
     exact ⟨entryPre, rfl, rfl, rfl, rfl, rfl⟩⟩

example : ∃ i : EntryInput, walkPolContract.pre i witnessState :=
  ⟨{ cfg := { entryCfg with policy := true }, base := entryBase },
   by
     show PhasePre entryBase witnessState ∧ witnessState.tape = [] ∧
       witnessState.count = 0 ∧ witnessState.error = none ∧
       witnessState.refusal = none ∧ ¬(false ∧ true)
     exact ⟨entryPre, rfl, rfl, rfl, rfl, by decide⟩⟩

end Zjson.ParserProof.Core
