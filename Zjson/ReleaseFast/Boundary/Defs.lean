/-
# The ReleaseFast public boundary vocabulary

The composed entry's walk, its success projections, the boundary record that
carries its premises as fields, the adapter reference-replay premise, and R7's
six benchmark non-claims.
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.Core.State
import Zjson.ParserProof.ModelFull.GapTrailing

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin

/-- The walk the composed entry runs: the shipped dispatch's arm configuration,
on the staged base and the staged initial state. -/
def stagedWalk (st : Staged) : FullOut :=
  walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
    (stagedState st)

/-- The success projections at the boundary.  `Frame` is the read-surface
preservation `doc`/`win`/`capacity`/`anyHi` (`Core/State.lean:145`), not a
tape/count frame. -/
structure PublicSuccess (st : Staged) (tape : Tape) : Prop where
  tapeEq : (stagedWalk st).state.tape = (stagedState st).tape ++ packedTokens tape.tokens
  countEq : (stagedWalk st).state.count = tape.tokens.length
  errorEq : (stagedWalk st).state.error = some ⟨.ok, .none, 0⟩
  refusalEq : (stagedWalk st).state.refusal = (stagedState st).refusal
  frameEq : Frame (stagedState st) (stagedWalk st).state

/-- The composed public boundary record.  The three premises are fields so a
consumer cannot read an observable projection without seeing what it rests on. -/
structure PublicBoundary (a : AdapterInput) (st : Staged) : Prop where
  pre : AdapterPre a
  run : StageRun a (.staged st)
  safe : StagedBodySafe st
  accepts :
    (stagedWalk st).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape
  success : ∀ tape,
    parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape →
      PublicSuccess st tape
  invalid : (stagedWalk st).res = .invalid →
    ∃ e, parseBytes Limits.default (docBytes (stagedState st) st.n) = .error (.invalid e)
  limit : (stagedWalk st).res = .limit →
    parseBytes Limits.default (docBytes (stagedState st) st.n) = .error .depthExceeded
  notAborted : (stagedWalk st).res ≠ .aborted

/-- The adapter's reference replay on the UTF-8 refusal branch: whenever staging
refuses with `.badUtf8 off`, the reference parser refuses too, and `expose` (the
compiled adapter's `ParseError → loads_error` conversion) maps that reference
error to the public record.  It does NOT identify the exposed offset with
staging's `off`, nor require `expose` to preserve the reference offset. -/
def AdapterReplay (a : AdapterInput) (expose : ParseError → Option LoadsError) : Prop :=
  ∀ off, StageRun a (.badUtf8 off) →
    ∃ e, parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid e) ∧
      ∃ reason off', expose (.invalid e) = some ⟨.invalid, reason, off'⟩

/-- The boundary's Reader, Writer and Caller projections composed in one
record.  It reproves neither the Writer nor the Caller model: the fields are the
`PublicBoundary` projections. -/
structure CrossSurface (a : AdapterInput) (st : Staged) : Prop where
  reader : (stagedWalk st).res = .ok ↔
    ∃ tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape
  writerTape : ∀ tape,
    parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape →
      (stagedWalk st).state.tape = (stagedState st).tape ++ packedTokens tape.tokens
  writerCount : ∀ tape,
    parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape →
      (stagedWalk st).state.count = tape.tokens.length
  callerPre : AdapterPre a
  callerRun : StageRun a (.staged st)

/-- R7's six benchmark non-claims, one constructor per recorded bullet. -/
inductive BenchmarkNonClaim where
  | noEntryRatio | harnessOnly | harnessRatios | noCompetitorRerun
  | producerNotWalk | noDeployment
deriving Repr, DecidableEq

def BenchmarkNonClaim.statement : BenchmarkNonClaim → String
  | .noEntryRatio => "no Zig-through-public-Lean-entry ratio is claimed"
  | .harnessOnly =>
      "the only available comparison is the existing C harness, not the Zig entry"
  | .harnessRatios =>
      "the reported ratios are harness walk-arm measurements, not a Zig-versus-C entry result"
  | .noCompetitorRerun => "no fresh simdjson or yyjson comparison is claimed"
  | .producerNotWalk =>
      "the recorded competitor figures compare the Lean-LLVM producer, not the Zig walk"
  | .noDeployment => "no deployment or default-route result is claimed"

def benchmarkNonClaims : List BenchmarkNonClaim :=
  [.noEntryRatio, .harnessOnly, .harnessRatios, .noCompetitorRerun,
   .producerNotWalk, .noDeployment]

end Zjson.ReleaseFast.Boundary
