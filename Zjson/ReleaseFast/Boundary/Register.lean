/-
# The assumption register for the boundary composition

Every premise the composition carries or explicitly does not cross: R3's
A1/A1b/A2/A3 and A4–A7, the adapter reference replay, the five Safety
source-to-native items, R1's relied-on assumptions, the H2 excluded rows, and
R7's six benchmark non-claims.
-/
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Safety.Boundary
import Zjson.ReleaseFast.Pin.Entry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Safety

/-- Every premise the boundary composition carries or explicitly does not cross. -/
inductive TrustedRow where
  | bodySpanGeometry          -- R3 A1
  | bodyUtf8Slice             -- R3 A1b
  | prefilterSoundness        -- R3 A2
  | polNoRawNoncharacter      -- R3 A3
  | modelSourceNoncharacter   -- R3 A4
  | sourceAbortChannel        -- R3 A5
  | escapeListRepresentation  -- R3 A6
  | unterminatedBodySpans     -- R3 A7
  | walkBodyStepWiring        -- the walk's body step vs the policy arm's abort
  | adapterRefusalReplay      -- the `AdapterReplay` premise
  | safety (b : BoundaryItem) -- the five source-to-native items
deriving Repr, DecidableEq

def TrustedRow.statement : TrustedRow → String
  | .bodySpanGeometry =>
      "per-read-span terminated geometry: StagedBodySpan st"
  | .bodyUtf8Slice =>
      "per-read-body UTF-8: StagedBodyUtf8 st; no utf8Ok slice lemma exists"
  | .prefilterSoundness =>
      "nopol/empty prefilter soundness: StagedPrefilterSound st"
  | .polNoRawNoncharacter =>
      "pol no-raw-noncharacter: StagedBodySafe.noncharacter"
  | .modelSourceNoncharacter =>
      "model/source alignment for raw noncharacters: not claimed"
  | .sourceAbortChannel =>
      "the compiled adapter's exposure of an aborted result is not identified with the model-side adapterOut rendering"
  | .escapeListRepresentation =>
      "escape-list representation: xp/nxp beyond length"
  | .unterminatedBodySpans =>
      "unterminated string spans: outside StagedBodySpan"
  | .walkBodyStepWiring =>
      "the public source walk is pinnedWalk; it runs the arm-selected body step, and its raw U+FDD0 refusal is noncharBytes_pinnedWalk_aborted; compiled agreement is recorded through the image/status realization"
  | .adapterRefusalReplay =>
      "on refusal the adapter replays `parseBytes` and returns its `ParseError`; `expose` is the compiled adapter's `ParseError → loads_error` conversion (R1 `.adapterRefusalReplay`)"
  | .safety b => b.statement

def trustedRows : List TrustedRow :=
  [.bodySpanGeometry, .bodyUtf8Slice, .prefilterSoundness, .polNoRawNoncharacter,
   .modelSourceNoncharacter, .sourceAbortChannel, .escapeListRepresentation,
   .unterminatedBodySpans, .walkBodyStepWiring, .adapterRefusalReplay,
   .safety .externBodyTrust, .safety .cMemoryAbiFidelity,
   .safety .stockZigTranscription, .safety .noFallback,
   .safety .writerContract]

/-- R1 assumptions this composition actually uses: the reference identity, and
the adapter-refusal replay that the `AdapterReplay` premise refines.  The
staging padded window is derived in R2 (`paddedWindow_getD_pad`), not assumed. -/
def r1Relied : List ExternalAssumption :=
  [.theoremReferenceSplit, .adapterRefusalReplay]

/-- The H2 rows outside `TokenAligned`/`ExactRowClass`. -/
inductive ExcludedRow where
  | unterminatedBody | scalarOverrun | displacedNumber | closeRow | rawNonAsciiBody
deriving Repr, DecidableEq

def ExcludedRow.statement : ExcludedRow → String
  | .unterminatedBody =>
      "unterminated body family: outside ExactRowClass (Diagnostics/Exact.lean:1-16)"
  | .scalarOverrun =>
      "scalar overrun family: excluded by NoScalarOverrun"
  | .displacedNumber =>
      "offset-displaced badNumber rows: pinErrorFull adds numErrIndex"
  | .closeRow =>
      "close-row family (expectedCloseBracket/Brace): outside ExactRowClass"
  | .rawNonAsciiBody =>
      "raw/non-ASCII body rows: outside BodySpansExact"

def excludedRows : List ExcludedRow :=
  [.unterminatedBody, .scalarOverrun, .displacedNumber, .closeRow, .rawNonAsciiBody]

theorem trustedRows_complete : ∀ r : TrustedRow, r ∈ trustedRows := by
  intro r
  cases r with
  | bodySpanGeometry => decide
  | bodyUtf8Slice => decide
  | prefilterSoundness => decide
  | polNoRawNoncharacter => decide
  | modelSourceNoncharacter => decide
  | sourceAbortChannel => decide
  | escapeListRepresentation => decide
  | unterminatedBodySpans => decide
  | walkBodyStepWiring => decide
  | adapterRefusalReplay => decide
  | safety b => cases b <;> decide

set_option maxRecDepth 1000000 in
theorem trustedRows_named : trustedRows.all (fun r => decide (r.statement ≠ "")) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem r1Relied_subset :
    r1Relied.all (fun a => decide (a ∈ externalAssumptions)) = true := by
  decide

theorem r1Relied_mem {a : ExternalAssumption} (h : a ∈ r1Relied) :
    a ∈ externalAssumptions := by
  have hs := r1Relied_subset
  rw [List.all_eq_true] at hs
  exact of_decide_eq_true (hs a h)

set_option maxRecDepth 1000000 in
theorem r1Relied_named : r1Relied.all (fun a => decide (a.statement ≠ "")) = true := by
  decide

theorem excludedRows_complete : ∀ r : ExcludedRow, r ∈ excludedRows := by
  intro r
  cases r <;> decide

set_option maxRecDepth 1000000 in
theorem excludedRows_named :
    excludedRows.all (fun r => decide (r.statement ≠ "")) = true := by
  decide

theorem benchmarkNonClaims_length : benchmarkNonClaims.length = 6 := by
  decide

theorem benchmarkNonClaims_statements :
    benchmarkNonClaims.map BenchmarkNonClaim.statement =
      [ "no Zig-through-public-Lean-entry ratio is claimed"
      , "the only available comparison is the existing C harness, not the Zig entry"
      , "the reported ratios are harness walk-arm measurements, not a Zig-versus-C entry result"
      , "no fresh simdjson or yyjson comparison is claimed"
      , "the recorded competitor figures compare the Lean-LLVM producer, not the Zig walk"
      , "no deployment or default-route result is claimed" ] := by
  rfl

/-- The bundle of everything the release claim rests on and the composition
theorems extracted from it. -/
structure TrustedCore : Prop where
  rowsComplete : ∀ r : TrustedRow, r ∈ trustedRows
  rowsNamed : trustedRows.all (fun r => decide (r.statement ≠ "")) = true
  r1Subset : r1Relied.all (fun a => decide (a ∈ externalAssumptions)) = true
  excludedComplete : ∀ r : ExcludedRow, r ∈ excludedRows
  excludedNamed : excludedRows.all (fun r => decide (r.statement ≠ "")) = true
  nonClaimsPinned : benchmarkNonClaims.map BenchmarkNonClaim.statement =
    [ "no Zig-through-public-Lean-entry ratio is claimed"
    , "the only available comparison is the existing C harness, not the Zig entry"
    , "the reported ratios are harness walk-arm measurements, not a Zig-versus-C entry result"
    , "no fresh simdjson or yyjson comparison is claimed"
    , "the recorded competitor figures compare the Lean-LLVM producer, not the Zig walk"
    , "no deployment or default-route result is claimed" ]
  boundary : ∀ {a : AdapterInput} {st : Staged}, AdapterPre a →
    StageRun a (.staged st) → StagedBodySafe st → PublicBoundary a st
  narrowed : NarrowedBoundarySurface
  composed : ComposedBoundarySurface
  exactRejection : ∀ {st : Staged} (cfg : WalkConfig),
    TokenAligned (stagedEntryInput cfgCovered st) (stagedState st) →
    (walkFull (stagedEntryInput cfg st) (stagedState st)).res = .invalid →
    ∃ reason off,
      (walkFull (stagedEntryInput cfg st) (stagedState st)).state.error =
        some ⟨.invalid, reason, off⟩ ∧
      ∃ e, parseBytes Limits.default (docBytes (stagedState st) st.n) = .error (.invalid e) ∧
        pinErrorFull st.doc st.n (.invalid e) = some ⟨.invalid, reason, off⟩
  early : ∀ {a : AdapterInput} (_hpre : AdapterPre a)
    (expose : ParseError → Option LoadsError) (_hreplay : AdapterReplay a expose)
    {o : StageOutcome}, StageRun a o →
    ((∃ st, o = .staged st) ∨ o = .byteOrderMark ∨ (∃ off, o = .badUtf8 off) ∨
      o = .allocFail ∨ o = .adapterNoMemory) ∧
    (o = .byteOrderMark →
      parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid .byteOrderMark)) ∧
    (∀ off, o = .badUtf8 off →
      ∃ e reason off',
        parseBytes Limits.default (bytesOf (a.data.take a.n)) = .error (.invalid e) ∧
          expose (.invalid e) = some ⟨.invalid, reason, off'⟩)

theorem trustedCore : TrustedCore :=
  { rowsComplete := trustedRows_complete
    rowsNamed := trustedRows_named
    r1Subset := r1Relied_subset
    excludedComplete := excludedRows_complete
    excludedNamed := excludedRows_named
    nonClaimsPinned := benchmarkNonClaims_statements
    boundary := fun hpre hrun hsafe => publicBoundary hpre hrun hsafe
    narrowed := narrowedBoundarySurface
    composed := composedBoundary
    exactRejection := fun cfg h hinv => publicExactRejection cfg h hinv
    early := fun {a : AdapterInput} (hpre : AdapterPre a)
      (expose : ParseError → Option LoadsError) (hreplay : AdapterReplay a expose)
      {o : StageOutcome} (hrun : StageRun a o) => earlyRefusal hpre expose hreplay hrun }

theorem publicBoundary_of_trustedCore {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) (hsafe : StagedBodySafe st) :
    PublicBoundary a st :=
  trustedCore.boundary hpre hrun hsafe

end Zjson.ReleaseFast.Boundary
