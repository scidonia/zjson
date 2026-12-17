/-
# The public target theorem and its obligation map

`publicTarget` is the public ReleaseFast statement: the native entry
(`parseBytesNativeTape`) and the reference parser (`parseBytes`) agree on
acceptance, the packed tape's records are the reference's token list, the packed
extent is `16 + 8 * count`, and both entries refuse an over-long input with
`inputTooLong`. It is a `def : Prop`, stated and not proved. The 13-row
obligation map names, for every public-theorem obligation, the concrete
contract/Lean anchor it will consume, its status, and the E2/E3 file that owns
it.
-/
import Zjson.ReleaseFast.Public.Freeze
import LeanLLVM.JSON.ParseNative

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ReleaseFast.Pin

/-! ## The target -/

/-- The native entry accepts `bs`. -/
def nativeOk (bs : ByteArray) : Prop :=
  ∃ t : NativeTape, parseBytesNativeTape Limits.default bs = .ok t

/-- The reference parser accepts `bs`. -/
def refOk (bs : ByteArray) : Prop :=
  ∃ t : Tape, parseBytes Limits.default bs = .ok t

/-- The native entry refuses `bs` with `e`. -/
def nativeRefuses (bs : ByteArray) (e : ParseError) : Prop :=
  parseBytesNativeTape Limits.default bs = .error e

/-- The reference parser refuses `bs` with `e`. -/
def refRefuses (bs : ByteArray) (e : ParseError) : Prop :=
  parseBytes Limits.default bs = .error e

/-- The public agreement statement at one input: acceptance, the packed tape's
relation to the reference's tokens, and the refusal reason. -/
def publicTargetAt (bs : ByteArray) : Prop :=
  (bs.size ≤ Limits.default.maxInput →
    (nativeOk bs ↔ refOk bs) ∧
    (∀ (t : NativeTape),
      parseBytesNativeTape Limits.default bs = .ok t →
      ∃ (rt : Tape),
        parseBytes Limits.default bs = .ok rt ∧
        rt.input = bs ∧
        t.input = bs ∧
        t.tokens = rt.tokens ∧
        t.count = rt.tokens.length ∧
        t.buffer.size = 16 + 8 * t.count) ∧
    (∀ (e : ParseError), nativeRefuses bs e ↔ refRefuses bs e)) ∧
  (Limits.default.maxInput < bs.size →
    parseBytesNativeTape Limits.default bs = .error .inputTooLong ∧
    parseBytes Limits.default bs = .error .inputTooLong)

/-- The public target: the agreement statement at every input. Stated, not
proved. Its truth is not claimed. The target is not executable in Lean because
`nativeTapeRun` is an `opaque` `@[extern]` constant. -/
def publicTarget : Prop := ∀ (bs : ByteArray), publicTargetAt bs

/-- The declared assumptions the target is conditional on. -/
def publicTargetAssumptions : List ExternalAssumption :=
  [.theoremReferenceSplit, .zigCompilerFidelity, .abiObjectLayout,
   .nativeDecisionAgreement, .adapterRefusalReplay, .stagingPaddedWindow,
   .externContracts, .noFallback]

/-- Every target assumption is one of the pin's declared external assumptions. -/
theorem publicTargetAssumptions_subset :
    publicTargetAssumptions.all (fun a => decide (a ∈ externalAssumptions)) = true := by
  decide

/-- The target's explicit status. -/
def publicTargetStatus : String :=
  "stated; not proved; conditional on publicTargetAssumptions"

theorem publicTargetStatus_eq :
    publicTargetStatus = "stated; not proved; conditional on publicTargetAssumptions" :=
  rfl

/-! ## Reference-side controls -/

/-- Whether the reference parser accepts `bs`. -/
def refAccepts (bs : ByteArray) : Bool :=
  match parseBytes Limits.default bs with
  | .ok _ => true
  | .error _ => false

/-- An accepting input. -/
def sampleAccept : ByteArray := "true".toUTF8

/-- A refusing input: `tru` is the bad literal `true`. -/
def sampleRefuse : ByteArray := "tru".toUTF8

/-! ## The obligation map -/

/-- Every public-theorem obligation. -/
inductive PublicObligation where
  | stagingEarlyExits
  | adapterInputMemory
  | adapterOutputMemory
  | walkEmpty
  | walkNopol
  | walkPol
  | successOutput
  | refusalDiagnostics
  | stockCompiler
  | abiLayout
  | linkedHelpers
  | binaryIdentity
  | noFallback
deriving Repr, DecidableEq

/-- The E2/E3 file that owns an open obligation. -/
inductive ObligationOwner where
  | e2Staging
  | e2Walk
  | e3Output
  | e3Delivery
deriving Repr, DecidableEq

/-- The owning file path. -/
def ObligationOwner.file : ObligationOwner → String
  | .e2Staging => "Zjson/ReleaseFast/Public/Staging.lean"
  | .e2Walk => "Zjson/ReleaseFast/Public/Walk.lean"
  | .e3Output => "Zjson/ReleaseFast/Public/Output.lean"
  | .e3Delivery => "Zjson/ReleaseFast/Public/Delivery.lean"

/-- An obligation's status. `dischargedElsewhere` is available for a row whose
supporting model fact is already landed; no E1 row uses it. -/
inductive ObligationStatus where
  | open
  | dischargedElsewhere (anchor : String)
  | assumed (source : String)
deriving Repr, DecidableEq

/-- One obligation-map row: the obligation, its owner, the contract/Lean anchor
it consumes, and its status. -/
structure ObligationRow where
  id : PublicObligation
  owner : ObligationOwner
  consumes : String
  status : ObligationStatus
deriving Repr, DecidableEq

/-- The 13 public-theorem obligations and their anchors and owners. -/
def obligationRows : List ObligationRow :=
  [ { id := .stagingEarlyExits, owner := .e2Staging
      consumes := "Zjson.ReleaseFast.Boundary.earlyRefusal, Zjson.ReleaseFast.Staging.StageRun"
      status := .open }
  , { id := .adapterInputMemory, owner := .e2Staging
      consumes := "Zjson.ReleaseFast.Staging.AdapterPre.bytesWf, LeanLLVM.JSON.NativeTape.input"
      status := .open }
  , { id := .adapterOutputMemory, owner := .e3Output
      consumes := "LeanLLVM.JSON.NativeTape.buffer, LeanLLVM.JSON.recordOffset"
      status := .open }
  , { id := .walkEmpty, owner := .e2Walk
      consumes := "Zjson.ReleaseFast.Public.emptyGuard, Zjson.ReleaseFast.Staging.stagedCfgEmpty, Zjson.ReleaseFast.Pin.dispatchArm_false_zero, Zjson.ReleaseFast.Staging.staged_dispatch_empty"
      status := .open }
  , { id := .walkNopol, owner := .e2Walk
      consumes := "Zjson.ReleaseFast.Public.nopolGuard, Zjson.ReleaseFast.Public.nopolPolicyArgument, Zjson.ReleaseFast.Staging.stagedCfgNopol, Zjson.ReleaseFast.Pin.dispatchArm_false_pos, Zjson.ReleaseFast.Staging.staged_dispatch_nopol"
      status := .open }
  , { id := .walkPol, owner := .e2Walk
      consumes := "Zjson.ReleaseFast.Public.polGuard, Zjson.ReleaseFast.Public.polPolicyArgument, Zjson.ReleaseFast.Staging.stagedCfgPol, Zjson.ReleaseFast.Pin.dispatchArm_true, Zjson.ReleaseFast.Staging.staged_dispatch_pol"
      status := .open }
  , { id := .successOutput, owner := .e3Output
      consumes := "Zjson.ReleaseFast.Boundary.PublicSuccess"
      status := .open }
  , { id := .refusalDiagnostics, owner := .e3Output
      consumes := "Zjson.ReleaseFast.Boundary.publicExactRejection, Zjson.ReleaseFast.Boundary.AdapterReplay"
      status := .open }
  , { id := .stockCompiler, owner := .e3Delivery
      consumes := "Zjson.ReleaseFast.Pin.ExternalAssumption.zigCompilerFidelity"
      status := .assumed "RELEASE.md; R7 measured objects" }
  , { id := .abiLayout, owner := .e3Delivery
      consumes := "Zjson.ReleaseFast.Pin.ExternalAssumption.abiObjectLayout"
      status := .assumed "tape_abi.c header; ParseNative.decodeNativeOut" }
  , { id := .linkedHelpers, owner := .e3Delivery
      consumes := "Zjson.Externs.externDecls"
      status := .assumed "Externs bodyStatus = trusted; externs check" }
  , { id := .binaryIdentity, owner := .e3Delivery
      consumes := "Zjson.ReleaseFast.Release.measuredFast"
      status := .assumed "R7 recorded observations; no model relation" }
  , { id := .noFallback, owner := .e3Delivery
      consumes := "Zjson.ReleaseFast.Pin.scoredCallTrace_noFallback"
      status := .assumed "compile-time TAPE_ABI_ZIG; R1 .noFallback" } ]

/-- Every obligation has a row. -/
theorem obligationMap_complete (o : PublicObligation) :
    o ∈ obligationRows.map (fun r => r.id) := by
  cases o <;> decide

/-- The rows are one per obligation. -/
theorem obligationMap_ids_distinct :
    (obligationRows.map (fun r => r.id)).eraseDups.length =
      obligationRows.length := by
  decide

-- Every row names a nonempty anchor.
set_option maxRecDepth 1000000 in
theorem obligationMap_anchors_nonempty :
    obligationRows.all (fun r => decide (r.consumes ≠ "")) = true := by
  decide

/-- Every open row is owned by one of the four E2/E3 files. -/
theorem obligationMap_open_owners :
    obligationRows.all (fun r =>
      match r.status with
      | .open =>
          decide (r.owner = .e2Staging) || decide (r.owner = .e2Walk) ||
            decide (r.owner = .e3Output) || decide (r.owner = .e3Delivery)
      | _ => true) = true := by
  decide

/-- Eight obligations are open. -/
theorem obligationMap_open_count :
    (obligationRows.filter (fun r =>
      match r.status with
      | .open => true
      | _ => false)).length = 8 := by
  decide

/-- Five obligations are assumed. -/
theorem obligationMap_assumed_count :
    (obligationRows.filter (fun r =>
      match r.status with
      | .assumed _ => true
      | _ => false)).length = 5 := by
  decide

/-- The owner of each row, in row order. -/
theorem obligationMap_owners_eq :
    obligationRows.map (fun r => r.owner) =
      [.e2Staging, .e2Staging, .e3Output, .e2Walk, .e2Walk, .e2Walk,
       .e3Output, .e3Output, .e3Delivery, .e3Delivery, .e3Delivery,
       .e3Delivery, .e3Delivery] := by
  rfl

/-- The four owner files, in owner order. -/
theorem obligationMap_owner_files_eq :
    [ObligationOwner.e2Staging, .e2Walk, .e3Output, .e3Delivery].map
        ObligationOwner.file =
      ["Zjson/ReleaseFast/Public/Staging.lean",
       "Zjson/ReleaseFast/Public/Walk.lean",
       "Zjson/ReleaseFast/Public/Output.lean",
       "Zjson/ReleaseFast/Public/Delivery.lean"] := by
  rfl

end Zjson.ReleaseFast.Public
