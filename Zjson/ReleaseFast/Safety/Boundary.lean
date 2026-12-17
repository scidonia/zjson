/-
# ReleaseFast safety: the ABI and extern boundary register

Five named source-to-native obstacles are recorded and tied to R1's
`externalAssumptions`: the trust of the five `llzig_*` extern bodies, the C
memory/ABI fidelity, the stock-Zig transcription, the compile-time
`TAPE_ABI_ENTRY` selection with no runtime fallback, and the writer contract.
The record is a register of assumptions: it proves no compiled
source-to-native correspondence, no extern-body truth, and no stock-Zig
transcription. Its writer field is the inhabited `PushRecPre` witness already
available in the writer development.

Anchors: `Zjson/ReleaseFast/Pin/Entry.lean:529,561` (`ExternalAssumption`,
`externalAssumptions`), `Zjson/ParserProof/Consume/Assumptions.lean:44-95`
(the trust, ABI, pin, and coverage records),
`Zjson/Writer/PushRecProof.lean:1324` (`pushRecPre_witness`).
-/
import Zjson.ReleaseFast.Pin.Entry
import Zjson.ParserProof.Consume.Assumptions
import Zjson.JsonSurface.Writer.Fixture
import Zjson.Writer.PushRecProof
import Zjson.Writer.Callers.Contract

set_option autoImplicit false

namespace Zjson.ReleaseFast.Safety

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.ParserProof.Consume
open Zjson.Writer
open Zjson.Writer.Callers
open Zjson.JsonSurface.Writer
open Zjson.JsonSurface.DenoteExt (EEnv EConfig ESteps)
open Zjson.ReleaseFast.Pin

/-- The five source-to-native obstacles the ReleaseFast claim does not cross. -/
inductive BoundaryItem where
  | externBodyTrust
  | cMemoryAbiFidelity
  | stockZigTranscription
  | noFallback
  | writerContract
deriving Repr, DecidableEq

/-- The readable statement of each boundary item. -/
def BoundaryItem.statement : BoundaryItem → String
  | .externBodyTrust =>
      "the five llzig_* extern bodies are trusted and satisfy their recorded contracts"
  | .cMemoryAbiFidelity =>
      "the model's extents, bytes and scalar values agree with the compiled pinned C state, and the calling convention is as recorded"
  | .stockZigTranscription =>
      "the inventory's walk transcription is the pinned stock Zig source (sha256 pinned, not a kernel term)"
  | .noFallback =>
      "TAPE_ABI_ENTRY is a compile-time selection with no runtime fallback"
  | .writerContract =>
      "the writer body satisfies PushRecPre -> PushRecPost and is consumed at the staged capacity"

/-- The R1 external assumption each boundary item refines. -/
def BoundaryItem.r1Assumption : BoundaryItem → ExternalAssumption
  | .externBodyTrust => .externContracts
  | .cMemoryAbiFidelity => .abiObjectLayout
  | .stockZigTranscription => .zigCompilerFidelity
  | .noFallback => .noFallback
  | .writerContract => .abiObjectLayout

/-- The complete list of boundary items. -/
def boundaryItems : List BoundaryItem :=
  [.externBodyTrust, .cMemoryAbiFidelity, .stockZigTranscription,
   .noFallback, .writerContract]

/-- The boundary record: the trust labels, the C ABI, the pins, the call-site
coverage, an inhabited writer precondition, R1's named assumptions, the named
statements, and the completeness of the item list. It claims no compiled
correspondence. -/
structure BoundaryRecord : Prop where
  externBodies : TrustedExterns
  abi : CForeignABI
  pins : ExternPins
  callSites : CallSiteCoverage
  writerPre : ∃ (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
      (tag start stop k capacity : Nat) (ws : List Nat),
      PushRecPre env h rec cnt tag start stop k capacity ws
  r1Named : externalAssumptions.all (fun a => decide (a.statement ≠ "")) = true
  itemsNamed : boundaryItems.all (fun b => decide (b.statement ≠ "")) = true
  itemsComplete : ∀ b : BoundaryItem, b ∈ boundaryItems

set_option maxRecDepth 1000000 in
theorem boundaryItem_explicit (b : BoundaryItem) :
    b ∈ boundaryItems ∧ b.statement ≠ "" := by
  cases b <;> decide

theorem boundaryItems_statements :
    boundaryItems.map (fun b => b.statement) =
      [ "the five llzig_* extern bodies are trusted and satisfy their recorded contracts"
      , "the model's extents, bytes and scalar values agree with the compiled pinned C state, and the calling convention is as recorded"
      , "the inventory's walk transcription is the pinned stock Zig source (sha256 pinned, not a kernel term)"
      , "TAPE_ABI_ENTRY is a compile-time selection with no runtime fallback"
      , "the writer body satisfies PushRecPre -> PushRecPost and is consumed at the staged capacity" ] := by
  rfl

theorem boundaryItem_r1 (b : BoundaryItem) :
    b.r1Assumption ∈ externalAssumptions := by
  cases b <;> decide

set_option maxRecDepth 1000000 in
theorem boundaryRecord : BoundaryRecord := by
  refine
    { externBodies := trustedExterns
      abi := cForeignABI
      pins := externPins
      callSites := callSiteCoverage
      writerPre := ⟨writerLocals, writerHeap, writerRecDesc, writerCountDesc,
        2, 10, 11, 1, 4, [0], pushRecPre_witness⟩
      r1Named := externalAssumptions_named
      itemsNamed := by decide
      itemsComplete := by
        intro b
        cases b <;> decide }

end Zjson.ReleaseFast.Safety
