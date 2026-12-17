/-
# Non-vacuity witnesses for the boundary

A staged accepting witness for `publicBoundary`, an exact-rejection witness on
the closed control-character body, and an `AdapterReplay` witness on the
bad-UTF-8 document.
-/
import Zjson.ReleaseFast.Boundary.Entry
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ParserProof.Diagnostics.Exact

set_option autoImplicit false

namespace Zjson.ReleaseFast.Boundary

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Diagnostics
open Zjson.ParserProof.Stage1
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin

private theorem stTrue_getD_ne_quote (j : Nat) : stTrue.doc.getD j 0 ≠ 0x22 := by
  simpa [stTrue, trueData] using
    getD_ne_quote_of_all (doc := trueData) (by decide) j

/-- `true` is body-safe: no read body can carry the opening quote, so the span,
UTF-8, and noncharacter premises are vacuous. -/
theorem stTrue_safe : StagedBodySafe stTrue := by
  refine ⟨⟨?spanOk⟩, ?utf8, ?noncharacter⟩
  · intro k _hk _hcarry hquote
    exact absurd hquote (stTrue_getD_ne_quote _)
  · intro k _hk _hcarry hquote
    exact absurd hquote (stTrue_getD_ne_quote _)
  · intro k _hk _hcarry hquote
    exact absurd hquote (stTrue_getD_ne_quote _)

theorem publicBoundary_witness : PublicBoundary aTrue stTrue :=
  publicBoundary aTrue_pre stTrue_run stTrue_safe

theorem publicBoundary_witness_accepts : (stagedWalk stTrue).res = .ok :=
  publicBoundary_witness.accepts.mpr stTrue_ref

theorem publicBoundary_witness_success : ∃ tape, PublicSuccess stTrue tape := by
  obtain ⟨tape, href⟩ := stTrue_ref
  exact ⟨tape, publicBoundary_witness.success tape href⟩

/-- The closed control-character body as a staged state mirroring the
exact-domain state `exactState docBodyCtl` with input `exactInput docBodyCtl 3`:
the document as its own view, the producer entry array, and the reference
defaults. -/
def stBodyCtl : Staged :=
  { n := 3, doc := docBodyCtl, win := docBodyCtl, ep := entryArray docBodyCtl 3,
    xp := [], nxp := 0, asciiOk := true, noncharHi := false, anyHi := false,
    capacity := Limits.default.maxTokens, depthLimit := Limits.default.maxDepth }

theorem stBodyCtl_tokenAligned :
    TokenAligned (stagedEntryInput cfgCovered stBodyCtl) (stagedState stBodyCtl) := by
  simpa [stBodyCtl, stagedEntryInput, stagedBase, stagedState, exactInput, exactState]
    using bodyCtl_tokenAligned

theorem publicExactRejection_witness :
    ∃ reason off,
      (walkFull (stagedEntryInput cfgCovered stBodyCtl) (stagedState stBodyCtl)).state.error =
        some ⟨.invalid, reason, off⟩ ∧
      ∃ e, parseBytes Limits.default (docBytes (stagedState stBodyCtl) stBodyCtl.n) =
        .error (.invalid e) ∧
      pinErrorFull stBodyCtl.doc stBodyCtl.n (.invalid e) =
        some ⟨.invalid, reason, off⟩ := by
  have hinv :
      (walkFull (stagedEntryInput cfgCovered stBodyCtl) (stagedState stBodyCtl)).res =
        .invalid := by
    simpa [stBodyCtl, stagedEntryInput, stagedBase, stagedState, exactInput, exactState]
      using bodyCtl_model.1
  exact publicExactRejection cfgCovered stBodyCtl_tokenAligned hinv

theorem publicExactRejection_witness_values :
    (walkFull (stagedEntryInput cfgCovered stBodyCtl) (stagedState stBodyCtl)).state.error =
      some ⟨.invalid, .controlCharacter, 1⟩ := by
  simpa [stBodyCtl, stagedEntryInput, stagedBase, stagedState, exactInput, exactState]
    using bodyCtl_model.2

/-- The bad-UTF-8 staging refusal has a reference invalid refusal, and the
pinned public error map exposes it through `pinErrorFull`'s wildcard row as
`unexpectedByte 0`: the replay premise is instantiated with
`expose := pinErrorFull aBadUtf8.data aBadUtf8.n`. -/
theorem adapterReplay_badUtf8 :
    AdapterReplay aBadUtf8 (pinErrorFull aBadUtf8.data aBadUtf8.n) := by
  intro off hrun
  cases hrun
  exact ⟨.badUTF8 1, by
    simpa [aBadUtf8, badUtf8Data, AdapterInput.n] using badUtf8_refuses,
    .unexpectedByte, 0, by rfl⟩

end Zjson.ReleaseFast.Boundary
