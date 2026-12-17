/-
# Tape soundness: acceptance encodes one value, invalidity encodes none

The covered model run (`CoveredPre` plus `BodyOracle`) agrees with the pinned
reference parser on token identity (`accept_tape`) and on the invalid outcome's
class (`reject_class`).  This module states what the emitted packed tape means
under the reference tape semantics.

* `TapeEncodes` — a packed word list encodes `v` over `bs` when some token list
  with exactly that packed image decodes to `v` and its spans are well formed
  against `bs`.
* `walk_ok_tape_encodes` — an accepted run's emitted tape encodes exactly one
  well-formed JSON value over the accepted span; `decodeTape`'s exact token and
  input consumption is "no trailing garbage".
* `walk_invalid_tape_undecodable` — under `.invalid`, no token list decodes over
  that span at all.
* `walk_invalid_tape_no_encoding` — the run-facing corollary: the emitted tape
  encodes no value.

The rejection statements cover `.invalid` only.  `.limit` is a resource outcome
and carries no validity claim, so no tape statement is made for it.  The
rejection result is class-level: no error reason or offset is claimed, and
non-ASCII string bodies outside `BodyOracle` remain outside the statement.

Witnesses: `true` for acceptance and `"a\q"` for rejection.
-/
import Zjson.ParserProof.ReferenceFull.Agreement
import Zjson.ParserProof.Agreement.Defs
import LeanLLVM.JSON.Tape
import LeanLLVM.JSON.TapeCorrect
import LeanLLVM.JSON.Correct

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.Soundness

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.ReferenceFull

/-! ## The encoding relation -/

/-- A packed word list encodes `v` over `bs` when some token list with exactly
that packed image decodes, under the reference tape semantics, to `v`, and its
spans are well formed against `bs`. -/
def TapeEncodes (bs : Bytes) (words : List Nat) (v : JSON.Value) : Prop :=
  ∃ tokens : List Token,
    words = Agreement.packedTokens tokens ∧
    decodeTape ⟨bs, tokens⟩ = some v ∧
    spansWellFormed ⟨bs, tokens⟩ = true

/-! ## Acceptance -/

/-- An accepted run's emitted tape encodes a well-formed JSON value over the
accepted span.  `walkContract.pre` fixes the initial tape to empty, so the
emitted tape is exactly the packed image of the reference tokens. -/
theorem walk_ok_tape_encodes {i : EntryInput} {s : PhaseState}
    (h : ReferenceFull.CoveredPre i s) (hbody : ReferenceFull.BodyOracle i s)
    (hok : (walkFull i s).res = .ok) :
    ∃ v : JSON.Value,
      TapeEncodes (Agreement.docBytes s i.base.n) (walkFull i s).state.tape v ∧
      ValidDocument (Agreement.docBytes s i.base.n) v := by
  obtain ⟨tape, hparse, htape, -, -, -, -⟩ :=
    ReferenceFull.accept_tape h hbody hok
  obtain ⟨v, hdec, hin, hvalid⟩ :=
    decodeTape_correct Limits.default (Agreement.docBytes s i.base.n) tape hparse
  obtain ⟨hspans, -⟩ := tape_valid tape v hdec
  obtain ⟨tin, toks⟩ := tape
  dsimp only at hin hdec hspans htape
  subst tin
  refine ⟨v, ?_, hvalid⟩
  refine ⟨toks, ?_, hdec, hspans⟩
  rw [htape, h.1.2.1, List.nil_append]

/-! ## Rejection -/

/-- Under the `.invalid` outcome no token list decodes over the accepted span:
the reference parser's invalidity class rules out every well-formed value, and
`tape_valid` would turn any decodable tape into one. -/
theorem walk_invalid_tape_undecodable {i : EntryInput} {s : PhaseState}
    (h : ReferenceFull.CoveredPre i s) (hbody : ReferenceFull.BodyOracle i s)
    (hinv : (walkFull i s).res = .invalid) :
    ∀ tokens : List Token,
      decodeTape ⟨Agreement.docBytes s i.base.n, tokens⟩ = none := by
  obtain ⟨e, hparse⟩ := (ReferenceFull.reject_class h hbody).1 hinv
  have hnov : ¬ ∃ v : JSON.Value, ValidDocument (Agreement.docBytes s i.base.n) v :=
    (parseRef_sound Limits.default (Agreement.docBytes s i.base.n)).2 e hparse
  intro tokens
  cases hd : decodeTape ⟨Agreement.docBytes s i.base.n, tokens⟩ with
  | none => rfl
  | some v =>
      exact absurd
        ⟨v, (tape_valid ⟨Agreement.docBytes s i.base.n, tokens⟩ v hd).2⟩ hnov

/-- The run-facing rejection corollary: the emitted tape encodes no value. -/
theorem walk_invalid_tape_no_encoding {i : EntryInput} {s : PhaseState}
    (h : ReferenceFull.CoveredPre i s) (hbody : ReferenceFull.BodyOracle i s)
    (hinv : (walkFull i s).res = .invalid) :
    ¬ ∃ v : JSON.Value,
        TapeEncodes (Agreement.docBytes s i.base.n) (walkFull i s).state.tape v := by
  rintro ⟨v, tokens, -, hdec, -⟩
  have hnone := walk_invalid_tape_undecodable h hbody hinv tokens
  rw [hdec] at hnone
  cases hnone

/-! ## Witnesses -/

theorem wTrue_decode :
    decodeTape ⟨Agreement.docBytes wTrueState wTrueInput.base.n,
      [.bool true ⟨0, 4⟩]⟩ = some (.bool true) := by
  with_unfolding_all rfl

theorem wTrue_encodes :
    TapeEncodes (Agreement.docBytes wTrueState wTrueInput.base.n)
      (walkFull wTrueInput wTrueState).state.tape (.bool true) := by
  refine ⟨[.bool true ⟨0, 4⟩], ?_, wTrue_decode, ?_⟩
  · rw [ReferenceFull.wTrue_tape]
    rfl
  · with_unfolding_all decide

theorem wEsc_undecodable :
    ∀ tokens : List Token,
      decodeTape ⟨Agreement.docBytes wEscState wEscInput.base.n, tokens⟩ = none :=
  walk_invalid_tape_undecodable wEsc_pre wEsc_body wEsc_model.1

theorem wEsc_empty_undecodable :
    decodeTape ⟨Agreement.docBytes wEscState wEscInput.base.n, []⟩ = none :=
  wEsc_undecodable []

end Zjson.ParserProof.Soundness

/-! ## Axiom census -/

#print axioms Zjson.ParserProof.Soundness.TapeEncodes
#print axioms Zjson.ParserProof.Soundness.walk_ok_tape_encodes
#print axioms Zjson.ParserProof.Soundness.walk_invalid_tape_undecodable
#print axioms Zjson.ParserProof.Soundness.walk_invalid_tape_no_encoding
#print axioms Zjson.ParserProof.Soundness.wTrue_decode
#print axioms Zjson.ParserProof.Soundness.wTrue_encodes
#print axioms Zjson.ParserProof.Soundness.wEsc_undecodable
#print axioms Zjson.ParserProof.Soundness.wEsc_empty_undecodable
