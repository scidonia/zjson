/-
# Core contracts between the L2 proof slices

The value-recursion proofs, the leaf proofs, the reference bridge and the entry
laws are developed as separate modules.  This file fixes the `Prop` names they
exchange, so each slice can compile against hypotheses before the slices that
produce them land.  The assembly module instantiates every hypothesis with a
proved theorem; nothing here is an axiom.
-/
import Zjson.ParserProof.ModelFused.Statements
import Zjson.JsonCodec.Decode

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- Acceptance is a valid document of bounded depth. -/
def FusedSound : Prop :=
  ∀ (bs : Bytes) (v : Value),
    fusedParse bs = .ok v → ValidDocument bs v ∧ Value.depth v ≤ maxDepth

/-- Every strict text of bounded depth is accepted. -/
def FusedComplete : Prop :=
  ∀ (bs : Bytes) (v : Value),
    StrictText bs v → Value.depth v ≤ maxDepth → fusedParse bs = .ok v

/-- The reference codec is the valid-document relation. -/
def DecodeIff : Prop :=
  ∀ (bs : Bytes) (v : Value),
    Zjson.JsonCodec.decode bs = some v ↔ ValidDocument bs v

/-- A valid document fits the reference limits its own length supplies. -/
def ReferenceBounds : Prop :=
  ∀ (bs : Bytes) (v : Value),
    ValidDocument bs v → Value.depth v ≤ bs.length ∧ Value.tokenCount v ≤ bs.length

/-- A strict text either parses, or the depth limit refuses it: the parser never
reports a syntax refusal for text. -/
def FusedText : Prop :=
  ∀ (bs : Bytes) (v : Value),
    StrictText bs v → fusedParse bs = .ok v ∨ ∃ o : Nat, fusedParse bs = .depthExceeded o

/-- The whole-document UTF-8 recheck is the `Utf8Chars` relation. -/
def StrictUtf8Iff : Prop :=
  ∀ (bs : Bytes), strictUtf8 bs = true ↔ Utf8Chars bs

/-- The exact-form pre-scan only returns values the single pass accepts. -/
def ExactSound : Prop :=
  ∀ (bs : Bytes) (v : Value), exactForm bs = some v → fusedParse bs = .ok v

/-- The tiny builder only returns values the single pass accepts. -/
def TinySound : Prop :=
  ∀ (bs : Bytes) (v : Value), tinyAccept bs = some v → fusedParse bs = .ok v

end Zjson.ParserProof.ModelFused
