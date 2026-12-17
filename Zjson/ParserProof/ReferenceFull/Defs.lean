/-
# Full-domain agreement vocabulary

This module fixes the vocabulary used by the agreement theorems in
`Agreement.lean`: the covered precondition, the per-span body relation, and the
token-alignment relation. The fuel bound is `ModelFull.machineFuel`; this
module defines no local bound.

The covered precondition is the full entry domain: the producer model
(`Stage1.Spec`), the caller bounds the reference enforces
(`Limits.default.maxDepth`, `maxInput`, `maxTokens`), the
unpadded/non-validating/non-empty policy configuration, and the `UInt8.ofNat`
losslessness bound (every covered byte below `256`, not ASCII). `CoveredPre`
therefore implies `n ≤ doc.length` (through `walkContract.pre`'s `PhasePre`)
and `ep.length = n + 8` (through `Stage1.Spec` and `entryArray_length`). ASCII
is not a conjunct. `BodyVerdictAt` is the per-span body relation retained here;
the module states no global span-bound body contract.
Non-ASCII string bodies are outside `StringBody.SpanOk` and are not covered.
The body oracle is the named conditional; no full UTF-8 agreement is claimed.

`TokenAligned` is the exact-diagnostics domain. Besides the covered entry
domain and the no-scalar-overrun condition, it requires every string-opening
entry the walk reads to carry a closed ASCII body with well-formed escapes
(`BodySpansExact`), which is what the exact body rows need. Without that
conjunct an unterminated quote followed by a control byte has an exact
reference row while the model reports `unexpectedEnd`, so it is not a
token-local property. The two displaced `\u` rows, the truncated `"\u"` row,
raw non-ASCII bodies, and the unterminated documents stay outside the domain
and are named divergences. The 129-open document is in `CoveredPre`; the old
fuel's insufficiency is recorded in `Fuel.lean`, and `TokenAligned` makes no
fuel claim.
-/
import Zjson.ParserProof.ModelFull.Containers
import Zjson.ParserProof.Stage1.StageContract
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.StringBody.Verdict
import LeanLLVM.JSON.Parse

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1

/-! ## Logical views -/

/-- The reference view of the first `n` document bytes. -/
def docView (doc : List Nat) (n : Nat) : Bytes := bytesOf (doc.take n)

/-- Deferred body-domain vocabulary; not used by any active theorem. -/
def docAscii (doc : List Nat) (n : Nat) : Prop := ∀ j, j < n → doc.getD j 0 < 128

/-- Every string-opening entry the walk reads carries a closed ASCII span whose
escapes are well formed. This is the body part of the exact-diagnostics domain:
it excludes unterminated bodies and raw non-ASCII bodies, whose reference rows
are not token-local. -/
def BodySpansExact (i : EntryInput) (s : PhaseState) : Prop :=
  ∀ k, k < i.base.ep.length →
    ModelFull.epAt i.base k < i.base.n →
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
    s.doc.getD (ModelFull.epAt i.base k) 0 = 0x22 →
    StringBody.SpanOk s.doc i.base.n (ModelFull.epAt i.base k)
        (ModelFull.epAt i.base (k + 1)) ∧
      StringBody.WellFormedEscapes s.doc (ModelFull.epAt i.base k)
        (ModelFull.epAt i.base (k + 1))

/-! ## Scalar token ends and the no-overrun condition -/

/-- The number-run end: the start plus the maximal number-constituent run. -/
def numRunStop (doc : List Nat) (n p : Nat) : Nat :=
  p + (numRunFrom (docView doc n) p).length

/-- The scalar token's syntactic end at a scalar start: the literal length for
`t`/`f`/`n`, otherwise the number-run end. -/
def tokenEnd (doc : List Nat) (n p : Nat) : Nat :=
  let c := doc.getD p 0
  if c = 0x74 then p + 4 else if c = 0x66 then p + 5 else if c = 0x6E then p + 4
  else numRunStop doc n p

/-- No scalar value's next entry lies beyond its syntactic token end: the
stage-1 successor of a scalar entry is exactly the whitespace skip from that
end. This is what turns a scalar overrun into a trailing-data reject instead of
a `badNumber`/`badLiteral`.

The entry index is bounded by the staged array's length. Without that bound the
quantifier reads the default `0` past the array, and a scalar at position `0`
makes the condition false (`[0x31, 0x20, 0x32]` refutes the unbounded form at
`k = 100`). -/
def NoScalarOverrun (doc : List Nat) (n : Nat) : Prop :=
  ∀ p k c, p < n → (entryArray doc n).getD k 0 = p →
    k < (entryArray doc n).length →
    docScalar (docU8 doc n) p = true → doc.getD p 0 = c →
    (c = 0x74 ∨ c = 0x66 ∨ c = 0x6E ∨ c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) →
    (entryArray doc n).getD (k + 1) 0 =
      skipFrom (bytesOf (doc.take n)) (tokenEnd doc n p)

/-- Dropping the entry-index bound makes the condition false: at `k = 100` the
quantifier reads the array's default `0` for the scalar at `p = 0`, while the
successor entry is `1`. -/
example :
    ¬ (∀ p k c : Nat, p < 3 → (entryArray [0x31, 0x20, 0x32] 3).getD k 0 = p →
      docScalar (docU8 [0x31, 0x20, 0x32] 3) p = true →
      [0x31, 0x20, 0x32].getD p 0 = c →
      (c = 0x74 ∨ c = 0x66 ∨ c = 0x6E ∨ c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) →
      (entryArray [0x31, 0x20, 0x32] 3).getD (k + 1) 0 =
        skipFrom (bytesOf ([0x31, 0x20, 0x32].take 3))
          (tokenEnd [0x31, 0x20, 0x32] 3 p)) := by
  intro h
  have h100 := h 0 100 0x31 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert h100
  decide +kernel

/-! ## The covered precondition -/

/-- The full entry domain: the root precondition, the policy configuration, the
producer entry array, the reference's depth/length/token bounds, and the
`UInt8.ofNat` losslessness bound (bytes below `256`; not ASCII). -/
def CoveredPre (i : EntryInput) (s : PhaseState) : Prop :=
  walkContract.pre i s ∧
  i.cfg.paddedBase = false ∧
  i.cfg.validateOnly = false ∧
  i.cfg.«empty» = false ∧
  i.cfg.policy = true ∧
  Stage1.Spec s.doc i.base.n i.base.ep ∧
  i.base.depthLimit = Limits.default.maxDepth ∧
  i.base.n ≤ Limits.default.maxInput ∧
  Limits.default.maxTokens ≤ s.capacity ∧
  (∀ j, j < i.base.n → s.doc.getD j 0 < 256)

theorem coveredPre_docLen {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    i.base.n ≤ s.doc.length :=
  h.1.1.docLen

theorem coveredPre_epLen {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    i.base.ep.length = i.base.n + 8 := by
  rw [h.2.2.2.2.2.1, entryArray_length]

/-- A below-length lookup in a dropped list is the source list's lookup. -/
theorem getD_drop {q : List Nat} {j : Nat} (t : Nat) :
    (q.drop j).getD t 0 = q.getD (j + t) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A below-length lookup in a taken list is the source list's lookup. -/
theorem getD_take {q : List Nat} {r : Nat} (t : Nat) (ht : t < r) :
    (q.take r).getD t 0 = q.getD t 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ht]

/-! ## The exact-row class and the public error map -/

/-- The token-local rejection rows. Structural (close/EOF), the
`expectedComma` row, BOM, offset-divergent `badNumber`, limit, and the displaced
body rows (`badEscape`, `unpairedSurrogate`, `unterminatedString`) are outside
this class. The exact-diagnostics sub-domain additionally assumes
`StringBody.WellFormedEscapes` for the body rows. -/
def ExactRowClass : ParseError → Prop
  | .invalid (.badLiteral _ _) => True
  | .invalid (.unexpectedByte _ _) => True
  | .invalid (.unterminatedString _) => False
  | .invalid (.trailingData _) => True
  | .invalid (.expectedColon _) => True
  | .invalid (.badEscape _) => False
  | .invalid (.controlCharacter _) => True
  | .invalid (.noncharacter _) => True
  | .invalid (.unpairedSurrogate _) => False
  | _ => False

/-- The `badNumber` displacement index: the model adds the grammar index to the
start, the reference reports the start. This is the displaced row, not an
exact row. -/
def numErrIndex (doc : List Nat) (n p : Nat) : Nat :=
  let q := numRunStop doc n p - p
  (numGrammarRef (NumInput.mk false ((doc.drop p).take q) q)).2.getD 0

/-- The exact-row public-error map. The rows the exact theorem uses are the
token-local ones; `unexpectedEnd`, `badNumber`, close rows, BOM, and limits are
mapped total here but are outside `ExactRowClass`, so the exact theorem never
claims them. -/
def pinErrorFull (doc : List Nat) (n : Nat) : ParseError → Option LoadsError
  | .invalid (.badLiteral p lit) =>
      some ⟨.invalid, .badLiteral, firstDiff doc n p (lit.toList.map UInt8.toNat)⟩
  | .invalid (.unexpectedByte p _) => some ⟨.invalid, .unexpectedByte, p⟩
  | .invalid (.unexpectedEnd p) => some ⟨.invalid, .unexpectedByte, p⟩
  | .invalid (.unterminatedString p) => some ⟨.invalid, .unexpectedEnd, p⟩
  | .invalid (.trailingData p) => some ⟨.invalid, .trailingData, p⟩
  | .invalid (.expectedColon p) => some ⟨.invalid, .expectedColon, p⟩
  | .invalid (.badEscape p) => some ⟨.invalid, .badEscape, p⟩
  | .invalid (.controlCharacter p) => some ⟨.invalid, .controlCharacter, p⟩
  | .invalid (.noncharacter p) => some ⟨.invalid, .noncharacter, p⟩
  | .invalid (.unpairedSurrogate p) => some ⟨.invalid, .unpairedSurrogate, p⟩
  | .invalid (.badNumber p) => some ⟨.invalid, .badNumber, p + numErrIndex doc n p⟩
  | .invalid _ => some ⟨.invalid, .unexpectedByte, 0⟩
  | .inputTooLong => some ⟨.limit, .unexpectedEnd, 0⟩
  | .depthExceeded => some ⟨.limit, .depthExceeded, 0⟩
  | .outOfCapacity => some ⟨.limit, .sinkAbort, 0⟩

/-- The diagnostic obligation the strengthened simulation relations carry: under
the exact body domain and on an exact reference row, the public map of the
reference error is the model's recorded error. Rows outside `ExactRowClass` are
vacuous. -/
def DiagOK (i : EntryInput) (s : PhaseState) (m : Option LoadsError) (e : ParseError) : Prop :=
  BodySpansExact i s → ExactRowClass e → pinErrorFull s.doc i.base.n e = m

/-! ## The named body hypothesis -/

/-- The body relation for a closed or unterminated span: on a valid body the reference
scan stops one past the closing quote; on a body the model rejects, the
reference scan is an error. The exact offset pairs belong to the deferred body
contract; this is the verdict-level relation. -/
def BodyVerdictAt (doc : List Nat) (n quote close : Nat) : Prop :=
  if close < n then
    match scanCharsEnd (docView doc n) (quote + 1) 0 with
    | .ok (_, stop) => bodyVerdict doc quote close = none ∧ stop.val = close + 1
    | .error _ => ∃ reason off, bodyVerdict doc quote close = some (reason, off)
  else
    ∃ e, scanCharsEnd (docView doc n) (quote + 1) 0 = .error e

/-! ## `BodyVerdictAt` witnesses -/

/-- `"abc"`: the reference stops one past the close (`5`) and the model body is
valid. -/
theorem bodyVerdictAt_valid_abc :
    BodyVerdictAt [0x22, 0x61, 0x62, 0x63, 0x22] 5 0 4 := by
  unfold BodyVerdictAt
  have hproj : (match scanCharsEnd (docView [0x22, 0x61, 0x62, 0x63, 0x22] 5) (0 + 1) 0 with
      | .ok (_, s) => some s.val
      | .error _ => none) = some 5 := by decide +kernel
  have hok : (match scanCharsEnd (docView [0x22, 0x61, 0x62, 0x63, 0x22] 5) (0 + 1) 0 with
      | .ok _ => true
      | .error _ => false) = true := by decide +kernel
  rw [if_pos (by decide)]
  split
  · rename_i cs stop heq
    refine ⟨by decide +kernel, ?_⟩
    have hp := hproj
    rw [heq] at hp
    simpa using hp
  · rename_i e heq
    rw [heq] at hok
    exact absurd hok (by simp)

/-- `"a\q"`: the model body is `badEscape` at `2`, the reference scan is an
error. -/
theorem bodyVerdictAt_bad_escape :
    BodyVerdictAt [0x22, 0x61, 0x5C, 0x71, 0x22] 5 0 4 := by
  unfold BodyVerdictAt
  rw [if_pos (by decide)]
  have hscan : scanCharsEnd (docView [0x22, 0x61, 0x5C, 0x71, 0x22] 5) (0 + 1) 0 =
      .error (.badEscape 1) := by
    with_unfolding_all rfl
  rw [hscan]
  exact ⟨.badEscape, 2, by decide +kernel⟩

/-- `"abc` (unterminated): close at the logical length, reference scan error. -/
theorem bodyVerdictAt_unterminated :
    BodyVerdictAt [0x22, 0x61, 0x62, 0x63] 4 0 4 := by
  unfold BodyVerdictAt
  rw [if_neg (by decide)]
  exact ⟨.ended, by with_unfolding_all rfl⟩

/-! ## The exact-diagnostics sub-domain -/

/-- The exact-diagnostics domain: `CoveredPre`, no scalar-run overrun, the
closed well-formed body spans, and a token-local reference rejection row. The
body conjunct is what makes the body rows exact; the no-overrun conjunct is
what makes a scalar overrun a reference `trailingData` row rather than an exact
model scalar row. No fuel claim: the 129-open document is in `CoveredPre` but
its reference rejection is a limit, so it is not `TokenAligned`. -/
def TokenAligned (i : EntryInput) (s : PhaseState) : Prop :=
  CoveredPre i s ∧
  NoScalarOverrun s.doc i.base.n ∧
  BodySpansExact i s ∧
  (∀ e, parseBytes Limits.default (docBytes s i.base.n) = .error e → ExactRowClass e)

/-! ## Vocabulary witnesses (definitional; no agreement claim) -/

#guard tokenEnd [0x74, 0x72, 0x75, 0x65] 4 0 == 4
#guard tokenEnd [0x66, 0x61, 0x6C, 0x73, 0x65] 5 0 == 5
#guard tokenEnd [0x31, 0x32, 0x33] 3 0 == 3
#guard numRunStop [0x31, 0x78] 2 0 == 1

#guard pinErrorFull [0x74, 0x72, 0x75, 0x78] 4 (.invalid (.badLiteral 0 (bytesOf [0x74, 0x72, 0x75, 0x65])))
  == some ⟨.invalid, .badLiteral, 3⟩
#guard pinErrorFull [] 0 (.depthExceeded) == some ⟨.limit, .depthExceeded, 0⟩
example : ExactRowClass (.invalid (.trailingData 4)) := trivial
example : ¬ ExactRowClass (.depthExceeded) := by simp [ExactRowClass]

/-- The policy configuration used by the covered predicates. -/
def cfgCovered : WalkConfig :=
  { validateOnly := false, empty := false, policy := true, paddedBase := false, fastNum := false }

private def trueState : PhaseState :=
  { doc := [0x74, 0x72, 0x75, 0x65], win := [0x74, 0x72, 0x75, 0x65], scratch := [],
    tape := [], count := 0, capacity := Limits.default.maxTokens, anyHi := false,
    error := none, refusal := none }

private def trueInput : EntryInput where
  cfg := cfgCovered
  base := { n := 4, ep := (entryArray [0x74, 0x72, 0x75, 0x65] 4), xp := [], nxp := 0, depthLimit := Limits.default.maxDepth }

/-- `CoveredPre` is inhabited: the document `true` on its producer entry array. -/
theorem coveredPre_true : CoveredPre trueInput trueState := by
  have hpre : walkContract.pre trueInput trueState := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · change 4 + 8 ≤ (entryArray [0x74, 0x72, 0x75, 0x65] 4).length
      rw [entryArray_length]
      omega
    · with_unfolding_all decide
    · with_unfolding_all decide
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · intro j hj
    have hd : trueState.doc = [0x74, 0x72, 0x75, 0x65] := rfl
    have hn : trueInput.base.n = 4 := rfl
    rw [hn] at hj
    match j, hj with
    | 0, _ => rw [hd]; decide
    | 1, _ => rw [hd]; decide
    | 2, _ => rw [hd]; decide
    | 3, _ => rw [hd]; decide
    | k + 4, hk => omega

/-- `CoveredPre` is inhabited by the empty document: the empty entry array and
the vacuous byte bound. -/
def emptyState : PhaseState :=
  { doc := [], win := [], scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def emptyInput : EntryInput where
  cfg := cfgCovered
  base := { n := 0, ep := (entryArray [] 0), xp := [], nxp := 0, depthLimit := Limits.default.maxDepth }

theorem coveredPre_empty : CoveredPre emptyInput emptyState := by
  have hpre : walkContract.pre emptyInput emptyState := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · change 0 + 8 ≤ (entryArray [] 0).length
      rw [entryArray_length]
      omega
    · with_unfolding_all decide
    · with_unfolding_all decide
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · intro j hj
    have hn : emptyInput.base.n = 0 := rfl
    rw [hn] at hj
    omega

/-- The reference accepts `true` with the literal token: the witness the
`accepts_iff` direction would use, recorded now without a machine claim. -/
theorem ref_true_accepts :
    parseBytes Limits.default (bytesOf [0x74, 0x72, 0x75, 0x65]) =
      .ok ⟨bytesOf [0x74, 0x72, 0x75, 0x65], [Token.bool true ⟨0, 4⟩]⟩ := by
  with_unfolding_all rfl

#print axioms coveredPre_docLen
#print axioms coveredPre_epLen
#print axioms coveredPre_true
#print axioms coveredPre_empty
#print axioms bodyVerdictAt_valid_abc
#print axioms bodyVerdictAt_bad_escape
#print axioms bodyVerdictAt_unterminated
#print axioms ref_true_accepts
#print axioms getD_drop
#print axioms getD_take

end Zjson.ParserProof.ReferenceFull
