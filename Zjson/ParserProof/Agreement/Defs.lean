/-
# Agreement vocabulary: the covered input class, the reference view, and the
# instrumented step machine

This module fixes the shared vocabulary for the parser-acceptance account: the
logical byte string and its reference view, the three literal keywords, the
staged entry array, the first-differing-index rule, the packed tape-word image,
the public-error mapping, the covered precondition, the parse-to-dispatch
adapter, and the instrumented monad with its document, entry-array, push, and
two byte-scan primitives.

The covered class is one JSON literal keyword, possibly truncated within its
length or differing from it in an early byte, with no byte beyond the literal
length and no leading whitespace: `cfg.paddedBase = false`, first document byte
`0x74`, `0x66`, or `0x6E`, `1 ≤ n ≤ literalLenOf` that byte, every covered byte
below 256, and the entry array exactly `literalStage n`. The reference is
`LeanLLVM.JSON.Parse.parseBytes` at `Limits.default`, applied to the first `n`
logical bytes; the parser's producer/native modules are not part of the built
package, so no producer model is used.

The monad instruments the pinned scans without changing their results: `peek`
reads one document byte, `peekEp` one entry-array slot, `pushM` appends one tape
word, `gapEndM` is the pinned scalar lexeme-end rule, and `gapCheckM` is the
pinned second-token whitespace check. A fault marks a read or write outside its
guard, and `steps` counts the instrumented operations. The abstract state is
`List Nat`, so allocation, deallocation, and aliasing are not representable;
the safety claim here is index bounds and tape capacity.
-/
import Zjson.ParserProof.Core.Phases
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape

namespace Zjson.ParserProof.Agreement

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Logical bytes and the reference view -/

/-- The logical byte string of a list of byte codes. Covered inputs keep every
element below 256, so `UInt8.ofNat` is lossless there. -/
def bytesOf (l : List Nat) : Bytes :=
  ByteString.literal (l.map UInt8.ofNat)

/-- The reference's view of the logical input: the first `n` document bytes. -/
def docBytes (s : PhaseState) (n : Nat) : Bytes :=
  bytesOf (s.doc.take n)

/-! ## The three literal keywords -/

/-- The keyword length of a first byte: `4` for `true`, `5` for `false`, `4` for
`null`, and `0` for any other byte. -/
def literalLenOf (c : Nat) : Nat :=
  if c = 0x74 then 4 else if c = 0x66 then 5 else if c = 0x6E then 4 else 0

/-- The inventory tape tag of a literal keyword's first byte: `TAG_TRUE`,
`TAG_FALSE`, `TAG_NULL`, or `0`. -/
def literalTag (c : Nat) : Nat :=
  if c = 0x74 then TAG_TRUE else if c = 0x66 then TAG_FALSE
  else if c = 0x6E then TAG_NULL else 0

/-- The literal keyword's expected byte list, and `[]` for any other first
byte. -/
def literalOf (c : Nat) : List Nat :=
  if c = 0x74 then [0x74, 0x72, 0x75, 0x65]
  else if c = 0x66 then [0x66, 0x61, 0x6C, 0x73, 0x65]
  else if c = 0x6E then [0x6E, 0x75, 0x6C, 0x6C]
  else []

/-- The little-endian literal word the pinned `neLit` compares against, and `0`
for any other first byte. -/
def literalWord (c : Nat) : Nat :=
  if c = 0x74 then LIT_TRUE else if c = 0x66 then LIT_FALSE
  else if c = 0x6E then LIT_NULL else 0

/-- The staged entry array: the first token at `0`, every later slot the sentinel
`n`, and length `n + 8`. -/
def literalStage (n : Nat) : List Nat := 0 :: List.replicate (n + 7) n

/-! ## First-differing index and the packed tape image -/

/-- The first position at or after `p` that is at or past `n` or differs from
`lit`, else `p + lit.length`. Written independently of the pinned byte loop. -/
def firstDiff (doc : List Nat) (n p : Nat) (lit : List Nat) : Nat :=
  ((List.range lit.length).findSome?
      (fun j => if p + j ≥ n ∨ doc.getD (p + j) 0 ≠ lit.getD j 0
        then some (p + j) else none)).getD (p + lit.length)

/-- The packed tape word of one reference token, under the inventory tags. -/
def packedToken : Token → Nat
  | .punct .openBracket s => packedWord TAG_OPEN_ARRAY s.start s.stop
  | .punct .closeBracket s => packedWord TAG_CLOSE_ARRAY s.start s.stop
  | .punct .openBrace s => packedWord TAG_OPEN_OBJECT s.start s.stop
  | .punct .closeBrace s => packedWord TAG_CLOSE_OBJECT s.start s.stop
  | .punct .comma s => packedWord TAG_COMMA s.start s.stop
  | .punct .colon s => packedWord TAG_COLON s.start s.stop
  | .null s => packedWord TAG_NULL s.start s.stop
  | .bool true s => packedWord TAG_TRUE s.start s.stop
  | .bool false s => packedWord TAG_FALSE s.start s.stop
  | .number s => packedWord TAG_NUMBER s.start s.stop
  | .string s => packedWord TAG_STRING s.start s.stop

/-- The packed image of a reference token list. -/
def packedTokens (l : List Token) : List Nat := List.map packedToken l

/-- The public error mapped from a reference `ParseError`. The covered theorem
uses the `badLiteral` case, where the offset is the first differing or missing
literal index; every other case maps to a total public shape. -/
def pinError (doc : List Nat) (n : Nat) : ParseError → Option LoadsError
  | .invalid (.badLiteral p lit) =>
      some ⟨.invalid, .badLiteral, firstDiff doc n p (lit.toList.map UInt8.toNat)⟩
  | .invalid _ => some ⟨.invalid, .unexpectedByte, 0⟩
  | .inputTooLong => some ⟨.limit, .unexpectedEnd, 0⟩
  | .depthExceeded => some ⟨.limit, .depthExceeded, 0⟩
  | .outOfCapacity => some ⟨.limit, .sinkAbort, 0⟩

/-! ## The covered precondition -/

/-- The covered class: the root entry precondition, the unpadded configuration,
the staged entry array, a nonempty literal document whose first byte is one of
the three keywords and whose length is at most that keyword's length, and every
covered byte below 256. -/
def CoveredPre (i : EntryInput) (s : PhaseState) : Prop :=
  walkContract.pre i s ∧
  i.cfg.paddedBase = false ∧
  i.base.ep = literalStage i.base.n ∧
  1 ≤ i.base.n ∧
  (s.doc.getD 0 0 = 0x74 ∨ s.doc.getD 0 0 = 0x66 ∨ s.doc.getD 0 0 = 0x6E) ∧
  i.base.n ≤ literalLenOf (s.doc.getD 0 0) ∧
  (∀ j, j < i.base.n → s.doc.getD j 0 < 256)

/-! ## The parse-to-dispatch adapter and the pure push -/

/-- The root's staged parse input: depth `0`, cursor `0`. -/
def stagedInput (i : EntryInput) : ParseInput :=
  { base := i.base, depth := 0, k := 0 }

/-- The pinned `parseValueAt` call shape: `p = ep[k]`, the dispatch cursor
`k + 1`, and the dispatch's next entry `ip = ep[k + 1]`. -/
def adaptValue (pi : ParseInput) : ValueInput :=
  { base := pi.base
    p := pi.base.ep.getD pi.k 0
    depth := pi.depth
    k := pi.k + 1
    ip := pi.base.ep.getD (pi.k + 1) 0 }

/-- The pure projection of a successful push: one packed word appended, the count
advanced by one. -/
def pushRecord (s : PhaseState) (tag start stop : Nat) : PhaseState :=
  { s with tape := s.tape ++ [packedWord tag start stop], count := s.count + 1 }

/-! ## The instrumented step machine -/

/-- A computation's value, whether an out-of-bounds read or write occurred, and
the number of instrumented operations performed. -/
structure M (α : Type) where
  val : α
  fault : Bool
  steps : Nat

namespace M

/-- A value with no fault and no step. -/
def pure {α : Type} (a : α) : M α := ⟨a, false, 0⟩

/-- Sequencing: steps add, faults disjoin. -/
def bind {α β : Type} (m : M α) (f : α → M β) : M β :=
  let x := f m.val
  ⟨x.val, m.fault || x.fault, m.steps + x.steps⟩

end M

instance : Monad M where
  pure := @M.pure
  bind := @M.bind

/-- One document-byte read at `p`. The value is the document's byte (or `0` past
the end); a read at or past the document's end faults, and still costs one
step. -/
def peek (s : PhaseState) (p : Nat) : M Nat :=
  ⟨s.doc.getD p 0, decide (¬ p < s.doc.length), 1⟩

/-- One entry-array read at `k`. The value is the entry (or `0` past the end); a
read at or past the array's end faults, and still costs one step. -/
def peekEp (i : PhaseInput) (k : Nat) : M Nat :=
  ⟨i.ep.getD k 0, decide (¬ k < i.ep.length), 1⟩

/-- One tape push of `w`: appends and advances the count when the count is inside
the capacity, otherwise leaves the state and faults. One step either way. -/
def pushM (s : PhaseState) (w : Nat) : M PhaseState :=
  if s.count < s.capacity then
    ⟨{ s with tape := s.tape ++ [w], count := s.count + 1 }, false, 1⟩
  else ⟨s, true, 1⟩

/-- The scalar lexeme-end scan: the first whitespace at or after `e` before `ip`,
or `ip` when there is none, or `e` when `e ≥ ip`. Fuel bounds the number of
document reads. -/
def gapScanM (s : PhaseState) (e ip : Nat) : Nat → M Nat
  | 0 => M.pure e
  | fuel + 1 =>
      if e < ip then
        (do
          let b ← peek s e
          if isWsSpace b then M.pure e else gapScanM s (e + 1) ip fuel)
      else M.pure e

/-- The pinned scalar lexeme-end rule (`walk.zig:694-699`), instrumented: `ip`
when the gap is nonempty and its last byte is not whitespace, the first
whitespace at or after `p` before `ip` otherwise, and `p` when `ip ≤ p`. Fuel
`ip - p` reaches every scanned position. -/
def gapEndM (s : PhaseState) (p ip : Nat) : Nat → M Nat
  | 0 => M.pure p
  | fuel + 1 =>
      if ip ≤ p then M.pure p
      else
        (do
          let last ← peek s (ip - 1)
          if isWsSpace last then gapScanM s p ip fuel else M.pure ip)

/-- The pinned second-token check (`walk.zig:749-753`), instrumented: the first
non-whitespace position at or after `ee` before `ip`, or `none`. Fuel `ip - ee`
reaches every scanned position. -/
def gapCheckM (s : PhaseState) (ee ip : Nat) : Nat → M (Option Nat)
  | 0 => M.pure none
  | fuel + 1 =>
      if ee < ip then
        (do
          let b ← peek s ee
          if isWsSpace b then gapCheckM s (ee + 1) ip fuel else M.pure (some ee))
      else M.pure none

/-! ## Local witness states -/

/-- A one-character state used by the helper-contract witnesses. -/
def wsWitness : PhaseState :=
  { doc := [0x20], win := [0x20], scratch := [], tape := [], count := 0,
    capacity := 2, anyHi := false, error := none, refusal := none }

/-- A nonempty staged input whose document is `n` spaces and whose entry array has
the staging allocation. -/
def preWitness (n : Nat) : PhaseInput :=
  { n := n, ep := literalStage n, xp := [], nxp := 0, depthLimit := 520 }

/-- The policy-free pinned configuration. -/
def cfgNopol : WalkConfig :=
  { validateOnly := false, empty := false, policy := false, paddedBase := false,
    fastNum := false }

/-- The policy configuration with `empty = false`. -/
def cfgPol : WalkConfig :=
  { validateOnly := false, empty := false, policy := true, paddedBase := false,
    fastNum := false }

end Zjson.ParserProof.Agreement
