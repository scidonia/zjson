/-
# The fused parser's vocabulary

The outcome vocabulary of the fused parser, the reason set it can report, its
ABI projections, and the two limits the model carries.  Nothing here mentions a
document: `Outcome` is the value the extension writes into its `Outcome` word,
and `Refusal` is a structural refusal site.

The model's document verdict is `fusedParse`'s; `buildFailed`, `noMemory` and
`badTape` name the extension's non-document statuses so that the pure function
can state that it never produces them.
-/
import LeanLLVM.JSON.Spec

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- The refusal sites the fused parser can reach.  A byte-order mark is refused
only by `entry`; `unexpectedEnd` is the unterminated-string site and is reported
at the opening quote. -/
inductive RefusalReason : Type where
  | unexpectedEnd
  | unexpectedByte
  | badLiteral
  | badNumber
  | badEscape
  | badUtf8
  | unpairedSurrogate
  | noncharacter
  | controlCharacter
  | expectedColon
  | expectedComma
  | trailingData
  | byteOrderMark
deriving DecidableEq, Repr

/-- A refusal and the absolute byte offset it names. -/
structure Refusal where
  reason : RefusalReason
  offset : Nat
deriving DecidableEq, Repr

/-- One parsed value at the cursor `src`, with the cursor after it.  `consumed`
is the progress the adequacy proof carries: a value always advances. -/
structure Parsed (src : Nat) where
  value : Value
  next : Nat
  consumed : src < next

/-- The element tail of an array: the values after the opening bracket and the
cursor after the closing bracket.  `moved` is the tail's progress. -/
structure ElemsTail (src : Nat) where
  values : List Value
  next : Nat
  moved : src ≤ next

/-- The member tail of an object: members in source order, duplicates kept. -/
structure MembersTail (src : Nat) where
  members : List (List Nat × Value)
  next : Nat
  moved : src ≤ next

/-- The result of one recursive parser call.  `depth` is separate because the
extension maps it to status 3 rather than to a refusal reason. -/
inductive Step (α : Type) where
  | done (a : α)
  | bad (r : Refusal)
  | depth (offset : Nat)
  | exhausted

/-- Computational equality on a parsed value.  The progress proof is a `Prop`,
so proof irrelevance settles it; the value and cursor are compared. -/
instance (src : Nat) : DecidableEq (Parsed src) :=
  fun a b =>
    if h : a.value = b.value ∧ a.next = b.next then
      isTrue (by
        rcases a with ⟨va, na, pa⟩
        rcases b with ⟨vb, nb, pb⟩
        obtain ⟨hv, hn⟩ := h
        subst hv
        subst hn
        exact congrArg (fun p => (⟨va, na, p⟩ : Parsed src))
          (Subsingleton.elim pa pb))
    else
      isFalse (by
        intro hab
        apply h
        cases hab
        exact ⟨rfl, rfl⟩)

/-- Computational equality on a step result.  It is written out rather than
derived so `decide` sees the constructors; `Step.done` compares the payload. -/
instance {α : Type} [DecidableEq α] : DecidableEq (Step α)
  | .done a, .done b =>
      if h : a = b then isTrue (by rw [h]) else isFalse (by intro hh; exact h (by injection hh))
  | .bad r, .bad s =>
      if h : r = s then isTrue (by rw [h]) else isFalse (by intro hh; exact h (by injection hh))
  | .depth o, .depth p =>
      if h : o = p then isTrue (by rw [h]) else isFalse (by intro hh; exact h (by injection hh))
  | .exhausted, .exhausted => isTrue rfl
  | .done _, .bad _ => isFalse (by intro h; cases h)
  | .done _, .depth _ => isFalse (by intro h; cases h)
  | .done _, .exhausted => isFalse (by intro h; cases h)
  | .bad _, .done _ => isFalse (by intro h; cases h)
  | .bad _, .depth _ => isFalse (by intro h; cases h)
  | .bad _, .exhausted => isFalse (by intro h; cases h)
  | .depth _, .done _ => isFalse (by intro h; cases h)
  | .depth _, .bad _ => isFalse (by intro h; cases h)
  | .depth _, .exhausted => isFalse (by intro h; cases h)
  | .exhausted, .done _ => isFalse (by intro h; cases h)
  | .exhausted, .bad _ => isFalse (by intro h; cases h)
  | .exhausted, .depth _ => isFalse (by intro h; cases h)

/-- The extension's outcome word, before construction. -/
inductive Outcome where
  | ok (v : Value)
  | invalid (r : Refusal)
  | depthExceeded (offset : Nat)
  | buildFailed (v : Value)
  | noMemory
  | badTape
deriving DecidableEq, Repr

def Step.map {α β : Type} (f : α → β) : Step α → Step β
  | .done a => .done (f a)
  | .bad r => .bad r
  | .depth o => .depth o
  | .exhausted => .exhausted

/-- The `reject_*` code the sink writes for a reason: `zigolean_sink.zig`'s
`rejectOf` and constants, not Lean constructor indices. -/
def RefusalReason.rejectCode : RefusalReason → Nat
  | .unexpectedEnd => 1
  | .unexpectedByte => 2
  | .badLiteral => 3
  | .badNumber => 4
  | .badEscape => 6
  | .badUtf8 => 7
  | .unpairedSurrogate => 8
  | .noncharacter => 9
  | .controlCharacter => 10
  | .expectedColon => 11
  | .expectedComma => 12
  | .trailingData => 15
  | .byteOrderMark => 16

/-- The `tape_outcome` status word.  Status 2 (input too long) and status 4 (out
of capacity) are unreachable on this path and are not represented. -/
def Outcome.statusCode : Outcome → Nat
  | .ok _ => 0
  | .invalid _ => 1
  | .depthExceeded _ => 3
  | .buildFailed _ => 102
  | .noMemory => 100
  | .badTape => 101

def Outcome.reasonCode : Outcome → Nat
  | .invalid r => r.reason.rejectCode
  | _ => 0

def Outcome.offsetCode : Outcome → Nat
  | .invalid r => r.offset
  | .depthExceeded o => o
  | _ => 0

/-- The Python-level value: only an accepted document has one; a construction
failure returns null to the caller. -/
def Outcome.value? : Outcome → Option Value
  | .ok v => some v
  | _ => none

/-- The fused parser's nesting limit: `sink.max_depth` and `dom.max_frames`. -/
def maxDepth : Nat := 1024

/-- The tiny builder's document bound: `dom.tiny_document_bytes`. -/
def tinyBound : Nat := 64

/-- The parser's fuel.  It bounds the number of recursive calls, and every call
advances the cursor by at least one byte, so `2 * length + 2` dominates the
document's parse tree. -/
def docFuel (bs : Bytes) : Nat := 2 * bs.length + 2

end Zjson.ParserProof.ModelFused
