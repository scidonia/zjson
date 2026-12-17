/-
# Stage-2 ABI state and the canonical encoding

The pinned staged entry `leanllvm_json_stage2` (`kernel/json/stage2.h`) takes
thirteen argument words: the document pointer and length, the entry-array
pointer and its **real entry count**, the escape table, the arena, the event
buffer, the three output cells and the error cell. This module names that state
as a record over the repository's flat `Mem`, defines the canonical encoding of
a model document and its staging allocation, and states the input-state
correspondence the parser model's byte view, entry array and cursor bear to it.

`nep` is the number of positions the stage-1 producer emitted, not the
allocation's `n + 8` slots: `pipeline.c` passes the emission count and
`stage2.c` walks `while (k < nsp)`. The staging allocation's sentinel tail is
never read by the entry, so the relation's word equality stops at the count.

The relation covers the document byte view, the entry array and the cursor
only. The escape table, the arena, the event buffer and the three output cells
are recorded as unconstrained fields: their encoding is a different surface.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.Stage1.Defs
import Zjson.Externs.Contracts
import Zjson.Externs.Basic

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Stage1

/-- The state one `leanllvm_json_stage2` call receives: the thirteen argument
words the header names (`kernel/json/stage2.h`), the flat byte memory its
pointers name, and the model-side entry cursor. `k` is that model-side cursor,
**not** one of the thirteen header arguments (`argWords` stays thirteen); it
records the entry index the model dispatches at. `xp`, `dst`, `ev` and the three
output cells are recorded but not constrained by `StateRel`: this relation
covers the document byte view, the entry array and the cursor only. -/
structure Stage2ABI where
  b : Nat
  n : Nat
  ep : Nat
  nep : Nat
  xp : Nat
  nxp : Nat
  dst : Nat
  dstcap : Nat
  ndst : Nat
  ev : Nat
  evcap : Nat
  nev : Nat
  err : Nat
  k : Nat
  mem : Mem

/-- The thirteen argument words, in the header's order. -/
def Stage2ABI.argWords (a : Stage2ABI) : List Nat :=
  [a.b, a.n, a.ep, a.nep, a.xp, a.nxp, a.dst, a.dstcap, a.ndst,
   a.ev, a.evcap, a.nev, a.err]

/-- The document base of the canonical ABI state. -/
def docBase : Nat := 0

/-- The entry-array base of the canonical ABI state: `2 ^ 32`, above every
covered document and 4-byte aligned, so the two regions cannot overlap. -/
def epBase : Nat := 4294967296

/-- The little-endian byte `i` of a 32-bit word. -/
def leByte (v i : Nat) : Nat := (v / 256 ^ i) % 256

/-- The real entry count: the number of positions the stage-1 producer emitted.
The staging allocation has `n + 8` slots; `nep` in the ABI is this count, not
the allocation length. -/
def realCount (doc : List Nat) (n : Nat) : Nat :=
  (stage1Positions (docU8 doc n)).length

/-- The canonical flat memory: `doc[0 .. n)` at `docBase`, every entry as four
little-endian bytes at `epBase + 4 * j`, and `0` elsewhere. Readability is the
union of the two staged extents, so no address between them is readable; the
input staging is read-only, and `dst`/`ev` are out of scope. -/
def stageMem (doc : List Nat) (n : Nat) (ep : List Nat) : Mem where
  byte := fun a =>
    if a < n then doc.getD a 0
    else if epBase ≤ a ∧ a < epBase + 4 * ep.length then
      leByte (ep.getD ((a - epBase) / 4) 0) ((a - epBase) % 4)
    else 0
  readable := fun r =>
    Region.within ⟨docBase, n⟩ r ∨ Region.within ⟨epBase, 4 * ep.length⟩ r
  writable := fun _ => False

/-- The canonical ABI state for a model input and an entry cursor. `nep` is the
real entry count. -/
def stageABI (i : EntryInput) (s : PhaseState) (k : Nat) : Stage2ABI where
  b := docBase
  n := i.base.n
  ep := epBase
  nep := realCount s.doc i.base.n
  xp := 0
  nxp := 0
  dst := 0
  dstcap := 0
  ndst := 0
  ev := 0
  evcap := 0
  nev := 0
  err := 0
  k := k
  mem := stageMem s.doc i.base.n i.base.ep

/-- The ABI's own preconditions: the four in-scope values (the two
pointer/word arguments and their two lengths) fit their declared widths, the
two regions are readable, and the entry array is 4-byte aligned
(`const uint32_t *`). -/
def ABIWellFormed (a : Stage2ABI) : Prop :=
  a.b < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧ a.ep < 2 ^ 64 ∧ a.nep < 2 ^ 64 ∧
  a.mem.readable ⟨a.b, a.n⟩ ∧
  a.mem.readable ⟨a.ep, 4 * a.nep⟩ ∧
  Region.aligned ⟨a.ep, 4 * a.nep⟩ 4

/-- The cursor is an index into the staging allocation between its start and the
real entry count; below the end it selects a real entry inside the document.
The end cursor `k = nep` is allowed: an empty or all-whitespace document has
`nep = 0`, and the model reads the sentinel there. -/
def CursorRel (a : Stage2ABI) (i : EntryInput) : Prop :=
  a.k ≤ a.nep ∧ a.k < i.base.ep.length ∧
    (a.k < a.nep → i.base.ep.getD a.k 0 < a.n)

/-- The input-state correspondence. The state's `n` is the model's length; `nep`
is the model's real entry count; the first `n` bytes are the model's byte view
as `uint8_t`; the first `nep` little-endian 32-bit words are the real prefix of
the model's staging array; and the cursor relates, end cursor included. Nothing
else is assumed. Of the encoding facts the relation mentions, the byte bound
`< 256` is itself a `CoveredPre` conjunct
(`Zjson/ParserProof/ReferenceFull/Defs.lean:89`): it is the covered input's
named assumption, used as a hypothesis and discharged from `CoveredPre` for the
canonical state. The entry bound `< 2 ^ 32`, `nep = realCount ≤ n` and the
count/allocation link are derived in `stateRel_stage` from the Stage-1 producer
lemmas and the covered length; the readability and 4-byte alignment conjuncts
of `ABIWellFormed` are discharged there from the union-encoded memory and
`epBase`. `covered_realCount` carries the allocation's length, sentinel tail and
order, and `covered_root` the root dispatch. -/
def StateRel (a : Stage2ABI) (i : EntryInput) (s : PhaseState) : Prop :=
  a.n = i.base.n ∧
  a.nep = realCount s.doc i.base.n ∧
  a.nep ≤ a.n ∧
  CursorRel a i ∧
  (∀ j, j < a.n →
    a.mem.byte (a.b + j) = s.doc.getD j 0 ∧ a.mem.byte (a.b + j) < 256) ∧
  (∀ j, j < a.nep → a.mem.word32 (a.ep + 4 * j) = i.base.ep.getD j 0) ∧
  (∀ j, j < a.nep → i.base.ep.getD j 0 < 2 ^ 32)

/-- The two stage-2 source rows the record's shape is read from, as the pinned
`(path, sha256)` data of `Externs.pinSupport`. This is membership in the
recorded table, not a hash computation. -/
theorem stage2Source_pinned :
    ("kernel/json/stage2.h",
      "bf05956d5960969b03437d5cbe93f3d29d16def082235599f04f955e8f1f50cf") ∈
        Zjson.Externs.pinSupport ∧
    ("kernel/json/stage2.c",
      "c598539c9e6a0b83ec4477cc1b4a8392f355fb2f6394557a8ba6ee025d6b9443") ∈
        Zjson.Externs.pinSupport := by
  decide

/-- The argument vector is the header's thirteen words. -/
theorem stage2_argWords_length (a : Stage2ABI) : a.argWords.length = 13 := rfl

/-! ## Definition witnesses -/

#guard (Stage2ABI.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (stageMem [] 0 [])).argWords.length == 13

#guard ((stageMem [0x7B, 0x7D] 2 [0, 1]).byte 0) == 0x7B
#guard ((stageMem [0x7B, 0x7D] 2 [0, 1]).byte epBase) == 0
#guard ((stageMem [0x7B, 0x7D] 2 [0, 1]).byte (epBase + 4)) == 1

example : (Stage2ABI.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (stageMem [] 0 [])).argWords.length = 13 := rfl

#print axioms stage2Source_pinned
#print axioms stage2_argWords_length

end Zjson.ParserProof.Compiled
