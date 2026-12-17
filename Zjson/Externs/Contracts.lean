/-
The linked-extern contract surface: a flat byte-memory model, one argument
record, output record, precondition and postcondition per extern, and the
`ExternalAssumptions` bundle the parser proof consumes as a hypothesis.

No extern body is proved here. The postconditions state the result forms,
output cells, cursor movement, error offsets and frame conditions the pinned C
helpers exhibit on their stated preconditions; the decoded bytes inside a
`string_body` destination and the decoded-to-source map of
`source_offset` are supplied by the caller's expander contract, not re-derived
from the C body. The escape table's completeness — `xp` names exactly this
body's escape positions, in order, from the caller's cursor — is likewise a
caller obligation supplied by the expander contract, not a clause here: the
pres carry sortedness and the cursor bound only, so an incomplete table does
not falsify `Assumed` even though it can leave the C body's observed result
outside the post. The native check pins concrete defined cases.
-/

import Zjson.Externs.Basic

namespace Zjson.Externs

/-! ## Byte-memory model -/

/-- A half-open byte extent `[start, start + len)`. -/
structure Region where
  start : Nat
  len : Nat
deriving Repr, DecidableEq

/-- One past the last byte of the region. -/
def Region.end (r : Region) : Nat := r.start + r.len

/-- `i` lies in the region. -/
def Region.contains (r : Region) (i : Nat) : Prop :=
  r.start ≤ i ∧ i < r.end

/-- `s` lies inside `r`. -/
def Region.within (r s : Region) : Prop :=
  r.start ≤ s.start ∧ s.end ≤ r.end

/-- Two regions share no byte. -/
def Region.disjoint (r s : Region) : Prop :=
  r.end ≤ s.start ∨ s.end ≤ r.start

/-- The region's start and length are multiples of `a`. -/
def Region.aligned (r : Region) (a : Nat) : Prop := a ∣ r.start ∧ a ∣ r.len

/-- Every region in the list is disjoint from `r`. -/
def outside (r : Region) (rs : List Region) : Prop :=
  ∀ s, s ∈ rs → Region.disjoint r s

/-- The regions in the list are pairwise disjoint. -/
def pairwiseDisjoint : List Region → Prop
  | [] => True
  | r :: rs => outside r rs ∧ pairwiseDisjoint rs

/-- A flat byte memory with read and write permissions over regions. -/
structure Mem where
  byte : Nat → Nat
  readable : Region → Prop
  writable : Region → Prop

/-- The little-endian 32-bit word at `addr`. -/
def Mem.word32 (m : Mem) (addr : Nat) : Nat :=
  m.byte addr + 256 * m.byte (addr + 1) + 65536 * m.byte (addr + 2) +
    16777216 * m.byte (addr + 3)

/-- The little-endian 64-bit word at `addr`. -/
def Mem.word64 (m : Mem) (addr : Nat) : Nat :=
  m.word32 addr + 4294967296 * m.word32 (addr + 4)

/-- Frame condition: bytes outside the written regions are unchanged, and
readability and writability are unchanged. -/
def Mem.frame (m m' : Mem) (writes : List Region) : Prop :=
  (∀ i, (∀ r, r ∈ writes → ¬ r.contains i) → m'.byte i = m.byte i) ∧
  (∀ r, m'.readable r ↔ m.readable r) ∧
  (∀ r, m'.writable r ↔ m.writable r)

/-- The escape table's first `nxp` entries are nondecreasing. -/
def EscapeTableSorted (m : Mem) (xp nxp : Nat) : Prop :=
  ∀ i j, i < j → j < nxp → m.word32 (xp + 4 * i) ≤ m.word32 (xp + 4 * j)

/-! ## `llzig_string_body` -/

/-- Arguments of `llzig_string_body`: the ten C parameters plus the source
`quote`/`close` positions that define `p` and `len`. -/
structure StringBodyArgs where
  base : Nat
  n : Nat
  p : Nat
  len : Nat
  dst : Nat
  outn : Nat
  xp : Nat
  xj : Nat
  nxp : Nat
  errOff : Nat
  quote : Nat
  close : Nat
deriving Repr

/-- Outputs of `llzig_string_body`: the form, the decoded length, the escape
cursor, and the refusal offset. -/
structure StringBodyOut where
  form : Nat
  outn : Nat
  xj : Nat
  errOff : Nat
deriving Repr

/-- The escape table is the document-global table of every special byte's
source position, sorted; from the cursor on every entry lies at or past this
body's first byte. Entries below the cursor may lie below `quote+1`; entries at
or past `close` belong to later bodies and are ignored by the span test. -/
def StringBodyCursorInvariant (m : Mem) (a : StringBodyArgs) : Prop :=
  ∀ k, m.word64 a.xj ≤ k → k < a.nxp →
    a.quote + 1 ≤ m.word32 (a.xp + 4 * k)

/-- Precondition of `llzig_string_body`. -/
def StringBodyPre (m : Mem) (a : StringBodyArgs) : Prop :=
  a.quote < a.close ∧
  a.close ≤ a.n ∧
  a.p = a.base + a.quote + 1 ∧
  a.len = a.close - a.quote - 1 ∧
  a.p + a.len ≤ a.base + a.n ∧
  m.readable ⟨a.base, a.n + 31⟩ ∧
  m.writable ⟨a.dst, a.len + 64⟩ ∧
  m.readable ⟨a.xp, 4 * a.nxp⟩ ∧
  Region.aligned ⟨a.xp, 4 * a.nxp⟩ 4 ∧
  EscapeTableSorted m a.xp a.nxp ∧
  m.word64 a.xj ≤ a.nxp ∧
  StringBodyCursorInvariant m a ∧
  a.quote + 1 + a.len ≤ 2 ^ 32 ∧
  m.writable ⟨a.outn, 8⟩ ∧
  m.writable ⟨a.xj, 8⟩ ∧
  m.readable ⟨a.xj, 8⟩ ∧
  m.writable ⟨a.errOff, 8⟩ ∧
  Region.aligned ⟨a.outn, 8⟩ 8 ∧
  Region.aligned ⟨a.xj, 8⟩ 8 ∧
  Region.aligned ⟨a.errOff, 8⟩ 8 ∧
  Region.disjoint ⟨a.dst, a.len + 64⟩ ⟨a.base, a.n + 31⟩ ∧
  Region.disjoint ⟨a.dst, a.len + 64⟩ ⟨a.xp, 4 * a.nxp⟩ ∧
  pairwiseDisjoint [⟨a.outn, 8⟩, ⟨a.xj, 8⟩, ⟨a.errOff, 8⟩] ∧
  outside ⟨a.outn, 8⟩
    [⟨a.dst, a.len + 64⟩, ⟨a.base, a.n + 31⟩, ⟨a.xp, 4 * a.nxp⟩] ∧
  outside ⟨a.xj, 8⟩
    [⟨a.dst, a.len + 64⟩, ⟨a.base, a.n + 31⟩, ⟨a.xp, 4 * a.nxp⟩] ∧
  outside ⟨a.errOff, 8⟩
    [⟨a.dst, a.len + 64⟩, ⟨a.base, a.n + 31⟩, ⟨a.xp, 4 * a.nxp⟩]

/-- Postcondition of `llzig_string_body`. Form `0` refuses with a partial
destination prefix that is not contractual; form `1` returns the body's own
source span and leaves `dst` untouched; form `2` writes `outn ≤ len` decoded
bytes. The cursor is unchanged in form `1` only under the escape-cursor
invariant. -/
def StringBodyPost (m m' : Mem) (a : StringBodyArgs)
    (o : StringBodyOut) : Prop :=
  o.form ≤ 2 ∧
  m'.word64 a.outn = o.outn ∧
  m'.word64 a.errOff = o.errOff ∧
  m'.word64 a.xj = o.xj ∧
  (o.form = 0 →
    o.outn = 0 ∧ a.quote + 1 ≤ o.errOff ∧ o.errOff ≤ a.close ∧
      o.xj ≤ a.nxp) ∧
  (o.form = 1 →
    o.outn = a.len ∧ o.errOff = 0 ∧
      (StringBodyCursorInvariant m a → o.xj = m.word64 a.xj) ∧
      (∀ i, (⟨a.dst, a.len + 64⟩ : Region).contains i →
        m'.byte i = m.byte i)) ∧
  (o.form = 2 →
    o.outn ≤ a.len ∧ o.xj ≤ a.nxp ∧ o.errOff = 0) ∧
  Mem.frame m m'
    [⟨a.dst, a.len + 64⟩, ⟨a.outn, 8⟩, ⟨a.xj, 8⟩, ⟨a.errOff, 8⟩]

/-! ## `llzig_gap_recover` -/

/-- Arguments of `llzig_gap_recover`: the eight C parameters plus the caller's
escape-stream length `ixLen` (the C parameter `nix` is `~0` at the walk). -/
structure GapRecoverArgs where
  b : Nat
  n : Nat
  ix : Nat
  nix : Nat
  k : Nat
  pos : Nat
  hasErr : Nat
  errOff : Nat
  ixLen : Nat
deriving Repr

/-- Outputs of `llzig_gap_recover`. -/
structure GapRecoverOut where
  hasErr : Nat
  errOff : Nat
deriving Repr

/-- Precondition of `llzig_gap_recover`. -/
def GapRecoverPre (m : Mem) (a : GapRecoverArgs) : Prop :=
  m.readable ⟨a.b, a.n⟩ ∧
  a.pos < a.n ∧
  a.k < a.nix ∧
  a.k < a.ixLen ∧
  m.readable ⟨a.ix, 4 * a.ixLen⟩ ∧
  m.word32 (a.ix + 4 * a.k) ≤ a.n ∧
  a.pos ≤ m.word32 (a.ix + 4 * a.k) ∧
  m.writable ⟨a.hasErr, 4⟩ ∧
  m.writable ⟨a.errOff, 8⟩ ∧
  Region.aligned ⟨a.hasErr, 4⟩ 4 ∧
  Region.aligned ⟨a.errOff, 8⟩ 8 ∧
  Region.aligned ⟨a.ix, 4 * a.ixLen⟩ 4 ∧
  pairwiseDisjoint [⟨a.hasErr, 4⟩, ⟨a.errOff, 8⟩] ∧
  outside ⟨a.hasErr, 4⟩
    [⟨a.b, a.n⟩, ⟨a.ix, 4 * a.ixLen⟩] ∧
  outside ⟨a.errOff, 8⟩
    [⟨a.b, a.n⟩, ⟨a.ix, 4 * a.ixLen⟩]

/-- Postcondition of `llzig_gap_recover`: both output cells are written; a
reported error offset lies in `[pos, n]` and names where the scalar re-check
refused; a clean scalar clears the offset. -/
def GapRecoverPost (m m' : Mem) (a : GapRecoverArgs)
    (o : GapRecoverOut) : Prop :=
  o.hasErr ≤ 1 ∧
  m'.word32 a.hasErr = o.hasErr ∧
  m'.word64 a.errOff = o.errOff ∧
  (o.hasErr = 0 → o.errOff = 0) ∧
  (o.hasErr = 1 → a.pos ≤ o.errOff ∧ o.errOff ≤ a.n) ∧
  Mem.frame m m' [⟨a.hasErr, 4⟩, ⟨a.errOff, 8⟩]

/-! ## `llzig_body_scan` -/

/-- Arguments of `llzig_body_scan`. -/
structure BodyScanArgs where
  p : Nat
  n : Nat
  nc : Nat
  sur : Nat
deriving Repr

/-- Outputs of `llzig_body_scan`: the flags word and the two indices. -/
structure BodyScanOut where
  flags : Nat
  nc : Nat
  sur : Nat
deriving Repr

/-- Precondition of `llzig_body_scan`. The exact-`n` read is tied to the
pinned `TW_BODY_VECTOR_TAIL=0`. -/
def BodyScanPre (m : Mem) (a : BodyScanArgs) : Prop :=
  m.readable ⟨a.p, a.n⟩ ∧
  m.writable ⟨a.nc, 8⟩ ∧
  m.writable ⟨a.sur, 8⟩ ∧
  Region.aligned ⟨a.nc, 8⟩ 8 ∧
  Region.aligned ⟨a.sur, 8⟩ 8 ∧
  pairwiseDisjoint [⟨a.nc, 8⟩, ⟨a.sur, 8⟩] ∧
  outside ⟨a.nc, 8⟩ [⟨a.p, a.n⟩] ∧
  outside ⟨a.sur, 8⟩ [⟨a.p, a.n⟩]

/-- Postcondition of `llzig_body_scan`: bit `1` reports a noncharacter at the
index in `nc`, bit `2` reports a surrogate at the index in `sur`, and a clear
bit leaves that cell at its canonical empty value. -/
def BodyScanPost (m m' : Mem) (a : BodyScanArgs)
    (o : BodyScanOut) : Prop :=
  o.flags ≤ 3 ∧
  m'.word64 a.nc = o.nc ∧
  m'.word64 a.sur = o.sur ∧
  (o.flags % 2 = 1 → o.nc < a.n) ∧
  (o.flags % 2 = 0 → o.nc = 0) ∧
  (o.flags % 4 < 2 → o.sur = 18446744073709551615) ∧
  (o.flags % 4 ≥ 2 → o.sur < a.n) ∧
  (o.flags = 3 → o.nc < o.sur) ∧
  Mem.frame m m' [⟨a.nc, 8⟩, ⟨a.sur, 8⟩]

/-! ## `llzig_source_offset` -/

/-- Arguments of `llzig_source_offset`: the four C parameters plus the source
length `n` and the caller's expander mapping `sourceOf` from decoded-byte index
to source-byte index, with `decodedLen` its decoded length. -/
structure SourceOffsetArgs where
  b : Nat
  n : Nat
  quote : Nat
  close : Nat
  d : Nat
  decodedLen : Nat
  sourceOf : Nat → Nat

/-- Output of `llzig_source_offset`. -/
structure SourceOffsetOut where
  ret : Nat
deriving Repr

/-- Precondition of `llzig_source_offset`. Every decoded byte's source index
lies inside the body; the escape-width rules that produce `sourceOf` are the
expander's. -/
def SourceOffsetPre (m : Mem) (a : SourceOffsetArgs) : Prop :=
  a.quote < a.close ∧
  a.close ≤ a.n ∧
  m.readable ⟨a.b, a.close⟩ ∧
  (∀ i, i < a.decodedLen →
    a.quote + 1 ≤ a.sourceOf i ∧ a.sourceOf i < a.close)

/-- Postcondition of `llzig_source_offset`: the decoded byte's source index, or
`quote + 1` past the decoded body; no memory changes. -/
def SourceOffsetPost (m m' : Mem) (a : SourceOffsetArgs)
    (o : SourceOffsetOut) : Prop :=
  (a.d < a.decodedLen → o.ret = a.sourceOf a.d ∧ a.quote + 1 ≤ o.ret ∧ o.ret < a.close) ∧
  (a.decodedLen ≤ a.d → o.ret = a.quote + 1) ∧
  Mem.frame m m' []

/-! ## `llzig_validate_body` -/

/-- Arguments of `llzig_validate_body`: the eight C parameters; `xj` is the
cursor cell. -/
structure ValidateBodyArgs where
  win : Nat
  quote : Nat
  close : Nat
  xp : Nat
  xj : Nat
  nxp : Nat
  reason : Nat
  off : Nat
deriving Repr

/-- Outputs of `llzig_validate_body`. -/
structure ValidateBodyOut where
  ret : Nat
  xj : Nat
  reason : Nat
  off : Nat
deriving Repr

/-- The escape table is the document-global table of every special byte's
source position, sorted; from the cursor on every entry lies at or past this
body's first byte. Entries below the cursor may lie below `quote+1`; entries at
or past `close` are later bodies' and break the loop. -/
def ValidateBodyCursorInvariant (m : Mem) (a : ValidateBodyArgs) : Prop :=
  ∀ k, m.word64 a.xj ≤ k → k < a.nxp →
    a.quote + 1 ≤ m.word32 (a.xp + 4 * k)

/-- Precondition of `llzig_validate_body`. -/
def ValidateBodyPre (m : Mem) (a : ValidateBodyArgs) : Prop :=
  a.quote < a.close ∧
  m.readable ⟨a.win, a.close⟩ ∧
  m.readable ⟨a.xp, 4 * a.nxp⟩ ∧
  Region.aligned ⟨a.xp, 4 * a.nxp⟩ 4 ∧
  EscapeTableSorted m a.xp a.nxp ∧
  m.word64 a.xj ≤ a.nxp ∧
  ValidateBodyCursorInvariant m a ∧
  m.readable ⟨a.xj, 8⟩ ∧
  m.writable ⟨a.xj, 8⟩ ∧
  m.writable ⟨a.reason, 4⟩ ∧
  m.writable ⟨a.off, 8⟩ ∧
  Region.aligned ⟨a.xj, 8⟩ 8 ∧
  Region.aligned ⟨a.reason, 4⟩ 4 ∧
  Region.aligned ⟨a.off, 8⟩ 8 ∧
  pairwiseDisjoint [⟨a.xj, 8⟩, ⟨a.reason, 4⟩, ⟨a.off, 8⟩] ∧
  outside ⟨a.xj, 8⟩
    [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩] ∧
  outside ⟨a.reason, 4⟩
    [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩, ⟨a.xj, 8⟩] ∧
  outside ⟨a.off, 8⟩
    [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩, ⟨a.xj, 8⟩]

/-- Postcondition of `llzig_validate_body`: success consumes every entry below
`close` and leaves `reason`/`off` unchanged; refusal reports one of the four
reasons at the offending source offset and advances the cursor past it. -/
def ValidateBodyPost (m m' : Mem) (a : ValidateBodyArgs)
    (o : ValidateBodyOut) : Prop :=
  (o.ret = 0 ∨ o.ret = 1) ∧
  m'.word64 a.xj = o.xj ∧
  (o.ret = 1 →
    m.word64 a.xj ≤ o.xj ∧ o.xj ≤ a.nxp ∧
      m'.word32 a.reason = m.word32 a.reason ∧
      m'.word64 a.off = m.word64 a.off ∧
      (∀ k, m.word64 a.xj ≤ k → k < o.xj →
        m.word32 (a.xp + 4 * k) < a.close) ∧
      (∀ k, m.word64 a.xj ≤ k → k < a.nxp →
        m.word32 (a.xp + 4 * k) < a.close → k < o.xj)) ∧
  (o.ret = 0 →
    (o.reason = 6 ∨ o.reason = 8 ∨ o.reason = 9 ∨ o.reason = 16) ∧
      a.quote + 1 ≤ o.off ∧ o.off < a.close ∧
      m.word64 a.xj < o.xj ∧ o.xj ≤ a.nxp ∧
      m'.word32 a.reason = o.reason ∧
      m'.word64 a.off = o.off) ∧
  Mem.frame m m' [⟨a.xj, 8⟩, ⟨a.reason, 4⟩, ⟨a.off, 8⟩]

/-! ## Contract surface -/

/-- A contract binds an extern declaration to its pre- and postcondition. -/
structure ExternContract (Args Out : Type) where
  decl : ExternDecl
  pre : Mem → Args → Prop
  post : Mem → Mem → Args → Out → Prop

/-- The assumption a caller makes: from the precondition there is a result
memory and output satisfying the postcondition. This is a definition of a
proposition, not an axiom. -/
def Assumed {Args Out : Type} (c : ExternContract Args Out) : Prop :=
  ∀ (m : Mem) (a : Args), c.pre m a →
    ∃ (m' : Mem) (o : Out), c.post m m' a o

/-- The contract of `llzig_string_body`. -/
def stringBodyContract : ExternContract StringBodyArgs StringBodyOut :=
  { decl := stringBodyDecl, pre := StringBodyPre, post := StringBodyPost }

/-- The contract of `llzig_gap_recover`. -/
def gapRecoverContract : ExternContract GapRecoverArgs GapRecoverOut :=
  { decl := gapRecoverDecl, pre := GapRecoverPre, post := GapRecoverPost }

/-- The contract of `llzig_body_scan`. -/
def bodyScanContract : ExternContract BodyScanArgs BodyScanOut :=
  { decl := bodyScanDecl, pre := BodyScanPre, post := BodyScanPost }

/-- The contract of `llzig_source_offset`. -/
def sourceOffsetContract : ExternContract SourceOffsetArgs SourceOffsetOut :=
  { decl := sourceOffsetDecl, pre := SourceOffsetPre, post := SourceOffsetPost }

/-- The contract of `llzig_validate_body`. -/
def validateBodyContract : ExternContract ValidateBodyArgs ValidateBodyOut :=
  { decl := validateBodyDecl, pre := ValidateBodyPre, post := ValidateBodyPost }

/-- The bundle the parser proof consumes as a hypothesis. -/
structure ExternalAssumptions : Prop where
  stringBody : Assumed stringBodyContract
  gapRecover : Assumed gapRecoverContract
  bodyScan : Assumed bodyScanContract
  sourceOffset : Assumed sourceOffsetContract
  validateBody : Assumed validateBodyContract

/-! ## Structural guards -/

private def allDistinctIds : List ExternId → Bool
  | [] => true
  | x :: rest => !(rest.any (fun y => x == y)) && allDistinctIds rest

private def contractIds : List ExternId :=
  [ stringBodyContract.decl.id
  , gapRecoverContract.decl.id
  , bodyScanContract.decl.id
  , sourceOffsetContract.decl.id
  , validateBodyContract.decl.id
  ]

#guard stringBodyContract.decl.id == ExternId.stringBody
#guard gapRecoverContract.decl.id == ExternId.gapRecover
#guard bodyScanContract.decl.id == ExternId.bodyScan
#guard sourceOffsetContract.decl.id == ExternId.sourceOffset
#guard validateBodyContract.decl.id == ExternId.validateBody
#guard allDistinctIds contractIds

end Zjson.Externs
