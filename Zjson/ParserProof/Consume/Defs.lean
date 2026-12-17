/-
The bridge between the writer's heap postcondition and the parser's abstract
tape, and the decomposition of each linked extern's recorded precondition into
a memory half and a phase-arithmetic half.

`PhaseState` carries no memory, so the memory conjuncts of an extern
precondition are hypotheses of the call site, never consequences of the phase
state. The reassembly lemmas below are stated against the T3 preconditions by
definitional equality: a change to either the arithmetic head or the memory
tail of a precondition breaks the corresponding lemma at elaboration.
-/
import Zjson.ParserProof.Core.Phases
import Zjson.Externs.Contracts
import Zjson.Writer.PushRecDefs

namespace Zjson.ParserProof.Consume

open Zjson.Core
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.Semantics.Model
open Zjson.Writer
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Tape representation -/

/-- The abstract tape is the heap's initialised prefix, and its count is the
prefix length: the representation relation between `PhaseState` and the writer's
heap. It is the only bridge between the two, and it is a hypothesis of the
writer projection, never a consequence of `PhaseState` alone. -/
def TapeRep (h : Heap) (rec : PtrDesc) (s : PhaseState) : Prop :=
  TapePrefix h rec s.tape ∧ s.tape.length = s.count

/-- The writer's tape/count effect in the abstract tape vocabulary: `TapePush`
is exactly the count increment and the appended packed word. -/
theorem tapePush_iff (s s' : PhaseState) (tag start stop : Nat) :
    TapePush s s' tag start stop ↔
      s'.tape = s.tape ++ [packedWord tag start stop] ∧ s'.count = s.count + 1 :=
  Iff.rfl

/-- A single push is a tape extension: the reject branch's `TapeExtends` holds
for every phase that pushed a record before failing. -/
theorem tapePush_extends {s s' : PhaseState} {tag start stop : Nat}
    (h : TapePush s s' tag start stop) : TapeExtends s s' :=
  ⟨[packedWord tag start stop], h.1, by simp [h.2]⟩

/-! ## `llzig_string_body` -/

/-- The two argument equations the pinned `walkBody` call fixes for
`llzig_string_body`. -/
def StringBodyGeomPre (a : StringBodyArgs) : Prop :=
  a.p = a.base + a.quote + 1 ∧ a.len = a.close - a.quote - 1

/-- The memory, alignment, aliasing and window half of `StringBodyPre`: the tail
of its conjunction chain, restated so reassembly is checked rather than retyped. -/
def StringBodyMemPre (m : Mem) (a : StringBodyArgs) : Prop :=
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

/-- Reassembly: the phase's arithmetic and the site's memory half give the
recorded precondition. The memory conjuncts are *assumed*; they are not
derivable from `PhaseState`, which carries no memory. -/
theorem stringBody_pre_of {m : Mem} {a : StringBodyArgs}
    (hq : a.quote < a.close) (hc : a.close ≤ a.n)
    (hg : StringBodyGeomPre a) (hm : StringBodyMemPre m a) : StringBodyPre m a := by
  obtain ⟨hp, hlen⟩ := hg
  exact ⟨hq, hc, hp, hlen, by omega, hm⟩

/-! ## `llzig_body_scan` -/

/-- The memory half of `BodyScanPre`: the whole chain (no arithmetic conjunct). -/
def BodyScanMemPre (m : Mem) (a : BodyScanArgs) : Prop :=
  m.readable ⟨a.p, a.n⟩ ∧
  m.writable ⟨a.nc, 8⟩ ∧
  m.writable ⟨a.sur, 8⟩ ∧
  Region.aligned ⟨a.nc, 8⟩ 8 ∧
  Region.aligned ⟨a.sur, 8⟩ 8 ∧
  pairwiseDisjoint [⟨a.nc, 8⟩, ⟨a.sur, 8⟩] ∧
  outside ⟨a.nc, 8⟩ [⟨a.p, a.n⟩] ∧
  outside ⟨a.sur, 8⟩ [⟨a.p, a.n⟩]

theorem bodyScan_pre_of {m : Mem} {a : BodyScanArgs}
    (hm : BodyScanMemPre m a) : BodyScanPre m a := hm

/-! ## `llzig_source_offset` -/

/-- The memory and expander-mapping half of `SourceOffsetPre`. -/
def SourceOffsetMemPre (m : Mem) (a : SourceOffsetArgs) : Prop :=
  m.readable ⟨a.b, a.close⟩ ∧
  (∀ i, i < a.decodedLen →
    a.quote + 1 ≤ a.sourceOf i ∧ a.sourceOf i < a.close)

theorem sourceOffset_pre_of {m : Mem} {a : SourceOffsetArgs}
    (hq : a.quote < a.close) (hc : a.close ≤ a.n)
    (hm : SourceOffsetMemPre m a) : SourceOffsetPre m a :=
  ⟨hq, hc, hm.1, hm.2⟩

/-! ## `llzig_validate_body` -/

/-- The memory, alignment and aliasing half of `ValidateBodyPre`: its tail after
the single arithmetic conjunct. -/
def ValidateBodyMemPre (m : Mem) (a : ValidateBodyArgs) : Prop :=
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
  outside ⟨a.xj, 8⟩ [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩] ∧
  outside ⟨a.reason, 4⟩ [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩, ⟨a.xj, 8⟩] ∧
  outside ⟨a.off, 8⟩ [⟨a.win, a.close⟩, ⟨a.xp, 4 * a.nxp⟩, ⟨a.xj, 8⟩]

theorem validateBody_pre_of {m : Mem} {a : ValidateBodyArgs}
    (hq : a.quote < a.close) (hm : ValidateBodyMemPre m a) :
    ValidateBodyPre m a := ⟨hq, hm⟩

/-! ## `llzig_gap_recover` -/

/-- The entry-array half of the gap site: the cursor addresses a readable entry
whose value is bounded by the input length and does not precede the scalar. -/
def GapRecoverEntryPre (m : Mem) (a : GapRecoverArgs) : Prop :=
  m.word32 (a.ix + 4 * a.k) ≤ a.n ∧ a.pos ≤ m.word32 (a.ix + 4 * a.k)

/-- The memory, alignment and aliasing half of `GapRecoverPre`. -/
def GapRecoverMemPre (m : Mem) (a : GapRecoverArgs) : Prop :=
  m.readable ⟨a.b, a.n⟩ ∧
  m.readable ⟨a.ix, 4 * a.ixLen⟩ ∧
  m.writable ⟨a.hasErr, 4⟩ ∧
  m.writable ⟨a.errOff, 8⟩ ∧
  Region.aligned ⟨a.hasErr, 4⟩ 4 ∧
  Region.aligned ⟨a.errOff, 8⟩ 8 ∧
  Region.aligned ⟨a.ix, 4 * a.ixLen⟩ 4 ∧
  pairwiseDisjoint [⟨a.hasErr, 4⟩, ⟨a.errOff, 8⟩] ∧
  outside ⟨a.hasErr, 4⟩ [⟨a.b, a.n⟩, ⟨a.ix, 4 * a.ixLen⟩] ∧
  outside ⟨a.errOff, 8⟩ [⟨a.b, a.n⟩, ⟨a.ix, 4 * a.ixLen⟩]

theorem gapRecover_pre_of {m : Mem} {a : GapRecoverArgs}
    (hpos : a.pos < a.n) (hnix : a.k < a.nix) (hkl : a.k < a.ixLen)
    (he : GapRecoverEntryPre m a) (hm : GapRecoverMemPre m a) :
    GapRecoverPre m a := by
  obtain ⟨hword, hle⟩ := he
  obtain ⟨hreadb, hreadix, hw1, hw2, ha1, ha2, ha3, hpd, ho1, ho2⟩ := hm
  exact ⟨hreadb, hpos, hnix, hkl, hreadix, hword, hle,
    hw1, hw2, ha1, ha2, ha3, hpd, ho1, ho2⟩

#print axioms tapePush_iff
#print axioms tapePush_extends
#print axioms stringBody_pre_of
#print axioms bodyScan_pre_of
#print axioms sourceOffset_pre_of
#print axioms validateBody_pre_of
#print axioms gapRecover_pre_of

end Zjson.ParserProof.Consume
