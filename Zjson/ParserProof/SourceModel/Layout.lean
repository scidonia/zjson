/-
Concrete allocation memory for the snapshot state, and the runtime layout
invariant.

`toMem` is the only bridge to T3's `Mem`: `readable` and `writable` are
existential permission predicates over the named allocation extents, so
containment, alignment and disjointness of contract regions follow from
allocation-level facts by monotonicity.  `WorldWF` records three groups of
fact: allocation facts (`covers`, `startAligned`, `sep`, `bIsDocOrWin`);
runtime data facts (`escapeSorted`, `escapeCursor`, `xjWord`, `xjBound`,
`epEntry`, `sourceOfInBody`, and the line 347 post `outnLeBody`), several of
which are the same predicates T3's preconditions name, held here as hypotheses
about the runtime state rather than derived from a C body; and phase/ABI scalar
bounds (`quoteLtClose`, `closeLeN`, the u32/u64 widths, `ixLenLtMax`,
`bytesBound`).  The correspondence of this snapshot state to the compiled
pinned C state is the residual assumption, not proved here.
-/
import Zjson.ParserProof.SourceModel.Ast
import Zjson.Externs.Contracts

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs

/-! ## Allocation extents and permissions -/

/-- The alignment the ABI gives a buffer's start and length. -/
def Buf.align : Buf → Nat
  | .xp | .ep | .reasonCell | .hasErr707 | .hasErr735 | .hasErr744 => 4
  | .xjCell | .outnCell | .errOffCell | .offCell | .at319 | .sur319 | .nc366 | .sur366
  | .at391 | .sur391 | .gapOff707 | .gapOff735 | .gapOff744 => 8
  | .win | .scratch | .doc => 1

/-- Whether the buffer is writable; the document window, both source buffers,
the escape table and the entry array are read-only. -/
def Buf.writable : Buf → Bool
  | .win | .xp | .ep | .doc => false
  | _ => true

/-- The minimum allocated length of a buffer or cell, as the pinned callers'
contracts require: the document window, the scratch destination, the escape
table, the entry array, the input, and the output cells. -/
def Buf.minLen (W : World) : Buf → Nat
  | .win => W.n + 31
  | .xp => 4 * W.nxp
  | .scratch => W.close - W.quote - 1 + 64
  | .ep => 4 * W.ixLen
  | .doc => W.n
  | .xjCell | .outnCell | .errOffCell | .offCell | .at319 | .sur319 | .nc366 | .sur366
  | .at391 | .sur391 | .gapOff707 | .gapOff735 | .gapOff744 => 8
  | .reasonCell | .hasErr707 | .hasErr735 | .hasErr744 => 4

/-- A byte map plus one allocation extent per named buffer or cell. -/
structure Layout where
  bytes : Nat → Nat
  ext : Buf → Region

/-- A region is readable when some allocation extent contains it. -/
def Layout.readable (L : Layout) (r : Region) : Prop :=
  ∃ b : Buf, Region.within (L.ext b) r

/-- A region is writable when some writable allocation extent contains it. -/
def Layout.writable (L : Layout) (r : Region) : Prop :=
  ∃ b : Buf, Buf.writable b = true ∧ Region.within (L.ext b) r

/-- The T3 memory of a layout: the byte map and the two permission predicates. -/
def toMem (L : Layout) : Mem :=
  { byte := L.bytes, readable := L.readable, writable := L.writable }

/-- The layout of a snapshot. -/
def World.layout (W : World) : Layout := { bytes := W.bytes, ext := W.ext }

/-- The T3 memory of a snapshot. -/
def World.mem (W : World) : Mem := toMem W.layout

/-! ## The required separation pairs

Only the separations the T3 `*MemPre`/`outside` clauses actually require.
`doc` and `win` may alias; the pinned `b` may be either; unrequired read-only
buffers may overlap.  Each constructor names one required pair of allocation
extents.
-/
inductive SepPair where
  | scratchWin | scratchXp
  | outnXj | outnErrOff | xjErrOff
  | outnScratch | outnWin | outnXp
  | xjScratch | xjWin | xjXp
  | errOffScratch | errOffWin | errOffXp
  | xjReason | xjOff | reasonOff
  | reasonWin | reasonXp | reasonXj
  | offWin | offXp | offXj
  | at319Sur | at319Win | sur319Win
  | nc366Sur | nc366Scratch | sur366Scratch
  | at391Sur | at391Win | at391Scratch | sur391Win | sur391Scratch
  | hasErr707GapOff | hasErr707Doc | hasErr707Win | hasErr707Ep
  | gapOff707Doc | gapOff707Win | gapOff707Ep
  | hasErr735GapOff | hasErr735Doc | hasErr735Win | hasErr735Ep
  | gapOff735Doc | gapOff735Win | gapOff735Ep
  | hasErr744GapOff | hasErr744Doc | hasErr744Win | hasErr744Ep
  | gapOff744Doc | gapOff744Win | gapOff744Ep
deriving Repr, DecidableEq, Inhabited

/-- The two allocation extents a required separation pair names. -/
def SepPair.regions (W : World) : SepPair → Region × Region
  | .scratchWin => (W.ext .scratch, W.ext .win)
  | .scratchXp => (W.ext .scratch, W.ext .xp)
  | .outnXj => (W.ext .outnCell, W.ext .xjCell)
  | .outnErrOff => (W.ext .outnCell, W.ext .errOffCell)
  | .xjErrOff => (W.ext .xjCell, W.ext .errOffCell)
  | .outnScratch => (W.ext .outnCell, W.ext .scratch)
  | .outnWin => (W.ext .outnCell, W.ext .win)
  | .outnXp => (W.ext .outnCell, W.ext .xp)
  | .xjScratch => (W.ext .xjCell, W.ext .scratch)
  | .xjWin => (W.ext .xjCell, W.ext .win)
  | .xjXp => (W.ext .xjCell, W.ext .xp)
  | .errOffScratch => (W.ext .errOffCell, W.ext .scratch)
  | .errOffWin => (W.ext .errOffCell, W.ext .win)
  | .errOffXp => (W.ext .errOffCell, W.ext .xp)
  | .xjReason => (W.ext .xjCell, W.ext .reasonCell)
  | .xjOff => (W.ext .xjCell, W.ext .offCell)
  | .reasonOff => (W.ext .reasonCell, W.ext .offCell)
  | .reasonWin => (W.ext .reasonCell, W.ext .win)
  | .reasonXp => (W.ext .reasonCell, W.ext .xp)
  | .reasonXj => (W.ext .reasonCell, W.ext .xjCell)
  | .offWin => (W.ext .offCell, W.ext .win)
  | .offXp => (W.ext .offCell, W.ext .xp)
  | .offXj => (W.ext .offCell, W.ext .xjCell)
  | .at319Sur => (W.ext .at319, W.ext .sur319)
  | .at319Win => (W.ext .at319, W.ext .win)
  | .sur319Win => (W.ext .sur319, W.ext .win)
  | .nc366Sur => (W.ext .nc366, W.ext .sur366)
  | .nc366Scratch => (W.ext .nc366, W.ext .scratch)
  | .sur366Scratch => (W.ext .sur366, W.ext .scratch)
  | .at391Sur => (W.ext .at391, W.ext .sur391)
  | .at391Win => (W.ext .at391, W.ext .win)
  | .at391Scratch => (W.ext .at391, W.ext .scratch)
  | .sur391Win => (W.ext .sur391, W.ext .win)
  | .sur391Scratch => (W.ext .sur391, W.ext .scratch)
  | .hasErr707GapOff => (W.ext .hasErr707, W.ext .gapOff707)
  | .hasErr707Doc => (W.ext .hasErr707, W.ext .doc)
  | .hasErr707Win => (W.ext .hasErr707, W.ext .win)
  | .hasErr707Ep => (W.ext .hasErr707, W.ext .ep)
  | .gapOff707Doc => (W.ext .gapOff707, W.ext .doc)
  | .gapOff707Win => (W.ext .gapOff707, W.ext .win)
  | .gapOff707Ep => (W.ext .gapOff707, W.ext .ep)
  | .hasErr735GapOff => (W.ext .hasErr735, W.ext .gapOff735)
  | .hasErr735Doc => (W.ext .hasErr735, W.ext .doc)
  | .hasErr735Win => (W.ext .hasErr735, W.ext .win)
  | .hasErr735Ep => (W.ext .hasErr735, W.ext .ep)
  | .gapOff735Doc => (W.ext .gapOff735, W.ext .doc)
  | .gapOff735Win => (W.ext .gapOff735, W.ext .win)
  | .gapOff735Ep => (W.ext .gapOff735, W.ext .ep)
  | .hasErr744GapOff => (W.ext .hasErr744, W.ext .gapOff744)
  | .hasErr744Doc => (W.ext .hasErr744, W.ext .doc)
  | .hasErr744Win => (W.ext .hasErr744, W.ext .win)
  | .hasErr744Ep => (W.ext .hasErr744, W.ext .ep)
  | .gapOff744Doc => (W.ext .gapOff744, W.ext .doc)
  | .gapOff744Win => (W.ext .gapOff744, W.ext .win)
  | .gapOff744Ep => (W.ext .gapOff744, W.ext .ep)

/-! ## `toMem` projections -/

theorem toMem_byte (L : Layout) : (toMem L).byte = L.bytes := rfl
#print axioms toMem_byte
theorem toMem_readable (L : Layout) (r : Region) :
    (toMem L).readable r ↔ L.readable r := Iff.rfl
#print axioms toMem_readable
theorem toMem_writable (L : Layout) (r : Region) :
    (toMem L).writable r ↔ L.writable r := Iff.rfl
#print axioms toMem_writable
attribute [simp] toMem_byte toMem_readable toMem_writable
theorem toMem_word32 (L : Layout) (a : Nat) :
    (toMem L).word32 a = Mem.word32 (toMem L) a := rfl
#print axioms toMem_word32
theorem toMem_word64 (L : Layout) (a : Nat) :
    (toMem L).word64 a = Mem.word64 (toMem L) a := rfl
#print axioms toMem_word64

/-! ## The runtime layout invariant -/

/-- The layout, data and ABI facts the pinned walk and its callers establish.
`covers`/`startAligned`/`sep`/`bIsDocOrWin` are the allocation facts;
`outnLeBody` is the line 347 form-2 post; the escape-table, cursor and entry
fields are the caller/expander obligations T3 names; the `u32`/`u64` bounds are
the ABI types. -/
structure WorldWF (W : World) : Prop where
  quoteLtClose : W.quote < W.close
  closeLeN : W.close ≤ W.n
  covers : ∀ b : Buf, Buf.minLen W b ≤ (W.ext b).len
  outnLeBody : W.outnValue ≤ W.close - W.quote - 1
  startAligned : ∀ b : Buf, Buf.align b ∣ (W.ext b).start
  sep : ∀ p : SepPair,
    Region.disjoint (SepPair.regions W p).1 (SepPair.regions W p).2
  bIsDocOrWin : W.bBase = (W.ext .doc).start ∨ W.bBase = (W.ext .win).start
  xjWord : (World.mem W).word64 (W.ext .xjCell).start = W.xjValue
  xjBound : W.xjValue ≤ W.nxp
  escapeSorted : EscapeTableSorted (World.mem W) (W.ext .xp).start W.nxp
  escapeCursor : ∀ k, W.xjValue ≤ k → k < W.nxp →
    W.quote + 1 ≤ (World.mem W).word32 ((W.ext .xp).start + 4 * k)
  epEntry : (World.mem W).word32 ((W.ext .ep).start + 4 * W.k) ≤ W.n ∧
    W.p ≤ (World.mem W).word32 ((W.ext .ep).start + 4 * W.k)
  sourceOfInBody : ∀ i, i < W.outnValue →
    W.quote + 1 ≤ W.sourceOf i ∧ W.sourceOf i < W.close
  u32Quote : W.quote < 2 ^ 32
  u32Close : W.close < 2 ^ 32
  u64N : W.n < 2 ^ 64
  u64Nxp : W.nxp < 2 ^ 64
  u64P : W.p < 2 ^ 64
  u64Outn : W.outnValue < 2 ^ 64
  u64NoncharAt : W.noncharAt < 2 ^ 64
  ixLenLtMax : W.ixLen < 18446744073709551615
  bytesBound : ∀ i, W.bytes i < 256

/-! ## Containment, alignment, disjointness -/

theorem readable_of_within {L : Layout} {b : Buf} {r : Region}
    (h : Region.within (L.ext b) r) : (toMem L).readable r := ⟨b, h⟩
#print axioms readable_of_within

theorem writable_of_within {L : Layout} {b : Buf} {r : Region}
    (hb : Buf.writable b = true) (h : Region.within (L.ext b) r) :
    (toMem L).writable r := ⟨b, hb, h⟩
#print axioms writable_of_within

theorem aligned_of_dvd {start len k : Nat} (hs : k ∣ start) (hl : k ∣ len) :
    Region.aligned ⟨start, len⟩ k := ⟨hs, hl⟩
#print axioms aligned_of_dvd

theorem within_of_minLen {W : World} (h : WorldWF W) {b : Buf} {r : Region}
    (hstart : (W.ext b).start ≤ r.start)
    (hend : r.end ≤ (W.ext b).start + Buf.minLen W b) :
    Region.within (W.ext b) r := by
  refine ⟨hstart, ?_⟩
  have hcov := h.covers b
  unfold Region.end at *
  omega
#print axioms within_of_minLen

theorem disjoint_of_within {a b ra rb : Region}
    (hd : Region.disjoint a b) (ha : Region.within a ra) (hb : Region.within b rb) :
    Region.disjoint ra rb := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold Region.disjoint Region.end at *
  omega
#print axioms disjoint_of_within

theorem disjoint_of_within_left {a b rb : Region}
    (hd : Region.disjoint a b) (hb : Region.within b rb) :
    Region.disjoint a rb := by
  obtain ⟨hb1, hb2⟩ := hb
  unfold Region.disjoint Region.end at *
  omega
#print axioms disjoint_of_within_left

theorem disjoint_of_within_right {a b ra : Region}
    (hd : Region.disjoint a b) (ha : Region.within a ra) :
    Region.disjoint ra b := by
  obtain ⟨ha1, ha2⟩ := ha
  unfold Region.disjoint Region.end at *
  omega
#print axioms disjoint_of_within_right

theorem outside_of_forall {r : Region} {rs : List Region}
    (h : ∀ s, s ∈ rs → Region.disjoint r s) : outside r rs := h
#print axioms outside_of_forall

theorem pairwiseDisjoint_cons {r : Region} {rs : List Region}
    (hout : outside r rs) (hrest : pairwiseDisjoint rs) :
    pairwiseDisjoint (r :: rs) := ⟨hout, hrest⟩
#print axioms pairwiseDisjoint_cons

theorem lt_u64max_of_lt_ixLen {W : World} (h : WorldWF W)
    {k : Nat} (hk : k < W.ixLen) : k < 18446744073709551615 := by
  have := h.ixLenLtMax
  omega
#print axioms lt_u64max_of_lt_ixLen

end Zjson.ParserProof.SourceModel
