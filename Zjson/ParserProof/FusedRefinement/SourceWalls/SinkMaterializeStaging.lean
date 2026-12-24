/-
Staged geometry, allocation and staging contract for `sink.materializeWith`
(`python/src/zigolean_sink.zig:756-934`).

The source allocates one byte buffer of
`(ep_words + xp_words) * 4 + ent_words * 8 + scratch_bytes + window_bytes + 32`
bytes, then places the `ent` (`u64`), `ep` (`u32`), `xp` (`u32`), walk scratch
and padded window regions in that order, aligning each base to sixteen bytes
where the source does.  The window has a three-byte zero prefix, the document
body and a 128-byte zero suffix.

This module mirrors that geometry, the allocator boundary over `LocalAlloc`,
the three staging statements (`@memset` prefix, `@memset` suffix, `@memcpy`
body), and the deferred `rawFree` release.  The proof bodies are deferred to
the proof wave.
-/
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.MemoryBridge.LocalAlloc
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.MemoryBridge.FusedDomContracts

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source constants and staged geometry -/

/-- `TAPE_INPUT_BOUND` from `zigolean_sink.zig:59`. -/
def sinkInputBound : Nat := (2 ^ 30) - 1

/-- `max_input`, the record's thirty-bit span bound (`zigolean_sink.zig:64`). -/
def sinkMaxInput : Nat := sinkInputBound

/-- The source depth limit (`zigolean_sink.zig:65`). -/
def sinkStagingMaxDepth : Nat := 1024

/-- The source token limit (`zigolean_sink.zig:69`). -/
def sinkMaxTokens : Nat := sinkInputBound

/-- `us_slack`, the decoder's scratch slack (`zigolean_sink.zig:115`). -/
def sinkUsSlack : Nat := 64

/-- `pad_before`, the zero prefix of the staged window (`zigolean_sink.zig:117`). -/
def sinkPadBefore : Nat := 3

/-- `pad_after`, the zero suffix of the staged window (`zigolean_sink.zig:118`). -/
def sinkPadAfter : Nat := 128

/-- `flat_sentinels`, the entry-table sentinel slots (`zigolean_sink.zig:123`). -/
def sinkFlatSentinels : Nat := 8

/-- `const nblk = (n + 63) >> 6`. -/
def sinkNblk (n : Nat) : Nat := (n + 63) / 64

/-- `ep_words = nblk * 64 + 8`. -/
def sinkEpWords (n : Nat) : Nat := sinkNblk n * 64 + 8

/-- `xp_words = nblk * 64 + 72`. -/
def sinkXpWords (n : Nat) : Nat := sinkNblk n * 64 + 72

/-- `ent_words = nblk + 8`. -/
def sinkEntWords (n : Nat) : Nat := sinkNblk n + 8

/-- `scratch_bytes = n + us_slack`. -/
def sinkScratchBytes (n : Nat) : Nat := n + 64

/-- `window_bytes = pad_before + n + pad_after`. -/
def sinkWindowBytes (n : Nat) : Nat := 3 + n + 128

/-- The total allocation size, including the `+32` alignment slop. -/
def sinkStagingBytes (n : Nat) : Nat :=
  (sinkEpWords n + sinkXpWords n) * 4 + sinkEntWords n * 8 +
    sinkScratchBytes n + sinkWindowBytes n + 32

/-- Round a modeled address up to a sixteen-byte boundary. -/
def sinkAlign16 (x : Nat) : Nat := ((x + 15) / 16) * 16

/-- The modeled byte address of an M1 pointer: the packed
allocation-identity/offset address convention used by the Z0 pointer codec. -/
def sinkPtrAddr (p : Ptr) : Nat := p.prov.id * 2 ^ 32 + p.offset

/-- A canonical zero-address, sixteen-byte-aligned base pointer for concrete
layout witnesses and the base-aligned geometry theorem. -/
def sinkBaseRaw : Ptr :=
  { prov := { id := 0, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

/-- The five staged region offsets relative to the allocation base address. -/
structure SinkRegionLayout where
  entOff : Nat
  epOff : Nat
  xpOff : Nat
  scratchOff : Nat
  windowOff : Nat
deriving Repr, DecidableEq

/-- The source's aligned placement: align before `ent`, then after `ent` and
after `ep`; `scratch` follows `xp` and `window` follows `scratch`. -/
def sinkRegionLayout (raw : Ptr) (n : Nat) : SinkRegionLayout :=
  let base := sinkPtrAddr raw
  let entAddr := sinkAlign16 base
  let epAddr := sinkAlign16 (entAddr + sinkEntWords n * 8)
  let xpAddr := sinkAlign16 (epAddr + sinkEpWords n * 4)
  let entOff := entAddr - base
  let epOff := epAddr - base
  let xpOff := xpAddr - base
  let scratchOff := xpOff + sinkXpWords n * 4
  let windowOff := scratchOff + sinkScratchBytes n
  { entOff := entOff, epOff := epOff, xpOff := xpOff,
    scratchOff := scratchOff, windowOff := windowOff }

/-! ## Document bytes, staging cell operations, and window view -/

/-- The source document bytes `doc[i]` as read through the M1 cell bytes. -/
def sinkDocumentBytes (doc : Ptr) (m : Mem) : Nat → UInt8 :=
  fun i =>
    match m.cells doc.prov.id with
    | some c => c.bytes (doc.offset + i * doc.width)
    | none => 0

/-- The canonical staged window view: three zero pad bytes, the document body,
and the 128-byte zero suffix. -/
def sinkStagedWindowView (document : Nat → UInt8) (n k : Nat) : UInt8 :=
  if k < sinkPadBefore then 0
  else if k < sinkPadBefore + n then document (k - sinkPadBefore)
  else if k < sinkPadBefore + n + sinkPadAfter then 0
  else 0

/-- `@memset(cell[start..stop], v)` on an allocated M1 cell. -/
def sinkCellMemset (c : Cell) (start stop : Nat) (v : UInt8) : Cell :=
  { c with
    bytes := fun k => if start ≤ k ∧ k < stop then v else c.bytes k
    init := fun k => if start ≤ k ∧ k < stop then true else c.init k }

/-- `@memcpy(cell[dstStart..dstStart+len], src[srcStart..])` on an M1 cell. -/
def sinkCellMemcpy (c : Cell) (src : Nat → UInt8)
    (dstStart srcStart len : Nat) : Cell :=
  { c with
    bytes := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then
        src (srcStart + (k - dstStart))
      else c.bytes k
    init := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then true else c.init k }

/-- The cell after the source's three staging statements in order: prefix
memset, suffix memset, document memcpy. -/
def sinkStagedCell (pbytes : Nat → UInt8) (n : Nat)
    (L : SinkRegionLayout) (c : Cell) : Cell :=
  let afterPrefix :=
    sinkCellMemset c L.windowOff (L.windowOff + sinkPadBefore) 0
  let afterSuffix :=
    sinkCellMemset afterPrefix (L.windowOff + sinkPadBefore + n)
      (L.windowOff + sinkWindowBytes n) 0
  sinkCellMemcpy afterSuffix pbytes (L.windowOff + sinkPadBefore) 0 n

/-- Apply the staged window write to the freshly allocated cell. -/
def sinkStageWindow (raw : Ptr) (n : Nat) (pbytes : Nat → UInt8)
    (m : Mem) : Mem :=
  match m.cells raw.prov.id with
  | some c =>
      m.setCell raw.prov.id
        (sinkStagedCell pbytes n (sinkRegionLayout raw n) c)
  | none => m

/-- The source allocation/staging slice after the length and BOM checks:
overflow or allocation failure returns `error.NoMemory`; success stages the
padded window into the fresh cell and returns the allocation pointer and
staged memory. -/
def sinkStagingStep (A : AllocOp) (m : Mem) (doc : Ptr) (n : Nat) :
    Except Fail (Ptr × Mem) :=
  if sinkStagingBytes n > maxUsize then
    .error .noMemory
  else
    match A.alloc m (sinkStagingBytes n) with
    | none => .error .noMemory
    | some (raw, m1) =>
        .ok (raw, sinkStageWindow raw n (sinkDocumentBytes doc m) m1)

/-- The deferred `free(raw)` on the staging step's exit: a failure leaves the
incoming memory untouched, and a success frees the fresh cell. -/
def sinkStagingExit (r : Except Fail (Ptr × Mem)) (m : Mem) : Mem :=
  match r with
  | .error _ => m
  | .ok (p, m') => rawFree m' p

/-! ## Local arithmetic, layout, and staging lemmas -/

private theorem sinkAlign16_mod (x : Nat) : sinkAlign16 x % 16 = 0 := by
  unfold sinkAlign16
  exact Nat.mod_eq_zero_of_dvd ⟨(x + 15) / 16, by rw [Nat.mul_comm]⟩

private theorem sinkAlign16_ge (x : Nat) : x ≤ sinkAlign16 x := by
  unfold sinkAlign16
  have hdm := Nat.div_add_mod (x + 15) 16
  have hmod := Nat.mod_lt (x + 15) (by decide : 0 < 16)
  omega

private theorem sinkAlign16_le_add (x : Nat) : sinkAlign16 x ≤ x + 15 := by
  unfold sinkAlign16
  have hdm := Nat.div_add_mod (x + 15) 16
  omega

private theorem sinkAlign16_mul16 (q : Nat) : sinkAlign16 (16 * q) = 16 * q := by
  unfold sinkAlign16
  have hmod : (16 * q + 15) % 16 = 15 := by
    rw [show 16 * q + 15 = 15 + 16 * q by omega,
      Nat.add_mul_mod_self_left 15 16 q,
      Nat.mod_eq_of_lt (by decide : 15 < 16)]
  have hdm := Nat.div_add_mod (16 * q + 15) 16
  rw [hmod] at hdm
  have hdiv : (16 * q + 15) / 16 = q := by omega
  rw [hdiv]
  omega

private theorem sinkAlign16_add_mul16 (x q : Nat) :
    sinkAlign16 (sinkAlign16 x + 16 * q) =
      sinkAlign16 x + 16 * q := by
  have hk : ∃ k, sinkAlign16 x = 16 * k := by
    refine ⟨(x + 15) / 16, ?_⟩
    unfold sinkAlign16
    rw [Nat.mul_comm]
  obtain ⟨k, hk⟩ := hk
  rw [hk, ← Nat.mul_add]
  exact sinkAlign16_mul16 (k + q)

private theorem add_mul16_mod16 {x q : Nat} (hx : x % 16 = 0) :
    (x + 16 * q) % 16 = 0 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hx
  rw [hk, ← Nat.mul_add]
  exact Nat.mod_eq_zero_of_dvd ⟨k + q, rfl⟩

private theorem sinkEpWords_mul4 (n : Nat) :
    sinkEpWords n * 4 = 16 * (sinkNblk n * 16 + 2) := by
  simp only [sinkEpWords]
  omega

private theorem sinkXpWords_mul4 (n : Nat) :
    sinkXpWords n * 4 = 16 * (sinkNblk n * 16 + 18) := by
  simp only [sinkXpWords]
  omega

private theorem sinkNblk_bound (n : Nat) (hbound : n ≤ (2 ^ 30) - 1) :
    sinkNblk n ≤ 16777216 := by
  unfold sinkNblk
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 64)]
  have hs : (2 ^ 30) - 1 = 1073741823 := by decide
  have hb : n ≤ 1073741823 := by simpa [hs] using hbound
  omega

private theorem sinkArithBounds (n : Nat) (hbound : n ≤ (2 ^ 30) - 1) :
    sinkStagingBytes n < 2 ^ 64 ∧
    sinkStagingBytes n ≤ maxUsize ∧
    sinkNblk n < 2 ^ 64 ∧
    sinkEpWords n < 2 ^ 64 ∧
    sinkXpWords n < 2 ^ 64 ∧
    sinkEntWords n < 2 ^ 64 ∧
    sinkScratchBytes n < 2 ^ 64 ∧
    sinkWindowBytes n < 2 ^ 64 := by
  have hs : (2 ^ 30) - 1 = 1073741823 := by decide
  have hb : n ≤ 1073741823 := by simpa [hs] using hbound
  have hblk : sinkNblk n ≤ 16777216 := sinkNblk_bound n hbound
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  simp only [sinkStagingBytes, sinkEpWords, sinkXpWords, sinkEntWords,
    sinkScratchBytes, sinkWindowBytes, maxUsize]
  rw [h64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem sinkBasePtrAddr_zero : sinkPtrAddr sinkBaseRaw = 0 := by
  simp [sinkPtrAddr, sinkBaseRaw]

private theorem sinkAlign16_zero : sinkAlign16 0 = 0 := by
  simpa using sinkAlign16_mul16 0

private theorem sinkRegionLayout_base_form (n : Nat) :
    (sinkRegionLayout sinkBaseRaw n).entOff = 0 ∧
    (sinkRegionLayout sinkBaseRaw n).epOff =
      sinkAlign16 (sinkEntWords n * 8) ∧
    (sinkRegionLayout sinkBaseRaw n).xpOff =
      sinkAlign16 (sinkAlign16 (sinkEntWords n * 8) + sinkEpWords n * 4) ∧
    (sinkRegionLayout sinkBaseRaw n).scratchOff =
      (sinkRegionLayout sinkBaseRaw n).xpOff + sinkXpWords n * 4 ∧
    (sinkRegionLayout sinkBaseRaw n).windowOff =
      (sinkRegionLayout sinkBaseRaw n).scratchOff + sinkScratchBytes n := by
  have hbase : sinkPtrAddr sinkBaseRaw = 0 := sinkBasePtrAddr_zero
  have hzero : sinkAlign16 0 = 0 := sinkAlign16_zero
  simp [sinkRegionLayout, hbase, hzero]

private theorem sinkStagedCell_fields (pbytes : Nat → UInt8) (n : Nat)
    (L : SinkRegionLayout) (c : Cell) :
    (sinkStagedCell pbytes n L c).gen = c.gen ∧
    (sinkStagedCell pbytes n L c).extent = c.extent ∧
    (sinkStagedCell pbytes n L c).owner = c.owner ∧
    (sinkStagedCell pbytes n L c).refs = c.refs ∧
    (sinkStagedCell pbytes n L c).borrows = c.borrows := by
  simp [sinkStagedCell, sinkCellMemset, sinkCellMemcpy]

private theorem sinkStagedCell_bytes_window (pbytes : Nat → UInt8) (n : Nat)
    (L : SinkRegionLayout) (c : Cell) (k : Nat)
    (hk : k < sinkWindowBytes n) :
    (sinkStagedCell pbytes n L c).bytes (L.windowOff + k) =
      sinkStagedWindowView pbytes n k := by
  unfold sinkStagedWindowView
  by_cases h1 : k < sinkPadBefore
  · have hmem : ¬ (L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkPadBefore + n) := by
      omega
    have hsuf : ¬ (L.windowOff + sinkPadBefore + n ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkWindowBytes n) := by
      omega
    have hpre : L.windowOff ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkPadBefore := by
      constructor <;> omega
    simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
    rw [if_neg hmem, if_neg hsuf, if_pos hpre, if_pos h1]
  · by_cases h2 : k < sinkPadBefore + n
    · have hmem : L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkPadBefore + n := by
        constructor <;> omega
      have hsub : L.windowOff + k - (L.windowOff + sinkPadBefore) =
          k - sinkPadBefore := by
        have hle := hmem.1
        omega
      simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
      rw [if_pos hmem]
      simp only [Nat.zero_add, hsub]
      rw [if_neg h1, if_pos h2]
    · have h3 : k < sinkPadBefore + n + sinkPadAfter := by
        simpa [sinkWindowBytes, sinkPadBefore, sinkPadAfter] using hk
      have hmem : ¬ (L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkPadBefore + n) := by
        omega
      have hsuf : L.windowOff + sinkPadBefore + n ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkWindowBytes n := by
        constructor <;> omega
      simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
      rw [if_neg hmem, if_pos hsuf, if_neg h1, if_neg h2, if_pos h3]

private theorem sinkStagedCell_init_window (pbytes : Nat → UInt8) (n : Nat)
    (L : SinkRegionLayout) (c : Cell) (k : Nat)
    (hk : k < sinkWindowBytes n) :
    (sinkStagedCell pbytes n L c).init (L.windowOff + k) = true := by
  by_cases h1 : k < sinkPadBefore
  · have hmem : ¬ (L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkPadBefore + n) := by
      omega
    have hsuf : ¬ (L.windowOff + sinkPadBefore + n ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkWindowBytes n) := by
      omega
    have hpre : L.windowOff ≤ L.windowOff + k ∧
        L.windowOff + k < L.windowOff + sinkPadBefore := by
      constructor <;> omega
    simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
    rw [if_neg hmem, if_neg hsuf, if_pos hpre]
  · by_cases h2 : k < sinkPadBefore + n
    · have hmem : L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkPadBefore + n := by
        constructor <;> omega
      simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
      rw [if_pos hmem]
    · have hmem : ¬ (L.windowOff + sinkPadBefore ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkPadBefore + n) := by
        omega
      have hsuf : L.windowOff + sinkPadBefore + n ≤ L.windowOff + k ∧
          L.windowOff + k < L.windowOff + sinkWindowBytes n := by
        constructor <;> omega
      simp only [sinkStagedCell, sinkCellMemcpy, sinkCellMemset]
      rw [if_neg hmem, if_pos hsuf]

/-! ## Layout theorem -/

/-- Under the source input bound, the staged geometry stays in `usize`,
the allocation size is exact and below `2 ^ 64`, the aligned region bases are
sixteen-byte aligned, and the five regions are disjoint and in bounds. -/
theorem sinkMaterializeStaging_layout (n : Nat) (hn : n < 2 ^ 64)
    (hbound : n ≤ (2 ^ 30) - 1) :
    let raw := sinkBaseRaw
    let L := sinkRegionLayout raw n
    sinkStagingBytes n < 2 ^ 64 ∧
    sinkStagingBytes n ≤ maxUsize ∧
    (sinkStagingBytes n > maxUsize ↔ False) ∧
    sinkNblk n < 2 ^ 64 ∧
    sinkEpWords n < 2 ^ 64 ∧
    sinkXpWords n < 2 ^ 64 ∧
    sinkEntWords n < 2 ^ 64 ∧
    sinkScratchBytes n < 2 ^ 64 ∧
    sinkWindowBytes n < 2 ^ 64 ∧
    L.entOff = 0 ∧
    L.epOff = sinkAlign16 (sinkEntWords n * 8) ∧
    L.xpOff = L.epOff + sinkEpWords n * 4 ∧
    L.scratchOff = L.xpOff + sinkXpWords n * 4 ∧
    L.windowOff = L.scratchOff + sinkScratchBytes n ∧
    L.entOff % 16 = 0 ∧
    L.epOff % 16 = 0 ∧
    L.xpOff % 16 = 0 ∧
    L.scratchOff % 16 = 0 ∧
    (sinkPtrAddr raw + L.entOff) % 16 = 0 ∧
    (sinkPtrAddr raw + L.epOff) % 16 = 0 ∧
    (sinkPtrAddr raw + L.xpOff) % 16 = 0 ∧
    L.entOff + sinkEntWords n * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords n * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords n * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes n = L.windowOff ∧
    L.windowOff + sinkWindowBytes n ≤ sinkStagingBytes n ∧
    L.entOff < sinkStagingBytes n ∧
    L.epOff < sinkStagingBytes n ∧
    L.xpOff < sinkStagingBytes n ∧
    L.scratchOff < sinkStagingBytes n ∧
    L.windowOff < sinkStagingBytes n := by
  dsimp only
  obtain ⟨hstage64, hstageMax, hblk64, hep64, hxp64, hent64, hscr64, hwin64⟩ :=
    sinkArithBounds n hbound
  obtain ⟨hLent, hLep, hLxpRaw, hLscratchDef, hLwindowDef⟩ :=
    sinkRegionLayout_base_form n
  have hepMul : sinkEpWords n * 4 = 16 * (sinkNblk n * 16 + 2) :=
    sinkEpWords_mul4 n
  have hxpMul : sinkXpWords n * 4 = 16 * (sinkNblk n * 16 + 18) :=
    sinkXpWords_mul4 n
  have hLxpAlign : (sinkRegionLayout sinkBaseRaw n).xpOff =
      sinkAlign16 (sinkEntWords n * 8) + sinkEpWords n * 4 := by
    rw [hLxpRaw, hepMul]
    exact sinkAlign16_add_mul16 (sinkEntWords n * 8)
      (sinkNblk n * 16 + 2)
  have hLxp : (sinkRegionLayout sinkBaseRaw n).xpOff =
      (sinkRegionLayout sinkBaseRaw n).epOff + sinkEpWords n * 4 :=
    hLxpAlign.trans (congrArg (fun z => z + sinkEpWords n * 4) hLep.symm)
  have hentMod : (sinkRegionLayout sinkBaseRaw n).entOff % 16 = 0 := by
    rw [hLent]
  have hepMod : (sinkRegionLayout sinkBaseRaw n).epOff % 16 = 0 := by
    rw [hLep]
    exact sinkAlign16_mod _
  have hxpMod : (sinkRegionLayout sinkBaseRaw n).xpOff % 16 = 0 := by
    rw [hLxpRaw]
    exact sinkAlign16_mod _
  have hscratchMod : (sinkRegionLayout sinkBaseRaw n).scratchOff % 16 = 0 := by
    rw [hLscratchDef, hxpMul]
    exact add_mul16_mod16 hxpMod
  have hbase : sinkPtrAddr sinkBaseRaw = 0 := sinkBasePtrAddr_zero
  have hbaseEntMod :
      (sinkPtrAddr sinkBaseRaw +
        (sinkRegionLayout sinkBaseRaw n).entOff) % 16 = 0 := by
    simpa [hbase, hLent] using hentMod
  have hbaseEpMod :
      (sinkPtrAddr sinkBaseRaw +
        (sinkRegionLayout sinkBaseRaw n).epOff) % 16 = 0 := by
    simpa [hbase] using hepMod
  have hbaseXpMod :
      (sinkPtrAddr sinkBaseRaw +
        (sinkRegionLayout sinkBaseRaw n).xpOff) % 16 = 0 := by
    simpa [hbase] using hxpMod
  have hentDisjoint :
      (sinkRegionLayout sinkBaseRaw n).entOff + sinkEntWords n * 8 ≤
        (sinkRegionLayout sinkBaseRaw n).epOff := by
    rw [hLent, hLep]
    simpa using sinkAlign16_ge (sinkEntWords n * 8)
  have hepDisjoint :
      (sinkRegionLayout sinkBaseRaw n).epOff + sinkEpWords n * 4 ≤
        (sinkRegionLayout sinkBaseRaw n).xpOff := by
    rw [hLxp]
    exact Nat.le_refl _
  have hxpScratch :
      (sinkRegionLayout sinkBaseRaw n).xpOff + sinkXpWords n * 4 =
        (sinkRegionLayout sinkBaseRaw n).scratchOff := hLscratchDef.symm
  have hscratchWindow :
      (sinkRegionLayout sinkBaseRaw n).scratchOff + sinkScratchBytes n =
        (sinkRegionLayout sinkBaseRaw n).windowOff := hLwindowDef.symm
  have hepLe :
      (sinkRegionLayout sinkBaseRaw n).epOff ≤ sinkEntWords n * 8 + 15 := by
    rw [hLep]
    exact sinkAlign16_le_add _
  have hwindowEq :
      (sinkRegionLayout sinkBaseRaw n).windowOff =
        (sinkRegionLayout sinkBaseRaw n).epOff + sinkEpWords n * 4 +
          sinkXpWords n * 4 + sinkScratchBytes n := by
    rw [hLwindowDef, hLscratchDef, hLxp]
  have hwindowLe :
      (sinkRegionLayout sinkBaseRaw n).windowOff + sinkWindowBytes n ≤
        sinkStagingBytes n := by
    rw [hwindowEq]
    simp only [sinkStagingBytes, Nat.add_mul]
    omega
  have hwindowPos : 0 < sinkWindowBytes n := by
    simp only [sinkWindowBytes]
    omega
  have hscratchPos : 0 < sinkScratchBytes n := by
    simp only [sinkScratchBytes]
    omega
  have hxpMulPos : 0 < sinkXpWords n * 4 := by
    simp only [sinkXpWords]
    omega
  have hepMulPos : 0 < sinkEpWords n * 4 := by
    simp only [sinkEpWords]
    omega
  have hstagePos : 0 < sinkStagingBytes n := by omega
  have hwindowLt :
      (sinkRegionLayout sinkBaseRaw n).windowOff < sinkStagingBytes n := by
    omega
  have hscratchLt :
      (sinkRegionLayout sinkBaseRaw n).scratchOff < sinkStagingBytes n := by
    omega
  have hxpLt :
      (sinkRegionLayout sinkBaseRaw n).xpOff < sinkStagingBytes n := by
    omega
  have hepLt :
      (sinkRegionLayout sinkBaseRaw n).epOff < sinkStagingBytes n := by
    omega
  have hentLt :
      (sinkRegionLayout sinkBaseRaw n).entOff < sinkStagingBytes n := by
    rw [hLent]
    exact hstagePos
  have hnotGt : (sinkStagingBytes n > maxUsize ↔ False) := by
    constructor
    · intro hgt
      omega
    · intro hf
      exact False.elim hf
  exact ⟨hstage64, hstageMax, hnotGt, hblk64, hep64, hxp64, hent64,
    hscr64, hwin64, hLent, hLep, hLxp, hLscratchDef, hLwindowDef,
    hentMod, hepMod, hxpMod, hscratchMod, hbaseEntMod, hbaseEpMod,
    hbaseXpMod, hentDisjoint, hepDisjoint, hxpScratch, hscratchWindow,
    hwindowLe, hentLt, hepLt, hxpLt, hscratchLt, hwindowLt⟩

/-! ## Allocation, staging, and deferred-free contract -/

/-- The contract predicate of one staging step: on failure the only failure is
`NoMemory`; on success the fresh allocation has extent `sinkStagingBytes n`
with the exact source cell fields, the window holds `sinkStagedWindowView`,
the document cell is unchanged, M1 well-formedness is preserved, and the
deferred `rawFree` releases the fresh cell while framing every other cell. -/
def SinkStagingResultContract (m : Mem) (doc : Ptr) (n : Nat)
    (r : Except Fail (Ptr × Mem)) : Prop :=
  match r with
  | .error e => e = .noMemory
  | .ok (raw, m') =>
      let L := sinkRegionLayout raw n
      let document := sinkDocumentBytes doc m
      raw.offset = 0 ∧ raw.width = 1 ∧ raw.isConst = false ∧
      raw.borrowed = false ∧
      m'.WF ∧
      (∃ c : Cell,
        m'.cells raw.prov.id = some c ∧
        c.gen = raw.prov.gen ∧
        c.owner = .zig ∧
        c.extent = sinkStagingBytes n ∧
        c.refs = 0 ∧ c.borrows = 0 ∧
        (∀ k, k < sinkWindowBytes n →
          c.bytes (L.windowOff + k) = sinkStagedWindowView document n k ∧
          c.init (L.windowOff + k) = true) ∧
        (∀ k, k < sinkPadBefore →
          c.bytes (L.windowOff + k) = 0) ∧
        (∀ k, k < n →
          c.bytes (L.windowOff + sinkPadBefore + k) = document k ∧
          c.init (L.windowOff + sinkPadBefore + k) = true) ∧
        (∀ k, k < sinkPadAfter →
          c.bytes (L.windowOff + sinkPadBefore + n + k) = 0)) ∧
      m'.cells doc.prov.id = m.cells doc.prov.id ∧
      (rawFree m' raw).cells raw.prov.id = none ∧
      (∀ id : AllocId, id ≠ raw.prov.id →
        (rawFree m' raw).cells id = m'.cells id) ∧
      sinkStagingExit r m = rawFree m' raw

/-- The allocator boundary, staging content, document preservation, M1
well-formedness and deferred-release contract of `sinkStagingStep` under the
local allocator admissibility assumption and a live document. -/
theorem sinkMaterializeStaging_contract {A : AllocOp} (hA : A.Admissible)
    (m : Mem) (hwf : m.WF) (doc : Ptr) (hdocLive : doc.Live m)
    (n : Nat) (hn : n < 2 ^ 64) (hbound : n ≤ (2 ^ 30) - 1)
    (hdoc : ∀ i, i < n → doc.Readable m i) :
    ∀ (r : Except Fail (Ptr × Mem)),
      sinkStagingStep A m doc n = r →
      SinkStagingResultContract m doc n r := by
  intro r hr
  have hle : sinkStagingBytes n ≤ maxUsize := (sinkArithBounds n hbound).2.1
  have hnot : ¬ sinkStagingBytes n > maxUsize := by omega
  unfold sinkStagingStep at hr
  rw [if_neg hnot] at hr
  cases halloc : A.alloc m (sinkStagingBytes n) with
  | none =>
      simp only [halloc] at hr
      rw [← hr]
      rfl
  | some pm =>
      cases pm with
      | mk raw m1 =>
          simp only [halloc] at hr
          obtain ⟨hm1wf, hro, hrw, hrc, hrb, hfresh, hcell0, hother,
            hgens, hgenso⟩ :=
            hA m (sinkStagingBytes n) raw m1 hwf halloc
          obtain ⟨c0, hc0cell, hc0gen, hc0own, hc0ext, hc0refs, hc0bor⟩ :=
            hcell0
          let document : Nat → UInt8 := sinkDocumentBytes doc m
          let L : SinkRegionLayout := sinkRegionLayout raw n
          let c' : Cell := sinkStagedCell document n L c0
          let m' : Mem := m1.setCell raw.prov.id c'
          have hm' : sinkStageWindow raw n (sinkDocumentBytes doc m) m1 = m' := by
            simp [sinkStageWindow, hc0cell, m', c', L, document]
          rw [← hr, hm']
          unfold SinkStagingResultContract
          dsimp only
          have hc'fields := sinkStagedCell_fields document n L c0
          have hc'gen0 : c'.gen = c0.gen := hc'fields.1
          have hc'ext0 : c'.extent = c0.extent := hc'fields.2.1
          have hc'own0 : c'.owner = c0.owner := hc'fields.2.2.1
          have hc'refs0 : c'.refs = c0.refs := hc'fields.2.2.2.1
          have hc'bor0 : c'.borrows = c0.borrows := hc'fields.2.2.2.2
          have hm'wf : m'.WF := Mem.setCell_wf hm1wf hc0cell hc'gen0
          have hcell_m' : m'.cells raw.prov.id = some c' := by
            change (m1.setCell raw.prov.id c').cells raw.prov.id = some c'
            simp [Mem.setCell]
          have hc'gen : c'.gen = raw.prov.gen := by rw [hc'gen0, hc0gen]
          have hc'own : c'.owner = .zig := by rw [hc'own0, hc0own]
          have hc'ext : c'.extent = sinkStagingBytes n := by
            rw [hc'ext0, hc0ext]
          have hc'refs : c'.refs = 0 := by rw [hc'refs0, hc0refs]
          have hc'bor : c'.borrows = 0 := by rw [hc'bor0, hc0bor]
          have hdocNe : doc.prov.id ≠ raw.prov.id := by
            obtain ⟨cd, hcd, hcdgen⟩ := hdocLive
            intro hid
            rw [hid] at hcd
            rw [hfresh] at hcd
            cases hcd
          have hdocCells : m'.cells doc.prov.id = m.cells doc.prov.id := by
            change (m1.setCell raw.prov.id c').cells doc.prov.id =
              m.cells doc.prov.id
            simp only [Mem.setCell]
            rw [if_neg hdocNe]
            exact hother doc.prov.id hdocNe
          obtain ⟨hfreeEq, hrawfreeEq⟩ := rawFree_of_cell
            (m := m') (p := raw) (c := c')
            hcell_m' hc'gen hc'own hc'refs hc'bor hro hrb
          have hfreedCell : (rawFree m' raw).cells raw.prov.id = none := by
            rw [hrawfreeEq]
            change (if raw.prov.id = raw.prov.id then none
              else m'.cells raw.prov.id) = none
            exact if_pos rfl
          have hfreedOther : ∀ id : AllocId, id ≠ raw.prov.id →
              (rawFree m' raw).cells id = m'.cells id := by
            intro id hid
            rw [hrawfreeEq]
            change (if id = raw.prov.id then none else m'.cells id) =
              m'.cells id
            exact if_neg hid
          have hexit : sinkStagingExit (.ok (raw, m')) m = rawFree m' raw := by
            simp [sinkStagingExit]
          have hwinBytes : ∀ k, k < sinkWindowBytes n →
              c'.bytes (L.windowOff + k) =
                sinkStagedWindowView document n k := by
            intro k hk
            exact sinkStagedCell_bytes_window document n L c0 k hk
          have hwinInit : ∀ k, k < sinkWindowBytes n →
              c'.init (L.windowOff + k) = true := by
            intro k hk
            exact sinkStagedCell_init_window document n L c0 k hk
          have hcellExists : ∃ c : Cell,
              m'.cells raw.prov.id = some c ∧
              c.gen = raw.prov.gen ∧
              c.owner = .zig ∧
              c.extent = sinkStagingBytes n ∧
              c.refs = 0 ∧ c.borrows = 0 ∧
              (∀ k, k < sinkWindowBytes n →
                c.bytes (L.windowOff + k) =
                  sinkStagedWindowView document n k ∧
                c.init (L.windowOff + k) = true) ∧
              (∀ k, k < sinkPadBefore →
                c.bytes (L.windowOff + k) = 0) ∧
              (∀ k, k < n →
                c.bytes (L.windowOff + sinkPadBefore + k) = document k ∧
                c.init (L.windowOff + sinkPadBefore + k) = true) ∧
              (∀ k, k < sinkPadAfter →
                c.bytes (L.windowOff + sinkPadBefore + n + k) = 0) := by
            refine ⟨c', hcell_m', hc'gen, hc'own, hc'ext, hc'refs, hc'bor,
              ?_, ?_, ?_, ?_⟩
            · intro k hk
              exact ⟨hwinBytes k hk, hwinInit k hk⟩
            · intro k hk
              have hkw : k < sinkWindowBytes n := by
                simp only [sinkWindowBytes, sinkPadBefore] at hk ⊢
                omega
              rw [hwinBytes k hkw]
              simp [sinkStagedWindowView, hk]
            · intro k hk
              constructor
              · have hkw : sinkPadBefore + k < sinkWindowBytes n := by
                  simp only [sinkWindowBytes, sinkPadBefore] at hk ⊢
                  omega
                have hb := hwinBytes (sinkPadBefore + k) hkw
                have h1 : ¬ (sinkPadBefore + k < sinkPadBefore) := by omega
                have h2 : sinkPadBefore + k < sinkPadBefore + n := by omega
                have hsub : sinkPadBefore + k - sinkPadBefore = k :=
                  Nat.add_sub_cancel_left sinkPadBefore k
                have htid : L.windowOff + sinkPadBefore + k =
                    L.windowOff + (sinkPadBefore + k) := by omega
                rw [htid, hb]
                simp [sinkStagedWindowView, h1, h2, hsub]
              · have hkw : sinkPadBefore + k < sinkWindowBytes n := by
                  simp only [sinkWindowBytes, sinkPadBefore] at hk ⊢
                  omega
                have hi := hwinInit (sinkPadBefore + k) hkw
                have htid : L.windowOff + sinkPadBefore + k =
                    L.windowOff + (sinkPadBefore + k) := by omega
                rw [htid]
                exact hi
            · intro k hk
              have hkw : sinkPadBefore + n + k < sinkWindowBytes n := by
                simp only [sinkWindowBytes, sinkPadBefore, sinkPadAfter] at hk ⊢
                omega
              have hb := hwinBytes (sinkPadBefore + n + k) hkw
              have h1 : ¬ (sinkPadBefore + n + k < sinkPadBefore) := by omega
              have h2 : ¬ (sinkPadBefore + n + k < sinkPadBefore + n) := by
                omega
              have h3 : sinkPadBefore + n + k <
                  sinkPadBefore + n + sinkPadAfter := by
                simp only [sinkPadAfter] at hk ⊢
                omega
              have htid : L.windowOff + sinkPadBefore + n + k =
                  L.windowOff + (sinkPadBefore + n + k) := by omega
              rw [htid, hb]
              simp [sinkStagedWindowView, h1, h2, h3]
          exact ⟨hro, hrw, hrc, hrb, hm'wf, hcellExists, hdocCells,
            hfreedCell, hfreedOther, hexit⟩

/-! ## Concrete boundary witnesses -/

theorem witness_sinkStaging_layout_0 :
    let L := sinkRegionLayout sinkBaseRaw 0
    sinkStagingBytes 0 = 611 ∧
    L.entOff = 0 ∧ L.epOff = 64 ∧ L.xpOff = 96 ∧
    L.scratchOff = 384 ∧ L.windowOff = 448 ∧
    L.entOff + sinkEntWords 0 * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords 0 * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords 0 * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes 0 = L.windowOff ∧
    L.windowOff + sinkWindowBytes 0 ≤ sinkStagingBytes 0 := by
  decide

theorem witness_sinkStaging_layout_63 :
    let L := sinkRegionLayout sinkBaseRaw 63
    sinkStagingBytes 63 = 1257 ∧
    L.entOff = 0 ∧ L.epOff = 80 ∧ L.xpOff = 368 ∧
    L.scratchOff = 912 ∧ L.windowOff = 1039 ∧
    L.entOff + sinkEntWords 63 * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords 63 * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords 63 * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes 63 = L.windowOff ∧
    L.windowOff + sinkWindowBytes 63 ≤ sinkStagingBytes 63 := by
  decide

theorem witness_sinkStaging_layout_64 :
    let L := sinkRegionLayout sinkBaseRaw 64
    sinkStagingBytes 64 = 1259 ∧
    L.entOff = 0 ∧ L.epOff = 80 ∧ L.xpOff = 368 ∧
    L.scratchOff = 912 ∧ L.windowOff = 1040 ∧
    L.entOff + sinkEntWords 64 * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords 64 * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords 64 * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes 64 = L.windowOff ∧
    L.windowOff + sinkWindowBytes 64 ≤ sinkStagingBytes 64 := by
  decide

theorem witness_sinkStaging_layout_65 :
    let L := sinkRegionLayout sinkBaseRaw 65
    sinkStagingBytes 65 = 1781 ∧
    L.entOff = 0 ∧ L.epOff = 80 ∧ L.xpOff = 624 ∧
    L.scratchOff = 1424 ∧ L.windowOff = 1553 ∧
    L.entOff + sinkEntWords 65 * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords 65 * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords 65 * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes 65 = L.windowOff ∧
    L.windowOff + sinkWindowBytes 65 ≤ sinkStagingBytes 65 := by
  decide

theorem witness_sinkStaging_layout_128 :
    let L := sinkRegionLayout sinkBaseRaw 128
    sinkStagingBytes 128 = 1907 ∧
    L.entOff = 0 ∧ L.epOff = 80 ∧ L.xpOff = 624 ∧
    L.scratchOff = 1424 ∧ L.windowOff = 1616 ∧
    L.entOff + sinkEntWords 128 * 8 ≤ L.epOff ∧
    L.epOff + sinkEpWords 128 * 4 ≤ L.xpOff ∧
    L.xpOff + sinkXpWords 128 * 4 = L.scratchOff ∧
    L.scratchOff + sinkScratchBytes 128 = L.windowOff ∧
    L.windowOff + sinkWindowBytes 128 ≤ sinkStagingBytes 128 := by
  decide

/-- The allocator that always fails. -/
def sinkFailingAlloc : AllocOp := { alloc := fun _ _ => none }

theorem witness_sinkStaging_malloc_fail (m : Mem) (doc : Ptr) (n : Nat)
    (hn : n < 2 ^ 64) (hbound : n ≤ (2 ^ 30) - 1) :
    sinkStagingBytes n ≤ maxUsize ∧
    sinkStagingStep sinkFailingAlloc m doc n = .error .noMemory ∧
    sinkStagingExit (sinkStagingStep sinkFailingAlloc m doc n) m = m := by
  have hle : sinkStagingBytes n ≤ maxUsize := (sinkArithBounds n hbound).2.1
  have hnot : ¬ sinkStagingBytes n > maxUsize := by omega
  have hstep : sinkStagingStep sinkFailingAlloc m doc n = .error .noMemory := by
    unfold sinkStagingStep sinkFailingAlloc
    rw [if_neg hnot]
  refine ⟨hle, hstep, ?_⟩
  rw [hstep]
  simp [sinkStagingExit]

end Zjson.ParserProof.FusedRefinement
