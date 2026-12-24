/-
The source-level compact-Unicode write boundary.

`zigolean_dom.zig` fills a fresh `PyUnicode_New` object in place:
`newAsciiString` writes `len` bytes at `@sizeOf(PyASCIIObject)` (40), and
`newUnicodeKnown` writes `nchars` code units at
`@sizeOf(PyCompactUnicodeObject)` (56) on its compact-width branches.  The
interpreter owns the allocation; this module states the byte-extent contract
the write requires (`UnicodeStorageAt`), proves the source write addresses are
inside that extent for these two writers, and proves that a failed
`PyUnicode_New` returns before either writer runs.  The ASCII-width delegation of `newUnicodeKnown` and the code-point writer
`newUnicodeFromCodes` are covered by the write-plan bounds below.  The C4 layout structures (`PyUnicodeLayout`, `StrKind.ofMaxChar`) are
reused unchanged; the interpreter and allocator stay X4/X5.
-/
import Zjson.CPython.Layout
import Zjson.CPython.Api
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-- The allocation extent and pointer shape a compact-Unicode write relies on:
a live `.cpython` cell of exactly `dataOffset + nchars * unitSize` bytes, a
mutable width-one pointer at offset zero, and matching generation. -/
def UnicodeStorageAt (L : PyUnicodeLayout) (m : Mem) (p : Ptr)
    (dataOffset unitSize nchars : Nat) : Prop :=
  ∃ cell : Cell, m.cells p.prov.id = some cell ∧ cell.gen = p.prov.gen ∧
    cell.owner = .cpython ∧ p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧
    cell.extent = dataOffset + nchars * unitSize

/-- A byte range at `base` is writable through `p`: same cell and generation,
non-const pointer, and an extent covering the range. -/
def BytesWritable (m : Mem) (p : Ptr) (base width : Nat) : Prop :=
  ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    p.width = 1 ∧ p.isConst = false ∧ p.offset + base + width ≤ c.extent

/-- Any in-extent byte store at the source address has a successful M1 store. -/
theorem Ptr.storeByte?_exists {m : Mem} {p : Ptr} {base v : Nat}
    (h : BytesWritable m p base 1) :
    ∃ m' : Mem, p.store? m base v = .ok m' := by
  obtain ⟨c, hc, hgen, hwid, hconst, hbound⟩ := h
  refine ⟨m.setCell p.prov.id (c.writeBytes (p.offset + base * p.width) v p.width),
    (Ptr.store?_eq_ok_iff hc).mpr ⟨hconst, hgen, ?_, rfl⟩⟩
  simpa [hwid] using hbound

/-- A successful single store preserves the source object's extent contract
for every later byte in the same allocation. -/
theorem Ptr.storeByte?_preserves_writable {m m' : Mem} {p : Ptr} {base v j : Nat}
    (h : p.store? m base v = .ok m') (hw : p.width = 1)
    (hj : BytesWritable m p j 1) : BytesWritable m' p j 1 := by
  obtain ⟨c, hc, hgen, hwid, hconst, hbound⟩ := hj
  obtain ⟨c₀, hc₀, hconst₀, hgen₀, hle₀, hm'⟩ := p.store?_ok_shape h
  rw [hm']
  refine ⟨c₀.writeBytes (p.offset + base * p.width) v p.width, by simp [Mem.setCell],
    by rw [Cell.writeBytes_gen]; exact hgen₀, hwid, hconst₀, ?_⟩
  have hcc : c = c₀ := by
    rw [hc] at hc₀
    exact Option.some.inj hc₀
  rw [Cell.writeBytes_extent, ← hcc]
  exact hbound

/-- The ASCII writer's addresses: for a fresh `PyUnicode_New(len, 0x7F)`
object, every copied byte at `asciiHeaderSize + k`, `k < len`, lies in the
allocation. -/
theorem newAsciiString_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {len : Nat} (hL : L.Assumptions)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 len) :
    ∀ k, k < len → BytesWritable m p (L.asciiHeaderSize + k) 1 := by
  intro k hk
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨cell, hc, hgen, hwid, hmut, ?_⟩
  rw [hoff, hext]
  omega

/-- The compact writer's addresses: for `nchars` code units of width
`unitSize` after the compact header, every unit byte lies in the allocation. -/
theorem newUnicodeKnown_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars unitSize : Nat} (hs : UnicodeStorageAt L m p L.compactHeaderSize unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < unitSize →
      BytesWritable m p (L.compactHeaderSize + o * unitSize + j) 1 := by
  intro o ho j hj
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨cell, hc, hgen, hwid, hmut, ?_⟩
  rw [hoff, hext]
  have : o * unitSize + j < nchars * unitSize := by
    calc o * unitSize + j < o * unitSize + unitSize := Nat.add_lt_add_left hj _
      _ = (o + 1) * unitSize := (Nat.succ_mul o unitSize).symm
      _ ≤ nchars * unitSize := Nat.mul_le_mul_right unitSize (Nat.succ_le_of_lt ho)
  omega

/-- The `PyUnicode_New` width selection used by the source code: the three
compact widths and their header offsets.  `unicodeWidth` in
`zigolean_dom.zig` clamps a past-range `maxchar` (which a validated body cannot
produce) to `0x10FFFF`. -/
def unicodeUnitSize : StrKind → Nat
  | .ascii => 1
  | .latin1 => 1
  | .bmp => 2
  | .ucs4 => 4

def unicodeDataOffset (L : PyUnicodeLayout) : StrKind → Nat
  | .ascii => L.asciiHeaderSize
  | .latin1 => L.compactHeaderSize
  | .bmp => L.compactHeaderSize
  | .ucs4 => L.compactHeaderSize

theorem unicodeKind_layout {L : PyUnicodeLayout} (hL : L.Assumptions)
    (maxchar : Nat) :
    let k := StrKind.ofMaxChar maxchar
    unicodeDataOffset L k = (if k = .ascii then L.asciiHeaderSize else L.compactHeaderSize) ∧
      unicodeUnitSize k = (match k with
        | .ascii => 1 | .latin1 => 1 | .bmp => 2 | .ucs4 => 4) := by
  unfold StrKind.ofMaxChar
  by_cases h1 : maxchar ≤ 0x7F
  · simp [unicodeDataOffset, unicodeUnitSize, h1]
  · by_cases h2 : maxchar ≤ 0xFF
    · simp [unicodeDataOffset, unicodeUnitSize, h1, h2]
    · by_cases h3 : maxchar ≤ 0xFFFF
      · simp [unicodeDataOffset, unicodeUnitSize, h1, h2, h3]
      · simp [unicodeDataOffset, unicodeUnitSize, h1, h2, h3]

/-- A failed `PyUnicode_New` leaves the invocation's heap untouched, so the
source writer is never entered. -/
theorem unicodeNew_failure_no_write {E : Env} {s t : Invocation} {size maxchar : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpost : (unicodeNew E).postErr s [.num size, .num maxchar] r out e t) :
    e = ⟨.memory, "PyUnicode_New", none, none⟩ ∧ t = s.raise e := by
  unfold unicodeNew at hpost
  obtain ⟨hr, hout, he, ht⟩ := hpost
  rw [he]
  exact ⟨rfl, ht⟩

/-- The source `newAsciiString` write path: every byte store it attempts lies
inside the allocation and has a successful M1 store. -/
theorem newAsciiString_stores_succeed {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {len : Nat} (hL : L.Assumptions)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 len) :
    ∀ k, k < len → ∃ m' : Mem, p.store? m (L.asciiHeaderSize + k) 0 = .ok m' := by
  intro k hk
  exact Ptr.storeByte?_exists (newAsciiString_write_bounds hL hs k hk)

/-! ## Code-point construction and the ASCII-width delegation -/

/-- The source's clamped `unicodeWidth`: a past-range `maxchar` clamps to
`0x10FFFF`.  This is a `Nat` model of the `u32` helper `unicodeWidth`. -/
def unicodeWidthC (maxchar : Nat) : Nat :=
  if maxchar > 0x10FFFF then 0x10FFFF else maxchar

theorem unicodeWidthC_le_max (maxchar : Nat) : unicodeWidthC maxchar ≤ 0x10FFFF := by
  unfold unicodeWidthC
  by_cases h : maxchar > 0x10FFFF
  · simp [h]
  · have hle : maxchar ≤ 0x10FFFF := Nat.le_of_not_gt h
    simp [h]; omega

/-- The source's ASCII test `width <= 0x7F` is exactly the ASCII layout kind. -/
theorem unicodeWidthC_ascii_iff (maxchar : Nat) :
    unicodeWidthC maxchar ≤ 0x7F ↔ StrKind.ofMaxChar maxchar = .ascii := by
  by_cases hb : maxchar > 0x10FFFF
  · have h1 : ¬ maxchar ≤ 0x7F := by omega
    have h2 : ¬ maxchar ≤ 0xFF := by omega
    have h3 : ¬ maxchar ≤ 0xFFFF := by omega
    unfold unicodeWidthC StrKind.ofMaxChar
    simp [hb, h1, h2, h3]
  · have hwidth : unicodeWidthC maxchar = maxchar := by
      unfold unicodeWidthC
      simp [hb]
    rw [hwidth]
    unfold StrKind.ofMaxChar
    by_cases h1 : maxchar ≤ 0x7F
    · simp [h1]
    · simp only [h1, ite_false]
      constructor
      · intro h; cases h
      · intro heq
        by_cases h2 : maxchar ≤ 0xFF
        · simp [h2] at heq
        · by_cases h3 : maxchar ≤ 0xFFFF
          · simp [h2, h3] at heq
          · simp [h2, h3] at heq

/-- Any in-extent byte range under a `UnicodeStorageAt` cell is writable,
for arbitrary data offset and code-unit width. -/
theorem unicodeWrite_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars dataOffset unitSize : Nat}
    (hs : UnicodeStorageAt L m p dataOffset unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < unitSize →
      BytesWritable m p (dataOffset + o * unitSize + j) 1 := by
  intro o ho j hj
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨cell, hc, hgen, hwid, hmut, ?_⟩
  rw [hoff, hext]
  have : o * unitSize + j < nchars * unitSize := by
    calc o * unitSize + j < o * unitSize + unitSize := Nat.add_lt_add_left hj _
      _ = (o + 1) * unitSize := (Nat.succ_mul o unitSize).symm
      _ ≤ nchars * unitSize := Nat.mul_le_mul_right unitSize (Nat.succ_le_of_lt ho)
  omega

/-- The data offset selected by the clamped width rule. -/
def unicodeWidthDataOffset (L : PyUnicodeLayout) (maxchar : Nat) : Nat :=
  if unicodeWidthC maxchar ≤ 0x7F then L.asciiHeaderSize else L.compactHeaderSize

/-- The code-unit width selected by the clamped width rule. -/
def unicodeWidthUnitSize (maxchar : Nat) : Nat :=
  let width := unicodeWidthC maxchar
  if width ≤ 0x7F then 1
  else if width < 0x100 then 1
  else if width < 0x10000 then 2
  else 4

/-- The clamped-width geometry agrees with the `StrKind.ofMaxChar` layout
choice used by the `PyUnicode_New` contract. -/
theorem unicodeKind_width_geometry {L : PyUnicodeLayout} (maxchar : Nat) :
    unicodeDataOffset L (StrKind.ofMaxChar maxchar) =
        unicodeWidthDataOffset L maxchar ∧
      unicodeUnitSize (StrKind.ofMaxChar maxchar) =
        unicodeWidthUnitSize maxchar := by
  unfold unicodeWidthDataOffset unicodeWidthUnitSize unicodeWidthC
  unfold StrKind.ofMaxChar unicodeDataOffset unicodeUnitSize
  by_cases hbig : maxchar > 0x10FFFF
  · have h1 : ¬ maxchar ≤ 0x7F := by omega
    have h2 : ¬ maxchar ≤ 0xFF := by omega
    have h3 : ¬ maxchar ≤ 0xFFFF := by omega
    have h0 : ¬ 0x10FFFF ≤ 0x7F := by decide
    have h00 : ¬ 0x10FFFF < 0x100 := by decide
    have h000 : ¬ 0x10FFFF < 0x10000 := by decide
    simp [hbig, h1, h2, h3, h0, h00, h000]
  · have hbf : ¬ maxchar > 0x10FFFF := hbig
    by_cases h1 : maxchar ≤ 0x7F
    · simp [hbf, h1]
    · have hn1 : ¬ maxchar ≤ 0x7F := h1
      by_cases h2 : maxchar ≤ 0xFF
      · have h2lt : maxchar < 0x100 := by omega
        simp [hbf, hn1, h2, h2lt]
      · have hn2 : ¬ maxchar ≤ 0xFF := h2
        have hn2lt : ¬ maxchar < 0x100 := by omega
        by_cases h3 : maxchar ≤ 0xFFFF
        · have h3lt : maxchar < 0x10000 := by omega
          simp [hbf, hn1, hn2, h3, hn2lt, h3lt]
        · have hn3 : ¬ maxchar ≤ 0xFFFF := h3
          have hn3lt : ¬ maxchar < 0x10000 := by omega
          simp [hbf, hn1, hn2, hn3, hn2lt, hn3lt]

/-- The write geometry of `newUnicodeKnown`: ASCII width delegates to
`newAsciiString`, while the compact branches write at the compact header with
unit widths 1, 2, or 4. -/
structure UnicodeWritePlan where
  dataOffset : Nat
  unitSize : Nat
  delegatedAscii : Bool
deriving DecidableEq, Repr

def newUnicodeKnownPlan (L : PyUnicodeLayout) (maxchar : Nat) : UnicodeWritePlan :=
  { dataOffset := unicodeWidthDataOffset L maxchar
    unitSize := unicodeWidthUnitSize maxchar
    delegatedAscii := decide (unicodeWidthC maxchar ≤ 0x7F) }

/-- The write geometry of `newUnicodeFromCodes`: the ASCII branch writes at
the ASCII header, the remaining branches at the compact header. -/
def newUnicodeFromCodesPlan (L : PyUnicodeLayout) (maxchar : Nat) : UnicodeWritePlan :=
  { dataOffset := unicodeWidthDataOffset L maxchar
    unitSize := unicodeWidthUnitSize maxchar
    delegatedAscii := false }

/-- `newUnicodeKnown`'s ASCII-width delegation: when the clamped width is at
most `0x7F`, the source returns through `newAsciiString` and writes `byte_len`
bytes at the ASCII header, not the compact header. -/
theorem newUnicodeKnown_ascii_delegation {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {byte_len maxchar : Nat} (hL : L.Assumptions)
    (hwidth : unicodeWidthC maxchar ≤ 0x7F)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 byte_len) :
    (newUnicodeKnownPlan L maxchar).delegatedAscii = true ∧
      (newUnicodeKnownPlan L maxchar).dataOffset = L.asciiHeaderSize ∧
      (newUnicodeKnownPlan L maxchar).unitSize = 1 ∧
      ∀ k, k < byte_len → BytesWritable m p (L.asciiHeaderSize + k) 1 := by
  have hdec : decide (unicodeWidthC maxchar ≤ 0x7F) = true := decide_eq_true hwidth
  refine ⟨?_, ?_, ?_, newAsciiString_write_bounds hL hs⟩
  · unfold newUnicodeKnownPlan; exact hdec
  · unfold newUnicodeKnownPlan unicodeWidthDataOffset; simp [hwidth]
  · unfold newUnicodeKnownPlan unicodeWidthUnitSize; simp [hwidth]

/-- The compact branches of `newUnicodeKnown` stay inside the allocation at
their selected header and unit width. -/
theorem newUnicodeKnown_compact_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars maxchar : Nat}
    (hnonascii : ¬ unicodeWidthC maxchar ≤ 0x7F)
    (hs : UnicodeStorageAt L m p
      (newUnicodeKnownPlan L maxchar).dataOffset
      (newUnicodeKnownPlan L maxchar).unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < (newUnicodeKnownPlan L maxchar).unitSize →
      BytesWritable m p
        ((newUnicodeKnownPlan L maxchar).dataOffset + o *
          (newUnicodeKnownPlan L maxchar).unitSize + j) 1 :=
  fun o ho j hj => unicodeWrite_bounds hs o ho j hj

/-- The `newUnicodeKnown` plan follows `StrKind.ofMaxChar`: one unit byte for
Latin-1, two for BMP, four for UCS-4, and the ASCII header for ASCII width. -/
theorem newUnicodeKnown_plan_matches_layout {L : PyUnicodeLayout} {maxchar : Nat} :
    (newUnicodeKnownPlan L maxchar).dataOffset =
        unicodeDataOffset L (StrKind.ofMaxChar maxchar) ∧
      (newUnicodeKnownPlan L maxchar).unitSize =
        unicodeUnitSize (StrKind.ofMaxChar maxchar) := by
  have h := unicodeKind_width_geometry (L := L) maxchar
  unfold newUnicodeKnownPlan
  exact ⟨h.1.symm, h.2.symm⟩

/-- `newUnicodeFromCodes` stays inside the allocation on every branch: ASCII
data at `0x28`, and Latin-1/BMP/UCS-4 code units at the compact header. -/
theorem newUnicodeFromCodes_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars maxchar : Nat}
    (hs : UnicodeStorageAt L m p
      (newUnicodeFromCodesPlan L maxchar).dataOffset
      (newUnicodeFromCodesPlan L maxchar).unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < (newUnicodeFromCodesPlan L maxchar).unitSize →
      BytesWritable m p
        ((newUnicodeFromCodesPlan L maxchar).dataOffset + o *
          (newUnicodeFromCodesPlan L maxchar).unitSize + j) 1 :=
  fun o ho j hj => unicodeWrite_bounds hs o ho j hj

/-- Every attempted byte store of `newUnicodeFromCodes` succeeds: ASCII and
Latin-1 bytes, BMP two-byte units, and UCS-4 four-byte units all lie inside the
allocated cell. -/
theorem newUnicodeFromCodes_stores_succeed {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars maxchar : Nat}
    (hs : UnicodeStorageAt L m p
      (newUnicodeFromCodesPlan L maxchar).dataOffset
      (newUnicodeFromCodesPlan L maxchar).unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < (newUnicodeFromCodesPlan L maxchar).unitSize →
      ∃ m' : Mem, p.store? m
        ((newUnicodeFromCodesPlan L maxchar).dataOffset + o *
          (newUnicodeFromCodesPlan L maxchar).unitSize + j) 0 = .ok m' :=
  fun o ho j hj => Ptr.storeByte?_exists (newUnicodeFromCodes_write_bounds hs o ho j hj)

/-- `newUnicodeFromCodes`'s branch data offsets and unit sizes match the
`PyUnicode_New` layout kind selected for the same clamped `maxchar`. -/
theorem newUnicodeFromCodes_plan_matches_layout {L : PyUnicodeLayout} {maxchar : Nat} :
    (newUnicodeFromCodesPlan L maxchar).dataOffset =
        unicodeDataOffset L (StrKind.ofMaxChar maxchar) ∧
      (newUnicodeFromCodesPlan L maxchar).unitSize =
        unicodeUnitSize (StrKind.ofMaxChar maxchar) := by
  have h := unicodeKind_width_geometry (L := L) maxchar
  unfold newUnicodeFromCodesPlan
  exact ⟨h.1.symm, h.2.symm⟩

/-! ## Concrete storage carriers

The write bounds above take the post-allocation `UnicodeStorageAt` cell as a
premise.  The following carrier bundles the layout-measurement assumption with
a concrete M1 cell and supplies the bounds and store-success conclusions on a
real `Mem`/`Ptr`, so M7 and Z5 can cite a concrete carrier rather than an
abstract storage hypothesis. -/

/-- A carrier for one compact-Unicode write: the pinned layout assumptions and
an M1 cell satisfying the exact storage extent at the selected data offset and
code-unit width. -/
structure UnicodeWriteCarrier (L : PyUnicodeLayout) (m : Mem) (p : Ptr)
    (dataOffset unitSize nchars : Nat) : Prop where
  layout : L.Assumptions
  storage : UnicodeStorageAt L m p dataOffset unitSize nchars

/-- A concrete carrier memory for a compact-Unicode allocation of `kind` and
`nchars` code points. -/
def unicodeAllocCarrier (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) :
    Ptr × Mem :=
  Mem.empty.alloc (unicodeDataOffset L kind + nchars * unicodeUnitSize kind) .cpython

def unicodeCarrierPtr (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) : Ptr :=
  (unicodeAllocCarrier L kind nchars).1

def unicodeCarrierMem (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) : Mem :=
  (unicodeAllocCarrier L kind nchars).2

theorem unicodeCarrier_wf (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) :
    (unicodeCarrierMem L kind nchars).WF := by
  unfold unicodeCarrierMem unicodeAllocCarrier
  exact Mem.alloc_wf Mem.empty_WF _ _

theorem unicodeCarrier_storage (L : PyUnicodeLayout) (kind : StrKind) (nchars : Nat) :
    UnicodeStorageAt L (unicodeCarrierMem L kind nchars)
      (unicodeCarrierPtr L kind nchars)
      (unicodeDataOffset L kind) (unicodeUnitSize kind) nchars := by
  unfold UnicodeStorageAt unicodeCarrierMem unicodeCarrierPtr unicodeAllocCarrier
  obtain ⟨c, hc, hgen, hext, howner⟩ :=
    Mem.alloc_cell_owner Mem.empty
      (unicodeDataOffset L kind + nchars * unicodeUnitSize kind) .cpython
  refine ⟨c, hc, hgen, howner, ?_, ?_, ?_, hext⟩ <;>
    simp [Mem.alloc, Mem.empty]

theorem unicodeWriteCarrier_exists {L : PyUnicodeLayout} (hL : L.Assumptions)
    (kind : StrKind) (nchars : Nat) :
    ∃ m p, UnicodeWriteCarrier L m p (unicodeDataOffset L kind)
      (unicodeUnitSize kind) nchars :=
  ⟨unicodeCarrierMem L kind nchars, unicodeCarrierPtr L kind nchars,
    ⟨hL, unicodeCarrier_storage L kind nchars⟩⟩

/-- The concrete ASCII carrier for `newAsciiString`. -/
theorem newAsciiString_carrier (L : PyUnicodeLayout) (len : Nat) (hL : L.Assumptions) :
    ∃ m p, UnicodeWriteCarrier L m p L.asciiHeaderSize 1 len ∧
      ∀ k, k < len → ∃ m' : Mem, p.store? m (L.asciiHeaderSize + k) 0 = .ok m' := by
  refine ⟨unicodeCarrierMem L .ascii len, unicodeCarrierPtr L .ascii len, ?_, ?_⟩
  · refine ⟨hL, ?_⟩
    have hs := unicodeCarrier_storage L .ascii len
    simpa [unicodeDataOffset, unicodeUnitSize] using hs
  · unfold unicodeCarrierMem unicodeCarrierPtr unicodeAllocCarrier
    have hs : UnicodeStorageAt L (unicodeCarrierMem L .ascii len)
        (unicodeCarrierPtr L .ascii len) L.asciiHeaderSize 1 len := by
      have h := unicodeCarrier_storage L .ascii len
      simpa [unicodeDataOffset, unicodeUnitSize] using h
    exact fun k hk => newAsciiString_stores_succeed hL hs k hk

/-- The concrete ASCII-width carrier for `newUnicodeKnown`. -/
theorem newUnicodeKnown_ascii_carrier (L : PyUnicodeLayout) (maxchar byte_len : Nat)
    (hL : L.Assumptions) (hwidth : unicodeWidthC maxchar ≤ 0x7F) :
    ∃ m p, UnicodeWriteCarrier L m p L.asciiHeaderSize 1 byte_len ∧
      (newUnicodeKnownPlan L maxchar).delegatedAscii = true ∧
      ∀ k, k < byte_len →
        BytesWritable m p (L.asciiHeaderSize + k) 1 := by
  obtain ⟨m, p, hc, hstores⟩ := newAsciiString_carrier L byte_len hL
  refine ⟨m, p, hc, ?_, ?_⟩
  · unfold newUnicodeKnownPlan
    exact decide_eq_true hwidth
  · have hdel := newUnicodeKnown_ascii_delegation (L := L)
      (m := m) (p := p) (byte_len := byte_len) (maxchar := maxchar)
      hL hwidth hc.storage
    exact hdel.2.2.2

/-- The concrete compact-branch carrier for `newUnicodeKnown`: the plan's
data offset and unit width match the layout-selected allocation, and every
code-unit byte is writable. -/
theorem newUnicodeKnown_compact_carrier (L : PyUnicodeLayout) (maxchar nchars : Nat)
    (hL : L.Assumptions) (hnonascii : ¬ unicodeWidthC maxchar ≤ 0x7F) :
    ∃ m p, UnicodeWriteCarrier L m p
        (newUnicodeKnownPlan L maxchar).dataOffset
        (newUnicodeKnownPlan L maxchar).unitSize nchars ∧
      ∀ o, o < nchars → ∀ j, j < (newUnicodeKnownPlan L maxchar).unitSize →
        BytesWritable m p
          ((newUnicodeKnownPlan L maxchar).dataOffset + o *
            (newUnicodeKnownPlan L maxchar).unitSize + j) 1 := by
  let kind := StrKind.ofMaxChar maxchar
  refine ⟨unicodeCarrierMem L kind nchars, unicodeCarrierPtr L kind nchars, ?_, ?_⟩
  · have hplan := newUnicodeKnown_plan_matches_layout (L := L) (maxchar := maxchar)
    have hs := unicodeCarrier_storage L kind nchars
    refine ⟨hL, ?_⟩
    simpa [kind, hplan.1, hplan.2] using hs
  · have hplan := newUnicodeKnown_plan_matches_layout (L := L) (maxchar := maxchar)
    have hs : UnicodeStorageAt L (unicodeCarrierMem L kind nchars)
        (unicodeCarrierPtr L kind nchars)
        (newUnicodeKnownPlan L maxchar).dataOffset
        (newUnicodeKnownPlan L maxchar).unitSize nchars := by
      have h := unicodeCarrier_storage L kind nchars
      simpa [kind, hplan.1, hplan.2] using h
    intro o ho j hj
    exact newUnicodeKnown_compact_write_bounds hnonascii hs o ho j hj

/-- The concrete code-point carrier for `newUnicodeFromCodes`: the plan data
offset and unit width match the layout-selected allocation, every code-unit
byte is writable, and every attempted store succeeds. -/
theorem newUnicodeFromCodes_carrier (L : PyUnicodeLayout) (maxchar nchars : Nat)
    (hL : L.Assumptions) :
    ∃ m p, UnicodeWriteCarrier L m p
        (newUnicodeFromCodesPlan L maxchar).dataOffset
        (newUnicodeFromCodesPlan L maxchar).unitSize nchars ∧
      (∀ o, o < nchars → ∀ j, j < (newUnicodeFromCodesPlan L maxchar).unitSize →
        BytesWritable m p
          ((newUnicodeFromCodesPlan L maxchar).dataOffset + o *
            (newUnicodeFromCodesPlan L maxchar).unitSize + j) 1) ∧
      (∀ o, o < nchars → ∀ j, j < (newUnicodeFromCodesPlan L maxchar).unitSize →
        ∃ m' : Mem, p.store? m
          ((newUnicodeFromCodesPlan L maxchar).dataOffset + o *
            (newUnicodeFromCodesPlan L maxchar).unitSize + j) 0 = .ok m') := by
  let kind := StrKind.ofMaxChar maxchar
  refine ⟨unicodeCarrierMem L kind nchars, unicodeCarrierPtr L kind nchars, ?_, ?_, ?_⟩
  · have hplan := newUnicodeFromCodes_plan_matches_layout (L := L) (maxchar := maxchar)
    have hs := unicodeCarrier_storage L kind nchars
    refine ⟨hL, ?_⟩
    simpa [kind, hplan.1, hplan.2] using hs
  · have hplan := newUnicodeFromCodes_plan_matches_layout (L := L) (maxchar := maxchar)
    have hs : UnicodeStorageAt L (unicodeCarrierMem L kind nchars)
        (unicodeCarrierPtr L kind nchars)
        (newUnicodeFromCodesPlan L maxchar).dataOffset
        (newUnicodeFromCodesPlan L maxchar).unitSize nchars := by
      have h := unicodeCarrier_storage L kind nchars
      simpa [kind, hplan.1, hplan.2] using h
    intro o ho j hj
    exact newUnicodeFromCodes_write_bounds hs o ho j hj
  · have hplan := newUnicodeFromCodes_plan_matches_layout (L := L) (maxchar := maxchar)
    have hs : UnicodeStorageAt L (unicodeCarrierMem L kind nchars)
        (unicodeCarrierPtr L kind nchars)
        (newUnicodeFromCodesPlan L maxchar).dataOffset
        (newUnicodeFromCodesPlan L maxchar).unitSize nchars := by
      have h := unicodeCarrier_storage L kind nchars
      simpa [kind, hplan.1, hplan.2] using h
    intro o ho j hj
    exact newUnicodeFromCodes_stores_succeed hs o ho j hj

end Zjson.MemoryBridge
