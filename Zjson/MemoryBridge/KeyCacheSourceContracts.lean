/-
Source-level aggregate, optional-slot, pointer-field and operation contract for
the shipped `KeyEntry` and `KeyCache` declarations of
`python/src/zigolean_dom.zig` (`1482-1497`).

The declarations are plain Zig structs, so field offsets, optional
representation and `@sizeOf` are target-defined rather than derived from the
source syntax.  This module therefore records the declaration field schemas in
source order, supplies the concrete x86-64 layout fact
`keyCacheSourceLayout` and proves that the supplied layout agrees with the
source-order field sequence and alignment calculation.  On that layout fact it
models:

* the `KeyEntry` pointer, length and object fields and their little-endian
  byte encodings;
* the `[key_cache_slots]?KeyEntry` optional-slot array with a one-byte presence
  tag (`0` none, `1` some), fixed stride and disjoint slot windows;
* the `used`, `miss_streak` and `disabled` scalar fields and their exact
  default initialization;
* the source `@memset(cache.slots[0..], null)` transition as the zeroing of the
  slots region, proving the logical image is the all-`none` list;
* the `KeyEntry.ptr` pointer field through an explicit document-relative
  raw-word codec, with content fidelity to the logical `KeyEntry.matchesB`
  lookup predicate;
* field-level slot insertion, scalar initialization/update and `findKey`
  cell simulations refining the logical `KeyCacheState` operations in
  `FusedCacheContracts`.

This prerequisite model is completed by `KeyCacheClosure`, which supplies the
combined cell/image invariant, the full allocation/rememberKey/deinit layout
refinement, concrete M1 witnesses and the axiom census; the `KeyCache` wall row
was removed from `BuilderSourceWalls/DomFused.lean`.  Compiler layout remains
the explicitly supplied x86-64 target fact rather than a derivation from Zig.
-/
import Zjson.MemoryBridge.KeyCacheLayout
import Zjson.MemoryBridge.SourceSlices
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.Semantics.Model.StoreFacts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source declaration schemas and supplied layout fact -/

/-- One field of a source declaration: name, byte width and alignment. -/
structure KeyCacheDeclField where
  name : String
  size : Nat
  align : Nat
deriving Repr, DecidableEq

/-- Round `n` up to a multiple of the positive alignment `a`. -/
def kcAlignUp (n a : Nat) : Nat := ((n + a - 1) / a) * a

/-- Lay out a field sequence in declaration order from byte offset `cur`. -/
def kcLayoutFields : List KeyCacheDeclField → Nat →
    List (String × Nat) × Nat
  | [], cur => ([], cur)
  | f :: rest, cur =>
      let off := kcAlignUp cur f.align
      let out := kcLayoutFields rest (off + f.size)
      ((f.name, off) :: out.1, out.2)

/-- The source-order field layout of a plain struct, rounded to its maximum
field alignment. -/
def kcLayoutStruct (fs : List KeyCacheDeclField) : List (String × Nat) × Nat :=
  let out := kcLayoutFields fs 0
  let maxAlign := fs.foldl (fun a f => Nat.max a f.align) 1
  (out.1, kcAlignUp out.2 maxAlign)

/-- The three source fields of `KeyEntry`: `ptr`, `len`, `obj`. -/
def keyEntryDeclFields : List KeyCacheDeclField :=
  [ ⟨"ptr", 8, 8⟩, ⟨"len", 4, 4⟩, ⟨"obj", 8, 8⟩ ]

/-- The four source fields of `KeyCache`: the optional slot array,
`used`, `miss_streak` and `disabled`.  An optional slot is the supplied
one-byte tag plus an eight-byte-aligned 24-byte `KeyEntry` payload, stride 32,
and there are `key_cache_slots = 512` slots. -/
def keyCacheDeclFields : List KeyCacheDeclField :=
  [ ⟨"slots", 512 * 32, 8⟩, ⟨"used", 4, 4⟩,
    ⟨"miss_streak", 4, 4⟩, ⟨"disabled", 1, 1⟩ ]

theorem keyEntryDeclLayout_exact :
    (kcLayoutStruct keyEntryDeclFields).1 =
        [("ptr", 0), ("len", 8), ("obj", 16)] ∧
      (kcLayoutStruct keyEntryDeclFields).2 = 24 := by
  decide

theorem keyCacheDeclLayout_exact :
    (kcLayoutStruct keyCacheDeclFields).1 =
        [("slots", 0), ("used", 16384), ("miss_streak", 16388),
          ("disabled", 16392)] ∧
      (kcLayoutStruct keyCacheDeclFields).2 = 16400 := by
  decide

/-- The supplied x86-64 plain-struct layout fact for the source declarations. -/
def keyCacheSourceLayout : KeyCacheLayout := keyCacheLayoutLP64

theorem keyCacheSourceLayout_admissible :
    keyCacheSourceLayout.Admissible :=
  keyCacheLayoutLP64_Admissible

theorem keyCacheSourceLayout_schema :
    keyCacheSourceLayout.entry.ptrOffset = 0 ∧
      keyCacheSourceLayout.entry.ptrSize = 8 ∧
      keyCacheSourceLayout.entry.lenOffset = 8 ∧
      keyCacheSourceLayout.entry.lenSize = 4 ∧
      keyCacheSourceLayout.entry.objOffset = 16 ∧
      keyCacheSourceLayout.entry.objSize = 8 ∧
      keyCacheSourceLayout.entry.align = 8 ∧
      keyCacheSourceLayout.entry.size = 24 ∧
      keyCacheSourceLayout.slotsOffset = 0 ∧
      keyCacheSourceLayout.slots.count = keyCacheSlots ∧
      keyCacheSourceLayout.slots.tagOffset = 0 ∧
      keyCacheSourceLayout.slots.tagSize = 1 ∧
      keyCacheSourceLayout.slots.payloadOffset = 8 ∧
      keyCacheSourceLayout.slots.stride = 32 ∧
      keyCacheSourceLayout.usedOffset = 16384 ∧
      keyCacheSourceLayout.usedSize = 4 ∧
      keyCacheSourceLayout.missStreakOffset = 16388 ∧
      keyCacheSourceLayout.missStreakSize = 4 ∧
      keyCacheSourceLayout.disabledOffset = 16392 ∧
      keyCacheSourceLayout.disabledSize = 1 ∧
      keyCacheSourceLayout.size = 16400 := by
  decide

theorem keyCacheSourceLayout_decl_order :
    (kcLayoutStruct keyEntryDeclFields).1.map (fun p => (p.1, p.2)) =
        [("ptr", keyCacheSourceLayout.entry.ptrOffset),
         ("len", keyCacheSourceLayout.entry.lenOffset),
         ("obj", keyCacheSourceLayout.entry.objOffset)] ∧
      (kcLayoutStruct keyCacheDeclFields).1 =
        [("slots", keyCacheSourceLayout.slotsOffset),
         ("used", keyCacheSourceLayout.usedOffset),
         ("miss_streak", keyCacheSourceLayout.missStreakOffset),
         ("disabled", keyCacheSourceLayout.disabledOffset)] ∧
      (kcLayoutStruct keyEntryDeclFields).2 = keyCacheSourceLayout.entry.size ∧
      (kcLayoutStruct keyCacheDeclFields).2 = keyCacheSourceLayout.size := by
  decide

/- The exact source-slice texts for `KeyEntry` and `KeyCache` are checked by
elaboration in `KeyCacheLayout`; this check ties them to the `SourceSlices`
manifest rows and symbols. -/
#eval do
  let rows := [("KeyEntry", 1482, 1488), ("KeyCache", 1490, 1497),
    ("key_cache_slots", 1467, 1467)]
  for entry in rows do
    let (sym, s, e) := entry
    let ok := sourceSlices.any (fun r =>
      r.path == "python/src/zigolean_dom.zig" && r.symbol == sym &&
        r.startLine == s && r.endLine == e)
    if !ok then
      throw (IO.userError
        s!"KeyCache source pin missing from SourceSlices: {sym} {s}-{e}")
  IO.println s!"KeyCache source pins: {rows.length} rows present in SourceSlices"

theorem keyCacheSourcePins_present :
    sourceSlices.any (fun r =>
      r.path == "python/src/zigolean_dom.zig" && r.symbol == "KeyEntry" &&
        r.startLine == 1482 && r.endLine == 1488) = true ∧
    sourceSlices.any (fun r =>
      r.path == "python/src/zigolean_dom.zig" && r.symbol == "KeyCache" &&
        r.startLine == 1490 && r.endLine == 1497) = true ∧
    sourceSlices.any (fun r =>
      r.path == "python/src/zigolean_dom.zig" && r.symbol == "key_cache_slots" &&
        r.startLine == 1467 && r.endLine == 1467) = true := by
  decide

/-! ## Fixed layout geometry -/

/-- The byte offset of slot `i` in the supplied layout. -/
abbrev kcSlotBase (i : Nat) : Nat := i * 32
abbrev kcSlotTagOffset (i : Nat) : Nat := i * 32
abbrev kcSlotPayloadOffset (i : Nat) : Nat := i * 32 + 8
abbrev kcSlotPtrOffset (i : Nat) : Nat := i * 32 + 8
abbrev kcSlotLenOffset (i : Nat) : Nat := i * 32 + 16
abbrev kcSlotObjOffset (i : Nat) : Nat := i * 32 + 24
abbrev kcSlotsEnd : Nat := 16384
abbrev kcUsedOffset : Nat := 16384
abbrev kcMissStreakOffset : Nat := 16388
abbrev kcDisabledOffset : Nat := 16392
abbrev kcCacheSize : Nat := 16400

theorem kcSlotBase_eq (i : Nat) :
    keyCacheSourceLayout.slotBase i = kcSlotBase i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotBase]
theorem kcSlotTagOffset_eq (i : Nat) :
    keyCacheSourceLayout.slotTagOffset i = kcSlotTagOffset i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotTagOffset
    KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotTagOffset, kcSlotBase]
theorem kcSlotPayloadOffset_eq (i : Nat) :
    keyCacheSourceLayout.slotPayloadOffset i = kcSlotPayloadOffset i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotPayloadOffset
    KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotPayloadOffset, kcSlotBase]
theorem kcSlotPtrOffset_eq (i : Nat) :
    keyCacheSourceLayout.slotPtrOffset i = kcSlotPtrOffset i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotPtrOffset
    KeyCacheLayout.slotPayloadOffset KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotPtrOffset, kcSlotPayloadOffset, kcSlotBase]
theorem kcSlotLenOffset_eq (i : Nat) :
    keyCacheSourceLayout.slotLenOffset i = kcSlotLenOffset i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotLenOffset
    KeyCacheLayout.slotPayloadOffset KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotLenOffset, kcSlotPayloadOffset, kcSlotBase]
theorem kcSlotObjOffset_eq (i : Nat) :
    keyCacheSourceLayout.slotObjOffset i = kcSlotObjOffset i := by
  unfold keyCacheSourceLayout KeyCacheLayout.slotObjOffset
    KeyCacheLayout.slotPayloadOffset KeyCacheLayout.slotBase
  simp [keyCacheLayoutLP64, kcSlotObjOffset, kcSlotPayloadOffset, kcSlotBase]

theorem kcSlotsEnd_eq : keyCacheSourceLayout.slotsEnd = kcSlotsEnd := by
  decide
theorem kcUsedOffset_eq : keyCacheSourceLayout.usedOffset = kcUsedOffset := by
  decide
theorem kcMissStreakOffset_eq :
    keyCacheSourceLayout.missStreakOffset = kcMissStreakOffset := by
  decide
theorem kcDisabledOffset_eq :
    keyCacheSourceLayout.disabledOffset = kcDisabledOffset := by
  decide
theorem kcCacheSize_eq : keyCacheSourceLayout.size = kcCacheSize := by
  decide

theorem kcSlotsEnd_eq_count : keyCacheSlots * 32 = kcSlotsEnd := by
  decide

/-! ## Cell byte and word helpers -/

/-- The byte at a slot's presence-tag offset. -/
def kcTagByte (c : Cell) (i : Nat) : UInt8 := c.bytes (kcSlotTagOffset i)

/-- The decoded `KeyEntry` payload bytes at slot `i`: pointer word, length and
object identity, all little-endian at the supplied layout offsets. -/
def kcDecodeEntry (c : Cell) (i : Nat) : KeyEntrySource :=
  { ptrWord := c.bytesNat (kcSlotPtrOffset i) 8
    len := c.bytesNat (kcSlotLenOffset i) 4
    obj := c.bytesNat (kcSlotObjOffset i) 8 }

/-- Decode one optional slot.  Tag byte `0` is `none`, tag byte `1` is the
present payload; other tag bytes are not a valid optional representation and
decode as `none`, which is harmless under the valid-cell invariant. -/
def kcDecodeSlot (c : Cell) (i : Nat) : Option KeyEntrySource :=
  if kcTagByte c i = 0 then none
  else if kcTagByte c i = 1 then some (kcDecodeEntry c i)
  else none

/-- Decode the entire `KeyCache` cell into the logical image. -/
def kcDecode (c : Cell) : KeyCacheImage :=
  { slots := (List.range keyCacheSlots).map (fun i => kcDecodeSlot c i)
    used := c.bytesNat kcUsedOffset 4
    missStreak := c.bytesNat kcMissStreakOffset 4
    disabled := decide (c.bytes kcDisabledOffset = 1) }

/-- The byte-level validity of a `KeyCache` cell: exact extent, initialized
presence-tag bytes and present payload fields, valid optional tag bytes, and
initialized scalar fields with a boolean `disabled` byte. -/
structure KeyCacheCellValid (c : Cell) : Prop where
  extent_eq : c.extent = kcCacheSize
  tag_init : ∀ i, i < keyCacheSlots → c.init (kcSlotTagOffset i) = true
  tag_valid : ∀ i, i < keyCacheSlots →
    kcTagByte c i = 0 ∨ kcTagByte c i = 1
  present_init : ∀ i, i < keyCacheSlots → kcTagByte c i = 1 →
    (∀ k, k < 8 → c.init (kcSlotPtrOffset i + k) = true) ∧
    (∀ k, k < 4 → c.init (kcSlotLenOffset i + k) = true) ∧
    (∀ k, k < 8 → c.init (kcSlotObjOffset i + k) = true)
  used_init : ∀ k, k < 4 → c.init (kcUsedOffset + k) = true
  miss_init : ∀ k, k < 4 → c.init (kcMissStreakOffset + k) = true
  disabled_init : c.init kcDisabledOffset = true
  disabled_valid : c.bytes kcDisabledOffset = 0 ∨ c.bytes kcDisabledOffset = 1

/-! ## Byte write/pruning facts for M1 cells -/

private theorem alloc_bytesNat_lt_pow (a : Zjson.Semantics.Model.Alloc)
    (base n : Nat) :
    Zjson.Semantics.Model.Ptr.bytesNat a base n < 2 ^ (8 * n) := by
  induction n generalizing base with
  | zero => simp [Zjson.Semantics.Model.Ptr.bytesNat]
  | succ n ih =>
      simp only [Zjson.Semantics.Model.Ptr.bytesNat]
      have hbyte : (a.bytes (base + n)).toNat < 2 ^ 8 := by
        simpa using (a.bytes (base + n)).toNat_lt
      have hpow := ih (base := base)
      have hshift : Nat.shiftLeft (a.bytes (base + n)).toNat (8 * n) =
          (a.bytes (base + n)).toNat * 2 ^ (8 * n) := Nat.shiftLeft_eq _ _
      rw [hshift]
      have h1 : (a.bytes (base + n)).toNat * 2 ^ (8 * n) ≤
          255 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ (by omega)
      have h2 : Zjson.Semantics.Model.Ptr.bytesNat a base n < 2 ^ (8 * n) :=
        ih base
      have h3 : 255 * 2 ^ (8 * n) + Zjson.Semantics.Model.Ptr.bytesNat a base n <
          255 * 2 ^ (8 * n) + 2 ^ (8 * n) :=
        Nat.add_lt_add_left h2 _
      have h4 : 255 * 2 ^ (8 * n) + 2 ^ (8 * n) = 2 ^ 8 * 2 ^ (8 * n) := by
        rw [show (2 : Nat) ^ 8 = 256 by decide]
        omega
      have hle : (a.bytes (base + n)).toNat * 2 ^ (8 * n) +
          Zjson.Semantics.Model.Ptr.bytesNat a base n ≤
          255 * 2 ^ (8 * n) + Zjson.Semantics.Model.Ptr.bytesNat a base n :=
        Nat.add_le_add_right h1 _
      have hlt := Nat.lt_of_le_of_lt hle h3
      rw [h4] at hlt
      have hpow8 : 2 ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
      rwa [hpow8]

private theorem cell_bytesNat_lt_pow (c : Cell) (base n : Nat) :
    c.bytesNat base n < 2 ^ (8 * n) := by
  simpa [Cell.bytesNat] using alloc_bytesNat_lt_pow c.toAlloc base n

private theorem bytesNat_congr_cells (c c' : Cell) (base n : Nat)
    (h : ∀ j, j < n → c'.bytes (base + j) = c.bytes (base + j)) :
    c'.bytesNat base n = c.bytesNat base n := by
  unfold Cell.bytesNat
  exact Zjson.Semantics.Model.Ptr.bytesNat_congr c.toAlloc c'.toAlloc base n h

private theorem writeBytes_get_word (c : Cell) (base v n : Nat) {j : Nat}
    (hj : j < n) :
    (c.writeBytes base v n).bytes (base + j) =
      Zjson.Semantics.Model.wordByte v j := by
  have hlt : base + j < base + n := Nat.add_lt_add_left hj base
  have hge : base ≤ base + j := Nat.le_add_right base j
  have hsub : base + j - base = j := Nat.add_sub_cancel_left base j
  simp [Cell.writeBytes, hlt, hge, hsub, Zjson.Semantics.Model.wordByte,
    Nat.shiftRight_eq_div_pow]

private theorem writeBytes_bytes_other (c : Cell) (base v n : Nat) {j : Nat}
    (hnot : ¬ (base ≤ j ∧ j < base + n)) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  unfold Cell.writeBytes
  have hc : ¬ (j < base + n ∧ base ≤ j) := fun h => hnot ⟨h.2, h.1⟩
  simp [hc]

private theorem writeBytes_init_other (c : Cell) (base v n : Nat) {j : Nat}
    (hnot : ¬ (base ≤ j ∧ j < base + n)) :
    (c.writeBytes base v n).init j = c.init j := by
  unfold Cell.writeBytes
  have hc : ¬ (j < base + n ∧ base ≤ j) := fun h => hnot ⟨h.2, h.1⟩
  simp [hc]

private theorem bytesNat_write_same (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).bytesNat base n = v % 2 ^ (8 * n) := by
  unfold Cell.bytesNat
  rw [Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (c.writeBytes base v n).toAlloc base v n]
  intro j hj
  exact writeBytes_get_word c base v n hj

private theorem bytesNat_write_disjoint (c : Cell) (base v n base' n' : Nat)
    (hdisj : base + n ≤ base' ∨ base' + n' ≤ base) :
    (c.writeBytes base v n).bytesNat base' n' = c.bytesNat base' n' := by
  apply bytesNat_congr_cells
  intro j hj
  apply writeBytes_bytes_other
  rcases hdisj with h | h <;> omega

/-! ## Presence tags, initialization and zeroed slots -/

/-- The source `@memset(cache.slots[0..], null)`: zero every byte of the slot
region and mark it initialized. -/
def kcZeroSlots (c : Cell) : Cell :=
  { c with
    bytes := fun j => if j < kcSlotsEnd then 0 else c.bytes j
    init := fun j => if j < kcSlotsEnd then true else c.init j }

/-- Source `cache.used = v`. -/
def kcSetUsed (c : Cell) (v : Nat) : Cell :=
  c.writeBytes kcUsedOffset v 4

/-- Source `cache.miss_streak = v`. -/
def kcSetMissStreak (c : Cell) (v : Nat) : Cell :=
  c.writeBytes kcMissStreakOffset v 4

/-- Source `cache.disabled = b`. -/
def kcSetDisabled (c : Cell) (b : Bool) : Cell :=
  c.writeBytes kcDisabledOffset (if b then 1 else 0) 1

/-- Source `Fused.keyCache` initialization: zero slots, then set `used`,
`miss_streak` and `disabled` to their defaults. -/
def kcInitEmpty (c : Cell) : Cell :=
  (((kcZeroSlots c).writeBytes kcUsedOffset 0 4).writeBytes
    kcMissStreakOffset 0 4).writeBytes kcDisabledOffset 0 1

theorem kcInitEmpty_eq_stores (c : Cell) :
    kcInitEmpty c =
      kcSetDisabled (kcSetMissStreak (kcSetUsed (kcZeroSlots c) 0) 0) false := by
  rfl

private theorem kc_writeBytes_tag_preserved (c : Cell) (base v n : Nat) {i : Nat}
    (h : ¬ (base ≤ kcSlotTagOffset i ∧ kcSlotTagOffset i < base + n)) :
    kcTagByte (c.writeBytes base v n) i = kcTagByte c i := by
  unfold kcTagByte
  exact writeBytes_bytes_other c base v n h

private theorem map_range_none {α : Type} {f : Nat → Option α} {n : Nat}
    (h : ∀ i, i < n → f i = none) :
    (List.range n).map f = List.replicate n (none : Option α) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · have h1 : ((List.range n).map f)[k]? = some (f k) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
      simp
    have h2 : (List.replicate n (none : Option α))[k]? = some none := by
      rw [List.getElem?_eq_getElem (by simp [hk])]
      simp
    rw [h1, h2, h k hk]
  · have h1 : ((List.range n).map f)[k]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    have h2 : (List.replicate n (none : Option α))[k]? = none := by
      rw [List.getElem?_eq_none (by simp; omega)]
    rw [h1, h2]

theorem kcZeroSlots_tag (c : Cell) {i : Nat} (hi : i < keyCacheSlots) :
    kcTagByte (kcZeroSlots c) i = 0 := by
  have hlt : kcSlotTagOffset i < kcSlotsEnd := by
    have hmul : i * 32 < keyCacheSlots * 32 :=
      Nat.mul_lt_mul_of_pos_right hi (by decide)
    simpa [kcSlotTagOffset, kcSlotsEnd, kcSlotsEnd_eq_count] using hmul
  simp [kcTagByte, kcZeroSlots, hlt]

theorem kcDecodeSlot_zeroSlots (c : Cell) {i : Nat} (hi : i < keyCacheSlots) :
    kcDecodeSlot (kcZeroSlots c) i = none := by
  unfold kcDecodeSlot
  rw [kcZeroSlots_tag c hi]
  simp

theorem kcDecodeSlot_writeTag_none (c : Cell) (i : Nat) :
    kcDecodeSlot (c.writeBytes (kcSlotTagOffset i) 0 1) i = none := by
  have htag : kcTagByte (c.writeBytes (kcSlotTagOffset i) 0 1) i = 0 := by
    unfold kcTagByte
    rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    rfl
  simp [kcDecodeSlot, htag]

theorem kcInitEmpty_tag (c : Cell) {i : Nat} (hi : i < keyCacheSlots) :
    kcTagByte (kcInitEmpty c) i = 0 := by
  have hlt : i * 32 < 16384 := by
    have hmul : i * 32 < keyCacheSlots * 32 :=
      Nat.mul_lt_mul_of_pos_right hi (by decide)
    simpa [kcSlotsEnd_eq_count] using hmul
  unfold kcInitEmpty
  rw [kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcDisabledOffset]; omega),
    kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcMissStreakOffset]; omega),
    kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcUsedOffset]; omega)]
  exact kcZeroSlots_tag c hi

theorem kcInitEmpty_slots (c : Cell) :
    (kcDecode (kcInitEmpty c)).slots =
      List.replicate keyCacheSlots (none : Option KeyEntrySource) := by
  unfold kcDecode
  apply map_range_none
  intro i hi
  unfold kcDecodeSlot
  rw [kcInitEmpty_tag c hi]
  simp

private theorem kc_bytesNat_preserved_disjoint (c : Cell) (base v n base' n' : Nat)
    (hdisj : base + n ≤ base' ∨ base' + n' ≤ base) :
    (c.writeBytes base v n).bytesNat base' n' = c.bytesNat base' n' :=
  bytesNat_write_disjoint c base v n base' n' hdisj

theorem kcInitEmpty_used (c : Cell) :
    (kcDecode (kcInitEmpty c)).used = 0 := by
  unfold kcDecode kcInitEmpty
  have hdisj1 : kcDisabledOffset + 1 ≤ kcUsedOffset ∨
      kcUsedOffset + 4 ≤ kcDisabledOffset := by
    simp [kcDisabledOffset, kcUsedOffset]
  have hdisj2 : kcMissStreakOffset + 4 ≤ kcUsedOffset ∨
      kcUsedOffset + 4 ≤ kcMissStreakOffset := by
    simp [kcMissStreakOffset, kcUsedOffset]
  rw [kc_bytesNat_preserved_disjoint _ _ _ _ _ _ hdisj1,
    kc_bytesNat_preserved_disjoint _ _ _ _ _ _ hdisj2]
  rw [bytesNat_write_same]

theorem kcInitEmpty_missStreak (c : Cell) :
    (kcDecode (kcInitEmpty c)).missStreak = 0 := by
  unfold kcDecode kcInitEmpty
  have hdisj : kcDisabledOffset + 1 ≤ kcMissStreakOffset ∨
      kcMissStreakOffset + 4 ≤ kcDisabledOffset := by
    simp [kcDisabledOffset, kcMissStreakOffset]
  rw [kc_bytesNat_preserved_disjoint _ _ _ _ _ _ hdisj]
  rw [bytesNat_write_same]

theorem kcInitEmpty_disabled (c : Cell) :
    (kcDecode (kcInitEmpty c)).disabled = false := by
  unfold kcDecode kcInitEmpty
  have hbyte : ((((kcZeroSlots c).writeBytes kcUsedOffset 0 4).writeBytes
      kcMissStreakOffset 0 4).writeBytes kcDisabledOffset 0 1).bytes
        kcDisabledOffset = 0 := by
    rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    rfl
  simp [hbyte]

/-- The full decoded initialization result is the empty cache image. -/
theorem kcInitEmpty_decode (c : Cell) :
    kcDecode (kcInitEmpty c) = emptyKeyCacheImage keyCacheSourceLayout := by
  cases h : kcDecode (kcInitEmpty c) with
  | mk slots used miss disabled =>
      have hs := kcInitEmpty_slots c
      have hu := kcInitEmpty_used c
      have hm := kcInitEmpty_missStreak c
      have hd := kcInitEmpty_disabled c
      simp only [h] at hs hu hm hd
      simp [emptyKeyCacheImage, keyCacheSourceLayout, keyCacheLayoutLP64,
        hs, hu, hm, hd]

/-! ## Entry ranges, slot writes and optional-array updates -/

/-- A stored `KeyEntry`'s fields fit the little-endian widths of the supplied
layout: 8-byte pointer word, 4-byte length and 8-byte object identity. -/
def KeyCacheEntryInRange (e : KeyEntrySource) : Prop :=
  e.ptrWord < 2 ^ 64 ∧ e.len < 2 ^ 32 ∧ e.obj < 2 ^ 64

/-- Cache-image validity: the load and miss bounds hold and every present
entry fits its fields and the cache key bound. -/
def KeyCacheImageValid (kc : KeyCacheImage) : Prop :=
  kc.used ≤ keyCacheMaxLoad ∧ kc.missStreak ≤ keyCacheDisableAfter ∧
    (∀ s ∈ kc.slots, ∀ e, s = some e →
      KeyCacheEntryInRange e ∧ e.len ≤ keyCacheMaxKey) ∧
    kc.used = (kc.slots.filterMap id).length

/-- Source `cache.slots[i] = null`: clear the optional slot's presence tag. -/
def kcWriteSlotNone (c : Cell) (i : Nat) : Cell :=
  c.writeBytes (kcSlotTagOffset i) 0 1

/-- Source `cache.slots[i] = .{ .ptr = p, .len = len, .obj = obj }`: set the
presence tag to `1` and store the three little-endian payload fields. -/
def kcWriteSlotSome (c : Cell) (i : Nat) (e : KeyEntrySource) : Cell :=
  let c1 := c.writeBytes (kcSlotTagOffset i) 1 1
  let c2 := c1.writeBytes (kcSlotPtrOffset i) e.ptrWord 8
  let c3 := c2.writeBytes (kcSlotLenOffset i) e.len 4
  c3.writeBytes (kcSlotObjOffset i) e.obj 8

private theorem kcSlotWindowDisjoint {i j : Nat} (hij : i ≠ j) :
    i * 32 + 32 ≤ j * 32 ∨ j * 32 + 32 ≤ i * 32 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · left
    have hle : i + 1 ≤ j := Nat.succ_le_of_lt h
    have hmul := Nat.mul_le_mul_right 32 hle
    simpa [Nat.add_mul] using hmul
  · right
    have hle : j + 1 ≤ i := Nat.succ_le_of_lt h
    have hmul := Nat.mul_le_mul_right 32 hle
    simpa [Nat.add_mul] using hmul

private theorem kc_writeBytes4_bytes_other (c : Cell)
    (b1 v1 n1 b2 v2 n2 b3 v3 n3 b4 v4 n4 : Nat) (j : Nat)
    (h1 : ¬ (b1 ≤ j ∧ j < b1 + n1))
    (h2 : ¬ (b2 ≤ j ∧ j < b2 + n2))
    (h3 : ¬ (b3 ≤ j ∧ j < b3 + n3))
    (h4 : ¬ (b4 ≤ j ∧ j < b4 + n4)) :
    ((((c.writeBytes b1 v1 n1).writeBytes b2 v2 n2).writeBytes b3 v3 n3).writeBytes
      b4 v4 n4).bytes j = c.bytes j := by
  rw [writeBytes_bytes_other _ b4 v4 n4 h4,
    writeBytes_bytes_other _ b3 v3 n3 h3,
    writeBytes_bytes_other _ b2 v2 n2 h2,
    writeBytes_bytes_other _ b1 v1 n1 h1]

private theorem kc_writeBytes4_bytesNat_other (c : Cell)
    (b1 v1 n1 b2 v2 n2 b3 v3 n3 b4 v4 n4 off width : Nat)
    (h1 : b1 + n1 ≤ off ∨ off + width ≤ b1)
    (h2 : b2 + n2 ≤ off ∨ off + width ≤ b2)
    (h3 : b3 + n3 ≤ off ∨ off + width ≤ b3)
    (h4 : b4 + n4 ≤ off ∨ off + width ≤ b4) :
    ((((c.writeBytes b1 v1 n1).writeBytes b2 v2 n2).writeBytes b3 v3 n3).writeBytes
      b4 v4 n4).bytesNat off width = c.bytesNat off width := by
  rw [bytesNat_write_disjoint _ b4 v4 n4 _ _ h4,
    bytesNat_write_disjoint _ b3 v3 n3 _ _ h3,
    bytesNat_write_disjoint _ b2 v2 n2 _ _ h2,
    bytesNat_write_disjoint _ b1 v1 n1 _ _ h1]

private theorem kcSlotWrite_tag_other (c : Cell) (i : Nat) (e : KeyEntrySource)
    {j : Nat} (hij : i ≠ j) :
    kcTagByte (kcWriteSlotSome c i e) j = kcTagByte c j := by
  have hwin := kcSlotWindowDisjoint hij
  have h1 : ¬ (kcSlotTagOffset i ≤ kcSlotTagOffset j ∧
      kcSlotTagOffset j < kcSlotTagOffset i + 1) := by
    simp [kcSlotTagOffset]; omega
  have h2 : ¬ (kcSlotPtrOffset i ≤ kcSlotTagOffset j ∧
      kcSlotTagOffset j < kcSlotPtrOffset i + 8) := by
    simp [kcSlotTagOffset, kcSlotPtrOffset]; omega
  have h3 : ¬ (kcSlotLenOffset i ≤ kcSlotTagOffset j ∧
      kcSlotTagOffset j < kcSlotLenOffset i + 4) := by
    simp [kcSlotTagOffset, kcSlotLenOffset]; omega
  have h4 : ¬ (kcSlotObjOffset i ≤ kcSlotTagOffset j ∧
      kcSlotTagOffset j < kcSlotObjOffset i + 8) := by
    simp [kcSlotTagOffset, kcSlotObjOffset]; omega
  unfold kcWriteSlotSome
  exact kc_writeBytes4_bytes_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
    (kcSlotTagOffset j) h1 h2 h3 h4

private theorem kcSlotWriteSome_tag (c : Cell) (i : Nat) (e : KeyEntrySource) :
    kcTagByte (kcWriteSlotSome c i e) i = 1 := by
  unfold kcWriteSlotSome
  rw [kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcSlotObjOffset]; omega),
    kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcSlotLenOffset]; omega),
    kc_writeBytes_tag_preserved _ _ _ _ (by
        simp [kcSlotTagOffset, kcSlotPtrOffset]; omega)]
  unfold kcTagByte
  rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
  rfl

private theorem kcSlotWriteSome_ptr_mod (c : Cell) (i : Nat)
    (e : KeyEntrySource) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotPtrOffset i) 8 =
      e.ptrWord % 2 ^ (8 * 8) := by
  unfold kcWriteSlotSome
  have hobj : kcSlotObjOffset i + 8 ≤ kcSlotPtrOffset i ∨
      kcSlotPtrOffset i + 8 ≤ kcSlotObjOffset i := by
    simp [kcSlotObjOffset, kcSlotPtrOffset]
  have hlen : kcSlotLenOffset i + 4 ≤ kcSlotPtrOffset i ∨
      kcSlotPtrOffset i + 8 ≤ kcSlotLenOffset i := by
    simp [kcSlotLenOffset, kcSlotPtrOffset]
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hobj,
    bytesNat_write_disjoint _ _ _ _ _ _ hlen,
    bytesNat_write_same]

private theorem kcSlotWriteSome_len_mod (c : Cell) (i : Nat)
    (e : KeyEntrySource) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotLenOffset i) 4 =
      e.len % 2 ^ (8 * 4) := by
  unfold kcWriteSlotSome
  have hobj : kcSlotObjOffset i + 8 ≤ kcSlotLenOffset i ∨
      kcSlotLenOffset i + 4 ≤ kcSlotObjOffset i := by
    simp [kcSlotObjOffset, kcSlotLenOffset]
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hobj,
    bytesNat_write_same]

private theorem kcSlotWriteSome_obj_mod (c : Cell) (i : Nat)
    (e : KeyEntrySource) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotObjOffset i) 8 =
      e.obj % 2 ^ (8 * 8) := by
  unfold kcWriteSlotSome
  rw [bytesNat_write_same]

private theorem kcSlotWriteSome_ptr (c : Cell) (i : Nat)
    (e : KeyEntrySource) (he : KeyCacheEntryInRange e) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotPtrOffset i) 8 = e.ptrWord := by
  rw [kcSlotWriteSome_ptr_mod]
  rw [show 8 * 8 = 64 by decide]
  exact Nat.mod_eq_of_lt he.1

private theorem kcSlotWriteSome_len (c : Cell) (i : Nat)
    (e : KeyEntrySource) (he : KeyCacheEntryInRange e) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotLenOffset i) 4 = e.len := by
  rw [kcSlotWriteSome_len_mod]
  rw [show 8 * 4 = 32 by decide]
  exact Nat.mod_eq_of_lt he.2.1

private theorem kcSlotWriteSome_obj (c : Cell) (i : Nat)
    (e : KeyEntrySource) (he : KeyCacheEntryInRange e) :
    (kcWriteSlotSome c i e).bytesNat (kcSlotObjOffset i) 8 = e.obj := by
  rw [kcSlotWriteSome_obj_mod]
  rw [show 8 * 8 = 64 by decide]
  exact Nat.mod_eq_of_lt he.2.2

theorem kcDecodeEntry_writeSlotSome (c : Cell) (i : Nat)
    (e : KeyEntrySource) (he : KeyCacheEntryInRange e) :
    kcDecodeEntry (kcWriteSlotSome c i e) i = e := by
  have hp := kcSlotWriteSome_ptr c i e he
  have hl := kcSlotWriteSome_len c i e he
  have ho := kcSlotWriteSome_obj c i e he
  cases e with
  | mk pw ln ob =>
      simp [kcDecodeEntry, hp, hl, ho]

theorem kcDecodeSlot_writeSlotSome (c : Cell) (i : Nat)
    (e : KeyEntrySource) (hi : i < keyCacheSlots)
    (he : KeyCacheEntryInRange e) :
    kcDecodeSlot (kcWriteSlotSome c i e) i = some e := by
  have htag := kcSlotWriteSome_tag c i e
  have hdec := kcDecodeEntry_writeSlotSome c i e he
  simp [kcDecodeSlot, hdec, htag]

theorem kcDecodeSlot_writeSlotNone (c : Cell) (i : Nat) :
    kcDecodeSlot (kcWriteSlotNone c i) i = none := by
  apply kcDecodeSlot_writeTag_none c i

private theorem kcSlotWriteSome_bytes_other (c : Cell) (i : Nat)
    (e : KeyEntrySource) {j : Nat} (hij : i ≠ j) :
    (kcWriteSlotSome c i e).bytes (kcSlotTagOffset j) =
        c.bytes (kcSlotTagOffset j) ∧
      (kcWriteSlotSome c i e).bytesNat (kcSlotPtrOffset j) 8 =
        c.bytesNat (kcSlotPtrOffset j) 8 ∧
      (kcWriteSlotSome c i e).bytesNat (kcSlotLenOffset j) 4 =
        c.bytesNat (kcSlotLenOffset j) 4 ∧
      (kcWriteSlotSome c i e).bytesNat (kcSlotObjOffset j) 8 =
        c.bytesNat (kcSlotObjOffset j) 8 := by
  have hwin := kcSlotWindowDisjoint hij
  unfold kcWriteSlotSome
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact kc_writeBytes4_bytes_other c
      (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
      (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
      (kcSlotTagOffset j)
      (by simp [kcSlotTagOffset]; omega) (by simp [kcSlotTagOffset, kcSlotPtrOffset]; omega)
      (by simp [kcSlotTagOffset, kcSlotLenOffset]; omega)
      (by simp [kcSlotTagOffset, kcSlotObjOffset]; omega)
  · exact kc_writeBytes4_bytesNat_other c
      (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
      (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
      (kcSlotPtrOffset j) 8
      (by simp [kcSlotTagOffset, kcSlotPtrOffset]; omega)
      (by simp [kcSlotPtrOffset]; omega)
      (by simp [kcSlotLenOffset, kcSlotPtrOffset]; omega)
      (by simp [kcSlotObjOffset, kcSlotPtrOffset]; omega)
  · exact kc_writeBytes4_bytesNat_other c
      (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
      (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
      (kcSlotLenOffset j) 4
      (by simp [kcSlotTagOffset, kcSlotLenOffset]; omega)
      (by simp [kcSlotPtrOffset, kcSlotLenOffset]; omega)
      (by simp [kcSlotLenOffset]; omega)
      (by simp [kcSlotObjOffset, kcSlotLenOffset]; omega)
  · exact kc_writeBytes4_bytesNat_other c
      (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
      (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
      (kcSlotObjOffset j) 8
      (by simp [kcSlotTagOffset, kcSlotObjOffset]; omega)
      (by simp [kcSlotPtrOffset, kcSlotObjOffset]; omega)
      (by simp [kcSlotLenOffset, kcSlotObjOffset]; omega)
      (by simp [kcSlotObjOffset]; omega)

theorem kcDecodeSlot_writeSlotSome_other (c : Cell) (i : Nat)
    (e : KeyEntrySource) {j : Nat} (hij : i ≠ j) :
    kcDecodeSlot (kcWriteSlotSome c i e) j = kcDecodeSlot c j := by
  have h := kcSlotWriteSome_bytes_other c i e hij
  rcases h with ⟨htag, hptr, hlen, hobj⟩
  unfold kcDecodeSlot kcDecodeEntry kcTagByte
  rw [htag, hptr, hlen, hobj]

/-! ## Pointer-field codec and document-content fidelity -/

/-- A supplied raw-word ↔ M1 pointer codec for `KeyEntry.ptr` fields.  The
`wordOf` map is partial (a pointer outside the supplied codec domain has no
stored word) and both directions are mutual inverses on their domain.  Words
are representable in the 8-byte `ptr` field. -/
structure KeyEntryPtrCodec where
  wordOf : Ptr → Option Nat
  ptrOf : Nat → Option Ptr
  word_lt : ∀ (p : Ptr) (w : Nat), wordOf p = some w → w < 2 ^ 64
  sound_word : ∀ (p : Ptr) (w : Nat), wordOf p = some w → ptrOf w = some p
  sound_ptr : ∀ (w : Nat) (p : Ptr), ptrOf w = some p → wordOf p = some w

/-- The pointer domain of a document-relative codec: the pointer has the same
document cell provenance and pointer flags as `base` and lies at or after its
base offset. -/
@[reducible] def docPtrDom (base p : Ptr) : Prop :=
  p.prov = base.prov ∧ p.width = base.width ∧ p.isConst = base.isConst ∧
    p.borrowed = base.borrowed ∧ base.offset ≤ p.offset

def docPtrWord (base : Ptr) (span : Nat) (p : Ptr) : Option Nat :=
  if docPtrDom base p ∧ p.offset - base.offset < span then
    some (p.offset - base.offset)
  else none

def docPtrOf (base : Ptr) (span : Nat) (w : Nat) : Option Ptr :=
  if w < span then some { base with offset := base.offset + w } else none

private theorem docPtrOf_word {base : Ptr} {span w : Nat} {p : Ptr}
    (h : docPtrWord base span p = some w) :
    docPtrOf base span w = some p := by
  unfold docPtrWord at h
  split at h
  · rename_i hcond
    injection h with hw
    subst hw
    obtain ⟨hdom, hlt⟩ := hcond
    unfold docPtrOf
    rw [if_pos hlt]
    have hp : p = { base with offset := base.offset + (p.offset - base.offset) } := by
      cases p with
      | mk pprov poff pwidth pconst pborrow =>
          cases base with
          | mk bprov boff bwidth bconst bborrow =>
              simp [docPtrDom] at hdom
              rcases hdom with ⟨h1, h2, h3, h4, h5⟩
              simp only [h1, h2, h3, h4]
              congr 1
              omega
    exact congrArg some hp.symm
  · cases h

private theorem docPtrWord_of_ptr {base : Ptr} {span w : Nat} {p : Ptr}
    (hspan : span < 2 ^ 64) (h : docPtrOf base span w = some p) :
    docPtrWord base span p = some w ∧ w < 2 ^ 64 := by
  unfold docPtrOf at h
  split at h
  · rename_i hlt
    injection h with hp
    subst hp
    have hsub : (base.offset + w) - base.offset = w := Nat.add_sub_cancel_left _ _
    have hdom : docPtrDom base { base with offset := base.offset + w } := by
      simp [docPtrDom]
    have hword : docPtrWord base span
        { base with offset := base.offset + w } = some w := by
      unfold docPtrWord
      have hcond : docPtrDom base { base with offset := base.offset + w } ∧
          ({ base with offset := base.offset + w } : Ptr).offset - base.offset < span := by
        refine ⟨hdom, ?_⟩
        simpa using hlt
      rw [if_pos hcond]
      simp [hsub]
    exact ⟨hword, by omega⟩
  · cases h

/-- The supplied document-relative codec for a document span of `span < 2^64`
bytes starting at `base`.  Its stored word is the byte offset into the
document, and decoding reconstructs the same M1 pointer with the document
cell's provenance and flags; this is an explicit codec, not `Ptr.rawRepr`
alone. -/
def docRelativeCodec (base : Ptr) (span : Nat) (hspan : span < 2 ^ 64) :
    KeyEntryPtrCodec where
  wordOf := docPtrWord base span
  ptrOf := docPtrOf base span
  word_lt := by
    intro p w hw
    unfold docPtrWord at hw
    split at hw
    · rename_i hcond
      injection hw with hw'
      subst hw'
      exact Nat.lt_trans hcond.2 hspan
    · cases hw
  sound_word := by
    intro p w hw
    exact docPtrOf_word hw
  sound_ptr := by
    intro w p hw
    exact (docPtrWord_of_ptr hspan hw).1

/-- The bytes stored in the caller's document at a stored entry's pointer
word, read through the supplied codec and M1 memory. -/
def KeyEntrySource.docBytes (m : Mem) (codec : KeyEntryPtrCodec)
    (e : KeyEntrySource) : List UInt8 :=
  match codec.ptrOf e.ptrWord with
  | none => []
  | some p =>
      (List.range e.len).map (fun i => memByte m p (p.offset + i * p.width))

/-- Map a layout-level entry to the logical `KeyEntry`, preserving the object
identity, length and document bytes read through the pointer codec. -/
def KeyEntrySource.toKeyEntryAt (m : Mem) (codec : KeyEntryPtrCodec)
    (e : KeyEntrySource) : KeyEntry :=
  { obj := e.obj, len := e.len, bytes := e.docBytes m codec }

/-- Map a layout-level cache image to the logical `KeyCacheState`, preserving
every slot, field and cached object identity, with each entry's bytes read from
the document through the pointer codec. -/
def KeyCacheImage.toKeyCacheStateAt (m : Mem) (codec : KeyEntryPtrCodec)
    (kc : KeyCacheImage) : KeyCacheState :=
  { slots := kc.slots.map (Option.map (fun e => e.toKeyEntryAt m codec))
    used := kc.used
    missStreak := kc.missStreak
    disabled := kc.disabled }

theorem KeyEntrySource.toKeyEntryAt_fields (m : Mem) (codec : KeyEntryPtrCodec)
    (e : KeyEntrySource) :
    (e.toKeyEntryAt m codec).obj = e.obj ∧
      (e.toKeyEntryAt m codec).len = e.len ∧
      (e.toKeyEntryAt m codec).bytes = e.docBytes m codec := by
  exact ⟨rfl, rfl, rfl⟩

theorem KeyEntrySource.toKeyEntryAt_matchesB (m : Mem)
    (codec : KeyEntryPtrCodec) (e : KeyEntrySource)
    (bytes : List UInt8) (len : Nat) :
    (e.toKeyEntryAt m codec).matchesB bytes len = true ↔
      e.len = len ∧ (e.docBytes m codec).take len = bytes.take len := by
  by_cases h1 : e.len = len
  · by_cases h2 : (e.docBytes m codec).take len = bytes.take len
    · simp [KeyEntry.matchesB, KeyEntrySource.toKeyEntryAt, h1, h2]
    · simp [KeyEntry.matchesB, KeyEntrySource.toKeyEntryAt, h1, h2]
  · simp [KeyEntry.matchesB, KeyEntrySource.toKeyEntryAt, h1]

theorem KeyEntrySource.docBytes_eq_of_ptr (m : Mem)
    (codec : KeyEntryPtrCodec) (e : KeyEntrySource) {p : Ptr}
    (hp : codec.ptrOf e.ptrWord = some p) :
    e.docBytes m codec =
      (List.range e.len).map (fun i => memByte m p (p.offset + i * p.width)) := by
  unfold KeyEntrySource.docBytes
  rw [hp]

/-- The source `KeyEntry.ptr` target is a live, readable caller-document span:
the stored word decodes to a width-one const pointer whose `len` bytes are
all readable in memory. -/
def KeyEntrySource.DocReadable (m : Mem) (codec : KeyEntryPtrCodec)
    (e : KeyEntrySource) : Prop :=
  ∃ p : Ptr, codec.ptrOf e.ptrWord = some p ∧ p.width = 1 ∧
    p.isConst = true ∧ ∀ i, i < e.len → p.Readable m i

/-- A cache cell preserves its caller document cells when every operation
writes only its own cell identity. -/
def KeyCacheDocPreserved (cacheId : AllocId) (m m' : Mem) : Prop :=
  ∀ (id : AllocId) (c : Cell), id ≠ cacheId → m.cells id = some c →
    m'.cells id = some c

private theorem keyCacheImage_ids_aux_at (m : Mem)
    (codec : KeyEntryPtrCodec) (slots : List (Option KeyEntrySource)) :
    (slots.map (Option.map (fun e => e.toKeyEntryAt m codec))).filterMap
        (fun s => Option.map KeyEntry.obj s) =
      slots.filterMap (Option.map KeyEntrySource.obj) := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | none => simpa [List.map_cons, List.filterMap, Option.map] using ih
      | some e =>
          simpa [List.map_cons, List.filterMap, Option.map,
            KeyEntrySource.toKeyEntryAt] using ih

theorem KeyCacheImage.toKeyCacheStateAt_ids (m : Mem)
    (codec : KeyEntryPtrCodec) (kc : KeyCacheImage) :
    (kc.toKeyCacheStateAt m codec).ids = kc.ids := by
  unfold KeyCacheImage.toKeyCacheStateAt KeyCacheState.ids KeyCacheImage.ids
  exact keyCacheImage_ids_aux_at m codec kc.slots

theorem KeyCacheImage.toKeyCacheStateAt_slots_length (m : Mem)
    (codec : KeyEntryPtrCodec) (kc : KeyCacheImage) :
    (kc.toKeyCacheStateAt m codec).slots.length = kc.slots.length := by
  simp [KeyCacheImage.toKeyCacheStateAt]

theorem KeyCacheImage.toKeyCacheStateAt_ownedBound_iff (m : Mem)
    (codec : KeyEntryPtrCodec) (kc : KeyCacheImage) (inv : Invocation) :
    (kc.toKeyCacheStateAt m codec).OwnedBound inv ↔ kc.ownedOccurs inv := by
  unfold KeyCacheState.OwnedBound KeyCacheImage.ownedOccurs
  rw [KeyCacheImage.toKeyCacheStateAt_ids]

theorem KeyCacheImage.toKeyCacheStateAt_fields (m : Mem)
    (codec : KeyEntryPtrCodec) (kc : KeyCacheImage) :
    (kc.toKeyCacheStateAt m codec).used = kc.used ∧
      (kc.toKeyCacheStateAt m codec).missStreak = kc.missStreak ∧
      (kc.toKeyCacheStateAt m codec).disabled = kc.disabled := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Scalar field reads, writes and cell validity -/

private theorem kcSlot_offsets_le_end {i : Nat} (hi : i < keyCacheSlots) :
    kcSlotTagOffset i + 1 ≤ kcSlotsEnd ∧
      kcSlotPtrOffset i + 8 ≤ kcSlotsEnd ∧
      kcSlotLenOffset i + 4 ≤ kcSlotsEnd ∧
      kcSlotObjOffset i + 8 ≤ kcSlotsEnd := by
  have hmul : i * 32 < keyCacheSlots * 32 :=
    Nat.mul_lt_mul_of_pos_right hi (by decide)
  have hlt : i * 32 < 16384 := by simpa [kcSlotsEnd_eq_count] using hmul
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [kcSlotsEnd, kcSlotTagOffset, kcSlotPtrOffset, kcSlotLenOffset,
      kcSlotObjOffset] <;>
    omega

private theorem kcDecodeSlot_scalar_other (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {i : Nat} (hi : i < keyCacheSlots) :
    kcDecodeSlot (c.writeBytes base v n) i = kcDecodeSlot c i := by
  have hoff := kcSlot_offsets_le_end hi
  have htag : kcTagByte (c.writeBytes base v n) i = kcTagByte c i := by
    unfold kcTagByte
    apply writeBytes_bytes_other
    intro h
    omega
  have hptr : (c.writeBytes base v n).bytesNat (kcSlotPtrOffset i) 8 =
      c.bytesNat (kcSlotPtrOffset i) 8 := by
    apply bytesNat_write_disjoint
    right
    omega
  have hlen : (c.writeBytes base v n).bytesNat (kcSlotLenOffset i) 4 =
      c.bytesNat (kcSlotLenOffset i) 4 := by
    apply bytesNat_write_disjoint
    right
    omega
  have hobj : (c.writeBytes base v n).bytesNat (kcSlotObjOffset i) 8 =
      c.bytesNat (kcSlotObjOffset i) 8 := by
    apply bytesNat_write_disjoint
    right
    omega
  unfold kcDecodeSlot kcDecodeEntry
  rw [htag, hptr, hlen, hobj]

private theorem map_range_congr {α : Type} {f g : Nat → α} {n : Nat}
    (h : ∀ i, i < n → f i = g i) :
    (List.range n).map f = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hprev : (List.range n).map f = (List.range n).map g :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      rw [List.range_succ, List.map_append, List.map_append, hprev]
      simp [h n (Nat.lt_succ_self n)]

private theorem kcDecode_slots_scalar (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) :
    (kcDecode (c.writeBytes base v n)).slots = (kcDecode c).slots := by
  unfold kcDecode
  apply List.ext_getElem?
  intro k
  by_cases hk : k < keyCacheSlots
  · have h1 : ((List.range keyCacheSlots).map (fun i =>
        kcDecodeSlot (c.writeBytes base v n) i))[k]? =
        some (kcDecodeSlot (c.writeBytes base v n) k) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
      simp
    have h2 : ((List.range keyCacheSlots).map (fun i =>
        kcDecodeSlot c i))[k]? = some (kcDecodeSlot c k) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
      simp
    rw [h1, h2, kcDecodeSlot_scalar_other c base v n hbase hk]
  · have h1 : ((List.range keyCacheSlots).map (fun i =>
        kcDecodeSlot (c.writeBytes base v n) i))[k]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    have h2 : ((List.range keyCacheSlots).map (fun i =>
        kcDecodeSlot c i))[k]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [h1, h2]

private theorem kcSlot_scalar_tag_byte (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {i : Nat} (hi : i < keyCacheSlots) :
    kcTagByte (c.writeBytes base v n) i = kcTagByte c i := by
  unfold kcTagByte
  apply writeBytes_bytes_other
  intro h
  have hoff := kcSlot_offsets_le_end hi
  omega

private theorem kcSlot_scalar_init (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {i : Nat} (hi : i < keyCacheSlots) :
    (c.writeBytes base v n).init (kcSlotTagOffset i) = c.init (kcSlotTagOffset i) := by
  apply writeBytes_init_other
  intro h
  have hoff := kcSlot_offsets_le_end hi
  omega

private theorem kcSlot_scalar_field_init (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {i : Nat} (hi : i < keyCacheSlots) :
    (c.writeBytes base v n).init (kcSlotPtrOffset i) = c.init (kcSlotPtrOffset i) ∧
    (c.writeBytes base v n).init (kcSlotLenOffset i) = c.init (kcSlotLenOffset i) ∧
    (c.writeBytes base v n).init (kcSlotObjOffset i) = c.init (kcSlotObjOffset i) := by
  have hoff := kcSlot_offsets_le_end hi
  refine ⟨?_, ?_, ?_⟩
  · apply writeBytes_init_other; intro h; omega
  · apply writeBytes_init_other; intro h; omega
  · apply writeBytes_init_other; intro h; omega

private theorem kcDecode_setUsed_slots (c : Cell) (v : Nat) :
    (kcDecode (kcSetUsed c v)).slots = (kcDecode c).slots :=
  kcDecode_slots_scalar c kcUsedOffset v 4 (by simp [kcUsedOffset, kcSlotsEnd])

private theorem kcDecode_setUsed_used (c : Cell) (v : Nat) :
    (kcDecode (kcSetUsed c v)).used = v % 2 ^ 32 := by
  unfold kcDecode kcSetUsed
  rw [bytesNat_write_same]

private theorem kcDecode_setUsed_miss (c : Cell) (v : Nat) :
    (kcDecode (kcSetUsed c v)).missStreak = (kcDecode c).missStreak := by
  unfold kcDecode kcSetUsed
  have hdisj : kcUsedOffset + 4 ≤ kcMissStreakOffset ∨
      kcMissStreakOffset + 4 ≤ kcUsedOffset := by decide
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hdisj]

private theorem kcDecode_setUsed_disabled (c : Cell) (v : Nat) :
    (kcDecode (kcSetUsed c v)).disabled = (kcDecode c).disabled := by
  unfold kcDecode kcSetUsed
  have hbyte : (c.writeBytes kcUsedOffset v 4).bytes kcDisabledOffset =
      c.bytes kcDisabledOffset := by
    apply writeBytes_bytes_other
    exact by decide
  simp [hbyte]

theorem kcDecode_setUsed (c : Cell) (v : Nat) :
    kcDecode (kcSetUsed c v) =
      { kcDecode c with used := v % 2 ^ 32 } := by
  have hs := kcDecode_setUsed_slots c v
  have hu := kcDecode_setUsed_used c v
  have hm := kcDecode_setUsed_miss c v
  have hd := kcDecode_setUsed_disabled c v
  cases h : kcDecode (kcSetUsed c v) with
  | mk s' u' m' d' =>
      simp only [h] at hs hu hm hd
      rw [hs, hu, hm, hd]

private theorem kcDecode_setMiss_slots (c : Cell) (v : Nat) :
    (kcDecode (kcSetMissStreak c v)).slots = (kcDecode c).slots :=
  kcDecode_slots_scalar c kcMissStreakOffset v 4
    (by simp [kcMissStreakOffset, kcSlotsEnd])

private theorem kcDecode_setMiss_used (c : Cell) (v : Nat) :
    (kcDecode (kcSetMissStreak c v)).used = (kcDecode c).used := by
  unfold kcDecode kcSetMissStreak
  have hdisj : kcMissStreakOffset + 4 ≤ kcUsedOffset ∨
      kcUsedOffset + 4 ≤ kcMissStreakOffset := by decide
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hdisj]

private theorem kcDecode_setMiss_miss (c : Cell) (v : Nat) :
    (kcDecode (kcSetMissStreak c v)).missStreak = v % 2 ^ 32 := by
  unfold kcDecode kcSetMissStreak
  rw [bytesNat_write_same]

private theorem kcDecode_setMiss_disabled (c : Cell) (v : Nat) :
    (kcDecode (kcSetMissStreak c v)).disabled = (kcDecode c).disabled := by
  unfold kcDecode kcSetMissStreak
  have hbyte : (c.writeBytes kcMissStreakOffset v 4).bytes kcDisabledOffset =
      c.bytes kcDisabledOffset := by
    apply writeBytes_bytes_other
    exact by decide
  simp [hbyte]

theorem kcDecode_setMissStreak (c : Cell) (v : Nat) :
    kcDecode (kcSetMissStreak c v) =
      { kcDecode c with missStreak := v % 2 ^ 32 } := by
  have hs := kcDecode_setMiss_slots c v
  have hu := kcDecode_setMiss_used c v
  have hm := kcDecode_setMiss_miss c v
  have hd := kcDecode_setMiss_disabled c v
  cases h : kcDecode (kcSetMissStreak c v) with
  | mk s' u' m' d' =>
      simp only [h] at hs hu hm hd
      rw [hs, hu, hm, hd]

private theorem kcDecode_setDisabled_slots (c : Cell) (b : Bool) :
    (kcDecode (kcSetDisabled c b)).slots = (kcDecode c).slots :=
  kcDecode_slots_scalar c kcDisabledOffset (if b then 1 else 0) 1
    (by simp [kcDisabledOffset, kcSlotsEnd])

private theorem kcDecode_setDisabled_used (c : Cell) (b : Bool) :
    (kcDecode (kcSetDisabled c b)).used = (kcDecode c).used := by
  unfold kcDecode kcSetDisabled
  have hdisj : kcDisabledOffset + 1 ≤ kcUsedOffset ∨
      kcUsedOffset + 4 ≤ kcDisabledOffset := by decide
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hdisj]

private theorem kcDecode_setDisabled_miss (c : Cell) (b : Bool) :
    (kcDecode (kcSetDisabled c b)).missStreak = (kcDecode c).missStreak := by
  unfold kcDecode kcSetDisabled
  have hdisj : kcDisabledOffset + 1 ≤ kcMissStreakOffset ∨
      kcMissStreakOffset + 4 ≤ kcDisabledOffset := by decide
  rw [bytesNat_write_disjoint _ _ _ _ _ _ hdisj]

private theorem kcDecode_setDisabled_disabled (c : Cell) (b : Bool) :
    (kcDecode (kcSetDisabled c b)).disabled = b := by
  unfold kcDecode kcSetDisabled
  cases b
  · change decide ((c.writeBytes kcDisabledOffset 0 1).bytes kcDisabledOffset = 1) = false
    rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    rfl
  · change decide ((c.writeBytes kcDisabledOffset 1 1).bytes kcDisabledOffset = 1) = true
    rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    rfl

theorem kcDecode_setDisabled (c : Cell) (b : Bool) :
    kcDecode (kcSetDisabled c b) =
      { kcDecode c with disabled := b } := by
  have hs := kcDecode_setDisabled_slots c b
  have hu := kcDecode_setDisabled_used c b
  have hm := kcDecode_setDisabled_miss c b
  have hd := kcDecode_setDisabled_disabled c b
  cases h : kcDecode (kcSetDisabled c b) with
  | mk s' u' m' d' =>
      simp only [h] at hs hu hm hd
      rw [hs, hu, hm, hd]

private theorem kc_writeBytes4_init_other (c : Cell)
    (b1 v1 n1 b2 v2 n2 b3 v3 n3 b4 v4 n4 : Nat) (j : Nat)
    (h1 : ¬ (b1 ≤ j ∧ j < b1 + n1))
    (h2 : ¬ (b2 ≤ j ∧ j < b2 + n2))
    (h3 : ¬ (b3 ≤ j ∧ j < b3 + n3))
    (h4 : ¬ (b4 ≤ j ∧ j < b4 + n4)) :
    ((((c.writeBytes b1 v1 n1).writeBytes b2 v2 n2).writeBytes b3 v3 n3).writeBytes
      b4 v4 n4).init j = c.init j := by
  rw [writeBytes_init_other _ b4 v4 n4 h4,
    writeBytes_init_other _ b3 v3 n3 h3,
    writeBytes_init_other _ b2 v2 n2 h2,
    writeBytes_init_other _ b1 v1 n1 h1]

private theorem kcSlotWriteSome_used (c : Cell) (i : Nat) (e : KeyEntrySource)
    (hi : i < keyCacheSlots) :
    (kcDecode (kcWriteSlotSome c i e)).used = (kcDecode c).used := by
  have hoff := kcSlot_offsets_le_end hi
  unfold kcDecode kcWriteSlotSome
  apply kc_writeBytes4_bytesNat_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
    (kcUsedOffset) 4
  · left
    have h := hoff.1
    simp [kcSlotTagOffset, kcSlotsEnd, kcUsedOffset] at h ⊢
    omega
  · left
    have h := hoff.2.1
    simp [kcSlotPtrOffset, kcSlotsEnd, kcUsedOffset] at h ⊢
    omega
  · left
    have h := hoff.2.2.1
    simp [kcSlotLenOffset, kcSlotsEnd, kcUsedOffset] at h ⊢
    omega
  · left
    have h := hoff.2.2.2
    simp [kcSlotObjOffset, kcSlotsEnd, kcUsedOffset] at h ⊢
    omega

private theorem kcSlotWriteSome_miss (c : Cell) (i : Nat) (e : KeyEntrySource)
    (hi : i < keyCacheSlots) :
    (kcDecode (kcWriteSlotSome c i e)).missStreak = (kcDecode c).missStreak := by
  have hoff := kcSlot_offsets_le_end hi
  unfold kcDecode kcWriteSlotSome
  apply kc_writeBytes4_bytesNat_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8
    (kcMissStreakOffset) 4
  all_goals
    first | (left; have h := hoff.1; simp [kcSlotTagOffset, kcSlotsEnd, kcMissStreakOffset] at h ⊢; omega)
          | (left; have h := hoff.2.1; simp [kcSlotPtrOffset, kcSlotsEnd, kcMissStreakOffset] at h ⊢; omega)
          | (left; have h := hoff.2.2.1; simp [kcSlotLenOffset, kcSlotsEnd, kcMissStreakOffset] at h ⊢; omega)
          | (left; have h := hoff.2.2.2; simp [kcSlotObjOffset, kcSlotsEnd, kcMissStreakOffset] at h ⊢; omega)

private theorem kcSlotWriteSome_disabled (c : Cell) (i : Nat) (e : KeyEntrySource)
    (hi : i < keyCacheSlots) :
    (kcDecode (kcWriteSlotSome c i e)).disabled = (kcDecode c).disabled := by
  have hoff := kcSlot_offsets_le_end hi
  unfold kcDecode kcWriteSlotSome
  have hbyte : ((((c.writeBytes (kcSlotTagOffset i) 1 1).writeBytes
      (kcSlotPtrOffset i) e.ptrWord 8).writeBytes (kcSlotLenOffset i) e.len 4).writeBytes
      (kcSlotObjOffset i) e.obj 8).bytes kcDisabledOffset = c.bytes kcDisabledOffset := by
    apply kc_writeBytes4_bytes_other
    all_goals
      first | (intro h; have hh := hoff.1; simp [kcSlotTagOffset, kcSlotsEnd, kcDisabledOffset] at hh h; omega)
            | (intro h; have hh := hoff.2.1; simp [kcSlotPtrOffset, kcSlotsEnd, kcDisabledOffset] at hh h; omega)
            | (intro h; have hh := hoff.2.2.1; simp [kcSlotLenOffset, kcSlotsEnd, kcDisabledOffset] at hh h; omega)
            | (intro h; have hh := hoff.2.2.2; simp [kcSlotObjOffset, kcSlotsEnd, kcDisabledOffset] at hh h; omega)
  simp [hbyte]

private theorem kcSlotWriteNone_bytes (c : Cell) (i : Nat) (hi : i < keyCacheSlots) :
    (kcDecode (kcWriteSlotNone c i)).slots =
      (kcDecode c).slots.set i (none : Option KeyEntrySource) := by
  unfold kcDecode
  dsimp only
  apply List.ext_getElem?
  intro k
  by_cases hk : k < keyCacheSlots
  · have hleft_k : ((List.range keyCacheSlots).map (fun x =>
        kcDecodeSlot (kcWriteSlotNone c i) x))[k]? =
        some (kcDecodeSlot (kcWriteSlotNone c i) k) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
      simp
    have hright_k : ((List.range keyCacheSlots).map (fun x =>
        kcDecodeSlot c x))[k]? = some (kcDecodeSlot c k) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
      simp
    by_cases hki : k = i
    · subst k
      rw [hleft_k]
      have hlen : i < ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot c x)).length := by simp [hk]
      rw [List.getElem?_set_self hlen]
      rw [kcDecodeSlot_writeSlotNone]
    · have hleft_other : kcDecodeSlot (kcWriteSlotNone c i) k = kcDecodeSlot c k := by
        unfold kcWriteSlotNone
        unfold kcDecodeSlot kcDecodeEntry kcTagByte
        have hwin := kcSlotWindowDisjoint hki
        have htag : (c.writeBytes (kcSlotTagOffset i) 0 1).bytes (k * 32) =
            c.bytes (k * 32) := by
          apply writeBytes_bytes_other
          intro h
          simp [kcSlotTagOffset] at h
          omega
        have hptr : (c.writeBytes (kcSlotTagOffset i) 0 1).bytesNat (kcSlotPtrOffset k) 8 =
            c.bytesNat (kcSlotPtrOffset k) 8 := by
          apply bytesNat_write_disjoint
          simp [kcSlotTagOffset, kcSlotPtrOffset]
          omega
        have hlen : (c.writeBytes (kcSlotTagOffset i) 0 1).bytesNat (kcSlotLenOffset k) 4 =
            c.bytesNat (kcSlotLenOffset k) 4 := by
          apply bytesNat_write_disjoint
          simp [kcSlotTagOffset, kcSlotLenOffset]
          omega
        have hobj : (c.writeBytes (kcSlotTagOffset i) 0 1).bytesNat (kcSlotObjOffset k) 8 =
            c.bytesNat (kcSlotObjOffset k) 8 := by
          apply bytesNat_write_disjoint
          simp [kcSlotTagOffset, kcSlotObjOffset]
          omega
        rw [htag, hptr, hlen, hobj]
      rw [hleft_k]
      rw [List.getElem?_set_ne (i := i) (j := k) (h := by omega)]
      rw [hright_k, hleft_other]
  · have hleft_k : ((List.range keyCacheSlots).map (fun x =>
        kcDecodeSlot (kcWriteSlotNone c i) x))[k]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    have hright_k : ((List.range keyCacheSlots).map (fun x =>
        kcDecodeSlot c x))[k]? = none := by
      rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [hleft_k]
    rw [List.getElem?_set_ne (i := i) (j := k) (h := by omega)]
    rw [hright_k]

theorem kcDecode_writeSlotSome (c : Cell) (i : Nat) (e : KeyEntrySource)
    (hi : i < keyCacheSlots) (he : KeyCacheEntryInRange e) :
    kcDecode (kcWriteSlotSome c i e) =
      { kcDecode c with
        slots := (kcDecode c).slots.set i (some e) } := by
  have hs : (kcDecode (kcWriteSlotSome c i e)).slots =
      (kcDecode c).slots.set i (some e) := by
    unfold kcDecode
    dsimp only
    apply List.ext_getElem?
    intro k
    by_cases hk : k < keyCacheSlots
    · have hleft_k : ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot (kcWriteSlotSome c i e) x))[k]? =
          some (kcDecodeSlot (kcWriteSlotSome c i e) k) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
        simp
      have hright_k : ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot c x))[k]? = some (kcDecodeSlot c k) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hk)]
        simp
      have hlen : i < ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot c x)).length := by simp [hi]
      by_cases hki : k = i
      · subst k
        rw [hleft_k, List.getElem?_set_self hlen]
        rw [kcDecodeSlot_writeSlotSome c i e hi he]
      · rw [hleft_k]
        rw [List.getElem?_set_ne (i := i) (j := k) (h := by omega)]
        rw [hright_k]
        rw [kcDecodeSlot_writeSlotSome_other c i e (by omega)]
    · have hleft_k : ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot (kcWriteSlotSome c i e) x))[k]? = none := by
        rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
        rfl
      have hright_k : ((List.range keyCacheSlots).map (fun x =>
          kcDecodeSlot c x))[k]? = none := by
        rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [hleft_k]
      rw [List.getElem?_set_ne (i := i) (j := k) (h := by omega)]
      rw [hright_k]
  have hu := kcSlotWriteSome_used c i e hi
  have hm := kcSlotWriteSome_miss c i e hi
  have hd := kcSlotWriteSome_disabled c i e hi
  cases h : kcDecode (kcWriteSlotSome c i e) with
  | mk s' u' m' d' =>
      simp only [h] at hs hu hm hd
      rw [hs, hu, hm, hd]

private theorem writeBytes_init_of_lt (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {j : Nat} (hj : j < kcSlotsEnd) :
    (c.writeBytes base v n).init j = c.init j := by
  apply writeBytes_init_other
  intro h
  omega

private theorem writeBytes_byte_of_lt (c : Cell) (base v n : Nat)
    (hbase : kcSlotsEnd ≤ base) {j : Nat} (hj : j < kcSlotsEnd) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  apply writeBytes_bytes_other
  intro h
  omega

private theorem kcSlotWriteSome_init_other (c : Cell) (i : Nat)
    (e : KeyEntrySource) (hi : i < keyCacheSlots) {j off : Nat}
    (hij : i ≠ j) (hoff : j * 32 ≤ off ∧ off < j * 32 + 32) :
    (kcWriteSlotSome c i e).init off = c.init off := by
  have hwin := kcSlotWindowDisjoint hij
  have hoffi := kcSlot_offsets_le_end hi
  unfold kcWriteSlotSome
  apply kc_writeBytes4_init_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8 off
  · intro h; simp [kcSlotTagOffset] at h; omega
  · intro h; simp [kcSlotPtrOffset] at h; omega
  · intro h; simp [kcSlotLenOffset] at h; omega
  · intro h; simp [kcSlotObjOffset] at h; omega

private theorem kcSlotWriteSome_init_of_ge (c : Cell) (i : Nat)
    (e : KeyEntrySource) (hi : i < keyCacheSlots) {off : Nat}
    (hoff : kcSlotsEnd ≤ off) :
    (kcWriteSlotSome c i e).init off = c.init off := by
  have hoffi := kcSlot_offsets_le_end hi
  unfold kcWriteSlotSome
  apply kc_writeBytes4_init_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8 off
  all_goals
    intro h
    first | (have hb := hoffi.1; omega)
          | (have hb := hoffi.2.1; omega)
          | (have hb := hoffi.2.2.1; omega)
          | (have hb := hoffi.2.2.2; omega)

private theorem kcSlotWriteSome_byte_of_ge (c : Cell) (i : Nat)
    (e : KeyEntrySource) (hi : i < keyCacheSlots) {off : Nat}
    (hoff : kcSlotsEnd ≤ off) :
    (kcWriteSlotSome c i e).bytes off = c.bytes off := by
  have hoffi := kcSlot_offsets_le_end hi
  unfold kcWriteSlotSome
  apply kc_writeBytes4_bytes_other c
    (kcSlotTagOffset i) 1 1 (kcSlotPtrOffset i) e.ptrWord 8
    (kcSlotLenOffset i) e.len 4 (kcSlotObjOffset i) e.obj 8 off
  all_goals
    intro h
    first | (have hb := hoffi.1; omega)
          | (have hb := hoffi.2.1; omega)
          | (have hb := hoffi.2.2.1; omega)
          | (have hb := hoffi.2.2.2; omega)

theorem kcSetUsed_valid {c : Cell} (v : Nat) (h : KeyCacheCellValid c)
    (hv : v < 2 ^ 32) : KeyCacheCellValid (kcSetUsed c v) := by
  have hbase : kcSlotsEnd ≤ kcUsedOffset := by decide
  unfold kcSetUsed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cell.writeBytes_extent]; exact h.extent_eq
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    rw [writeBytes_init_of_lt c kcUsedOffset v 4 hbase hj]
    exact h.tag_init i hi
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcUsedOffset v 4 hbase hj
    simp only [kcTagByte, hbyte]
    exact h.tag_valid i hi
  · intro i hi htag
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcUsedOffset v 4 hbase hj
    have htag' : kcTagByte c i = 1 := by
      unfold kcTagByte at htag ⊢
      rw [hbyte] at htag
      exact htag
    obtain ⟨hp, hl, ho⟩ := h.present_init i hi htag'
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hkend : kcSlotPtrOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.1; omega
      rw [writeBytes_init_of_lt c kcUsedOffset v 4 hbase hkend]
      exact hp k hk
    · intro k hk
      have hkend : kcSlotLenOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.1; omega
      rw [writeBytes_init_of_lt c kcUsedOffset v 4 hbase hkend]
      exact hl k hk
    · intro k hk
      have hkend : kcSlotObjOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.2; omega
      rw [writeBytes_init_of_lt c kcUsedOffset v 4 hbase hkend]
      exact ho k hk
  · intro k hk
    exact Cell.writeBytes_init_range c kcUsedOffset v hk
  · intro k hk
    have hnot : ¬ (kcUsedOffset ≤ kcMissStreakOffset + k ∧
        kcMissStreakOffset + k < kcUsedOffset + 4) := by
      simp [kcUsedOffset, kcMissStreakOffset]
    rw [writeBytes_init_other c kcUsedOffset v 4 hnot]
    exact h.miss_init k hk
  · have hnot : ¬ (kcUsedOffset ≤ kcDisabledOffset ∧
        kcDisabledOffset < kcUsedOffset + 4) := by
      simp [kcUsedOffset, kcDisabledOffset]
    rw [writeBytes_init_other c kcUsedOffset v 4 hnot]
    exact h.disabled_init
  · have hnot : ¬ (kcUsedOffset ≤ kcDisabledOffset ∧
        kcDisabledOffset < kcUsedOffset + 4) := by
      simp [kcUsedOffset, kcDisabledOffset]
    have hbyte := writeBytes_bytes_other c kcUsedOffset v 4 hnot
    rw [hbyte]
    exact h.disabled_valid

theorem kcSetMissStreak_valid {c : Cell} (v : Nat) (h : KeyCacheCellValid c)
    (hv : v < 2 ^ 32) : KeyCacheCellValid (kcSetMissStreak c v) := by
  have hbase : kcSlotsEnd ≤ kcMissStreakOffset := by decide
  unfold kcSetMissStreak
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cell.writeBytes_extent]; exact h.extent_eq
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    rw [writeBytes_init_of_lt c kcMissStreakOffset v 4 hbase hj]
    exact h.tag_init i hi
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcMissStreakOffset v 4 hbase hj
    simp only [kcTagByte, hbyte]
    exact h.tag_valid i hi
  · intro i hi htag
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcMissStreakOffset v 4 hbase hj
    have htag' : kcTagByte c i = 1 := by
      unfold kcTagByte at htag ⊢
      rw [hbyte] at htag
      exact htag
    obtain ⟨hp, hl, ho⟩ := h.present_init i hi htag'
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hkend : kcSlotPtrOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.1; omega
      rw [writeBytes_init_of_lt c kcMissStreakOffset v 4 hbase hkend]
      exact hp k hk
    · intro k hk
      have hkend : kcSlotLenOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.1; omega
      rw [writeBytes_init_of_lt c kcMissStreakOffset v 4 hbase hkend]
      exact hl k hk
    · intro k hk
      have hkend : kcSlotObjOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.2; omega
      rw [writeBytes_init_of_lt c kcMissStreakOffset v 4 hbase hkend]
      exact ho k hk
  · intro k hk
    have hnot : ¬ (kcMissStreakOffset ≤ kcUsedOffset + k ∧
        kcUsedOffset + k < kcMissStreakOffset + 4) := by
      simp [kcUsedOffset, kcMissStreakOffset]; omega
    rw [writeBytes_init_other c kcMissStreakOffset v 4 hnot]
    exact h.used_init k hk
  · intro k hk
    exact Cell.writeBytes_init_range c kcMissStreakOffset v hk
  · have hnot : ¬ (kcMissStreakOffset ≤ kcDisabledOffset ∧
        kcDisabledOffset < kcMissStreakOffset + 4) := by
      simp [kcMissStreakOffset, kcDisabledOffset]
    rw [writeBytes_init_other c kcMissStreakOffset v 4 hnot]
    exact h.disabled_init
  · have hnot : ¬ (kcMissStreakOffset ≤ kcDisabledOffset ∧
        kcDisabledOffset < kcMissStreakOffset + 4) := by
      simp [kcMissStreakOffset, kcDisabledOffset]
    have hbyte := writeBytes_bytes_other c kcMissStreakOffset v 4 hnot
    rw [hbyte]
    exact h.disabled_valid

theorem kcSetDisabled_valid {c : Cell} (h : KeyCacheCellValid c) (b : Bool) :
    KeyCacheCellValid (kcSetDisabled c b) := by
  have hbase : kcSlotsEnd ≤ kcDisabledOffset := by decide
  unfold kcSetDisabled
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cell.writeBytes_extent]; exact h.extent_eq
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    rw [writeBytes_init_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hj]
    exact h.tag_init i hi
  · intro i hi
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hj
    simp only [kcTagByte, hbyte]
    exact h.tag_valid i hi
  · intro i hi htag
    have hj : kcSlotTagOffset i < kcSlotsEnd := by
      have := (kcSlot_offsets_le_end hi).1; omega
    have hbyte := writeBytes_byte_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hj
    have htag' : kcTagByte c i = 1 := by
      unfold kcTagByte at htag ⊢
      rw [hbyte] at htag
      exact htag
    obtain ⟨hp, hl, ho⟩ := h.present_init i hi htag'
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hkend : kcSlotPtrOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.1; omega
      rw [writeBytes_init_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hkend]
      exact hp k hk
    · intro k hk
      have hkend : kcSlotLenOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.1; omega
      rw [writeBytes_init_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hkend]
      exact hl k hk
    · intro k hk
      have hkend : kcSlotObjOffset i + k < kcSlotsEnd := by
        have := (kcSlot_offsets_le_end hi).2.2.2; omega
      rw [writeBytes_init_of_lt c kcDisabledOffset (if b then 1 else 0) 1 hbase hkend]
      exact ho k hk
  · intro k hk
    have hnot : ¬ (kcDisabledOffset ≤ kcUsedOffset + k ∧
        kcUsedOffset + k < kcDisabledOffset + 1) := by
      simp [kcUsedOffset, kcDisabledOffset]; omega
    rw [writeBytes_init_other c kcDisabledOffset (if b then 1 else 0) 1 hnot]
    exact h.used_init k hk
  · intro k hk
    have hnot : ¬ (kcDisabledOffset ≤ kcMissStreakOffset + k ∧
        kcMissStreakOffset + k < kcDisabledOffset + 1) := by
      simp [kcMissStreakOffset, kcDisabledOffset]; omega
    rw [writeBytes_init_other c kcDisabledOffset (if b then 1 else 0) 1 hnot]
    exact h.miss_init k hk
  · exact Cell.writeBytes_init_self (n := 1) (by decide) c kcDisabledOffset (if b then 1 else 0)
  · rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    cases b <;> simp

theorem kcWriteSlotSome_valid {c : Cell} (h : KeyCacheCellValid c)
    (i : Nat) (e : KeyEntrySource) (hi : i < keyCacheSlots)
    (he : KeyCacheEntryInRange e) :
    KeyCacheCellValid (kcWriteSlotSome c i e) := by
  have hoffi := kcSlot_offsets_le_end hi
  have hbaseUsed : kcSlotsEnd ≤ kcUsedOffset := by decide
  have hbaseMiss : kcSlotsEnd ≤ kcMissStreakOffset := by decide
  have hbaseDis : kcSlotsEnd ≤ kcDisabledOffset := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kcWriteSlotSome]
    simp only [Cell.writeBytes_extent]
    exact h.extent_eq
  · intro j hj
    by_cases hji : j = i
    · rw [hji]
      unfold kcWriteSlotSome
      rw [writeBytes_init_other _ _ _ _ (by
            intro hh; simp [kcSlotObjOffset, kcSlotTagOffset] at hh; omega),
        writeBytes_init_other _ _ _ _ (by
            intro hh; simp [kcSlotLenOffset, kcSlotTagOffset] at hh; omega),
        writeBytes_init_other _ _ _ _ (by
            intro hh; simp [kcSlotPtrOffset, kcSlotTagOffset] at hh; omega)]
      exact Cell.writeBytes_init_range c (kcSlotTagOffset i) 1 (by decide : 0 < 1)
    · have hij : i ≠ j := fun hh => hji hh.symm
      have hjoff : j * 32 ≤ kcSlotTagOffset j ∧
          kcSlotTagOffset j < j * 32 + 32 := by simp [kcSlotTagOffset]
      rw [kcSlotWriteSome_init_other c i e hi hij hjoff]
      exact h.tag_init j hj
  · intro j hj
    by_cases hji : j = i
    · rw [hji]
      right
      exact kcSlotWriteSome_tag c i e
    · have hij : i ≠ j := fun hh => hji hh.symm
      have htag := kcSlotWrite_tag_other c i e hij
      rw [show kcTagByte (kcWriteSlotSome c i e) j = kcTagByte c j from htag]
      exact h.tag_valid j hj
  · intro j hj htag
    by_cases hji : j = i
    · rw [hji]
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        unfold kcWriteSlotSome
        rw [writeBytes_init_other _ _ _ _ (by
              intro hh; simp [kcSlotObjOffset, kcSlotPtrOffset] at hh; omega),
          writeBytes_init_other _ _ _ _ (by
              intro hh; simp [kcSlotLenOffset, kcSlotPtrOffset] at hh; omega)]
        exact Cell.writeBytes_init_range
          (((c.writeBytes (kcSlotTagOffset i) 1 1))) (kcSlotPtrOffset i) e.ptrWord hk
      · intro k hk
        unfold kcWriteSlotSome
        rw [writeBytes_init_other _ _ _ _ (by
              intro hh; simp [kcSlotObjOffset, kcSlotLenOffset] at hh; omega)]
        exact Cell.writeBytes_init_range
          ((((c.writeBytes (kcSlotTagOffset i) 1 1).writeBytes
            (kcSlotPtrOffset i) e.ptrWord 8))) (kcSlotLenOffset i) e.len hk
      · intro k hk
        unfold kcWriteSlotSome
        exact Cell.writeBytes_init_range
          ((((c.writeBytes (kcSlotTagOffset i) 1 1).writeBytes
            (kcSlotPtrOffset i) e.ptrWord 8).writeBytes
            (kcSlotLenOffset i) e.len 4)) (kcSlotObjOffset i) e.obj hk
    · have hij : i ≠ j := fun hh => hji hh.symm
      have htag' : kcTagByte c j = 1 := by
        have htagEq := kcSlotWrite_tag_other c i e hij
        rw [htagEq] at htag
        exact htag
      obtain ⟨hp, hl, ho⟩ := h.present_init j hj htag'
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkoff : j * 32 ≤ kcSlotPtrOffset j + k ∧
            kcSlotPtrOffset j + k < j * 32 + 32 := by
          simp [kcSlotPtrOffset]; omega
        rw [kcSlotWriteSome_init_other c i e hi hij hkoff]
        exact hp k hk
      · intro k hk
        have hkoff : j * 32 ≤ kcSlotLenOffset j + k ∧
            kcSlotLenOffset j + k < j * 32 + 32 := by
          simp [kcSlotLenOffset]; omega
        rw [kcSlotWriteSome_init_other c i e hi hij hkoff]
        exact hl k hk
      · intro k hk
        have hkoff : j * 32 ≤ kcSlotObjOffset j + k ∧
            kcSlotObjOffset j + k < j * 32 + 32 := by
          simp [kcSlotObjOffset]; omega
        rw [kcSlotWriteSome_init_other c i e hi hij hkoff]
        exact ho k hk
  · intro k hk
    have hoff : kcSlotsEnd ≤ kcUsedOffset + k := by
      simp [kcSlotsEnd, kcUsedOffset, Nat.add_comm, Nat.le_add_right]
    rw [kcSlotWriteSome_init_of_ge c i e hi hoff]
    exact h.used_init k hk
  · intro k hk
    have hoff : kcSlotsEnd ≤ kcMissStreakOffset + k := by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl <;> decide
    rw [kcSlotWriteSome_init_of_ge c i e hi hoff]
    exact h.miss_init k hk
  · have hoff : kcSlotsEnd ≤ kcDisabledOffset := by decide
    rw [kcSlotWriteSome_init_of_ge c i e hi hoff]
    exact h.disabled_init
  · have hoff : kcSlotsEnd ≤ kcDisabledOffset := by decide
    have hbyte := kcSlotWriteSome_byte_of_ge c i e hi hoff
    rw [hbyte]
    exact h.disabled_valid

/-! ## Layout-level field reads and `findKey` simulation -/

def kcStateAt (m : Mem) (codec : KeyEntryPtrCodec) (c : Cell) : KeyCacheState :=
  (kcDecode c).toKeyCacheStateAt m codec

def kcReadUsed (c : Cell) : Nat := c.bytesNat kcUsedOffset 4
def kcReadMiss (c : Cell) : Nat := c.bytesNat kcMissStreakOffset 4
def kcReadDisabled (c : Cell) : Bool := decide (c.bytes kcDisabledOffset = 1)
def kcReadSlot (c : Cell) (i : Nat) : Option KeyEntrySource :=
  if i < keyCacheSlots then kcDecodeSlot c i else none

theorem kcReadSlot_state (m : Mem) (codec : KeyEntryPtrCodec) (c : Cell)
    {i : Nat} (hi : i < keyCacheSlots) :
    cacheSlot (kcStateAt m codec c).slots i =
      Option.map (fun e => e.toKeyEntryAt m codec) (kcReadSlot c i) := by
  unfold cacheSlot kcReadSlot
  rw [if_pos hi]
  unfold kcStateAt KeyCacheImage.toKeyCacheStateAt kcDecode
  dsimp only
  have hrange : (List.range keyCacheSlots)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp
  simp only [List.getElem?_map, hrange, Option.map_some]

private theorem kcState_setUsed (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (v : Nat) :
    kcStateAt m codec (kcSetUsed c v) =
      { kcStateAt m codec c with used := v % 2 ^ 32 } := by
  unfold kcStateAt
  rw [kcDecode_setUsed]
  simp [KeyCacheImage.toKeyCacheStateAt]

private theorem kcState_setMissStreak (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (v : Nat) :
    kcStateAt m codec (kcSetMissStreak c v) =
      { kcStateAt m codec c with missStreak := v % 2 ^ 32 } := by
  unfold kcStateAt
  rw [kcDecode_setMissStreak]
  simp [KeyCacheImage.toKeyCacheStateAt]

private theorem kcState_setDisabled (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (b : Bool) :
    kcStateAt m codec (kcSetDisabled c b) =
      { kcStateAt m codec c with disabled := b } := by
  unfold kcStateAt
  rw [kcDecode_setDisabled]
  simp [KeyCacheImage.toKeyCacheStateAt]

private theorem kcMapSlots_set (m : Mem) (codec : KeyEntryPtrCodec)
    (slots : List (Option KeyEntrySource)) (i : Nat)
    (v : Option KeyEntrySource) :
    (slots.set i v).map (Option.map (fun e => e.toKeyEntryAt m codec)) =
      slotUpdate (slots.map (Option.map (fun e => e.toKeyEntryAt m codec)))
        i (Option.map (fun e => e.toKeyEntryAt m codec) v) := by
  induction slots generalizing i with
  | nil => simp [slotUpdate, List.set]
  | cons x xs ih =>
      cases i with
      | zero => simp [slotUpdate, List.set]
      | succ n => simp [slotUpdate, List.set, ih]

private theorem kcState_writeSlotSome (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (i : Nat) (e : KeyEntrySource)
    (hi : i < keyCacheSlots) (he : KeyCacheEntryInRange e) :
    kcStateAt m codec (kcWriteSlotSome c i e) =
      { kcStateAt m codec c with
        slots := slotUpdate (kcStateAt m codec c).slots i
          (some (e.toKeyEntryAt m codec)) } := by
  unfold kcStateAt
  rw [kcDecode_writeSlotSome c i e hi he]
  unfold KeyCacheImage.toKeyCacheStateAt
  dsimp only
  rw [kcMapSlots_set]
  rfl

private theorem kcRecordCacheMiss_shape (kc : KeyCacheState) :
    recordCacheMiss kc =
      if keyCacheDisableAfter ≤ kc.missStreak + 1 then
        { kc with missStreak := kc.missStreak + 1, disabled := true }
      else { kc with missStreak := kc.missStreak + 1 } := by
  simp [recordCacheMiss]

/-- Layout-level bounded linear-probe loop over one cache cell. -/
def kcFindKeyAux (m : Mem) (codec : KeyEntryPtrCodec) (c : Cell)
    (bytes : List UInt8) (len : Nat) (slot fuel : Nat) :
    Option ObjId × Cell :=
  match fuel with
  | 0 => (none, c)
  | fuel + 1 =>
      match kcReadSlot c slot with
      | none =>
          if keyCacheMaxLoad ≤ kcReadUsed c then
            let miss := kcReadMiss c + 1
            let c1 := kcSetMissStreak c miss
            if keyCacheDisableAfter ≤ miss then
              (none, kcSetDisabled c1 true)
            else (none, c1)
          else (none, c)
      | some e =>
          if (e.toKeyEntryAt m codec).matchesB bytes len then
            (some e.obj, kcSetMissStreak c 0)
          else
            kcFindKeyAux m codec c bytes len
              ((slot + 1) % keyCacheSlots) fuel

theorem kcFindKeyAux_spec (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len slot fuel : Nat)
    (hslot : slot < keyCacheSlots)
    (hvalid : KeyCacheImageValid (kcDecode c)) :
    (kcFindKeyAux m codec c bytes len slot fuel).1 =
      (keyCacheLookupAux bytes len (kcStateAt m codec c) slot fuel).1 ∧
    kcStateAt m codec (kcFindKeyAux m codec c bytes len slot fuel).2 =
      (keyCacheLookupAux bytes len (kcStateAt m codec c) slot fuel).2 := by
  induction fuel generalizing slot with
  | zero =>
      simp [kcFindKeyAux, keyCacheLookupAux]
  | succ fuel ih =>
      unfold kcFindKeyAux keyCacheLookupAux
      have hslotRel : cacheSlot (kcStateAt m codec c).slots slot =
          Option.map (fun e => e.toKeyEntryAt m codec) (kcReadSlot c slot) :=
        kcReadSlot_state m codec c hslot
      rw [hslotRel]
      cases hread : kcReadSlot c slot with
      | none =>
          simp only [Option.map_none]
          by_cases hload : keyCacheMaxLoad ≤ kcReadUsed c
          · have hload' : keyCacheMaxLoad ≤ (kcStateAt m codec c).used := by
              simpa [kcStateAt, kcDecode, kcReadUsed, KeyCacheImage.toKeyCacheStateAt] using hload
            by_cases hdis : keyCacheDisableAfter ≤ kcReadMiss c + 1
            · have hdis' : keyCacheDisableAfter ≤
                  (kcStateAt m codec c).missStreak + 1 := by
                simpa [kcStateAt, kcDecode, kcReadMiss, KeyCacheImage.toKeyCacheStateAt] using hdis
              have hmod : (kcReadMiss c + 1) % 2 ^ 32 = kcReadMiss c + 1 := by
                have hm := hvalid.2.1
                simp [kcReadMiss, kcDecode, keyCacheDisableAfter] at hm
                have hgoal : kcReadMiss c + 1 < 2 ^ 32 := by
                  simp [kcReadMiss]
                  omega
                exact Nat.mod_eq_of_lt hgoal
              rw [if_pos hload, if_pos hload', if_pos hdis]
              rw [kcRecordCacheMiss_shape]
              rw [if_pos hdis']
              refine ⟨rfl, ?_⟩
              have hmod' : (c.bytesNat kcMissStreakOffset 4 + 1) % 2 ^ 32 =
                  c.bytesNat kcMissStreakOffset 4 + 1 := by
                simpa [kcReadMiss] using hmod
              unfold kcStateAt
              rw [kcDecode_setDisabled, kcDecode_setMissStreak]
              simp [KeyCacheImage.toKeyCacheStateAt, kcDecode, kcReadMiss, hmod']
            · have hdis' : ¬ keyCacheDisableAfter ≤
                  (kcStateAt m codec c).missStreak + 1 := by
                simpa [kcStateAt, kcDecode, kcReadMiss, KeyCacheImage.toKeyCacheStateAt] using hdis
              have hmod : (kcReadMiss c + 1) % 2 ^ 32 = kcReadMiss c + 1 := by
                have hm := hvalid.2.1
                simp [kcReadMiss, kcDecode, keyCacheDisableAfter] at hm
                have hgoal : kcReadMiss c + 1 < 2 ^ 32 := by
                  simp [kcReadMiss]
                  omega
                exact Nat.mod_eq_of_lt hgoal
              rw [if_pos hload, if_pos hload', if_neg hdis]
              rw [kcRecordCacheMiss_shape]
              rw [if_neg hdis']
              refine ⟨rfl, ?_⟩
              have hmod' : (c.bytesNat kcMissStreakOffset 4 + 1) % 2 ^ 32 =
                  c.bytesNat kcMissStreakOffset 4 + 1 := by
                simpa [kcReadMiss] using hmod
              unfold kcStateAt
              rw [kcDecode_setMissStreak]
              simp [KeyCacheImage.toKeyCacheStateAt, kcDecode, kcReadMiss, hmod']
          · have hload' : ¬ keyCacheMaxLoad ≤ (kcStateAt m codec c).used := by
              simpa [kcStateAt, kcDecode, kcReadUsed, KeyCacheImage.toKeyCacheStateAt] using hload
            rw [if_neg hload, if_neg hload']
            simp
      | some e =>
          simp only [Option.map_some]
          by_cases hm : (e.toKeyEntryAt m codec).matchesB bytes len = true
          · simp [hm]
            unfold kcStateAt
            rw [kcDecode_setMissStreak]
            simp [KeyCacheImage.toKeyCacheStateAt, KeyEntrySource.toKeyEntryAt]
          · have hmF : (e.toKeyEntryAt m codec).matchesB bytes len = false := by
              cases h : (e.toKeyEntryAt m codec).matchesB bytes len <;> simp_all
            simp [hmF]
            exact ih ((slot + 1) % keyCacheSlots) (Nat.mod_lt _ (by decide))

/-- The layout-level `findKey` on one existing cache cell: disabled gate first,
then the bounded probe loop from the masked FNV slot. -/
def kcFindKeyCell (m : Mem) (codec : KeyEntryPtrCodec) (c : Cell)
    (bytes : List UInt8) (len : Nat) : Option ObjId × Cell :=
  if kcReadDisabled c then (none, c)
  else kcFindKeyAux m codec c bytes len (keyHashSlot bytes len) keyCacheSlots

theorem kcFindKeyCell_spec (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat)
    (hvalid : KeyCacheImageValid (kcDecode c)) :
    (kcFindKeyCell m codec c bytes len).1 =
      (if (kcStateAt m codec c).disabled then none
      else (keyCacheLookupAux bytes len (kcStateAt m codec c)
        (keyHashSlot bytes len) keyCacheSlots).1) ∧
    kcStateAt m codec (kcFindKeyCell m codec c bytes len).2 =
      (if (kcStateAt m codec c).disabled then kcStateAt m codec c
      else (keyCacheLookupAux bytes len (kcStateAt m codec c)
        (keyHashSlot bytes len) keyCacheSlots).2) := by
  have hreadDef : kcReadDisabled c = (kcStateAt m codec c).disabled := rfl
  by_cases hdis : (kcStateAt m codec c).disabled
  · have hread : kcReadDisabled c = true := by
      rw [hreadDef]; exact hdis
    simp [kcFindKeyCell, hread, hdis]
  · have hdisB : (kcStateAt m codec c).disabled = false := by
      cases h : (kcStateAt m codec c).disabled <;> simp_all
    have hread : kcReadDisabled c = false := by
      rw [hreadDef]; exact hdisB
    simp only [kcFindKeyCell, hread, Bool.false_eq_true, if_false]
    have hspec := kcFindKeyAux_spec m codec c bytes len
      (keyHashSlot bytes len) keyCacheSlots (keyHashSlot_lt bytes len) hvalid
    simpa [hdisB] using hspec

theorem kcFindKeyCell_spec_disabled (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat)
    (hvalid : KeyCacheImageValid (kcDecode c))
    (hdis : (kcStateAt m codec c).disabled = true) :
    (kcFindKeyCell m codec c bytes len).1 = none ∧
    kcStateAt m codec (kcFindKeyCell m codec c bytes len).2 =
      kcStateAt m codec c := by
  have h := kcFindKeyCell_spec m codec c bytes len hvalid
  simp [hdis] at h
  exact h

theorem kcFindKeyCell_spec_enabled (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat)
    (hvalid : KeyCacheImageValid (kcDecode c))
    (hdis : (kcStateAt m codec c).disabled = false) :
    (kcFindKeyCell m codec c bytes len).1 =
      (keyCacheLookupAux bytes len (kcStateAt m codec c)
        (keyHashSlot bytes len) keyCacheSlots).1 ∧
    kcStateAt m codec (kcFindKeyCell m codec c bytes len).2 =
      (keyCacheLookupAux bytes len (kcStateAt m codec c)
        (keyHashSlot bytes len) keyCacheSlots).2 := by
  have h := kcFindKeyCell_spec m codec c bytes len hvalid
  simp [hdis] at h
  exact h

/-- Layout-level `Fused.findKey`: source gates, cache presence, disabled gate,
and the cell-level probe loop, updating the receiver's logical cache state. -/
def kcFindKeyLayout (st : FusedBuilderState) (m : Mem)
    (codec : KeyEntryPtrCodec) (c : Cell) (bytes : List UInt8) (len : Nat) :
    Option ObjId × FusedBuilderState × Cell :=
  if ¬ st.cacheEnabled ∨ keyCacheMaxKey < len then (none, st, c)
  else
    match st.keyCache with
    | none => (none, st, c)
    | some _ =>
        let out := kcFindKeyCell m codec c bytes len
        (out.1,
          FusedSetKeyCache st ((kcDecode out.2).toKeyCacheStateAt m codec),
          out.2)

private theorem findEmptySlot?_lt {slots : List (Option KeyEntry)} {start s : Nat}
    (h : findEmptySlot? slots start = some s) : s < keyCacheSlots := by
  unfold findEmptySlot? at h
  dsimp only at h
  cases hf : firstEmpty? (slots.drop start ++ slots.take start) with
  | none => rw [hf] at h; cases h
  | some i =>
      rw [hf] at h
      injection h with hs
      rw [← hs]
      exact Nat.mod_lt _ (by decide)

private theorem kcReadDisabled_eq_state (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) :
    kcReadDisabled c = (kcStateAt m codec c).disabled := rfl

private theorem kcReadUsed_eq_state (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) :
    kcReadUsed c = (kcStateAt m codec c).used := rfl

/-- The source representation of a cached member name: pointer word, length
and the retained object id. -/
def kcRememberKeyEntry (ptrWord len : Nat) (obj : ObjId) : KeyEntrySource :=
  { ptrWord := ptrWord, len := len, obj := obj }

/-- Layout-level source write of one `KeyEntry` into empty slot `s`, followed
by the source `cache.used += 1`. -/
def kcRememberKeyWrite (c : Cell) (s : Nat) (ptrWord len : Nat) (obj : ObjId) : Cell :=
  kcSetUsed (kcWriteSlotSome c s (kcRememberKeyEntry ptrWord len obj))
    (kcReadUsed c + 1)

theorem kcRememberKeyWrite_spec (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (ptrWord s : Nat)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hbytes : (kcRememberKeyEntry ptrWord len obj).toKeyEntryAt m codec =
      rememberKeyEntry bytes len obj)
    (hslt : s < keyCacheSlots)
    (hused : (kcStateAt m codec c).used < keyCacheMaxLoad) :
    kcStateAt m codec (kcRememberKeyWrite c s ptrWord len obj) =
      keyCacheInsert (kcStateAt m codec c) s
        (rememberKeyEntry bytes len obj) := by
  have husedR : kcReadUsed c = (kcStateAt m codec c).used :=
    kcReadUsed_eq_state m codec c
  have hmod : (kcReadUsed c + 1) % 2 ^ 32 =
      (kcStateAt m codec c).used + 1 := by
    have hlt : kcReadUsed c + 1 < 2 ^ 32 := by
      have h := husedR
      have hc : keyCacheMaxLoad < 2 ^ 32 := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt, husedR]
  unfold kcRememberKeyWrite
  rw [kcState_setUsed, kcState_writeSlotSome m codec c s _ hslt he, hbytes]
  simp [keyCacheInsert, hmod]

/-- Layout-level `Fused.rememberKey` on an existing cache cell: disabled/full
and no-empty-slot branches return unchanged; the insertion branch writes the
pointer/len/obj fields, sets the presence tag and increments `used`. -/
def kcRememberKeyCell (m : Mem) (codec : KeyEntryPtrCodec) (c : Cell)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) (ptrWord : Nat) : Cell :=
  if kcReadDisabled c ∨ keyCacheMaxLoad ≤ kcReadUsed c then c
  else
    match findEmptySlot? (kcStateAt m codec c).slots (keyHashSlot bytes len) with
    | none => c
    | some s => kcRememberKeyWrite c s ptrWord len obj

theorem kcRememberKeyCell_spec (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (ptrWord s : Nat)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hbytes : (kcRememberKeyEntry ptrWord len obj).toKeyEntryAt m codec =
      rememberKeyEntry bytes len obj)
    (hfind : findEmptySlot? (kcStateAt m codec c).slots
      (keyHashSlot bytes len) = some s)
    (hdis : (kcStateAt m codec c).disabled = false)
    (hused : (kcStateAt m codec c).used < keyCacheMaxLoad) :
    kcStateAt m codec (kcRememberKeyCell m codec c bytes len obj ptrWord) =
      keyCacheInsert (kcStateAt m codec c) s
        (rememberKeyEntry bytes len obj) := by
  have hreadD : kcReadDisabled c = false := by
    rw [kcReadDisabled_eq_state]; exact hdis
  have hreadU : kcReadUsed c < keyCacheMaxLoad := by
    rw [kcReadUsed_eq_state]; exact hused
  have hnot : ¬ (kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c) := by
    simp [hreadD]
    omega
  unfold kcRememberKeyCell
  rw [if_neg hnot]
  rw [hfind]
  exact kcRememberKeyWrite_spec m codec c bytes len obj ptrWord s
    he hbytes (findEmptySlot?_lt hfind) hused

theorem kcRememberKeyCell_blocked (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat) (obj : ObjId) (ptrWord : Nat)
    (hblocked : kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c) :
    kcRememberKeyCell m codec c bytes len obj ptrWord = c := by
  unfold kcRememberKeyCell
  have h : (kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c) := hblocked
  simp [h]

theorem kcRememberKeyCell_no_slot (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat) (obj : ObjId) (ptrWord : Nat)
    (hblocked : ¬ (kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c))
    (hnone : findEmptySlot? (kcStateAt m codec c).slots
      (keyHashSlot bytes len) = none) :
    kcRememberKeyCell m codec c bytes len obj ptrWord = c := by
  unfold kcRememberKeyCell
  rw [if_neg hblocked, hnone]

theorem kcFindKeyLayout_refines {st : FusedBuilderState} {m : Mem}
    {codec : KeyEntryPtrCodec} {c : Cell} {kc : KeyCacheState}
    {bytes : List UInt8} {len : Nat}
    (hkc : st.keyCache = some kc)
    (hstate : kc = kcStateAt m codec c)
    (hvalid : KeyCacheImageValid (kcDecode c)) :
    let out := kcFindKeyLayout st m codec c bytes len
    out.1 = (FusedFindKeyDenotes st bytes len).1 ∧
    out.2.1 = (FusedFindKeyDenotes st bytes len).2 := by
  unfold kcFindKeyLayout FusedFindKeyDenotes
  by_cases hlen : keyCacheMaxKey < len
  · simp [hlen]
  · cases hc : st.cacheEnabled
    · simp [hc]
    · simp [hc, hlen, hkc]
      by_cases hdis : kc.disabled
      · have hdisState : (kcStateAt m codec c).disabled = true := by
          rw [← hstate]; exact hdis
        have hs := kcFindKeyCell_spec_disabled m codec c bytes len hvalid hdisState
        rw [if_pos hdis]
        refine ⟨?_, ?_⟩
        · exact hs.1
        · have hout2 : kcStateAt m codec
              (kcFindKeyCell m codec c bytes len).2 = kc := by
            rw [hs.2, hstate]
          change FusedSetKeyCache st
            (kcStateAt m codec (kcFindKeyCell m codec c bytes len).2) = st
          rw [hout2]
          unfold FusedSetKeyCache
          rw [← hkc]
      · have hdisB : kc.disabled = false := by
          cases h : kc.disabled <;> simp_all
        have hdisState : (kcStateAt m codec c).disabled = false := by
          rw [← hstate]; exact hdisB
        have hdisNot : ¬ (kc.disabled = true) := by
          rw [hdisB]; decide
        have hs := kcFindKeyCell_spec_enabled m codec c bytes len hvalid hdisState
        rw [← hstate] at hs
        rw [if_neg hdisNot]
        refine ⟨?_, ?_⟩
        · exact hs.1
        · change FusedSetKeyCache st
              (kcStateAt m codec (kcFindKeyCell m codec c bytes len).2) =
            FusedSetKeyCache st
              (keyCacheLookupAux bytes len kc
                (keyHashSlot bytes len) keyCacheSlots).2
          rw [hs.2]

theorem kcInitEmpty_valid (c : Cell) (hext : c.extent = kcCacheSize) :
    KeyCacheCellValid (kcInitEmpty c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [kcInitEmpty, kcZeroSlots, Cell.writeBytes_extent, hext]
  · intro i hi
    have hoff := kcSlot_offsets_le_end hi
    have hlt : kcSlotTagOffset i < kcSlotsEnd := by
      have h := hoff.1
      omega
    have hbase : kcSlotsEnd ≤ kcUsedOffset ∧ kcSlotsEnd ≤ kcMissStreakOffset ∧
        kcSlotsEnd ≤ kcDisabledOffset := by
      decide
    obtain ⟨hbu, hbm, hbd⟩ := hbase
    unfold kcInitEmpty
    rw [writeBytes_init_other _ _ _ _ (by
          intro h; omega),
      writeBytes_init_other _ _ _ _ (by
          intro h; omega),
      writeBytes_init_other _ _ _ _ (by
          intro h; omega)]
    simp [kcZeroSlots, hlt]
  · intro i hi
    left
    exact kcInitEmpty_tag c hi
  · intro i hi htag
    have h0 := kcInitEmpty_tag c hi
    rw [h0] at htag
    cases htag
  · intro k hk
    unfold kcInitEmpty
    rw [writeBytes_init_other _ _ _ _ (by
          intro h
          simp [kcUsedOffset, kcDisabledOffset] at h
          omega),
      writeBytes_init_other _ _ _ _ (by
          intro h
          simp [kcUsedOffset, kcMissStreakOffset] at h
          omega)]
    exact Cell.writeBytes_init_range (kcZeroSlots c) kcUsedOffset 0 hk
  · intro k hk
    unfold kcInitEmpty
    rw [writeBytes_init_other _ _ _ _ (by
          intro h
          simp [kcMissStreakOffset, kcDisabledOffset] at h
          omega)]
    exact Cell.writeBytes_init_range
      (((kcZeroSlots c).writeBytes kcUsedOffset 0 4)) kcMissStreakOffset 0 hk
  · unfold kcInitEmpty
    exact Cell.writeBytes_init_self (n := 1) (by decide) _ _ _
  · left
    unfold kcInitEmpty
    rw [Cell.writeBytes_bytes_self (n := 1) (by decide)]
    rfl

#print axioms keyCacheSourceLayout_admissible
#print axioms kcDecodeSlot_writeSlotSome
#print axioms kcDecode_writeSlotSome
#print axioms kcInitEmpty_decode
#print axioms kcInitEmpty_valid
#print axioms kcMapSlots_set
#print axioms kcFindKeyLayout_refines
#print axioms kcRememberKeyCell_spec
end Zjson.MemoryBridge
