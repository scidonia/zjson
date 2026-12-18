/-
Plain-struct layout, optional-array and pointer-field model for the shipped
`KeyEntry` and `KeyCache` declarations of `python/src/zigolean_dom.zig`.

The struct types are ordinary Zig `struct` declarations (not `extern struct`),
so their field order and optional representation are compiler facts rather
than C ABI facts.  This module therefore states the layout as an explicit,
source-shaped model and derives the access geometry from it:

* `KeyEntryLayout`: three fields `ptr`, `len`, `obj` with pointer width 8,
  `u32` width 4 and pointer width 8, aligned and pairwise non-overlapping;
* `OptionalArrayLayout`: `[key_cache_slots]?KeyEntry`, modelled as an explicit
  presence tag (one byte) followed by an aligned entry payload, with stride
  `payloadOffset + entry.size` and exactly `key_cache_slots = 512` slots;
* `KeyCacheLayout`: the slots array and the scalar fields `used: u32`,
  `miss_streak: u32` and `disabled: bool`, with every field range in bounds,
  aligned and pairwise disjoint; relative field order is not enforced by the
  parametric model.

The concrete `keyCacheLayoutLP64` witness is one admissible x86-64-style
instance (entry size 24, optional slot stride 32, total size 16400); it is the
explicitly supplied x86-64 layout fact rather than a derivation from Zig's
compiler choices.  `memsetSlots` and the byte-level zeroing model are tied to
the tag-byte image in `KeyCacheSourceContracts`, which also supplies the
document-relative pointer codec and preserves lookup content fidelity;
`KeyCacheClosure` supplies the combined invariant, operation/deinit refinement,
allocation simulation, concrete M1 witnesses and axiom census for the closed
`KeyCache` row.  `Fused_keyCache_contract` specializes the existing contract
to a supplied admissible element size `L.size`. -/
import Zjson.MemoryBridge.FusedCacheContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source-slice pins -/

private def keyCacheLayoutJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ keyCacheLayoutJoinLines xs

private def keyCacheLayoutSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then
      some (keyCacheLayoutJoinLines seg)
    else none

def keyCacheLayoutSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("KeyEntry", "python/src/zigolean_dom.zig", 1482, 1488,
      "const KeyEntry = struct {\n    /// The member name's bytes in the caller's document, which outlives the\n    /// cache.\n    ptr: [*]const u8,\n    len: u32,\n    obj: *PyObject,\n};")
  , ("KeyCache", "python/src/zigolean_dom.zig", 1490, 1497,
      "const KeyCache = struct {\n    slots: [key_cache_slots]?KeyEntry,\n    used: u32 = 0,\n    /// Consecutive misses since the last hit, counted only once the table is\n    /// full.\n    miss_streak: u32 = 0,\n    disabled: bool = false,\n};")
  ]

#eval do
  for entry in keyCacheLayoutSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match keyCacheLayoutSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"KeyCache layout source range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"KeyCache layout source text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"KeyCache layout source slices: {keyCacheLayoutSourceSliceTexts.length} rows, exact inclusive texts match"

theorem keyCacheLayoutSourceSliceTexts_length :
    keyCacheLayoutSourceSliceTexts.length = 2 := by decide

/-! ## Layout descriptions -/

/-- One field of an ordinary struct: name, byte offset, byte size and
alignment. -/
structure PlainField where
  name : String
  offset : Nat
  size : Nat
  align : Nat
deriving Repr, DecidableEq

@[reducible] def PlainField.inBounds (f : PlainField) (total : Nat) : Prop :=
  0 < f.size ∧ 0 < f.align ∧ f.offset % f.align = 0 ∧
    f.offset + f.size ≤ total

theorem PlainField.inBounds.end_le {f : PlainField} {total : Nat}
    (h : f.inBounds total) : f.offset + f.size ≤ total := h.2.2.2

@[reducible] def PlainField.disjoint (a b : PlainField) : Prop :=
  a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset

/-- The source `KeyEntry` payload layout: `ptr: [*]const u8`, `len: u32`,
`obj: *PyObject`. -/
structure KeyEntryLayout where
  ptrOffset : Nat
  ptrSize : Nat
  lenOffset : Nat
  lenSize : Nat
  objOffset : Nat
  objSize : Nat
  align : Nat
  size : Nat
deriving Repr, DecidableEq

@[reducible] def KeyEntryLayout.ptrField (L : KeyEntryLayout) : PlainField :=
  ⟨"ptr", L.ptrOffset, L.ptrSize, L.align⟩

@[reducible] def KeyEntryLayout.lenField (L : KeyEntryLayout) : PlainField :=
  ⟨"len", L.lenOffset, L.lenSize, L.align⟩

@[reducible] def KeyEntryLayout.objField (L : KeyEntryLayout) : PlainField :=
  ⟨"obj", L.objOffset, L.objSize, L.align⟩

@[reducible] def KeyEntryLayout.Admissible (L : KeyEntryLayout) : Prop :=
  L.align = 8 ∧ L.ptrSize = 8 ∧ L.lenSize = 4 ∧ L.objSize = 8 ∧
  L.ptrField.inBounds L.size ∧ L.lenField.inBounds L.size ∧
  L.objField.inBounds L.size ∧
  L.ptrField.disjoint L.lenField ∧ L.ptrField.disjoint L.objField ∧
  L.lenField.disjoint L.objField ∧ 0 < L.size

/-- The optional array `[key_cache_slots]?KeyEntry`: each element has a
one-byte presence tag at `tagOffset`, an aligned payload at `payloadOffset`
holding one `KeyEntry`, and fixed stride `payloadOffset + entry.size`. -/
structure OptionalArrayLayout where
  count : Nat
  tagOffset : Nat
  tagSize : Nat
  payloadOffset : Nat
  stride : Nat
  entry : KeyEntryLayout
deriving Repr, DecidableEq

@[reducible] def OptionalArrayLayout.Admissible (A : OptionalArrayLayout) : Prop :=
  A.count = keyCacheSlots ∧ A.tagOffset = 0 ∧ A.tagSize = 1 ∧
  A.payloadOffset = 8 ∧ A.stride = A.payloadOffset + A.entry.size ∧
  A.entry.Admissible ∧
  A.tagOffset + A.tagSize ≤ A.payloadOffset ∧
  A.tagOffset + A.tagSize ≤ A.stride ∧
  A.payloadOffset + A.entry.size ≤ A.stride ∧
  0 < A.stride

/-- The aggregate `KeyCache`: the optional array followed by the scalar
fields `used`, `miss_streak` and `disabled`. -/
structure KeyCacheLayout where
  entry : KeyEntryLayout
  slots : OptionalArrayLayout
  slotsOffset : Nat
  usedOffset : Nat
  usedSize : Nat
  missStreakOffset : Nat
  missStreakSize : Nat
  disabledOffset : Nat
  disabledSize : Nat
  size : Nat
deriving Repr, DecidableEq

@[reducible] def KeyCacheLayout.slotsField (L : KeyCacheLayout) : PlainField :=
  ⟨"slots", L.slotsOffset, L.slots.count * L.slots.stride, L.entry.align⟩

@[reducible] def KeyCacheLayout.usedField (L : KeyCacheLayout) : PlainField :=
  ⟨"used", L.usedOffset, L.usedSize, 4⟩

@[reducible] def KeyCacheLayout.missStreakField (L : KeyCacheLayout) : PlainField :=
  ⟨"miss_streak", L.missStreakOffset, L.missStreakSize, 4⟩

@[reducible] def KeyCacheLayout.disabledField (L : KeyCacheLayout) : PlainField :=
  ⟨"disabled", L.disabledOffset, L.disabledSize, 1⟩

@[reducible] def KeyCacheLayout.Admissible (L : KeyCacheLayout) : Prop :=
  L.entry.Admissible ∧ L.slots.Admissible ∧ L.slots.entry = L.entry ∧
  L.slotsOffset % L.entry.align = 0 ∧
  L.usedSize = 4 ∧ L.usedOffset % 4 = 0 ∧
  L.missStreakSize = 4 ∧ L.missStreakOffset % 4 = 0 ∧
  L.disabledSize = 1 ∧
  L.slotsField.inBounds L.size ∧ L.usedField.inBounds L.size ∧
  L.missStreakField.inBounds L.size ∧ L.disabledField.inBounds L.size ∧
  L.slotsField.disjoint L.usedField ∧
  L.slotsField.disjoint L.missStreakField ∧
  L.slotsField.disjoint L.disabledField ∧
  L.usedField.disjoint L.missStreakField ∧
  L.usedField.disjoint L.disabledField ∧
  L.missStreakField.disjoint L.disabledField ∧
  0 < L.size

/-- The concrete x86-64-style layout witness: 24-byte `KeyEntry`, 32-byte
optional slot (1-byte tag, 7 bytes padding, 24-byte payload), 512 slots,
then `used`, `miss_streak`, `disabled`, rounded up to the 8-byte alignment. -/
def keyCacheLayoutLP64 : KeyCacheLayout :=
  { entry :=
      { ptrOffset := 0, ptrSize := 8,
        lenOffset := 8, lenSize := 4,
        objOffset := 16, objSize := 8,
        align := 8, size := 24 }
    slots :=
      { count := keyCacheSlots, tagOffset := 0, tagSize := 1,
        payloadOffset := 8, stride := 32,
        entry :=
          { ptrOffset := 0, ptrSize := 8,
            lenOffset := 8, lenSize := 4,
            objOffset := 16, objSize := 8,
            align := 8, size := 24 } }
    slotsOffset := 0
    usedOffset := 16384, usedSize := 4
    missStreakOffset := 16388, missStreakSize := 4
    disabledOffset := 16392, disabledSize := 1
    size := 16400 }

theorem keyCacheLayoutLP64_Admissible : keyCacheLayoutLP64.Admissible := by
  simp [KeyCacheLayout.Admissible, KeyEntryLayout.Admissible,
    OptionalArrayLayout.Admissible, PlainField.inBounds, PlainField.disjoint,
    KeyEntryLayout.ptrField, KeyEntryLayout.lenField, KeyEntryLayout.objField,
    KeyCacheLayout.slotsField, KeyCacheLayout.usedField,
    KeyCacheLayout.missStreakField, KeyCacheLayout.disabledField,
    keyCacheLayoutLP64, keyCacheSlots]

theorem keyCacheLayoutLP64_size : keyCacheLayoutLP64.size = 16400 := rfl

theorem keyCacheLayoutLP64_slotStride : keyCacheLayoutLP64.slots.stride = 32 := rfl

/-! ## Access geometry and field obligations -/

def KeyCacheLayout.slotsEnd (L : KeyCacheLayout) : Nat :=
  L.slotsOffset + L.slots.count * L.slots.stride

def KeyCacheLayout.slotBase (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotsOffset + i * L.slots.stride

def KeyCacheLayout.slotTagOffset (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotBase i + L.slots.tagOffset

def KeyCacheLayout.slotPayloadOffset (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotBase i + L.slots.payloadOffset

def KeyCacheLayout.slotPtrOffset (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotPayloadOffset i + L.entry.ptrOffset

def KeyCacheLayout.slotLenOffset (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotPayloadOffset i + L.entry.lenOffset

def KeyCacheLayout.slotObjOffset (L : KeyCacheLayout) (i : Nat) : Nat :=
  L.slotPayloadOffset i + L.entry.objOffset

theorem KeyCacheLayout.slot_fields_in_bounds {L : KeyCacheLayout}
    (h : L.Admissible) {i : Nat} (hi : i < L.slots.count) :
    L.slotTagOffset i + L.slots.tagSize ≤ L.size ∧
      L.slotPtrOffset i + L.entry.ptrSize ≤ L.size ∧
      L.slotLenOffset i + L.entry.lenSize ≤ L.size ∧
      L.slotObjOffset i + L.entry.objSize ≤ L.size := by
  obtain ⟨he, hs, hsame, hslOff, huSz, huOff, hmSz, hmOff, hdSz,
    hslB, huB, hmB, hdB, hslU, hslM, hslD, huM, huD, hmD, hsz⟩ := h
  obtain ⟨hcount, hto, hts, hpo, hstr, hent, htagPay, htagStr, hpayStr, hstrPos⟩ := hs
  obtain ⟨halignE, hptrSz, hlenSz, hobjSz, hptrB, hlenB, hobjB, -, -, -, hsizePosE⟩ := he
  have hsEnd : L.slotsEnd ≤ L.size := by
    unfold KeyCacheLayout.slotsEnd
    exact hslB.end_le
  have hstrideDef : L.slots.stride = L.slots.payloadOffset + L.entry.size := by
    rw [← hsame]
    exact hstr
  have hptrBound : L.entry.ptrOffset + L.entry.ptrSize ≤ L.entry.size :=
    hptrB.end_le
  have hlenBound : L.entry.lenOffset + L.entry.lenSize ≤ L.entry.size :=
    hlenB.end_le
  have hobjBound : L.entry.objOffset + L.entry.objSize ≤ L.entry.size :=
    hobjB.end_le
  have hbase : L.slotBase i + L.slots.stride ≤ L.slotsEnd := by
    unfold KeyCacheLayout.slotBase KeyCacheLayout.slotsEnd
    have hmul : (i + 1) * L.slots.stride ≤ L.slots.count * L.slots.stride :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hpayBase : L.slotPayloadOffset i + L.entry.size ≤ L.size := by
    have hpayEq : L.slotBase i + L.slots.payloadOffset + L.entry.size =
        L.slotBase i + L.slots.stride := by
      rw [Nat.add_assoc, ← hstrideDef]
    have hb := hbase
    unfold KeyCacheLayout.slotPayloadOffset
    rw [← hpayEq] at hb
    exact Nat.le_trans hb hsEnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold KeyCacheLayout.slotTagOffset
    have htagLeStride : L.slots.tagOffset + L.slots.tagSize ≤ L.slots.stride := by
      omega
    have hb := hbase
    omega
  · unfold KeyCacheLayout.slotPtrOffset
    have hb := hpayBase
    unfold KeyCacheLayout.slotPayloadOffset at hb
    omega
  · unfold KeyCacheLayout.slotLenOffset
    have hb := hpayBase
    unfold KeyCacheLayout.slotPayloadOffset at hb
    omega
  · unfold KeyCacheLayout.slotObjOffset
    have hb := hpayBase
    unfold KeyCacheLayout.slotPayloadOffset at hb
    omega

/-! ## Optional-array state, zeroing and release order -/

/-- A cached member-name entry: the raw pointer word of `ptr`, the recorded
length, and the cached object identity. -/
structure KeyEntrySource where
  ptrWord : Nat
  len : Nat
  obj : ObjId
deriving Repr, DecidableEq

/-- The logical state of the `KeyCache` aggregate. -/
structure KeyCacheImage where
  slots : List (Option KeyEntrySource)
  used : Nat
  missStreak : Nat
  disabled : Bool
deriving Repr, DecidableEq

/-- The empty cache image produced by `Fused.keyCache` after zeroing slots and
initialising the counters. -/
def emptyKeyCacheImage (L : KeyCacheLayout) : KeyCacheImage :=
  { slots := List.replicate L.slots.count none
    used := 0
    missStreak := 0
    disabled := false }

theorem emptyKeyCacheImage_slots {L : KeyCacheLayout} :
    (emptyKeyCacheImage L).slots.length = L.slots.count ∧
      (emptyKeyCacheImage L).used = 0 ∧
      (emptyKeyCacheImage L).missStreak = 0 ∧
      (emptyKeyCacheImage L).disabled = false := by
  simp [emptyKeyCacheImage]

theorem emptyKeyCacheImage_slots_count {L : KeyCacheLayout}
    (h : L.Admissible) :
    (emptyKeyCacheImage L).slots.length = keyCacheSlots := by
  rw [emptyKeyCacheImage_slots.1]
  exact h.2.1.1

/-- The list of cached object ids in slot order; this is exactly the sequence
the `Fused.deinit` loop releases. -/
def KeyCacheImage.ids (kc : KeyCacheImage) : List ObjId :=
  kc.slots.filterMap (Option.map KeyEntrySource.obj)

def KeyCacheImage.ownedOccurs (kc : KeyCacheImage) (inv : Invocation) : Prop :=
  ∀ o, kc.ids.occurs o ≤ inv.owned.occurs o

/-- Map the layout-level key cache image to the existing logical
`FusedCacheContracts.KeyCacheState`; the source pointer word is dropped from
the logical cache state while object identity, length and occupancy are kept. -/
def KeyCacheImage.toKeyCacheState (kc : KeyCacheImage) : KeyCacheState :=
  { slots := kc.slots.map (Option.map (fun e =>
      ({ obj := e.obj, len := e.len, bytes := [] } : KeyEntry)))
    used := kc.used
    missStreak := kc.missStreak
    disabled := kc.disabled }

private theorem keyCacheImage_ids_aux (slots : List (Option KeyEntrySource)) :
    (slots.map (Option.map (fun e =>
      ({ obj := e.obj, len := e.len, bytes := [] } : KeyEntry)))).filterMap
        (fun s => Option.map KeyEntry.obj s) =
      slots.filterMap (Option.map KeyEntrySource.obj) := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | none => simpa [List.map_cons, List.filterMap, Option.map] using ih
      | some e =>
          simp only [List.map_cons, List.filterMap_cons, Option.map_some,
            List.cons.injEq, true_and]
          exact ih

theorem KeyCacheImage.toKeyCacheState_ids (kc : KeyCacheImage) :
    kc.toKeyCacheState.ids = kc.ids := by
  unfold KeyCacheImage.toKeyCacheState KeyCacheState.ids KeyCacheImage.ids
  exact keyCacheImage_ids_aux kc.slots

theorem KeyCacheImage.toKeyCacheState_slots_length (kc : KeyCacheImage) :
    kc.toKeyCacheState.slots.length = kc.slots.length := by
  simp [KeyCacheImage.toKeyCacheState]

/-- Ownership obligation carried over to the existing `FusedCacheContracts`
state: every cached object id occurs no more often than the invocation owns it. -/
theorem KeyCacheImage.toKeyCacheState_ownedBound_iff
    (kc : KeyCacheImage) (inv : Invocation) :
    kc.toKeyCacheState.OwnedBound inv ↔ kc.ownedOccurs inv := by
  unfold KeyCacheState.OwnedBound KeyCacheImage.ownedOccurs
  rw [KeyCacheImage.toKeyCacheState_ids]

theorem KeyCacheImage.ids_empty {L : KeyCacheLayout} :
    (emptyKeyCacheImage L).ids = [] := by
  unfold KeyCacheImage.ids emptyKeyCacheImage
  induction L.slots.count with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate, Option.map, List.filterMap, ih]

theorem KeyCacheImage.ids_map_transfer (kc : KeyCacheImage) :
    kc.ids = (kc.slots.filterMap id).map KeyEntrySource.obj := by
  unfold KeyCacheImage.ids
  induction kc.slots with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | none => simpa [List.filterMap] using ih
      | some e => simp [List.filterMap, ih]

/-- The source `@memset(cache.slots[0..], null)` clears every slot; on the
layout image this is the all-`none` list of exactly the declared slot count. -/
def memsetSlots (L : KeyCacheLayout) : List (Option KeyEntrySource) :=
  List.replicate L.slots.count none

theorem memsetSlots_eq_empty {L : KeyCacheLayout} :
    memsetSlots L = (emptyKeyCacheImage L).slots := rfl

theorem memsetSlots_length {L : KeyCacheLayout} (h : L.Admissible) :
    (memsetSlots L).length = keyCacheSlots := by
  rw [memsetSlots_eq_empty]
  exact emptyKeyCacheImage_slots_count h

theorem memsetSlots_no_entries {L : KeyCacheLayout} :
    (memsetSlots L).filterMap id = [] := by
  unfold memsetSlots
  induction L.slots.count with
  | zero => rfl
  | succ n ih => simp [List.replicate, List.filterMap, ih]

/-- Every slot's tag and entry payload lie in its stride window, and distinct
slots are disjoint by construction of fixed-stride optional elements. -/
theorem KeyCacheLayout.slot_windows_disjoint {L : KeyCacheLayout}
    {i j : Nat} (hij : i ≠ j) :
    L.slotBase i + L.slots.stride ≤ L.slotBase j ∨
      L.slotBase j + L.slots.stride ≤ L.slotBase i := by
  unfold KeyCacheLayout.slotBase
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · left
    have hmul : (i + 1) * L.slots.stride ≤ j * L.slots.stride :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    have heq : (i + 1) * L.slots.stride = i * L.slots.stride + L.slots.stride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · right
    have hmul : (j + 1) * L.slots.stride ≤ i * L.slots.stride :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
    have heq : (j + 1) * L.slots.stride = j * L.slots.stride + L.slots.stride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The layout contract for the source declarations: declared field sizes,
slot count, logical zeroed-slot initialization, and the empty release list;
ownership is linked separately by `keyCacheLayout_release_owned_bridge` and
concrete field offsets are parameters, not compiler facts. -/
theorem keyCacheLayout_contract (L : KeyCacheLayout) (h : L.Admissible) :
    L.entry.ptrSize = 8 ∧ L.entry.lenSize = 4 ∧ L.entry.objSize = 8 ∧
      L.slots.count = keyCacheSlots ∧ L.slots.tagSize = 1 ∧
      L.slots.stride = L.slots.payloadOffset + L.entry.size ∧
      (memsetSlots L).length = keyCacheSlots ∧
      (memsetSlots L).filterMap id = [] ∧
      (emptyKeyCacheImage L).ids = [] ∧
      0 < L.size ∧ 0 < L.slots.stride := by
  have hAdm := h
  obtain ⟨he, hs, hsame, hslOff, huSz, huOff, hmSz, hmOff, hdSz,
    hslB, huB, hmB, hdB, hslU, hslM, hslD, huM, huD, hmD, hsz⟩ := h
  obtain ⟨hcount, hto, hts, hpo, hstr, hent, htagPay, htagStr, hpayStr, hstrPos⟩ := hs
  obtain ⟨halignE, hptrSz, hlenSz, hobjSz, hptrB, hlenB, hobjB, -, -, -, hsizePosE⟩ := he
  have hstrideEq : L.slots.stride = L.slots.payloadOffset + L.entry.size := by
    rw [← hsame]
    exact hstr
  refine ⟨hptrSz, hlenSz, hobjSz, hcount, hts, hstrideEq, ?_, ?_, ?_, hsz, hstrPos⟩
  · exact memsetSlots_length hAdm
  · exact memsetSlots_no_entries
  · exact KeyCacheImage.ids_empty

/-- The ownership/lifetime obligation for the cache's cached objects, bridged
to the existing `KeyCacheState.OwnedBound` used by the Fused deinit contracts. -/
theorem keyCacheLayout_release_owned_bridge {kc : KeyCacheImage} {inv : Invocation}
    (h : kc.toKeyCacheState.OwnedBound inv) : kc.ownedOccurs inv :=
  (KeyCacheImage.toKeyCacheState_ownedBound_iff kc inv).1 h

/-- The ownership/lifetime obligation for the cache's cached objects: every
cached object id occurs in the invocation's owned list at least as often as in
the slot-order release list. -/
theorem keyCacheLayout_release_owned {kc : KeyCacheImage} {inv : Invocation}
    (h : kc.ownedOccurs inv) :
    ∀ o, (kc.ids.occurs o) ≤ inv.owned.occurs o := h

/-- The existing `Fused.keyCache` allocation contract is specialized to a
supplied admissible layout element size `L.size`; this does not prove the
compiler's actual `@sizeOf(KeyCache)`, which remains the explicitly supplied
x86-64 layout fact closed with the `KeyCache` row in `KeyCacheClosure`. -/
theorem keyCacheLayout_fused_keyCache_contract {S : Singletons} {A : AllocOp}
    {L : KeyCacheLayout} (hL : L.Admissible) (hA : A.Admissible)
    {m : Mem} {st : FusedBuilderState} (hwf : m.WF)
    (hst : FusedBuilderValid S m st) :
    (∀ kc, st.keyCache = some kc →
      FusedKeyCacheDenotes A m st L.size = some (kc, st, m)) ∧
    (st.keyCache = none →
      match sliceAlloc A m L.size 1 with
      | .ok (some p) n m' =>
          n = 1 ∧
          FusedKeyCacheDenotes A m st L.size =
            some (emptyKeyCacheState,
              FusedSetKeyCache st emptyKeyCacheState, m') ∧
          m'.WF ∧
          FusedBuilderValid S m' (FusedSetKeyCache st emptyKeyCacheState) ∧
          (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
          (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
            c.owner = .zig ∧ c.extent = L.size ∧ c.refs = 0 ∧
            c.borrows = 0)
      | .ok none _ _ => FusedKeyCacheDenotes A m st L.size = none
      | .fail m' => m' = m ∧ FusedKeyCacheDenotes A m st L.size = none) :=
  Fused_keyCache_contract (S := S) (A := A) hA hwf hst L.size

/-! ## Non-vacuity witnesses -/

theorem witness_keyCacheLayout_fields :
    keyCacheLayoutLP64.entry.ptrSize = 8 ∧
      keyCacheLayoutLP64.entry.lenSize = 4 ∧
      keyCacheLayoutLP64.entry.objSize = 8 ∧
      keyCacheLayoutLP64.slots.count = keyCacheSlots ∧
      keyCacheLayoutLP64.slots.stride = 32 ∧
      keyCacheLayoutLP64.size = 16400 := by
  decide

theorem witness_keyCacheLayout_memset :
    (memsetSlots keyCacheLayoutLP64).length = 512 ∧
      (memsetSlots keyCacheLayoutLP64).filterMap id = [] ∧
      (emptyKeyCacheImage keyCacheLayoutLP64).ids = [] := by
  refine ⟨memsetSlots_length keyCacheLayoutLP64_Admissible, ?_, ?_⟩
  · exact memsetSlots_no_entries
  · exact KeyCacheImage.ids_empty

#print axioms keyCacheLayout_contract
#print axioms keyCacheLayout_fused_keyCache_contract
#print axioms keyCacheLayout_release_owned_bridge
#print axioms keyCacheLayoutLP64_Admissible
#print axioms witness_keyCacheLayout_fields
#print axioms witness_keyCacheLayout_memset

end Zjson.MemoryBridge
