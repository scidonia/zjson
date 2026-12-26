/-
Exact source boundary and constructor interface for the bounded tiny builder
(`python/src/zigolean_tiny_ext.zig`).

The module fixes the constructor-call interface `TinyConstructorOps.Spec`
(source C-API postconditions and ownership frames for every `dom.*` call used
by the tiny methods), the exact source-pin manifest for the six full method
bodies, the small M1 arenas used by the Unicode and code-point denotations, and
the concrete fresh-object realization `shippedTinyConstructorOps`.
-/
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.ParserProof.FusedRefinement.KeyCacheSource
import Zjson.MemoryBridge.TinySlots
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.MemoryBridge.TinyBuilderCore
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.Utf8Strict
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Constructor-call boundary interface -/

def tinyConstructorEnv (E : Env) : Prop :=
  E.layout.sequence.Assumptions ∧ E.layout.dict.Assumptions ∧
  E.layout.unicode.Assumptions ∧ E.layout.long.Assumptions ∧
  E.layout.float.Assumptions

structure TinyConstructorOps (S : Singletons) (E : Env) where
  newList : TinyKeyClientState → List (Option ObjId) →
    Except Fail ObjId × TinyKeyClientState
  newDict : TinyKeyClientState → List (Option ObjId) →
    Except Fail ObjId × TinyKeyClientState
  newAscii : TinyKeyClientState → List UInt8 → Nat →
    Except Fail ObjId × TinyKeyClientState
  newUnicodeKnown : TinyKeyClientState → List UInt8 → Nat → Nat → Nat →
    Except Fail ObjId × TinyKeyClientState
  newUnicodeFromCodes : TinyKeyClientState → List Nat → Nat → Nat →
    Except Fail ObjId × TinyKeyClientState
  newSigned : TinyKeyClientState → Int →
    Except Fail ObjId × TinyKeyClientState
  newUnsigned : TinyKeyClientState → Nat →
    Except Fail ObjId × TinyKeyClientState
  newFloat : TinyKeyClientState → Int →
    Except Fail ObjId × TinyKeyClientState
  newNone : TinyKeyClientState → Except Fail ObjId × TinyKeyClientState
  newTrue : TinyKeyClientState → Except Fail ObjId × TinyKeyClientState
  newFalse : TinyKeyClientState → Except Fail ObjId × TinyKeyClientState
  retainCached : ObjId → TinyKeyClientState →
    Except Fail Unit × TinyKeyClientState
  release : ObjId → TinyKeyClientState → TinyKeyClientState
  clearError : TinyKeyClientState → TinyKeyClientState

def TinyKeyFrame (S : Singletons) (m0 : Mem) (ks ks' : TinyKeyClientState) : Prop :=
  TinyKeyInvariant S m0 ks' ∧
  ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
  ks'.st.cur = ks.st.cur ∧ ks'.st.codes = ks.st.codes ∧
  ks'.kc = ks.kc

def TinyConstructorOkFrame (S : Singletons) (m0 : Mem)
    (ks ks' : TinyKeyClientState) (k : ObjId) : Prop :=
  TinyKeyFrame S m0 ks ks' ∧ ks'.st.items = ks.st.items ∧
  TinyOwnedResult S ks.st ks'.st k

def TinyConstructorErrFrame (S : Singletons) (m0 : Mem)
    (ks ks' : TinyKeyClientState) : Prop :=
  TinyKeyFrame S m0 ks ks' ∧ ks'.st.items = ks.st.items

def TinyDictCallPost (S : Singletons) (m0 : Mem)
    (ks ks' : TinyKeyClientState) (slots outSlots : List (Option ObjId))
    (k : ObjId) : Prop :=
  TinyKeyFrame S m0 ks ks' ∧ ks'.st.items = outSlots ∧
  (∀ x : ObjId, ks'.st.inv.owned.occurs x =
    ks.st.inv.owned.occurs x - (slotIds slots).occurs x +
      (slotIds outSlots).occurs x + (if x = k then 1 else 0))

def TinyListCallPost (S : Singletons) (m0 : Mem)
    (ks ks' : TinyKeyClientState) (slots : List (Option ObjId))
    (k : ObjId) : Prop :=
  TinyKeyFrame S m0 ks ks' ∧ ks'.st.items = [] ∧
  TinyContainerResult S slots ks.st ks'.st k

/-! ## Unicode and code-point source denotations -/

def tinyAsciiCodePoints (bytes : List UInt8) (len : Nat) : List Nat :=
  (bytes.take len).map (fun b => b.toNat)

def tinyBytesArena (bytes : List UInt8) : Ptr × Mem := tinyDocArena bytes

def tinyKnownCodePoints (bytes : List UInt8) (byte_len maxchar : Nat) : List Nat :=
  let a := tinyBytesArena bytes
  unicodeKnownValues a.2 a.1 byte_len (unicodeWidthC maxchar)

/-- Canonical width-4 `u32` code-point arena for the source `[tiny_bound]u32`
codes array: one little-endian 32-bit word per code point, initialized. -/
def tinyCodesArenaDef (codes : List Nat) : Ptr × Mem :=
  let a := Mem.empty.alloc (codes.length * 4) .borrowed
  let p := a.1
  let p4 : Ptr := { p with width := 4 }
  let c : Cell :=
    { gen := p.prov.gen
      extent := codes.length * 4
      bytes := fun j =>
        UInt8.ofNat (Nat.shiftRight (codes.getD (j / 4) 0) (8 * (j % 4)))
      init := fun j => decide (j < codes.length * 4)
      refs := 0
      borrows := 0
      owner := .borrowed }
  (p4, a.2.setCell p.prov.id c)

def tinyCodesArena (codes : List Nat) : Ptr × Mem :=
  tinyCodesArenaDef codes

def tinyFromCodesCodePoints (codes : List Nat) (nchars maxchar : Nat) : List Nat :=
  let a := tinyCodesArena codes
  unicodeFromCodesValues a.2 a.1 nchars (unicodeWidthC maxchar)

def TinyUnicodeNewContent (E : Env) (s t : Invocation)
    (size maxchar : Int) (r : ApiResult) (out : List Arg)
    (o : ObjId) (st : PyStr) : Prop :=
  UnicodeNewSuccess E s t size maxchar r out o st

private theorem tinyBytesNat_of_bytes_upto (v base n : Nat)
    (a : Zjson.Semantics.Model.Alloc)
    (ha : ∀ j, j < n →
      a.bytes (base + j) = UInt8.ofNat (Nat.shiftRight v (8 * j))) :
    Zjson.Semantics.Model.Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  induction n with
  | zero =>
      simp only [Zjson.Semantics.Model.Ptr.bytesNat]
      rw [show 8 * 0 = 0 by decide, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
      simp only [Zjson.Semantics.Model.Ptr.bytesNat]
      rw [ha n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))]
      simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem tinyCellBytesNat4 (c : Cell) (base v : Nat)
    (hbytes : ∀ j, j < 4 →
      c.bytes (base + j) = UInt8.ofNat (Nat.shiftRight v (8 * j))) :
    c.bytesNat base 4 = v % 2 ^ 32 := by
  have h := tinyBytesNat_of_bytes_upto (base := base) (n := 4) v c.toAlloc
    (fun j hj => hbytes j hj)
  unfold Cell.bytesNat
  rw [h]

private theorem tinyLandU32 (v : Nat) :
    Nat.land v 0xFFFFFFFF = v % 2 ^ 32 := by
  rw [Nat.land_eq]
  have hpow : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
  rw [hpow, Nat.and_two_pow_sub_one_eq_mod]

private theorem tinyListGetDZeroOfGe (codes : List Nat) {o : Nat}
    (h : codes.length ≤ o) : codes.getD o 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

private theorem tinyMul4AddDiv (o j : Nat) (hj : j < 4) :
    (o * 4 + j) / 4 = o := by
  have h : o * 4 + j = j + 4 * o := by omega
  rw [h, Nat.add_mul_div_left j o (by decide : 0 < 4),
    Nat.div_eq_of_lt hj, Nat.zero_add]

private theorem tinyMul4AddMod (o j : Nat) (hj : j < 4) :
    (o * 4 + j) % 4 = j := by
  have h : o * 4 + j = j + 4 * o := by omega
  rw [h, Nat.add_mul_mod_self_left j 4 o, Nat.mod_eq_of_lt hj]

private theorem tinyCodesArena_codeWord (codes : List Nat) (o : Nat) :
    unicodeCodeWord (tinyCodesArena codes).2 (tinyCodesArena codes).1 o =
      Nat.land (codes.getD o 0) 0xFFFFFFFF := by
  let a := Mem.empty.alloc (codes.length * 4) .borrowed
  let p := a.1
  let p4 : Ptr := { p with width := 4 }
  let c : Cell :=
    { gen := p.prov.gen
      extent := codes.length * 4
      bytes := fun j =>
        UInt8.ofNat (Nat.shiftRight (codes.getD (j / 4) 0) (8 * (j % 4)))
      init := fun j => decide (j < codes.length * 4)
      refs := 0
      borrows := 0
      owner := .borrowed }
  let m := a.2.setCell p.prov.id c
  have hPtr : (tinyCodesArena codes).1 = p4 := rfl
  have hMem : (tinyCodesArena codes).2 = m := rfl
  have hoff0 : p4.offset = 0 := rfl
  have hwid : p4.width = 4 := rfl
  have hcells : m.cells p4.prov.id = some c := by
    have hid : p4.prov.id = p.prov.id := rfl
    rw [hid]
    simp [m, Mem.setCell]
  have hgen : c.gen = p4.prov.gen := rfl
  unfold unicodeCodeWord
  rw [hPtr, hMem]
  by_cases hin : o < codes.length
  · have hbytes : ∀ j, j < 4 →
        c.bytes (o * 4 + j) =
          UInt8.ofNat (Nat.shiftRight (codes.getD o 0) (8 * j)) := by
      intro j hj
      show UInt8.ofNat (Nat.shiftRight
        (codes.getD ((o * 4 + j) / 4) 0) (8 * ((o * 4 + j) % 4))) = _
      rw [tinyMul4AddDiv o j hj, tinyMul4AddMod o j hj]
    have hload : p4.load? m o = .ok ((codes.getD o 0) % 2 ^ 32) := by
      apply (Ptr.load?_eq_ok_iff (m := m) (p := p4) (i := o) hcells).mpr
      refine ⟨hgen, ?_, ?_, ?_⟩
      · rw [hoff0, hwid]
        have hcExt : c.extent = codes.length * 4 := rfl
        rw [hcExt]
        omega
      · rw [hwid]
        apply List.all_eq_true.mpr
        intro k hk
        have hk4 : k < 4 := List.mem_range.mp hk
        change decide (0 + o * 4 + k < codes.length * 4) = true
        exact decide_eq_true (by omega)
      · rw [hoff0, hwid]
        show (codes.getD o 0) % 2 ^ 32 = c.bytesNat (0 + o * 4) 4
        rw [Nat.zero_add]
        exact (tinyCellBytesNat4 c (o * 4) (codes.getD o 0) hbytes).symm
    rw [hload]
    exact (tinyLandU32 (codes.getD o 0)).symm
  · have hle : codes.length ≤ o := Nat.le_of_not_lt hin
    have hload : p4.load? m o = .error .outOfBounds := by
      apply Ptr.load_oob (m := m) (p := p4) (c := c) (i := o) hcells ?_ ?_
      · exact hgen
      · rw [hoff0, hwid]
        have hcExt : c.extent = codes.length * 4 := rfl
        rw [hcExt]
        omega
    rw [hload]
    rw [tinyListGetDZeroOfGe codes hle]
    decide

/-- `tinyFromCodesCodePoints` over the code arena agrees with the masked code
points of `unicodeFromCodesValues`: for each output position `o < nchars`, the
arena word `codes.getD o 0` masked to 32 bits, then masked by
`unicodeFromCodesMask (unicodeWidthC maxchar)`. -/
theorem tinyFromCodesCodePoints_eq_source (codes : List Nat) (nchars maxchar : Nat) :
    tinyFromCodesCodePoints codes nchars maxchar =
      (List.range nchars).map (fun o =>
        Nat.land (Nat.land (codes.getD o 0) 0xFFFFFFFF)
          (unicodeFromCodesMask (unicodeWidthC maxchar))) := by
  simp only [tinyFromCodesCodePoints, unicodeFromCodesValues]
  apply List.map_congr_left
  intro o _
  rw [tinyCodesArena_codeWord codes o]

def TinyDictPairKeys (s : Invocation) (pairs : List (ObjId × ObjId)) : Prop :=
  ∀ p ∈ pairs, ∃ ck : HeapObject, s.heap.lookup p.1 = some ck ∧
    ∃ sk : PyStr, ck.obj = .str sk

/-- Source-level `newDictFromRefs` relation: keys are string/hash-capable,
values are arbitrary Python objects; `DictPairStrings`' value-string
restriction is deliberately omitted. -/
def TinyDictFromRefsDenotes (S : Singletons) (E : Env) (s : Invocation)
    (slots : List (Option ObjId)) (r : ApiResult) (t : Invocation)
    (outSlots : List (Option ObjId)) : Prop :=
  (∃ out e, slots.length / 2 = 0 ∧
      (dictNew E).postErr s [] r out e t ∧ outSlots = slots) ∨
  (∃ out e, slots.length / 2 ≠ 0 ∧
      (dictNewPresized E).postErr s
        [.num (Int.ofNat (slots.length / 2))] r out e t ∧
      outSlots = slots) ∨
  (∃ sp : DictSlotSplit slots, ∃ d t0 t', ∃ out : List Arg,
      NewDictCreationPost E s sp.pairs d t0 ∧
      TinyDictPairKeys s sp.pairs ∧
      DictLoopTrace E S d t0 sp.pairs t' (clearedPairsSlots sp.pairs) ∧
      r = .newRef d ∧ t = t' ∧ outSlots = clearedSlots sp.pairs sp.tail) ∨
  (∃ sp : DictSlotSplit slots, ∃ pref rest k v d t0 t',
      sp.pairs = pref ++ (k, v) :: rest ∧
      NewDictCreationPost E s sp.pairs d t0 ∧
      TinyDictPairKeys s sp.pairs ∧
      DictLoopTrace E S d t0 sp.pairs t'
        (clearedPairsSlots pref ++ [some k, some v] ++ livePairSlots rest) ∧
      r = .null ∧ t = t' ∧
      outSlots = clearedPairsSlots pref ++ [some k, some v] ++
        livePairSlots rest ++ sp.tail)

structure TinyConstructorOps.Spec (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) : Prop where
  env : tinyConstructorEnv E
  newList_ok : ∀ {m0 ks ks' slots k},
    TinyKeyInvariant S m0 ks → slots = ks.st.items →
    ops.newList ks slots = (.ok k, ks') →
      TinyListCallPost S m0 ks ks' slots k ∧
      newListFromRefsDenotes E ks.st.inv slots (.newRef k) ks'.st.inv
  newList_err : ∀ {m0 ks ks' slots f},
    TinyKeyInvariant S m0 ks → slots = ks.st.items →
    ops.newList ks slots = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (listNew E).postErr ks.st.inv [.num slots.length]
        .null out e ks'.st.inv
  newDict_ok : ∀ {m0 ks ks' slots k},
    TinyKeyInvariant S m0 ks → slots = ks.st.items →
    ops.newDict ks slots = (.ok k, ks') →
      ∃ outSlots, TinyDictCallPost S m0 ks ks' slots outSlots k ∧
      TinyDictFromRefsDenotes S E ks.st.inv slots (.newRef k) ks'.st.inv outSlots
  newDict_err : ∀ {m0 ks ks' slots f},
    TinyKeyInvariant S m0 ks → slots = ks.st.items →
    ops.newDict ks slots = (.error f, ks') →
      f = .pyError ∧ TinyKeyFrame S m0 ks ks' ∧
      ∃ outSlots, ks'.st.items = outSlots ∧
      TinyDictFromRefsDenotes S E ks.st.inv slots .null ks'.st.inv outSlots
  newAscii_ok : ∀ {m0 ks ks' bytes len k},
    TinyKeyInvariant S m0 ks → ops.newAscii ks bytes len = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      ∃ out st, TinyUnicodeNewContent E ks.st.inv ks'.st.inv
        (len : Int) 0x7F (.newRef k) out k st ∧
        st.kind = .ascii ∧ st.codePoints = tinyAsciiCodePoints bytes len
  newAscii_err : ∀ {m0 ks ks' bytes len f},
    TinyKeyInvariant S m0 ks → ops.newAscii ks bytes len = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (unicodeNew E).postErr ks.st.inv
        [.num (len : Int), .num 0x7F] .null out e ks'.st.inv
  newUnicodeKnown_ok : ∀ {m0 ks ks' bytes len nchars maxchar k},
    TinyKeyInvariant S m0 ks →
    ops.newUnicodeKnown ks bytes len nchars maxchar = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      ∃ out st,
        (unicodeWidthC maxchar ≤ 0x7F ∧
          TinyUnicodeNewContent E ks.st.inv ks'.st.inv
            (len : Int) 0x7F (.newRef k) out k st ∧
          st.kind = .ascii ∧ st.codePoints = tinyAsciiCodePoints bytes len) ∨
        (¬ unicodeWidthC maxchar ≤ 0x7F ∧
          TinyUnicodeNewContent E ks.st.inv ks'.st.inv
            (nchars : Int) (unicodeWidthC maxchar : Int) (.newRef k) out k st ∧
          st.kind = StrKind.ofMaxChar (unicodeWidthC maxchar) ∧
          st.codePoints = tinyKnownCodePoints bytes len maxchar)
  newUnicodeKnown_err : ∀ {m0 ks ks' bytes len nchars maxchar f},
    TinyKeyInvariant S m0 ks →
    ops.newUnicodeKnown ks bytes len nchars maxchar = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ((unicodeWidthC maxchar ≤ 0x7F ∧
          ∃ out e, (unicodeNew E).postErr ks.st.inv
            [.num (len : Int), .num 0x7F] .null out e ks'.st.inv) ∨
       (¬ unicodeWidthC maxchar ≤ 0x7F ∧
          ∃ out e, (unicodeNew E).postErr ks.st.inv
            [.num (nchars : Int), .num (unicodeWidthC maxchar : Int)]
            .null out e ks'.st.inv))
  newUnicodeFromCodes_ok : ∀ {m0 ks ks' codes nchars maxchar k},
    TinyKeyInvariant S m0 ks →
    ops.newUnicodeFromCodes ks codes nchars maxchar = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      ∃ out st, TinyUnicodeNewContent E ks.st.inv ks'.st.inv
        (nchars : Int) (unicodeCallMaxchar maxchar : Int) (.newRef k) out k st ∧
        st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar) ∧
        st.codePoints = tinyFromCodesCodePoints codes nchars maxchar
  newUnicodeFromCodes_err : ∀ {m0 ks ks' codes nchars maxchar f},
    TinyKeyInvariant S m0 ks →
    ops.newUnicodeFromCodes ks codes nchars maxchar = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (unicodeNew E).postErr ks.st.inv
        [.num (nchars : Int), .num (unicodeCallMaxchar maxchar : Int)]
        .null out e ks'.st.inv
  newSigned_ok : ∀ {m0 ks ks' v k},
    TinyKeyInvariant S m0 ks → ops.newSigned ks v = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      newSignedDenotes E ks.st.inv v (.newRef k) ks'.st.inv
  newSigned_err : ∀ {m0 ks ks' v f},
    TinyKeyInvariant S m0 ks → ops.newSigned ks v = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (longFromLongLong E).postErr ks.st.inv [.num v]
        .null out e ks'.st.inv
  newUnsigned_ok : ∀ {m0 ks ks' v k},
    TinyKeyInvariant S m0 ks → ops.newUnsigned ks v = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      newUnsignedDenotes E ks.st.inv (Int.ofNat v) (.newRef k) ks'.st.inv
  newUnsigned_err : ∀ {m0 ks ks' v f},
    TinyKeyInvariant S m0 ks → ops.newUnsigned ks v = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (longFromUnsigned E).postErr ks.st.inv [.num (Int.ofNat v)]
        .null out e ks'.st.inv
  newFloat_ok : ∀ {m0 ks ks' bits k},
    TinyKeyInvariant S m0 ks → ops.newFloat ks bits = (.ok k, ks') →
      TinyConstructorOkFrame S m0 ks ks' k ∧
      newFloatDenotes E ks.st.inv bits (.newRef k) ks'.st.inv
  newFloat_err : ∀ {m0 ks ks' bits f},
    TinyKeyInvariant S m0 ks → ops.newFloat ks bits = (.error f, ks') →
      f = .pyError ∧ TinyConstructorErrFrame S m0 ks ks' ∧
      ∃ out e, (floatFromDouble E).postErr ks.st.inv [.num bits]
        .null out e ks'.st.inv
  newNone_eq : ∀ {m0 ks},
    TinyKeyInvariant S m0 ks → ops.newNone ks =
      (.ok S.none, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.none } }) ∧
      TinyKeyFrame S m0 ks { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.none } }
  newTrue_eq : ∀ {m0 ks},
    TinyKeyInvariant S m0 ks → ops.newTrue ks =
      (.ok S.true, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.true } }) ∧
      TinyKeyFrame S m0 ks { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.true } }
  newFalse_eq : ∀ {m0 ks},
    TinyKeyInvariant S m0 ks → ops.newFalse ks =
      (.ok S.false, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.false } }) ∧
      TinyKeyFrame S m0 ks { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.false } }
  retainCached_eq : ∀ {m0 ks o},
    TinyKeyInvariant S m0 ks → ops.retainCached o ks =
      (.ok (), { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel o } })
  release_eq : ∀ {ks o},
    ops.release o ks = { ks with st := { ks.st with
      inv := ks.st.inv.releaseOne o } }
  clearError_eq : ∀ {ks},
    ops.clearError ks = tinyKeyClearErrorState ks

/-! ## Shared full-state method result vocabulary -/

def tinyResidualOwned (ks : TinyKeyClientState) (x : ObjId) : Nat :=
  ks.st.inv.owned.occurs x - ks.kc.ids.occurs x

def TinyMethodOkPost (S : Singletons) (m0 : Mem) (ks : TinyKeyClientState)
    (o : ObjId) (ks' : TinyKeyClientState) : Prop :=
  TinyKeyInvariant S m0 ks' ∧
  ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
  ks'.st.cur.n = ks.st.cur.n ∧ ks'.st.cur.bytes = ks.st.cur.bytes ∧
  ks'.st.items = [] ∧ ks'.st.codes = ks.st.codes ∧
  ks'.st.inv.err = none ∧ o ∈ ks'.st.inv.owned ∧ o ∉ ks'.st.inv.errRefs ∧
  ks.st.cur.i < ks'.st.cur.i ∧ ks'.st.cur.i ≤ ks'.st.cur.n ∧
  (∀ x : ObjId, tinyResidualOwned ks' x =
    tinyResidualOwned ks x + (if x = o then 1 else 0))

def TinyMethodErrPost (S : Singletons) (m0 : Mem) (ks : TinyKeyClientState)
    (e : TinySourceError) (ks' : TinyKeyClientState) : Prop :=
  TinyKeyInvariant S m0 ks' ∧
  ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
  ks'.st.cur.n = ks.st.cur.n ∧ ks'.st.cur.bytes = ks.st.cur.bytes ∧
  ks'.st.items = [] ∧ ks'.st.codes = ks.st.codes ∧
  (∀ x : ObjId, tinyResidualOwned ks' x = tinyResidualOwned ks x) ∧
  ks'.st.inv.errRefs = [] ∧
  (e = .fallback ∨ ∃ f : Fail, e = .fail f)

def TinyFullMethodSpec (S : Singletons) (m0 : Mem)
    (op : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) : Prop :=
  ∀ ks : TinyKeyClientState,
    TinyKeyInvariant S m0 ks → ks.st.items = [] →
    ks.st.inv.err = none → ks.st.cur.i < ks.st.cur.n →
    ks.st.cur.n ≤ tinyBoundBytes →
    let out := op ks
    let ks' := out.2
    (∀ o : ObjId, out.1 = .ok o → TinyMethodOkPost S m0 ks o ks') ∧
    (∀ e : TinySourceError, out.1 = .error e →
      TinyMethodErrPost S m0 ks e ks')

structure TinyFullRunContract (S : Singletons) (m0 : Mem)
    (ks ks' : TinyKeyClientState) (res : TinyResult ObjId) : Prop where
  outcome : (∃ e : TinySourceError, res = .error e) ∨ ∃ o : ObjId, res = .ok o
  frameMem : ks'.st.mem = ks.st.mem
  frameDoc : ks'.st.doc = ks.st.doc
  frameN : ks'.st.cur.n = ks.st.cur.n
  frameBytes : ks'.st.cur.bytes = ks.st.cur.bytes
  frameItems : ks'.st.items = []
  frameCodes : ks'.st.codes = ks.st.codes
  successDocCell : ∀ o, res = .ok o →
    ∃ c : Cell, ks'.st.mem.cells ks'.st.doc.prov.id = some c
  successOwned : ∀ o, res = .ok o →
    o ∈ ks'.st.inv.owned ∧ ks'.st.inv.err = none ∧
      o ∉ ks'.st.inv.errRefs
  invariant : TinyKeyInvariant S m0 ks'

/-! ## Concrete constructor realization -/

/-- Deterministic fresh-object selector: one past the largest heap object id. -/
def freshObjId (s : Invocation) : ObjId :=
  s.heap.objects.foldl (fun a b => Nat.max a b) 0 + 1

def tinyAsciiCodePointsOkB (bytes : List UInt8) (len : Nat) : Bool :=
  decide ((tinyAsciiCodePoints bytes len).length = len) &&
    (bytes.take len).all (fun b => decide (b.toNat ≤ 0x7F))

def tinyKnownCodePointsOkB (bytes : List UInt8) (len nchars maxchar : Nat) : Bool :=
  let cps := tinyKnownCodePoints bytes len maxchar
  decide (cps.length = nchars) &&
    cps.all (fun c => decide (c ≤ unicodeWidthC maxchar))

def tinyFromCodesCodePointsOkB (codes : List Nat) (nchars maxchar : Nat) : Bool :=
  let cps := tinyFromCodesCodePoints codes nchars maxchar
  decide (cps.length = nchars) &&
    cps.all (fun c => decide (c ≤ unicodeCallMaxchar maxchar))

private def tinyUnicodeAllocError : PyErr :=
  ⟨.memory, "PyUnicode_New", none, none⟩

private def tinyDictNewAllocError : PyErr :=
  ⟨.memory, "PyDict_New", none, none⟩

private def tinyDictNewPresizedAllocError : PyErr :=
  ⟨.memory, "_PyDict_NewPresized", none, none⟩

private def tinyDictPairSplit : List (Option ObjId) →
    List (ObjId × ObjId) × List (Option ObjId)
  | some k :: some v :: rest =>
      let r := tinyDictPairSplit rest
      ((k, v) :: r.1, r.2)
  | rest => ([], rest)

private def tinyDictPairKeysStrB (inv : Invocation)
    (pairs : List (ObjId × ObjId)) : Bool :=
  pairs.all (fun p =>
    match inv.heap.lookup p.1 with
    | some ck => match ck.obj with
      | .str _ => true
      | _ => false
    | none => false)

def tinyDictInstall (inv : Invocation) (d : ObjId) :
    List (ObjId × ObjId) → Invocation
  | [] => inv
  | (k, v) :: rest =>
      let inv1 := inv.dictUpsert d k v
      let inv2 := (inv1.releaseOne k).releaseOne v
      tinyDictInstall inv2 d rest

private def shippedNewList (ks : TinyKeyClientState) (slots : List (Option ObjId)) :
    Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let k := freshObjId inv
  let inv0 := inv.alloc k (.list [])
  let inv' := listInstall inv0 k slots
  (.ok k, { ks with st := { ks.st with inv := inv', items := [] } })

def shippedNewDict (ks : TinyKeyClientState) (slots : List (Option ObjId)) :
    Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let split := tinyDictPairSplit slots
  let pairs := split.1
  let tail := split.2
  if decide (pairs.length = slots.length / 2) && tinyDictPairKeysStrB inv pairs then
    let k := freshObjId inv
    let outSlots := clearedSlots pairs tail
    let inv0 := inv.alloc k (.dict [])
    let inv' := tinyDictInstall inv0 k pairs
    (.ok k, { ks with st := { ks.st with inv := inv', items := outSlots } })
  else
    let e := if slots.length / 2 = 0 then tinyDictNewAllocError
      else tinyDictNewPresizedAllocError
    (.error .pyError, { ks with st := { ks.st with
      inv := inv.raise e, items := slots } })

def shippedNewAscii (ks : TinyKeyClientState) (bytes : List UInt8)
    (len : Nat) : Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  if tinyAsciiCodePointsOkB bytes len then
    let k := freshObjId inv
    let st : PyStr := { kind := .ascii, codePoints := tinyAsciiCodePoints bytes len }
    let inv' := inv.alloc k (.str st)
    (.ok k, { ks with st := { ks.st with inv := inv' } })
  else
    (.error .pyError, { ks with st := { ks.st with inv := inv.raise tinyUnicodeAllocError } })

def shippedNewUnicodeKnown (ks : TinyKeyClientState) (bytes : List UInt8)
    (len nchars maxchar : Nat) : Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let width := unicodeWidthC maxchar
  if width ≤ 0x7F then
    if tinyAsciiCodePointsOkB bytes len then
      let k := freshObjId inv
      let st : PyStr := { kind := .ascii, codePoints := tinyAsciiCodePoints bytes len }
      let inv' := inv.alloc k (.str st)
      (.ok k, { ks with st := { ks.st with inv := inv' } })
    else
      (.error .pyError, { ks with st := { ks.st with inv := inv.raise tinyUnicodeAllocError } })
  else
    if tinyKnownCodePointsOkB bytes len nchars maxchar then
      let k := freshObjId inv
      let st : PyStr :=
        { kind := StrKind.ofMaxChar width,
          codePoints := tinyKnownCodePoints bytes len maxchar }
      let inv' := inv.alloc k (.str st)
      (.ok k, { ks with st := { ks.st with inv := inv' } })
    else
      (.error .pyError, { ks with st := { ks.st with inv := inv.raise tinyUnicodeAllocError } })

def shippedNewUnicodeFromCodes (ks : TinyKeyClientState) (codes : List Nat)
    (nchars maxchar : Nat) : Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  if tinyFromCodesCodePointsOkB codes nchars maxchar then
    let k := freshObjId inv
    let st : PyStr :=
      { kind := StrKind.ofMaxChar (unicodeCallMaxchar maxchar),
        codePoints := tinyFromCodesCodePoints codes nchars maxchar }
    let inv' := inv.alloc k (.str st)
    (.ok k, { ks with st := { ks.st with inv := inv' } })
  else
    (.error .pyError, { ks with st := { ks.st with inv := inv.raise tinyUnicodeAllocError } })

def shippedNewSigned (ks : TinyKeyClientState) (v : Int) :
    Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let k := freshObjId inv
  let inv' := inv.alloc k (.int (PyLong.ofInt v))
  (.ok k, { ks with st := { ks.st with inv := inv' } })

def shippedNewUnsigned (ks : TinyKeyClientState) (v : Nat) :
    Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let k := freshObjId inv
  let inv' := inv.alloc k (.int (PyLong.ofNat v))
  (.ok k, { ks with st := { ks.st with inv := inv' } })

def shippedNewFloat (ks : TinyKeyClientState) (bits : Int) :
    Except Fail ObjId × TinyKeyClientState :=
  let inv := ks.st.inv
  let k := freshObjId inv
  let inv' := inv.alloc k (.float (Float.ofBits (UInt64.ofNat bits.toNat)))
  (.ok k, { ks with st := { ks.st with inv := inv' } })

def shippedTinyConstructorOps (S : Singletons) (E : Env) :
    TinyConstructorOps S E :=
  { newList := fun ks slots => shippedNewList ks slots
    newDict := fun ks slots => shippedNewDict ks slots
    newAscii := fun ks bytes len => shippedNewAscii ks bytes len
    newUnicodeKnown := fun ks bytes len nchars maxchar =>
      shippedNewUnicodeKnown ks bytes len nchars maxchar
    newUnicodeFromCodes := fun ks codes nchars maxchar =>
      shippedNewUnicodeFromCodes ks codes nchars maxchar
    newSigned := fun ks v => shippedNewSigned ks v
    newUnsigned := fun ks v => shippedNewUnsigned ks v
    newFloat := fun ks bits => shippedNewFloat ks bits
    newNone := fun ks =>
      (.ok S.none, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.none } })
    newTrue := fun ks =>
      (.ok S.true, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.true } })
    newFalse := fun ks =>
      (.ok S.false, { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel S.false } })
    retainCached := fun o ks =>
      (.ok (), { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel o } })
    release := fun o ks => { ks with st := { ks.st with
      inv := ks.st.inv.releaseOne o } }
    clearError := fun ks => tinyKeyClearErrorState ks }

theorem tinyFoldlMaxAcc_le (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl (fun a b => Nat.max a b) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons a rest ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc a) (ih (Nat.max acc a))

theorem tinyFoldlMaxMono (l : List Nat) {acc₁ acc₂ : Nat}
    (h : acc₁ ≤ acc₂) :
    l.foldl (fun a b => Nat.max a b) acc₁ ≤
      l.foldl (fun a b => Nat.max a b) acc₂ := by
  induction l generalizing acc₁ acc₂ with
  | nil => exact h
  | cons a rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (Nat.max_le.mpr
        ⟨Nat.le_trans h (Nat.le_max_left acc₂ a), Nat.le_max_right acc₂ a⟩)

theorem tinyFoldlMaxMem (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl (fun a b => Nat.max a b) 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with hxa | hxr
      · rw [hxa]
        exact Nat.le_trans (Nat.le_max_right 0 a)
          (tinyFoldlMaxAcc_le rest (Nat.max 0 a))
      · exact Nat.le_trans (ih hxr)
          (tinyFoldlMaxMono rest (Nat.le_max_left 0 a))

private theorem tinyHeapLiveMemObjects {h : Heap} {o : ObjId}
    (hlive : h.live o = true) : o ∈ h.objects := by
  unfold Heap.live at hlive
  cases hl : h.lookup o with
  | none => rw [hl] at hlive; simp at hlive
  | some e =>
      exact List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hl)

theorem tinyFreshObjId_gt {s : Invocation} {x : ObjId}
    (hx : x ∈ s.heap.objects) : x < freshObjId s := by
  unfold freshObjId
  exact Nat.lt_succ_of_le (tinyFoldlMaxMem s.heap.objects x hx)

private theorem tinyFreshObjId_notMemObjects {s : Invocation} :
    freshObjId s ∉ s.heap.objects := by
  intro hx
  exact Nat.lt_irrefl _ (tinyFreshObjId_gt hx)

private theorem tinyFreshObjId_notMemOwned {S : Singletons} {s : Invocation}
    (hms : Invocation.MultiSafe S s) : freshObjId s ∉ s.owned := by
  intro hmem
  have hlive := List.all_eq_true.mp hms.2.2.1 (freshObjId s) hmem
  exact tinyFreshObjId_notMemObjects (tinyHeapLiveMemObjects hlive)

private theorem tinyFreshObjId_notMemBorrowed {S : Singletons} {s : Invocation}
    (hms : Invocation.MultiSafe S s) : freshObjId s ∉ s.borrowed := by
  intro hmem
  have hlive := List.all_eq_true.mp
    hms.2.2.2.1.borrowed_live (freshObjId s) hmem
  exact tinyFreshObjId_notMemObjects (tinyHeapLiveMemObjects hlive)

private theorem tinyAlloc_lookup_self (s : Invocation) {k : ObjId}
    {obj : PyObject} (hk : k ∉ s.heap.objects) :
    (s.alloc k obj).heap.lookup k =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects hk)
    (k, { obj := obj, refcnt := 1, immortal := false })]
  simp

private theorem tinyAlloc_owned_occurs {s : Invocation} {k : ObjId}
    {obj : PyObject} (hk : k ∉ s.owned) (x : ObjId) :
    (s.alloc k obj).owned.occurs x =
      s.owned.occurs x + (if x = k then 1 else 0) := by
  show (k :: s.owned).occurs x = _
  rw [List.occurs_cons]
  have hz : s.owned.occurs k = 0 := List.occurs_eq_zero_of_not_mem hk
  by_cases h : x = k
  · subst h
    simp [hz]
  · have hk' : ¬ k = x := fun hh => h hh.symm
    rw [if_neg hk', if_neg h]
    simp

private theorem tinyKeyCacheValid_alloc {S : Singletons} {kc : GlobalKeyCache}
    {s : Invocation} {k : ObjId} {obj : PyObject}
    (hv : KeyCacheValid S kc s)
    (hkObj : k ∉ s.heap.objects) (hkOwn : k ∉ s.owned)
    (hkBor : k ∉ s.borrowed)
    (hobj : obj.wellFormed) (hch : obj.children = [])
    (hde : obj.dictEntries = []) (hne : obj ≠ .none)
    (htrue : obj ≠ .bool true) (hfalse : obj ≠ .bool false) :
    KeyCacheValid S kc (s.alloc k obj) := by
  have hpost : AllocPost s obj (.newRef k) (s.alloc k obj) :=
    ⟨k, rfl, hkObj, hkOwn, hkBor, rfl⟩
  have hms' : Invocation.MultiSafe S (s.alloc k obj) :=
    allocPost_multiSafe hv.multi_safe hpost hobj hch hde hne htrue hfalse
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
    hv.hash_bound, hv.misses_bound, hv.miss_disable, hv.torn_down_disabled,
    ?_, ?_, ?_, hms'⟩
  · intro x
    rw [tinyAlloc_owned_occurs hkOwn x]
    have hb := hv.owned_bound x
    omega
  · intro o ho
    exact hv.err_disjoint o ho
  · intro o ho
    have hlive := hv.live o ho
    have hneobj : o ≠ k := by
      intro h
      subst h
      exact hkObj (tinyHeapLiveMemObjects hlive)
    rw [Invocation.alloc_live_of_ne (s := s) (o := k) (x := o)
      (obj := obj) hneobj]
    exact hlive

private theorem tinyKeyInvariant_alloc {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {k : ObjId} {obj : PyObject}
    (hkObj : k ∉ ks.st.inv.heap.objects) (hkOwn : k ∉ ks.st.inv.owned)
    (hkBor : k ∉ ks.st.inv.borrowed)
    (hobj : obj.wellFormed) (hch : obj.children = [])
    (hde : obj.dictEntries = []) (hne : obj ≠ .none)
    (htrue : obj ≠ .bool true) (hfalse : obj ≠ .bool false) :
    TinyKeyInvariant S m0
        { ks with st := { ks.st with inv := ks.st.inv.alloc k obj } } ∧
      TinyOwnedResult S ks.st
        { ks.st with inv := ks.st.inv.alloc k obj } k := by
  let s := ks.st.inv
  have hpost : AllocPost s obj (.newRef k) (s.alloc k obj) :=
    ⟨k, rfl, hkObj, hkOwn, hkBor, rfl⟩
  have hms' : Invocation.MultiSafe S (s.alloc k obj) :=
    allocPost_multiSafe hinv.tiny.multiSafe hpost hobj hch hde hne htrue hfalse
  have htiny' : TinyInvariant S m0 { ks.st with inv := s.alloc k obj } := by
    refine hinv.tiny.invFrame hms' ?_ ?_
    · intro x
      rw [tinyAlloc_owned_occurs hkOwn x]
      have hb := hinv.tiny.slotBound x
      omega
    · intro o ho
      exact hinv.tiny.slotErr o ho
  have hcache' : KeyCacheValid S ks.kc (s.alloc k obj) :=
    tinyKeyCacheValid_alloc hinv.cache hkObj hkOwn hkBor hobj hch hde hne
      htrue hfalse
  have hcomb' : ∀ x, (slotIds ks.st.items).occurs x +
      ks.kc.ids.occurs x ≤ (s.alloc k obj).owned.occurs x := by
    intro x
    rw [tinyAlloc_owned_occurs hkOwn x]
    have hc := hinv.combined x
    omega
  refine ⟨⟨htiny', hcache', hcomb'⟩, ?_⟩
  refine ⟨hms', ?_, ?_⟩
  · rw [tinyAlloc_owned_occurs hkOwn k]
    have hz : s.owned.occurs k = 0 := List.occurs_eq_zero_of_not_mem hkOwn
    simp [hz]
  · intro x hxk
    rw [tinyAlloc_owned_occurs hkOwn x]
    rw [if_neg hxk]
    simp

private theorem tinyConstructorOkFrame_alloc {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {k : ObjId} {obj : PyObject}
    (hkObj : k ∉ ks.st.inv.heap.objects) (hkOwn : k ∉ ks.st.inv.owned)
    (hkBor : k ∉ ks.st.inv.borrowed)
    (hobj : obj.wellFormed) (hch : obj.children = [])
    (hde : obj.dictEntries = []) (hne : obj ≠ .none)
    (htrue : obj ≠ .bool true) (hfalse : obj ≠ .bool false) :
    TinyConstructorOkFrame S m0 ks
      { ks with st := { ks.st with inv := ks.st.inv.alloc k obj } } k := by
  obtain ⟨hkey, hownRes⟩ := tinyKeyInvariant_alloc hinv hkObj hkOwn hkBor
    hobj hch hde hne htrue hfalse
  exact ⟨⟨hkey, rfl, rfl, rfl, rfl, rfl⟩, rfl, hownRes⟩

private theorem tinyKeyFrame_raise {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (e : PyErr) (hval : e.value = none) (htb : e.traceback = none) :
    TinyKeyFrame S m0 ks
      { ks with st := { ks.st with inv := ks.st.inv.raise e } } := by
  let s := ks.st.inv
  have hms' : Invocation.MultiSafe S (s.raise e) := by
    refine Invocation.raise_multiSafe hinv.tiny.multiSafe ?_
    intro o ho
    simp [hval, htb] at ho
  have htiny' : TinyInvariant S m0 { ks.st with inv := s.raise e } := by
    refine hinv.tiny.invFrame hms' ?_ ?_
    · intro x
      exact hinv.tiny.slotBound x
    · intro o ho
      simp [Invocation.errRefs, Invocation.raise, hval, htb]
  have hcache' : KeyCacheValid S ks.kc (s.raise e) := by
    refine ⟨hinv.cache.single_len, hinv.cache.table_len, hinv.cache.slot_len,
      hinv.cache.bytes_len, hinv.cache.hash_bound, hinv.cache.misses_bound,
      hinv.cache.miss_disable, hinv.cache.torn_down_disabled, ?_, ?_, ?_, hms'⟩
    · intro x
      exact hinv.cache.owned_bound x
    · intro o ho
      simp [Invocation.errRefs, Invocation.raise, hval, htb]
    · intro o ho
      exact hinv.cache.live o ho
  have hcomb' : ∀ x, (slotIds ks.st.items).occurs x +
      ks.kc.ids.occurs x ≤ (s.raise e).owned.occurs x := by
    intro x
    exact hinv.combined x
  exact ⟨⟨htiny', hcache', hcomb'⟩, rfl, rfl, rfl, rfl, rfl⟩

private theorem tinyStr_wellFormed {st : PyStr} {m : Nat}
    (hkind : st.kind = StrKind.ofMaxChar m) (hm : m ≤ 0x10FFFF)
    (hcps : ∀ c ∈ st.codePoints, c ≤ m) : st.wellFormed := by
  cases st with
  | mk kind cps =>
      dsimp only at hkind ⊢
      rw [hkind]
      exact unicodeNew_str_wellFormed hm hcps

private theorem tinyStrObj_wellFormed {st : PyStr} (h : st.wellFormed) :
    (PyObject.str st).wellFormed := by
  simpa [PyObject.wellFormed, PyObject.wellFormedB, PyStr.wellFormed] using h

private theorem tinyUnicodeSuccess {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg}
    {o : ObjId} {st : PyStr}
    (hr : r = .newRef o) (hout : out = [])
    (hfresh : o ∉ s.heap.objects)
    (ht : t = s.alloc o (.str st))
    (hlen : st.codePoints.length = size.toNat)
    (hkind : st.kind = StrKind.ofMaxChar maxchar.toNat)
    (hbound : ∀ c ∈ st.codePoints, c ≤ maxchar.toNat) :
    UnicodeNewSuccess E s t size maxchar r out o st := by
  refine ⟨?_, hr, hfresh, ht, hlen, hkind, hbound⟩
  unfold unicodeNew
  dsimp only
  refine ⟨o, st.codePoints, hlen, hbound, hr, hout, ?_⟩
  rw [ht]
  have hst : st =
      { kind := StrKind.ofMaxChar maxchar.toNat,
        codePoints := st.codePoints } := by
    cases st with
    | mk kind cps =>
        dsimp only at hkind
        rw [hkind]
  rw [hst]

private theorem tinyAsciiCodePointsOkB_spec {bytes : List UInt8} {len : Nat}
    (h : tinyAsciiCodePointsOkB bytes len = true) :
    (tinyAsciiCodePoints bytes len).length = len ∧
      ∀ b ∈ bytes.take len, b.toNat ≤ 0x7F := by
  unfold tinyAsciiCodePointsOkB at h
  rw [Bool.and_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [decide_eq_true_eq] at h1
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2
  intro b hb
  exact decide_eq_true_eq.mp (h2 b hb)

private theorem tinyKnownCodePointsOkB_spec {bytes : List UInt8}
    {len nchars maxchar : Nat}
    (h : tinyKnownCodePointsOkB bytes len nchars maxchar = true) :
    (tinyKnownCodePoints bytes len maxchar).length = nchars ∧
      ∀ c ∈ tinyKnownCodePoints bytes len maxchar,
        c ≤ unicodeWidthC maxchar := by
  unfold tinyKnownCodePointsOkB at h
  dsimp only at h
  rw [Bool.and_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [decide_eq_true_eq] at h1
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2
  intro c hc
  exact decide_eq_true_eq.mp (h2 c hc)

private theorem tinyFromCodesCodePointsOkB_spec {codes : List Nat}
    {nchars maxchar : Nat}
    (h : tinyFromCodesCodePointsOkB codes nchars maxchar = true) :
    (tinyFromCodesCodePoints codes nchars maxchar).length = nchars ∧
      ∀ c ∈ tinyFromCodesCodePoints codes nchars maxchar,
        c ≤ unicodeCallMaxchar maxchar := by
  unfold tinyFromCodesCodePointsOkB at h
  dsimp only at h
  rw [Bool.and_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [decide_eq_true_eq] at h1
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2
  intro c hc
  exact decide_eq_true_eq.mp (h2 c hc)

private theorem tinyOccursPosMem {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega

private theorem tinyLiveLookup {h : Heap} {o : ObjId} (hl : h.live o = true) :
    ∃ c : HeapObject, h.lookup o = some c := by
  unfold Heap.live at hl
  cases hlook : h.lookup o with
  | none => rw [hlook] at hl; simp at hl
  | some c => exact ⟨c, rfl⟩

private theorem tinyOwnedLive {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) {o : ObjId} (ho : o ∈ s.owned) :
    s.heap.live o = true :=
  List.all_eq_true.mp hs.2.2.1 o ho

private theorem tinyRetainCachedLive {s : Invocation} {k x : ObjId}
    (hl : s.heap.live x = true) :
    (s.retainCachedModel k).heap.live x = true := by
  unfold Invocation.retainCachedModel
  cases hlook : s.heap.lookup k with
  | none => exact hl
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        exact hl
      · simp only [himm, if_false]
        change (s.acquire k).heap.live x = true
        unfold Invocation.acquire Heap.incRef
        rw [Heap.live_modify]
        exact hl

private theorem tinyKeyInvariant_retain {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {k : ObjId}
    (hlive : ks.st.inv.heap.live k = true) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel k } } := by
  let s := ks.st.inv
  have hret := retainCachedModel_multiSafe (S := S) (s := s) (o := k)
    hinv.tiny.multiSafe hlive
  have hocc : ∀ o, (s.retainCachedModel k).owned.occurs o =
      s.owned.occurs o + (if o = k then 1 else 0) :=
    fun o => retainCachedModel_owned_occurs_all hlive o
  have herrEq : (s.retainCachedModel k).errRefs = s.errRefs :=
    retainCachedModel_errRefs s k
  have htiny : TinyInvariant S m0
      { ks.st with inv := s.retainCachedModel k } :=
    hinv.tiny.retainSingleton hlive
  have hcache : KeyCacheValid S ks.kc (s.retainCachedModel k) := by
    refine ⟨hinv.cache.single_len, hinv.cache.table_len, hinv.cache.slot_len,
      hinv.cache.bytes_len, hinv.cache.hash_bound, hinv.cache.misses_bound,
      hinv.cache.miss_disable, hinv.cache.torn_down_disabled, ?_, ?_, ?_,
      hret.1⟩
    · intro o
      rw [hocc o]
      have hb := hinv.cache.owned_bound o
      change ks.kc.ids.occurs o ≤
        ks.st.inv.owned.occurs o + (if o = k then 1 else 0)
      by_cases hok : o = k
      · rw [if_pos hok]; omega
      · rw [if_neg hok]; omega
    · intro o ho
      rw [herrEq]
      exact hinv.cache.err_disjoint o ho
    · intro o ho
      exact tinyRetainCachedLive (hinv.cache.live o ho)
  have hcomb : ∀ x, (slotIds ks.st.items).occurs x +
      ks.kc.ids.occurs x ≤ (s.retainCachedModel k).owned.occurs x := by
    intro x
    rw [hocc x]
    have hb := hinv.combined x
    change (slotIds ks.st.items).occurs x + ks.kc.ids.occurs x ≤
      ks.st.inv.owned.occurs x + (if x = k then 1 else 0)
    omega
  exact ⟨htiny, hcache, hcomb⟩

private theorem tinyKeyFrame_retain {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {k : ObjId}
    (hlive : ks.st.inv.heap.live k = true) :
    TinyKeyFrame S m0 ks
      { ks with st := { ks.st with
        inv := ks.st.inv.retainCachedModel k } } :=
  ⟨tinyKeyInvariant_retain hinv hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem tinyIntToNatNat (n : Nat) : ((n : Int)).toNat = n := by simp

private theorem tinyOccursAppend (a b : List ObjId) (o : ObjId) :
    (a ++ b).occurs o = a.occurs o + b.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem tinyClearedPairsSlots_length (pairs : List (ObjId × ObjId)) :
    (clearedPairsSlots pairs).length = pairs.length * 2 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change (([none, none] : List (Option ObjId)) ++ clearedPairsSlots rest).length =
        (rest.length + 1) * 2
      rw [List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem tinyClearedSlots_length (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) :
    (clearedSlots pairs tail).length = pairs.length * 2 + tail.length := by
  unfold clearedSlots
  rw [List.length_append, tinyClearedPairsSlots_length]

private theorem tinySlotIds_clearedSlots (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) :
    slotIds (clearedSlots pairs tail) = slotIds tail := by
  unfold clearedSlots
  rw [slotIds_append]
  have hzero : slotIds (clearedPairsSlots pairs) = [] := by
    induction pairs with
    | nil => rfl
    | cons p rest ih =>
        obtain ⟨k, v⟩ := p
        change slotIds ([none, none] ++ clearedPairsSlots rest) = []
        rw [slotIds_append, ih]
        rfl
  rw [hzero]
  rfl

private theorem tinyDictNewPostErr {E : Env} {s : Invocation} :
    (dictNew E).postErr s [] .null [] tinyDictNewAllocError
      (s.raise tinyDictNewAllocError) := by
  unfold dictNew tinyDictNewAllocError
  simp

private theorem tinyDictPresizedPostErr {E : Env} {s : Invocation} {m : Int} :
    (dictNewPresized E).postErr s [.num m] .null []
      tinyDictNewPresizedAllocError (s.raise tinyDictNewPresizedAllocError) := by
  unfold dictNewPresized tinyDictNewPresizedAllocError
  simp

private theorem tinyUnicodePostErr {E : Env} {s : Invocation}
    {size maxchar : Int} :
    (unicodeNew E).postErr s [.num size, .num maxchar] .null []
      tinyUnicodeAllocError (s.raise tinyUnicodeAllocError) := by
  unfold unicodeNew tinyUnicodeAllocError
  simp

private theorem tinyDictPairSplit_spec (slots : List (Option ObjId)) :
    let p := tinyDictPairSplit slots
    slots = livePairSlots p.1 ++ p.2 ∧
      p.1.length * 2 + p.2.length = slots.length := by
  have h : ∀ n : Nat, ∀ slots : List (Option ObjId),
      slots.length ≤ n →
      slots = livePairSlots (tinyDictPairSplit slots).1 ++
          (tinyDictPairSplit slots).2 ∧
        (tinyDictPairSplit slots).1.length * 2 +
          (tinyDictPairSplit slots).2.length = slots.length := by
    intro n
    induction n with
    | zero =>
        intro slots hlen
        cases slots with
        | nil => simp [tinyDictPairSplit, livePairSlots]
        | cons a t => simp at hlen
    | succ n ih =>
        intro slots hlen
        cases slots with
        | nil => simp [tinyDictPairSplit, livePairSlots]
        | cons a t =>
            cases a with
            | none => simp [tinyDictPairSplit, livePairSlots]
            | some k =>
                cases t with
                | nil => simp [tinyDictPairSplit, livePairSlots]
                | cons b rest =>
                    cases b with
                    | none => simp [tinyDictPairSplit, livePairSlots]
                    | some v =>
                        have hrest : rest.length ≤ n := by
                          simp only [List.length_cons] at hlen
                          omega
                        obtain ⟨hrestEq, hrestLen⟩ := ih rest hrest
                        have hstep : tinyDictPairSplit (some k :: some v :: rest) =
                            ((k, v) :: (tinyDictPairSplit rest).1,
                              (tinyDictPairSplit rest).2) := rfl
                        rw [hstep]
                        have hlive : livePairSlots
                            ((k, v) :: (tinyDictPairSplit rest).1) =
                            [some k, some v] ++
                              livePairSlots (tinyDictPairSplit rest).1 := rfl
                        rw [hlive]
                        constructor
                        · rw [List.append_assoc, ← hrestEq]
                          rfl
                        · simp only [List.length_cons, List.length_append,
                            List.length_nil]
                          omega
  exact h slots.length slots (Nat.le_refl _)

private theorem tinyLivePairSlots_length (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = pairs.length * 2 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change (([some k, some v] : List (Option ObjId)) ++ livePairSlots rest).length =
        (rest.length + 1) * 2
      rw [List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem tinySlotIds_livePairSlots (pairs : List (ObjId × ObjId)) :
    slotIds (livePairSlots pairs) = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change slotIds ([some k, some v] ++ livePairSlots rest) =
        k :: v :: pairIds rest
      rw [slotIds_append, ih]
      rfl

private theorem tinyDictPairKeysStrB_spec {inv : Invocation}
    {pairs : List (ObjId × ObjId)}
    (h : tinyDictPairKeysStrB inv pairs = true) :
    TinyDictPairKeys inv pairs := by
  unfold tinyDictPairKeysStrB at h
  rw [List.all_eq_true] at h
  intro p hp
  have hp' := h p hp
  cases hl : inv.heap.lookup p.1 with
  | none => rw [hl] at hp'; cases hp'
  | some ck =>
      rw [hl] at hp'
      dsimp only at hp'
      cases ho : ck.obj with
      | str sk =>
          refine Exists.intro ck ?_
          refine And.intro rfl ?_
          exact Exists.intro sk ho
      | none => simp [ho] at hp'
      | bool b => simp [ho] at hp'
      | int n => simp [ho] at hp'
      | float f => simp [ho] at hp'
      | bytes b => simp [ho] at hp'
      | byteArray ba => simp [ho] at hp'
      | memoryView mv => simp [ho] at hp'
      | list xs => simp [ho] at hp'
      | tuple xs => simp [ho] at hp'
      | dict es => simp [ho] at hp'
      | other name => simp [ho] at hp'

private theorem tinyHeapDropEdgeLookupObj {h : Heap} {o x : ObjId}
    {c : HeapObject} (hold : h.lookup x = some c) {c' : HeapObject}
    (hnew : (h.dropEdge o).lookup x = some c') : c'.obj = c.obj := by
  by_cases hxo : x = o
  · subst hxo
    unfold Heap.dropEdge at hnew
    rw [hold] at hnew
    dsimp only at hnew
    by_cases himm : c.immortal = true
    · rw [if_pos himm] at hnew
      rw [hold] at hnew
      injection hnew with hEq
      rw [← hEq]
    · rw [if_neg himm] at hnew
      by_cases hle : c.refcnt ≤ 1
      · rw [if_pos hle] at hnew
        rw [Heap.lookup_eraseId_self] at hnew
        cases hnew
      · rw [if_neg hle] at hnew
        unfold Heap.decRef at hnew
        rw [Heap.lookup_modify_self, hold] at hnew
        simp at hnew
        rw [← hnew]
  · rw [Heap.lookup_dropEdge_of_ne (h := h) (o := o) (x := x) hxo] at hnew
    rw [hold] at hnew
    injection hnew with hEq
    rw [← hEq]

private theorem tinyDropEdge_lookup_none {h : Heap} {o x : ObjId}
    (hx : h.lookup x = none) : (h.dropEdge o).lookup x = none := by
  by_cases hxo : x = o
  · subst hxo
    unfold Heap.dropEdge
    rw [hx]
    dsimp only
    exact hx
  · rw [Heap.lookup_dropEdge_of_ne (h := h) (o := o) (x := x) hxo, hx]

private theorem tinyHeapDropEdgeTwiceLookupObj {h : Heap} {o₁ o₂ x : ObjId}
    {c : HeapObject} (hold : h.lookup x = some c) {c' : HeapObject}
    (hnew : ((h.dropEdge o₁).dropEdge o₂).lookup x = some c') :
    c'.obj = c.obj := by
  cases hm : (h.dropEdge o₁).lookup x with
  | none =>
      have hnone : ((h.dropEdge o₁).dropEdge o₂).lookup x = none :=
        tinyDropEdge_lookup_none (h := h.dropEdge o₁) (o := o₂) (x := x) hm
      rw [hnone] at hnew
      cases hnew
  | some cm =>
      have h1 : cm.obj = c.obj :=
        tinyHeapDropEdgeLookupObj (h := h) (o := o₁) hold hm
      have h2 : c'.obj = cm.obj :=
        tinyHeapDropEdgeLookupObj (h := h.dropEdge o₁) (o := o₂) hm hnew
      exact h2.trans h1

private theorem tinyMemRemoveFirstOwnedOfNe {l : List ObjId} {o x : ObjId}
    (hx : x ∈ l) (hne : x ≠ o) : x ∈ l.removeFirstOwned o := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        rcases List.mem_cons.mp hx with h | h
        · exact absurd (h.trans hao) hne
        · exact h
      · rw [if_neg hao]
        rcases List.mem_cons.mp hx with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem tinyOccursRemoveTwo {l : List ObjId} {k v x : ObjId}
    (hk : k ∈ l) (hv : v ∈ l.removeFirstOwned k) :
    ((l.removeFirstOwned k).removeFirstOwned v).occurs x =
      l.occurs x - (if x = k then 1 else 0) - (if x = v then 1 else 0) := by
  by_cases hxv : x = v
  · subst hxv
    have h2 : ((l.removeFirstOwned k).removeFirstOwned x).occurs x =
        (l.removeFirstOwned k).occurs x - 1 :=
      List.occurs_removeFirstOwned hv
    rw [h2]
    by_cases hxk : x = k
    · subst hxk
      have h1 : (l.removeFirstOwned x).occurs x = l.occurs x - 1 :=
        List.occurs_removeFirstOwned hk
      rw [h1]
      simp
    · have hkx : ¬ k = x := fun h => hxk h.symm
      have h1 : (l.removeFirstOwned k).occurs x = l.occurs x :=
        List.occurs_removeFirstOwned_of_ne (l := l) (o := k) (x := x) hxk
      rw [h1]
      simp [hxk]
  · have h2 : ((l.removeFirstOwned k).removeFirstOwned v).occurs x =
        (l.removeFirstOwned k).occurs x :=
      List.occurs_removeFirstOwned_of_ne (l := l.removeFirstOwned k) (o := v) (x := x)
        hxv
    rw [h2]
    by_cases hxk : x = k
    · subst hxk
      have h1 : (l.removeFirstOwned x).occurs x = l.occurs x - 1 :=
        List.occurs_removeFirstOwned hk
      rw [h1]
      simp [hxv]
    · have hkx : ¬ k = x := fun h => hxk h.symm
      have h1 : (l.removeFirstOwned k).occurs x = l.occurs x :=
        List.occurs_removeFirstOwned_of_ne (l := l) (o := k) (x := x) hxk
      rw [h1]
      simp [hxk, hxv]

private theorem tinyPairIdsOccursCons (k v x : ObjId)
    (rest : List (ObjId × ObjId)) :
    (pairIds ((k, v) :: rest)).occurs x =
      (if x = k then 1 else 0) + (if x = v then 1 else 0) +
        (pairIds rest).occurs x := by
  rw [pairIds_cons, List.occurs_cons, List.occurs_cons]
  by_cases hxk : x = k
  · have hkx : k = x := hxk.symm
    rw [if_pos hkx, if_pos hxk]
    by_cases hxv : x = v
    · have hvx : v = x := hxv.symm
      rw [if_pos hxv, if_pos hvx]
      omega
    · have hvx : ¬ v = x := fun h => hxv h.symm
      rw [if_neg hxv, if_neg hvx]
      omega
  · have hkx : ¬ k = x := fun h => hxk h.symm
    rw [if_neg hkx, if_neg hxk]
    by_cases hxv : x = v
    · have hvx : v = x := hxv.symm
      rw [if_pos hxv, if_pos hvx]
      omega
    · have hvx : ¬ v = x := fun h => hxv h.symm
      rw [if_neg hxv, if_neg hvx]
      omega

private theorem tinyHeapIncRefSome {h : Heap} {o x : ObjId} {c : HeapObject}
    (hx : h.lookup x = some c) :
    ∃ c' : HeapObject, (h.incRef o).lookup x = some c' ∧ c'.obj = c.obj := by
  refine ⟨if x = o then { c with refcnt := c.refcnt + 1 } else c, ?_, ?_⟩
  · rw [Heap.lookup_incRef_map_some h o x hx]
  · by_cases hxo : x = o <;> simp [hxo]

private theorem tinyDictReplaceLookupObj {s : Invocation} {d k v x : ObjId}
    {es : List (ObjId × ObjId)} {cd c c' : HeapObject}
    (hd : s.heap.lookup d = some cd) (hcd : cd.obj = .dict es)
    (hxd : x ≠ d) (hold : s.heap.lookup x = some c)
    (hnew : (s.dictReplace d k v).heap.lookup x = some c') :
    c'.obj = c.obj := by
  change (s.heap.dictReplace d k v).lookup x = some c' at hnew
  unfold Heap.dictReplace at hnew
  rw [hd] at hnew
  dsimp only at hnew
  rw [hcd] at hnew
  dsimp only at hnew
  cases hp : List.replaceKey es k v with
  | mk es' oldOpt =>
      rw [hp] at hnew
      dsimp only at hnew
      have hmod : (s.heap.modify d
          (fun e => { e with obj := .dict es' })).lookup x = some c := by
        rw [Heap.lookup_modify_of_ne s.heap d _ hxd]
        exact hold
      cases oldOpt with
      | none =>
          change (((s.heap.modify d
            (fun e => { e with obj := .dict es' })).incRef k).incRef v).lookup x =
              some c' at hnew
          obtain ⟨c1, h1, ho1⟩ := tinyHeapIncRefSome (o := k) hmod
          obtain ⟨c2, h2, ho2⟩ := tinyHeapIncRefSome (o := v) h1
          rw [h2] at hnew
          injection hnew with hEq
          rw [← hEq]
          exact ho2.trans ho1
      | some ov =>
          change (((s.heap.modify d
            (fun e => { e with obj := .dict es' })).incRef v).dropEdge ov).lookup x =
              some c' at hnew
          obtain ⟨c1, h1, ho1⟩ := tinyHeapIncRefSome (o := v) hmod
          exact (tinyHeapDropEdgeLookupObj h1 hnew).trans ho1

private theorem tinyDictUpsertLookupObj {s : Invocation} {d k v x : ObjId}
    {es : List (ObjId × ObjId)} {cd c c' : HeapObject}
    (hd : s.heap.lookup d = some cd) (hcd : cd.obj = .dict es)
    (hxd : x ≠ d) (hold : s.heap.lookup x = some c)
    (hnew : (s.dictUpsert d k v).heap.lookup x = some c') :
    c'.obj = c.obj := by
  unfold Invocation.dictUpsert at hnew
  rw [hd] at hnew
  dsimp only at hnew
  rw [hcd] at hnew
  dsimp only at hnew
  cases hf : s.heap.findKeyEqualB es k with
  | none =>
      rw [hf] at hnew
      dsimp only at hnew
      have hins := (dictInsert_lookup (s := s) (d := d) (k := k) (v := v)
        (es := es) (c := cd) hd hcd).2 x hxd
      rw [hins, hold] at hnew
      simp only [Option.map_some, Option.some.injEq] at hnew
      rw [← hnew]
  | some old =>
      rw [hf] at hnew
      dsimp only at hnew
      exact tinyDictReplaceLookupObj (d := d) (k := old) (v := v)
        (x := x) hd hcd hxd hold hnew

private theorem tinyDictUpsertFrame {s : Invocation} {d k v : ObjId}
    {es : List (ObjId × ObjId)} {cd : HeapObject}
    (hd : s.heap.lookup d = some cd) (hcd : cd.obj = .dict es) :
    (s.dictUpsert d k v).owned = s.owned ∧
      (s.dictUpsert d k v).borrowed = s.borrowed ∧
      (s.dictUpsert d k v).err = s.err := by
  unfold Invocation.dictUpsert
  rw [hd]
  dsimp only
  rw [hcd]
  dsimp only
  cases hf : s.heap.findKeyEqualB es k with
  | none =>
      change (s.dictInsert d k v).owned = s.owned ∧
        (s.dictInsert d k v).borrowed = s.borrowed ∧
        (s.dictInsert d k v).err = s.err
      exact ⟨rfl, rfl, rfl⟩
  | some old =>
      change (s.dictReplace d old v).owned = s.owned ∧
        (s.dictReplace d old v).borrowed = s.borrowed ∧
        (s.dictReplace d old v).err = s.err
      exact ⟨rfl, rfl, rfl⟩

private theorem tinyDictInsertFactsOfMultiSafe {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hfindF : s.heap.findKeyEqualB es k = none) :
    ((es ++ [(k, v)]).map Prod.fst).Nodup ∧
      s.heap.keysDistinct (es ++ [(k, v)]) = true := by
  have hmemc : (d, c) ∈ s.heap := Heap.mem_of_lookup hd
  have hknot : k ∉ es.map Prod.fst := List.replaceKey_eq_none_not_mem hfind
  have hkeynd : (es.map Prod.fst).Nodup := by
    have h := List.all_eq_true.mp (Heap.WellFormed.key_nodup hs.1) (d, c) hmemc
    rw [hc] at h
    exact of_decide_eq_true h
  have hnodup : ((es ++ [(k, v)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_singleton]
    refine List.nodup_append.mpr ⟨hkeynd, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun hab => hknot (hab ▸ ha)
  have hkeys : s.heap.keysDistinct es = true := by
    have h := List.all_eq_true.mp (Heap.WellFormed.keys_distinct hs.1) (d, c) hmemc
    rw [hc] at h
    exact h
  have hk0 := Heap.findKeyEqualB_eq_none hfindF
  have hk' : ∀ a, a ∈ es.map Prod.fst → s.heap.keyEqualB a k = false := by
    intro a ha
    obtain ⟨p, hp, hp1⟩ := List.mem_map.mp ha
    rw [← hp1]
    exact hk0 p hp
  exact ⟨hnodup, Heap.keysDistinct_append_singleton hkeys hk'⟩

private theorem tinyDictKeyLive {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es : List (ObjId × ObjId)} {cd : HeapObject}
    (hs : Invocation.MultiSafe S s) (hd : s.heap.lookup d = some cd)
    (hcd : cd.obj = .dict es) (hp : (k, v) ∈ es) :
    s.heap.live k = true := by
  have hmem : (d, cd) ∈ s.heap := Heap.mem_of_lookup hd
  have hchild : k ∈ cd.obj.children := by
    rw [hcd]
    exact List.mem_flatMap.mpr ⟨(k, v), hp, by simp⟩
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (Heap.WellFormed.children_live hs.1) (d, cd) hmem)
    k hchild

private theorem tinyDictInsertLookupStr {s : Invocation} {d k v x : ObjId}
    {es : List (ObjId × ObjId)} {cd cx : HeapObject} {sk : PyStr}
    (hd : s.heap.lookup d = some cd) (hcd : cd.obj = .dict es)
    (hxd : x ≠ d) (hx : s.heap.lookup x = some cx) (hxobj : cx.obj = .str sk) :
    ∃ cy : HeapObject, (s.dictInsert d k v).heap.lookup x = some cy ∧
      ∃ sy : PyStr, cy.obj = .str sy := by
  refine ⟨{ cx with refcnt := cx.refcnt + (if x = k then 1 else 0) +
      (if x = v then 1 else 0) }, ?_, sk, ?_⟩
  · have hins := (dictInsert_lookup (s := s) (d := d) (k := k) (v := v)
      (es := es) (c := cd) hd hcd).2 x hxd
    rw [hins, hx]
    simp
  · exact hxobj

private structure TinyDictInstallState (S : Singletons)
    (full es ps : List (ObjId × ObjId)) (d : ObjId) (s : Invocation) : Prop where
  multiSafe : Invocation.MultiSafe S s
  dictCell : ∃ cd : HeapObject, s.heap.lookup d = some cd ∧ cd.obj = .dict es
  esSubset : ∀ p ∈ es, p.1 ∈ pairIds full ∧ p.2 ∈ pairIds full
  esKeysStr : ∀ p ∈ es, ∃ ck : HeapObject, s.heap.lookup p.1 = some ck ∧
    ∃ sk : PyStr, ck.obj = .str sk
  dOwn : d ∈ s.owned
  dNot : d ∉ pairIds full
  allFacts : ∀ p ∈ full,
    p.1 ≠ d ∧ p.2 ≠ d ∧
    p.1 ∉ s.borrowed ∧ p.2 ∉ s.borrowed ∧
    p.1 ∉ s.errRefs ∧ p.2 ∉ s.errRefs
  remainSubset : ∀ p ∈ ps, p ∈ full
  remainOwned : ∀ x, (pairIds ps).occurs x ≤ s.owned.occurs x
  remainStr : ∀ q ∈ ps, ∃ ck : HeapObject, s.heap.lookup q.1 = some ck ∧
    ∃ sk : PyStr, ck.obj = .str sk

private theorem tinyFindKeyEqualBMemKey {h : Heap} {es : List (ObjId × ObjId)}
    {k old : ObjId} (hf : h.findKeyEqualB es k = some old) :
    ∃ p ∈ es, p.1 = old := by
  induction es with
  | nil => simp [Heap.findKeyEqualB] at hf
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [Heap.findKeyEqualB] at hf
      by_cases hq : h.keyEqualB k' k = true
      · rw [if_pos hq] at hf
        injection hf with hEq
        exact ⟨(k', v'), by simp, hEq⟩
      · rw [if_neg hq] at hf
        obtain ⟨p, hp, hpo⟩ := ih hf
        exact ⟨p, by simp [hp], hpo⟩

private theorem tinyReplaceKeyExistsOfMemKey {es : List (ObjId × ObjId)}
    {old : ObjId} (hmem : old ∈ es.map Prod.fst) (v : ObjId) :
    ∃ es' oldVal, List.replaceKey es old v = (es', some oldVal) := by
  induction es with
  | nil => cases hmem
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with hk | hrest
      · have hk' : k' = old := hk.symm
        refine ⟨(old, v) :: rest, v', ?_⟩
        simp [List.replaceKey, hk']
      · by_cases h : k' = old
        · refine ⟨(old, v) :: rest, v', ?_⟩
          simp [List.replaceKey, h]
        · obtain ⟨es', oldVal, hrec⟩ := ih hrest
          refine ⟨(k', v') :: es', oldVal, ?_⟩
          simp only [List.replaceKey]
          rw [if_neg h, hrec]

private theorem tinyReplaceKeyAppendOfNotMem {es : List (ObjId × ObjId)}
    {k v : ObjId} (hk : k ∉ es.map Prod.fst) :
    List.replaceKey es k v = (es ++ [(k, v)], none) := by
  induction es with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      have hkk' : ¬ k' = k := fun h => hk.1 h.symm
      simp only [List.replaceKey]
      rw [if_neg hkk']
      have hrec := ih hk.2
      rw [hrec]
      rfl

private theorem tinyFindKeyEqualBNoneNotMemFst {h : Heap}
    {es : List (ObjId × ObjId)} {k : ObjId}
    (hkeys : ∀ p ∈ es, ∃ ck : HeapObject, h.lookup p.1 = some ck ∧
      ∃ sk : PyStr, ck.obj = .str sk)
    (hkstr : ∃ ck : HeapObject, h.lookup k = some ck ∧
      ∃ sk : PyStr, ck.obj = .str sk)
    (hfind : h.findKeyEqualB es k = none) :
    k ∉ es.map Prod.fst := by
  intro hmem
  obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hmem
  have hfalse := Heap.findKeyEqualB_eq_none hfind p hp
  rw [hp1] at hfalse
  obtain ⟨ck, hlook, sk, hobj⟩ := hkstr
  have hself : h.keyEqualB k k = true := by
    rw [Heap.keyEqualB_of_lookup_some_some hlook hlook]
    simp [hobj, PyObject.keyEqualB]
  rw [hfalse] at hself
  cases hself

private theorem tinyMemPairIdsIff {pairs : List (ObjId × ObjId)} {x : ObjId} :
    x ∈ pairIds pairs ↔ ∃ p ∈ pairs, x = p.1 ∨ x = p.2 := by
  induction pairs with
  | nil => simp [pairIds]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      constructor
      · intro hx
        rw [pairIds_cons] at hx
        rcases List.mem_cons.mp hx with hxk | hx'
        · exact ⟨(k, v), by simp, Or.inl hxk⟩
        · rcases List.mem_cons.mp hx' with hxv | hxr
          · exact ⟨(k, v), by simp, Or.inr hxv⟩
          · obtain ⟨q, hq, hqx⟩ := ih.mp hxr
            exact ⟨q, List.mem_cons_of_mem _ hq, hqx⟩
      · rintro ⟨q, hq, hqx⟩
        rw [pairIds_cons]
        rcases List.mem_cons.mp hq with rfl | hq'
        · rcases hqx with hqx1 | hqx2
          · exact List.mem_cons.mpr (Or.inl hqx1)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hqx2)))
        · rcases hqx with hqx1 | hqx2
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
              (ih.mpr ⟨q, hq', Or.inl hqx1⟩))))
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
              (ih.mpr ⟨q, hq', Or.inr hqx2⟩))))

private theorem tinyDictInstallStep
    {S : Singletons} {E : Env}
    {full es rest : List (ObjId × ObjId)}
    {d k v : ObjId} {s s1 s2 : Invocation}
    (hL : E.layout.unicode.Assumptions)
    (st : TinyDictInstallState S full es ((k, v) :: rest) d s)
    (hs1eq : s1 = s.dictUpsert d k v)
    (hs2eq : s2 = (s1.releaseOne k).releaseOne v) :
    ∃ es1 cd1,
      Invocation.MultiSafe S s2 ∧
      s2.heap.lookup d = some cd1 ∧ cd1.obj = .dict es1 ∧
      (∀ p ∈ es1, p.1 ∈ pairIds full ∧ p.2 ∈ pairIds full) ∧
      (∀ p ∈ es1, ∃ ck : HeapObject, s2.heap.lookup p.1 = some ck ∧
        ∃ sk : PyStr, ck.obj = .str sk) ∧
      (∀ x, s2.owned.occurs x = s.owned.occurs x -
        (if x = k then 1 else 0) - (if x = v then 1 else 0)) ∧
      s2.borrowed = s.borrowed ∧ s2.err = s.err ∧
      d ∈ s2.owned ∧
      (∀ x, (pairIds rest).occurs x ≤ s2.owned.occurs x) ∧
      (∀ q ∈ rest, ∃ ck : HeapObject, s2.heap.lookup q.1 = some ck ∧
        ∃ sk : PyStr, ck.obj = .str sk) ∧
      ReleaseInlinePair s1 s2 k v ∧
      DictMultiPairSuccess S d k v s s2 := by
  subst s1
  subst s2
  have hs := st.multiSafe
  obtain ⟨cd, hd, hcd⟩ := st.dictCell
  have hkPair : k ∈ pairIds ((k, v) :: rest) :=
    mem_pairIds_fst (p := (k, v)) (by simp)
  have hvPair : v ∈ pairIds ((k, v) :: rest) :=
    mem_pairIds_snd (p := (k, v)) (by simp)
  have hkOwn : k ∈ s.owned := by
    apply tinyOccursPosMem
    have hpos := List.occurs_pos_of_mem hkPair
    have hle := st.remainOwned k
    omega
  have hvOwn : v ∈ s.owned := by
    apply tinyOccursPosMem
    have hpos := List.occurs_pos_of_mem hvPair
    have hle := st.remainOwned v
    omega
  have hPairMem : (k, v) ∈ full := st.remainSubset (k, v) (by simp)
  obtain ⟨hkNeD, hvNeD, hkNotBor, hvNotBor, hkNotErr, hvNotErr⟩ :=
    st.allFacts (k, v) hPairMem
  have hkstr := st.remainStr (k, v) (by simp)
  have hkLive : s.heap.live k = true := tinyOwnedLive hs hkOwn
  have hvLive : s.heap.live v = true := tinyOwnedLive hs hvOwn
  let hvHash : Int := hashScalar (((s.heap.lookup k).map
    (fun c => c.obj.hashModelB)).getD 0)
  have hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v), .num hvHash] := by
    unfold dictSetItemKnownHash
    dsimp only
    refine ⟨es, ⟨cd, hd, hcd⟩, hkLive, hvLive, rfl⟩
  have hpostOk : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num hvHash]
      (.int 0) [] (s.dictUpsert d k v) := by
    unfold dictSetItemKnownHash
    dsimp only
    refine ⟨rfl, ?_⟩
    unfold DictSetPost
    rfl
  have hs1Bundle : ∃ es1 cd1,
      Invocation.MultiSafe S (s.dictUpsert d k v) ∧
      (s.dictUpsert d k v).heap.lookup d = some cd1 ∧
      cd1.obj = .dict es1 ∧
      (∀ p ∈ es1, p.1 ∈ pairIds full ∧ p.2 ∈ pairIds full) ∧
      (∀ p ∈ es1, ∃ ck : HeapObject,
        (s.dictUpsert d k v).heap.lookup p.1 = some ck ∧
        ∃ sk : PyStr, ck.obj = .str sk) := by
    cases hfind : s.heap.findKeyEqualB es k with
    | none =>
        have hkNotFst := tinyFindKeyEqualBNoneNotMemFst (h := s.heap)
          (es := es) (k := k) st.esKeysStr hkstr hfind
        have hrep := tinyReplaceKeyAppendOfNotMem (v := v) hkNotFst
        have hfacts := tinyDictInsertFactsOfMultiSafe hs hd hcd hrep hfind
        have hmsIns := dictInsert_multiSafe hs hd hcd hkLive hvLive
          hfacts.1 hfacts.2
        have hUpsEq : s.dictUpsert d k v = s.dictInsert d k v := by
          unfold Invocation.dictUpsert
          rw [hd]
          dsimp only
          rw [hcd]
          dsimp only
          rw [hfind]
        rw [hUpsEq]
        refine ⟨es ++ [(k, v)],
          { obj := .dict (es ++ [(k, v)]),
            refcnt := cd.refcnt + (if d = k then 1 else 0) +
              (if d = v then 1 else 0),
            immortal := cd.immortal }, hmsIns, ?_, rfl, ?_, ?_⟩
        · exact (dictInsert_lookup (s := s) (d := d) (k := k) (v := v)
            (es := es) (c := cd) hd hcd).1
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hpOld | hpNew
          · exact st.esSubset p hpOld
          · rw [List.mem_singleton] at hpNew
            subst p
            exact ⟨mem_pairIds_fst hPairMem, mem_pairIds_snd hPairMem⟩
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hpOld | hpNew
          · have hsubset := st.esSubset p hpOld
            have hxNotD : p.1 ≠ d := fun h => st.dNot (h ▸ hsubset.1)
            obtain ⟨ck, hlook, sk, hobj⟩ := st.esKeysStr p hpOld
            exact tinyDictInsertLookupStr hd hcd hxNotD hlook hobj
          · rw [List.mem_singleton] at hpNew
            subst p
            obtain ⟨ck, hlook, sk, hobj⟩ := hkstr
            exact tinyDictInsertLookupStr hd hcd hkNeD hlook hobj
    | some old =>
        obtain ⟨p, hp, hpold⟩ := tinyFindKeyEqualBMemKey (h := s.heap) hfind
        have holdMem : old ∈ es.map Prod.fst := by
          rw [← hpold]
          exact List.mem_map_of_mem (f := Prod.fst) hp
        obtain ⟨es', oldVal, hrep⟩ := tinyReplaceKeyExistsOfMemKey holdMem v
        obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hrep
        have holdEntry : (old, oldVal) ∈ es := by
          rw [hes]
          exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
        have holdValInFull : oldVal ∈ pairIds full :=
          (st.esSubset (old, oldVal) holdEntry).2
        have holdValNeD : oldVal ≠ d := fun h => st.dNot (h ▸ holdValInFull)
        have holdValNotBor : oldVal ∉ s.borrowed := by
          obtain ⟨q, hq, hqeq⟩ := tinyMemPairIdsIff.mp holdValInFull
          have hf := st.allFacts q hq
          rcases hqeq with rfl | rfl
          · exact hf.2.2.1
          · exact hf.2.2.2.1
        have holdValNotErr : oldVal ∉ s.errRefs := by
          obtain ⟨q, hq, hqeq⟩ := tinyMemPairIdsIff.mp holdValInFull
          have hf := st.allFacts q hq
          rcases hqeq with rfl | rfl
          · exact hf.2.2.2.2.1
          · exact hf.2.2.2.2.2
        have hmsUp := knownHashSetItem_replace_multiSafe (S := S) (E := E)
          (s := s) (t := s.dictUpsert d k v) (d := d) (k := k) (val := v)
          (h := hvHash) (es := es) (es' := es') (c := cd) (old := old)
          (oldVal := oldVal) hs hd hcd hfind hrep holdValNeD holdValNotBor
          holdValNotErr hpre hpostOk
        have hUpsEq : s.dictUpsert d k v = s.dictReplace d old v := by
          unfold Invocation.dictUpsert
          rw [hd]
          dsimp only
          rw [hcd]
          dsimp only
          rw [hfind]
        obtain ⟨cd1, hlook1Rep, hcd1⟩ :=
          Heap.dictReplace_lookup (s := s) (d := d) (k := old) (v := v)
            (es := es) (es' := es') (old := oldVal) (c := cd)
            hd hcd hrep holdValNeD
        have hlook1Up : (s.dictUpsert d k v).heap.lookup d = some cd1 := by
          rw [hUpsEq]
          exact hlook1Rep
        have hesSubset' : ∀ p ∈ es',
            p.1 ∈ pairIds full ∧ p.2 ∈ pairIds full := by
          intro p hp
          rw [hes'] at hp
          rcases List.mem_append.mp hp with hpreMem | hcons
          · exact st.esSubset p (by
              rw [hes]
              exact List.mem_append.mpr (Or.inl hpreMem))
          · rcases List.mem_cons.mp hcons with rfl | hpostMem
            · exact ⟨(st.esSubset (old, oldVal) holdEntry).1,
                mem_pairIds_snd (p := (k, v)) hPairMem⟩
            · exact st.esSubset p (by
                rw [hes]
                exact List.mem_append.mpr (Or.inr
                  (List.mem_cons_of_mem _ hpostMem)))
        have hkeysStrUp : ∀ p ∈ es', ∃ ck : HeapObject,
            (s.dictUpsert d k v).heap.lookup p.1 = some ck ∧
            ∃ sk : PyStr, ck.obj = .str sk := by
          intro p hp
          have hkeyMem : p.1 ∈ es.map Prod.fst := by
            rw [hes'] at hp
            rcases List.mem_append.mp hp with hpreMem | hcons
            · exact List.mem_map.mpr ⟨p, by
                rw [hes]
                exact List.mem_append.mpr (Or.inl hpreMem), rfl⟩
            · rcases List.mem_cons.mp hcons with rfl | hpostMem
              · exact List.mem_map.mpr ⟨(old, oldVal), holdEntry, rfl⟩
              · exact List.mem_map.mpr ⟨p, by
                  rw [hes]
                  exact List.mem_append.mpr (Or.inr
                    (List.mem_cons_of_mem _ hpostMem)), rfl⟩
          obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hkeyMem
          obtain ⟨ck0, hlook0, sk0, hobj0⟩ := st.esKeysStr q hq
          have holdLook : s.heap.lookup p.1 = some ck0 := by
            rw [← hqp]
            exact hlook0
          have hsubP := hesSubset' p hp
          have hxNotD : p.1 ≠ d := fun h => st.dNot (h ▸ hsubP.1)
          have hlive1 := tinyDictKeyLive hmsUp hlook1Up hcd1 hp
          obtain ⟨c1, hc1⟩ := tinyLiveLookup hlive1
          have hc1obj : c1.obj = ck0.obj :=
            tinyDictUpsertLookupObj (s := s) (d := d) (k := k) (v := v)
              (es := es) (cd := cd) (c := ck0) hd hcd hxNotD holdLook hc1
          exact ⟨c1, hc1, sk0, by rw [hc1obj]; exact hobj0⟩
        exact ⟨es', cd1, hmsUp, hlook1Up, hcd1, hesSubset', hkeysStrUp⟩
  obtain ⟨es1, cd1, hs1_ms, hlook1, hcd1, hsub1, hkeysStr1⟩ := hs1Bundle
  let s1v : Invocation := s.dictUpsert d k v
  let s2v : Invocation := (s1v.releaseOne k).releaseOne v
  have hs1Owned : s1v.owned = s.owned := (tinyDictUpsertFrame hd hcd).1
  have hs1Borrowed : s1v.borrowed = s.borrowed := (tinyDictUpsertFrame hd hcd).2.1
  have hs1Err : s1v.err = s.err := (tinyDictUpsertFrame hd hcd).2.2
  have hkOwn1 : k ∈ s1v.owned := by rw [hs1Owned]; exact hkOwn
  have hvOwn1 : v ∈ s1v.owned := by rw [hs1Owned]; exact hvOwn
  have hkErr1 : k ∉ s1v.errRefs := by
    unfold Invocation.errRefs
    rw [hs1Err]
    unfold Invocation.errRefs at hkNotErr
    exact hkNotErr
  have hvErr1 : v ∉ s1v.errRefs := by
    unfold Invocation.errRefs
    rw [hs1Err]
    unfold Invocation.errRefs at hvNotErr
    exact hvNotErr
  have hRel1 : Invocation.MultiSafe S (s1v.releaseOne k) :=
    Invocation.releaseOne_multiSafe (S := S) hs1_ms hkOwn1 hkErr1
  have hvRemS : v ∈ s.owned.removeFirstOwned k := by
    by_cases hvk : v = k
    · rw [hvk]
      apply tinyOccursPosMem
      rw [List.occurs_removeFirstOwned hkOwn]
      have hge2 : 2 ≤ s.owned.occurs k := by
        have hle := st.remainOwned k
        rw [tinyPairIdsOccursCons] at hle
        have hif1 : (if k = k then (1 : Nat) else 0) = 1 := if_pos rfl
        have hif2 : (if k = v then (1 : Nat) else 0) = 1 := if_pos hvk.symm
        rw [hif1, hif2] at hle
        omega
      omega
    · exact tinyMemRemoveFirstOwnedOfNe hvOwn hvk
  have hvRem1 : v ∈ (s1v.releaseOne k).owned := by
    show v ∈ s1v.owned.removeFirstOwned k
    rw [hs1Owned]
    exact hvRemS
  have hvErrRem : v ∉ (s1v.releaseOne k).errRefs := by
    have herrEq' : (s1v.releaseOne k).err = s.err := by
      show s1v.err = s.err
      exact hs1Err
    unfold Invocation.errRefs
    rw [herrEq']
    unfold Invocation.errRefs at hvNotErr
    exact hvNotErr
  have hRel2 : Invocation.MultiSafe S ((s1v.releaseOne k).releaseOne v) :=
    Invocation.releaseOne_multiSafe (S := S) hRel1 hvRem1 hvErrRem
  have hs2_ms : Invocation.MultiSafe S s2v := hRel2
  have hs2_owned_eq : s2v.owned = (s.owned.removeFirstOwned k).removeFirstOwned v := by
    show (s1v.owned.removeFirstOwned k).removeFirstOwned v =
      (s.owned.removeFirstOwned k).removeFirstOwned v
    rw [hs1Owned]
  have hs2_occ : ∀ x, s2v.owned.occurs x = s.owned.occurs x -
      (if x = k then 1 else 0) - (if x = v then 1 else 0) := by
    intro x
    rw [hs2_owned_eq]
    exact tinyOccursRemoveTwo hkOwn hvRemS (x := x)
  have hs2Borrowed : s2v.borrowed = s.borrowed := by
    show s1v.borrowed = s.borrowed
    exact hs1Borrowed
  have hs2Err : s2v.err = s.err := by
    show s1v.err = s.err
    exact hs1Err
  have hlook2 : s2v.heap.lookup d = some cd1 := by
    show ((s1v.heap.dropEdge k).dropEdge v).lookup d = some cd1
    rw [Heap.lookup_dropEdge_of_ne (h := s1v.heap.dropEdge k) (o := v) (x := d)
      (fun h => hvNeD h.symm)]
    rw [Heap.lookup_dropEdge_of_ne (h := s1v.heap) (o := k) (x := d)
      (fun h => hkNeD h.symm)]
    exact hlook1
  have hdOwn2 : d ∈ s2v.owned := by
    rw [hs2_owned_eq]
    apply tinyMemRemoveFirstOwnedOfNe
    · apply tinyMemRemoveFirstOwnedOfNe
      · exact st.dOwn
      · exact fun h => hkNeD h.symm
    · exact fun h => hvNeD h.symm
  have hkeysStr2 : ∀ p ∈ es1, ∃ ck : HeapObject,
      s2v.heap.lookup p.1 = some ck ∧ ∃ sk : PyStr, ck.obj = .str sk := by
    intro p hp
    obtain ⟨ck1, hlook1p, sk, hobj1⟩ := hkeysStr1 p hp
    have hsubP := hsub1 p hp
    have hxNotD : p.1 ≠ d := fun h => st.dNot (h ▸ hsubP.1)
    have hlive2 := tinyDictKeyLive hs2_ms hlook2 hcd1 hp
    obtain ⟨ck2, hlook2p⟩ := tinyLiveLookup hlive2
    have hlook2p' : ((s1v.heap.dropEdge k).dropEdge v).lookup p.1 = some ck2 :=
      hlook2p
    have hshape := tinyHeapDropEdgeTwiceLookupObj (h := s1v.heap)
      (o₁ := k) (o₂ := v) (x := p.1) (c := ck1) (c' := ck2)
      hlook1p hlook2p'
    exact ⟨ck2, hlook2p, sk, by rw [hshape]; exact hobj1⟩
  have htailOwned : ∀ x, (pairIds rest).occurs x ≤ s2v.owned.occurs x := by
    intro x
    have hle := st.remainOwned x
    rw [tinyPairIdsOccursCons] at hle
    rw [hs2_occ x]
    omega
  have htailStr : ∀ q ∈ rest, ∃ ck : HeapObject,
      s2v.heap.lookup q.1 = some ck ∧ ∃ sk : PyStr, ck.obj = .str sk := by
    intro q hq
    have hqMem : q ∈ (k, v) :: rest := List.mem_cons_of_mem _ hq
    obtain ⟨ck0, holdLook, sk, hobj0⟩ := st.remainStr q hqMem
    have hqFull : q ∈ full := st.remainSubset q hqMem
    have hqFacts := st.allFacts q hqFull
    have hxNotD : q.1 ≠ d := hqFacts.1
    have hqOwn : q.1 ∈ s.owned := by
      apply tinyOccursPosMem
      have hqPair : q.1 ∈ pairIds ((k, v) :: rest) := by
        rw [pairIds_cons]
        exact List.mem_cons.mpr (Or.inr
          (List.mem_cons.mpr (Or.inr (mem_pairIds_fst hq))))
      have hpos := List.occurs_pos_of_mem hqPair
      have hle := st.remainOwned q.1
      omega
    have hqOwn1 : q.1 ∈ s1v.owned := by rw [hs1Owned]; exact hqOwn
    have hqLive1 := tinyOwnedLive hs1_ms hqOwn1
    obtain ⟨c1, hlook1q⟩ := tinyLiveLookup hqLive1
    have hc1obj : c1.obj = ck0.obj :=
      tinyDictUpsertLookupObj (s := s) (d := d) (k := k) (v := v)
        (es := es) (cd := cd) (c := ck0) hd hcd hxNotD holdLook hlook1q
    have hqOwn2 : q.1 ∈ s2v.owned := by
      apply tinyOccursPosMem
      have hpos := List.occurs_pos_of_mem (mem_pairIds_fst hq)
      have hle := htailOwned q.1
      omega
    have hqLive2 := tinyOwnedLive hs2_ms hqOwn2
    obtain ⟨c2, hlook2q⟩ := tinyLiveLookup hqLive2
    have hlook2q' : ((s1v.heap.dropEdge k).dropEdge v).lookup q.1 = some c2 :=
      hlook2q
    have hshape := tinyHeapDropEdgeTwiceLookupObj (h := s1v.heap)
      (o₁ := k) (o₂ := v) (x := q.1) (c := c1) (c' := c2)
      hlook1q hlook2q'
    exact ⟨c2, hlook2q, sk, by rw [hshape, hc1obj]; exact hobj0⟩
  have hrel : ReleaseInlinePair s1v s2v k v := by
    refine
      { k_mem := hkOwn1
        v_mem := hvOwn1
        k_err := hkErr1
        v_err := hvErr1
        k_then_v := rfl
        frame := ?_ }
    intro x
    rw [hs2_occ x, hs1Owned]
  have hp : DictMultiPairSuccess S d k v s s2v := by
    refine
      { multiSafe := hs2_ms
        d_kept := fun _ => hdOwn2
        occ_eq := hs2_occ
        borrowed_eq := hs2Borrowed
        err_eq := hs2Err }
  exact ⟨es1, cd1, hs2_ms, hlook2, hcd1, hsub1, hkeysStr2, hs2_occ,
    hs2Borrowed, hs2Err, hdOwn2, htailOwned, htailStr, hrel, hp⟩

private theorem tinyDictInstallTrace
    {S : Singletons} {E : Env} {full es ps : List (ObjId × ObjId)}
    {d : ObjId} {s : Invocation}
    (hL : E.layout.unicode.Assumptions)
    (st : TinyDictInstallState S full es ps d s) :
    let sf := tinyDictInstall s d ps
    ∃ es' cd,
      DictLoopTrace E S d s ps sf (clearedPairsSlots ps) ∧
      Invocation.MultiSafe S sf ∧
      sf.heap.lookup d = some cd ∧ cd.obj = .dict es' ∧
      (∀ p ∈ es', p.1 ∈ pairIds full ∧ p.2 ∈ pairIds full) ∧
      (∀ p ∈ es', ∃ ck : HeapObject, sf.heap.lookup p.1 = some ck ∧
        ∃ sk : PyStr, ck.obj = .str sk) ∧
      (∀ x, sf.owned.occurs x = s.owned.occurs x - (pairIds ps).occurs x) ∧
      sf.borrowed = s.borrowed ∧ sf.err = s.err ∧
      d ∈ sf.owned := by
  induction ps generalizing es s with
  | nil =>
      obtain ⟨cd, hd, hcd⟩ := st.dictCell
      simp only [tinyDictInstall]
      refine ⟨es, cd, DictLoopTrace.nil s, st.multiSafe, hd, hcd,
        st.esSubset, st.esKeysStr, ?_, by simp, by simp, st.dOwn⟩
      intro x
      rw [pairIds]
      simp [List.occurs]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      dsimp only
      let s1 : Invocation := s.dictUpsert d k v
      let s2 : Invocation := (s1.releaseOne k).releaseOne v
      have hPairMem : (k, v) ∈ full := st.remainSubset (k, v) (by simp)
      have hkPair : k ∈ pairIds ((k, v) :: rest) :=
        mem_pairIds_fst (p := (k, v)) (by simp)
      have hvPair : v ∈ pairIds ((k, v) :: rest) :=
        mem_pairIds_snd (p := (k, v)) (by simp)
      have hkOwn : k ∈ s.owned := by
        apply tinyOccursPosMem
        have hpos := List.occurs_pos_of_mem hkPair
        have hle := st.remainOwned k
        omega
      have hvOwn : v ∈ s.owned := by
        apply tinyOccursPosMem
        have hpos := List.occurs_pos_of_mem hvPair
        have hle := st.remainOwned v
        omega
      have hkstr := st.remainStr (k, v) (by simp)
      have hkLive : s.heap.live k = true := tinyOwnedLive st.multiSafe hkOwn
      have hvLive : s.heap.live v = true := tinyOwnedLive st.multiSafe hvOwn
      let hvHash : Int := hashScalar (((s.heap.lookup k).map
        (fun c => c.obj.hashModelB)).getD 0)
      have hcache : PyAsciiHashCacheLayout E.layout.unicode s k (-1) := by
        obtain ⟨ck, hlook, sk, hobj⟩ := hkstr
        exact ⟨hL, ck, hlook, sk, hobj, Or.inl rfl⟩
      have hhash : ((-1 : Int) ≠ -1 ∧ hvHash = (-1 : Int)) ∨
          ((-1 : Int) = -1 ∧ ∃ rH outH,
            (objectHash E).postOk s [.obj (some k)] rH outH s ∧
            rH = .int hvHash) := by
        refine Or.inr ⟨rfl, .int hvHash, [], ?_, rfl⟩
        unfold objectHash
        dsimp only
        exact ⟨rfl, rfl⟩
      have hpre : (dictSetItemKnownHash E).pre s
          [.obj (some d), .obj (some k), .obj (some v), .num hvHash] := by
        obtain ⟨cd, hd, hcd⟩ := st.dictCell
        unfold dictSetItemKnownHash
        dsimp only
        refine ⟨es, ⟨cd, hd, hcd⟩, hkLive, hvLive, rfl⟩
      have hset : ∃ rK outK, (dictSetItemKnownHash E).postOk s
          [.obj (some d), .obj (some k), .obj (some v), .num hvHash]
          rK outK s1 := by
        refine ⟨.int 0, [], ?_⟩
        unfold dictSetItemKnownHash
        dsimp only
        refine ⟨rfl, ?_⟩
        unfold DictSetPost
        rfl
      have hstep := tinyDictInstallStep (S := S) (E := E)
        (full := full) (es := es) (rest := rest) (d := d) (k := k)
        (v := v) (s := s) (s1 := s1) (s2 := s2) hL st rfl rfl
      obtain ⟨es1, cd1, hs2_ms, hlook2, hcd1, hsub1, hkeys1, hocc2,
        hbor2, herr2, hdOwn2, htailOwned, htailStr, hrel, hp⟩ := hstep
      have hErrRefsEq : s2.errRefs = s.errRefs := by
        unfold Invocation.errRefs
        rw [herr2]
      have hAllFacts2 : ∀ p ∈ full,
          p.1 ≠ d ∧ p.2 ≠ d ∧
          p.1 ∉ s2.borrowed ∧ p.2 ∉ s2.borrowed ∧
          p.1 ∉ s2.errRefs ∧ p.2 ∉ s2.errRefs := by
        intro p hp
        have hf := st.allFacts p hp
        refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, ?_⟩
        · rw [hbor2]; exact hf.2.2.1
        · rw [hbor2]; exact hf.2.2.2.1
        · rw [hErrRefsEq]; exact hf.2.2.2.2.1
        · rw [hErrRefsEq]; exact hf.2.2.2.2.2
      have hstTail : TinyDictInstallState S full es1 rest d s2 :=
        { multiSafe := hs2_ms
          dictCell := ⟨cd1, hlook2, hcd1⟩
          esSubset := hsub1
          esKeysStr := hkeys1
          dOwn := hdOwn2
          dNot := st.dNot
          allFacts := hAllFacts2
          remainSubset := fun p hp =>
            st.remainSubset p (List.mem_cons.mpr (Or.inr hp))
          remainOwned := htailOwned
          remainStr := htailStr }
      have hrec := ih hstTail
      dsimp only at hrec
      obtain ⟨esf, cdf, htrace, hsf_ms, hsf_look, hsf_cd, hsf_sub,
        hsf_keys, hsf_occ, hsf_bor, hsf_err, hsf_dOwn⟩ := hrec
      have hsfOccAll : ∀ x,
          (tinyDictInstall s2 d rest).owned.occurs x =
            s.owned.occurs x - (pairIds ((k, v) :: rest)).occurs x := by
        intro x
        have hrecOcc := hsf_occ x
        have h2occ := hocc2 x
        have hle := st.remainOwned x
        rw [tinyPairIdsOccursCons k v x rest] at hle
        rw [hrecOcc, h2occ, tinyPairIdsOccursCons k v x rest]
        omega
      have hsfBorrow : (tinyDictInstall s2 d rest).borrowed = s.borrowed :=
        hsf_bor.trans hbor2
      have hsfErr : (tinyDictInstall s2 d rest).err = s.err :=
        hsf_err.trans herr2
      have htraceAll : DictLoopTrace E S d s ((k, v) :: rest)
          (tinyDictInstall s d ((k, v) :: rest))
          (clearedPairsSlots ((k, v) :: rest)) := by
        have hcl : clearedPairsSlots ((k, v) :: rest) =
            none :: none :: clearedPairsSlots rest := by
          simp [clearedPairsSlots]
        rw [hcl]
        change DictLoopTrace E S d s ((k, v) :: rest)
          (tinyDictInstall s2 d rest) (none :: none :: clearedPairsSlots rest)
        exact DictLoopTrace.success s s1 s2 (tinyDictInstall s2 d rest)
          k v (-1) hvHash rest (clearedPairsSlots rest)
          hcache hhash hpre hset hrel hp htrace
      refine ⟨esf, cdf, htraceAll, hsf_ms, hsf_look, hsf_cd,
        hsf_sub, hsf_keys, hsfOccAll, hsfBorrow, hsfErr, hsf_dOwn⟩

theorem shippedTinyConstructorOps_spec {S : Singletons} {E : Env}
    (h : tinyConstructorEnv E) :
    TinyConstructorOps.Spec S E (shippedTinyConstructorOps S E) := by
  refine
    { env := h
      newList_ok := ?_
      newList_err := ?_
      newDict_ok := ?_
      newDict_err := ?_
      newAscii_ok := ?_
      newAscii_err := ?_
      newUnicodeKnown_ok := ?_
      newUnicodeKnown_err := ?_
      newUnicodeFromCodes_ok := ?_
      newUnicodeFromCodes_err := ?_
      newSigned_ok := ?_
      newSigned_err := ?_
      newUnsigned_ok := ?_
      newUnsigned_err := ?_
      newFloat_ok := ?_
      newFloat_err := ?_
      newNone_eq := ?_
      newTrue_eq := ?_
      newFalse_eq := ?_
      retainCached_eq := ?_
      release_eq := ?_
      clearError_eq := ?_ }
  · intro m0 ks ks' slots k hinv hslots heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewList] at heq'
    try dsimp only at heq'
    injection heq' with hk hks
    injection hk with hkFresh
    have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
    subst hkFresh'
    subst hks
    let inv := ks.st.inv
    let d : ObjId := freshObjId inv
    let inv0 := inv.alloc d (.list [])
    let inv' := listInstall inv0 d slots
    let ks1 : TinyKeyClientState :=
      { ks with st := { ks.st with inv := inv', items := [] } }
    change TinyListCallPost S m0 ks ks1 slots d ∧
      newListFromRefsDenotes E inv slots (.newRef d) inv'
    have hkObj : d ∉ inv.heap.objects :=
      tinyFreshObjId_notMemObjects (s := inv)
    have hkOwn : d ∉ inv.owned :=
      tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
    have hkBor : d ∉ inv.borrowed :=
      tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
    have hslotBound : ∀ x, (listSlotChildren slots).occurs x ≤ inv.owned.occurs x := by
      intro x
      have hx := hinv.tiny.slotBound x
      rw [← hslots] at hx
      simpa [listSlotChildren, slotIds] using hx
    have hkNotChild : d ∉ listSlotChildren slots := by
      intro hm
      have hpos := List.occurs_pos_of_mem hm
      have hle := hslotBound d
      have hownpos : 0 < inv.owned.occurs d := by omega
      exact hkOwn (tinyOccursPosMem hownpos)
    have hden : newListFromRefsDenotes E inv slots (.newRef d) inv' := by
      unfold newListFromRefsDenotes
      right
      refine ⟨[], d, inv0, ?_, ?_, hkNotChild, rfl, rfl⟩
      · unfold listNew
        exact ⟨⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩, rfl⟩
      · refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl, rfl, hkOwn⟩
        exact tinyAlloc_lookup_self inv hkObj
    have hcontract := newListFromRefs_contract (S := S) (E := E)
      (s := inv) (t := inv') (slots := slots) (r := .newRef d)
      h.1 hinv.tiny.multiSafe hslotBound hden
    have hmsInv' := hcontract.1
    rcases hcontract.2 with ⟨out, e, hbad⟩ | ⟨out, l, c, hr, hlook, hcobj, hlmem, hocc, hlay⟩
    · unfold listNew at hbad
      obtain ⟨hrnull, -, -, -⟩ := hbad
      cases hrnull
    ·
      have hld : l = d := by injection hr with hh; exact hh.symm
      subst hld
      have hocc' : ∀ x, inv'.owned.occurs x =
          inv.owned.occurs x - (slotIds slots).occurs x +
            (if x = d then 1 else 0) := by
        intro x
        have hx := hocc x
        simpa [listSlotChildren, slotIds] using hx
      have hkey' : TinyKeyInvariant S m0 ks1 := by
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hmsInv', hinv.tiny.memWF, hinv.tiny.docCells,
            hinv.tiny.docReadable, hinv.tiny.bytesAgree, hinv.tiny.posLe,
            ?_, hinv.tiny.codesCap, ?_, ?_⟩
          · show ([] : List (Option ObjId)).length ≤ tinyItemCapacity
            simp [tinyItemCapacity]
          · intro x
            have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
            rw [hz]
            exact Nat.zero_le _
          · intro o ho
            change o ∈ ([] : List ObjId) at ho
            cases ho
        · refine ⟨hinv.cache.single_len, hinv.cache.table_len,
            hinv.cache.slot_len, hinv.cache.bytes_len, hinv.cache.hash_bound,
            hinv.cache.misses_bound, hinv.cache.miss_disable,
            hinv.cache.torn_down_disabled, ?_, ?_, ?_, hmsInv'⟩
          · intro x
            rw [hocc' x]
            change ks.kc.ids.occurs x ≤
              inv.owned.occurs x - (slotIds slots).occurs x +
                (if x = d then 1 else 0)
            have hineq : (slotIds slots).occurs x + ks.kc.ids.occurs x ≤
                inv.owned.occurs x := by
              have hx := hinv.combined x
              rw [← hslots] at hx
              simpa [slotIds] using hx
            omega
          · intro o ho
            have herrEq : inv'.errRefs = inv.errRefs := by
              unfold Invocation.errRefs
              rfl
            rw [herrEq]
            exact hinv.cache.err_disjoint o ho
          · intro o ho
            have hliveO := hinv.cache.live o ho
            have hne : o ≠ d := by
              intro hh
              subst hh
              obtain ⟨c, hc⟩ := tinyLiveLookup hliveO
              exact hkObj (List.mem_map_of_mem (f := fun p => p.1)
                (Heap.mem_of_lookup hc))
            have hliveAlloc : inv0.heap.live o = inv.heap.live o :=
              Invocation.alloc_live_of_ne (s := inv) (o := d) (x := o)
                (obj := .list []) (fun hh => hne hh)
            have hliveInst : inv'.heap.live o = inv0.heap.live o := by
              change (inv0.heap.modify d
                (fun c => { c with obj := .list (listSlotChildren slots) })).live o =
                inv0.heap.live o
              exact Heap.live_modify inv0.heap d _ o
            rw [hliveInst, hliveAlloc]
            exact hliveO
        · intro x
          have hineq : (slotIds slots).occurs x + ks.kc.ids.occurs x ≤
              inv.owned.occurs x := by
            have hx := hinv.combined x
            rw [← hslots] at hx
            simpa [slotIds] using hx
          rw [hocc' x]
          have hz : (slotIds ks1.st.items).occurs x = 0 := rfl
          have hcid : ks1.kc.ids.occurs x = ks.kc.ids.occurs x := rfl
          rw [hz, hcid, Nat.zero_add]
          omega
      have hframe : TinyKeyFrame S m0 ks ks1 :=
        ⟨hkey', rfl, rfl, rfl, rfl, rfl⟩
      have hlistPost : TinyListCallPost S m0 ks ks1 slots d := by
        refine ⟨hframe, rfl, ?_⟩
        exact ⟨hmsInv', hocc'⟩
      exact ⟨hlistPost, hden⟩
  · intro m0 ks ks' slots f hinv hslots heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewList] at heq'
    try dsimp only at heq'
    injection heq' with hk _
    cases hk
  · intro m0 ks ks' slots k hinv hslots heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewDict] at heq'
    try dsimp only at heq'
    by_cases hb : (decide ((tinyDictPairSplit slots).1.length = slots.length / 2) &&
        tinyDictPairKeysStrB ks.st.inv (tinyDictPairSplit slots).1) = true
    · rw [if_pos hb] at heq'
      try dsimp only at heq'
      injection heq' with hk hks
      injection hk with hkFresh
      have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
      subst hkFresh'
      subst hks
      have hcond := hb
      rw [Bool.and_eq_true_iff] at hcond
      obtain ⟨hpairLenDec, hkeysBdec⟩ := hcond
      have hpairLen : (tinyDictPairSplit slots).1.length = slots.length / 2 :=
        of_decide_eq_true hpairLenDec
      let inv := ks.st.inv
      let d : ObjId := freshObjId inv
      have hsplitSpec := tinyDictPairSplit_spec slots
      try dsimp only at hsplitSpec
      obtain ⟨hsplitLive, hsplitLenEq⟩ := hsplitSpec
      let pairs := (tinyDictPairSplit slots).1
      let tail := (tinyDictPairSplit slots).2
      let sp : DictSlotSplit slots :=
        { pairs := pairs,
          tail := tail,
          split := hsplitLive,
          tailLen := by
            have hmod := Nat.mod_lt slots.length (by decide : 0 < 2)
            have hdivmod := Nat.div_add_mod slots.length 2
            rw [← hpairLen] at hdivmod
            change (tinyDictPairSplit slots).2.length ≤ 1
            omega }
      let outSlots := clearedSlots pairs tail
      let inv0 := inv.alloc d (.dict [])
      let inv' := tinyDictInstall inv0 d pairs
      let ks1 : TinyKeyClientState :=
        { ks with st := { ks.st with inv := inv', items := outSlots } }
      change ∃ outSlots : List (Option ObjId),
        TinyDictCallPost S m0 ks ks1 slots outSlots d ∧
        TinyDictFromRefsDenotes S E inv slots (.newRef d) inv' outSlots
      have hkeysPair : TinyDictPairKeys inv pairs := by
        simpa [inv, pairs, sp] using
          tinyDictPairKeysStrB_spec (inv := ks.st.inv) hkeysBdec
      have hkObj : d ∉ inv.heap.objects :=
        tinyFreshObjId_notMemObjects (s := inv)
      have hkOwn : d ∉ inv.owned :=
        tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
      have hkBor : d ∉ inv.borrowed :=
        tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
      have hslotIdsEq : slotIds slots = pairIds pairs ++ slotIds tail := by
        change slotIds slots =
          pairIds (tinyDictPairSplit slots).1 ++ slotIds (tinyDictPairSplit slots).2
        calc
          slotIds slots =
              slotIds (livePairSlots (tinyDictPairSplit slots).1 ++
                (tinyDictPairSplit slots).2) := congrArg slotIds hsplitLive
          _ = slotIds (livePairSlots (tinyDictPairSplit slots).1) ++
                slotIds (tinyDictPairSplit slots).2 := slotIds_append _ _
          _ = pairIds (tinyDictPairSplit slots).1 ++
                slotIds (tinyDictPairSplit slots).2 := by
            rw [tinySlotIds_livePairSlots]
      have hOutSlotIds : slotIds outSlots = slotIds tail := by
        change slotIds (clearedSlots pairs tail) = slotIds tail
        exact tinySlotIds_clearedSlots pairs tail
      have hPTK : ∀ x, (pairIds pairs).occurs x +
          (slotIds tail).occurs x + ks.kc.ids.occurs x ≤ inv.owned.occurs x := by
        intro x
        have hx := hinv.combined x
        rw [← hslots, hslotIdsEq, tinyOccursAppend] at hx
        change (pairIds pairs).occurs x + (slotIds tail).occurs x +
          ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x
        exact hx
      have hdOccSlot0 : (slotIds slots).occurs d = 0 := by
        have hx := hPTK d
        have hzero : inv.owned.occurs d = 0 :=
          List.occurs_eq_zero_of_not_mem hkOwn
        have hz : (slotIds slots).occurs d =
            (pairIds pairs).occurs d + (slotIds tail).occurs d := by
          rw [hslotIdsEq, tinyOccursAppend]
        omega
      have hTailOccDZero : (slotIds tail).occurs d = 0 := by
        have hz : (slotIds slots).occurs d =
            (pairIds pairs).occurs d + (slotIds tail).occurs d := by
          rw [hslotIdsEq, tinyOccursAppend]
        omega
      have hdNotPairs : d ∉ pairIds pairs := by
        intro hm
        have hpos := List.occurs_pos_of_mem hm
        have hz := hdOccSlot0
        have hz2 : (slotIds slots).occurs d =
            (pairIds pairs).occurs d + (slotIds tail).occurs d := by
          rw [hslotIdsEq, tinyOccursAppend]
        omega
      have hdNotCache : d ∉ ks.kc.ids := by
        intro hm
        have hliveCache := hinv.cache.live d hm
        obtain ⟨c, hc⟩ := tinyLiveLookup hliveCache
        exact hkObj (List.mem_map_of_mem (f := fun p => p.1)
          (Heap.mem_of_lookup hc))
      have hdCacheOcc0 : ks.kc.ids.occurs d = 0 :=
        List.occurs_eq_zero_of_not_mem hdNotCache
      have hxSlotMem : ∀ x ∈ pairIds pairs, x ∈ slotIds ks.st.items := by
        intro x hx
        have hxs : x ∈ slotIds slots := by
          rw [hslotIdsEq]
          exact List.mem_append.mpr (Or.inl hx)
        rw [hslots] at hxs
        exact hxs
      have hxInvOwned : ∀ x ∈ pairIds pairs, x ∈ inv.owned := by
        intro x hx
        apply tinyOccursPosMem
        have hpos := List.occurs_pos_of_mem (hxSlotMem x hx)
        have hle := hinv.tiny.slotBound x
        change 0 < ks.st.inv.owned.occurs x
        exact Nat.lt_of_lt_of_le hpos hle
      have hxNotBor : ∀ x ∈ pairIds pairs, x ∉ inv.borrowed := by
        intro x hx
        exact (hinv.tiny.multiSafe).2.2.2.1.not_mem_borrowed_of_mem_owned
          (hxInvOwned x hx)
      have hxNotErr : ∀ x ∈ pairIds pairs, x ∉ inv.errRefs := by
        intro x hx
        exact hinv.tiny.slotErr x (hxSlotMem x hx)
      have hallocPost : AllocPost inv (.dict []) (.newRef d) inv0 :=
        ⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩
      have hmsInv0 : Invocation.MultiSafe S inv0 :=
        allocPost_multiSafe (S := S) hinv.tiny.multiSafe hallocPost
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hcell0 : inv0.heap.lookup d = some
          { obj := .dict [], refcnt := 1, immortal := false } :=
        tinyAlloc_lookup_self inv hkObj
      have hAllFacts0 : ∀ p ∈ pairs,
          p.1 ≠ d ∧ p.2 ≠ d ∧
          p.1 ∉ inv0.borrowed ∧ p.2 ∉ inv0.borrowed ∧
          p.1 ∉ inv0.errRefs ∧ p.2 ∉ inv0.errRefs := by
        intro p hp
        have hkP := mem_pairIds_fst hp
        have hvP := mem_pairIds_snd hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun hh => hdNotPairs (hh ▸ hkP)
        · exact fun hh => hdNotPairs (hh ▸ hvP)
        · change p.1 ∉ inv.borrowed
          exact hxNotBor p.1 hkP
        · change p.2 ∉ inv.borrowed
          exact hxNotBor p.2 hvP
        · have hE : inv0.errRefs = inv.errRefs := by
            unfold Invocation.errRefs
            rfl
          rw [hE]
          exact hxNotErr p.1 hkP
        · have hE : inv0.errRefs = inv.errRefs := by
            unfold Invocation.errRefs
            rfl
          rw [hE]
          exact hxNotErr p.2 hvP
      have hRemainOwned0 : ∀ x, (pairIds pairs).occurs x ≤ inv0.owned.occurs x := by
        intro x
        by_cases hxd : x = d
        · subst hxd
          have hz := List.occurs_eq_zero_of_not_mem hdNotPairs
          rw [hz]
          exact Nat.zero_le _
        · have hown0 : inv0.owned.occurs x = inv.owned.occurs x := by
            show (d :: inv.owned).occurs x = inv.owned.occurs x
            rw [List.occurs_cons]
            have hdx : ¬ d = x := fun hh => hxd hh.symm
            rw [if_neg hdx, Nat.zero_add]
          rw [hown0]
          have hleSlot : (pairIds pairs).occurs x ≤ (slotIds slots).occurs x := by
            rw [hslotIdsEq, tinyOccursAppend]
            omega
          have hleOwned : (slotIds slots).occurs x ≤ inv.owned.occurs x := by
            have hx := hinv.combined x
            rw [← hslots] at hx
            change (slotIds slots).occurs x ≤ ks.st.inv.owned.occurs x
            omega
          exact Nat.le_trans hleSlot hleOwned
      have hRemainStr0 : ∀ q ∈ pairs, ∃ ck : HeapObject,
          inv0.heap.lookup q.1 = some ck ∧ ∃ sk : PyStr, ck.obj = .str sk := by
        intro q hq
        obtain ⟨ck, hl, sk, hob⟩ := hkeysPair q hq
        refine ⟨ck, ?_, sk, hob⟩
        exact Heap.lookup_append_of_some hl
          (d, { obj := .dict [], refcnt := 1, immortal := false })
      have hstInit : TinyDictInstallState S pairs [] pairs d inv0 :=
        { multiSafe := hmsInv0
          dictCell := ⟨{ obj := .dict [], refcnt := 1, immortal := false }, hcell0, rfl⟩
          esSubset := by intro p hp; cases hp
          esKeysStr := by intro p hp; cases hp
          dOwn := by
            show d ∈ d :: inv.owned
            exact List.mem_cons_self ..
          dNot := hdNotPairs
          allFacts := hAllFacts0
          remainSubset := by intro p hp; exact hp
          remainOwned := hRemainOwned0
          remainStr := hRemainStr0 }
      have htraceRes := tinyDictInstallTrace (S := S) (E := E)
        (full := pairs) (es := []) (ps := pairs) (d := d) (s := inv0)
        h.2.2.1 hstInit
      try dsimp only at htraceRes
      obtain ⟨esT, cdT, htrace, hmsT, hlookT, hobjT, hsubT, hkeysT,
        hoccT, hborT, herrT, hdOwnT⟩ := htraceRes
      have hden : TinyDictFromRefsDenotes S E inv slots (.newRef d) inv' outSlots := by
        unfold TinyDictFromRefsDenotes
        right; right; left
        refine ⟨sp, d, inv0, inv', [], ?_, hkeysPair, ?_, rfl, rfl, rfl⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases hempty : pairs.isEmpty = true
            · left
              refine ⟨hempty, [], ?_⟩
              unfold dictNew
              exact ⟨⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩, rfl⟩
            · right
              have hfalse : pairs.isEmpty = false := Bool.eq_false_iff.mpr hempty
              refine ⟨hfalse, [], ?_⟩
              unfold dictNewPresized
              exact ⟨⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩, rfl⟩
          · rfl
          · exact hkOwn
          · exact ⟨{ obj := .dict [], refcnt := 1, immortal := false }, hcell0, rfl⟩
        · exact htrace
      have hInvOwned0 : ∀ x, inv0.owned.occurs x =
          inv.owned.occurs x + (if x = d then 1 else 0) := by
        intro x
        show (d :: inv.owned).occurs x = inv.owned.occurs x +
          (if x = d then 1 else 0)
        rw [List.occurs_cons]
        by_cases hxd : d = x
        · have hxeq : x = d := hxd.symm
          rw [if_pos hxd, if_pos hxeq]
          omega
        · have hxeq : ¬ x = d := fun hh => hxd hh.symm
          rw [if_neg hxd, if_neg hxeq]
          omega
      have hInvOwned1 : ∀ x, inv'.owned.occurs x =
          inv.owned.occurs x + (if x = d then 1 else 0) -
            (pairIds pairs).occurs x := by
        intro x
        have hx := hoccT x
        rw [hx, hInvOwned0 x]
      have herrInv : inv'.err = inv.err := herrT.trans rfl
      have hcacheValid' : KeyCacheValid S ks.kc inv' := by
        refine ⟨hinv.cache.single_len, hinv.cache.table_len,
          hinv.cache.slot_len, hinv.cache.bytes_len, hinv.cache.hash_bound,
          hinv.cache.misses_bound, hinv.cache.miss_disable,
          hinv.cache.torn_down_disabled, ?_, ?_, ?_, hmsT⟩
        · intro o
          by_cases hod : o = d
          · subst hod
            rw [hdCacheOcc0]
            exact Nat.zero_le _
          · rw [hInvOwned1 o, if_neg hod, Nat.add_zero]
            have hx := hPTK o
            omega
        · intro o ho
          have herrRefs : inv'.errRefs = inv.errRefs := by
            unfold Invocation.errRefs
            rw [herrInv]
          rw [herrRefs]
          exact hinv.cache.err_disjoint o ho
        · intro o ho
          have hKpos : 0 < ks.kc.ids.occurs o := List.occurs_pos_of_mem ho
          by_cases hod : o = d
          · subst hod
            rw [hdCacheOcc0] at hKpos
            omega
          · have hInvOwnedOcc : 0 < inv'.owned.occurs o := by
              rw [hInvOwned1 o, if_neg hod, Nat.add_zero]
              have hx := hPTK o
              omega
            exact tinyOwnedLive hmsT (tinyOccursPosMem hInvOwnedOcc)
      have htiny' : TinyInvariant S m0 ks1.st := by
        refine ⟨hmsT, hinv.tiny.memWF, hinv.tiny.docCells,
          hinv.tiny.docReadable, hinv.tiny.bytesAgree, hinv.tiny.posLe,
          ?_, hinv.tiny.codesCap, ?_, ?_⟩
        · have hlenOut : outSlots.length = slots.length := by
            have hsplitPairs : slots = livePairSlots pairs ++ tail := hsplitLive
            have h1 : outSlots.length = pairs.length * 2 + tail.length :=
              tinyClearedSlots_length pairs tail
            have hsl := congrArg List.length hsplitPairs
            rw [List.length_append] at hsl
            have h2 := tinyLivePairSlots_length pairs
            omega
          rw [hlenOut, hslots]
          exact hinv.tiny.itemsCap
        · intro x
          rw [hOutSlotIds]
          by_cases hxd : x = d
          · subst hxd
            rw [hTailOccDZero]
            exact Nat.zero_le _
          · rw [hInvOwned1 x, if_neg hxd, Nat.add_zero]
            have hx := hPTK x
            omega
        · intro o ho
          have herrRefs : inv'.errRefs = inv.errRefs := by
            unfold Invocation.errRefs
            rw [herrInv]
          rw [herrRefs]
          rw [hOutSlotIds] at ho
          have hmemSlots : o ∈ slotIds slots := by
            rw [hslotIdsEq]
            exact List.mem_append.mpr (Or.inr ho)
          have hmemItems : o ∈ slotIds ks.st.items := by
            rw [hslots] at hmemSlots
            exact hmemSlots
          exact hinv.tiny.slotErr o hmemItems
      have hkey' : TinyKeyInvariant S m0 ks1 := by
        refine ⟨htiny', hcacheValid', ?_⟩
        intro x
        have hitemEq : slotIds ks1.st.items = slotIds tail := by
          change slotIds outSlots = slotIds tail
          exact hOutSlotIds
        rw [hitemEq]
        by_cases hxd : x = d
        · subst hxd
          rw [hTailOccDZero, hdCacheOcc0]
          exact Nat.zero_le _
        · rw [hInvOwned1 x, if_neg hxd, Nat.add_zero]
          have hcid : ks1.kc.ids.occurs x = ks.kc.ids.occurs x := rfl
          rw [hcid]
          have hx := hPTK x
          omega
      have hoccCall : ∀ x, inv'.owned.occurs x =
          inv.owned.occurs x - (slotIds slots).occurs x +
            (slotIds outSlots).occurs x + (if x = d then 1 else 0) := by
        intro x
        rw [hInvOwned1 x, hslotIdsEq, tinyOccursAppend, hOutSlotIds]
        have hx := hPTK x
        have hle : (pairIds pairs).occurs x + (slotIds tail).occurs x ≤
            inv.owned.occurs x := by omega
        omega
      have hframe : TinyKeyFrame S m0 ks ks1 :=
        ⟨hkey', rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨outSlots, ⟨hframe, rfl, hoccCall⟩, hden⟩
    · rw [if_neg hb] at heq'
      try dsimp only at heq'
      injection heq' with hk _
      cases hk
  · -- newDict_err
    intro m0 ks ks' slots f hinv hslots heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewDict] at heq'
    try dsimp only at heq'
    by_cases hb : (decide ((tinyDictPairSplit slots).1.length = slots.length / 2) &&
        tinyDictPairKeysStrB ks.st.inv (tinyDictPairSplit slots).1) = true
    · rw [if_pos hb] at heq'
      try dsimp only at heq'
      injection heq' with hk _
      cases hk
    · rw [if_neg hb] at heq'
      try dsimp only at heq'
      injection heq' with hf hks
      have hfpy : f = .pyError := by
        injection hf with hh
        exact hh.symm
      subst hks
      let inv := ks.st.inv
      let eErr : PyErr :=
        if slots.length / 2 = 0 then tinyDictNewAllocError
        else tinyDictNewPresizedAllocError
      have heVal : eErr.value = none := by
        by_cases hz : slots.length / 2 = 0 <;>
          simp [eErr, hz, tinyDictNewAllocError, tinyDictNewPresizedAllocError]
      have heTb : eErr.traceback = none := by
        by_cases hz : slots.length / 2 = 0 <;>
          simp [eErr, hz, tinyDictNewAllocError, tinyDictNewPresizedAllocError]
      have hframeBase := tinyKeyFrame_raise (S := S) (m0 := m0) (ks := ks)
        hinv eErr heVal heTb
      have hframe : TinyKeyFrame S m0 ks
          { ks with st := { ks.st with inv := inv.raise eErr, items := slots } } := by
        simpa [hslots] using hframeBase
      refine And.intro hfpy ?_
      refine And.intro hframe ?_
      refine Exists.intro slots ?_
      refine And.intro rfl ?_
      unfold TinyDictFromRefsDenotes
      by_cases hzero : slots.length / 2 = 0
      · left
        refine ⟨[], tinyDictNewAllocError, hzero, ?_, rfl⟩
        simpa [inv, if_pos (by omega : slots.length < 2)] using
          (tinyDictNewPostErr (E := E) (s := inv))
      · right; left
        refine ⟨[], tinyDictNewPresizedAllocError, hzero, ?_, rfl⟩
        simpa [inv, if_neg (by omega : ¬ slots.length < 2)] using
          (tinyDictPresizedPostErr (E := E) (s := inv)
            (m := Int.ofNat (slots.length / 2)))
  · -- newAscii_ok
    intro m0 ks ks' bytes len k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewAscii] at heq'
    try dsimp only at heq'
    by_cases hok : tinyAsciiCodePointsOkB bytes len = true
    · rw [if_pos hok] at heq'
      try dsimp only at heq'
      injection heq' with hk hks
      injection hk with hkFresh
      have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
      subst hkFresh'
      subst hks
      let inv := ks.st.inv
      let d : ObjId := freshObjId inv
      let st : PyStr := { kind := .ascii, codePoints := tinyAsciiCodePoints bytes len }
      let inv' := inv.alloc d (.str st)
      let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
      have hokSpec := tinyAsciiCodePointsOkB_spec hok
      have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
      have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
      have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
      have hcpBound : ∀ c ∈ st.codePoints, c ≤ 0x7F := by
        intro c hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
        exact hokSpec.2 b hb
      have hwfSt : st.wellFormed :=
        tinyStr_wellFormed (m := 0x7F)
          (by change StrKind.ascii = StrKind.ofMaxChar 0x7F; decide)
          (by decide) hcpBound
      have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
        tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
          (k := d) (obj := .str st) hinv hkObj hkOwn hkBor
          (tinyStrObj_wellFormed hwfSt) rfl rfl (by simp) (by simp) (by simp)
      have hsucc : TinyUnicodeNewContent E inv inv' (len : Int) 0x7F
          (.newRef d) [] d st := by
        apply tinyUnicodeSuccess (E := E) (s := inv) (t := inv')
          (size := (len : Int)) (maxchar := (0x7F : Int)) (r := .newRef d)
          (out := []) (o := d) (st := st)
        · rfl
        · rfl
        · exact hkObj
        · rfl
        · change (tinyAsciiCodePoints bytes len).length = (len : Int).toNat
          rw [hokSpec.1]
          simp
        · change StrKind.ascii = StrKind.ofMaxChar ((0x7F : Int).toNat)
          decide
        · intro c hc
          have hc' := hcpBound c hc
          simpa using hc'
      exact ⟨hframe, [], st, hsucc, rfl, rfl⟩
    · have hokf : tinyAsciiCodePointsOkB bytes len = false :=
        Bool.eq_false_iff.mpr hok
      rw [if_neg (by simp [hokf])] at heq'
      try dsimp only at heq'
      injection heq' with hk _
      cases hk
  · -- newAscii_err
    intro m0 ks ks' bytes len f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewAscii] at heq'
    try dsimp only at heq'
    by_cases hok : tinyAsciiCodePointsOkB bytes len = true
    · rw [if_pos hok] at heq'
      try dsimp only at heq'
      injection heq' with hf _
      cases hf
    · have hokf : tinyAsciiCodePointsOkB bytes len = false :=
        Bool.eq_false_iff.mpr hok
      rw [if_neg (by simp [hokf])] at heq'
      try dsimp only at heq'
      injection heq' with hf hks
      have hfpy : f = .pyError := by
        injection hf with hh
        exact hh.symm
      subst hks
      let inv := ks.st.inv
      have hframeBase := tinyKeyFrame_raise (S := S) (m0 := m0) (ks := ks)
        hinv tinyUnicodeAllocError (by rfl) (by rfl)
      refine ⟨hfpy, ⟨hframeBase, rfl⟩, [], tinyUnicodeAllocError, ?_⟩
      exact tinyUnicodePostErr (E := E) (s := inv) (size := (len : Int))
        (maxchar := 0x7F)
  · -- newUnicodeKnown_ok
    intro m0 ks ks' bytes len nchars maxchar k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnicodeKnown] at heq'
    try dsimp only at heq'
    by_cases hw : unicodeWidthC maxchar ≤ 0x7F
    · rw [if_pos hw] at heq'
      try dsimp only at heq'
      by_cases hok : tinyAsciiCodePointsOkB bytes len = true
      · rw [if_pos hok] at heq'
        try dsimp only at heq'
        injection heq' with hk hks
        injection hk with hkFresh
        have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
        subst hkFresh'
        subst hks
        let inv := ks.st.inv
        let d : ObjId := freshObjId inv
        let st : PyStr := { kind := .ascii, codePoints := tinyAsciiCodePoints bytes len }
        let inv' := inv.alloc d (.str st)
        let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
        have hokSpec := tinyAsciiCodePointsOkB_spec hok
        have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
        have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
        have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
        have hcpBound : ∀ c ∈ st.codePoints, c ≤ 0x7F := by
          intro c hc
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
          exact hokSpec.2 b hb
        have hwfSt : st.wellFormed :=
          tinyStr_wellFormed (m := 0x7F)
            (by change StrKind.ascii = StrKind.ofMaxChar 0x7F; decide)
            (by decide) hcpBound
        have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
          tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
            (k := d) (obj := .str st) hinv hkObj hkOwn hkBor
            (tinyStrObj_wellFormed hwfSt) rfl rfl (by simp) (by simp) (by simp)
        have hsucc : TinyUnicodeNewContent E inv inv' (len : Int) 0x7F
            (.newRef d) [] d st := by
          apply tinyUnicodeSuccess (E := E) (s := inv) (t := inv')
            (size := (len : Int)) (maxchar := (0x7F : Int)) (r := .newRef d)
            (out := []) (o := d) (st := st)
          · rfl
          · rfl
          · exact hkObj
          · rfl
          · change (tinyAsciiCodePoints bytes len).length = (len : Int).toNat
            rw [hokSpec.1]
            simp
          · change StrKind.ascii = StrKind.ofMaxChar ((0x7F : Int).toNat)
            decide
          · intro c hc
            have hc' := hcpBound c hc
            simpa using hc'
        exact ⟨hframe, [], st, Or.inl ⟨hw, hsucc, rfl, rfl⟩⟩
      · have hokf : tinyAsciiCodePointsOkB bytes len = false :=
          Bool.eq_false_iff.mpr hok
        rw [if_neg (by simp [hokf])] at heq'
        try dsimp only at heq'
        injection heq' with hk _
        cases hk
    · rw [if_neg hw] at heq'
      try dsimp only at heq'
      by_cases hok : tinyKnownCodePointsOkB bytes len nchars maxchar = true
      · rw [if_pos hok] at heq'
        try dsimp only at heq'
        injection heq' with hk hks
        injection hk with hkFresh
        have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
        subst hkFresh'
        subst hks
        let inv := ks.st.inv
        let d : ObjId := freshObjId inv
        let st : PyStr :=
          { kind := StrKind.ofMaxChar (unicodeWidthC maxchar),
            codePoints := tinyKnownCodePoints bytes len maxchar }
        let inv' := inv.alloc d (.str st)
        let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
        have hokSpec := tinyKnownCodePointsOkB_spec hok
        have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
        have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
        have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
        have hwfSt : st.wellFormed :=
          tinyStr_wellFormed (m := unicodeWidthC maxchar) rfl
            (unicodeWidthC_le_max maxchar) hokSpec.2
        have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
          tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
            (k := d) (obj := .str st) hinv hkObj hkOwn hkBor
            (tinyStrObj_wellFormed hwfSt) rfl rfl (by simp) (by simp) (by simp)
        have hsucc : TinyUnicodeNewContent E inv inv' (nchars : Int)
            (unicodeWidthC maxchar : Int) (.newRef d) [] d st := by
          apply tinyUnicodeSuccess (E := E) (s := inv) (t := inv')
            (size := (nchars : Int)) (maxchar := (unicodeWidthC maxchar : Int))
            (r := .newRef d) (out := []) (o := d) (st := st)
          · rfl
          · rfl
          · exact hkObj
          · rfl
          · change (tinyKnownCodePoints bytes len maxchar).length =
              ((nchars : Int)).toNat
            rw [hokSpec.1, tinyIntToNatNat]
          · change StrKind.ofMaxChar (unicodeWidthC maxchar) =
              StrKind.ofMaxChar ((unicodeWidthC maxchar : Int).toNat)
            rw [tinyIntToNatNat]
          · intro c hc
            have hc' := hokSpec.2 c hc
            simpa [tinyIntToNatNat] using hc'
        exact ⟨hframe, [], st, Or.inr ⟨hw, hsucc, rfl, rfl⟩⟩
      · have hokf : tinyKnownCodePointsOkB bytes len nchars maxchar = false :=
          Bool.eq_false_iff.mpr hok
        rw [if_neg (by simp [hokf])] at heq'
        try dsimp only at heq'
        injection heq' with hk _
        cases hk
  · -- newUnicodeKnown_err
    intro m0 ks ks' bytes len nchars maxchar f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnicodeKnown] at heq'
    try dsimp only at heq'
    by_cases hw : unicodeWidthC maxchar ≤ 0x7F
    · rw [if_pos hw] at heq'
      try dsimp only at heq'
      by_cases hok : tinyAsciiCodePointsOkB bytes len = true
      · rw [if_pos hok] at heq'
        try dsimp only at heq'
        injection heq' with hf _
        cases hf
      · have hokf : tinyAsciiCodePointsOkB bytes len = false :=
          Bool.eq_false_iff.mpr hok
        rw [if_neg (by simp [hokf])] at heq'
        try dsimp only at heq'
        injection heq' with hf hks
        have hfpy : f = .pyError := by
          injection hf with hh
          exact hh.symm
        subst hks
        let inv := ks.st.inv
        have hframeBase := tinyKeyFrame_raise (S := S) (m0 := m0) (ks := ks)
          hinv tinyUnicodeAllocError (by rfl) (by rfl)
        refine ⟨hfpy, ⟨hframeBase, rfl⟩, Or.inl ⟨hw, [], tinyUnicodeAllocError, ?_⟩⟩
        exact tinyUnicodePostErr (E := E) (s := inv) (size := (len : Int))
          (maxchar := 0x7F)
    · rw [if_neg hw] at heq'
      try dsimp only at heq'
      by_cases hok : tinyKnownCodePointsOkB bytes len nchars maxchar = true
      · rw [if_pos hok] at heq'
        try dsimp only at heq'
        injection heq' with hf _
        cases hf
      · have hokf : tinyKnownCodePointsOkB bytes len nchars maxchar = false :=
          Bool.eq_false_iff.mpr hok
        rw [if_neg (by simp [hokf])] at heq'
        try dsimp only at heq'
        injection heq' with hf hks
        have hfpy : f = .pyError := by
          injection hf with hh
          exact hh.symm
        subst hks
        let inv := ks.st.inv
        have hframeBase := tinyKeyFrame_raise (S := S) (m0 := m0) (ks := ks)
          hinv tinyUnicodeAllocError (by rfl) (by rfl)
        refine ⟨hfpy, ⟨hframeBase, rfl⟩, Or.inr ⟨hw, [], tinyUnicodeAllocError, ?_⟩⟩
        exact tinyUnicodePostErr (E := E) (s := inv) (size := (nchars : Int))
          (maxchar := (unicodeWidthC maxchar : Int))
  · -- newUnicodeFromCodes_ok
    intro m0 ks ks' codes nchars maxchar k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnicodeFromCodes] at heq'
    try dsimp only at heq'
    by_cases hok : tinyFromCodesCodePointsOkB codes nchars maxchar = true
    · rw [if_pos hok] at heq'
      try dsimp only at heq'
      injection heq' with hk hks
      injection hk with hkFresh
      have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
      subst hkFresh'
      subst hks
      let inv := ks.st.inv
      let d : ObjId := freshObjId inv
      let st : PyStr :=
        { kind := StrKind.ofMaxChar (unicodeCallMaxchar maxchar),
          codePoints := tinyFromCodesCodePoints codes nchars maxchar }
      let inv' := inv.alloc d (.str st)
      let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
      have hokSpec := tinyFromCodesCodePointsOkB_spec hok
      have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
      have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
      have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
      have hwfSt : st.wellFormed :=
        tinyStr_wellFormed (m := unicodeCallMaxchar maxchar) rfl
          (unicodeCallMaxchar_le maxchar) hokSpec.2
      have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
        tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
          (k := d) (obj := .str st) hinv hkObj hkOwn hkBor
          (tinyStrObj_wellFormed hwfSt) rfl rfl (by simp) (by simp) (by simp)
      have hsucc : TinyUnicodeNewContent E inv inv' (nchars : Int)
          (unicodeCallMaxchar maxchar : Int) (.newRef d) [] d st := by
        apply tinyUnicodeSuccess (E := E) (s := inv) (t := inv')
          (size := (nchars : Int)) (maxchar := (unicodeCallMaxchar maxchar : Int))
          (r := .newRef d) (out := []) (o := d) (st := st)
        · rfl
        · rfl
        · exact hkObj
        · rfl
        · change (tinyFromCodesCodePoints codes nchars maxchar).length =
            ((nchars : Int)).toNat
          rw [hokSpec.1, tinyIntToNatNat]
        · change StrKind.ofMaxChar (unicodeCallMaxchar maxchar) =
            StrKind.ofMaxChar ((unicodeCallMaxchar maxchar : Int).toNat)
          rw [tinyIntToNatNat]
        · intro c hc
          have hc' := hokSpec.2 c hc
          simpa [tinyIntToNatNat] using hc'
      exact ⟨hframe, [], st, hsucc, rfl, rfl⟩
    · have hokf : tinyFromCodesCodePointsOkB codes nchars maxchar = false :=
        Bool.eq_false_iff.mpr hok
      rw [if_neg (by simp [hokf])] at heq'
      try dsimp only at heq'
      injection heq' with hk _
      cases hk
  · -- newUnicodeFromCodes_err
    intro m0 ks ks' codes nchars maxchar f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnicodeFromCodes] at heq'
    try dsimp only at heq'
    by_cases hok : tinyFromCodesCodePointsOkB codes nchars maxchar = true
    · rw [if_pos hok] at heq'
      try dsimp only at heq'
      injection heq' with hf _
      cases hf
    · have hokf : tinyFromCodesCodePointsOkB codes nchars maxchar = false :=
        Bool.eq_false_iff.mpr hok
      rw [if_neg (by simp [hokf])] at heq'
      try dsimp only at heq'
      injection heq' with hf hks
      have hfpy : f = .pyError := by
        injection hf with hh
        exact hh.symm
      subst hks
      let inv := ks.st.inv
      have hframeBase := tinyKeyFrame_raise (S := S) (m0 := m0) (ks := ks)
        hinv tinyUnicodeAllocError (by rfl) (by rfl)
      refine ⟨hfpy, ⟨hframeBase, rfl⟩, [], tinyUnicodeAllocError, ?_⟩
      exact tinyUnicodePostErr (E := E) (s := inv) (size := (nchars : Int))
        (maxchar := (unicodeCallMaxchar maxchar : Int))
  · -- newSigned_ok
    intro m0 ks ks' v k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewSigned] at heq'
    try dsimp only at heq'
    injection heq' with hk hks
    injection hk with hkFresh
    have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
    subst hkFresh'
    subst hks
    let inv := ks.st.inv
    let d : ObjId := freshObjId inv
    let inv' := inv.alloc d (.int (PyLong.ofInt v))
    let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
    have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
    have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
    have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
    have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
      tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
        (k := d) (obj := .int (PyLong.ofInt v)) hinv hkObj hkOwn hkBor
        (PyLong.ofInt_wellFormed v) rfl rfl (by simp) (by simp) (by simp)
    have hden : newSignedDenotes E inv v (.newRef d) inv' := by
      unfold newSignedDenotes
      left
      refine ⟨[], ?_⟩
      unfold longFromLongLong
      try dsimp only
      exact ⟨⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩, rfl⟩
    exact ⟨hframe, hden⟩
  · -- newSigned_err
    intro m0 ks ks' v f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewSigned] at heq'
    try dsimp only at heq'
    injection heq' with hk _
    cases hk
  · -- newUnsigned_ok
    intro m0 ks ks' v k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnsigned] at heq'
    try dsimp only at heq'
    injection heq' with hk hks
    injection hk with hkFresh
    have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
    subst hkFresh'
    subst hks
    let inv := ks.st.inv
    let d : ObjId := freshObjId inv
    let inv' := inv.alloc d (.int (PyLong.ofNat v))
    let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
    have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
    have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
    have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
    have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
      tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
        (k := d) (obj := .int (PyLong.ofNat v)) hinv hkObj hkOwn hkBor
        (PyLong.ofNat_wellFormed v) rfl rfl (by simp) (by simp) (by simp)
    have hden : newUnsignedDenotes E inv (Int.ofNat v) (.newRef d) inv' := by
      unfold newUnsignedDenotes
      left
      refine ⟨[], ?_⟩
      unfold longFromUnsigned
      try dsimp only
      have hap : AllocPost inv (.int (PyLong.ofNat v)) (.newRef d) inv' :=
        ⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩
      simpa [tinyIntToNatNat] using hap
    exact ⟨hframe, hden⟩
  · -- newUnsigned_err
    intro m0 ks ks' v f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewUnsigned] at heq'
    try dsimp only at heq'
    injection heq' with hk _
    cases hk
  · -- newFloat_ok
    intro m0 ks ks' bits k hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewFloat] at heq'
    try dsimp only at heq'
    injection heq' with hk hks
    injection hk with hkFresh
    have hkFresh' : k = freshObjId ks.st.inv := hkFresh.symm
    subst hkFresh'
    subst hks
    let inv := ks.st.inv
    let d : ObjId := freshObjId inv
    let obj := PyObject.float (Float.ofBits (UInt64.ofNat bits.toNat))
    let inv' := inv.alloc d obj
    let ks1 : TinyKeyClientState := { ks with st := { ks.st with inv := inv' } }
    have hkObj : d ∉ inv.heap.objects := tinyFreshObjId_notMemObjects (s := inv)
    have hkOwn : d ∉ inv.owned := tinyFreshObjId_notMemOwned (S := S) hinv.tiny.multiSafe
    have hkBor : d ∉ inv.borrowed := tinyFreshObjId_notMemBorrowed (S := S) hinv.tiny.multiSafe
    have hframe : TinyConstructorOkFrame S m0 ks ks1 d :=
      tinyConstructorOkFrame_alloc (S := S) (m0 := m0) (ks := ks)
        (k := d) (obj := obj) hinv hkObj hkOwn hkBor
        (by simp [obj, PyObject.wellFormed, PyObject.wellFormedB])
        rfl rfl (by simp) (by simp) (by simp)
    have hden : newFloatDenotes E inv bits (.newRef d) inv' := by
      unfold newFloatDenotes
      left
      refine ⟨[], ?_⟩
      unfold floatFromDouble
      try dsimp only
      exact ⟨⟨d, rfl, hkObj, hkOwn, hkBor, rfl⟩, rfl⟩
    exact ⟨hframe, hden⟩
  · -- newFloat_err
    intro m0 ks ks' bits f hinv heq
    have heq' := heq
    simp only [shippedTinyConstructorOps, shippedNewFloat] at heq'
    try dsimp only at heq'
    injection heq' with hk _
    cases hk
  · -- newNone_eq
    intro m0 ks hinv
    refine ⟨rfl, tinyKeyFrame_retain hinv (multiSafe_none_live hinv.tiny.multiSafe)⟩
  · -- newTrue_eq
    intro m0 ks hinv
    refine ⟨rfl, tinyKeyFrame_retain hinv (multiSafe_true_live hinv.tiny.multiSafe)⟩
  · -- newFalse_eq
    intro m0 ks hinv
    refine ⟨rfl, tinyKeyFrame_retain hinv (multiSafe_false_live hinv.tiny.multiSafe)⟩
  · -- retainCached_eq
    intro m0 ks o hinv
    rfl
  · -- release_eq
    intro ks o
    rfl
  · -- clearError_eq
    intro ks
    rfl

/-! ## Exact full-method source pins -/

def tinySkipWsSourceText : String :=
  "    fn skipWs(self: *Tiny) void {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var i = self.i;\n" ++
  "        while (i < n) {\n" ++
  "            if (!isWs(d[@intCast(i)])) break;\n" ++
  "            i += 1;\n" ++
  "        }\n" ++
  "        self.i = i;\n" ++
  "    }"

def tinyArrayBodySourceText : String :=
  "    fn array(self: *Tiny) TinyError!*PyObject {\n" ++
  "        self.i += 1;\n" ++
  "        self.skipWs();\n" ++
  "        if (self.i < self.n and self.doc[@intCast(self.i)] == ']') {\n" ++
  "            self.i += 1;\n" ++
  "            return try dom.newListFromRefs(&[_]?*PyObject{});\n" ++
  "        }\n" ++
  "        var items: [tiny_items]?*PyObject = undefined;\n" ++
  "        var count: usize = 0;\n" ++
  "        errdefer {\n" ++
  "            var k: usize = 0;\n" ++
  "            while (k < count) : (k += 1) {\n" ++
  "                if (items[k]) |o| dom.release(o);\n" ++
  "            }\n" ++
  "        }\n" ++
  "        while (true) {\n" ++
  "            items[count] = try self.value();\n" ++
  "            count += 1;\n" ++
  "            self.skipWs();\n" ++
  "            if (self.i >= self.n) return error.Fallback;\n" ++
  "            const c = self.doc[@intCast(self.i)];\n" ++
  "            if (c == ']') {\n" ++
  "                self.i += 1;\n" ++
  "                break;\n" ++
  "            }\n" ++
  "            if (c != ',') return error.Fallback;\n" ++
  "            self.i += 1;\n" ++
  "            self.skipWs();\n" ++
  "        }\n" ++
  "        const list = try dom.newListFromRefs(items[0..count]);\n" ++
  "        count = 0;\n" ++
  "        return list;\n" ++
  "    }"

def tinyObjectBodySourceText : String :=
  "    fn object(self: *Tiny) TinyError!*PyObject {\n" ++
  "        self.i += 1;\n" ++
  "        self.skipWs();\n" ++
  "        if (self.i < self.n and self.doc[@intCast(self.i)] == '}') {\n" ++
  "            self.i += 1;\n" ++
  "            return try dom.newDictFromRefs(&[_]?*PyObject{});\n" ++
  "        }\n" ++
  "        var items: [tiny_items]?*PyObject = undefined;\n" ++
  "        var count: usize = 0;\n" ++
  "        errdefer {\n" ++
  "            var k: usize = 0;\n" ++
  "            while (k < count) : (k += 1) {\n" ++
  "                if (items[k]) |o| dom.release(o);\n" ++
  "            }\n" ++
  "        }\n" ++
  "        while (true) {\n" ++
  "            if (self.i >= self.n or self.doc[@intCast(self.i)] != '\"')\n" ++
  "                return error.Fallback;\n" ++
  "            items[count] = try self.string(true);\n" ++
  "            count += 1;\n" ++
  "            self.skipWs();\n" ++
  "            if (self.i >= self.n or self.doc[@intCast(self.i)] != ':')\n" ++
  "                return error.Fallback;\n" ++
  "            self.i += 1;\n" ++
  "            self.skipWs();\n" ++
  "            items[count] = try self.value();\n" ++
  "            count += 1;\n" ++
  "            self.skipWs();\n" ++
  "            if (self.i >= self.n) return error.Fallback;\n" ++
  "            const c = self.doc[@intCast(self.i)];\n" ++
  "            if (c == '}') {\n" ++
  "                self.i += 1;\n" ++
  "                break;\n" ++
  "            }\n" ++
  "            if (c != ',') return error.Fallback;\n" ++
  "            self.i += 1;\n" ++
  "            self.skipWs();\n" ++
  "        }\n" ++
  "        const dict = try dom.newDictFromRefs(items[0..count]);\n" ++
  "        count = 0;\n" ++
  "        return dict;\n" ++
  "    }"

def tinyStringBodySourceText : String :=
  "    fn string(self: *Tiny, is_key: bool) TinyError!*PyObject {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        const start = self.i;\n" ++
  "        var i = start + 1;\n" ++
  "        var high = false;\n" ++
  "        var nchars: usize = 0;\n" ++
  "        var maxchar: u32 = 0;\n" ++
  "        while (i < n) {\n" ++
  "            const c = d[@intCast(i)];\n" ++
  "            if (c == '\"') {\n" ++
  "                const body_start = start + 1;\n" ++
  "                const len: usize = @intCast(i - body_start);\n" ++
  "                const body = d + @as(usize, @intCast(body_start));\n" ++
  "                self.i = i + 1;\n" ++
  "                if (!high) {\n" ++
  "                    if (is_key and len <= key_cache_max_len) {\n" ++
  "                        if (zigolean_keycache_lookup(body, len)) |key| {\n" ++
  "                            dom.retainCached(key);\n" ++
  "                            return key;\n" ++
  "                        }\n" ++
  "                    }\n" ++
  "                    const obj = try dom.newAsciiString(body, len);\n" ++
  "                    if (is_key and len <= key_cache_max_len)\n" ++
  "                        zigolean_keycache_store(body, len, obj);\n" ++
  "                    return obj;\n" ++
  "                }\n" ++
  "                return try dom.newUnicodeKnown(body, len, nchars, maxchar);\n" ++
  "            }\n" ++
  "            if (c < 0x20) return error.Fallback;\n" ++
  "            if (c == '\\\\') return self.escapedString(start, i, maxchar);\n" ++
  "            if (c < 0x80) {\n" ++
  "                nchars += 1;\n" ++
  "                i += 1;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            high = true;\n" ++
  "            const step = dom.utf8StepStrict(d, @intCast(i), n) orelse\n" ++
  "                return error.Fallback;\n" ++
  "            if (isNoncharacter(step.cp)) return error.Fallback;\n" ++
  "            nchars += 1;\n" ++
  "            if (step.cp > maxchar) maxchar = step.cp;\n" ++
  "            i += step.len;\n" ++
  "        }\n" ++
  "        return error.Fallback;\n" ++
  "    }"

def tinyEscapedStringBodySourceText : String :=
  "    fn escapedString(\n" ++
  "        self: *Tiny,\n" ++
  "        start: u64,\n" ++
  "        from: u64,\n" ++
  "        maxchar0: u32,\n" ++
  "    ) TinyError!*PyObject {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        var codes: [tiny_bound]u32 = undefined;\n" ++
  "        var o: usize = 0;\n" ++
  "        var k: usize = @intCast(start + 1);\n" ++
  "        while (k < from) {\n" ++
  "            const c = d[k];\n" ++
  "            if (c < 0x80) {\n" ++
  "                codes[o] = c;\n" ++
  "                o += 1;\n" ++
  "                k += 1;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            const step = dom.utf8StepStrict(d, k, @intCast(n)) orelse\n" ++
  "                return error.Fallback;\n" ++
  "            if (isNoncharacter(step.cp)) return error.Fallback;\n" ++
  "            codes[o] = step.cp;\n" ++
  "            o += 1;\n" ++
  "            k += step.len;\n" ++
  "        }\n" ++
  "        var i = from;\n" ++
  "        var maxchar = maxchar0;\n" ++
  "        while (i < n) {\n" ++
  "            const c = d[@intCast(i)];\n" ++
  "            if (c == '\"') {\n" ++
  "                self.i = i + 1;\n" ++
  "                return try dom.newUnicodeFromCodes(&codes, o, maxchar);\n" ++
  "            }\n" ++
  "            if (c < 0x20) return error.Fallback;\n" ++
  "            if (c != '\\\\') {\n" ++
  "                if (c < 0x80) {\n" ++
  "                    codes[o] = c;\n" ++
  "                    o += 1;\n" ++
  "                    i += 1;\n" ++
  "                    continue;\n" ++
  "                }\n" ++
  "                const step = dom.utf8StepStrict(d, @intCast(i), @intCast(n)) orelse\n" ++
  "                    return error.Fallback;\n" ++
  "                if (isNoncharacter(step.cp)) return error.Fallback;\n" ++
  "                codes[o] = step.cp;\n" ++
  "                o += 1;\n" ++
  "                if (step.cp > maxchar) maxchar = step.cp;\n" ++
  "                i += step.len;\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            i += 1;\n" ++
  "            if (i >= n) return error.Fallback;\n" ++
  "            const e = d[@intCast(i)];\n" ++
  "            var cp: u32 = undefined;\n" ++
  "            switch (e) {\n" ++
  "                '\"' => {\n" ++
  "                    cp = '\"';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                '\\\\' => {\n" ++
  "                    cp = '\\\\';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                '/' => {\n" ++
  "                    cp = '/';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                'b' => {\n" ++
  "                    cp = 0x08;\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                'f' => {\n" ++
  "                    cp = 0x0C;\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                'n' => {\n" ++
  "                    cp = '\\n';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                'r' => {\n" ++
  "                    cp = '\\r';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                't' => {\n" ++
  "                    cp = '\\t';\n" ++
  "                    i += 1;\n" ++
  "                },\n" ++
  "                'u' => {\n" ++
  "                    if (i + 4 >= n) return error.Fallback;\n" ++
  "                    var u = hex4At(d + @as(usize, @intCast(i + 1))) orelse\n" ++
  "                        return error.Fallback;\n" ++
  "                    i += 5;\n" ++
  "                    if (u >= 0xD800 and u <= 0xDFFF) {\n" ++
  "                        if (u >= 0xDC00) return error.Fallback;\n" ++
  "                        if (i + 1 >= n) return error.Fallback;\n" ++
  "                        if (d[@intCast(i)] != '\\\\' or d[@intCast(i + 1)] != 'u')\n" ++
  "                            return error.Fallback;\n" ++
  "                        if (i + 5 >= n) return error.Fallback;\n" ++
  "                        const lo = hex4At(d + @as(usize, @intCast(i + 2))) orelse\n" ++
  "                            return error.Fallback;\n" ++
  "                        if (lo < 0xDC00 or lo > 0xDFFF) return error.Fallback;\n" ++
  "                        u = 0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00);\n" ++
  "                        i += 6;\n" ++
  "                    }\n" ++
  "                    if (isNoncharacter(u)) return error.Fallback;\n" ++
  "                    cp = u;\n" ++
  "                },\n" ++
  "                else => return error.Fallback,\n" ++
  "            }\n" ++
  "            codes[o] = cp;\n" ++
  "            o += 1;\n" ++
  "            if (cp > maxchar) maxchar = cp;\n" ++
  "        }\n" ++
  "        return error.Fallback;\n" ++
  "    }"

def tinyNumberBodySourceText : String :=
  "    fn number(self: *Tiny) TinyError!*PyObject {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        const start = self.i;\n" ++
  "        var i = start;\n" ++
  "        const neg = d[@intCast(start)] == '-';\n" ++
  "        if (neg) i += 1;\n" ++
  "        if (i >= n) return error.Fallback;\n" ++
  "        var mant: u64 = 0;\n" ++
  "        var overflow = false;\n" ++
  "        var nd: u32 = 0;\n" ++
  "        var frac: i32 = 0;\n" ++
  "        var is_float = false;\n" ++
  "\n" ++
  "        const c0 = d[@intCast(i)];\n" ++
  "        if (c0 == '0') {\n" ++
  "            i += 1;\n" ++
  "            nd = 1;\n" ++
  "        } else if (c0 >= '1' and c0 <= '9') {\n" ++
  "            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {\n" ++
  "                const dg: u64 = d[@intCast(i)] - '0';\n" ++
  "                if (nd < 19) {\n" ++
  "                    mant = mant * 10 + dg;\n" ++
  "                } else if (!overflow) {\n" ++
  "                    if (mant > (std.math.maxInt(u64) - dg) / 10) {\n" ++
  "                        overflow = true;\n" ++
  "                    } else {\n" ++
  "                        mant = mant * 10 + dg;\n" ++
  "                    }\n" ++
  "                }\n" ++
  "                nd += 1;\n" ++
  "            }\n" ++
  "        } else {\n" ++
  "            return error.Fallback;\n" ++
  "        }\n" ++
  "\n" ++
  "        if (i < n and d[@intCast(i)] == '.') {\n" ++
  "            is_float = true;\n" ++
  "            i += 1;\n" ++
  "            if (i >= n or !isDigit(d[@intCast(i)])) return error.Fallback;\n" ++
  "            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {\n" ++
  "                const dg: u64 = d[@intCast(i)] - '0';\n" ++
  "                if (nd < 19) {\n" ++
  "                    mant = mant * 10 + dg;\n" ++
  "                } else if (!overflow) {\n" ++
  "                    if (mant > (std.math.maxInt(u64) - dg) / 10) {\n" ++
  "                        overflow = true;\n" ++
  "                    } else {\n" ++
  "                        mant = mant * 10 + dg;\n" ++
  "                    }\n" ++
  "                }\n" ++
  "                nd += 1;\n" ++
  "                frac += 1;\n" ++
  "            }\n" ++
  "        }\n" ++
  "\n" ++
  "        var exp: i32 = 0;\n" ++
  "        var exp_big = false;\n" ++
  "        if (i < n and (d[@intCast(i)] == 'e' or d[@intCast(i)] == 'E')) {\n" ++
  "            is_float = true;\n" ++
  "            i += 1;\n" ++
  "            var esign: i32 = 1;\n" ++
  "            if (i < n and (d[@intCast(i)] == '+' or d[@intCast(i)] == '-')) {\n" ++
  "                if (d[@intCast(i)] == '-') esign = -1;\n" ++
  "                i += 1;\n" ++
  "            }\n" ++
  "            if (i >= n or !isDigit(d[@intCast(i)])) return error.Fallback;\n" ++
  "            var e: i32 = 0;\n" ++
  "            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {\n" ++
  "                if (e < 100000) {\n" ++
  "                    e = e * 10 + @as(i32, d[@intCast(i)] - '0');\n" ++
  "                } else {\n" ++
  "                    exp_big = true;\n" ++
  "                }\n" ++
  "            }\n" ++
  "            exp = esign * e;\n" ++
  "        }\n" ++
  "        if (i < n and !isRunEnd(d[@intCast(i)])) return error.Fallback;\n" ++
  "        self.i = i;\n" ++
  "\n" ++
  "        if (is_float) {\n" ++
  "            const e10 = exp - frac;\n" ++
  "            if (!overflow and !exp_big and nd <= 15 and e10 >= -22 and e10 <= 22) {\n" ++
  "                var v: f64 = @floatFromInt(mant);\n" ++
  "                if (e10 > 0) {\n" ++
  "                    v *= pow10[@intCast(e10)];\n" ++
  "                } else if (e10 < 0) {\n" ++
  "                    v /= pow10[@intCast(-e10)];\n" ++
  "                }\n" ++
  "                if (neg) v = -v;\n" ++
  "                return try dom.newFloat(v);\n" ++
  "            }\n" ++
  "            return error.Fallback;\n" ++
  "        }\n" ++
  "        if (overflow) return error.Fallback;\n" ++
  "        if (neg) {\n" ++
  "            const limit: u64 = @as(u64, 1) << 63;\n" ++
  "            if (mant > limit) return error.Fallback;\n" ++
  "            if (mant == limit) return try dom.newSigned(std.math.minInt(i64));\n" ++
  "            return try dom.newSigned(-@as(i64, @intCast(mant)));\n" ++
  "        }\n" ++
  "        if (mant <= std.math.maxInt(i64)) return try dom.newSigned(@intCast(mant));\n" ++
  "        return try dom.newUnsigned(mant);\n" ++
  "    }"

def tinySkipWsPin : TinySourcePin :=
  { symbol := "Tiny.skipWs"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 104
    endLine := 113
    text := tinySkipWsSourceText }

def tinyArrayBodyPin : TinySourcePin :=
  { symbol := "Tiny.array body"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 139
    endLine := 171
    text := tinyArrayBodySourceText }

def tinyObjectBodyPin : TinySourcePin :=
  { symbol := "Tiny.object body"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 173
    endLine := 214
    text := tinyObjectBodySourceText }

def tinyStringBodyPin : TinySourcePin :=
  { symbol := "Tiny.string body"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 221
    endLine := 266
    text := tinyStringBodySourceText }

def tinyEscapedStringBodyPin : TinySourcePin :=
  { symbol := "Tiny.escapedString body"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 273
    endLine := 388
    text := tinyEscapedStringBodySourceText }

def tinyNumberBodyPin : TinySourcePin :=
  { symbol := "Tiny.number body"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 417
    endLine := 520
    text := tinyNumberBodySourceText }

def tinyFullSourcePins : List TinySourcePin :=
  [tinySkipWsPin, tinyArrayBodyPin, tinyObjectBodyPin,
    tinyStringBodyPin, tinyEscapedStringBodyPin, tinyNumberBodyPin]

private def tinyFullJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyFullJoinLines xs

private def tinyFullSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then
      some (tinyFullJoinLines seg)
    else none

#eval do
  let needle ← IO.FS.readFile "python/src/zigolean_tiny_ext.zig"
  let lines := needle.splitOn "\n"
  if lines.length < tinySourceLineCount then
    throw (IO.userError
      s!"tiny source line count shrank: {lines.length} < {tinySourceLineCount}")
  for pin in tinyFullSourcePins do
    let src ← IO.FS.readFile pin.path
    match tinyFullSliceText? src pin.startLine pin.endLine with
    | none =>
        throw (IO.userError
          s!"tiny full source pin range missing: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
    | some actual =>
        if actual != pin.text then
          throw (IO.userError
            s!"tiny full source pin text mismatch: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})\n--- expected ---\n{pin.text}\n--- actual ---\n{actual}")
    IO.println s!"tiny full source pin range: {pin.symbol} {pin.path}:{pin.startLine}-{pin.endLine}"
  if tinyFullSourcePins.length ≠ 6 then
    throw (IO.userError
      s!"tiny full source pin count mismatch: {tinyFullSourcePins.length} ≠ 6")
  IO.println s!"tiny full source pins: {tinyFullSourcePins.length} rows match exactly"

theorem tinyFullSourcePins_manifest :
    (tinyFullSourcePins.all (fun p =>
      1 ≤ p.startLine ∧ p.startLine ≤ p.endLine ∧
        p.endLine ≤ tinySourceLineCount) = true) ∧
      tinyFullSourcePins.length = 6 ∧
      tinyFullSourcePins = [tinySkipWsPin, tinyArrayBodyPin, tinyObjectBodyPin,
        tinyStringBodyPin, tinyEscapedStringBodyPin, tinyNumberBodyPin] := by
  refine ⟨by decide, rfl, rfl⟩

#print axioms tinyFromCodesCodePoints_eq_source
#print axioms shippedTinyConstructorOps_spec
#print axioms tinyFullSourcePins_manifest

theorem newDictFromRefsDenotes_of_tiny {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)}
    {r : ApiResult}
    (h : TinyDictFromRefsDenotes S E s slots r t outSlots) :
    newDictFromRefsDenotes S E s slots r t outSlots := by
  unfold TinyDictFromRefsDenotes at h
  unfold newDictFromRefsDenotes
  simpa [TinyDictPairKeys, DictPairKeys] using h

private theorem livePairSlots_cons_local (k v : ObjId)
    (rest : List (ObjId × ObjId)) :
    livePairSlots ((k, v) :: rest) =
      some k :: some v :: livePairSlots rest := by
  unfold livePairSlots
  rw [List.flatMap_cons]
  rfl

private theorem livePairSlots_length_local :
    ∀ pairs : List (ObjId × ObjId),
      (livePairSlots pairs).length = 2 * pairs.length
  | [] => rfl
  | (k, v) :: rest => by
      rw [livePairSlots_cons_local]
      simp only [List.length_cons]
      rw [livePairSlots_length_local rest]
      omega

private theorem tinyDictPairSplit_livePairSlots :
    ∀ pairs : List (ObjId × ObjId),
      tinyDictPairSplit (livePairSlots pairs) = (pairs, [])
  | [] => rfl
  | (k, v) :: rest => by
      rw [livePairSlots_cons_local]
      simp only [tinyDictPairSplit, tinyDictPairSplit_livePairSlots rest]

private theorem tinyDictPairKeysStrB_of_tinyDictPairKeys
    {inv : Invocation} {pairs : List (ObjId × ObjId)}
    (h : TinyDictPairKeys inv pairs) :
    tinyDictPairKeysStrB inv pairs = true := by
  unfold tinyDictPairKeysStrB
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨ck, hlook, sk, hobj⟩ := h p hp
  simp [hlook, hobj]

theorem shippedNewDict_eq_livePairSlots
    (ks : TinyKeyClientState) (pairs : List (ObjId × ObjId))
    (hkeys : TinyDictPairKeys ks.st.inv pairs) :
    shippedNewDict ks (livePairSlots pairs) =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := tinyDictInstall
             (ks.st.inv.alloc (freshObjId ks.st.inv) (.dict []))
             (freshObjId ks.st.inv) pairs,
           items := clearedPairsSlots pairs } }) := by
  unfold shippedNewDict
  dsimp only
  rw [tinyDictPairSplit_livePairSlots]
  have hlen : pairs.length = (livePairSlots pairs).length / 2 := by
    rw [livePairSlots_length_local]
    omega
  have hcond :
      (decide (pairs.length = (livePairSlots pairs).length / 2) &&
          tinyDictPairKeysStrB ks.st.inv pairs) = true := by
    rw [Bool.and_eq_true_iff]
    exact ⟨decide_eq_true hlen,
      tinyDictPairKeysStrB_of_tinyDictPairKeys hkeys⟩
  rw [if_pos hcond]
  simp [clearedSlots]

private theorem tinyDictUpsert_err_eq (s : Invocation) (d k v : ObjId) :
    (s.dictUpsert d k v).err = s.err := by
  unfold Invocation.dictUpsert
  split
  · rename_i e heq
    split
    · rename_i es
      split <;> rfl
    · rfl
  · rfl

theorem tinyDictInstall_err_eq (inv : Invocation) (d : ObjId)
    (pairs : List (ObjId × ObjId)) :
    (tinyDictInstall inv d pairs).err = inv.err := by
  induction pairs generalizing inv with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change (tinyDictInstall
        (((inv.dictUpsert d k v).releaseOne k).releaseOne v) d rest).err =
        inv.err
      rw [ih]
      simp [Invocation.releaseOne, tinyDictUpsert_err_eq]

#print axioms newDictFromRefsDenotes_of_tiny
#print axioms shippedNewDict_eq_livePairSlots
#print axioms tinyDictInstall_err_eq

end Zjson.MemoryBridge
