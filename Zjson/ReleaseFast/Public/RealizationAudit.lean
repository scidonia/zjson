/-
# The `NativeObjectRealization` audit

The extern realization `NativeObjectRealization` says the produced call returns
exactly the source adapter's write image at every input. This module fixes its
exact strength and records what the realization does and does not discharge.

Exact strength. At one input the residual `NativeObjectResidual` is precisely
the source write image at the returned object (`sourceWriteImage_iff_residual`),
the consumer read-back observation at that same object
(`residual_iff_observation`), and the consumer image `NativeObjectImage`
(`residual_iff_image`); the realization is the pointwise form of the residual
and the image (`realization_iff_forall_residual`,
`realization_iff_forall_image`), and `residual_iff_observation` states the
observation form at the same returned object. The
realization's header and offset functions are read off the object
(`canonical_sourceImage`, `realization_canonical`) and are bounded
(`canonical_bounds`), so the two unread header words are fixed residues of the
returned bytes rather than free trust. An object whose extent and record words
are the write model's is byte-identically `objectImage` at its read header words
(`eq_objectImage_of_read`), hence so is an observed object
(`observation_image`).

The assumption is a `def : Prop`, not an axiom and not an `opaque`. Every
theorem that needs it takes it as an explicit hypothesis, so this module adds no
axiom; the theorems are conditional on the named assumption.

The source write sequence. `SourceWriteSequence` is the adapter's three header
bytes above the status byte, the offset word and the allocated object. A
sequence satisfies the read-back observation
(`sourceWriteSequence_observation`), every class of source-written objects is
realized (`objectRealized_of_objectSourceLink`, `sourceWriteLink_realization`),
and the inclusion is strict: an object may set header bits the adapter's
four-byte write cannot (`objectRealized_not_objectSourceLink`).

Rows intended to refine and obligations left as trust. The realization is
intended to refine `ExternalAssumption.abiObjectLayout`, `zigCompilerFidelity`,
`theoremReferenceSplit`, `sourceCheckoutHashes`, `noFallback`,
`externContracts` and `stagingPaddedWindow`, and `BoundaryItem`'s
`stockZigTranscription`, `writerContract`, `cMemoryAbiFidelity`, `noFallback`
and `externBodyTrust`; `auditExternalAssumptions_subset` and
`auditBoundaryItems_subset` record the membership mechanically. Not discharged
here, and therefore trust rather than kernel-checked proof: the C adapter's
header, record and size writes (`tape_abi.c:run_tape_entry`, not in this
checkout; `SourceWriteSequence` is the Lean type a C refinement must inhabit);
the byte bounds on the adapter's reason, found and literal fields; the compiled
call `nativeObject` being the opaque `nativeTapeRun`; the stock-Zig-to-Lean
transcription of the writer's `pushRec` body and of the walk; the compile-time
`TAPE_ABI_ENTRY` selection; the extern bodies' contracts; the padded window's
zero fill; and the source's return and panic behaviour: a status 5 (NO_MEMORY)
result calls `lean_internal_panic_out_of_memory`, `allocFail` returns no
object, and `sourceStatus`/`sourceRecords` are total Lean functions, so
`NativeObjectRealization` — a total statement about `nativeObject bs` — does
not witness a source return. The provenance split behind
`theoremReferenceSplit` is exact: `parseBytes` and `docBytes` are the LeanLLVM
dependency at `dcfcb07491d200cde9179b59e044a0f49a3db722`, while the walk and
staging identity is `89250da2e85080b0c4aaa4a8da87fc96863eea6c`; the
realization mentions neither, so reference-parser correctness remains a
separate theorem.
-/
import Zjson.ReleaseFast.Public.ImageRealization
import Zjson.ReleaseFast.Safety.Boundary
import Zjson.ReleaseFast.Pin.Entry

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Classical
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Safety

noncomputable section

/-! ## Definitions -/

/-- The per-input source write image at a returned object. -/
def SourceWriteImage (bs out : ByteArray) : Prop :=
  ∃ rest offsetWord : Nat, out = sourceImage bs rest offsetWord

/-- The adapter's three header bytes above the status byte, as the header
word's high part `reason | found << 8 | lit << 16`. -/
def AdapterHeaderIndex (reason found lit : Nat) : Nat :=
  reason + 256 * (found + 256 * lit)

/-- A source write sequence at `bs`: the object the adapter allocates and the
header words it writes. -/
structure SourceWriteSequence (bs : ByteArray) where
  out : ByteArray
  reason : Nat
  found : Nat
  lit : Nat
  offset : Nat
  reason_lt : reason < 256
  found_lt : found < 256
  lit_lt : lit < 256
  outEq : out = objectImage bs
    (sourceStatus bs + 256 * AdapterHeaderIndex reason found lit) offset

/-- A class of objects: every input's object is a source image. -/
def ObjectRealized (obj : ByteArray → ByteArray) : Prop :=
  ∃ header offset : ByteArray → Nat,
    ∀ bs : ByteArray, obj bs = sourceImage bs (header bs) (offset bs)

/-- A class of objects: every input's object is written by a source write
sequence. -/
def ObjectSourceLink (obj : ByteArray → ByteArray) : Prop :=
  ∀ bs : ByteArray, ∃ t : SourceWriteSequence bs, t.out = obj bs

/-- The compiled producer returns a source write sequence's object at every
input. -/
def SourceWriteLink : Prop := ObjectSourceLink nativeObject

/-- The header remainder index read off the returned object. -/
def canonicalHeader (bs : ByteArray) : Nat :=
  (readWord (nativeObject bs) 0).toNat / 256

/-- The offset word read off the returned object. -/
def canonicalOffset (bs : ByteArray) : Nat :=
  (readWord (nativeObject bs) 8).toNat

/-- The external assumptions the realization is intended to refine. -/
def auditExternalAssumptions : List ExternalAssumption :=
  [.abiObjectLayout, .zigCompilerFidelity, .theoremReferenceSplit,
   .sourceCheckoutHashes, .noFallback, .externContracts, .stagingPaddedWindow]

/-- The boundary items the realization is intended to refine. -/
def auditBoundaryItems : List BoundaryItem :=
  [.stockZigTranscription, .writerContract, .cMemoryAbiFidelity, .noFallback,
   .externBodyTrust]

/-! ## Private proof helpers -/

private def bytes8 (b : ByteArray) (k : Nat) : List Nat :=
  [ (b.get! (k + 0)).toNat, (b.get! (k + 1)).toNat, (b.get! (k + 2)).toNat,
    (b.get! (k + 3)).toNat, (b.get! (k + 4)).toNat, (b.get! (k + 5)).toNat,
    (b.get! (k + 6)).toNat, (b.get! (k + 7)).toNat ]

private theorem bytes8_length (b : ByteArray) (k : Nat) : (bytes8 b k).length = 8 := by
  simp [bytes8]

private theorem bytes8_lt (b : ByteArray) (k : Nat) :
    ∀ x ∈ bytes8 b k, x < 2 ^ 8 := by
  intro x hx
  simp only [bytes8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h <;>
    subst h <;> simp [UInt8.size, UInt8.toNat_lt_size]

private theorem foldr_lor_eq_add (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ 8) :
    xs.foldr (fun x acc => x ||| (acc <<< 8)) 0 =
      xs.foldr (fun x acc => x + 256 * acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
      simp only [List.foldr_cons]
      have hx : x < 2 ^ 8 := h x (by simp)
      have ht : ∀ y ∈ t, y < 2 ^ 8 := fun y hy => h y (by simp [hy])
      rw [ih ht, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hx]
      rw [Nat.shiftLeft_eq]
      omega

private theorem foldr_add_digit (xs : List Nat) (h : ∀ x ∈ xs, x < 256)
    {t : Nat} (ht : t < xs.length) :
    (xs.foldr (fun x acc => x + 256 * acc) 0) / 256 ^ t % 256 =
      xs.getD t 0 := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons x t' ih =>
      have hx : x < 256 := h x (by simp)
      cases t with
      | zero =>
          simp only [List.foldr_cons, List.getD_cons_zero]
          rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      | succ t =>
          simp only [List.foldr_cons, List.getD_cons_succ]
          rw [Nat.pow_succ]
          rw [Nat.mul_comm (256 ^ t) 256]
          rw [← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left x _ (by decide : 0 < 256)]
          rw [Nat.div_eq_of_lt hx, Nat.zero_add]
          exact ih (fun y hy => h y (by simp [hy])) (by simpa using ht)

private theorem shift_mod_64_8 (x : Nat) (hx : x < 256) : (x <<< 8) % 2 ^ 64 = x <<< 8 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_16 (x : Nat) (hx : x < 256) : (x <<< 16) % 2 ^ 64 = x <<< 16 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 16 = 65536 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_24 (x : Nat) (hx : x < 256) : (x <<< 24) % 2 ^ 64 = x <<< 24 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 24 = 16777216 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_32 (x : Nat) (hx : x < 256) : (x <<< 32) % 2 ^ 64 = x <<< 32 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 32 = 4294967296 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_40 (x : Nat) (hx : x < 256) : (x <<< 40) % 2 ^ 64 = x <<< 40 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 40 = 1099511627776 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_48 (x : Nat) (hx : x < 256) : (x <<< 48) % 2 ^ 64 = x <<< 48 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 48 = 281474976710656 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem shift_mod_64_56 (x : Nat) (hx : x < 256) : (x <<< 56) % 2 ^ 64 = x <<< 56 := by
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 56 = 72057594037927936 from by decide, Nat.mod_eq_of_lt]
  omega

private theorem readWord_toNat_eq_foldr (b : ByteArray) (k : Nat) :
    (readWord b k).toNat =
      (bytes8 b k).foldr (fun x acc => x ||| (acc <<< 8)) 0 := by
  unfold readWord
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.toNat_ofNat, Nat.reduceMod]
  simp only [shift_mod_64_8 _ (by simpa [UInt8.size] using (b.get! (k + 1)).toNat_lt_size),
    shift_mod_64_16 _ (by simpa [UInt8.size] using (b.get! (k + 2)).toNat_lt_size),
    shift_mod_64_24 _ (by simpa [UInt8.size] using (b.get! (k + 3)).toNat_lt_size),
    shift_mod_64_32 _ (by simpa [UInt8.size] using (b.get! (k + 4)).toNat_lt_size),
    shift_mod_64_40 _ (by simpa [UInt8.size] using (b.get! (k + 5)).toNat_lt_size),
    shift_mod_64_48 _ (by simpa [UInt8.size] using (b.get! (k + 6)).toNat_lt_size),
    shift_mod_64_56 _ (by simpa [UInt8.size] using (b.get! (k + 7)).toNat_lt_size)]
  show _ = ([(b.get! (k + 0)).toNat, (b.get! (k + 1)).toNat,
    (b.get! (k + 2)).toNat, (b.get! (k + 3)).toNat, (b.get! (k + 4)).toNat,
    (b.get! (k + 5)).toNat, (b.get! (k + 6)).toNat,
    (b.get! (k + 7)).toNat] : List Nat).foldr (fun x acc => x ||| (acc <<< 8)) 0
  simp only [List.foldr_cons, List.foldr_nil]
  repeat rw [Nat.shiftLeft_or_distrib]
  repeat rw [← Nat.shiftLeft_add]
  simp [Nat.or_assoc, Nat.or_comm]

private theorem readWord_toNat_eq_sum (b : ByteArray) (k : Nat) :
    (readWord b k).toNat =
      (bytes8 b k).foldr (fun x acc => x + 256 * acc) 0 := by
  rw [readWord_toNat_eq_foldr]
  exact foldr_lor_eq_add _ (bytes8_lt b k)

private theorem readWord_digit (b : ByteArray) (k t : Nat) (ht : t < 8) :
    (readWord b k).toNat / 256 ^ t % 256 = (b.get! (k + t)).toNat := by
  rw [readWord_toNat_eq_sum]
  rw [foldr_add_digit (bytes8 b k) (by
    intro x hx
    simpa using bytes8_lt b k x hx) (by rw [bytes8_length]; exact ht)]
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by
    omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordByte_toNat (w j : Nat) :
    (wordByte w j).toNat = (w / 2 ^ (8 * j)) % 256 := by
  simp [wordByte]

private theorem wordBytes_get! (w j : Nat) (hj : j < 8) :
    (wordBytes w).get! j = wordByte w j := by
  rw [wordBytes, ByteArray.get!]
  rw [List.getElem!_toArray]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordBytes_data_getElem (w i : Nat) (hi : i < 8) :
    (wordBytes w).data[i]! = wordByte w i := by
  show (wordBytes w).get! i = wordByte w i
  exact wordBytes_get! w i hi

private theorem mod_two_pow_64_div_mod (w j : Nat) (hj : j < 8) :
    ((w % 2 ^ 64) / 2 ^ (8 * j)) % 256 = (w / 2 ^ (8 * j)) % 256 := by
  have hk : 2 ^ (8 * j) * 2 ^ (64 - 8 * j) = 2 ^ 64 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hdvd : 256 ∣ 2 ^ (64 - 8 * j) := by
    have h : 2 ^ 8 ∣ 2 ^ (64 - 8 * j) := Nat.pow_dvd_pow 2 (by omega)
    simpa [show (256 : Nat) = 2 ^ 8 by decide] using h
  rw [← hk, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ hdvd

private theorem wordByte_mod_two_pow_64 (w j : Nat) (hj : j < 8) :
    wordByte (w % 2 ^ 64) j = wordByte w j := by
  unfold wordByte
  congr 1
  exact mod_two_pow_64_div_mod w j hj

private theorem wordBytes_congr {w w' : Nat}
    (h : ∀ j, j < 8 → wordByte w j = wordByte w' j) :
    wordBytes w = wordBytes w' := by
  unfold wordBytes
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem get!_extract_eight (b : ByteArray) (j : Nat) :
    (b.extract 8 b.size).get! j = b.get! (8 + j) := by
  show (b.extract 8 b.size).data[j]! = b.data[8 + j]!
  rw [ByteArray.data_extract]
  by_cases h : j < (b.data.extract 8 b.size).size
  · have hb : 8 + j < b.size := by
      rw [Array.size_extract, ByteArray.size_data] at h
      rw [Nat.min_eq_left (Nat.le_refl b.size)] at h
      omega
    rw [getElem!_pos (c := b.data.extract 8 b.size) (i := j) h,
      getElem!_pos (c := b.data) (i := 8 + j) hb]
    rw [Array.getElem_extract h]
  · have hb : ¬ 8 + j < b.size := by
      rw [Array.size_extract, ByteArray.size_data] at h
      rw [Nat.min_eq_left (Nat.le_refl b.size)] at h
      omega
    rw [getElem!_neg (c := b.data.extract 8 b.size) (i := j) h,
      getElem!_neg (c := b.data) (i := 8 + j) hb]

private theorem get!_extract_zero_eight (b : ByteArray) (hb : 8 ≤ b.size)
    (j : Nat) (hj : j < 8) :
    (b.extract 0 8).get! j = b.get! j := by
  show (b.extract 0 8).data[j]! = b.data[j]!
  rw [ByteArray.data_extract]
  have h1 : j < (b.data.extract 0 8).size := by
    rw [Array.size_extract, ByteArray.size_data, Nat.min_eq_left hb, Nat.sub_zero]
    exact hj
  have h2 : j < b.size := by omega
  rw [getElem!_pos (c := b.data.extract 0 8) (i := j) h1,
    getElem!_pos (c := b.data) (i := j) h2]
  rw [Array.getElem_extract h1]
  congr 1
  omega

private theorem readWord_congr_get! {b c : ByteArray} {k l : Nat}
    (h : ∀ j, j < 8 → b.get! (k + j) = c.get! (l + j)) :
    readWord b k = readWord c l := by
  unfold readWord
  rw [show b.get! k = c.get! l from h 0 (by decide),
    h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem readWord_extract_zero_eight (b : ByteArray) (hb : 8 ≤ b.size) :
    readWord (b.extract 0 8) 0 = readWord b 0 := by
  apply readWord_congr_get!
  intro j hj
  simpa using get!_extract_zero_eight b hb j hj

private theorem eq_wordBytes_of_size_readWord {c : ByteArray} {w : Nat}
    (hsize : c.size = 8) (hread : readWord c 0 = UInt64.ofNat w) :
    c = wordBytes w := by
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.size_data, ByteArray.size_data, hsize, wordBytes_size]
  · intro i hi1 hi2
    have hi8 : i < 8 := by
      have h := hi2
      rw [ByteArray.size_data, wordBytes_size] at h
      exact h
    rw [← UInt8.toNat_inj]
    have hL : (c.data[i]).toNat = (c.get! i).toNat := by
      show (c.data[i]).toNat = (c.data[i]!).toNat
      rw [getElem!_pos (c := c.data) (i := i) hi1]
    rw [hL, ← getElem!_pos (c := (wordBytes w).data) (i := i) hi2,
      wordBytes_data_getElem w i hi8, wordByte_toNat]
    have hdigit := readWord_digit c 0 i hi8
    have h1 : (c.get! i).toNat = (readWord c 0).toNat / 256 ^ i % 256 := by
      simpa using hdigit.symm
    rw [h1, hread, UInt64.toNat_ofNat']
    have hpow : (256 : Nat) ^ i = 2 ^ (8 * i) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [hpow]
    exact mod_two_pow_64_div_mod w i hi8

private theorem writeWords_eq_append (b : ByteArray) (ws : List Nat) :
    writeWords b ws = b ++ writeWords ByteArray.empty ws := by
  induction ws generalizing b with
  | nil => simp [writeWords]
  | cons w ws ih =>
      simp only [writeWords]
      rw [ih (writeWord b w), ih (writeWord ByteArray.empty w)]
      simp [writeWord, ByteArray.append_assoc]

private theorem status_add_mul_mod_two_pow_64_aux (bs : ByteArray) (r : Nat) :
    (sourceStatus bs + 256 * r) % 2 ^ 64 = sourceStatus bs + 256 * (r % 2 ^ 56) := by
  have ht : sourceStatus bs + 256 * (r % 2 ^ 56) < 2 ^ 64 := by
    have hs := sourceStatus_lt_256 bs
    have hr : r % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
    have hp : 256 * 2 ^ 56 = 2 ^ 64 := by decide
    omega
  have hdecomp : sourceStatus bs + 256 * r =
      (sourceStatus bs + 256 * (r % 2 ^ 56)) + 2 ^ 64 * (r / 2 ^ 56) := by
    have h := Nat.mod_add_div r (2 ^ 56)
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-! ## Arithmetic and byte helpers -/

theorem uInt64_and_255_toNat (x : UInt64) :
    (x &&& (255 : UInt64)).toNat = x.toNat % 256 := by
  rw [UInt64.toNat_and]
  have h255 : (255 : UInt64).toNat = 255 := by decide
  rw [h255, show (255 : Nat) = 2 ^ 8 - 1 from by decide]
  rw [Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 8 = 256 from by decide]

theorem wordBytes_mod_two_pow_64 (w : Nat) : wordBytes (w % 2 ^ 64) = wordBytes w :=
  wordBytes_congr (fun j hj => wordByte_mod_two_pow_64 w j hj)

theorem wordBytes_add_two_pow_64_mul (w k : Nat) :
    wordBytes (w + 2 ^ 64 * k) = wordBytes w := by
  rw [← wordBytes_mod_two_pow_64 (w + 2 ^ 64 * k), Nat.add_mul_mod_self_left,
    wordBytes_mod_two_pow_64]

theorem objectImage_congr_wordBytes {bs : ByteArray} {h0 h0' h1 h1' : Nat}
    (e0 : wordBytes h0 = wordBytes h0') (e1 : wordBytes h1 = wordBytes h1') :
    objectImage bs h0 h1 = objectImage bs h0' h1' := by
  simp only [objectImage]
  have h0w : writeWord ByteArray.empty h0 = writeWord ByteArray.empty h0' := by
    simp [writeWord, e0]
  simp only [writeWords]
  rw [h0w]
  simp [writeWord, e1]

theorem sourceImage_index_mod (bs : ByteArray) (rest offsetWord : Nat) :
    sourceImage bs (rest % 2 ^ 56) (offsetWord % 2 ^ 64) =
      sourceImage bs rest offsetWord := by
  simp only [sourceImage]
  apply objectImage_congr_wordBytes
  · rw [← status_add_mul_mod_two_pow_64_aux]
    exact wordBytes_mod_two_pow_64 _
  · exact wordBytes_mod_two_pow_64 _

theorem sourceStatus_add_mul_mod_two_pow_64 (bs : ByteArray) (r : Nat) :
    (sourceStatus bs + 256 * r) % 2 ^ 64 = sourceStatus bs + 256 * (r % 2 ^ 56) := by
  exact status_add_mul_mod_two_pow_64_aux bs r

theorem objectImage_readWord_one (bs : ByteArray) (h0 h1 : Nat) :
    readWord (objectImage bs h0 h1) 8 = UInt64.ofNat h1 := by
  simp only [objectImage]
  have hi : (1 : Nat) < (h0 :: h1 :: sourceRecords bs).length := by simp
  simpa using readWord_writeWords (b := ByteArray.empty)
    (ws := h0 :: h1 :: sourceRecords bs) (i := 1) hi

theorem sourceImage_index_inj {bs : ByteArray} {rest rest' offsetWord offsetWord' : Nat}
    (h : sourceImage bs rest offsetWord = sourceImage bs rest' offsetWord') :
    rest % 2 ^ 56 = rest' % 2 ^ 56 ∧ offsetWord % 2 ^ 64 = offsetWord' % 2 ^ 64 := by
  have h0 := congrArg (fun o => readWord o 0) h
  have h8 := congrArg (fun o => readWord o 8) h
  simp only [sourceImage] at h0 h8
  simp only [objectImage_readWord_zero] at h0
  simp only [objectImage_readWord_one] at h8
  have h0' := congrArg UInt64.toNat h0
  have h8' := congrArg UInt64.toNat h8
  simp only [UInt64.toNat_ofNat'] at h0' h8'
  simp only [sourceStatus_add_mul_mod_two_pow_64] at h0'
  exact ⟨by omega, h8'⟩

theorem adapterHeaderIndex_lt {reason found lit : Nat} (hr : reason < 256)
    (hf : found < 256) (hl : lit < 256) :
    AdapterHeaderIndex reason found lit < 2 ^ 24 := by
  unfold AdapterHeaderIndex
  omega

/-! ## Read-back to byte reconstruction -/

theorem byteArray_eq_empty_of_size_eq_zero {b : ByteArray} (h : b.size = 0) :
    b = ByteArray.empty := by
  apply ByteArray.ext
  exact Array.eq_empty_of_size_eq_zero h

theorem readWord_toNat_digit {b : ByteArray} {k j : Nat} (hj : j < 8) :
    ((readWord b k).toNat / 2 ^ (8 * j)) % 256 = (b.get! (k + j)).toNat := by
  rw [show (2 : Nat) ^ (8 * j) = 256 ^ j by
    rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]]
  exact readWord_digit b k j hj

theorem extract_zero_append_extract (b : ByteArray) (k : Nat) (hk : k ≤ b.size) :
    b.extract 0 k ++ b.extract k b.size = b := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right hk, ByteArray.extract_zero_size]

theorem readWord_extract_eight (b : ByteArray) (i : Nat) :
    readWord (b.extract 8 b.size) (8 * i) = readWord b (8 * (i + 1)) := by
  apply readWord_congr_get!
  intro j hj
  rw [get!_extract_eight]
  congr 1
  omega

theorem eq_writeWords_of_readWord {b : ByteArray} {ws : List Nat}
    (hsize : b.size = 8 * ws.length)
    (hword : ∀ i, i < ws.length → readWord b (8 * i) = UInt64.ofNat (ws.getD i 0)) :
    b = writeWords ByteArray.empty ws := by
  induction ws generalizing b with
  | nil =>
      rw [show b = ByteArray.empty from byteArray_eq_empty_of_size_eq_zero (by simpa using hsize)]
      rfl
  | cons w ws ih =>
      have hb8 : 8 ≤ b.size := by
        have h := hsize
        simp only [List.length_cons] at h
        omega
      have hsplit : b.extract 0 8 ++ b.extract 8 b.size = b := by
        rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
          Nat.max_eq_right hb8, ByteArray.extract_zero_size]
      have hcsize : (b.extract 0 8).size = 8 := by
        rw [ByteArray.size_extract, Nat.min_eq_left hb8, Nat.sub_zero]
      have hcread : readWord (b.extract 0 8) 0 = UInt64.ofNat w := by
        rw [readWord_extract_zero_eight b hb8]
        simpa using hword 0 (by simp)
      have hc : b.extract 0 8 = wordBytes w :=
        eq_wordBytes_of_size_readWord hcsize hcread
      have hdsize : (b.extract 8 b.size).size = 8 * ws.length := by
        rw [ByteArray.size_extract, Nat.min_self]
        have h := hsize
        simp only [List.length_cons] at h
        omega
      have hdread : ∀ i, i < ws.length →
          readWord (b.extract 8 b.size) (8 * i) = UInt64.ofNat (ws.getD i 0) := by
        intro i hi
        rw [readWord_extract_eight]
        have h := hword (i + 1) (by simp; omega)
        simpa [List.getD_cons_succ] using h
      have hd : b.extract 8 b.size = writeWords ByteArray.empty ws := ih hdsize hdread
      rw [← hsplit, hc, hd]
      have hww : writeWords ByteArray.empty (w :: ws) =
          wordBytes w ++ writeWords ByteArray.empty ws := by
        rw [show writeWords ByteArray.empty (w :: ws) =
          writeWords (writeWord ByteArray.empty w) ws from rfl]
        rw [writeWords_eq_append, writeWord, ByteArray.empty_append]
      rw [hww]

theorem eq_objectImage_of_read {bs out : ByteArray} {m : Nat} {ws : List Nat}
    (hsize : out.size = 16 + 8 * m) (hlen : ws.length = m)
    (hsrc : sourceRecords bs = ws)
    (hrec : ∀ i, i < m → readWord out (recordOffset i) = UInt64.ofNat (ws.getD i 0)) :
    out = objectImage bs ((readWord out 0).toNat) ((readWord out 8).toNat) := by
  have hlen2 : ((readWord out 0).toNat :: (readWord out 8).toNat :: ws).length = m + 2 := by
    simp [hlen]
  have hsize' : out.size =
      8 * ((readWord out 0).toNat :: (readWord out 8).toNat :: ws).length := by
    rw [hlen2]
    omega
  have hread : ∀ i, i < ((readWord out 0).toNat :: (readWord out 8).toNat :: ws).length →
      readWord out (8 * i) =
        UInt64.ofNat (((readWord out 0).toNat :: (readWord out 8).toNat :: ws).getD i 0) := by
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
        cases i with
        | zero => simp
        | succ j =>
            have hj : j < m := by
              have h := hi
              simp only [List.length_cons] at h
              omega
            simp only [List.getD_cons_succ]
            rw [show 8 * Nat.succ (Nat.succ j) = recordOffset j by
              unfold recordOffset
              omega]
            exact hrec j hj
  have hr := eq_writeWords_of_readWord (b := out)
    (ws := (readWord out 0).toNat :: (readWord out 8).toNat :: ws) hsize' hread
  calc out = writeWords ByteArray.empty
        ((readWord out 0).toNat :: (readWord out 8).toNat :: ws) := hr
    _ = objectImage bs ((readWord out 0).toNat) ((readWord out 8).toNat) := by
        simp only [objectImage]
        rw [hsrc]

theorem observation_image {bs out : ByteArray} (h : SourceWriteObservation bs out) :
    ∃ h0 h1 : Nat, h0 % 256 = sourceStatus bs ∧ out = objectImage bs h0 h1 := by
  refine ⟨(readWord out 0).toNat, (readWord out 8).toNat, ?_, ?_⟩
  · rw [← uInt64_and_255_toNat, h.status]
  · exact eq_objectImage_of_read h.extent h.count_eq.symm rfl
      (fun i hi => h.record i (by rw [← h.count_eq]; exact hi))

/-! ## Exact strength of the realization -/

theorem sourceWriteImage_iff_residual (bs : ByteArray) :
    NativeObjectResidual bs ↔ SourceWriteImage bs (nativeObject bs) := by
  constructor
  · rintro ⟨rest, offsetWord, hout⟩
    exact ⟨rest, offsetWord, hout⟩
  · rintro ⟨rest, offsetWord, hout⟩
    exact ⟨rest, offsetWord, hout⟩

theorem residual_of_image {bs : ByteArray} (h : NativeObjectImage bs) :
    NativeObjectResidual bs := by
  obtain ⟨h0, h1, hstat, hout⟩ := h
  have hh : h0 = sourceStatus bs + 256 * (h0 / 256) := by
    have h := Nat.mod_add_div h0 256
    omega
  refine ⟨h0 / 256, h1, ?_⟩
  rw [hout]
  simp only [sourceImage]
  rw [← hh]

theorem residual_iff_image (bs : ByteArray) :
    NativeObjectResidual bs ↔ NativeObjectImage bs := by
  exact ⟨NativeObjectImage_of_residual, residual_of_image⟩

theorem realization_iff_forall_residual :
    NativeObjectRealization ↔ ∀ bs : ByteArray, NativeObjectResidual bs := by
  constructor
  · intro h bs
    exact NativeObjectResidual_of_realization h bs
  · intro hpt
    let f : ByteArray → Nat := fun bs => Classical.choose (hpt bs)
    have hf : ∀ bs : ByteArray, ∃ off : Nat,
        nativeObject bs = sourceImage bs (f bs) off := fun bs =>
      Classical.choose_spec (hpt bs)
    let g : ByteArray → Nat := fun bs => Classical.choose (hf bs)
    have hg : ∀ bs : ByteArray, nativeObject bs = sourceImage bs (f bs) (g bs) :=
      fun bs => Classical.choose_spec (hf bs)
    exact ⟨f, g, hg⟩

theorem realization_iff_forall_image :
    NativeObjectRealization ↔ ∀ bs : ByteArray, NativeObjectImage bs := by
  constructor
  · intro h bs
    exact NativeObjectImage_of_realization h bs
  · intro h
    exact realization_iff_forall_residual.mpr (fun bs => residual_of_image (h bs))

theorem residual_iff_observation (bs : ByteArray) :
    NativeObjectResidual bs ↔ SourceWriteObservation bs (nativeObject bs) := by
  constructor
  · rintro ⟨rest, offsetWord, hout⟩
    rw [hout]
    exact sourceImage_observation bs rest offsetWord
  · intro hobs
    obtain ⟨h0, h1, hstat, hout⟩ := observation_image hobs
    have hh : h0 = sourceStatus bs + 256 * (h0 / 256) := by
      have h := Nat.mod_add_div h0 256
      omega
    refine ⟨h0 / 256, h1, ?_⟩
    rw [hout]
    simp only [sourceImage]
    rw [← hh]

theorem canonical_sourceImage {bs : ByteArray}
    (h : SourceWriteObservation bs (nativeObject bs)) :
    nativeObject bs = sourceImage bs (canonicalHeader bs) (canonicalOffset bs) := by
  obtain ⟨h0, h1, hstat, hout⟩ := observation_image h
  have hread0 : readWord (nativeObject bs) 0 = UInt64.ofNat h0 := by
    rw [hout]
    exact objectImage_readWord_zero bs h0 h1
  have hread8 : readWord (nativeObject bs) 8 = UInt64.ofNat h1 := by
    rw [hout]
    exact objectImage_readWord_one bs h0 h1
  have hch : canonicalHeader bs = (h0 / 256) % 2 ^ 56 := by
    unfold canonicalHeader
    rw [hread0, UInt64.toNat_ofNat', show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by decide,
      Nat.mod_mul_right_div_self]
  have hco : canonicalOffset bs = h1 % 2 ^ 64 := by
    unfold canonicalOffset
    rw [hread8, UInt64.toNat_ofNat']
  have hh : h0 = sourceStatus bs + 256 * (h0 / 256) := by
    have h := Nat.mod_add_div h0 256
    omega
  rw [hch, hco, sourceImage_index_mod, hout]
  simp only [sourceImage]
  rw [← hh]

theorem canonical_bounds (bs : ByteArray) :
    canonicalHeader bs < 2 ^ 56 ∧ canonicalOffset bs < 2 ^ 64 := by
  constructor
  · unfold canonicalHeader
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256),
      show (2 : Nat) ^ 56 * 256 = 2 ^ 64 by decide]
    exact UInt64.toNat_lt_size _
  · unfold canonicalOffset
    exact UInt64.toNat_lt_size _

theorem realization_canonical (h : NativeObjectRealization) :
    ∃ header offset : ByteArray → Nat,
      (∀ bs : ByteArray, header bs = canonicalHeader bs) ∧
      (∀ bs : ByteArray, offset bs = canonicalOffset bs) ∧
      ∀ bs : ByteArray, nativeObject bs = sourceImage bs (header bs) (offset bs) := by
  refine ⟨canonicalHeader, canonicalOffset, fun _ => rfl, fun _ => rfl, fun bs => ?_⟩
  exact canonical_sourceImage (SourceWriteObservation_of_realization h bs)

/-! ## The source write link -/

theorem sourceWriteSequence_observation {bs : ByteArray} (t : SourceWriteSequence bs) :
    SourceWriteObservation bs t.out := by
  rw [t.outEq]
  exact sourceImage_observation bs (AdapterHeaderIndex t.reason t.found t.lit) t.offset

theorem objectRealized_of_objectSourceLink {obj : ByteArray → ByteArray}
    (h : ObjectSourceLink obj) : ObjectRealized obj := by
  have ht : ∀ bs : ByteArray, ∃ t : SourceWriteSequence bs, t.out = obj bs := h
  let t : ∀ bs : ByteArray, SourceWriteSequence bs := fun bs => Classical.choose (ht bs)
  have ht' : ∀ bs : ByteArray, (t bs).out = obj bs := fun bs =>
    Classical.choose_spec (ht bs)
  refine ⟨fun bs => AdapterHeaderIndex (t bs).reason (t bs).found (t bs).lit,
    fun bs => (t bs).offset, fun bs => ?_⟩
  rw [← ht' bs, (t bs).outEq]
  simp only [sourceImage]

theorem sourceWriteLink_realization (h : SourceWriteLink) : NativeObjectRealization := by
  exact objectRealized_of_objectSourceLink h

theorem objectRealized_not_objectSourceLink :
    ∃ obj : ByteArray → ByteArray, ObjectRealized obj ∧ ¬ ObjectSourceLink obj := by
  refine ⟨fun bs => sourceImage bs (2 ^ 24) 0,
    ⟨fun _ => 2 ^ 24, fun _ => 0, fun _ => rfl⟩, ?_⟩
  intro h
  obtain ⟨t, ht⟩ := h ByteArray.empty
  have hsrc : sourceImage ByteArray.empty (AdapterHeaderIndex t.reason t.found t.lit) t.offset
      = sourceImage ByteArray.empty (2 ^ 24) 0 := t.outEq.symm.trans ht
  have hinj := sourceImage_index_inj hsrc
  have hlt : AdapterHeaderIndex t.reason t.found t.lit < 2 ^ 24 :=
    adapterHeaderIndex_lt t.reason_lt t.found_lt t.lit_lt
  have hmod : AdapterHeaderIndex t.reason t.found t.lit % 2 ^ 56 = 2 ^ 24 % 2 ^ 56 := hinj.1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at hmod
  omega

/-! ## Trust-row census -/

theorem auditExternalAssumptions_subset :
    auditExternalAssumptions.all (fun a => decide (a ∈ externalAssumptions)) = true := by
  decide

theorem auditBoundaryItems_subset :
    auditBoundaryItems.all (fun b => decide (b ∈ boundaryItems)) = true := by
  decide

/-! ## Axiom census -/

#print axioms NativeObjectRealization
#print axioms NativeObjectResidual
#print axioms SourceWriteSequence
#print axioms SourceWriteLink
#print axioms canonicalHeader
#print axioms canonicalOffset

#print axioms uInt64_and_255_toNat
#print axioms wordBytes_mod_two_pow_64
#print axioms wordBytes_add_two_pow_64_mul
#print axioms objectImage_congr_wordBytes
#print axioms sourceImage_index_mod
#print axioms sourceStatus_add_mul_mod_two_pow_64
#print axioms objectImage_readWord_one
#print axioms sourceImage_index_inj
#print axioms adapterHeaderIndex_lt
#print axioms byteArray_eq_empty_of_size_eq_zero
#print axioms readWord_toNat_digit
#print axioms extract_zero_append_extract
#print axioms readWord_extract_eight
#print axioms eq_writeWords_of_readWord
#print axioms eq_objectImage_of_read
#print axioms observation_image
#print axioms sourceWriteImage_iff_residual
#print axioms residual_of_image
#print axioms residual_iff_image
#print axioms realization_iff_forall_residual
#print axioms realization_iff_forall_image
#print axioms residual_iff_observation
#print axioms canonical_sourceImage
#print axioms canonical_bounds
#print axioms realization_canonical
#print axioms sourceWriteSequence_observation
#print axioms objectRealized_of_objectSourceLink
#print axioms sourceWriteLink_realization
#print axioms objectRealized_not_objectSourceLink
#print axioms auditExternalAssumptions_subset
#print axioms auditBoundaryItems_subset

end

end Zjson.ReleaseFast.Public
