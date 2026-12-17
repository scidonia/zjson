/-
# The source write observation for the produced execution

This module states the source side of the pinned producer's returned object: the
status word the adapter selects from the walk's branch (`tape_flat.c:557-590`),
the record words the walk emitted, and the `16 + 8 * count` extent the adapter
sets (`tape_abi.c:143-147`). It models the write as contiguous little-endian
eight-byte records and proves the arbitrary-index read-back invariant: after
appending words, record `i` decodes to `ws[i]`, earlier bytes are framed, and
the size grows by eight per word.

Everything except the single byte-level producer/ABI equality
`NativeObjectImage` is proved here. That row bundles the C adapter's layout and
size write, the compiled walk's record write sequence agreeing with the model
tape, and `lean_sarray_set_size`; it cannot be discharged while
`nativeTapeRun` is opaque (`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean`).

This module also holds the old writer row `WriteObservation` and its two
expressions `producedStatus` (whose staged branch is `if ModelAccepts st then 0
else 1`) and `producedRecords`, moved here from `StatusOutput` so that
`StatusOutput` can import this module for the write observation instead of the
two modules importing each other. The source writes 3 at a depth-limit refusal,
so `producedStatus` and the source branch's status disagree at a reachable limit
branch; this module proves the source branch's status and the disagreement
rather than restating the old equality. The source-side reachability fact
`sourceStatus_reachable` lives in `StatusOutput`, the module that consumes the
staging outcomes it is stated over.
-/
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.WalkRepair
import Zjson.ReleaseFast.Public.WalkShape
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.ModelFull.Depth
import Zjson.ReleaseFast.Boundary.Refusal
import Zjson.ReleaseFast.Staging.Branch

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Classical
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Agreement
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary

noncomputable section

/-! ## Frozen definitions -/

/-- The producer's public status word at an input, read from the same produced
execution the returned object comes from. Every non-success branch is nonzero;
the staged branch is zero exactly on model acceptance. -/
noncomputable def producedStatus (bs : ByteArray) : Nat :=
  match (producedExecution bs).staging with
  | .adapterInputTooLong _ => 2
  | .byteOrderMark => 1
  | .badUtf8 _ => 1
  | .staged st => if h : ModelAccepts st then 0 else 1
  | _ => 1

/-- The record words the produced object carries: the staged walk's tape on model
acceptance, and none otherwise. -/
noncomputable def producedRecords (bs : ByteArray) : List Nat :=
  match (producedExecution bs).staging with
  | .staged st => if h : ModelAccepts st then (stagedWalk st).state.tape else []
  | _ => []

/-- The single remaining writer/ABI trust at `bs`: the object's status word is
`producedStatus`, a zero status sizes the object at one eight-byte record per
`producedRecords` entry, and record `i` is the writer's `UInt64.ofNat` of the
`i`-th entry. This is `BoundaryItem.writerContract` /
`ExternalAssumption.abiObjectLayout`. -/
structure WriteObservation (bs : ByteArray) : Prop where
  status : (readWord (nativeObject bs) 0 &&& 0xFF).toNat = producedStatus bs
  extent : producedStatus bs = 0 →
    (nativeObject bs).size = 16 + 8 * (producedRecords bs).length
  record : ∀ i, i < (producedRecords bs).length →
    readWord (nativeObject bs) (recordOffset i) =
      UInt64.ofNat ((producedRecords bs).getD i 0)

/-- The pinned adapter's status word for a staged payload, read off the walk's
result, error reason and refusal the way `tape_flat.c:557-590` writes it. -/
def stagedSourceStatus (st : Staged) : Nat :=
  match (pinnedWalk st).res with
  | .ok => 0
  | .invalid => 1
  | .limit =>
      match (pinnedWalk st).state.error with
      | some e => if e.reason = LoadsReason.depthExceeded then 3 else 4
      | none => 4
  | .aborted =>
      match (pinnedWalk st).state.refusal with
      | some r => if r.reason = 0 then 4 else 1
      | none => 4

/-- The source status word of the produced execution's branch.  The four panic
branches carry 5 and the capacity fallback 4 so the function is total and
mirrors the adapter's word; the produced execution never takes them. -/
def sourceStatus (bs : ByteArray) : Nat :=
  match (producedExecution bs).staging with
  | .adapterInputTooLong _ => 2
  | .adapterCapGuard => 5
  | .adapterNoMemory => 5
  | .capacityFallback => 4
  | .stagingInputTooLong _ => 2
  | .byteOrderMark => 1
  | .badUtf8 _ => 1
  | .allocOverflow => 5
  | .allocFail => 5
  | .staged st => stagedSourceStatus st

/-- The record words the source's walk emitted on acceptance; empty otherwise. -/
def sourceRecords (bs : ByteArray) : List Nat :=
  match (producedExecution bs).staging with
  | .staged st => if (pinnedWalk st).res = LoadsResult.ok then (pinnedWalk st).state.tape else []
  | _ => []

/-- The source's record count: the walk's count on acceptance and zero on every
refusal branch (`tape_flat.c:315-320,558-559`). -/
def sourceCount (bs : ByteArray) : Nat :=
  match (producedExecution bs).staging with
  | .staged st => if (pinnedWalk st).res = LoadsResult.ok then (pinnedWalk st).state.count else 0
  | _ => 0

/-- Byte `j` of the little-endian encoding of `w`. -/
def wordByte (w j : Nat) : UInt8 := UInt8.ofNat ((w / 2 ^ (8 * j)) % 256)

/-- The eight little-endian bytes of `w`. -/
def wordBytes (w : Nat) : ByteArray :=
  [wordByte w 0, wordByte w 1, wordByte w 2, wordByte w 3,
   wordByte w 4, wordByte w 5, wordByte w 6, wordByte w 7].toByteArray

/-- Append one record word at the end of `b`. -/
def writeWord (b : ByteArray) (w : Nat) : ByteArray := b ++ wordBytes w

/-- Append a word sequence, one eight-byte record per word. -/
def writeWords (b : ByteArray) (ws : List Nat) : ByteArray :=
  match ws with
  | [] => b
  | w :: ws => writeWords (writeWord b w) ws

/-- The byte image the adapter writes: two header words and one record per
emitted word. -/
def objectImage (bs : ByteArray) (h0 h1 : Nat) : ByteArray :=
  writeWords ByteArray.empty (h0 :: h1 :: sourceRecords bs)

/-- The single ABI/producer realization row: the returned object is the write
image, with the status byte in the header word's low byte.  The remaining
header bits (reason, found, literal, offset) are not read by this contract. -/
def NativeObjectImage (bs : ByteArray) : Prop :=
  ∃ h0 h1 : Nat, h0 % 256 = sourceStatus bs ∧ nativeObject bs = objectImage bs h0 h1

/-- The source-derived write observation at one returned object. -/
structure SourceWriteObservation (bs : ByteArray) (out : ByteArray) : Prop where
  status : (readWord out 0 &&& 0xFF).toNat = sourceStatus bs
  extent : out.size = 16 + 8 * sourceCount bs
  count_eq : sourceCount bs = (sourceRecords bs).length
  record : ∀ i, i < (sourceRecords bs).length →
    readWord out (recordOffset i) = UInt64.ofNat ((sourceRecords bs).getD i 0)

/-! ## F1 — the staged status branches -/

theorem stagedWalk_limit_error (st : Staged) (h : (stagedWalk st).res = LoadsResult.limit) :
    ∃ off : Nat,
      (stagedWalk st).state.error =
        some ⟨LoadsResult.limit, LoadsReason.depthExceeded, off⟩ := by
  obtain ⟨off, -, hrej⟩ :=
    walk_limit_reject (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st) (by simpa [stagedWalk] using h)
  obtain ⟨herr, -, -, -⟩ := hrej
  exact ⟨off, by simpa [stagedWalk] using herr⟩

theorem stagedSourceStatus_ok {st : Staged} (h : (pinnedWalk st).res = LoadsResult.ok) :
    stagedSourceStatus st = 0 := by
  simp [stagedSourceStatus, h]

theorem stagedSourceStatus_invalid {st : Staged}
    (h : (pinnedWalk st).res = LoadsResult.invalid) :
    stagedSourceStatus st = 1 := by
  simp [stagedSourceStatus, h]

theorem stagedSourceStatus_limit {st : Staged}
    (h : (pinnedWalk st).res = LoadsResult.limit) :
    stagedSourceStatus st = 3 := by
  obtain ⟨off, herr⟩ := pinnedWalk_limit_error (st := st) h
  simp [stagedSourceStatus, h, herr]

/-- The staged status word is zero only on an accepting walk. -/
private theorem stagedSourceStatus_ne_zero {st : Staged}
    (h : (pinnedWalk st).res ≠ LoadsResult.ok) :
    stagedSourceStatus st ≠ 0 := by
  intro h0
  unfold stagedSourceStatus at h0
  split at h0
  · rename_i heq
    exact h heq
  · omega
  · split at h0 <;> (try split at h0) <;> omega
  · split at h0 <;> (try split at h0) <;> omega

/-- The staged status word is zero exactly on an accepting walk. -/
theorem stagedSourceStatus_eq_zero_iff (st : Staged) :
    stagedSourceStatus st = 0 ↔ (pinnedWalk st).res = LoadsResult.ok := by
  constructor
  · intro h0
    refine Classical.byContradiction ?_
    intro h
    exact stagedSourceStatus_ne_zero h h0
  · intro h
    exact stagedSourceStatus_ok h

/-! ## F2 — the source status branches and non-zero status on refusal -/

theorem sourceStatus_staged {bs : ByteArray} {st : Staged}
    (h : (producedExecution bs).staging = StageOutcome.staged st) :
    sourceStatus bs = stagedSourceStatus st := by
  simp [sourceStatus, h]

theorem sourceStatus_adapterInputTooLong {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = StageOutcome.adapterInputTooLong off) :
    sourceStatus bs = 2 := by
  simp [sourceStatus, h]

theorem sourceStatus_byteOrderMark {bs : ByteArray}
    (h : (producedExecution bs).staging = StageOutcome.byteOrderMark) :
    sourceStatus bs = 1 := by
  simp [sourceStatus, h]

theorem sourceStatus_badUtf8 {bs : ByteArray} {off : Nat}
    (h : (producedExecution bs).staging = StageOutcome.badUtf8 off) :
    sourceStatus bs = 1 := by
  simp [sourceStatus, h]

theorem sourceStatus_ne_zero_of_staged_refuses {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = StageOutcome.staged st)
    (hres : (pinnedWalk st).res ≠ LoadsResult.ok) :
    sourceStatus bs ≠ 0 := by
  rw [sourceStatus_staged hst]
  exact stagedSourceStatus_ne_zero hres

/-! ## F3 — the success count and the count/records length -/

/-- A successful root walk finalizes with the emitted tape's length as its
count (`ModelFull/GapTrailing.lean:52-58`). -/
private theorem walkFull_ok_count (i : EntryInput) (s : PhaseState)
    (h : (walkFull i s).res = LoadsResult.ok) :
    (walkFull i s).state.count = (walkFull i s).state.tape.length := by
  simp only [walkFull, rootCheck] at h ⊢
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at h ⊢
    by_cases hn :
        epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k < i.base.n
    · rw [if_pos hn] at h
      simp [invOut] at h
    · rw [if_neg hn]
      simp [okOut]
  · rw [if_neg hr] at h
    exact absurd h hr

theorem stagedWalk_ok_count (st : Staged) (h : (stagedWalk st).res = LoadsResult.ok) :
    (stagedWalk st).state.count = (stagedWalk st).state.tape.length := by
  exact walkFull_ok_count (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
    (stagedState st) (by simpa [stagedWalk] using h)

theorem pinnedWalk_ok_count (st : Staged) (h : (pinnedWalk st).res = LoadsResult.ok) :
    (pinnedWalk st).state.count = (pinnedWalk st).state.tape.length := by
  have heq := pinnedWalk_eq_stagedWalk_of_not_aborted (by rw [h]; simp)
  have h' : (stagedWalk st).res = LoadsResult.ok := by rwa [heq] at h
  rw [heq]
  exact stagedWalk_ok_count st h'

theorem sourceCount_eq_length (bs : ByteArray) :
    sourceCount bs = (sourceRecords bs).length := by
  cases hstg : (producedExecution bs).staging with
  | staged st =>
      by_cases h : (pinnedWalk st).res = LoadsResult.ok
      · simp only [sourceCount, sourceRecords, hstg, h, if_pos]
        exact pinnedWalk_ok_count st h
      · simp [sourceCount, sourceRecords, hstg, h]
  | adapterInputTooLong off => simp [sourceCount, sourceRecords, hstg]
  | adapterCapGuard => simp [sourceCount, sourceRecords, hstg]
  | adapterNoMemory => simp [sourceCount, sourceRecords, hstg]
  | capacityFallback => simp [sourceCount, sourceRecords, hstg]
  | stagingInputTooLong off => simp [sourceCount, sourceRecords, hstg]
  | byteOrderMark => simp [sourceCount, sourceRecords, hstg]
  | badUtf8 off => simp [sourceCount, sourceRecords, hstg]
  | allocOverflow => simp [sourceCount, sourceRecords, hstg]
  | allocFail => simp [sourceCount, sourceRecords, hstg]

/-! ## F4 — the write model's sizes -/

theorem wordBytes_size (w : Nat) : (wordBytes w).size = 8 := by
  simp [wordBytes]

theorem writeWord_size (b : ByteArray) (w : Nat) : (writeWord b w).size = b.size + 8 := by
  simp [writeWord, wordBytes_size]

theorem writeWords_size (b : ByteArray) (ws : List Nat) :
    (writeWords b ws).size = b.size + 8 * ws.length := by
  induction ws generalizing b with
  | nil => simp [writeWords]
  | cons w ws ih =>
      simp only [writeWords, List.length_cons]
      rw [ih (b := writeWord b w), writeWord_size]
      omega

theorem objectImage_size (bs : ByteArray) (h0 h1 : Nat) :
    (objectImage bs h0 h1).size = 16 + 8 * (sourceRecords bs).length := by
  simp only [objectImage]
  rw [writeWords_size]
  simp [List.length_cons]
  omega

/-! ## F5 — the little-endian read-back invariant -/

private theorem wordByte_toNat (w j : Nat) :
    (wordByte w j).toNat = (w / 2 ^ (8 * j)) % 256 := by
  simp [wordByte]

private theorem wordBytes_get (w j : Nat) (hj : j < 8) :
    (wordBytes w).get! j = wordByte w j := by
  rw [wordBytes, ByteArray.get!]
  rw [List.getElem!_toArray]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def digits8 (w : Nat) : List Nat :=
  [w % 256, (w / 256) % 256, (w / 256 ^ 2) % 256, (w / 256 ^ 3) % 256,
   (w / 256 ^ 4) % 256, (w / 256 ^ 5) % 256, (w / 256 ^ 6) % 256,
   (w / 256 ^ 7) % 256]

private theorem foldr_lor_eq_add (bs : List Nat) (h : ∀ b ∈ bs, b < 2 ^ 8) :
    bs.foldr (fun b acc => b ||| (acc <<< 8)) 0 =
      bs.foldr (fun b acc => b + 256 * acc) 0 := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
      simp only [List.foldr_cons]
      have hb : b < 2 ^ 8 := h b (by simp)
      have ht : ∀ x ∈ t, x < 2 ^ 8 := fun x hx => h x (by simp [hx])
      rw [ih ht, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb]
      rw [Nat.shiftLeft_eq]
      omega

private theorem digits8_foldr (w : Nat) :
    (digits8 w).foldr (fun b acc => b + 256 * acc) 0 = w % 2 ^ 64 := by
  simp only [digits8, List.foldr_cons, List.foldr_nil]
  have h0 := Nat.div_add_mod w 256
  have h1 := Nat.div_add_mod (w / 256) 256
  have h2 := Nat.div_add_mod (w / 256 ^ 2) 256
  have h3 := Nat.div_add_mod (w / 256 ^ 3) 256
  have h4 := Nat.div_add_mod (w / 256 ^ 4) 256
  have h5 := Nat.div_add_mod (w / 256 ^ 5) 256
  have h6 := Nat.div_add_mod (w / 256 ^ 6) 256
  have h7 := Nat.div_add_mod (w / 256 ^ 7) 256
  omega

private theorem digits8_lt (w : Nat) : ∀ b ∈ digits8 w, b < 2 ^ 8 := by
  intro b hb
  simp only [digits8, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first | omega | (simp at h; omega)

private theorem digits8_lor (w : Nat) :
    (digits8 w).foldr (fun b acc => b ||| (acc <<< 8)) 0 = w % 2 ^ 64 := by
  rw [foldr_lor_eq_add _ (digits8_lt w), digits8_foldr]

private theorem uint8_toUInt64_eq (b : UInt8) :
    b.toUInt64 = UInt64.ofNat b.toNat := by
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (by
    have h := b.toNat_lt_size
    rw [UInt8.size] at h
    show b.toNat < 2 ^ 64
    omega)]

private theorem shift8 (a : Nat) :
    UInt64.ofNat a <<< (8 : UInt64) = UInt64.ofNat (a <<< 8) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 8) (by decide)).symm

private theorem shift16 (a : Nat) :
    UInt64.ofNat a <<< (16 : UInt64) = UInt64.ofNat (a <<< 16) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 16) (by decide)).symm

private theorem shift24 (a : Nat) :
    UInt64.ofNat a <<< (24 : UInt64) = UInt64.ofNat (a <<< 24) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 24) (by decide)).symm

private theorem shift32 (a : Nat) :
    UInt64.ofNat a <<< (32 : UInt64) = UInt64.ofNat (a <<< 32) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 32) (by decide)).symm

private theorem shift40 (a : Nat) :
    UInt64.ofNat a <<< (40 : UInt64) = UInt64.ofNat (a <<< 40) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 40) (by decide)).symm

private theorem shift48 (a : Nat) :
    UInt64.ofNat a <<< (48 : UInt64) = UInt64.ofNat (a <<< 48) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 48) (by decide)).symm

private theorem shift56 (a : Nat) :
    UInt64.ofNat a <<< (56 : UInt64) = UInt64.ofNat (a <<< 56) :=
  (UInt64.ofNat_shiftLeft (a := a) (b := 56) (by decide)).symm

theorem readWord_wordBytes (w : Nat) :
    readWord (wordBytes w) 0 = UInt64.ofNat w := by
  rw [readWord]
  rw [wordBytes_get w 0 (by decide), wordBytes_get w 1 (by decide),
    wordBytes_get w 2 (by decide), wordBytes_get w 3 (by decide),
    wordBytes_get w 4 (by decide), wordBytes_get w 5 (by decide),
    wordBytes_get w 6 (by decide), wordBytes_get w 7 (by decide)]
  simp only [uint8_toUInt64_eq]
  rw [shift8, shift16, shift24, shift32, shift40, shift48, shift56]
  rw [← UInt64.ofNat_or, ← UInt64.ofNat_or, ← UInt64.ofNat_or,
    ← UInt64.ofNat_or, ← UInt64.ofNat_or, ← UInt64.ofNat_or, ← UInt64.ofNat_or]
  have h : (wordByte w 0).toNat ||| ((wordByte w 1).toNat <<< 8) |||
      ((wordByte w 2).toNat <<< 16) ||| ((wordByte w 3).toNat <<< 24) |||
      ((wordByte w 4).toNat <<< 32) ||| ((wordByte w 5).toNat <<< 40) |||
      ((wordByte w 6).toNat <<< 48) ||| ((wordByte w 7).toNat <<< 56) =
      (digits8 w).foldr (fun b acc => b ||| (acc <<< 8)) 0 := by
    simp only [wordByte_toNat, digits8, List.foldr_cons, List.foldr_nil]
    simp only [show (2 : Nat) ^ (8 * 0) = 256 ^ 0 from by decide,
      show (2 : Nat) ^ (8 * 1) = 256 ^ 1 from by decide,
      show (2 : Nat) ^ (8 * 2) = 256 ^ 2 from by decide,
      show (2 : Nat) ^ (8 * 3) = 256 ^ 3 from by decide,
      show (2 : Nat) ^ (8 * 4) = 256 ^ 4 from by decide,
      show (2 : Nat) ^ (8 * 5) = 256 ^ 5 from by decide,
      show (2 : Nat) ^ (8 * 6) = 256 ^ 6 from by decide,
      show (2 : Nat) ^ (8 * 7) = 256 ^ 7 from by decide]
    repeat rw [Nat.shiftLeft_or_distrib]
    repeat rw [← Nat.shiftLeft_add]
    simp [Nat.or_assoc, Nat.or_comm]
  rw [h, digits8_lor, UInt64.ofNat_mod_size]

private theorem get!_eq (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  by_cases h : i < b.size
  · rw [ByteArray.get!, Array.getElem!_eq_getD, getElem!_pos b i h]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem]
    rfl
  · rw [ByteArray.get!, Array.getElem!_eq_getD, getElem!_neg b i h]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem get!_append_left {a c : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ c).get! i = a.get! i := by
  rw [get!_eq, get!_eq]
  rw [getElem!_pos (c := a ++ c) (i := i) (by rw [ByteArray.size_append]; omega)]
  rw [getElem!_pos (c := a) (i := i) h]
  rw [ByteArray.getElem_append_left (hlt := h)]

private theorem get!_append_right {a c : ByteArray} {j : Nat} (hj : j < c.size) :
    (a ++ c).get! (a.size + j) = c.get! j := by
  rw [get!_eq, get!_eq]
  rw [getElem!_pos (c := a ++ c) (i := a.size + j) (by rw [ByteArray.size_append]; omega)]
  rw [getElem!_pos (c := c) (i := j) hj]
  rw [ByteArray.getElem_append_right (hle := by omega)]
  simp [Nat.add_sub_cancel_left]

private theorem readWord_append_left {a c : ByteArray} {k : Nat} (h : k + 8 ≤ a.size) :
    readWord (a ++ c) k = readWord a k := by
  unfold readWord
  rw [get!_append_left (i := k) (by omega), get!_append_left (i := k + 1) (by omega),
    get!_append_left (i := k + 2) (by omega), get!_append_left (i := k + 3) (by omega),
    get!_append_left (i := k + 4) (by omega), get!_append_left (i := k + 5) (by omega),
    get!_append_left (i := k + 6) (by omega), get!_append_left (i := k + 7) (by omega)]

private theorem readWord_append_right {a c : ByteArray} (hb : 8 ≤ c.size) :
    readWord (a ++ c) a.size = readWord c 0 := by
  unfold readWord
  rw [show (a ++ c).get! a.size = c.get! 0 from by
    simpa [Nat.add_zero] using get!_append_right (a := a) (c := c) (j := 0) (by omega)]
  rw [get!_append_right (j := 1) (by omega)]
  rw [get!_append_right (j := 2) (by omega)]
  rw [get!_append_right (j := 3) (by omega)]
  rw [get!_append_right (j := 4) (by omega)]
  rw [get!_append_right (j := 5) (by omega)]
  rw [get!_append_right (j := 6) (by omega)]
  rw [get!_append_right (j := 7) (by omega)]

theorem readWord_writeWord_lt {b : ByteArray} {w k : Nat} (h : k + 8 ≤ b.size) :
    readWord (writeWord b w) k = readWord b k := by
  rw [writeWord]
  exact readWord_append_left h

theorem readWord_writeWord (b : ByteArray) (w : Nat) :
    readWord (writeWord b w) b.size = UInt64.ofNat w := by
  rw [writeWord, readWord_append_right (hb := by rw [wordBytes_size]; omega)]
  simp [readWord_wordBytes]

theorem readWord_writeWords_lt {b : ByteArray} {ws : List Nat} {k : Nat}
    (h : k + 8 ≤ b.size) :
    readWord (writeWords b ws) k = readWord b k := by
  induction ws generalizing b with
  | nil => simp [writeWords]
  | cons w ws ih =>
      simp only [writeWords]
      have hb : k + 8 ≤ (writeWord b w).size := by
        rw [writeWord_size]
        omega
      rw [ih (b := writeWord b w) hb, readWord_writeWord_lt h]

theorem readWord_writeWords {b : ByteArray} {ws : List Nat} {i : Nat}
    (hi : i < ws.length) :
    readWord (writeWords b ws) (b.size + 8 * i) = UInt64.ofNat (ws.getD i 0) := by
  induction ws generalizing b i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero =>
          simp only [writeWords, Nat.mul_zero, Nat.add_zero]
          rw [readWord_writeWords_lt (b := writeWord b w) (ws := ws) (k := b.size)
            (by rw [writeWord_size]; omega)]
          simpa using readWord_writeWord b w
      | succ j =>
          simp only [writeWords]
          have h1 : b.size + 8 * (j + 1) = (writeWord b w).size + 8 * j := by
            rw [writeWord_size]
            omega
          rw [h1, ih (b := writeWord b w) (i := j) (by simp_all)]
          simp

theorem toNat_and_255_ofNat (h : Nat) :
    ((UInt64.ofNat h) &&& (255 : UInt64)).toNat = h % 256 := by
  rw [UInt64.toNat_and, UInt64.toNat_ofNat']
  have h255 : (255 : UInt64).toNat = 255 := by decide
  rw [h255, show (255 : Nat) = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2 : Nat) ^ 8 = 256 from by decide]
  exact Nat.mod_mod_of_dvd h (by decide)

/-! ## F6 — the image's header and record words -/

theorem objectImage_readWord_zero (bs : ByteArray) (h0 h1 : Nat) :
    readWord (objectImage bs h0 h1) 0 = UInt64.ofNat h0 := by
  simp only [objectImage]
  have hidx : (0 : Nat) = ByteArray.empty.size + 8 * 0 := by simp
  rw [hidx, readWord_writeWords (b := ByteArray.empty)
    (ws := h0 :: h1 :: sourceRecords bs) (i := 0) (by simp)]
  simp

theorem objectImage_readWord_record (bs : ByteArray) (h0 h1 : Nat) {i : Nat}
    (hi : i < (sourceRecords bs).length) :
    readWord (objectImage bs h0 h1) (recordOffset i) =
      UInt64.ofNat ((sourceRecords bs).getD i 0) := by
  simp only [objectImage]
  have hidx : recordOffset i = ByteArray.empty.size + 8 * (i + 2) := by
    simp [recordOffset]
    omega
  rw [hidx]
  rw [readWord_writeWords (b := ByteArray.empty)
    (ws := h0 :: h1 :: sourceRecords bs) (i := i + 2)
    (by simp only [List.length_cons]; omega)]
  simp

/-! ## F7 — the write observation from the image -/

theorem sourceWriteObservation_of_image {bs : ByteArray} {out : ByteArray}
    (himg : ∃ h0 h1 : Nat, h0 % 256 = sourceStatus bs ∧ out = objectImage bs h0 h1) :
    SourceWriteObservation bs out := by
  obtain ⟨h0, h1, hstat, hout⟩ := himg
  refine ⟨?_, ?_, sourceCount_eq_length bs, ?_⟩
  · rw [hout, objectImage_readWord_zero, toNat_and_255_ofNat, hstat]
  · rw [hout, objectImage_size, sourceCount_eq_length]
  · intro i hi
    rw [hout, objectImage_readWord_record bs h0 h1 hi]

/-! ## F9 — the produced execution's observation (conditional on the row) -/

theorem producedExecution_sourceWrite (bs : ByteArray) (h : NativeObjectImage bs) :
    SourceWriteObservation bs (nativeObject bs) := by
  obtain ⟨h0, h1, hstat, hobj⟩ := h
  exact sourceWriteObservation_of_image ⟨h0, h1, hstat, hobj⟩

theorem producedExecution_status_eq (bs : ByteArray) (h : NativeObjectImage bs) :
    (producedExecution bs).status = sourceStatus bs := by
  have hobs := producedExecution_sourceWrite bs h
  rw [Execution.status_eq_call]
  simpa [producedExecution, Execution.ofCall] using hobs.status

theorem producedExecution_extent_eq (bs : ByteArray) (h : NativeObjectImage bs) :
    (producedExecution bs).extent = 16 + 8 * sourceCount bs := by
  have hobs := producedExecution_sourceWrite bs h
  rw [Execution.extent_eq_call]
  simpa [producedExecution, Execution.ofCall] using hobs.extent

theorem producedExecution_record_eq (bs : ByteArray) (h : NativeObjectImage bs) {i : Nat}
    (hi : i < (sourceRecords bs).length)
    (hlt : (sourceRecords bs).getD i 0 < 2 ^ 64) :
    (producedExecution bs).record i = (sourceRecords bs).getD i 0 := by
  have hobs := producedExecution_sourceWrite bs h
  rw [Execution.record_eq_call]
  have hw := hobs.record i hi
  simp only [producedExecution, Execution.ofCall]
  rw [hw, UInt64.toNat_ofNat_of_lt' (by simpa using hlt)]

/-! ## F10 — the old staged status expression disagrees at a limit branch -/

theorem producedStatus_ne_stagedSourceStatus_of_limit {st : Staged}
    (hlim : (pinnedWalk st).res = LoadsResult.limit) :
    (if h : ModelAccepts st then 0 else 1) ≠ stagedSourceStatus st := by
  rw [stagedSourceStatus_limit hlim]
  split <;> decide

/-! ## F11 — the old `WriteObservation` cannot hold at a limit branch -/

theorem writeObservation_status_false_of_limit {bs : ByteArray}
    (himg : NativeObjectImage bs) {st : Staged}
    (hst : (producedExecution bs).staging = StageOutcome.staged st)
    (hlim : (pinnedWalk st).res = LoadsResult.limit) :
    ¬ WriteObservation bs := by
  intro hW
  have hsource : (producedExecution bs).status = sourceStatus bs :=
    producedExecution_status_eq bs himg
  have h3 : (producedExecution bs).status = 3 := by
    rw [hsource, sourceStatus_staged hst, stagedSourceStatus_limit hlim]
  have hcall : (producedExecution bs).status =
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat := by
    simpa [producedExecution, Execution.ofCall] using
      Execution.status_eq_call (producedExecution bs)
  have hprod : producedStatus bs = (if h : ModelAccepts st then 0 else 1) := by
    simp [producedStatus, hst]
  have h1 : (producedExecution bs).status = (if h : ModelAccepts st then 0 else 1) := by
    rw [hcall, hW.status, hprod]
  rw [h1] at h3
  split at h3 <;> omega

/-! ## Witnesses -/

/-- The 129-opening document at the reference depth limit: a reachable
`.limit` at depth 128 (`ModelFull/Depth.lean:107-118`). -/
def stLimit : Staged :=
  { n := 129, doc := opensDoc 129, win := opensDoc 129,
    ep := List.range 129, xp := [], nxp := 0,
    asciiOk := false, noncharHi := false, anyHi := false,
    capacity := 256, depthLimit := referenceMaxDepth }

theorem stLimit_model : (stagedWalk stLimit).res = LoadsResult.limit := by
  with_unfolding_all rfl

theorem stTrue_stagedWalk_ok : (stagedWalk stTrue).res = LoadsResult.ok := by
  simpa [stagedWalk, stTrue, armConfig, dispatchArm] using stTrue_model

theorem stTrue_count_records :
    (stagedWalk stTrue).state.count = 1 ∧
      (stagedWalk stTrue).state.count = (stagedWalk stTrue).state.tape.length := by
  refine ⟨?_, stagedWalk_ok_count stTrue stTrue_stagedWalk_ok⟩
  with_unfolding_all rfl

private theorem aBom_adapter : adapterOf (bytesOf bomData) = aBom := by
  simp only [adapterOf, bytesOf, aBom, bomData]
  simp only [ByteString.toList_literal, List.map_map]
  decide

theorem bom_produced_staging :
    (producedExecution (bytesOf bomData)).staging = StageOutcome.byteOrderMark := by
  rw [producedExecution_staging, aBom_adapter]
  cases bom_run with
  | byteOrderMark h1 h2 h3 h4 h5 =>
      exact stageOutcomeOf_byteOrderMark h1 h2 (by decide) h3 h4 h5

theorem bom_sourceStatus : sourceStatus (bytesOf bomData) = 1 :=
  sourceStatus_byteOrderMark bom_produced_staging

private theorem aBadUtf8_adapter : adapterOf (bytesOf badUtf8Data) = aBadUtf8 := by
  simp only [adapterOf, bytesOf, aBadUtf8, badUtf8Data]
  simp only [ByteString.toList_literal, List.map_map]
  decide

theorem badUtf8_produced_staging :
    (producedExecution (bytesOf badUtf8Data)).staging =
      StageOutcome.badUtf8 (adapterOf (bytesOf badUtf8Data)).n := by
  rw [producedExecution_staging, aBadUtf8_adapter]
  cases badUtf8_run with
  | badUtf8 h1 h2 h3 h4 h5 h6 h7 =>
      exact stageOutcomeOf_badUtf8 h1 h2 (by decide) h3 h4 h5 h6 (by decide) h7

theorem badUtf8_sourceStatus : sourceStatus (bytesOf badUtf8Data) = 1 :=
  sourceStatus_badUtf8 badUtf8_produced_staging

/-- One byte past the input bound, so the adapter's pre-check fails. -/
def largeInput : ByteArray := ByteArray.mk (Array.replicate (Limits.default.maxInput + 1) 0)

theorem largeInput_size : largeInput.size = Limits.default.maxInput + 1 := by
  simp [largeInput, ByteArray.size]

theorem largeInput_staging :
    (producedExecution largeInput).staging =
      StageOutcome.adapterInputTooLong (adapterOf largeInput).n := by
  rw [producedExecution_staging]
  exact stageOutcomeOf_adapterInputTooLong
    (a := adapterOf largeInput) (rt := producedRuntime largeInput) (by
      intro hc
      have h1 : largeInput.size ≤ Limits.default.maxInput := by
        simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using hc.1
      rw [largeInput_size] at h1
      omega)

theorem largeInput_sourceStatus : sourceStatus largeInput = 2 :=
  sourceStatus_adapterInputTooLong largeInput_staging

theorem bom_write_witness :
    SourceWriteObservation (bytesOf bomData) (objectImage (bytesOf bomData) 1 0) :=
  sourceWriteObservation_of_image
    ⟨1, 0, by rw [bom_sourceStatus], rfl⟩

/-- Concrete read-back equations of the write model. -/
theorem readWord_wordBytes_witness :
    readWord (wordBytes 0x0700000010) 0 = UInt64.ofNat 0x0700000010 :=
  readWord_wordBytes 0x0700000010

theorem readWord_writeWords_witness :
    readWord (writeWords ByteArray.empty [7, 11]) 8 = UInt64.ofNat 11 := by
  simpa using readWord_writeWords (b := ByteArray.empty) (ws := [7, 11]) (i := 1) (by decide)

theorem readWord_writeWord_frame_witness :
    readWord (writeWord (wordBytes 9) 7) 0 = readWord (wordBytes 9) 0 :=
  readWord_writeWord_lt (b := wordBytes 9) (w := 7) (k := 0) (by rw [wordBytes_size]; omega)

theorem toNat_and_255_witness :
    ((UInt64.ofNat 0x1234) &&& (255 : UInt64)).toNat = 0x34 :=
  toNat_and_255_ofNat 0x1234

/-- The BOM witness is not vacuous: status 1, extent 16, count 0, no records. -/
theorem bom_write_witness_fields :
    (readWord (objectImage (bytesOf bomData) 1 0) 0 &&& 0xFF).toNat = 1 ∧
      (objectImage (bytesOf bomData) 1 0).size = 16 ∧
      sourceCount (bytesOf bomData) = 0 ∧
      (sourceRecords (bytesOf bomData)).length = 0 := by
  have hrec : sourceRecords (bytesOf bomData) = [] := by
    rw [sourceRecords, bom_produced_staging]
  have hcnt : sourceCount (bytesOf bomData) = 0 := by
    rw [sourceCount, bom_produced_staging]
  have h := bom_write_witness
  refine ⟨?_, ?_, hcnt, by rw [hrec]; rfl⟩
  · rw [h.status, bom_sourceStatus]
  · rw [h.extent, hcnt]


#check producedStatus
#check producedRecords
#check WriteObservation
#check stagedSourceStatus_eq_zero_iff

#print axioms stagedWalk_limit_error
#print axioms stagedSourceStatus_ok
#print axioms stagedSourceStatus_invalid
#print axioms stagedSourceStatus_limit
#print axioms stagedSourceStatus_eq_zero_iff
#print axioms producedStatus
#print axioms producedRecords
#print axioms WriteObservation
#print axioms sourceStatus_staged
#print axioms sourceStatus_adapterInputTooLong
#print axioms sourceStatus_byteOrderMark
#print axioms sourceStatus_badUtf8
#print axioms sourceStatus_ne_zero_of_staged_refuses
#print axioms stagedWalk_ok_count
#print axioms pinnedWalk_ok_count
#print axioms sourceCount_eq_length
#print axioms wordBytes_size
#print axioms writeWord_size
#print axioms writeWords_size
#print axioms objectImage_size
#print axioms readWord_wordBytes
#print axioms readWord_writeWord_lt
#print axioms readWord_writeWord
#print axioms readWord_writeWords_lt
#print axioms readWord_writeWords
#print axioms toNat_and_255_ofNat
#print axioms objectImage_readWord_zero
#print axioms objectImage_readWord_record
#print axioms sourceWriteObservation_of_image
#print axioms producedExecution_sourceWrite
#print axioms producedExecution_status_eq
#print axioms producedExecution_extent_eq
#print axioms producedExecution_record_eq
#print axioms producedStatus_ne_stagedSourceStatus_of_limit
#print axioms writeObservation_status_false_of_limit
#print axioms stLimit_model
#print axioms stTrue_stagedWalk_ok
#print axioms stTrue_count_records
#print axioms bom_produced_staging
#print axioms bom_sourceStatus
#print axioms badUtf8_produced_staging
#print axioms badUtf8_sourceStatus
#print axioms largeInput_size
#print axioms largeInput_staging
#print axioms largeInput_sourceStatus
#print axioms bom_write_witness
#print axioms readWord_wordBytes_witness
#print axioms readWord_writeWords_witness
#print axioms readWord_writeWord_frame_witness
#print axioms toNat_and_255_witness
#print axioms bom_write_witness_fields

end

end Zjson.ReleaseFast.Public
