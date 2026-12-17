/-
# Stage-1 lanes: the mask pipeline read byte by byte

The pinned classifier computes, over each sixty-four-byte block, the unescaped
quote, delimiter, in-string and whitespace masks at the carried `ClassState`
(`kernel/json/s1_block_impl.h:111-137`), joins them into the entry word
`entryMask64`, clamps it to the document's end with `limMask`, and emits the set
lanes (`kernel/json/entry.c:220-246`).  This module bridges that `BitVec`
pipeline to the document's bytes: bit `k` of `stage1Word bs i` is the byte-level
entry decision `docEntry bs (64 * i + k)` whenever that position is inside the
document.

The classifier carry is the pin's `classCarryAt` over the padded window; the
lane lemmas read each mask at a block's halves, exactly as the pin's
`classMask64` joins them.  The kernel's carry across a block's two halves is the
list fold's, so the block-local read is the document-wide carry at the block
base plus the lane offset.
The carry and lane proofs follow `LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean` 
(post-pin source tree `/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors 
`ofFn_blockLo_getElem?`/`ofFn_blockHi_getElem?` (reproved as `blockLo_getElem?`/
`blockHi_getElem?`), `classCarryAt_blockLo_gen`/`classCarryAt_blockHi_gen` (reproved as
`carry_blockLo`/`carry_blockHi`), the lane lemmas at `:153`-`:276`, and `stage1Word_lane` at
`:263`, with names adapted (`entryAt`→`docEntry`, `scalarAt`→`docScalar`) and the pin's
`JsonEntSpec`/`JsonScanSpec` definitions unchanged; no post-pin module is imported.
-/
import Zjson.ParserProof.Stage1.Defs

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ## The byte-level reading -/

/-- The classifier's carry before byte `j` of the padded window. -/
def alignCarry (bs : List UInt8) (j : Nat) : ClassState :=
  classCarryAt (padded bs) ⟨false, false⟩ j

/-- Byte `j` of the padded window; zero past the end. -/
def alignByte (bs : List UInt8) (j : Nat) : UInt8 := (padded bs).getD j 0

/-- The scalar decision at byte `j`: outside a string and not a quote, delimiter
or whitespace. -/
def docScalar (bs : List UInt8) (j : Nat) : Bool :=
  !(isUnescapedQuote (alignCarry bs j) (alignByte bs j) ||
    IsDelimB (alignByte bs j) ||
    inStringAfter (alignCarry bs j) (alignByte bs j) ||
    IsSpaceB (alignByte bs j))

/-- The entry decision at byte `j`: an unescaped quote, a delimiter outside a
string, or the first byte of a scalar run. -/
def docEntry (bs : List UInt8) (j : Nat) : Bool :=
  isUnescapedQuote (alignCarry bs j) (alignByte bs j) ||
    (IsDelimB (alignByte bs j) && !inStringAfter (alignCarry bs j) (alignByte bs j)) ||
    (docScalar bs j && !(if j = 0 then false else docScalar bs (j - 1)))

/-! ## The carry as a list fold -/

theorem classCarryAt_take (bs : List UInt8) (st : ClassState) (k : Nat) :
    classCarryAt (bs.take k) st k = classCarryAt bs st k := by
  unfold classCarryAt
  rw [List.take_take, Nat.min_self]
#print axioms classCarryAt_take

theorem classCarryAt_drop (bs : List UInt8) (st : ClassState) (a b : Nat) :
    classCarryAt bs st (a + b) = classCarryAt (bs.drop a) (classCarryAt bs st a) b := by
  unfold classCarryAt
  rw [List.take_add, List.foldl_append]
#print axioms classCarryAt_drop

/-! ## Reading a block's halves -/

theorem getD_drop_eq (l : List UInt8) (a b : Nat) :
    (l.drop a).getD b 0 = l.getD (a + b) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
#print axioms getD_drop_eq

theorem blockLo_getElem? (bs : List UInt8) (i k : Nat) (hk : k < 32) :
    (List.ofFn (blockLo (padded bs) i))[k]? =
      some ((padded bs).getD (64 * i + k) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hk, dite_true]
  congr 1
  exact getD_drop_eq (padded bs) (64 * i) k
#print axioms blockLo_getElem?

theorem blockHi_getElem? (bs : List UInt8) (i k : Nat) (hk : k < 32) :
    (List.ofFn (blockHi (padded bs) i))[k]? =
      some ((padded bs).getD (64 * i + 32 + k) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hk, dite_true]
  congr 1
  exact getD_drop_eq (padded bs) (64 * i + 32) k
#print axioms blockHi_getElem?

theorem carry_blockLo (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    (st : ClassState) (k : Nat) (hk : k ≤ 32) :
    classCarryAt (List.ofFn (blockLo (padded bs) i))
        (classCarryAt (padded bs) st (64 * i)) k =
      classCarryAt (padded bs) st (64 * i + k) := by
  have h1 : classCarryAt (List.ofFn (blockLo (padded bs) i))
        (classCarryAt (padded bs) st (64 * i)) k =
      classCarryAt ((padded bs).drop (64 * i))
        (classCarryAt (padded bs) st (64 * i)) k := by
    rw [← take32_blockLo bs hi]
    rw [← classCarryAt_take]
    rw [List.take_take, Nat.min_eq_left hk]
    exact classCarryAt_take _ _ k
  rw [h1]
  exact (classCarryAt_drop (padded bs) st (64 * i) k).symm
#print axioms carry_blockLo

theorem carry_blockHi (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    (st : ClassState) (m : Nat) (hm : m ≤ 32) :
    classCarryAt (List.ofFn (blockHi (padded bs) i))
        (classCarryAt (padded bs) st (64 * i + 32)) m =
      classCarryAt (padded bs) st (64 * i + 32 + m) := by
  have h1 : classCarryAt (List.ofFn (blockHi (padded bs) i))
        (classCarryAt (padded bs) st (64 * i + 32)) m =
      classCarryAt ((padded bs).drop (64 * i + 32))
        (classCarryAt (padded bs) st (64 * i + 32)) m := by
    rw [← take32_blockHi bs hi]
    rw [← classCarryAt_take]
    rw [List.take_take, Nat.min_eq_left hm]
    exact classCarryAt_take _ _ m
  rw [h1]
  exact (classCarryAt_drop (padded bs) st (64 * i + 32) m).symm
#print axioms carry_blockHi

/-! ## The masks, lane by lane -/

theorem specQuote64_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (specQuote64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      isUnescapedQuote (alignCarry bs (64 * i + k)) (alignByte bs (64 * i + k)) := by
  by_cases hk32 : k < 32
  · unfold specQuote64
    rw [classMask64_getLsbD_lo quoteMask _ _ _ hk32,
      quoteMask_getLsbD hk32 (blockLo_getElem? bs i k hk32),
      carry_blockLo bs hi ⟨false, false⟩ k (by omega)]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specQuote64
    rw [classMask64_getLsbD_hi quoteMask _ _ _ (by omega : m < 32),
      quoteMask_getLsbD (by omega : m < 32) (blockHi_getElem? bs i m (by omega)),
      classWindow_carry,
      carry_blockLo bs hi ⟨false, false⟩ 32 (by omega),
      carry_blockHi bs hi ⟨false, false⟩ m (by omega)]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]
    rfl
#print axioms specQuote64_lane

theorem specDelimiter64_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (specDelimiter64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      IsDelimB (alignByte bs (64 * i + k)) := by
  by_cases hk32 : k < 32
  · unfold specDelimiter64
    rw [classMask64_getLsbD_lo delimiterMask _ _ _ hk32,
      delimiterMask_getLsbD hk32 (blockLo_getElem? bs i k hk32)]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specDelimiter64
    rw [classMask64_getLsbD_hi delimiterMask _ _ _ (by omega : m < 32),
      delimiterMask_getLsbD (by omega : m < 32) (blockHi_getElem? bs i m (by omega))]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]
    rfl
#print axioms specDelimiter64_lane

theorem specInString64_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (specInString64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      inStringAfter (alignCarry bs (64 * i + k)) (alignByte bs (64 * i + k)) := by
  by_cases hk32 : k < 32
  · unfold specInString64
    rw [classMask64_getLsbD_lo inStringMask _ _ _ hk32,
      inStringMask_getLsbD hk32 (blockLo_getElem? bs i k hk32),
      carry_blockLo bs hi ⟨false, false⟩ k (by omega)]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specInString64
    rw [classMask64_getLsbD_hi inStringMask _ _ _ (by omega : m < 32),
      inStringMask_getLsbD (by omega : m < 32) (blockHi_getElem? bs i m (by omega)),
      classWindow_carry,
      carry_blockLo bs hi ⟨false, false⟩ 32 (by omega),
      carry_blockHi bs hi ⟨false, false⟩ m (by omega)]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]
    rfl
#print axioms specInString64_lane

theorem specSpace64_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (specSpace64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      IsSpaceB (alignByte bs (64 * i + k)) := by
  by_cases hk32 : k < 32
  · unfold specSpace64
    rw [classMask64_getLsbD_lo spaceMask _ _ _ hk32]
    unfold spaceMask
    rw [maskOfListWith_getLsbD hk32 (blockLo_getElem? bs i k hk32)]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specSpace64
    rw [classMask64_getLsbD_hi spaceMask _ _ _ (by omega : m < 32)]
    unfold spaceMask
    rw [maskOfListWith_getLsbD (by omega : m < 32) (blockHi_getElem? bs i m (by omega))]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]
    rfl
#print axioms specSpace64_lane

theorem specScalar64_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (specScalar64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      docScalar bs (64 * i + k) := by
  unfold specScalar64 docScalar
  rw [BitLanes.getLsbD_not_of_lt _ hk]
  simp only [BitVec.getLsbD_or]
  rw [specQuote64_lane bs hi hk, specDelimiter64_lane bs hi hk,
    specInString64_lane bs hi hk, specSpace64_lane bs hi hk]
#print axioms specScalar64_lane

/-- The previous-lane scalar term, as the document reads it. -/
theorem prevScalar_lane (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {k : Nat} (hk : k < 64) :
    (if k = 0 then stage1PrevS bs i
      else (specScalar64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD (k - 1))
      = (if 64 * i + k = 0 then false else docScalar bs (64 * i + k - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl]
    by_cases hi0 : i = 0
    · subst hi0
      simp [stage1PrevS]
    · rw [ite_eq_right (by omega : ¬ (64 * i + 0 = 0))]
      unfold stage1PrevS
      rw [ite_eq_right hi0]
      rw [specScalar64_lane bs (i := i - 1) (by omega) (k := 63) (by omega)]
      congr 1
      omega
  · rw [ite_eq_right hk0, ite_eq_right (by omega : ¬ (64 * i + k = 0))]
    rw [specScalar64_lane bs hi (k := k - 1) (by omega)]
    congr 1
    omega
#print axioms prevScalar_lane

/-- **The staged word's lane is the document's entry decision.** -/
theorem stage1Word_lane (bs : List UInt8) {i k : Nat} (hi : i < blocksOf bs.length)
    (hk : k < 64) (hkn : 64 * i + k < bs.length) :
    (stage1Word bs i).getLsbD k = docEntry bs (64 * i + k) := by
  have hkl : k < bs.length - 64 * i := by omega
  unfold stage1Word docEntry
  simp only [alignCarry, alignByte]
  rw [getLsbD_and_limMask_any _ _ k hk]
  rw [decide_eq_true hkl, Bool.and_true]
  rw [entry_mask_eq _ _ _ _ k hk]
  rw [specQuote64_lane bs hi hk, specDelimiter64_lane bs hi hk,
    specInString64_lane bs hi hk, specScalar64_lane bs hi hk,
    prevScalar_lane bs hi hk]
  simp only [alignCarry, alignByte]
#print axioms stage1Word_lane

end Zjson.ParserProof.Stage1
