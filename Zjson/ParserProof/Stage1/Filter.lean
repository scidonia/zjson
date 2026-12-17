/-
# Stage-1 filter: the entry stream as a document byte predicate

The emitted entry stream is exactly the document's byte-level entry predicate:
a position is an entry precisely when it is an unescaped quote, a delimiter
outside a string, or the first byte of a scalar run.  This module proves that
identification from the lane bridge (`Lanes.stage1Word_lane`) and then reads
the reference's whitespace skip (`skipFrom`) off the same predicate.

The first entry is the reference's first non-whitespace byte: every entry below
`skipFrom 0` would need a whitespace byte, and the first non-whitespace byte
after an initial classifier state is an entry.  This is the first cursor of the
staged parse, stated without reference to the entry array's sentinels.
The skip, filter and head lemmas follow `LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean` 
(post-pin source tree `/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors
`entryPositions_eq_filter` at `:456`, the skip section at `:472`-`:930`, and the entry/scalar
facts at `:1248`-`:1430`, with names adapted (`entryPositions`→`stage1Positions`,
`entryAt`→`docEntry`, `scalarAt`→`docScalar`); the head statement is proved directly.
No post-pin module is imported.
-/
import Zjson.ParserProof.Stage1.Lanes
import LeanLLVM.JSON.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ## The reference's whitespace skip, as a list scan -/

/-- The whitespace run at the head of a byte list. -/
def spaceRunL : List UInt8 → Nat
  | [] => 0
  | b :: rest => if IsSpaceB b then spaceRunL rest + 1 else 0

/-- The reference's skip, as a list scan from index `i`. -/
def skipFromL (bs : List UInt8) (i : Nat) : Nat := i + spaceRunL (bs.drop i)

private def skipGo : List UInt8 → Nat → Nat
  | [], i => i
  | b :: rest, i => if IsSpaceB b then skipGo rest (i + 1) else i

/-! ## Separating the byte classes -/

theorem isQuoteB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsQuoteB b = false := by
  rw [IsQuoteB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)
#print axioms isQuoteB_false_of_space

theorem isBackslashB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsBackslashB b = false := by
  rw [IsBackslashB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)
#print axioms isBackslashB_false_of_space

theorem isDelimB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsDelimB b = false := by
  have h1 : b ≠ 0x2C := by intro hb; subst hb; exact absurd h (by decide)
  have h2 : b ≠ 0x3A := by intro hb; subst hb; exact absurd h (by decide)
  have h3 : b ≠ 0x7B := by intro hb; subst hb; exact absurd h (by decide)
  have h4 : b ≠ 0x7D := by intro hb; subst hb; exact absurd h (by decide)
  have h5 : b ≠ 0x5B := by intro hb; subst hb; exact absurd h (by decide)
  have h6 : b ≠ 0x5D := by intro hb; subst hb; exact absurd h (by decide)
  simp [IsDelimB, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
    decide_eq_false h4, decide_eq_false h5, decide_eq_false h6]
#print axioms isDelimB_false_of_space

theorem isSpaceB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsSpaceB b = false := by
  have h1 : b ≠ 0x20 := by intro hb; subst hb; exact absurd h (by decide)
  have h2 : b ≠ 0x09 := by intro hb; subst hb; exact absurd h (by decide)
  have h3 : b ≠ 0x0A := by intro hb; subst hb; exact absurd h (by decide)
  have h4 : b ≠ 0x0D := by intro hb; subst hb; exact absurd h (by decide)
  simp [IsSpaceB, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
    decide_eq_false h4]
#print axioms isSpaceB_false_of_delim

theorem isQuoteB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsQuoteB b = false := by
  rw [IsQuoteB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)
#print axioms isQuoteB_false_of_delim

theorem isBackslashB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsBackslashB b = false := by
  rw [IsBackslashB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)
#print axioms isBackslashB_false_of_delim

theorem isDelimB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsDelimB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl
#print axioms isDelimB_false_of_quote

theorem isBackslashB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsBackslashB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl
#print axioms isBackslashB_false_of_quote

theorem isSpaceB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsSpaceB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl
#print axioms isSpaceB_false_of_quote

theorem isQuoteB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsQuoteB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl
#print axioms isQuoteB_false_of_backslash

theorem isDelimB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsDelimB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl
#print axioms isDelimB_false_of_backslash

theorem isSpaceB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsSpaceB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl
#print axioms isSpaceB_false_of_backslash

/-! ## The skip, as the reference's scan -/

theorem spaceRun_literal (l : List UInt8) :
    spaceRun (ByteString.literal l) = spaceRunL l := by
  induction l with
  | nil => rw [show ByteString.literal [] = ByteString.empty from rfl, spaceRun_empty]; rfl
  | cons b rest ih =>
      rw [show ByteString.literal (b :: rest) = ByteString.cons b (ByteString.literal rest)
        from rfl]
      rw [spaceRun_cons, ih]
      rfl
#print axioms spaceRun_literal

theorem skipFrom_literal_eq (bs : List UInt8) (i : Nat) :
    skipFrom (ByteString.literal bs) i = skipFromL bs i := by
  rw [skipFrom_def, skipFromL]
  rw [show (ByteString.literal bs).drop i = ByteString.literal (bs.drop i) from rfl,
    spaceRun_literal]
#print axioms skipFrom_literal_eq

theorem skipGo_eq (l : List UInt8) (i : Nat) : skipGo l i = i + spaceRunL l := by
  induction l generalizing i with
  | nil => rfl
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb, ih (i + 1)]
        simp only [spaceRunL, hb, ite_true]
        omega
      · rw [ite_eq_right hb]
        simp [spaceRunL, hb]
#print axioms skipGo_eq

theorem skipFromL_eq_skipGo (bs : List UInt8) (i : Nat) :
    skipFromL bs i = skipGo (bs.drop i) i := by
  rw [skipFromL, skipGo_eq]
#print axioms skipFromL_eq_skipGo

theorem skipGo_ge (l : List UInt8) (i : Nat) : i ≤ skipGo l i := by
  induction l generalizing i with
  | nil => simp [skipGo]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]; have := ih (i + 1); omega
      · rw [ite_eq_right hb]; simp
#print axioms skipGo_ge

theorem skipGo_le (l : List UInt8) (i : Nat) : skipGo l i ≤ i + l.length := by
  induction l generalizing i with
  | nil => simp [skipGo]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]; have := ih (i + 1); simp only [List.length_cons]; omega
      · rw [ite_eq_right hb]; simp
#print axioms skipGo_le

theorem padded_getD_eq {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    (padded bs).getD j 0 = bs.getD j 0 := by
  unfold padded
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  rw [ite_eq_left (by simpa using hj)]
#print axioms padded_getD_eq

theorem alignByte_of_lt {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    alignByte bs j = bs.getD j 0 := by
  simpa [alignByte] using padded_getD_eq hj
#print axioms alignByte_of_lt

theorem padded_length_ge (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    j < (padded bs).length := by
  rw [padded_length]
  have := blocksOf_le bs.length
  omega
#print axioms padded_length_ge

theorem alignCarry_eq_alignList (bs : List UInt8) {j : Nat} (hj : j ≤ bs.length) :
    alignCarry bs j = classCarryAt bs ⟨false, false⟩ j := by
  unfold alignCarry
  unfold classCarryAt
  rw [show padded bs = bs ++ List.replicate (64 * blocksOf bs.length - bs.length) 0 from rfl,
    List.take_append_of_le_length hj]
#print axioms alignCarry_eq_alignList

theorem alignCarry_succ (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    alignCarry bs (j + 1) =
      classStep (alignCarry bs j) (alignByte bs j) := by
  unfold alignCarry
  rw [classCarryAt_succ]
  have hpj : j < (padded bs).length := padded_length_ge bs hj
  have hget : (padded bs)[j]? = some ((padded bs).getD j 0) := by
    rw [List.getElem?_eq_getElem hpj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpj]
    rfl
  rw [hget]
  rfl
#print axioms alignCarry_succ

theorem getD_drop_idx (l : List UInt8) (i k : Nat) :
    (l.drop i).getD k 0 = l.getD (i + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
#print axioms getD_drop_idx

theorem skipGo_spaces {l : List UInt8} {i k : Nat} (hik : i ≤ k)
    (hkt : k < skipGo l i) :
    IsSpaceB (l.getD (k - i) 0) = true := by
  induction l generalizing i k with
  | nil => simp [skipGo] at hkt; omega
  | cons b rest ih =>
      rw [skipGo] at hkt
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb] at hkt
        by_cases hki : k = i
        · subst hki
          simpa using hb
        · have hgt : i + 1 ≤ k := by omega
          have hidx : k - i = (k - (i + 1)) + 1 := by omega
          rw [hidx]
          simpa using ih hgt hkt
      · rw [ite_eq_right hb] at hkt
        omega
#print axioms skipGo_spaces

theorem skipGo_stop {l : List UInt8} {i : Nat} (h : skipGo l i < i + l.length) :
    IsSpaceB (l.getD (skipGo l i - i) 0) = false := by
  induction l generalizing i with
  | nil => simp [skipGo] at h
  | cons b rest ih =>
      rw [skipGo] at h
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb] at h
        have h' : skipGo rest (i + 1) < (i + 1) + rest.length := by
          simp only [List.length_cons] at h; omega
        have hidx : skipGo rest (i + 1) - i = (skipGo rest (i + 1) - (i + 1)) + 1 := by
          have := skipGo_ge rest (i + 1); omega
        rw [show skipGo (b :: rest) i = skipGo rest (i + 1) from by rw [skipGo, ite_eq_left hb]]
        rw [hidx]
        simpa using ih h'
      · have hbf : IsSpaceB b = false := by
          cases hbb : IsSpaceB b <;> simp_all
        have hval : skipGo (b :: rest) i = i := by rw [skipGo, ite_eq_right hb]
        rw [hval]
        simpa using hbf
#print axioms skipGo_stop

theorem skipGo_eq_of {l : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hjl : j ≤ i + l.length)
    (hspace : ∀ k, i ≤ k → k < j → IsSpaceB (l.getD (k - i) 0) = true)
    (hstop : j = i + l.length ∨ IsSpaceB (l.getD (j - i) 0) = false) :
    skipGo l i = j := by
  induction l generalizing i j with
  | nil =>
      have hji : j ≤ i := by simpa using hjl
      have : j = i := by omega
      simp [skipGo, this]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]
        have hji : i < j := by
          rcases hstop with hstop | hstop
          · simp only [List.length_cons] at hstop; omega
          · by_cases hlt : i < j
            · exact hlt
            · exfalso
              have hje : j = i := by omega
              subst hje
              simp only [Nat.sub_self] at hstop
              change IsSpaceB b = false at hstop
              rw [hb] at hstop
              simp at hstop
        refine ih (i := i + 1) (j := j) (by omega) ?_ ?_ ?_
        · simp only [List.length_cons] at hjl; omega
        · intro k hik hkj
          have hk := hspace k (by omega) hkj
          have hidx : k - i = (k - (i + 1)) + 1 := by omega
          rw [hidx] at hk
          simpa using hk
        · rcases hstop with hstop | hstop
          · left
            simp only [List.length_cons] at hstop; omega
          · right
            have hidx : j - i = (j - (i + 1)) + 1 := by omega
            simpa [hidx] using hstop
      · rw [ite_eq_right hb]
        have hj : j = i := by
          by_cases hlt : i < j
          · have hsp := hspace i (by omega) hlt
            have hsp' : IsSpaceB b = true := by simpa using hsp
            exact absurd hsp' hb
          · omega
        exact hj.symm
#print axioms skipGo_eq_of

theorem skipFromL_ge (bs : List UInt8) (i : Nat) : i ≤ skipFromL bs i := by
  rw [skipFromL_eq_skipGo]
  exact skipGo_ge _ _
#print axioms skipFromL_ge

theorem skipFromL_le {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length) :
    skipFromL bs i ≤ bs.length := by
  rw [skipFromL_eq_skipGo]
  have h := skipGo_le (bs.drop i) i
  rw [List.length_drop] at h
  omega
#print axioms skipFromL_le

theorem skipFromL_spaces {bs : List UInt8} {i k : Nat} (hik : i ≤ k)
    (hkt : k < skipFromL bs i) :
    IsSpaceB (bs.getD k 0) = true := by
  rw [skipFromL_eq_skipGo] at hkt
  have h := skipGo_spaces hik hkt
  rw [getD_drop_idx] at h
  rwa [show i + (k - i) = k from by omega] at h
#print axioms skipFromL_spaces

theorem skipFromL_stop {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length)
    (hlt : skipFromL bs i < bs.length) :
    IsSpaceB (bs.getD (skipFromL bs i) 0) = false := by
  rw [skipFromL_eq_skipGo] at hlt ⊢
  have h := skipGo_stop (l := bs.drop i) (i := i) (by
    rw [List.length_drop]; omega)
  rw [getD_drop_idx] at h
  rwa [show i + (skipGo (bs.drop i) i - i) = skipGo (bs.drop i) i from by
    have := skipGo_ge (bs.drop i) i; omega] at h
#print axioms skipFromL_stop

theorem skipFromL_eq_of {bs : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hjn : j ≤ bs.length)
    (hspace : ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true)
    (hstop : j = bs.length ∨ IsSpaceB (bs.getD j 0) = false) :
    skipFromL bs i = j := by
  rw [skipFromL_eq_skipGo]
  apply skipGo_eq_of hij (by rw [List.length_drop]; omega)
  · intro k hik hkj
    have hk := hspace k hik hkj
    rw [getD_drop_idx]
    rwa [show i + (k - i) = k from by omega]
  · rcases hstop with hstop | hstop
    · left
      rw [hstop, List.length_drop]
      omega
    · right
      rw [getD_drop_idx]
      rwa [show i + (j - i) = j from by omega]
#print axioms skipFromL_eq_of

/-! ### The end of the input and the literal's space span -/

theorem literal_getElem?_getD {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    (ByteString.literal bs)[k]? = some (bs.getD k 0) := by
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList, ByteString.data_toList_literal,
    List.getElem?_eq_getElem hk]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl
#print axioms literal_getElem?_getD

theorem spaceAt_literal_iff {bs : List UInt8} {i j : Nat} (hjn : j ≤ bs.length) :
    SpaceAt (ByteString.literal bs) i j ↔
      i ≤ j ∧ ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true := by
  unfold SpaceAt
  constructor
  · rintro ⟨hij, hall⟩
    refine ⟨hij, fun k hik hkj => ?_⟩
    exact hall k _ hik hkj (literal_getElem?_getD (by omega))
  · rintro ⟨hij, hall⟩
    refine ⟨hij, fun k b hik hkj hb => ?_⟩
    have hk : k < bs.length := by omega
    have hval : b = bs.getD k 0 := by
      rw [literal_getElem?_getD hk] at hb
      exact (Option.some.inj hb).symm
    rw [hval]
    exact hall k hik hkj
#print axioms spaceAt_literal_iff

theorem skipFromL_eq_length_iff_list {bs : List UInt8} {i : Nat}
    (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ↔
      ∀ k, i ≤ k → k < bs.length → IsSpaceB (bs.getD k 0) = true := by
  constructor
  · intro h k hik hkn
    exact skipFromL_spaces (bs := bs) hik (by rw [h]; exact hkn)
  · intro h
    exact skipFromL_eq_of hi (by omega) h (Or.inl rfl)
#print axioms skipFromL_eq_length_iff_list

theorem skipFromL_eq_length_iff {bs : List UInt8} {i : Nat}
    (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ↔ SpaceAt (ByteString.literal bs) i bs.length := by
  rw [skipFromL_eq_length_iff_list hi, spaceAt_literal_iff (by omega)]
  exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
#print axioms skipFromL_eq_length_iff

theorem skipFromL_eq_self_of_ge {bs : List UInt8} {i : Nat} (hi : bs.length ≤ i) :
    skipFromL bs i = i := by
  unfold skipFromL
  rw [List.drop_eq_nil_of_le hi]
  rfl
#print axioms skipFromL_eq_self_of_ge

theorem skipFromL_stop_or {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ∨
      (skipFromL bs i < bs.length ∧
        IsSpaceB (bs.getD (skipFromL bs i) 0) = false) := by
  by_cases h : skipFromL bs i = bs.length
  · exact Or.inl h
  · refine Or.inr ⟨by
      have := skipFromL_le hi
      omega, ?_⟩
    exact skipFromL_stop hi (by
      have := skipFromL_le hi
      omega)
#print axioms skipFromL_stop_or

/-! ### The carry at list positions -/

theorem classStep_initial_space {b : UInt8} (h : IsSpaceB b = true) :
    classStep (⟨false, false⟩ : ClassState) b = ⟨false, false⟩ := by
  have hq := isQuoteB_false_of_space h
  have hb := isBackslashB_false_of_space h
  simp [classStep, isUnescapedQuote, inStringAfter, hq, hb]
#print axioms classStep_initial_space

theorem foldl_classStep_initial_of_spaces {l : List UInt8}
    (h : ∀ k, k < l.length → IsSpaceB (l.getD k 0) = true) :
    l.foldl classStep ⟨false, false⟩ = ⟨false, false⟩ := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldl_cons]
      have hb : IsSpaceB b = true := by simpa using h 0 (by simp)
      rw [classStep_initial_space hb]
      apply ih
      intro k hk
      have := h (k + 1) (by simp [hk])
      simpa using this
#print axioms foldl_classStep_initial_of_spaces

theorem getD_take {l : List UInt8} {n k : Nat} (hk : k < n) :
    (l.take n).getD k 0 = l.getD k 0 := by
  by_cases hklen : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left hk]
  · have hklen' : l.length ≤ k := by omega
    have hlen : (l.take n).length ≤ k := by
      rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen, List.getElem?_eq_none hklen']
#print axioms getD_take

theorem classCarryAt_initial_of_spaces {bs : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hstate : classCarryAt bs ⟨false, false⟩ i = ⟨false, false⟩)
    (hsp : ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true) :
    classCarryAt bs ⟨false, false⟩ j = ⟨false, false⟩ := by
  have hsplit : classCarryAt bs ⟨false, false⟩ j =
      classCarryAt (bs.drop i) (classCarryAt bs ⟨false, false⟩ i) (j - i) := by
    calc classCarryAt bs ⟨false, false⟩ j
        = classCarryAt bs ⟨false, false⟩ (i + (j - i)) := by
          rw [show i + (j - i) = j from by omega]
      _ = classCarryAt (bs.drop i) (classCarryAt bs ⟨false, false⟩ i) (j - i) :=
          classCarryAt_drop bs ⟨false, false⟩ i (j - i)
  rw [hsplit, hstate]
  unfold classCarryAt
  apply foldl_classStep_initial_of_spaces
  intro k hk
  rw [getD_take (n := j - i) (by
    rw [List.length_take] at hk; omega)]
  rw [getD_drop_idx]
  exact hsp (i + k) (by omega) (by
    rw [List.length_take] at hk; omega)
#print axioms classCarryAt_initial_of_spaces

theorem alignCarry_initial_of_spaces (bs : List UInt8) {i j : Nat} (hij : i ≤ j)
    (hi : alignCarry bs i = ⟨false, false⟩)
    (hspaces : ∀ k, i ≤ k → k < j → IsSpaceB (alignByte bs k) = true) :
    alignCarry bs j = ⟨false, false⟩ := by
  unfold alignCarry at hi ⊢
  exact classCarryAt_initial_of_spaces (bs := padded bs) hij hi
    (fun k hik hkj => by
      have := hspaces k hik hkj
      simpa [alignByte] using this)
#print axioms alignCarry_initial_of_spaces

/-! ### Head-of-filter facts on a range -/

theorem range_pairwise_lt (n : Nat) :
    List.Pairwise (fun x y => x < y) (List.range n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rw [List.mem_range] at ha
      omega
#print axioms range_pairwise_lt

theorem headD_filter_range_spec {P : Nat → Bool} {n j : Nat}
    (h : ((List.range n).filter P).headD n = j) (hjn : j < n) :
    P j = true ∧ ∀ q, q < j → P q = false := by
  have hpw := List.Pairwise.filter P (range_pairwise_lt n)
  have hnonempty : (List.range n).filter P ≠ [] := by
    intro hnil
    rw [hnil] at h
    simp [List.headD] at h
    omega
  cases hlist : (List.range n).filter P with
  | nil => exact absurd hlist hnonempty
  | cons a rest =>
      have haj : a = j := by
        rw [hlist] at h
        simpa [List.headD] using h
      subst a
      rw [hlist] at hpw
      have hmemj : j ∈ List.filter P (List.range n) := by
        rw [hlist]
        exact List.mem_cons_self ..
      have hPj : P j = true := (List.mem_filter.mp hmemj).2
      refine ⟨hPj, fun q hq => ?_⟩
      by_cases hPq : P q = true
      · have hqmem : q ∈ List.filter P (List.range n) := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, hPq⟩
        rw [hlist] at hqmem
        rcases List.mem_cons.mp hqmem with hqj | hqrest
        · omega
        · have hlt := (List.pairwise_cons.mp hpw).1 q hqrest
          omega
      · cases hb : P q <;> simp_all
#print axioms headD_filter_range_spec

theorem headD_filter_range_length_spec {P : Nat → Bool} {n : Nat}
    (h : ((List.range n).filter P).headD n = n) :
    ∀ q, q < n → P q = false := by
  intro q hqn
  by_cases hP : P q = true
  · exfalso
    have hmem : q ∈ (List.range n).filter P := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hqn, hP⟩
    cases hlist : (List.range n).filter P with
    | nil => rw [hlist] at hmem; simp at hmem
    | cons a t =>
        rw [hlist] at h
        simp [List.headD] at h
        have ha : a ∈ (List.range n).filter P := by
          rw [hlist]
          exact List.mem_cons_self ..
        have hlt := (List.mem_filter.mp ha).1
        rw [List.mem_range] at hlt
        omega
  · cases hv : P q <;> simp_all
#print axioms headD_filter_range_length_spec

theorem headD_filter_range_le {P : Nat → Bool} {n : Nat} :
    ((List.range n).filter P).headD n ≤ n := by
  cases hf : (List.range n).filter P with
  | nil => simp [List.headD]
  | cons a t =>
      have ha : a ∈ (List.range n).filter P := by
        rw [hf]
        exact List.mem_cons_self ..
      have hlt := (List.mem_filter.mp ha).1
      rw [List.mem_range] at hlt
      simp [List.headD]
      omega
#print axioms headD_filter_range_le

theorem headD_filter_range_spec_or {P : Nat → Bool} {n m : Nat}
    (hm : m = ((List.range n).filter P).headD n) :
    (m = n ∨ (m < n ∧ P m = true)) ∧ ∀ q, q < m → P q = false := by
  subst hm
  by_cases h : ((List.range n).filter P).headD n = n
  · exact ⟨Or.inl h, fun q hq =>
      headD_filter_range_length_spec (P := P) (n := n) h q (by omega)⟩
  · have hlt : ((List.range n).filter P).headD n < n := by
      have := headD_filter_range_le (P := P) (n := n)
      omega
    obtain ⟨hP, hnone⟩ := headD_filter_range_spec (P := P) (n := n) rfl hlt
    exact ⟨Or.inr ⟨hlt, hP⟩, hnone⟩
#print axioms headD_filter_range_spec_or

theorem headD_filter_range_zero {P : Nat → Bool} {m : Nat} (hm : 0 < m)
    (hP : P 0 = true) : ((List.range m).filter P).headD m = 0 := by
  have hmem0 : 0 ∈ (List.range m).filter P := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hm, hP⟩
  cases hf : (List.range m).filter P with
  | nil => rw [hf] at hmem0; simp at hmem0
  | cons a t =>
      have hhead : (a :: t).headD m = a := rfl
      rw [hhead]
      have hpw : (a :: t).Pairwise (· < ·) := by
        rw [← hf]
        exact List.Pairwise.filter P (range_pairwise_lt m)
      have h0 : 0 ∈ a :: t := by
        rw [← hf]
        exact hmem0
      rcases List.mem_cons.mp h0 with h | h
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw).1 0 h
        omega
#print axioms headD_filter_range_zero

/-! ### A strictly increasing list is its membership filter -/

theorem eq_of_pairwise_mem_iff {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    symm
    rw [List.eq_nil_iff_forall_not_mem]
    intro a
    rw [← hm a]
    simp
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List Nat) := (hm a).mp (by simp)
      exact absurd this (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁
      rw [List.pairwise_cons] at h₂
      obtain ⟨ha, h₁'⟩ := h₁
      obtain ⟨hb, h₂'⟩ := h₂
      have hab : a = b := by
        have hbmem : b ∈ a :: as := (hm b).mpr (by simp)
        rw [List.mem_cons] at hbmem
        rcases hbmem with h | h
        · exact h.symm
        · have hamb : a ∈ b :: bs := (hm a).mp (by simp)
          rw [List.mem_cons] at hamb
          rcases hamb with h' | h'
          · omega
          · have h1 : a < b := ha b h
            have h2 : b < a := hb a h'
            omega
      subst hab
      simp only [List.cons.injEq, true_and]
      refine ih h₁' h₂' ?_
      intro x
      constructor
      · intro hx
        have hx' : x ∈ a :: bs := (hm x).mp (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        rcases hx' with h | h
        · subst h
          exact absurd (ha x hx) (by omega)
        · exact h
      · intro hx
        have hx' : x ∈ a :: as := (hm x).mpr (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        rcases hx' with h | h
        · subst h
          exact absurd (hb x hx) (by omega)
        · exact h
#print axioms eq_of_pairwise_mem_iff

/-! ### **The staged entry stream is the document's filter** -/

theorem mem_stage1Positions_imp (bs : List UInt8) {x : Nat}
    (hx : x ∈ stage1Positions bs) : x < bs.length ∧ docEntry bs x = true := by
  unfold stage1Positions at hx
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hxl⟩ := hx
  rw [List.mem_map] at hl
  obtain ⟨i, hir, rfl⟩ := hl
  rw [List.mem_range] at hir
  rw [positionsOf, List.mem_map] at hxl
  obtain ⟨k, hk, rfl⟩ := hxl
  have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
  have hstage : (stage1Word bs i).getLsbD k = true := (BitLanes.mem_setLanes.mp hk).2
  have hset : BitLanes.setLanes (stage1Word bs i) =
      (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) (stage1PrevS bs i))).filter
        (· < bs.length - 64 * i) := by
    unfold stage1Word
    exact setLanes_and_limMask_any _ _
  have hkf : k ∈ (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i)
      (blockHi (padded bs) i) (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))
      (stage1PrevS bs i))).filter (· < bs.length - 64 * i) := by
    rw [← hset]
    exact hk
  rw [List.mem_filter] at hkf
  have hklim : k < bs.length - 64 * i := by simpa using hkf.2
  constructor
  · omega
  · rw [← stage1Word_lane bs hir hk64 (by omega)]
    exact hstage
#print axioms mem_stage1Positions_imp

theorem mem_stage1Positions_mpr (bs : List UInt8) {x : Nat}
    (hx : x < bs.length) (he : docEntry bs x = true) : x ∈ stage1Positions bs := by
  have hxk : 64 * (x / 64) + x % 64 = x := Nat.div_add_mod x 64
  have hk64 : x % 64 < 64 := Nat.mod_lt x (by decide)
  have hib : x / 64 < blocksOf bs.length := by
    unfold blocksOf
    rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 64)]
    omega
  have hstage : (stage1Word bs (x / 64)).getLsbD (x % 64) = true := by
    rw [stage1Word_lane bs hib hk64 (by omega), hxk]
    exact he
  unfold stage1Positions
  rw [List.mem_flatten]
  refine ⟨positionsOf (stage1Word bs (x / 64)) (64 * (x / 64)), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨x / 64, List.mem_range.mpr hib, rfl⟩
  · rw [positionsOf, List.mem_map]
    refine ⟨x % 64, ?_, ?_⟩
    · rw [BitLanes.mem_setLanes]
      exact ⟨hk64, hstage⟩
    · omega
#print axioms mem_stage1Positions_mpr

theorem stage1Positions_mem_iff (bs : List UInt8) (p : Nat) :
    p ∈ stage1Positions bs ↔ p < bs.length ∧ docEntry bs p = true :=
  ⟨fun h => mem_stage1Positions_imp bs h, fun h => mem_stage1Positions_mpr bs h.1 h.2⟩
#print axioms stage1Positions_mem_iff

theorem stage1Positions_eq_filter (bs : List UInt8) :
    stage1Positions bs = (List.range bs.length).filter (docEntry bs) := by
  refine eq_of_pairwise_mem_iff (stage1Positions_pairwise bs)
    (List.Pairwise.filter (docEntry bs) (range_pairwise_lt bs.length)) ?_
  intro x
  rw [stage1Positions_mem_iff bs x, List.mem_filter, List.mem_range]
#print axioms stage1Positions_eq_filter

theorem entryArray_eq_filter (doc : List Nat) (n : Nat) (hlen : n ≤ doc.length) :
    entryArray doc n =
      (List.range n).filter (docEntry (docU8 doc n)) ++
        List.replicate
          (n + 8 - ((List.range n).filter (docEntry (docU8 doc n))).length) n := by
  unfold entryArray entryArrayOf
  rw [stage1Positions_eq_filter]
  have hlen' : (docU8 doc n).length = n := by
    unfold docU8
    rw [List.length_map, List.length_take, Nat.min_eq_left hlen]
  rw [hlen']
#print axioms entryArray_eq_filter

/-! ### The entry and scalar decisions at a byte -/

theorem docScalar_eq_false_of_space {bs : List UInt8} {j : Nat}
    (h : IsSpaceB (alignByte bs j) = true) :
    docScalar bs j = false := by
  have h' : IsSpaceB ((padded bs)[j]?.getD 0) = true := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using h
  have hq := isQuoteB_false_of_space h'
  have hd := isDelimB_false_of_space h'
  simp [docScalar, alignByte, isUnescapedQuote, inStringAfter, hq, hd, h']
#print axioms docScalar_eq_false_of_space

theorem docEntry_eq_false_of_space {bs : List UInt8} {j : Nat}
    (h : IsSpaceB (alignByte bs j) = true) : docEntry bs j = false := by
  have h' : IsSpaceB ((padded bs)[j]?.getD 0) = true := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using h
  have hq := isQuoteB_false_of_space h'
  have hd := isDelimB_false_of_space h'
  have hsc := docScalar_eq_false_of_space h
  simp [docEntry, alignByte, isUnescapedQuote, inStringAfter, hq, hd, hsc]
#print axioms docEntry_eq_false_of_space

theorem docEntry_of_initial {bs : List UInt8} {j : Nat} (hpos : 0 < j)
    (hstate : alignCarry bs j = ⟨false, false⟩)
    (hns : IsSpaceB (alignByte bs j) = false)
    (hprev : docScalar bs (j - 1) = false) :
    docEntry bs j = true := by
  have hns' : IsSpaceB ((padded bs)[j]?.getD 0) = false := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using hns
  by_cases hq : IsQuoteB ((padded bs)[j]?.getD 0) = true
  · have huch : isUnescapedQuote (⟨false, false⟩ : ClassState) ((padded bs)[j]?.getD 0) = true := by
      simp [isUnescapedQuote, hq]
    simp [docEntry, alignByte, hstate, huch]
  · have hqf : IsQuoteB ((padded bs)[j]?.getD 0) = false := by
      cases hv : IsQuoteB ((padded bs)[j]?.getD 0) <;> simp_all
    by_cases hd : IsDelimB ((padded bs)[j]?.getD 0) = true
    · have hinsa : inStringAfter (⟨false, false⟩ : ClassState) ((padded bs)[j]?.getD 0) = false := by
        simp [inStringAfter, isUnescapedQuote, hqf]
      simp [docEntry, alignByte, hstate, isUnescapedQuote, hqf, hd, hinsa]
    · have hdf : IsDelimB ((padded bs)[j]?.getD 0) = false := by
        cases hv : IsDelimB ((padded bs)[j]?.getD 0) <;> simp_all
      have hsc : docScalar bs j = true := by
        simp [docScalar, alignByte, isUnescapedQuote, inStringAfter, hstate, hqf, hdf, hns']
      have hif : (if j = 0 then false else docScalar bs (j - 1)) = false := by
        simp [show j ≠ 0 from by omega, hprev]
      simp [docEntry, alignByte, hstate, isUnescapedQuote, hqf, hdf, hsc, hif]
#print axioms docEntry_of_initial

theorem docEntry_zero_of_initial_nonspace (bs : List UInt8)
    (hstate : alignCarry bs 0 = ⟨false, false⟩)
    (hns : IsSpaceB (alignByte bs 0) = false) : docEntry bs 0 = true := by
  have hns' : IsSpaceB ((padded bs)[0]?.getD 0) = false := by
    simpa [alignByte, List.getD_eq_getElem?_getD] using hns
  by_cases hq : IsQuoteB ((padded bs)[0]?.getD 0) = true
  · have huch : isUnescapedQuote (⟨false, false⟩ : ClassState)
        ((padded bs)[0]?.getD 0) = true := by
      simp [isUnescapedQuote, hq]
    simp [docEntry, alignByte, hstate, huch]
  · have hqf : IsQuoteB ((padded bs)[0]?.getD 0) = false := by
      cases hv : IsQuoteB ((padded bs)[0]?.getD 0) <;> simp_all
    by_cases hd : IsDelimB ((padded bs)[0]?.getD 0) = true
    · have hinsa : inStringAfter (⟨false, false⟩ : ClassState)
          ((padded bs)[0]?.getD 0) = false := by
        simp [inStringAfter, isUnescapedQuote, hqf]
      simp [docEntry, alignByte, hstate, isUnescapedQuote, hqf, hd, hinsa]
    · have hdf : IsDelimB ((padded bs)[0]?.getD 0) = false := by
        cases hv : IsDelimB ((padded bs)[0]?.getD 0) <;> simp_all
      have hsc : docScalar bs 0 = true := by
        simp [docScalar, alignByte, isUnescapedQuote, inStringAfter, hstate, hqf, hdf, hns']
      simp [docEntry, alignByte, hstate, isUnescapedQuote, hqf, hdf, hsc]
#print axioms docEntry_zero_of_initial_nonspace

theorem docEntry_of_first_nonspace (bs : List UInt8) {q : Nat} (hq : q < bs.length)
    (hspaces : ∀ j, j < q → IsSpaceB (alignByte bs j) = true)
    (hns : IsSpaceB (alignByte bs q) = false) : docEntry bs q = true := by
  have hstate : alignCarry bs q = ⟨false, false⟩ :=
    alignCarry_initial_of_spaces (bs := bs) (i := 0) (j := q) (by omega) rfl
      (fun k _ hk => hspaces k hk)
  by_cases hq0 : q = 0
  · subst hq0
    exact docEntry_zero_of_initial_nonspace bs hstate hns
  · have hprev : docScalar bs (q - 1) = false :=
      docScalar_eq_false_of_space (hspaces (q - 1) (by omega))
    exact docEntry_of_initial (by omega) hstate hns hprev
#print axioms docEntry_of_first_nonspace

/-! ### The first cursor -/

theorem stage1Positions_head_eq_skipFrom (bs : List UInt8) :
    (stage1Positions bs).headD bs.length = skipFrom (ByteString.literal bs) 0 := by
  rw [skipFrom_literal_eq]
  rw [stage1Positions_eq_filter]
  generalize hq : ((List.range bs.length).filter (docEntry bs)).headD bs.length = q
  have hspec := headD_filter_range_spec_or (P := docEntry bs) (n := bs.length) (m := q) hq.symm
  have hq_eq : q = skipFromL bs 0 := by
    by_cases hs : skipFromL bs 0 = bs.length
    · have hspaces : ∀ k, k < bs.length → IsSpaceB (bs.getD k 0) = true := by
        intro k hk
        have := skipFromL_spaces (bs := bs) (i := 0) (k := k) (by omega) (by rw [hs]; exact hk)
        simpa using this
      have hnone : ∀ k, k < bs.length → docEntry bs k = false := by
        intro k hk
        have hspace : IsSpaceB (alignByte bs k) = true := by
          rw [alignByte, padded_getD_eq hk]
          exact hspaces k hk
        exact docEntry_eq_false_of_space hspace
      rcases hspec.1 with h | ⟨hlt, hP⟩
      · exact h.trans hs.symm
      · exact absurd hP (by rw [hnone _ hlt]; simp)
    · have hslt : skipFromL bs 0 < bs.length := by
        have hle := skipFromL_le (bs := bs) (i := 0) (by omega)
        omega
      have hns : IsSpaceB (alignByte bs (skipFromL bs 0)) = false := by
        rw [alignByte, padded_getD_eq hslt]
        exact skipFromL_stop (by omega) hslt
      have hspaces : ∀ j, j < skipFromL bs 0 → IsSpaceB (alignByte bs j) = true := by
        intro j hj
        rw [alignByte, padded_getD_eq (by omega)]
        exact skipFromL_spaces (bs := bs) (i := 0) (k := j) (by omega) hj
      have hentry : docEntry bs (skipFromL bs 0) = true :=
        docEntry_of_first_nonspace bs hslt hspaces hns
      rcases hspec.1 with h | ⟨hlt, hP⟩
      · have hlt' : skipFromL bs 0 < q := by rw [h]; exact hslt
        have hfalse := hspec.2 (skipFromL bs 0) hlt'
        rw [hentry] at hfalse
        simp at hfalse
      · have hge : skipFromL bs 0 ≤ q := by
          apply Nat.le_of_not_lt
          intro hlt'
          have hspace := hspaces q hlt'
          have hfalse := docEntry_eq_false_of_space hspace
          rw [hfalse] at hP
          simp at hP
        have hle : q ≤ skipFromL bs 0 := by
          apply Nat.le_of_not_lt
          intro hlt'
          have hfalse := hspec.2 (skipFromL bs 0) hlt'
          rw [hentry] at hfalse
          simp at hfalse
        exact Nat.le_antisymm hle hge
  exact hq ▸ hq_eq
#print axioms stage1Positions_head_eq_skipFrom

private theorem entryArray_getD_zero_eq (doc : List Nat) (n d : Nat) :
    (entryArray doc n).getD 0 d =
      match stage1Positions (docU8 doc n) with
      | [] => n
      | a :: _ => a := by
  cases hL : stage1Positions (docU8 doc n) with
  | nil =>
      show (entryArray doc n).getD 0 d = n
      rw [show entryArray doc n = [] ++ List.replicate (n + 8 - ([] : List Nat).length) n by
        unfold entryArray entryArrayOf; rw [hL]]
      rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      have hpos : 0 < n + 8 - ([] : List Nat).length := by simp
      rw [if_pos hpos]
      rfl
  | cons a t =>
      show (entryArray doc n).getD 0 d = a
      rw [show entryArray doc n = (a :: t) ++ List.replicate (n + 8 - (a :: t).length) n by
        unfold entryArray entryArrayOf; rw [hL]]
      rw [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero]
      rfl
#print axioms entryArray_getD_zero_eq

theorem entryArray_zero_eq_skipFrom (doc : List Nat) (n : Nat) (hlen : n ≤ doc.length) :
    epAt (entryArray doc n) n 0 = skipFrom (ByteString.literal (docU8 doc n)) 0 := by
  have hbs : (docU8 doc n).length = n := by
    unfold docU8
    rw [List.length_map, List.length_take, Nat.min_eq_left hlen]
  have hhead := stage1Positions_head_eq_skipFrom (docU8 doc n)
  rw [hbs] at hhead
  unfold epAt
  rw [entryArray_getD_zero_eq doc n n]
  cases hL : stage1Positions (docU8 doc n) with
  | nil => rw [hL] at hhead; simpa [List.headD] using hhead
  | cons a t => rw [hL] at hhead; simpa [List.headD] using hhead
#print axioms entryArray_zero_eq_skipFrom

theorem entryArray_getD_zero_eq_skipFrom (doc : List Nat) (n : Nat)
    (hlen : n ≤ doc.length) :
    (entryArray doc n).getD 0 0 = skipFrom (ByteString.literal (docU8 doc n)) 0 := by
  have hbs : (docU8 doc n).length = n := by
    unfold docU8
    rw [List.length_map, List.length_take, Nat.min_eq_left hlen]
  have hhead := stage1Positions_head_eq_skipFrom (docU8 doc n)
  rw [hbs] at hhead
  rw [entryArray_getD_zero_eq doc n 0]
  cases hL : stage1Positions (docU8 doc n) with
  | nil => rw [hL] at hhead; simpa [List.headD] using hhead
  | cons a t => rw [hL] at hhead; simpa [List.headD] using hhead
#print axioms entryArray_getD_zero_eq_skipFrom

end Zjson.ParserProof.Stage1
