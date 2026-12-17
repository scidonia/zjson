/-
# Reference view and the state invariant for the value/container simulation

This module carries the reference-side vocabulary the six simulation frames read:

* `refBytes`, the reference's view of the document's first `n` bytes, with the
  two identifications (the `docBytes` view and the `ByteString.literal (docU8 …)`
  carrier);
* `SimInv`, the state-and-input conjuncts of `CoveredPre` that every machine
  `Step` preserves, with `simInv_of_coveredPre` and `simInv_of_step`;
* `epAt_le_n`, the producer sentinel bound;
* the four `staged_succ_*` successor rows and `staged_index_real`, restated from
  `Alignment.lean` under `SimInv` (the originals are `CoveredPre`-indexed and the
  simulation runs on evolved states);
* the reference byte-class bridge (`alignByte_eq_docU8_getD`,
  `isWsSpace_eq_isSpaceB`, `skipFrom_eq_self_of_not_space`,
  `refBytes_getElem?`);
* the outside-carry facts (`alignCarry_outside_of_no_entry`,
  `alignCarry_outside_of_delim_successor`), which discharge the value frame's
  "the value position is outside a string" premise at a delimiter successor;
* the reference branch helpers (`refElemsAfter`, `refMembersAfter`,
  `refArrayInside`, `refObjectInside`, `refObjectMember`) and the `parseValue_*`
  unfolding lemmas that read the reference's inline container branches as these
  helpers.  The string/quote unfoldings live in `StringLeaf.lean`, which owns O7.

Proof-support declarations and their purpose: `entryArray_getD_le` bounds every
producer entry by the logical length (used by `epAt_le_n`); `literal_drop` and
`literal_getElem?` identify a literal byte string's drop/index view (used by
`alignCarry_outside_of_delim_successor`); `refBytes_getElem?` is the Nat-byte
lookup form of the reference carrier used by the leaf modules; the helper
structures and definitions write the pinned `parseValue`/`parseElemsTail`/
`parseMembersTail` arms once, carrying the value and member data the outer
`Parsed` needs, so the unfolding lemmas can name them.
-/
import Zjson.ParserProof.ReferenceFull.Alignment
import Zjson.ParserProof.Reference.Bytes

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The reference view -/

/-- The reference view of the document: the first `n` logical bytes. -/
def refBytes (i : EntryInput) (s : PhaseState) : Bytes := docView s.doc i.base.n

theorem refBytes_eq_docBytes (i : EntryInput) (s : PhaseState) :
    refBytes i s = docBytes s i.base.n := rfl

/-- The reference's carrier is the stage-1 byte list. -/
theorem refBytes_eq_literal (i : EntryInput) (s : PhaseState) :
    refBytes i s = ByteString.literal (docU8 s.doc i.base.n) := by
  unfold refBytes docView
  exact (Stage1.docBytes_literal_eq s.doc i.base.n).symm

/-! ## The state invariant -/

/-- `CoveredPre`'s state-independent conjuncts, preserved by every machine
step.  `CoveredPre`'s policy configuration conjuncts are not needed by the
simulation and are not carried. -/
structure SimInv (i : EntryInput) (s : PhaseState) : Prop where
  spec : i.base.ep = Stage1.entryArray s.doc i.base.n
  depthLimit : i.base.depthLimit = Limits.default.maxDepth
  nMax : i.base.n ≤ Limits.default.maxInput
  capMax : Limits.default.maxTokens ≤ s.capacity
  docLen : i.base.n ≤ s.doc.length
  winLen : i.base.n ≤ s.win.length
  xpLen : i.base.nxp ≤ i.base.xp.length
  surface : s.doc.take i.base.n = s.win.take i.base.n
  bytes : ∀ j, j < i.base.n → s.doc.getD j 0 < 256
  tapeCount : s.count = s.tape.length

/-- A Nat-byte lookup in the reference carrier is the document byte. -/
theorem refBytes_getElem? {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {j c : Nat} (hj : j < i.base.n) (hc : c < 256) :
    (refBytes i s)[j]? = some (UInt8.ofNat c) ↔ s.doc.getD j 0 = c := by
  rw [refBytes_eq_docBytes]
  exact Zjson.ParserProof.Reference.docBytes_getElem? hj h.docLen hc h.bytes

theorem simInv_of_coveredPre {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) : SimInv i s := by
  rcases h with ⟨hpre, _hpb, _hvo, _hem, _hpol, hspec, hdl, hnm, hcap, hbytes⟩
  exact
    { spec := hspec
      depthLimit := hdl
      nMax := hnm
      capMax := hcap
      docLen := hpre.1.docLen
      winLen := hpre.1.winLen
      xpLen := hpre.1.xpLen
      surface := hpre.1.surfaceAgree
      bytes := hbytes
      tapeCount := hpre.1.tapeCount }

/-- Every step preserves `SimInv`: `Frame` fixes doc/win/capacity, and
`TapeExtends` keeps `count = tape.length`. -/
theorem simInv_of_step {i : EntryInput} {s s' : PhaseState}
    (h : SimInv i s) (hs : ModelFull.Step s s') : SimInv i s' := by
  obtain ⟨hes, ht, hc⟩ := hs.ext
  obtain ⟨hd, hw, hcap, _ha⟩ := hs.frame
  refine
    { spec := ?_
      depthLimit := h.depthLimit
      nMax := h.nMax
      capMax := ?_
      docLen := ?_
      winLen := ?_
      xpLen := h.xpLen
      surface := ?_
      bytes := ?_
      tapeCount := ?_ }
  · rw [hd]; exact h.spec
  · rw [hcap]; exact h.capMax
  · rw [hd]; exact h.docLen
  · rw [hw]; exact h.winLen
  · rw [hd, hw]; exact h.surface
  · intro j hj; rw [hd]; exact h.bytes j hj
  · rw [hc, ht, List.length_append, h.tapeCount]

/-! ## The producer sentinel bound -/

/-- An entry array built from `l` with the sentinel padding never exceeds the
logical length. -/
theorem entryArray_getD_le (doc : List Nat) (n k : Nat) :
    (Stage1.entryArray doc n).getD k 0 ≤ n := by
  unfold Stage1.entryArray Stage1.entryArrayOf
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < (Stage1.stage1Positions (docU8 doc n)).length
  · rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    exact Nat.le_of_lt (Stage1.stage1Positions_docU8_lt doc n (List.getElem_mem hk))
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hk), List.getElem?_replicate]
    split <;> simp

/-- Under the producer entry array every entry read is at most the logical
length. -/
theorem epAt_le_n {base : PhaseInput} {doc : List Nat}
    (hspec : base.ep = Stage1.entryArray doc base.n) (k : Nat) :
    ModelFull.epAt base k ≤ base.n := by
  by_cases hk : k < base.ep.length
  · rw [ModelFull.epAt_of_lt hk, hspec]
    exact entryArray_getD_le doc base.n k
  · rw [ModelFull.epAt_of_ge (Nat.le_of_not_gt hk)]
    exact Nat.le_refl _

/-! ## The restated successor rows -/

theorem staged_index_real {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n) :
    k < (stage1Positions (docU8 s.doc i.base.n)).length ∧
      (stage1Positions (docU8 s.doc i.base.n)).getD k 0 = p := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.spec
  have hLle := stage1Positions_docU8_length_le s.doc i.base.n
  by_cases hklt : k < i.base.ep.length
  · have hkn : k < i.base.n + 8 := by
      have hh := hklt
      rw [hspec, entryArray_length] at hh
      exact hh
    by_cases hkL : k < (stage1Positions (docU8 s.doc i.base.n)).length
    · refine ⟨hkL, ?_⟩
      have hval : (entryArray s.doc i.base.n).getD k 0 =
          (stage1Positions (docU8 s.doc i.base.n)).getD k 0 :=
        entryArray_getD_real s.doc i.base.n k hkL
      rw [ModelFull.epAt_of_lt hklt, hspec, hval] at hk
      exact hk
    · have hge : (stage1Positions (docU8 s.doc i.base.n)).length ≤ k := Nat.le_of_not_lt hkL
      have hsent : (entryArray s.doc i.base.n).getD k 0 = i.base.n :=
        entryArray_sentinel s.doc i.base.n k hge hkn
      rw [ModelFull.epAt_of_lt hklt, hspec, hsent] at hk
      omega
  · have hge : i.base.ep.length ≤ k := Nat.le_of_not_lt hklt
    rw [ModelFull.epAt_of_ge hge] at hk
    omega

theorem staged_succ_of_delim {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) p) = true) :
    ModelFull.epAt i.base (k + 1) = skipFrom (refBytes i s) (p + 1) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.spec
  have hlen := h.docLen
  have hL := (staged_index_real h hk hp).1
  have hv : (stage1Positions (docU8 s.doc i.base.n))[k]'hL = p := by
    have hreal := (staged_index_real h hk hp).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] at hreal
    simpa using hreal
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  unfold refBytes docView
  rw [← Stage1.docBytes_literal_eq s.doc i.base.n]
  exact entryArray_succ_of_delim s.doc i.base.n k p hlen hL hv hdelim

theorem staged_succ_of_quoteClose {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hquote : IsQuoteB (alignByte (docU8 s.doc i.base.n) p) = true)
    (hinside : (alignCarry (docU8 s.doc i.base.n) p).inside = true) :
    ModelFull.epAt i.base (k + 1) = skipFrom (refBytes i s) (p + 1) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.spec
  have hlen := h.docLen
  have hL := (staged_index_real h hk hp).1
  have hv : (stage1Positions (docU8 s.doc i.base.n))[k]'hL = p := by
    have hreal := (staged_index_real h hk hp).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] at hreal
    simpa using hreal
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  unfold refBytes docView
  rw [← Stage1.docBytes_literal_eq s.doc i.base.n]
  exact entryArray_succ_of_quoteClose s.doc i.base.n k p hlen hL hv hquote hinside

theorem staged_succ_of_scalar {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hscalar : docScalar (docU8 s.doc i.base.n) p = true) :
    ModelFull.epAt i.base (k + 1) =
      skipFrom (refBytes i s) (scalarRunEnd (docU8 s.doc i.base.n) p) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.spec
  have hlen := h.docLen
  have hL := (staged_index_real h hk hp).1
  have hv : (stage1Positions (docU8 s.doc i.base.n))[k]'hL = p := by
    have hreal := (staged_index_real h hk hp).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] at hreal
    simpa using hreal
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  unfold refBytes docView
  rw [← Stage1.docBytes_literal_eq s.doc i.base.n]
  exact entryArray_succ_of_scalar s.doc i.base.n k p hlen hL hv hscalar

theorem staged_succ_of_quoteOpen {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hquote : IsQuoteB (alignByte (docU8 s.doc i.base.n) p) = true)
    (houtside : (alignCarry (docU8 s.doc i.base.n) p).inside = false) :
    p < ModelFull.epAt i.base (k + 1) ∧
      (∀ j, p < j → j < ModelFull.epAt i.base (k + 1) →
        docEntry (docU8 s.doc i.base.n) j = false) ∧
      (ModelFull.epAt i.base (k + 1) = i.base.n ∨
        (IsQuoteB (alignByte (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base (k + 1))) = true ∧
          docEntry (docU8 s.doc i.base.n) (ModelFull.epAt i.base (k + 1)) = true ∧
          (alignCarry (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base (k + 1))).inside = true)) := by
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.spec
  have hlen := h.docLen
  have hL := (staged_index_real h hk hp).1
  have hv : (stage1Positions (docU8 s.doc i.base.n))[k]'hL = p := by
    have hreal := (staged_index_real h hk hp).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL] at hreal
    simpa using hreal
  have hlen8 : k + 1 < i.base.n + 8 := by
    have := stage1Positions_docU8_length_le s.doc i.base.n
    omega
  have hk1 : k + 1 < i.base.ep.length := by
    rw [hspec, entryArray_length]
    exact hlen8
  rw [epAt_eq_getD hk1, hspec]
  exact entryArray_succ_of_quoteOpen s.doc i.base.n k p hlen hL hv hquote houtside

/-! ## The byte-class bridge -/

/-- In range, the classifier's byte is the document byte mapped to `UInt8`. -/
theorem alignByte_eq_docU8_getD {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p : Nat} (hp : p < i.base.n) :
    alignByte (docU8 s.doc i.base.n) p = UInt8.ofNat (s.doc.getD p 0) := by
  have hlt : p < (docU8 s.doc i.base.n).length := by
    unfold docU8
    rw [List.length_map, List.length_take, Nat.min_eq_left h.docLen]
    exact hp
  rw [alignByte_of_lt hlt]
  have hpd : p < s.doc.length := Nat.lt_of_lt_of_le hp h.docLen
  have hsome : s.doc[p]? = some (s.doc.getD p 0) := by
    rw [List.getElem?_eq_getElem hpd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpd]
    rfl
  have htake : (s.doc.take i.base.n)[p]? = some (s.doc.getD p 0) := by
    rw [List.getElem?_take, if_pos hp]
    exact hsome
  unfold docU8
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, htake]
  rfl

/-- A literal byte string's drop is the literal of the list's drop. -/
theorem literal_drop (bs : List UInt8) (k : Nat) :
    (ByteString.literal bs).drop k = ByteString.literal (bs.drop k) := by
  apply ByteString.eq_of_data_toList_eq
  rw [ByteString.data_toList_drop, ByteString.data_toList_literal,
    ByteString.data_toList_literal]

/-- A literal byte string's lookup is the list's lookup. -/
theorem literal_getElem? (l : List UInt8) (k : Nat) :
    (ByteString.literal l)[k]? = l[k]? := by
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList]
  rfl

/-- The model's whitespace test on a Nat byte is the reference's byte test. -/
theorem isWsSpace_eq_isSpaceB {c : Nat} (hc : c < 256) :
    isWsSpace c = IsSpaceB (UInt8.ofNat c) := by
  rw [Bool.eq_iff_iff]
  simp only [isWsSpace, IsSpaceB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  have h20 : (UInt8.ofNat c = 0x20) ↔ c = 32 := by
    have h := Zjson.ParserProof.Reference.ofNat_eq_iff hc (by decide : 32 < 256)
    simpa using h
  have h9 : (UInt8.ofNat c = 0x09) ↔ c = 9 := by
    have h := Zjson.ParserProof.Reference.ofNat_eq_iff hc (by decide : 9 < 256)
    simpa using h
  have h10 : (UInt8.ofNat c = 0x0A) ↔ c = 10 := by
    have h := Zjson.ParserProof.Reference.ofNat_eq_iff hc (by decide : 10 < 256)
    simpa using h
  have h13 : (UInt8.ofNat c = 0x0D) ↔ c = 13 := by
    have h := Zjson.ParserProof.Reference.ofNat_eq_iff hc (by decide : 13 < 256)
    simpa using h
  rw [h20, h9, h10, h13]
  constructor
  · intro h
    rcases h with ((hA | hB) | hC) | hD
    · exact Or.inl (Or.inl (Or.inl hA))
    · exact Or.inl (Or.inr hB)
    · exact Or.inr hC
    · exact Or.inl (Or.inl (Or.inr hD))
  · intro h
    rcases h with ((hA | hB) | hC) | hD
    · exact Or.inl (Or.inl (Or.inl hA))
    · exact Or.inr hB
    · exact Or.inl (Or.inl (Or.inr hC))
    · exact Or.inl (Or.inr hD)

/-- A non-whitespace first reference byte is not skipped. -/
theorem skipFrom_eq_self_of_not_space {bs : Bytes} {i : Nat} {c : UInt8}
    (hb : bs[i]? = some c) (hw : IsSpaceB c = false) : skipFrom bs i = i := by
  rw [skipFrom_def]
  have hlist : (bs.drop i).data.toList = c :: bs.data.toList.drop (i + 1) := by
    rw [ByteString.data_toList_drop]
    exact data_toList_drop_eq_cons hb
  have hcons : bs.drop i = ByteString.cons c
      (ByteString.literal (bs.data.toList.drop (i + 1))) :=
    ByteString.eq_cons_of_data_toList hlist
  rw [hcons, spaceRun_cons]
  simp [hw]

/-! ## The outside carry -/

/-- Outside a string at `i`, and no entry between `i` and `k`, the carry is
still outside at `k`. -/
theorem alignCarry_outside_of_no_entry {bs : List UInt8} {i k : Nat}
    (hik : i ≤ k) (hk : k ≤ bs.length)
    (hins : (alignCarry bs i).inside = false)
    (hentry : ∀ j, i ≤ j → j < k → docEntry bs j = false) :
    (alignCarry bs k).inside = false := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  induction d generalizing i with
  | zero => simpa using hins
  | succ d ih =>
      have hstep : alignCarry bs (i + 1) =
          classStep (alignCarry bs i) (alignByte bs i) :=
        alignCarry_succ bs (by omega)
      have hno := hentry i (Nat.le_refl _) (by omega)
      have hisq : isUnescapedQuote (alignCarry bs i) (alignByte bs i) = false := by
        cases hv : isUnescapedQuote (alignCarry bs i) (alignByte bs i) with
        | false => rfl
        | true =>
            exfalso
            have htrue : docEntry bs i = true := by
              unfold docEntry
              rw [hv]
              simp
            rw [htrue] at hno
            exact Bool.noConfusion hno
      have hins1 : (alignCarry bs (i + 1)).inside = false := by
        rw [hstep]
        simp [classStep, inStringAfter, hins, hisq]
      have hrec := ih (i := i + 1) hins1 (by omega) (by omega)
        (fun j hj hjk => hentry j (by omega) (by omega))
      have he : i + (d + 1) = (i + 1) + d := by omega
      rw [he]
      exact hrec

/-- At a delimiter's successor skip the carry is outside: the delimiter's
entry is outside a string, and the skipped bytes are whitespace, hence no
entries. -/
theorem alignCarry_outside_of_delim_successor {bs : List UInt8} {p : Nat}
    (hp : p < bs.length)
    (hentry : docEntry bs p = true)
    (hdelim : IsDelimB (alignByte bs p) = true) :
    (alignCarry bs (skipFrom (ByteString.literal bs) (p + 1))).inside = false := by
  have hbase : (alignCarry bs (p + 1)).inside = false := by
    rw [alignCarry_succ bs hp]
    have hinsa := inStringAfter_false_of_delim_entry (bs := bs) (p := p) hdelim hentry
    simpa [classStep, alignByte] using hinsa
  have hx : p + 1 ≤ skipFrom (ByteString.literal bs) (p + 1) :=
    skipFrom_ge (ByteString.literal bs) (p + 1)
  have hlen : skipFrom (ByteString.literal bs) (p + 1) ≤ bs.length := by
    have h1 : p + 1 ≤ (ByteString.literal bs).length := by
      rw [ByteString.length_eq_size, ByteString.size_literal]
      omega
    have h2 := skipFrom_le_length (ByteString.literal bs) (p + 1) h1
    rwa [ByteString.length_eq_size, ByteString.size_literal] at h2
  refine alignCarry_outside_of_no_entry hx hlen hbase ?_
  intro j hj1 hj2
  apply docEntry_eq_false_of_space
  obtain ⟨k, rfl⟩ : ∃ k, j = (p + 1) + k := ⟨j - (p + 1), by omega⟩
  have hskip : skipFrom (ByteString.literal bs) (p + 1) =
      (p + 1) + spaceRun ((ByteString.literal bs).drop (p + 1)) :=
    skipFrom_def _ _
  have hklt : k < spaceRun ((ByteString.literal bs).drop (p + 1)) := by
    rw [hskip] at hj2
    omega
  have hdrop : (ByteString.literal bs : Bytes).drop (p + 1) =
      ByteString.literal (bs.drop (p + 1)) := literal_drop bs (p + 1)
  have hklen : k < ((ByteString.literal bs).drop (p + 1)).length := by
    have hle := spaceRun_le_length ((ByteString.literal bs).drop (p + 1))
    omega
  have hlook : ((ByteString.literal bs).drop (p + 1))[k]? =
      some (((ByteString.literal bs).drop (p + 1))[k]?.getD 0) := by
    rw [ByteString.getElem?_eq_getElem hklen]
    rfl
  have hsp := (spaceRun_space ((ByteString.literal bs).drop (p + 1))).2 k _
    (Nat.zero_le _) hklt hlook
  have hgd : ((ByteString.literal bs).drop (p + 1))[k]?.getD 0 =
      (bs.drop (p + 1)).getD k 0 := by
    rw [hdrop, literal_getElem?, List.getD_eq_getElem?_getD]
  have hsp' : IsSpaceB ((bs.drop (p + 1)).getD k 0) = true := by
    rwa [hgd] at hsp
  have hgetD : bs.getD ((p + 1) + k) 0 = (bs.drop (p + 1)).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hlt : (p + 1) + k < bs.length := by omega
  rw [alignByte_of_lt hlt, hgetD]
  exact hsp'

/-! ## Reference branch helpers -/

/-- The array body (after the opening bracket): tokens through the closing
bracket, the array's value, the index past the close, and the progress the outer
`Parsed` needs. -/
structure RefInside (src : Nat) where
  tokens : List Token
  value : LeanLLVM.JSON.Value
  next : Nat
  consumed : src < next

/-- The element tail plus the closing bracket. -/
structure RefElemsAfter (src : Nat) where
  tokens : List Token
  values : List LeanLLVM.JSON.Value
  next : Nat
  moved : src ≤ next

/-- The member tail plus the closing brace. -/
structure RefMembersAfter (src : Nat) where
  tokens : List Token
  members : List (List Nat × LeanLLVM.JSON.Value)
  next : Nat
  moved : src ≤ next

/-- One member (key, colon, value) plus the member tail and closing brace. -/
structure RefMember (src : Nat) where
  tokens : List Token
  members : List (List Nat × LeanLLVM.JSON.Value)
  next : Nat
  consumed : src < next

def refElemsAfter (bs : Bytes) (raw ir : Nat) :
    LeanLLVM.JSON.Step (RefElemsAfter raw) :=
  match LeanLLVM.JSON.parseElemsTail bs raw ir with
  | .fail e => .fail e
  | .done t =>
      if ByteAtB bs t.next 0x5D then
        .done { tokens := t.tokens ++ [Token.punct Punct.closeBracket ⟨t.next, t.next + 1⟩],
                values := t.values, next := t.next + 1,
                moved := by have := t.moved; omega }
      else .fail (.invalid (.expectedCloseBracket t.next))

def refMembersAfter (bs : Bytes) (raw ir : Nat) :
    LeanLLVM.JSON.Step (RefMembersAfter raw) :=
  match LeanLLVM.JSON.parseMembersTail bs raw ir with
  | .fail e => .fail e
  | .done t =>
      if ByteAtB bs t.next 0x7D then
        .done { tokens := t.tokens ++ [Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩],
                members := t.members, next := t.next + 1,
                moved := by have := t.moved; omega }
      else .fail (.invalid (.expectedCloseBrace t.next))

def refArrayInside (bs : Bytes) (first ir : Nat) :
    LeanLLVM.JSON.Step (RefInside first) :=
  if ByteAtB bs first 0x5D then
    .done { tokens := [Token.punct Punct.closeBracket ⟨first, first + 1⟩],
            value := .array [], next := first + 1, consumed := by omega }
  else
    match LeanLLVM.JSON.parseValue bs first ir with
    | .fail e => .fail e
    | .done pv =>
        match refElemsAfter bs pv.next ir with
        | .fail e => .fail e
        | .done r =>
            .done { tokens := pv.tokens ++ r.tokens,
                    value := .array (pv.value :: r.values), next := r.next,
                    consumed := by have h1 := pv.consumed; have h2 := r.moved; omega }

def refObjectMember (bs : Bytes) (quote ir : Nat) :
    LeanLLVM.JSON.Step (RefMember quote) :=
  match LeanLLVM.JSON.parseKey bs quote with
  | .fail e => .fail e
  | .done kref =>
      if ByteAtB bs (skipFrom bs kref.next) 0x3A then
        match LeanLLVM.JSON.parseValue bs (skipFrom bs (skipFrom bs kref.next + 1)) ir with
        | .fail e => .fail e
        | .done pv =>
            match refMembersAfter bs pv.next ir with
            | .fail e => .fail e
            | .done r =>
                .done { tokens := kref.token ::
                          Token.punct Punct.colon
                            ⟨skipFrom bs kref.next, skipFrom bs kref.next + 1⟩ ::
                          pv.tokens ++ r.tokens,
                        members := (kref.name, pv.value) :: r.members,
                        next := r.next,
                        consumed := by
                          have h0 := kref.consumed
                          have hs1 := skipFrom_ge bs kref.next
                          have hs2 := skipFrom_ge bs (skipFrom bs kref.next + 1)
                          have h1 := pv.consumed; have h2 := r.moved; omega }
      else .fail (.invalid (.expectedColon (skipFrom bs kref.next)))

def refObjectInside (bs : Bytes) (first ir : Nat) :
    LeanLLVM.JSON.Step (RefInside first) :=
  if ByteAtB bs first 0x7D then
    .done { tokens := [Token.punct Punct.closeBrace ⟨first, first + 1⟩],
            value := .object [], next := first + 1, consumed := by omega }
  else
    match refObjectMember bs first ir with
    | .fail e => .fail e
    | .done r =>
        .done { tokens := r.tokens, value := .object r.members, next := r.next,
                consumed := r.consumed }

/-! ## The value parser's container branches -/

theorem parseValue_bracket_depth_zero {bs : Bytes} {i depth : Nat}
    (hb : bs[i]? = some 0x5B) (hd : depth = 0) :
    parseValue bs i depth = .fail .depthExceeded := by
  rw [parseValue.eq_1]
  split <;> simp_all (config := { decide := true })

theorem parseValue_bracket_eq {bs : Bytes} {i depth : Nat}
    (hb : bs[i]? = some 0x5B) (hd : depth ≠ 0) :
    parseValue bs i depth =
      match refArrayInside bs (skipFrom bs (i + 1)) (depth - 1) with
      | .fail e => .fail e
      | .done r =>
          .done { tokens := Token.punct Punct.openBracket ⟨i, i + 1⟩ :: r.tokens,
                  value := r.value, next := r.next,
                  consumed := by
                    have h1 : i < skipFrom bs (i + 1) := by
                      have := skipFrom_ge bs (i + 1); omega
                    have h2 := r.consumed; omega } := by
  rw [parseValue.eq_1]
  split
  · simp_all (config := { decide := true })
  · simp only [if_neg hd, refArrayInside]
    by_cases hB : ByteAtB bs (skipFrom bs (i + 1)) 0x5D
    · simp only [byteAtB_eq_true_iff] at hB ⊢
      simp only [if_pos hB] <;> simp
    · simp only [byteAtB_eq_true_iff] at hB ⊢
      simp only [if_neg hB]
      cases hpv : parseValue bs (skipFrom bs (i + 1)) (depth - 1) with
      | fail e => simp [hpv]
      | done pv =>
          cases ht : parseElemsTail bs pv.next (depth - 1) with
          | fail e => simp [refElemsAfter, ht]
          | done t =>
              simp only [refElemsAfter, ht]
              by_cases hB2 : ByteAtB bs t.next 0x5D
              · simp only [byteAtB_eq_true_iff] at hB2 ⊢
                simp only [if_pos hB2] <;> simp [List.append_assoc]
              · simp only [byteAtB_eq_true_iff] at hB2 ⊢
                simp only [if_neg hB2]
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })

theorem parseValue_brace_depth_zero {bs : Bytes} {i depth : Nat}
    (hb : bs[i]? = some 0x7B) (hd : depth = 0) :
    parseValue bs i depth = .fail .depthExceeded := by
  rw [parseValue.eq_1]
  split <;> simp_all (config := { decide := true })

theorem parseValue_brace_eq {bs : Bytes} {i depth : Nat}
    (hb : bs[i]? = some 0x7B) (hd : depth ≠ 0) :
    parseValue bs i depth =
      match refObjectInside bs (skipFrom bs (i + 1)) (depth - 1) with
      | .fail e => .fail e
      | .done r =>
          .done { tokens := Token.punct Punct.openBrace ⟨i, i + 1⟩ :: r.tokens,
                  value := r.value, next := r.next,
                  consumed := by
                    have h1 : i < skipFrom bs (i + 1) := by
                      have := skipFrom_ge bs (i + 1); omega
                    have h2 := r.consumed; omega } := by
  rw [parseValue.eq_1]
  split
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp only [if_neg hd, refObjectInside]
    by_cases hB : ByteAtB bs (skipFrom bs (i + 1)) 0x7D
    · simp only [byteAtB_eq_true_iff] at hB ⊢
      simp only [if_pos hB] <;> simp
    · simp only [byteAtB_eq_true_iff] at hB ⊢
      simp only [if_neg hB]
      simp only [refObjectMember]
      cases hk : parseKey bs (skipFrom bs (i + 1)) with
      | fail e => simp [hk]
      | done kref =>
          dsimp only
          by_cases hcolon : ByteAtB bs (skipFrom bs kref.next) 0x3A = true
          · have hinl : (!ByteAtB bs (skipFrom bs kref.next) 0x3A) = false := by
              rw [hcolon]; rfl
            rw [if_pos hcolon, if_neg (by rw [hinl]; simp)]
            cases hv : parseValue bs
                (skipFrom bs (skipFrom bs kref.next + 1)) (depth - 1) with
            | fail e => simp [hv]
            | done pv =>
                cases ht : parseMembersTail bs pv.next (depth - 1) with
                | fail e => simp [refMembersAfter, ht]
                | done t =>
                    simp only [refMembersAfter, ht]
                    by_cases hB2 : ByteAtB bs t.next 0x7D
                    · simp only [byteAtB_eq_true_iff] at hB2 ⊢
                      simp only [if_pos hB2] <;> simp [List.append_assoc]
                    · simp only [byteAtB_eq_true_iff] at hB2 ⊢
                      simp only [if_neg hB2]
          · have hinl : (!ByteAtB bs (skipFrom bs kref.next) 0x3A) = true := by
              cases hv : ByteAtB bs (skipFrom bs kref.next) 0x3A with
              | false => rfl
              | true => exact absurd hv hcolon
            rw [if_neg hcolon, if_pos hinl] <;> simp
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })
  · simp_all (config := { decide := true })

theorem parseValue_true_eq {bs : Bytes} {i depth : Nat} (hb : bs[i]? = some 0x74) :
    parseValue bs i depth =
      parseLiteral bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide) := by
  rw [parseValue.eq_1]
  split <;> simp_all (config := { decide := true })

theorem parseValue_false_eq {bs : Bytes} {i depth : Nat} (hb : bs[i]? = some 0x66) :
    parseValue bs i depth =
      parseLiteral bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false (by decide) := by
  rw [parseValue.eq_1]
  split <;> simp_all (config := { decide := true })

theorem parseValue_null_eq {bs : Bytes} {i depth : Nat} (hb : bs[i]? = some 0x6E) :
    parseValue bs i depth =
      parseLiteral bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide) := by
  rw [parseValue.eq_1]
  split <;> simp_all (config := { decide := true })

theorem parseValue_number_eq {bs : Bytes} {i depth : Nat} {b : UInt8}
    (hb : bs[i]? = some b) (hnum : (decide (b = 0x2D) || IsDigitB b) = true) :
    parseValue bs i depth = parseNumber bs i := by
  rw [parseValue.eq_1]
  split
  · simp_all (config := { decide := true })
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp [IsDigitB] at hnum <;> exact hnum)
  · rename_i bb x5 x4 x3 x2 x1 x0 heq
    rw [hb] at heq
    cases heq <;> rw [if_pos hnum]

theorem parseValue_unexpected_eq {bs : Bytes} {i depth : Nat} {b : UInt8}
    (hb : bs[i]? = some b)
    (hnot : (decide (b = 0x2D) || IsDigitB b) = false)
    (hspecial : b ≠ 0x5B ∧ b ≠ 0x7B ∧ b ≠ 0x22 ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6E) :
    parseValue bs i depth = .fail (.invalid (.unexpectedByte i b)) := by
  rw [parseValue.eq_1]
  split
  · simp_all (config := { decide := true })
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i heq
    rw [hb] at heq
    cases heq <;> (simp at hspecial <;> exact hspecial)
  · rename_i bb x5 x4 x3 x2 x1 x0 heq
    rw [hb] at heq
    cases heq <;> rw [if_neg (by rw [hnot]; simp)]

end Zjson.ParserProof.ReferenceFull

#print axioms Zjson.ParserProof.ReferenceFull.refBytes
#print axioms Zjson.ParserProof.ReferenceFull.refBytes_eq_docBytes
#print axioms Zjson.ParserProof.ReferenceFull.refBytes_eq_literal
#print axioms Zjson.ParserProof.ReferenceFull.SimInv
#print axioms Zjson.ParserProof.ReferenceFull.refBytes_getElem?
#print axioms Zjson.ParserProof.ReferenceFull.simInv_of_coveredPre
#print axioms Zjson.ParserProof.ReferenceFull.simInv_of_step
#print axioms Zjson.ParserProof.ReferenceFull.entryArray_getD_le
#print axioms Zjson.ParserProof.ReferenceFull.epAt_le_n
#print axioms Zjson.ParserProof.ReferenceFull.staged_index_real
#print axioms Zjson.ParserProof.ReferenceFull.staged_succ_of_delim
#print axioms Zjson.ParserProof.ReferenceFull.staged_succ_of_quoteClose
#print axioms Zjson.ParserProof.ReferenceFull.staged_succ_of_scalar
#print axioms Zjson.ParserProof.ReferenceFull.staged_succ_of_quoteOpen
#print axioms Zjson.ParserProof.ReferenceFull.alignByte_eq_docU8_getD
#print axioms Zjson.ParserProof.ReferenceFull.literal_drop
#print axioms Zjson.ParserProof.ReferenceFull.literal_getElem?
#print axioms Zjson.ParserProof.ReferenceFull.isWsSpace_eq_isSpaceB
#print axioms Zjson.ParserProof.ReferenceFull.skipFrom_eq_self_of_not_space
#print axioms Zjson.ParserProof.ReferenceFull.alignCarry_outside_of_no_entry
#print axioms Zjson.ParserProof.ReferenceFull.alignCarry_outside_of_delim_successor
#print axioms Zjson.ParserProof.ReferenceFull.RefInside
#print axioms Zjson.ParserProof.ReferenceFull.RefElemsAfter
#print axioms Zjson.ParserProof.ReferenceFull.RefMembersAfter
#print axioms Zjson.ParserProof.ReferenceFull.RefMember
#print axioms Zjson.ParserProof.ReferenceFull.refElemsAfter
#print axioms Zjson.ParserProof.ReferenceFull.refMembersAfter
#print axioms Zjson.ParserProof.ReferenceFull.refArrayInside
#print axioms Zjson.ParserProof.ReferenceFull.refObjectMember
#print axioms Zjson.ParserProof.ReferenceFull.refObjectInside
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_bracket_depth_zero
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_bracket_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_brace_depth_zero
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_brace_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_true_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_false_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_null_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_number_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseValue_unexpected_eq
