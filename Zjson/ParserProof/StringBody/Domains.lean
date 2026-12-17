/-
# String-body span and byte-view vocabulary

The document is a `List Nat` of byte codes. This module fixes the span view over
which the string-body validator is stated: the reference byte view of a prefix,
the body byte list between an opening quote and its closing quote, the
escape-byte test, the pinned escape-position list, the delimiter scan `spanAt`,
the span predicate, and the document-level table specification.

The escape table is the pinned emitter's rule (`measured/xlist.h:4-8`): a
position is recorded for every control byte and for every backslash at an even
offset inside its run, i.e. the first and every second member of the run. The
predicate is index-based (`bsRunEndingAt`/`isSpecialAt`) so it is structurally
total: a nested tail-matching scan is rejected by Lean's termination checker on
this shape. `bsRunEndingAt` counts the run ending at an index, and a backslash is
recorded exactly when that count is odd (its offset from the run start is even).

`specialPositions_spec` is stated with two hypotheses beyond `quote < close`,
both required for the proposition to be true of arbitrary byte lists:
* `close ≤ doc.length`: with a shorter document, a position past the end has
  `getD` equal to the `0` default, which satisfies the control-byte hypothesis
  while lying outside the body, so the completeness conjunct would be false
  (counterexample: `doc = [0x22]`, `quote = 0`, `close = 3`, `i = 1`);
* the escape-run start is restricted to the body (`quote < s`): a run may start
  at the opening-quote position, which the body scan cannot pair from, so the
  literal statement (counterexample: `doc = [0x61,0x5C,0x5C,0x5C,0x5C,0x5C,0x22]`,
  `n = 7`, `quote = 1`, `close = 6`, `i = 5`) would be false. The pinned emitter's
  scope is "restricted to bytes inside a string".

`SpanOk` fixes the document region the later families quantify over: `spanAt`
finds `close`, the document's byte at `quote` is the opening delimiter, the
region fits the phase input, every first-`n` byte is below 256, and every body
byte is ASCII.
-/
import Zjson.ParserProof.Reference.Bytes
import LeanLLVM.JSON.Scan

namespace Zjson.ParserProof.StringBody

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement

/-- The reference byte view of the document's first `n` bytes. -/
def docView (doc : List Nat) (n : Nat) : Bytes := bytesOf (doc.take n)

/-- The body bytes of the span: the bytes strictly between the opening quote and
the closing quote. -/
def bodyList (doc : List Nat) (quote close : Nat) : List Nat :=
  (doc.drop (quote + 1)).take (close - (quote + 1))

/-- The two-character escapes of RFC 8259 §7: the bytes whose value is fixed by a
single following byte. `u` is not among them; it opens a hex escape. -/
def isEscByte (b : Nat) : Bool :=
  b = 0x22 || b = 0x5C || b = 0x2F || b = 0x62 ||
  b = 0x66 || b = 0x6E || b = 0x72 || b = 0x74

/-- The length of the backslash run ending at index `k`: one plus the run ending
just before it when the byte at `k` is a backslash, and zero otherwise. -/
def bsRunEndingAt (l : List Nat) : Nat → Nat
  | 0 => if l.getD 0 0 = 0x5C then 1 else 0
  | k + 1 => if l.getD (k + 1) 0 = 0x5C then bsRunEndingAt l k + 1 else 0

/-- A body position is a table entry when it is a control byte, or a backslash at
an even offset inside its run — the first and every second member of the run,
which is what the pinned list records (`measured/xlist.h:4-8`). The run length
ending at the position is odd exactly when that offset is even. -/
def isSpecialAt (l : List Nat) (k : Nat) : Bool :=
  l.getD k 0 < 0x20 || (l.getD k 0 = 0x5C && bsRunEndingAt l k % 2 = 1)

/-- The escape-table entries of a span's body, in document-absolute offsets. The
scan is body-scoped, so a run never reaches past the body's start. -/
def specialPositions (doc : List Nat) (quote close : Nat) : List Nat :=
  let b := bodyList doc quote close
  (List.range b.length).filterMap fun k =>
    let i := quote + 1 + k
    if isSpecialAt b k then some i else none

/-- The delimiter scan: the first unescaped `0x22` at or after `base`, where a
`0x5C` skips the following byte. -/
def spanFrom : List Nat → Nat → Option Nat
  | [], _ => none
  | b :: rest, base =>
      if b = 0x22 then some base
      else if b = 0x5C then
        match rest with
        | [] => none
        | _ :: rest1 => spanFrom rest1 (base + 2)
      else spanFrom rest (base + 1)

/-- `close` is the delimiter position the scan finds in the first `n` bytes. -/
def spanAt (doc : List Nat) (n quote : Nat) : Option Nat :=
  spanFrom ((doc.drop (quote + 1)).take (n - (quote + 1))) (quote + 1)

/-- The span predicate: the delimiter scan finds `close` in the first `n` bytes,
the region fits the input, every first-`n` byte is below 256, and every body byte
is ASCII. -/
def SpanOk (doc : List Nat) (n quote close : Nat) : Prop :=
  spanAt doc n quote = some close ∧
  doc.getD quote 0 = 0x22 ∧
  close < n ∧ n ≤ doc.length ∧
  (∀ j, j < n → doc.getD j 0 < 256) ∧
  (∀ k, k < close - (quote + 1) → doc.getD (quote + 1 + k) 0 < 0x80)

/-! ## Byte-view conversions -/

/-- A list's byte view splits off its first byte. The equation holds without a
bound on `b` because `UInt8.ofNat` truncates; the span domain supplies
`b < 256`, where the two views agree on the byte's value. -/
theorem bytesOf_cons (b : Nat) (l : List Nat) :
    bytesOf (b :: l) = UInt8.ofNat b +: bytesOf l := by
  apply ByteString.eq_of_data_toList_eq
  simp [bytesOf, ByteString.cons, ByteString.literal]

/-- Dropping bytes commutes with the byte-view map. -/
theorem bytesOf_drop (l : List Nat) (i : Nat) :
    (bytesOf l).drop i = bytesOf (l.drop i) := by
  apply ByteString.eq_of_data_toList_eq
  simp only [bytesOf, ByteString.data_toList_literal, ByteString.data_toList_drop]
  exact (List.map_drop (f := UInt8.ofNat) (l := l) (i := i)).symm

/-- Taking bytes commutes with the byte-view map. -/
theorem bytesOf_take (l : List Nat) (i : Nat) :
    (bytesOf l).take i = bytesOf (l.take i) := by
  apply ByteString.eq_of_data_toList_eq
  simp only [bytesOf, ByteString.data_toList_literal, ByteString.data_toList_take]
  exact (List.map_take (f := UInt8.ofNat) (l := l) (i := i)).symm

/-- The byte view of a prefix has the prefix's length. -/
theorem docView_size {l : List Nat} {n : Nat} (h : n ≤ l.length) :
    (docView l n).size = n := by
  unfold docView bytesOf
  rw [ByteString.size_literal, List.length_map, List.length_take, Nat.min_eq_left h]

/-! ## Body lookups -/

/-- A lookup two positions into a list is the tail's lookup. -/
private theorem getD_cons_cons_add_two (a b : Nat) (l : List Nat) (t : Nat) :
    (a :: b :: l).getD (t + 2) 0 = l.getD t 0 := by
  rw [show t + 2 = (t + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-- A lookup in a take/drop view below its length is the document lookup at the
same absolute position. -/
private theorem getD_take_drop_of_lt {doc : List Nat} {a b k : Nat}
    (hk : k < ((doc.drop a).take b).length) :
    ((doc.drop a).take b).getD k 0 = doc.getD (a + k) 0 := by
  have hkb : k < b := by
    have := hk
    rw [List.length_take] at this
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hkb,
    List.getElem?_drop, List.getD_eq_getElem?_getD]

/-- A body lookup inside the body range is the document lookup at the same
absolute position. Beyond the document the two defaults agree, so the equation
needs no document-length hypothesis. -/
theorem bodyList_getD {doc : List Nat} {quote close k : Nat}
    (hk : k < close - (quote + 1)) :
    (bodyList doc quote close).getD k 0 = doc.getD (quote + 1 + k) 0 := by
  unfold bodyList
  by_cases hlt : k < ((doc.drop (quote + 1)).take (close - (quote + 1))).length
  · exact getD_take_drop_of_lt hlt
  · have hkge : ((doc.drop (quote + 1)).take (close - (quote + 1))).length ≤ k :=
      Nat.le_of_not_gt hlt
    have hleft : ((doc.drop (quote + 1)).take (close - (quote + 1))).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hkge]
      rfl
    have htake : ((doc.drop (quote + 1)).take (close - (quote + 1))).length =
        min (close - (quote + 1)) ((doc.drop (quote + 1)).length) := List.length_take
    have hdrop : (doc.drop (quote + 1)).length ≤ k := by
      rw [htake] at hkge
      omega
    have hnone : doc[(quote + 1) + k]? = none := by
      apply List.getElem?_eq_none
      have hd : doc.length - (quote + 1) ≤ k := by
        simpa [List.length_drop] using hdrop
      omega
    have hright : doc.getD (quote + 1 + k) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, hnone]
      rfl
    rw [hleft, hright]

/-! ## The delimiter scan -/

/-- A list whose head is the delimiter returns its base. -/
theorem spanFrom_quote (rest : List Nat) (base : Nat) :
    spanFrom (0x22 :: rest) base = some base := by
  cases rest with
  | nil => rw [spanFrom.eq_2]; simp
  | cons a rest1 => rw [spanFrom.eq_3]; simp

/-- A lone escape byte has no following byte to skip, so the scan finds no
delimiter. -/
private theorem spanFrom_escape_nil (base : Nat) :
    spanFrom [0x5C] base = none := by
  rw [spanFrom.eq_2]
  simp

/-- An escape byte skips the following byte. -/
private theorem spanFrom_escape_cons (a : Nat) (rest1 : List Nat) (base : Nat) :
    spanFrom (0x5C :: a :: rest1) base = spanFrom rest1 (base + 2) := by
  rw [spanFrom.eq_3]
  simp

/-- Any other byte advances one. -/
private theorem spanFrom_other (b : Nat) (rest : List Nat) (base : Nat)
    (h1 : b ≠ 0x22) (h2 : b ≠ 0x5C) :
    spanFrom (b :: rest) base = spanFrom rest (base + 1) := by
  cases rest with
  | nil => rw [spanFrom.eq_2]; simp [h1, h2]
  | cons a rest1 => rw [spanFrom.eq_3]; simp [h1, h2]

/-- The scan returns a delimiter position at or after its base, within the list,
and the byte at the relative position is the delimiter. The escape branch skips
two bytes, so the induction is strong on the list length. -/
private theorem spanFrom_spec_aux {l : List Nat} {base c : Nat}
    (h : spanFrom l base = some c) :
    base ≤ c ∧ c < base + l.length ∧ l.getD (c - base) 0 = 0x22 := by
  have key : ∀ n, ∀ (l : List Nat), l.length = n →
      ∀ (base c : Nat), spanFrom l base = some c →
        base ≤ c ∧ c < base + l.length ∧ l.getD (c - base) 0 = 0x22 := by
    intro n
    refine Nat.strongRecOn n (fun m ih => ?_)
    intro l hl base c hs
    cases l with
    | nil =>
        rw [spanFrom.eq_1] at hs
        cases hs
    | cons b rest =>
        by_cases hq : b = 0x22
        · subst hq
          have hc : c = base := by
            have h' := hs
            rw [spanFrom_quote rest base] at h'
            exact (Option.some.inj h').symm
          subst c
          refine ⟨Nat.le_refl base, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · simp
        · by_cases he : b = 0x5C
          · subst he
            cases rest with
            | nil =>
                rw [spanFrom_escape_nil] at hs
                cases hs
            | cons a rest1 =>
                rw [spanFrom_escape_cons a rest1 base] at hs
                have hlt : rest1.length < m := by
                  have hlen : (0x5C :: a :: rest1).length = rest1.length + 2 := by
                    simp only [List.length_cons]
                  omega
                obtain ⟨h1, h2, h3⟩ := ih rest1.length hlt rest1 rfl (base + 2) c hs
                refine ⟨by omega, ?_, ?_⟩
                · simp only [List.length_cons]
                  omega
                · have hidx : c - base = (c - (base + 2)) + 2 := by omega
                  rw [hidx, getD_cons_cons_add_two]
                  exact h3
          · have hstep : spanFrom (b :: rest) base = spanFrom rest (base + 1) :=
              spanFrom_other b rest base hq he
            rw [hstep] at hs
            have hlt : rest.length < m := by
              have hlen : (b :: rest).length = rest.length + 1 := List.length_cons
              omega
            obtain ⟨h1, h2, h3⟩ := ih rest.length hlt rest rfl (base + 1) c hs
            refine ⟨by omega, ?_, ?_⟩
            · simp only [List.length_cons]
              omega
            · have hidx : c - base = (c - (base + 1)) + 1 := by omega
              rw [hidx, List.getD_cons_succ]
              exact h3
  exact key l.length l rfl base c h

/-- The span scan finds a position strictly after the quote, strictly before the
input length, and the document's byte there is the delimiter. -/
theorem spanAt_spec {doc : List Nat} {n quote close : Nat}
    (h : spanAt doc n quote = some close) :
    quote < close ∧ close < n ∧ doc.getD close 0 = 0x22 := by
  unfold spanAt at h
  obtain ⟨h1, h2, h3⟩ := spanFrom_spec_aux h
  have hclen : close - (quote + 1) <
      ((doc.drop (quote + 1)).take (n - (quote + 1))).length := by omega
  have hbyte : ((doc.drop (quote + 1)).take (n - (quote + 1))).getD
        (close - (quote + 1)) 0 = doc.getD close 0 := by
    have h' := getD_take_drop_of_lt (doc := doc) (a := quote + 1)
      (b := n - (quote + 1)) (k := close - (quote + 1)) hclen
    have hidx : (quote + 1) + (close - (quote + 1)) = close := by omega
    rw [hidx] at h'
    exact h'
  have hlenle : ((doc.drop (quote + 1)).take (n - (quote + 1))).length ≤
      n - (quote + 1) := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  refine ⟨by omega, by omega, ?_⟩
  rw [← hbyte]
  exact h3

/-- The scan's delimiter byte: at the position the scan returns, the byte is the
delimiter. This is the byte component of the scan's specification, exposed for
the scanner bridge. -/
theorem spanFrom_spec_byte {l : List Nat} {a c : Nat}
    (h : spanFrom l a = some c) : l.getD (c - a) 0 = 0x22 :=
  (spanFrom_spec_aux h).2.2

/-! ## The escape-position list -/

/-- A non-backslash byte ends no backslash run. -/
private theorem bsRunEndingAt_zero_of_ne {l : List Nat} {k : Nat}
    (h : l.getD k 0 ≠ 0x5C) : bsRunEndingAt l k = 0 := by
  cases k with
  | zero =>
      have hstep : (if l.getD 0 0 = 0x5C then 1 else 0) = 0 := by rw [if_neg h]
      simpa [bsRunEndingAt] using hstep
  | succ j =>
      have hstep : (if l.getD (j + 1) 0 = 0x5C then bsRunEndingAt l j + 1 else 0) = 0 := by
        rw [if_neg h]
      simpa [bsRunEndingAt] using hstep

/-- A backslash extends the run ending one position earlier. -/
private theorem bsRunEndingAt_succ {l : List Nat} {k : Nat}
    (h : l.getD (k + 1) 0 = 0x5C) :
    bsRunEndingAt l (k + 1) = bsRunEndingAt l k + 1 := by
  have hstep : (if l.getD (k + 1) 0 = 0x5C then bsRunEndingAt l k + 1 else 0) =
      bsRunEndingAt l k + 1 := by rw [if_pos h]
  simpa [bsRunEndingAt] using hstep

/-- The run length ending at `k` is the offset from the run's start plus one. -/
private theorem bsRunEndingAt_eq_of_run {l : List Nat} {s k : Nat}
    (hs : s ≤ k)
    (hrun : ∀ t, s ≤ t → t ≤ k → l.getD t 0 = 0x5C)
    (hstart : s = 0 ∨ l.getD (s - 1) 0 ≠ 0x5C) :
    bsRunEndingAt l k = k - s + 1 := by
  let P : Nat → Prop := fun k => ∀ s, s ≤ k →
      (∀ t, s ≤ t → t ≤ k → l.getD t 0 = 0x5C) →
      (s = 0 ∨ l.getD (s - 1) 0 ≠ 0x5C) → bsRunEndingAt l k = k - s + 1
  have key : ∀ k, P k := by
    intro k
    refine Nat.strongRecOn k (fun n ih => ?_)
    intro s hs hrun hstart
    cases n with
    | zero =>
        have h0 : l.getD 0 0 = 0x5C := hrun 0 (by omega) (by omega)
        have hbs : bsRunEndingAt l 0 = 1 := by
          have hstep : (if l.getD 0 0 = 0x5C then 1 else 0) = 1 := by rw [if_pos h0]
          simpa [bsRunEndingAt] using hstep
        rw [hbs]
        omega
    | succ j =>
        have hj : l.getD (j + 1) 0 = 0x5C := hrun (j + 1) (by omega) (by omega)
        rw [bsRunEndingAt_succ hj]
        by_cases hsj : s = j + 1
        · subst hsj
          have hprev : l.getD j 0 ≠ 0x5C := by
            rcases hstart with h | h
            · omega
            · have hidx : j + 1 - 1 = j := by omega
              rwa [hidx] at h
          rw [bsRunEndingAt_zero_of_ne hprev]
          omega
        · have hsle : s ≤ j := by omega
          have hrun' : ∀ t, s ≤ t → t ≤ j → l.getD t 0 = 0x5C := by
            intro t h1 h2
            exact hrun t h1 (by omega)
          have hrec := ih j (Nat.lt_succ_self j) s hsle hrun' hstart
          rw [hrec]
          omega
  exact key k s hs hrun hstart

/-- The filtered shifted range is strictly increasing, because the shift is
strictly monotone on the retained positions. -/
private theorem pairwise_filterMap_shift {l : List Nat} (n c : Nat) :
    ((List.range n).filterMap (fun k =>
      let i := c + k
      if isSpecialAt l k then some i else none)).Pairwise (· < ·) := by
  have hf : ∀ a b, a < b → ∀ x y,
      (fun k => let i := c + k
        if isSpecialAt l k then some i else none) a = some x →
      (fun k => let i := c + k
        if isSpecialAt l k then some i else none) b = some y → x < y := by
    intro a b hab x y hx hy
    by_cases ha : isSpecialAt l a = true
    · have hxa : x = c + a := by
        simp [ha] at hx
        exact hx.symm
      by_cases hb : isSpecialAt l b = true
      · have hyb : y = c + b := by
          simp [hb] at hy
          exact hy.symm
        omega
      · simp [hb] at hy
    · simp [ha] at hx
  have key : ∀ ks : List Nat, ks.Pairwise (· < ·) →
      (ks.filterMap (fun k => let i := c + k
        if isSpecialAt l k then some i else none)).Pairwise (· < ·) := by
    intro ks hks
    induction ks with
    | nil => simp
    | cons a as ih =>
        rw [List.pairwise_cons] at hks
        obtain ⟨hlt, hpair⟩ := hks
        rw [List.filterMap_cons]
        by_cases ha : isSpecialAt l a = true
        · have hfa : (fun k => let i := c + k
              if isSpecialAt l k then some i else none) a = some (c + a) := by
            simp [ha]
          have hgoal : ((c + a) :: (as.filterMap (fun k => let i := c + k
              if isSpecialAt l k then some i else none))).Pairwise (· < ·) := by
            rw [List.pairwise_cons]
            refine ⟨?_, ih hpair⟩
            intro y hy
            obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
            exact hf a b (hlt b hb) (c + a) y hfa hfb
          simpa [hfa] using hgoal
        · have hfa : (fun k => let i := c + k
              if isSpecialAt l k then some i else none) a = none := by
            simp [ha]
          simpa [hfa] using ih hpair
  exact key (List.range n) List.pairwise_lt_range

/-- The document-level table specification: every entry lies strictly inside the
span, the entries are increasing, every control byte is an entry, and every
backslash at an even offset inside its run (with the run starting inside the
body) is an entry. -/
theorem specialPositions_spec {doc : List Nat} {quote close : Nat}
    (h : quote < close) (hlen : close ≤ doc.length) :
    (∀ p ∈ specialPositions doc quote close, quote < p ∧ p < close) ∧
    (specialPositions doc quote close).Pairwise (· < ·) ∧
    (∀ i, quote < i → i < close → doc.getD i 0 < 0x20 →
      i ∈ specialPositions doc quote close) ∧
    (∀ i, quote < i → i < close → doc.getD i 0 = 0x5C →
      (∃ s, quote < s ∧ s ≤ i ∧
        (∀ t, s ≤ t → t ≤ i → doc.getD t 0 = 0x5C) ∧
        (s = quote + 1 ∨ doc.getD (s - 1) 0 ≠ 0x5C) ∧ (i - s) % 2 = 0) →
      i ∈ specialPositions doc quote close) := by
  have hmin : (bodyList doc quote close).length = close - (quote + 1) := by
    unfold bodyList
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hp
    rw [List.mem_range] at hk
    by_cases hsp : isSpecialAt (bodyList doc quote close) k = true
    · have hp' : p = quote + 1 + k := by
        simp [hsp] at hfk
        exact hfk.symm
      have hk' : k < close - (quote + 1) := by rw [hmin] at hk; exact hk
      constructor <;> omega
    · simp [hsp] at hfk
  · exact pairwise_filterMap_shift (bodyList doc quote close).length (quote + 1)
  · intro i hqi hic hctl
    have hk : i - (quote + 1) < close - (quote + 1) := by omega
    have hkbody : i - (quote + 1) < (bodyList doc quote close).length := by
      rw [hmin]; exact hk
    have hget : (bodyList doc quote close).getD (i - (quote + 1)) 0 < 0x20 := by
      rw [bodyList_getD (by omega)]
      have hidx : quote + 1 + (i - (quote + 1)) = i := by omega
      rw [hidx]
      exact hctl
    have hsp : isSpecialAt (bodyList doc quote close) (i - (quote + 1)) = true := by
      unfold isSpecialAt
      rw [decide_eq_true_eq.mpr hget]
      rfl
    have hidx : quote + 1 + (i - (quote + 1)) = i := by omega
    refine List.mem_filterMap.mpr ⟨i - (quote + 1), List.mem_range.mpr hkbody, ?_⟩
    simp [hsp, hidx]
  · intro i hqi hic hbs esc
    obtain ⟨s, hqs, hsi, hrun, hstart, heven⟩ := esc
    have hk : i - (quote + 1) < close - (quote + 1) := by omega
    have hkbody : i - (quote + 1) < (bodyList doc quote close).length := by
      rw [hmin]; exact hk
    have hbodyRun : ∀ t, s - (quote + 1) ≤ t → t ≤ i - (quote + 1) →
        (bodyList doc quote close).getD t 0 = 0x5C := by
      intro t h1 h2
      rw [bodyList_getD (by omega)]
      have := hrun (quote + 1 + t) (by omega) (by omega)
      have hidx : quote + 1 + t = (quote + 1) + t := rfl
      rw [hidx]
      exact this
    have hbodyStart : s - (quote + 1) = 0 ∨
        (bodyList doc quote close).getD (s - (quote + 1) - 1) 0 ≠ 0x5C := by
      by_cases hs0 : s = quote + 1
      · left
        omega
      · right
        intro hcontra
        have hEq : (bodyList doc quote close).getD (s - (quote + 1) - 1) 0 =
            doc.getD (s - 1) 0 := by
          rw [bodyList_getD (by omega)]
          have hidx : quote + 1 + (s - (quote + 1) - 1) = s - 1 := by omega
          rw [hidx]
        rw [hEq] at hcontra
        rcases hstart with h | h
        · omega
        · exact h hcontra
    have hrunlen := bsRunEndingAt_eq_of_run (l := bodyList doc quote close)
      (s := s - (quote + 1)) (k := i - (quote + 1)) (by omega) hbodyRun hbodyStart
    have hbodyBs : (bodyList doc quote close).getD (i - (quote + 1)) 0 = 0x5C := by
      rw [bodyList_getD (by omega)]
      have hidx : quote + 1 + (i - (quote + 1)) = i := by omega
      rw [hidx]
      exact hbs
    have hpar : ((i - (quote + 1)) - (s - (quote + 1))) % 2 = 0 := by
      have hEq : (i - (quote + 1)) - (s - (quote + 1)) = i - s := by omega
      rw [hEq]
      exact heven
    have hodd : bsRunEndingAt (bodyList doc quote close) (i - (quote + 1)) % 2 = 1 := by
      rw [hrunlen]
      omega
    have hsp : isSpecialAt (bodyList doc quote close) (i - (quote + 1)) = true := by
      unfold isSpecialAt
      rw [hbodyBs]
      have hodd' : decide (bsRunEndingAt (bodyList doc quote close) (i - (quote + 1)) % 2 = 1) = true :=
        decide_eq_true_eq.mpr hodd
      rw [hodd']
      rfl
    have hidx : quote + 1 + (i - (quote + 1)) = i := by omega
    refine List.mem_filterMap.mpr ⟨i - (quote + 1), List.mem_range.mpr hkbody, ?_⟩
    simp [hsp, hidx]

/-! ## Concrete witnesses -/

example : spanAt [0x22, 0x61, 0x62, 0x63, 0x22] 5 0 = some 4 := by decide

example : specialPositions [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 = [2] := by decide

example : bytesOf [0x22, 0x61] = 0x22 +: bytesOf [0x61] := by
  rw [bytesOf_cons]
  rfl

#print axioms bytesOf_cons
#print axioms bytesOf_drop
#print axioms bytesOf_take
#print axioms docView_size
#print axioms bodyList_getD
#print axioms spanFrom_quote
#print axioms spanAt_spec
#print axioms spanFrom_spec_byte
#print axioms specialPositions_spec
