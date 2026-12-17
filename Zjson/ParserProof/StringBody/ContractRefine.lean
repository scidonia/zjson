/-
# T3 contract refinement and separation

The relation between the body verdict and the recorded extern contracts: the
semantic verdict realizes `ValidateBodyPost` and `StringBodyPost` on the body
snapshot and the body-scoped escape-table slice, and the validate-body post is
shown to permit acceptance of any pre-state, so the post carries no validity
content of its own.

Every refusal offset the validator reports lies strictly inside the body, so the
form-`0` refusal bounds and `ValidateBodyPost`'s `off < close` are discharged
from the verdict itself rather than from a scan hypothesis. The table slice the
refinement consumes is `specialPositions`' body-scoped list (the caller's
`hxp`/`hxpLen`); the accept cursor is the first index whose entry reaches
`close`, which is the identity on a slice whose entries all lie below `close`.

Nothing here claims the pinned emitter builds that slice, and nothing here
claims the post implies acceptance: the one-way realization is the contract's
stated direction, and `validateBodyPost_accepts_anything` is the separation.
-/
import Zjson.ParserProof.StringBody.Oracle
import Zjson.Externs.Contracts

namespace Zjson.ParserProof.StringBody

open LeanLLVM.JSON
open Zjson.Externs
open Zjson.ParserProof.Core

/-! ## Offsets lie inside the body -/

/-- The body list of a span whose close fits the document has the span's width. -/
private theorem bodyList_width {doc : List Nat} {quote close : Nat}
    (hlen : close ≤ doc.length) :
    (bodyList doc quote close).length = close - (quote + 1) := by
  unfold bodyList
  rw [List.length_take, List.length_drop, Nat.min_eq_left]
  omega

/-- A refusal position is at or after the start and strictly before the end of
the list it was found in. The recursive calls consume a complete prefix, so the
position advances exactly as much as the list shrinks. -/
private theorem bodyVerdictFrom_bounds_aux :
    ∀ (n : Nat) (b : List Nat), b.length = n →
      ∀ (p : Nat) (r : BodyReject) (o : Nat),
        bodyVerdictFrom b p = some (r, o) → p ≤ o ∧ o < p + b.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b hlen p r o h
    cases b with
    | nil => simp [bodyVerdictFrom] at h
    | cons b0 rest =>
      by_cases hb : b0 < 0x20
      · rw [bodyVerdictFrom_control b0 rest p hb] at h
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.le_refl p, by simp only [List.length_cons]; omega⟩
      · by_cases hs : b0 = 0x5C
        · subst hs
          cases rest with
          | nil =>
              simp [bodyVerdictFrom] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨Nat.le_refl p, by simp only [List.length_cons]; omega⟩
          | cons e rest1 =>
            by_cases he : isEscByte e = true
            · rw [bodyVerdictFrom_simple e rest1 p he] at h
              have hlt : rest1.length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨h1, h2⟩ := ih rest1.length hlt rest1 rfl (p + 2) r o h
              refine ⟨by omega, ?_⟩
              simp only [List.length_cons] at h2 ⊢
              omega
            · by_cases hu : e = 0x75
              · subst hu
                by_cases hshort : rest1.length < 4
                · rw [bodyVerdictFrom_uchar_ended rest1 p hshort] at h
                  rw [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨Nat.le_refl p, by simp only [List.length_cons]; omega⟩
                · cases rest1 with
                  | nil => simp at hshort
                  | cons h0 t1 => cases t1 with
                    | nil => simp at hshort
                    | cons h1 t2 => cases t2 with
                      | nil => simp at hshort
                      | cons h2 t3 => cases t3 with
                        | nil => simp at hshort
                        | cons h3 rest2 =>
                          cases hx : hex4Nat h0 h1 h2 h3 with
                          | none =>
                              rw [bodyVerdictFrom_uchar_badHex hx] at h
                              rw [Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              exact ⟨Nat.le_refl p,
                                by simp only [List.length_cons]; omega⟩
                          | some c =>
                              by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                              · by_cases hshape2 : ∃ l0 l1 l2 l3 rest3,
                                    rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hshape2
                                  cases hy : hex4Nat l0 l1 l2 l3 with
                                  | none =>
                                      rw [bodyVerdictFrom_pair_badHex hx hhi hy] at h
                                      rw [Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨Nat.le_refl p,
                                        by simp only [List.length_cons]; omega⟩
                                  | some lo =>
                                      by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                      · cases hnc : IsNoncharacter
                                            (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) with
                                        | true =>
                                            rw [bodyVerdictFrom_pair_noncharacter hx hhi hy hlo hnc] at h
                                            rw [Option.some.injEq, Prod.mk.injEq] at h
                                            obtain ⟨rfl, rfl⟩ := h
                                            exact ⟨Nat.le_refl p,
                                              by simp only [List.length_cons]; omega⟩
                                        | false =>
                                            rw [bodyVerdictFrom_pair hx hhi hy hlo hnc] at h
                                            have hlt : rest3.length < n := by
                                              simp only [List.length_cons] at hlen ⊢; omega
                                            obtain ⟨h1', h2'⟩ :=
                                              ih rest3.length hlt rest3 rfl (p + 12) r o h
                                            refine ⟨by omega, ?_⟩
                                            simp only [List.length_cons] at h2' ⊢
                                            omega
                                      · rw [bodyVerdictFrom_pair_badLow hx hhi hy hlo] at h
                                        rw [Option.some.injEq, Prod.mk.injEq] at h
                                        obtain ⟨rfl, rfl⟩ := h
                                        exact ⟨Nat.le_refl p,
                                          by simp only [List.length_cons]; omega⟩
                                · rw [bodyVerdictFrom_pair_fail hx hhi (by
                                        intro l0 l1 l2 l3 rest3 heq
                                        exact hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩)] at h
                                  rw [Option.some.injEq, Prod.mk.injEq] at h
                                  obtain ⟨rfl, rfl⟩ := h
                                  exact ⟨Nat.le_refl p,
                                    by simp only [List.length_cons]; omega⟩
                              · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                · rw [bodyVerdictFrom_uchar_low hx hhi hlo] at h
                                  rw [Option.some.injEq, Prod.mk.injEq] at h
                                  obtain ⟨rfl, rfl⟩ := h
                                  exact ⟨Nat.le_refl p,
                                    by simp only [List.length_cons]; omega⟩
                                · cases hnc : IsNoncharacter c with
                                  | true =>
                                      rw [bodyVerdictFrom_noncharacter hx hhi hlo hnc] at h
                                      rw [Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      exact ⟨Nat.le_refl p,
                                        by simp only [List.length_cons]; omega⟩
                                  | false =>
                                      rw [bodyVerdictFrom_uchar hx hhi hlo hnc] at h
                                      have hlt : rest2.length < n := by
                                        simp only [List.length_cons] at hlen ⊢; omega
                                      obtain ⟨h1', h2'⟩ :=
                                        ih rest2.length hlt rest2 rfl (p + 6) r o h
                                      refine ⟨by omega, ?_⟩
                                      simp only [List.length_cons] at h2' ⊢
                                      omega
              · have he' : isEscByte e = false := by
                  cases hE : isEscByte e <;> simp_all
                rw [bodyVerdictFrom_escape_bad e rest1 p he' hu] at h
                rw [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨Nat.le_refl p, by simp only [List.length_cons]; omega⟩
        · rw [bodyVerdictFrom_ascii b0 rest p hb hs] at h
          have hlt : rest.length < n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨h1, h2⟩ := ih rest.length hlt rest rfl (p + 1) r o h
          refine ⟨by omega, ?_⟩
          simp only [List.length_cons] at h2 ⊢
          omega

private theorem bodyVerdictFrom_bounds {b : List Nat} {p : Nat} {r : BodyReject} {o : Nat}
    (h : bodyVerdictFrom b p = some (r, o)) :
    p ≤ o ∧ o < p + b.length :=
  bodyVerdictFrom_bounds_aux b.length b rfl p r o h

/-- A refusal offset of a span lies in `[quote + 1, close)`. The upper bound is
strict: every refusal position is a byte of the body, so it precedes the
closing quote. -/
private theorem bodyVerdict_offset_bounds {doc : List Nat} {quote close : Nat}
    {r : BodyReject} {off : Nat}
    (hlen : close ≤ doc.length)
    (h : bodyVerdict doc quote close = some (r, off)) :
    quote + 1 ≤ off ∧ off < close := by
  have hw : (bodyList doc quote close).length = close - (quote + 1) :=
    bodyList_width hlen
  have hq : quote + 1 ≤ close := by
    rcases Nat.lt_or_ge close (quote + 1) with hlt | hge
    · exfalso
      have hz : close - (quote + 1) = 0 := by omega
      have hnil : bodyList doc quote close = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hw]; exact hz)
      unfold bodyVerdict at h
      rw [hnil] at h
      simp [bodyVerdictFrom] at h
    · exact hge
  obtain ⟨h1, h2⟩ := bodyVerdictFrom_bounds h
  refine ⟨h1, ?_⟩
  rw [hw] at h2
  omega

/-! ## A body with no table entry accepts -/

/-- Extending a list by a non-backslash leaves every run length one position
later unchanged. -/
private theorem bsRunEndingAt_cons_succ {b : Nat} (hb : b ≠ 0x5C) (rest : List Nat)
    (k : Nat) : bsRunEndingAt (b :: rest) (k + 1) = bsRunEndingAt rest k := by
  induction k with
  | zero => simp [bsRunEndingAt, hb]
  | succ k ih =>
      have hstep : bsRunEndingAt (b :: rest) ((k + 1) + 1) =
          (if (b :: rest).getD ((k + 1) + 1) 0 = 0x5C then
            bsRunEndingAt (b :: rest) (k + 1) + 1 else 0) := rfl
      have hget : (b :: rest).getD ((k + 1) + 1) 0 = rest.getD (k + 1) 0 :=
        List.getD_cons_succ
      have hlast : bsRunEndingAt rest (k + 1) =
          (if rest.getD (k + 1) 0 = 0x5C then bsRunEndingAt rest k + 1 else 0) := rfl
      rw [hstep, hget, ih, hlast]

/-- The special-byte test is unchanged one position into a list whose head is
not a backslash. -/
private theorem isSpecialAt_cons_succ {b : Nat} (hb : b ≠ 0x5C) (rest : List Nat)
    (k : Nat) : isSpecialAt (b :: rest) (k + 1) = isSpecialAt rest k := by
  unfold isSpecialAt
  rw [List.getD_cons_succ, bsRunEndingAt_cons_succ hb]

/-- A body with no special byte accepts: every byte is an ordinary string byte,
so the walk advances one position at a time and never refuses. -/
private theorem bodyVerdictFrom_none_of_noSpecial {b : List Nat} :
    ∀ (p : Nat), (∀ k, k < b.length → isSpecialAt b k = false) →
      bodyVerdictFrom b p = none := by
  induction b with
  | nil => intro p _; rfl
  | cons b0 rest ih =>
      intro p h
      have h0 : isSpecialAt (b0 :: rest) 0 = false := h 0 (by simp)
      have hb0c : ¬ b0 < 0x20 := by
        intro hc
        have ht : isSpecialAt (b0 :: rest) 0 = true := by
          unfold isSpecialAt
          have hg : (b0 :: rest).getD 0 0 = b0 := rfl
          rw [hg, decide_eq_true_eq.mpr hc]
          rfl
        rw [h0] at ht
        exact Bool.noConfusion ht
      have hb0 : b0 ≠ 0x5C := by
        intro hs
        subst hs
        have ht : isSpecialAt (0x5C :: rest) 0 = true := by
          unfold isSpecialAt
          have hr : bsRunEndingAt (0x5C :: rest) 0 = 1 := by
            simp [bsRunEndingAt]
          have hby : (0x5C :: rest).getD 0 0 = 0x5C := rfl
          have hm : bsRunEndingAt (0x5C :: rest) 0 % 2 = 1 := by
            rw [hr]
          rw [hby, decide_eq_true_eq.mpr hm]
          decide
        rw [h0] at ht
        exact Bool.noConfusion ht
      rw [bodyVerdictFrom_ascii b0 rest p hb0c hb0]
      exact ih (p + 1) (fun k hk => by
        have hstep : isSpecialAt (b0 :: rest) (k + 1) = false :=
          h (k + 1) (by simp only [List.length_cons]; omega)
        rwa [isSpecialAt_cons_succ hb0 rest k] at hstep)

/-- A refusing span's table slice is nonempty: the refusal position is a control
byte or a backslash at an even offset inside its run, and every such position is
an entry. -/
private theorem specialPositions_ne_nil_of_verdict {doc : List Nat} {quote close : Nat}
    {r : BodyReject} {off : Nat}
    (h : bodyVerdict doc quote close = some (r, off)) :
    specialPositions doc quote close ≠ [] := by
  intro hemp
  have hnone : bodyVerdict doc quote close = none := by
    unfold bodyVerdict
    refine bodyVerdictFrom_none_of_noSpecial (quote + 1) (fun k hk => ?_)
    cases hh : isSpecialAt (bodyList doc quote close) k with
    | true =>
        have hmem : quote + 1 + k ∈ specialPositions doc quote close := by
          unfold specialPositions
          refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
          simp [hh]
        rw [hemp] at hmem
        simp at hmem
    | false => rfl
  rw [hnone] at h
  cases h

/-! ## The accept cursor -/

/-- Walk the table from `j`, stopping at the first entry that reaches `close`
(constrained to at most `fuel` steps). -/
private def cutFrom (t : Nat → Nat) (close : Nat) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j => if t j < close then cutFrom t close fuel (j + 1) else j

private theorem cutFrom_ge (t : Nat → Nat) (close fuel j : Nat) :
    j ≤ cutFrom t close fuel j := by
  induction fuel generalizing j with
  | zero => simp only [cutFrom]; omega
  | succ fuel ih =>
      simp only [cutFrom]
      split
      · exact Nat.le_trans (Nat.le_succ j) (ih (j + 1))
      · exact Nat.le_refl j

private theorem cutFrom_le (t : Nat → Nat) (close fuel j : Nat) :
    cutFrom t close fuel j ≤ j + fuel := by
  induction fuel generalizing j with
  | zero => simp only [cutFrom]; omega
  | succ fuel ih =>
      simp only [cutFrom]
      split
      · have := ih (j + 1); omega
      · omega

/-- Every index the walk visits before stopping lies below `close`. -/
private theorem cutFrom_below (t : Nat → Nat) (close fuel j k : Nat)
    (h1 : j ≤ k) (h2 : k < cutFrom t close fuel j) :
    t k < close := by
  induction fuel generalizing j k with
  | zero =>
      simp only [cutFrom] at h2
      omega
  | succ fuel ih =>
      by_cases htc : t j < close
      · have h2' : k < cutFrom t close fuel (j + 1) := by
          simpa [cutFrom, htc] using h2
        rcases Nat.lt_or_ge j k with hlt | hle
        · exact ih (j + 1) k (by omega) h2'
        · have hk : k = j := by omega
          rw [hk]; exact htc
      · have h2' : k < j := by
          simpa [cutFrom, htc] using h2
        omega

/-- The walk stops only after the last entry below `close`: a sorted table's
below-`close` entries form the walk's initial segment. -/
private theorem cutFrom_max (t : Nat → Nat) {close nxp : Nat} :
    ∀ (fuel j k : Nat), j + fuel = nxp →
      (∀ i j', i < j' → j' < nxp → t i ≤ t j') →
      j ≤ k → k < nxp → t k < close → k < cutFrom t close fuel j := by
  intro fuel
  induction fuel with
  | zero =>
      intro j k hfuel hsort hjk hknxp hkclose
      simp only [cutFrom]
      omega
  | succ fuel ih =>
      intro j k hfuel hsort hjk hknxp hkclose
      by_cases htc : t j < close
      · have hcut : cutFrom t close (fuel + 1) j = cutFrom t close fuel (j + 1) := by
          simp [cutFrom, htc]
        rw [hcut]
        rcases Nat.lt_or_ge j k with hlt | hle
        · exact ih (j + 1) k (by omega) hsort (by omega) hknxp hkclose
        · have hk : k = j := by omega
          rw [hk]
          have := cutFrom_ge t close fuel (j + 1)
          omega
      · have hcut : cutFrom t close (fuel + 1) j = j := by
          simp [cutFrom, htc]
        rw [hcut]
        rcases Nat.lt_or_ge k j with hlt | hle
        · exact hlt
        · exfalso
          rcases Nat.lt_or_eq_of_le hle with hlt' | heq
          · have hs := hsort j k hlt' hknxp
            omega
          · rw [heq] at htc
            omega

/-! ## Table cells in the byte memory -/

/-- One written cell: the cell's first byte holds the value and the rest of the
cell is cleared. -/
private def mem1 (m : Mem) (p len v : Nat) : Mem :=
  { m with byte := fun i =>
      if p ≤ i ∧ i < p + len then (if i = p then v else 0) else m.byte i }

/-- Two written cells. -/
private def mem2 (m : Mem) (p1 len1 v1 p2 len2 v2 : Nat) : Mem :=
  { m with byte := fun i =>
      if p1 ≤ i ∧ i < p1 + len1 then (if i = p1 then v1 else 0)
      else if p2 ≤ i ∧ i < p2 + len2 then (if i = p2 then v2 else 0)
      else m.byte i }

/-- Three written cells. -/
private def mem3 (m : Mem) (p1 len1 v1 p2 len2 v2 p3 len3 v3 : Nat) : Mem :=
  { m with byte := fun i =>
      if p1 ≤ i ∧ i < p1 + len1 then (if i = p1 then v1 else 0)
      else if p2 ≤ i ∧ i < p2 + len2 then (if i = p2 then v2 else 0)
      else if p3 ≤ i ∧ i < p3 + len3 then (if i = p3 then v3 else 0)
      else m.byte i }

private theorem mem1_byte_cell {m : Mem} {p len v i : Nat}
    (h1 : p ≤ i) (h2 : i < p + len) :
    (mem1 m p len v).byte i = (if i = p then v else 0) := by
  simp [mem1, h1, h2]

private theorem mem1_byte_out {m : Mem} {p len v i : Nat}
    (h : ¬ (p ≤ i ∧ i < p + len)) :
    (mem1 m p len v).byte i = m.byte i := by
  simp [mem1, h]

private theorem mem2_byte_cell1 {m : Mem} {p1 len1 v1 p2 len2 v2 i : Nat}
    (h1 : p1 ≤ i) (h2 : i < p1 + len1) :
    (mem2 m p1 len1 v1 p2 len2 v2).byte i = (if i = p1 then v1 else 0) := by
  simp [mem2, h1, h2]

private theorem mem2_byte_cell2 {m : Mem} {p1 len1 v1 p2 len2 v2 i : Nat}
    (h0 : ¬ (p1 ≤ i ∧ i < p1 + len1)) (h1 : p2 ≤ i) (h2 : i < p2 + len2) :
    (mem2 m p1 len1 v1 p2 len2 v2).byte i = (if i = p2 then v2 else 0) := by
  simp [mem2, h0, h1, h2]

private theorem mem2_byte_out {m : Mem} {p1 len1 v1 p2 len2 v2 i : Nat}
    (h1 : ¬ (p1 ≤ i ∧ i < p1 + len1)) (h2 : ¬ (p2 ≤ i ∧ i < p2 + len2)) :
    (mem2 m p1 len1 v1 p2 len2 v2).byte i = m.byte i := by
  simp [mem2, h1, h2]

private theorem mem3_byte_cell1 {m : Mem} {p1 len1 v1 p2 len2 v2 p3 len3 v3 i : Nat}
    (h1 : p1 ≤ i) (h2 : i < p1 + len1) :
    (mem3 m p1 len1 v1 p2 len2 v2 p3 len3 v3).byte i = (if i = p1 then v1 else 0) := by
  simp [mem3, h1, h2]

private theorem mem3_byte_cell2 {m : Mem} {p1 len1 v1 p2 len2 v2 p3 len3 v3 i : Nat}
    (h0 : ¬ (p1 ≤ i ∧ i < p1 + len1)) (h1 : p2 ≤ i) (h2 : i < p2 + len2) :
    (mem3 m p1 len1 v1 p2 len2 v2 p3 len3 v3).byte i =
      (if i = p2 then v2 else 0) := by
  simp [mem3, h0, h1, h2]

private theorem mem3_byte_cell3 {m : Mem} {p1 len1 v1 p2 len2 v2 p3 len3 v3 i : Nat}
    (h0 : ¬ (p1 ≤ i ∧ i < p1 + len1)) (h1 : ¬ (p2 ≤ i ∧ i < p2 + len2))
    (h2 : p3 ≤ i) (h3 : i < p3 + len3) :
    (mem3 m p1 len1 v1 p2 len2 v2 p3 len3 v3).byte i =
      (if i = p3 then v3 else 0) := by
  simp [mem3, h0, h1, h2, h3]

private theorem mem3_byte_out {m : Mem} {p1 len1 v1 p2 len2 v2 p3 len3 v3 i : Nat}
    (h1 : ¬ (p1 ≤ i ∧ i < p1 + len1)) (h2 : ¬ (p2 ≤ i ∧ i < p2 + len2))
    (h3 : ¬ (p3 ≤ i ∧ i < p3 + len3)) :
    (mem3 m p1 len1 v1 p2 len2 v2 p3 len3 v3).byte i = m.byte i := by
  simp [mem3, h1, h2, h3]

/-- Two memories with equal bytes at a word's four positions have the same
32-bit word. -/
private theorem word32_congr {m m' : Mem} {a : Nat}
    (h : ∀ i, a ≤ i → i < a + 4 → m'.byte i = m.byte i) :
    m'.word32 a = m.word32 a := by
  unfold Mem.word32
  rw [h a (by omega) (by omega), h (a + 1) (by omega) (by omega),
    h (a + 2) (by omega) (by omega), h (a + 3) (by omega) (by omega)]

/-- Two memories with equal bytes at a word's eight positions have the same
64-bit word. -/
private theorem word64_congr {m m' : Mem} {a : Nat}
    (h : ∀ i, a ≤ i → i < a + 8 → m'.byte i = m.byte i) :
    m'.word64 a = m.word64 a := by
  unfold Mem.word64
  have h1 : m'.word32 a = m.word32 a :=
    word32_congr (fun i hi1 hi2 => h i hi1 (by omega))
  have h2 : m'.word32 (a + 4) = m.word32 (a + 4) :=
    word32_congr (a := a + 4) (fun i hi1 hi2 => h i (by omega) (by omega))
  rw [h1, h2]

private theorem mem1_word32 {m : Mem} {p len v : Nat} (hlen : 4 ≤ len) :
    (mem1 m p len v).word32 p = v := by
  unfold Mem.word32
  have h0 : (mem1 m p len v).byte p = v := by
    rw [mem1_byte_cell (by omega) (by omega)]
    simp
  have h1 : (mem1 m p len v).byte (p + 1) = 0 := by
    rw [mem1_byte_cell (by omega) (by omega)]
    have hp : p + 1 ≠ p := by omega
    simp [hp]
  have h2 : (mem1 m p len v).byte (p + 2) = 0 := by
    rw [mem1_byte_cell (by omega) (by omega)]
    have hp : p + 2 ≠ p := by omega
    simp [hp]
  have h3 : (mem1 m p len v).byte (p + 3) = 0 := by
    rw [mem1_byte_cell (by omega) (by omega)]
    have hp : p + 3 ≠ p := by omega
    simp [hp]
  rw [h0, h1, h2, h3]
  simp

private theorem mem1_word64 (m : Mem) (p v : Nat) :
    (mem1 m p 8 v).word64 p = v := by
  unfold Mem.word64
  have h32 : (mem1 m p 8 v).word32 p = v := mem1_word32 (by omega)
  have h32' : (mem1 m p 8 v).word32 (p + 4) = 0 := by
    unfold Mem.word32
    have h0 : (mem1 m p 8 v).byte (p + 4) = 0 := by
      rw [mem1_byte_cell (by omega) (by omega)]
      have hp : p + 4 ≠ p := by omega
      simp [hp]
    have h1 : (mem1 m p 8 v).byte (p + 4 + 1) = 0 := by
      rw [mem1_byte_cell (by omega) (by omega)]
      have hp : p + 4 + 1 ≠ p := by omega
      simp [hp]
    have h2 : (mem1 m p 8 v).byte (p + 4 + 2) = 0 := by
      rw [mem1_byte_cell (by omega) (by omega)]
      have hp : p + 4 + 2 ≠ p := by omega
      simp [hp]
    have h3 : (mem1 m p 8 v).byte (p + 4 + 3) = 0 := by
      rw [mem1_byte_cell (by omega) (by omega)]
      have hp : p + 4 + 3 ≠ p := by omega
      simp [hp]
    rw [h0, h1, h2, h3]
  rw [h32, h32']
  simp

private theorem mem1_word64_out {m : Mem} {p v a : Nat}
    (h1 : ∀ i, a ≤ i → i < a + 8 → ¬ (p ≤ i ∧ i < p + 8)) :
    (mem1 m p 8 v).word64 a = m.word64 a := by
  have h : ∀ i, a ≤ i → i < a + 8 → (mem1 m p 8 v).byte i = m.byte i :=
    fun i hi1 hi2 => mem1_byte_out (h1 i hi1 hi2)
  exact word64_congr h

private theorem mem1_word32_out {m : Mem} {p v a : Nat}
    (h1 : ∀ i, a ≤ i → i < a + 4 → ¬ (p ≤ i ∧ i < p + 8)) :
    (mem1 m p 8 v).word32 a = m.word32 a := by
  have h : ∀ i, a ≤ i → i < a + 4 → (mem1 m p 8 v).byte i = m.byte i :=
    fun i hi1 hi2 => mem1_byte_out (h1 i hi1 hi2)
  exact word32_congr h

private theorem mem2_word64_cell1 (m : Mem) (p1 v1 p2 v2 : Nat) :
    (mem2 m p1 8 v1 p2 8 v2).word64 p1 = v1 := by
  have h : ∀ i, p1 ≤ i → i < p1 + 8 →
      (mem2 m p1 8 v1 p2 8 v2).byte i = (mem1 m p1 8 v1).byte i := by
    intro i hi1 hi2
    rw [mem2_byte_cell1 hi1 hi2, mem1_byte_cell hi1 hi2]
  rw [word64_congr h, mem1_word64]

private theorem mem2_word64_cell2 (m : Mem) (p1 v1 p2 v2 : Nat)
    (h1 : ∀ i, p2 ≤ i → i < p2 + 8 → ¬ (p1 ≤ i ∧ i < p1 + 8)) :
    (mem2 m p1 8 v1 p2 8 v2).word64 p2 = v2 := by
  have h : ∀ i, p2 ≤ i → i < p2 + 8 →
      (mem2 m p1 8 v1 p2 8 v2).byte i = (mem1 m p2 8 v2).byte i := by
    intro i hi1 hi2
    rw [mem2_byte_cell2 (h1 i hi1 hi2) hi1 hi2, mem1_byte_cell hi1 hi2]
  rw [word64_congr h, mem1_word64]

private theorem mem2_word64_out (m : Mem) (p1 v1 p2 v2 a : Nat)
    (h1 : ∀ i, a ≤ i → i < a + 8 → ¬ (p1 ≤ i ∧ i < p1 + 8))
    (h2 : ∀ i, a ≤ i → i < a + 8 → ¬ (p2 ≤ i ∧ i < p2 + 8)) :
    (mem2 m p1 8 v1 p2 8 v2).word64 a = m.word64 a := by
  have h : ∀ i, a ≤ i → i < a + 8 → (mem2 m p1 8 v1 p2 8 v2).byte i = m.byte i :=
    fun i hi1 hi2 => mem2_byte_out (h1 i hi1 hi2) (h2 i hi1 hi2)
  exact word64_congr h

private theorem mem3_word64_cell1 (m : Mem) (p1 v1 p2 len2 v2 p3 len3 v3 : Nat) :
    (mem3 m p1 8 v1 p2 len2 v2 p3 len3 v3).word64 p1 = v1 := by
  have h : ∀ i, p1 ≤ i → i < p1 + 8 →
      (mem3 m p1 8 v1 p2 len2 v2 p3 len3 v3).byte i = (mem1 m p1 8 v1).byte i := by
    intro i hi1 hi2
    rw [mem3_byte_cell1 hi1 hi2, mem1_byte_cell hi1 hi2]
  rw [word64_congr h, mem1_word64]

private theorem mem3_word32_cell2 (m : Mem) (p1 v1 p2 v2 p3 len3 v3 : Nat)
    (h1 : ∀ i, p2 ≤ i → i < p2 + 4 → ¬ (p1 ≤ i ∧ i < p1 + 8)) :
    (mem3 m p1 8 v1 p2 4 v2 p3 len3 v3).word32 p2 = v2 := by
  have h : ∀ i, p2 ≤ i → i < p2 + 4 →
      (mem3 m p1 8 v1 p2 4 v2 p3 len3 v3).byte i = (mem1 m p2 4 v2).byte i := by
    intro i hi1 hi2
    rw [mem3_byte_cell2 (h1 i hi1 hi2) hi1 hi2, mem1_byte_cell hi1 hi2]
  rw [word32_congr h, mem1_word32 (by omega)]

private theorem mem3_word64_cell3 (m : Mem) (p1 v1 p2 len2 v2 p3 v3 : Nat)
    (h1 : ∀ i, p3 ≤ i → i < p3 + 8 → ¬ (p1 ≤ i ∧ i < p1 + 8))
    (h2 : ∀ i, p3 ≤ i → i < p3 + 8 → ¬ (p2 ≤ i ∧ i < p2 + len2)) :
    (mem3 m p1 8 v1 p2 len2 v2 p3 8 v3).word64 p3 = v3 := by
  have h : ∀ i, p3 ≤ i → i < p3 + 8 →
      (mem3 m p1 8 v1 p2 len2 v2 p3 8 v3).byte i = (mem1 m p3 8 v3).byte i := by
    intro i hi1 hi2
    rw [mem3_byte_cell3 (h1 i hi1 hi2) (h2 i hi1 hi2) hi1 hi2,
      mem1_byte_cell hi1 hi2]
  rw [word64_congr h, mem1_word64]

/-! ## Refusal reason codes -/

/-- Every body refusal reason is one of the four codes `ValidateBodyPost`
permits. -/
private theorem toCInt_mem (r : BodyReject) :
    r.toCInt = 6 ∨ r.toCInt = 8 ∨ r.toCInt = 9 ∨ r.toCInt = 16 := by
  cases r <;> decide

/-! ## The validate-body realization -/

/-- The validate-body post is realized with `ret = 1` for every pre-state: the
post is satisfied by the accept branch alone. -/
private theorem validateBody_accept_construction {m : Mem} {a : ValidateBodyArgs}
    (hpre : ValidateBodyPre m a) :
    ∃ m' o, ValidateBodyPost m m' a o ∧ o.ret = 1 := by
  obtain ⟨hqclose, _hrwin, _hrxp, _halxp, hsort, hxjnxp, _hcur, _hrxj, _hwxj,
    _hwre, _hwoff, _halxj, _halre, _haloff, hpd, _hoxj, _hore, _hooff⟩ := hpre
  have hd1 : Region.disjoint ⟨a.xj, 8⟩ ⟨a.reason, 4⟩ := hpd.1 _ (by simp)
  have hd2 : Region.disjoint ⟨a.xj, 8⟩ ⟨a.off, 8⟩ := hpd.1 _ (by simp)
  have hd1' : a.xj + 8 ≤ a.reason ∨ a.reason + 4 ≤ a.xj := by
    simpa [Region.disjoint, Region.end] using hd1
  have hd2' : a.xj + 8 ≤ a.off ∨ a.off + 8 ≤ a.xj := by
    simpa [Region.disjoint, Region.end] using hd2
  let t : Nat → Nat := fun k => m.word32 (a.xp + 4 * k)
  let start := m.word64 a.xj
  let cut := cutFrom t a.close (a.nxp - start) start
  let o : ValidateBodyOut :=
    { ret := 1, xj := cut, reason := m.word32 a.reason, off := m.word64 a.off }
  let m' : Mem := mem1 m a.xj 8 cut
  have hfuel : start + (a.nxp - start) = a.nxp := by omega
  have hle : start ≤ cut := cutFrom_ge t a.close (a.nxp - start) start
  have hcutle : cut ≤ a.nxp := by
    have := cutFrom_le t a.close (a.nxp - start) start
    omega
  have hnot_re : ∀ i, a.reason ≤ i → i < a.reason + 4 → ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
    intro i hi1 hi2 hc
    rcases hd1' with h | h <;> omega
  have hnot_off : ∀ i, a.off ≤ i → i < a.off + 8 → ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
    intro i hi1 hi2 hc
    rcases hd2' with h | h <;> omega
  refine ⟨m', o, ?_, rfl⟩
  refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_⟩
  · show m'.word64 a.xj = cut
    exact mem1_word64 m a.xj cut
  · intro _
    refine ⟨hle, hcutle, ?_, ?_, ?_, ?_⟩
    · show m'.word32 a.reason = m.word32 a.reason
      exact mem1_word32_out hnot_re
    · show m'.word64 a.off = m.word64 a.off
      exact mem1_word64_out hnot_off
    · intro k hk hkcut
      exact cutFrom_below t a.close (a.nxp - start) start k hk hkcut
    · intro k hk hknxp hkclose
      exact cutFrom_max (close := a.close) (nxp := a.nxp)
        t (a.nxp - start) start k hfuel hsort hk hknxp hkclose
  · intro h
    rw [show o.ret = 1 from rfl] at h
    exact absurd h (by decide)
  · refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    intro i hout
    have h1 : ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
      have := hout ⟨a.xj, 8⟩ (by simp)
      simpa [Region.contains, Region.end] using this
    show m'.byte i = m.byte i
    exact mem1_byte_out h1

theorem validateBodyPost_accepts_anything {m : Mem} {a : ValidateBodyArgs}
    (hpre : ValidateBodyPre m a) :
    ∃ m' o, ValidateBodyPost m m' a o ∧ o.ret = 1 :=
  validateBody_accept_construction hpre

/-- The semantic verdict realizes `ValidateBodyPost`, and its result is the
refusal pair exactly when the verdict refuses. -/
theorem semanticValidateBodyPost
    {m : Mem} {a : ValidateBodyArgs} {doc : List Nat}
    (hpre : ValidateBodyPre m a)
    (hwin : ∀ i, i < a.close → m.byte (a.win + i) = doc.getD i 0)
    (hxp : ∀ k, k < a.nxp → m.word32 (a.xp + 4 * k) =
        (specialPositions doc a.quote a.close).getD k 0)
    (hxpLen : a.nxp = (specialPositions doc a.quote a.close).length)
    (hxj : m.word64 a.xj = 0)
    (hlen : a.close ≤ doc.length) :
    ∃ m' o, ValidateBodyPost m m' a o ∧
      (o.ret = 1 ↔ bodyVerdict doc a.quote a.close = none) ∧
      (∀ r off, bodyVerdict doc a.quote a.close = some (r, off) →
        o.ret = 0 ∧ o.reason = r.toCInt ∧ o.off = off) := by
  cases hbv : bodyVerdict doc a.quote a.close with
  | none =>
      obtain ⟨m', o, hpost, hret⟩ := validateBody_accept_construction hpre
      refine ⟨m', o, hpost, ?_, ?_⟩
      · exact ⟨fun _ => rfl, fun _ => hret⟩
      · intro r off h
        cases h
  | some p =>
      obtain ⟨r, off⟩ := p
      obtain ⟨hqclose, _hrwin, _hrxp, _halxp, hsort, hxjnxp, _hcur, _hrxj, _hwxj,
        _hwre, _hwoff, _halxj, _halre, _haloff, hpd, _hoxj, _hore, _hooff⟩ := hpre
      have hd1 : Region.disjoint ⟨a.xj, 8⟩ ⟨a.reason, 4⟩ := hpd.1 _ (by simp)
      have hd2 : Region.disjoint ⟨a.xj, 8⟩ ⟨a.off, 8⟩ := hpd.1 _ (by simp)
      have hd3 : Region.disjoint ⟨a.reason, 4⟩ ⟨a.off, 8⟩ := hpd.2.1 _ (by simp)
      have hd1' : a.xj + 8 ≤ a.reason ∨ a.reason + 4 ≤ a.xj := by
        simpa [Region.disjoint, Region.end] using hd1
      have hd2' : a.xj + 8 ≤ a.off ∨ a.off + 8 ≤ a.xj := by
        simpa [Region.disjoint, Region.end] using hd2
      have hd3' : a.reason + 4 ≤ a.off ∨ a.off + 8 ≤ a.reason := by
        simpa [Region.disjoint, Region.end] using hd3
      have hbounds := bodyVerdict_offset_bounds (doc := doc) (quote := a.quote)
        (close := a.close) hlen hbv
      have hpos : 0 < a.nxp := by
        rw [hxpLen]
        rcases Nat.eq_zero_or_pos (specialPositions doc a.quote a.close).length with h0 | h0
        · exact absurd (List.eq_nil_of_length_eq_zero h0)
            (specialPositions_ne_nil_of_verdict hbv)
        · exact h0
      have hnot1 : ∀ i, a.reason ≤ i → i < a.reason + 4 →
          ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
        intro i hi1 hi2 hc
        rcases hd1' with h | h <;> omega
      have hnot2 : ∀ i, a.off ≤ i → i < a.off + 8 →
          ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
        intro i hi1 hi2 hc
        rcases hd2' with h | h <;> omega
      have hnot3 : ∀ i, a.off ≤ i → i < a.off + 8 →
          ¬ (a.reason ≤ i ∧ i < a.reason + 4) := by
        intro i hi1 hi2 hc
        rcases hd3' with h | h <;> omega
      let o : ValidateBodyOut :=
        { ret := 0, xj := a.nxp, reason := r.toCInt, off := off }
      let m' : Mem := mem3 m a.xj 8 a.nxp a.reason 4 r.toCInt a.off 8 off
      refine ⟨m', o, ?_, ?_, ?_⟩
      · refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_⟩
        · show m'.word64 a.xj = a.nxp
          exact mem3_word64_cell1 m a.xj a.nxp a.reason 4 r.toCInt a.off 8 off
        · intro h
          rw [show o.ret = 0 from rfl] at h
          exact absurd h (by decide)
        · intro _
          refine ⟨toCInt_mem r, hbounds.1, hbounds.2, ?_, ?_, ?_, ?_⟩
          · rw [show o.xj = a.nxp from rfl, hxj]
            exact hpos
          · rw [show o.xj = a.nxp from rfl]
            exact Nat.le_refl _
          · show m'.word32 a.reason = r.toCInt
            exact mem3_word32_cell2 m a.xj a.nxp a.reason r.toCInt a.off 8 off hnot1
          · show m'.word64 a.off = off
            exact mem3_word64_cell3 m a.xj a.nxp a.reason 4 r.toCInt a.off off
              hnot2 hnot3
        · refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
          intro i hout
          have h1 : ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
            have := hout ⟨a.xj, 8⟩ (by simp)
            simpa [Region.contains, Region.end] using this
          have h2 : ¬ (a.reason ≤ i ∧ i < a.reason + 4) := by
            have := hout ⟨a.reason, 4⟩ (by simp)
            simpa [Region.contains, Region.end] using this
          have h3 : ¬ (a.off ≤ i ∧ i < a.off + 8) := by
            have := hout ⟨a.off, 8⟩ (by simp)
            simpa [Region.contains, Region.end] using this
          show m'.byte i = m.byte i
          exact mem3_byte_out h1 h2 h3
      · exact ⟨fun h => by
            rw [show o.ret = 0 from rfl] at h
            exact absurd h (by decide),
          fun h => by cases h⟩
      · intro r' off' h
        injection h with hpair
        obtain ⟨hr, ho⟩ := Prod.mk.inj hpair
        subst hr; subst ho
        exact ⟨rfl, rfl, rfl⟩

/-! ## The string-body realization -/

theorem semanticStringBodyPost_accept
    {m : Mem} {a : StringBodyArgs} {doc : List Nat}
    (hpre : StringBodyPre m a)
    (hwin : ∀ i, i < a.close → m.byte (a.base + i) = doc.getD i 0)
    (hlen : a.close ≤ doc.length)
    (hverdict : bodyVerdict doc a.quote a.close = none) :
    ∃ m' o, StringBodyPost m m' a o ∧ o.form = 2 ∧ o.outn = a.len ∧ o.errOff = 0 := by
  obtain ⟨hqclose, _hclose_n, _hp, _hlen, _hfit, _hrbase, _hwdst, _hrxp, _halxp,
    _hsort, hxjnxp, _hcur, _hbig, _hwoutn, _hwxj, _hrxj, _hwerr, _haloutn, _halxj,
    _halerr, _hdisdstbase, _hdisdstxp, hpd, _hout, _hxjout, _herroff⟩ := hpre
  have hd_oe : Region.disjoint ⟨a.outn, 8⟩ ⟨a.errOff, 8⟩ := hpd.1 _ (by simp)
  have hd_ox : Region.disjoint ⟨a.outn, 8⟩ ⟨a.xj, 8⟩ := hpd.1 _ (by simp)
  have hd_xe : Region.disjoint ⟨a.xj, 8⟩ ⟨a.errOff, 8⟩ := hpd.2.1 _ (by simp)
  have hd_oe' : a.outn + 8 ≤ a.errOff ∨ a.errOff + 8 ≤ a.outn := by
    simpa [Region.disjoint, Region.end] using hd_oe
  have hd_ox' : a.outn + 8 ≤ a.xj ∨ a.xj + 8 ≤ a.outn := by
    simpa [Region.disjoint, Region.end] using hd_ox
  have hd_xe' : a.xj + 8 ≤ a.errOff ∨ a.errOff + 8 ≤ a.xj := by
    simpa [Region.disjoint, Region.end] using hd_xe
  have hnot_oe : ∀ i, a.outn ≤ i → i < a.outn + 8 →
      ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
    intro i hi1 hi2 hc
    rcases hd_oe' with h | h <;> omega
  have hnot_eo : ∀ i, a.errOff ≤ i → i < a.errOff + 8 →
      ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
    intro i hi1 hi2 hc
    rcases hd_oe' with h | h <;> omega
  have hnot_ox : ∀ i, a.outn ≤ i → i < a.outn + 8 →
      ¬ (a.xj ≤ i ∧ i < a.xj + 8) := by
    intro i hi1 hi2 hc
    rcases hd_ox' with h | h <;> omega
  have hnot_xo : ∀ i, a.xj ≤ i → i < a.xj + 8 →
      ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
    intro i hi1 hi2 hc
    rcases hd_ox' with h | h <;> omega
  have hnot_xe : ∀ i, a.xj ≤ i → i < a.xj + 8 →
      ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
    intro i hi1 hi2 hc
    rcases hd_xe' with h | h <;> omega
  let o : StringBodyOut :=
    { form := 2, outn := a.len, xj := m.word64 a.xj, errOff := 0 }
  let m' : Mem := mem2 m a.outn 8 a.len a.errOff 8 0
  refine ⟨m', o, ?_, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (2 : Nat) ≤ 2
    exact Nat.le_refl 2
  · exact mem2_word64_cell1 m a.outn a.len a.errOff 0
  · exact mem2_word64_cell2 m a.outn a.len a.errOff 0 hnot_eo
  · exact mem2_word64_out m a.outn a.len a.errOff 0 a.xj hnot_xo hnot_xe
  · intro h
    rw [show o.form = 2 from rfl] at h
    exact absurd h (by decide)
  · intro h
    rw [show o.form = 2 from rfl] at h
    exact absurd h (by decide)
  · intro _
    exact ⟨Nat.le_refl a.len, hxjnxp, rfl⟩
  · refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    intro i hout
    have hw1 : ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
      have := hout ⟨a.outn, 8⟩ (by simp)
      simpa [Region.contains, Region.end] using this
    have hw2 : ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
      have := hout ⟨a.errOff, 8⟩ (by simp)
      simpa [Region.contains, Region.end] using this
    show m'.byte i = m.byte i
    exact mem2_byte_out hw1 hw2

theorem semanticStringBodyPost_refuse
    {m : Mem} {a : StringBodyArgs} {doc : List Nat}
    (hpre : StringBodyPre m a)
    (hwin : ∀ i, i < a.close → m.byte (a.base + i) = doc.getD i 0)
    (hlen : a.close ≤ doc.length)
    {r : BodyReject} {off : Nat}
    (hverdict : bodyVerdict doc a.quote a.close = some (r, off)) :
    ∃ m' o, StringBodyPost m m' a o ∧ o.form = 0 ∧ o.errOff = off := by
  obtain ⟨hqclose, _hclose_n, _hp, _hlen, _hfit, _hrbase, _hwdst, _hrxp, _halxp,
    _hsort, hxjnxp, _hcur, _hbig, _hwoutn, _hwxj, _hrxj, _hwerr, _haloutn, _halxj,
    _halerr, _hdisdstbase, _hdisdstxp, hpd, _hout, _hxjout, _herroff⟩ := hpre
  have hd_oe : Region.disjoint ⟨a.outn, 8⟩ ⟨a.errOff, 8⟩ := hpd.1 _ (by simp)
  have hd_ox : Region.disjoint ⟨a.outn, 8⟩ ⟨a.xj, 8⟩ := hpd.1 _ (by simp)
  have hd_xe : Region.disjoint ⟨a.xj, 8⟩ ⟨a.errOff, 8⟩ := hpd.2.1 _ (by simp)
  have hd_oe' : a.outn + 8 ≤ a.errOff ∨ a.errOff + 8 ≤ a.outn := by
    simpa [Region.disjoint, Region.end] using hd_oe
  have hd_ox' : a.outn + 8 ≤ a.xj ∨ a.xj + 8 ≤ a.outn := by
    simpa [Region.disjoint, Region.end] using hd_ox
  have hd_xe' : a.xj + 8 ≤ a.errOff ∨ a.errOff + 8 ≤ a.xj := by
    simpa [Region.disjoint, Region.end] using hd_xe
  have hnot_oe : ∀ i, a.outn ≤ i → i < a.outn + 8 →
      ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
    intro i hi1 hi2 hc
    rcases hd_oe' with h | h <;> omega
  have hnot_eo : ∀ i, a.errOff ≤ i → i < a.errOff + 8 →
      ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
    intro i hi1 hi2 hc
    rcases hd_oe' with h | h <;> omega
  have hnot_xo : ∀ i, a.xj ≤ i → i < a.xj + 8 →
      ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
    intro i hi1 hi2 hc
    rcases hd_ox' with h | h <;> omega
  have hnot_xe : ∀ i, a.xj ≤ i → i < a.xj + 8 →
      ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
    intro i hi1 hi2 hc
    rcases hd_xe' with h | h <;> omega
  have hbounds := bodyVerdict_offset_bounds (doc := doc) (quote := a.quote)
    (close := a.close) hlen hverdict
  let o : StringBodyOut :=
    { form := 0, outn := 0, xj := m.word64 a.xj, errOff := off }
  let m' : Mem := mem2 m a.outn 8 0 a.errOff 8 off
  refine ⟨m', o, ?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) ≤ 2
    exact Nat.zero_le 2
  · exact mem2_word64_cell1 m a.outn 0 a.errOff off
  · exact mem2_word64_cell2 m a.outn 0 a.errOff off hnot_eo
  · exact mem2_word64_out m a.outn 0 a.errOff off a.xj hnot_xo hnot_xe
  · intro _
    exact ⟨rfl, hbounds.1, Nat.le_of_lt hbounds.2, hxjnxp⟩
  · intro h
    rw [show o.form = 0 from rfl] at h
    exact absurd h (by decide)
  · intro h
    rw [show o.form = 0 from rfl] at h
    exact absurd h (by decide)
  · refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    intro i hout
    have hw1 : ¬ (a.outn ≤ i ∧ i < a.outn + 8) := by
      have := hout ⟨a.outn, 8⟩ (by simp)
      simpa [Region.contains, Region.end] using this
    have hw2 : ¬ (a.errOff ≤ i ∧ i < a.errOff + 8) := by
      have := hout ⟨a.errOff, 8⟩ (by simp)
      simpa [Region.contains, Region.end] using this
    show m'.byte i = m.byte i
    exact mem2_byte_out hw1 hw2

/-! ## Concrete instance -/

/-- The `\q` body: a string whose body is `a \ q`, so the table slice is `[2]`
and the verdict refuses with a bad escape at `2`. -/
private def witnessDoc : List Nat := [0x22, 0x61, 0x5C, 0x71, 0x22]

/-- The document bytes, with the table's single entry at `64`. -/
private def witnessMem : Mem :=
  { byte := fun i => if i = 64 then 2 else witnessDoc.getD i 0
    readable := fun _ => True
    writable := fun _ => True }

/-- The witness arguments: `close = 4`, one table entry at `64`, and the three
output cells at `200`, `208` and `216`. -/
private def witnessArgs : ValidateBodyArgs :=
  { win := 0, quote := 0, close := 4, xp := 64, xj := 200, nxp := 1,
    reason := 208, off := 216 }

private theorem witnessPre : ValidateBodyPre witnessMem witnessArgs := by
  refine ⟨by decide, trivial, trivial, ⟨⟨16, by decide⟩, ⟨1, by decide⟩⟩, ?_,
    by decide, ?_, trivial, trivial, trivial, trivial,
    ⟨⟨25, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨52, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨27, by decide⟩, ⟨1, by decide⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hj1 : j < 1 := by simpa [witnessArgs] using hj
    omega
  · intro k _ hk
    have hk1 : k < 1 := by simpa [witnessArgs] using hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    decide
  · unfold pairwiseDisjoint outside
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl
      unfold Region.disjoint
      decide
    · refine ⟨?_, trivial⟩
      intro s hs
      simp at hs
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)

private theorem witnessWin :
    ∀ i, i < witnessArgs.close → witnessMem.byte (witnessArgs.win + i) =
      witnessDoc.getD i 0 := by
  intro i hi
  have hi4 : i < 4 := by simpa [witnessArgs] using hi
  have h64 : i ≠ 64 := by omega
  have hwin : witnessArgs.win = 0 := rfl
  simp [witnessMem, hwin, h64]

private theorem witnessXp :
    ∀ k, k < witnessArgs.nxp →
      witnessMem.word32 (witnessArgs.xp + 4 * k) =
        (specialPositions witnessDoc witnessArgs.quote witnessArgs.close).getD k 0 := by
  intro k hk
  have hk1 : k < 1 := by simpa [witnessArgs] using hk
  have hk0 : k = 0 := by omega
  rw [hk0]
  decide

private theorem witnessXpLen :
    witnessArgs.nxp =
      (specialPositions witnessDoc witnessArgs.quote witnessArgs.close).length := by
  decide

/-- The semantic realization is inhabited at the `\q` witness: the post is
satisfied and the refusal pair is the bad escape at `2`. -/
example :
    ∃ m' o, ValidateBodyPost witnessMem m' witnessArgs o ∧
      (o.ret = 1 ↔ bodyVerdict witnessDoc witnessArgs.quote witnessArgs.close = none) ∧
      (∀ r off,
        bodyVerdict witnessDoc witnessArgs.quote witnessArgs.close = some (r, off) →
        o.ret = 0 ∧ o.reason = r.toCInt ∧ o.off = off) :=
  semanticValidateBodyPost witnessPre witnessWin witnessXp witnessXpLen
    (by decide) (by decide)

/-- The separation is non-vacuous: a pre-state exists, so the accept branch is
inhabited rather than vacuously quantified. -/
example : ∃ m' o, ValidateBodyPost witnessMem m' witnessArgs o ∧ o.ret = 1 :=
  validateBodyPost_accepts_anything witnessPre

#print axioms semanticValidateBodyPost
#print axioms validateBodyPost_accepts_anything
#print axioms semanticStringBodyPost_accept
#print axioms semanticStringBodyPost_refuse

end Zjson.ParserProof.StringBody
