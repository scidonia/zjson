/-
# Stage-1 scalar successor: the next entry after a scalar run

A scalar value occupies a maximal run of scalar bytes.  The next entry after a
scalar-run start is the first entry at or after the run's end, and that is the
reference's `skipFrom` cursor at the end.  The run's end is the first non-scalar
byte at or after the start, or the document's length.

The run-end search is the same first-entry search as `Successors` at the
complement of the scalar predicate, so the two statements are proved from the
same filter lemmas and remain unconditional: the stop predicate holds at every
run end.
The scalar-run search and successor proofs follow
`LeanLLVM/JSON/Refinement/JsonTapeStagingAlignment.lean` (post-pin source tree
`/nix/store/bc75657nh0wx4s4l3bn2svrv8203vfx2-source`), anchors `scalarRunEnd_*`,
`firstEntryFrom_after_eq_scalarRunEnd` at `:1785`, `firstEntryFrom_after_eq_skipFrom_scalarRunEnd`
at `:1822`, and `nextEntryAfter_eq_skipFrom_of_scalar` at `:1979`, with names adapted
(`entryAt`→`docEntry`, `scalarAt`→`docScalar`); the document corollary is local. No post-pin
module is imported.
-/
import Zjson.ParserProof.Stage1.Successors

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Zjson.ParserProof.Stage1

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-- The first non-scalar byte at or after `p`; the document's length when the
rest is scalar. -/
def scalarRunEnd (bs : List UInt8) (p : Nat) : Nat :=
  p + ((List.range (bs.length - p)).filter (fun t => !docScalar bs (p + t))).headD
        (bs.length - p)

theorem scalarRunEnd_ge (bs : List UInt8) (p : Nat) : p ≤ scalarRunEnd bs p := by
  unfold scalarRunEnd
  omega
#print axioms scalarRunEnd_ge

theorem scalarRunEnd_le (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p ≤ bs.length := by
  unfold scalarRunEnd
  have h := headD_filter_range_le (P := fun t => !docScalar bs (p + t)) (n := bs.length - p)
  omega
#print axioms scalarRunEnd_le

theorem scalarRunEnd_scalar_before (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length)
    {j : Nat} (hpj : p ≤ j) (hj : j < scalarRunEnd bs p) : docScalar bs j = true := by
  unfold scalarRunEnd at hj
  have hspec := headD_filter_range_spec_or (P := fun t => !docScalar bs (p + t))
    (n := bs.length - p)
    (m := ((List.range (bs.length - p)).filter (fun t => !docScalar bs (p + t))).headD
      (bs.length - p)) rfl
  have hidx : j - p <
      ((List.range (bs.length - p)).filter (fun t => !docScalar bs (p + t))).headD
        (bs.length - p) := by omega
  have h := hspec.2 (j - p) hidx
  rw [show p + (j - p) = j from by omega] at h
  simpa using h
#print axioms scalarRunEnd_scalar_before

theorem scalarRunEnd_stop (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p = bs.length ∨ docScalar bs (scalarRunEnd bs p) = false := by
  unfold scalarRunEnd
  have hspec := headD_filter_range_spec_or (P := fun t => !docScalar bs (p + t))
    (n := bs.length - p)
    (m := ((List.range (bs.length - p)).filter (fun t => !docScalar bs (p + t))).headD
      (bs.length - p)) rfl
  rcases hspec.1 with h | ⟨_, hP⟩
  · left
    rw [h]
    omega
  · right
    simpa using hP
#print axioms scalarRunEnd_stop

theorem scalarRunEnd_length (bs : List UInt8) :
    scalarRunEnd bs bs.length = bs.length := by
  unfold scalarRunEnd
  rw [Nat.sub_self]
  simp
#print axioms scalarRunEnd_length

/-! ## The scalar run's entry successor -/
private theorem docEntry_of_scalarEnd {bs : List UInt8} {r : Nat}
    (hins : (alignCarry bs r).inside = false)
    (hns : IsSpaceB ((padded bs).getD r 0) = false)
    (hsc : docScalar bs r = false) :
    docEntry bs r = true := by
  have hns' : IsSpaceB ((padded bs)[r]?.getD 0) = false := by
    simpa [List.getD_eq_getElem?_getD] using hns
  by_cases hA : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) = true
  · simp [docEntry, alignByte, hA]
  · have hAf : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) = false := by
      cases h : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs r) ((padded bs)[r]?.getD 0) = false := by
      simp [inStringAfter, hAf, hins]
    have hB : IsDelimB ((padded bs)[r]?.getD 0) = true := by
      cases hb : IsDelimB ((padded bs)[r]?.getD 0) with
      | true => rfl
      | false =>
          have hstrue : docScalar bs r = true := by
            simp [docScalar, alignByte, hAf, hb, hinsa, hns']
          rw [hstrue] at hsc
          simp at hsc
    simp [docEntry, alignByte, hAf, hB, hinsa, hsc]
#print axioms docEntry_of_scalarEnd


theorem firstEntryFrom_after_eq_scalarRunEnd (bs : List UInt8) {p : Nat}
    (hpn : p < bs.length) (hscalar : docScalar bs p = true) :
    firstEntryFrom bs (p + 1) = firstEntryFrom bs (scalarRunEnd bs p) := by
  have hp_le_n : p ≤ bs.length := by omega
  have hr_ge : p ≤ scalarRunEnd bs p := scalarRunEnd_ge bs p
  have hr_le : scalarRunEnd bs p ≤ bs.length := scalarRunEnd_le bs hp_le_n
  have hr_gt : p < scalarRunEnd bs p := by
    by_cases hlt : p < scalarRunEnd bs p
    · exact hlt
    · exfalso
      have hpe : scalarRunEnd bs p = p := by omega
      have hsc_r : docScalar bs (scalarRunEnd bs p) = false := by
        rcases scalarRunEnd_stop bs hp_le_n with h | h
        · omega
        · exact h
      rw [hpe] at hsc_r
      rw [hscalar] at hsc_r
      simp at hsc_r
  have hq_ge : p + 1 ≤ firstEntryFrom bs (scalarRunEnd bs p) := by
    have := firstEntryFrom_ge bs (scalarRunEnd bs p)
    omega
  have hq_le : firstEntryFrom bs (scalarRunEnd bs p) ≤ bs.length :=
    firstEntryFrom_le bs _ hr_le
  have hnone : ∀ j, p + 1 ≤ j → j < firstEntryFrom bs (scalarRunEnd bs p) →
      docEntry bs j = false := by
    intro j hj1 hjq
    by_cases hjr : j < scalarRunEnd bs p
    · have hscj : docScalar bs j = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) hjr
      have hscprev : docScalar bs (j - 1) = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
      exact docEntry_false_of_scalar_true (by omega) hscj hscprev
    · have hjr' : scalarRunEnd bs p ≤ j := by omega
      exact firstEntryFrom_none_before bs _ hr_le hjr' hjq
  exact firstEntryFrom_eq_of bs (i := p + 1) (t := firstEntryFrom bs (scalarRunEnd bs p))
    hq_ge hq_le hnone (firstEntryFrom_stop bs _ hr_le)
#print axioms firstEntryFrom_after_eq_scalarRunEnd

theorem firstEntryFrom_after_eq_skipFrom_scalarRunEnd (bs : List UInt8) {p : Nat}
    (hpn : p < bs.length) (hscalar : docScalar bs p = true) :
    firstEntryFrom bs (p + 1) = skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
  have hp_le_n : p ≤ bs.length := by omega
  have hr_ge : p ≤ scalarRunEnd bs p := scalarRunEnd_ge bs p
  have hr_le : scalarRunEnd bs p ≤ bs.length := scalarRunEnd_le bs hp_le_n
  have hr_gt : p < scalarRunEnd bs p := by
    by_cases hlt : p < scalarRunEnd bs p
    · exact hlt
    · exfalso
      have hpe : scalarRunEnd bs p = p := by omega
      have hsc_r : docScalar bs (scalarRunEnd bs p) = false := by
        rcases scalarRunEnd_stop bs hp_le_n with h | h
        · omega
        · exact h
      rw [hpe] at hsc_r
      rw [hscalar] at hsc_r
      simp at hsc_r
  have ht_ge : p + 1 ≤ skipFromL bs (scalarRunEnd bs p) := by
    have := skipFromL_ge bs (scalarRunEnd bs p)
    omega
  have ht_le : skipFromL bs (scalarRunEnd bs p) ≤ bs.length := skipFromL_le hr_le
  have hnone : ∀ j, p + 1 ≤ j → j < skipFromL bs (scalarRunEnd bs p) →
      docEntry bs j = false := by
    intro j hj1 hjt
    by_cases hjr : j < scalarRunEnd bs p
    · have hscj : docScalar bs j = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) hjr
      have hscprev : docScalar bs (j - 1) = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
      exact docEntry_false_of_scalar_true (by omega) hscj hscprev
    · have hjr' : scalarRunEnd bs p ≤ j := by omega
      have hsp := skipFromL_spaces hjr' hjt
      have hsp' : IsSpaceB (alignByte bs j) = true := by
        rw [alignByte, padded_getD_eq (by omega)]; exact hsp
      exact docEntry_eq_false_of_space hsp'
  rw [skipFrom_literal_eq]
  refine firstEntryFrom_eq_of bs (i := p + 1) (t := skipFromL bs (scalarRunEnd bs p))
    ht_ge ht_le hnone ?_
  by_cases hrn : scalarRunEnd bs p = bs.length
  · have ht_eq : skipFromL bs (scalarRunEnd bs p) = bs.length := by
      rw [hrn]
      exact skipFromL_eq_self_of_ge (Nat.le_refl bs.length)
    exact Or.inl ht_eq
  · have hrlt : scalarRunEnd bs p < bs.length := by omega
    have hsc_r : docScalar bs (scalarRunEnd bs p) = false := by
      rcases scalarRunEnd_stop bs hp_le_n with h | h
      · exact absurd h hrn
      · exact h
    have hrpos : 0 < scalarRunEnd bs p := by omega
    have hsc_prev : docScalar bs (scalarRunEnd bs p - 1) = true :=
      scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
    have hinside : (alignCarry bs (scalarRunEnd bs p)).inside = false :=
      alignCarry_inside_false_of_scalar_prev hrpos hrlt hsc_prev
    by_cases hspace : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) = true
    · have hspace_bs : IsSpaceB (bs.getD (scalarRunEnd bs p) 0) = true := by
        rw [← padded_getD_eq hrlt]
        exact hspace
      have hrlt_t : scalarRunEnd bs p < skipFromL bs (scalarRunEnd bs p) :=
        skipFromL_gt_of_space hrlt hspace_bs
      have hstate_r1 : alignCarry bs (scalarRunEnd bs p + 1) = ⟨false, false⟩ := by
        rw [alignCarry_succ bs hrlt]
        exact classStep_space_initial hspace hinside
      have hstate_t : alignCarry bs (skipFromL bs (scalarRunEnd bs p)) = ⟨false, false⟩ := by
        exact alignCarry_initial_of_spaces (bs := bs) (i := scalarRunEnd bs p + 1)
          (j := skipFromL bs (scalarRunEnd bs p)) (by omega) hstate_r1
          (fun q hq hqt => by
            have := skipFromL_spaces (bs := bs) (i := scalarRunEnd bs p) (by omega) hqt
            rw [alignByte, padded_getD_eq (by omega)]
            exact this)
      have hprev : docScalar bs (skipFromL bs (scalarRunEnd bs p) - 1) = false := by
        have hge : scalarRunEnd bs p ≤ skipFromL bs (scalarRunEnd bs p) - 1 := by omega
        have hlt' : skipFromL bs (scalarRunEnd bs p) - 1 <
            skipFromL bs (scalarRunEnd bs p) := by omega
        have hsp := skipFromL_spaces hge hlt'
        have hsp' : IsSpaceB (alignByte bs (skipFromL bs (scalarRunEnd bs p) - 1)) = true := by
          rw [alignByte, padded_getD_eq (by omega)]; exact hsp
        exact docScalar_eq_false_of_space hsp'
      rcases skipFromL_stop_or hr_le with htn | ⟨htlt, hstop⟩
      · exact Or.inl htn
      · have hns : IsSpaceB (alignByte bs (skipFromL bs (scalarRunEnd bs p))) = false := by
          rw [alignByte, padded_getD_eq (by omega)]; exact hstop
        exact Or.inr (docEntry_of_initial (by omega) hstate_t hns hprev)
    · have hspace_false : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) = false := by
        cases hv : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) with
        | true => exact absurd hv hspace
        | false => rfl
      have hspace_bs_false : IsSpaceB (bs.getD (scalarRunEnd bs p) 0) = false := by
        rw [← padded_getD_eq hrlt]
        exact hspace_false
      have ht_eq : skipFromL bs (scalarRunEnd bs p) = scalarRunEnd bs p :=
        skipFromL_eq_of (Nat.le_refl _) hr_le (fun k hk hkr => by omega)
          (Or.inr hspace_bs_false)
      refine Or.inr ?_
      rw [ht_eq]
      exact docEntry_of_scalarEnd hinside hspace_false hsc_r
#print axioms firstEntryFrom_after_eq_skipFrom_scalarRunEnd

theorem nextEntryAfter_eq_firstEntryFrom_of_scalar (bs : List UInt8) (p : Nat)
    (hp : p < bs.length) (hscalar : docScalar bs p = true) :
    nextEntryAfter bs p = firstEntryFrom bs (scalarRunEnd bs p) := by
  unfold nextEntryAfter
  exact firstEntryFrom_after_eq_scalarRunEnd bs hp hscalar
#print axioms nextEntryAfter_eq_firstEntryFrom_of_scalar

theorem nextEntryAfter_eq_skipFrom_of_scalar (bs : List UInt8) (p : Nat)
    (hp : p < bs.length) (hscalar : docScalar bs p = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
  unfold nextEntryAfter
  rw [firstEntryFrom_after_eq_skipFrom_scalarRunEnd bs hp hscalar, skipFrom_literal_eq]
#print axioms nextEntryAfter_eq_skipFrom_of_scalar

theorem stage1Positions_succ_of_scalar (bs : List UInt8) (k p : Nat)
    (hk : k < (stage1Positions bs).length)
    (hp : (stage1Positions bs)[k]'hk = p)
    (hscalar : docScalar bs p = true) :
    (stage1Positions bs).getD (k + 1) bs.length
      = skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
  have hmem : p ∈ stage1Positions bs := by
    rw [← hp]
    exact List.getElem_mem hk
  have hpn : p < bs.length := stage1Positions_lt bs hmem
  have hnext := stage1Positions_succ_eq_nextEntryAfter bs k hk
  rw [hnext, hp]
  exact nextEntryAfter_eq_skipFrom_of_scalar bs p hpn hscalar
#print axioms stage1Positions_succ_of_scalar

/-! ## The document-level corollary -/

theorem entryArray_succ_of_scalar (doc : List Nat) (n k p : Nat)
    (hlen : n ≤ doc.length)
    (hk : k < (stage1Positions (docU8 doc n)).length)
    (hp : (stage1Positions (docU8 doc n))[k]'hk = p)
    (hscalar : docScalar (docU8 doc n) p = true) :
    epAt (entryArray doc n) n (k + 1)
      = skipFrom (ByteString.literal (docU8 doc n))
          (scalarRunEnd (docU8 doc n) p) := by
  have hbs := docU8_length_eq doc n hlen
  have hk8 : k + 1 < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  rw [entryArray_epAt_eq_getD_length doc n (k + 1) hlen hk8, hbs]
  simpa [hbs] using stage1Positions_succ_of_scalar (docU8 doc n) k p hk hp hscalar
#print axioms entryArray_succ_of_scalar

end Zjson.ParserProof.Stage1
