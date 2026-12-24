/-
Result-field width bounds for the serializing sink walk model.

The walk writes refusal/error offsets and reasons into the 64-bit `Outcome`
fields (and the context `refuse_offset`).  Under the source width domain
(`SinkWalkWidth`), extern outcome-width bounds, a 64-bit gap-recovery offset
bound, and the initial `refuse_offset` bound, every refusal/error offset and
reason produced by `sinkWalkModel` stays below `2 ^ 64`.  This module proves the
five-function offset-safe walk induction plus the small index bounds needed for
the scalar grammar and literal scanners.
-/
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.Theory.ZigSubset.SourceClosure.RejectOf

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.SourceClosure

/-- Width of the walk externs' returned values: the validator's reason and
offset and the body scan's offset/surrogate flags are 64-bit, and a body scan
offset is within the scanned length. -/
def SinkWalkExternsOutcomeWidth (ext : SinkWalkExterns) : Prop :=
  (∀ win quote close xp xj nxp,
    let r := ext.validateBody win quote close xp xj nxp
    r.2.1 < 2 ^ 64 ∧ r.2.2.1 < 2 ^ 64) ∧
  (∀ body len,
    let b := ext.bodyScan body len
    b.1 ≤ len ∧ b.2.1 < 2 ^ 64 ∧ b.2.2 < 2 ^ 64)

/-! ## Numeric and reject-code bounds -/

private theorem small_lt_two_pow_64 {n : Nat} (hn : n < 100) : n < 2 ^ 64 := by
  have hbig : (100 : Nat) < 2 ^ 64 := by decide
  omega

theorem rejectOfModel_lt_2_64 (r : Nat) : rejectOfModel r < 2 ^ 64 := by
  unfold rejectOfModel
  by_cases h1 : r = 16
  · rw [if_pos h1]
    exact small_lt_two_pow_64 (by omega)
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ r ∧ r ≤ 8
    · have hr8 : r ≤ 8 := h2.2
      rw [if_pos h2]
      exact small_lt_two_pow_64 (by omega)
    · rw [if_neg h2]
      by_cases h3 : 9 ≤ r ∧ r ≤ 15
      · have hr15 : r ≤ 15 := h3.2
        rw [if_pos h3]
        exact small_lt_two_pow_64 (by omega)
      · rw [if_neg h3]
        exact small_lt_two_pow_64 (by omega)

private theorem lt_two_pow_64_of_lt_two_pow_32 {n : Nat} (h : n < 2 ^ 32) :
    n < 2 ^ 64 := by
  have hle : (2 : Nat) ^ 32 ≤ 2 ^ 64 := by decide
  omega

private theorem add_one_lt_two_pow_64_of_lt_two_pow_32 {n : Nat}
    (h : n < 2 ^ 32) : n + 1 < 2 ^ 64 := by
  have hbig : (2 : Nat) ^ 32 + 1 < 2 ^ 64 := by decide
  omega

private theorem add_one_add_lt_two_pow_64 {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a + 1 + b < 2 ^ 64 := by
  have hbig : (2 : Nat) ^ 32 + 1 + 2 ^ 32 < 2 ^ 64 := by decide
  omega

private theorem swReasonUnexpectedByte_lt : swReasonUnexpectedByte < 2 ^ 64 := by
  unfold swReasonUnexpectedByte
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonDepthExceeded_lt : swReasonDepthExceeded < 2 ^ 64 := by
  unfold swReasonDepthExceeded
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonUnexpectedEnd_lt : swReasonUnexpectedEnd < 2 ^ 64 := by
  unfold swReasonUnexpectedEnd
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonExpectedColon_lt : swReasonExpectedColon < 2 ^ 64 := by
  unfold swReasonExpectedColon
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonExpectedComma_lt : swReasonExpectedComma < 2 ^ 64 := by
  unfold swReasonExpectedComma
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonTrailingData_lt : swReasonTrailingData < 2 ^ 64 := by
  unfold swReasonTrailingData
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonBadNumber_lt : swReasonBadNumber < 2 ^ 64 := by
  unfold swReasonBadNumber
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonBadLiteral_lt : swReasonBadLiteral < 2 ^ 64 := by
  unfold swReasonBadLiteral
  exact small_lt_two_pow_64 (by omega)

private theorem swReasonSinkAbort_lt : swReasonSinkAbort < 2 ^ 64 := by
  unfold swReasonSinkAbort
  exact small_lt_two_pow_64 (by omega)

/-! ## Extern chaining bounds -/

theorem validateBody_reason_lt_2_64 {ext : SinkWalkExterns}
    (hext : SinkWalkExternsOutcomeWidth ext)
    (win : Nat → UInt8) (quote close : Nat) (xp : Nat → Nat) (xj nxp : Nat) :
    (ext.validateBody win quote close xp xj nxp).2.1 < 2 ^ 64 := by
  have h := hext.1 win quote close xp xj nxp
  dsimp only at h
  exact h.1

theorem validateBody_offset_lt_2_64 {ext : SinkWalkExterns}
    (hext : SinkWalkExternsOutcomeWidth ext)
    (win : Nat → UInt8) (quote close : Nat) (xp : Nat → Nat) (xj nxp : Nat) :
    (ext.validateBody win quote close xp xj nxp).2.2.1 < 2 ^ 64 := by
  have h := hext.1 win quote close xp xj nxp
  dsimp only at h
  exact h.2

theorem bodyScan_atVal_le_len {ext : SinkWalkExterns}
    (hext : SinkWalkExternsOutcomeWidth ext)
    (body : Nat → UInt8) (len : Nat) :
    (ext.bodyScan body len).1 ≤ len := by
  have h := hext.2 body len
  dsimp only at h
  exact h.1

theorem bodyScan_offset_lt_2_64 {ext : SinkWalkExterns}
    (hext : SinkWalkExternsOutcomeWidth ext)
    (body : Nat → UInt8) (len : Nat) :
    (ext.bodyScan body len).2.1 < 2 ^ 64 := by
  have h := hext.2 body len
  dsimp only at h
  exact h.2.1

theorem bodyScan_abort_offset_le_close {ext : SinkWalkExterns}
    (hext : SinkWalkExternsOutcomeWidth ext)
    (body : Nat → UInt8) (quote close : Nat) (hqc : quote < close) :
    quote + 1 + (ext.bodyScan body (close - quote - 1)).1 ≤ close := by
  have h := bodyScan_atVal_le_len hext body (close - quote - 1)
  omega

/-! ## Scanner and grammar index bounds -/

private theorem sinkScanAux_ge (pred : Nat → Bool) (limit : Nat) :
    ∀ f q, q ≤ sinkScanAux pred limit f q := by
  intro f
  induction f with
  | zero =>
    intro q
    simp [sinkScanAux]
  | succ f ih =>
    intro q
    unfold sinkScanAux
    by_cases hcond : q < limit ∧ (pred q = true)
    · rw [if_pos hcond]
      have hrec := ih (q + 1)
      omega
    · rw [if_neg hcond]
      omega

private theorem sinkScanAux_le_of_le (pred : Nat → Bool) (limit : Nat) :
    ∀ f q, q ≤ limit → sinkScanAux pred limit f q ≤ limit := by
  intro f
  induction f with
  | zero =>
    intro q hq
    simpa [sinkScanAux] using hq
  | succ f ih =>
    intro q hq
    unfold sinkScanAux
    by_cases hcond : q < limit ∧ (pred q = true)
    · rw [if_pos hcond]
      have hq1 : q + 1 ≤ limit := by omega
      exact ih (q + 1) hq1
    · rw [if_neg hcond]
      exact hq

private theorem sinkScanAux_eq_start_of_not (pred : Nat → Bool) (limit f q : Nat)
    (h : ¬ q < limit) : sinkScanAux pred limit f q = q := by
  cases f with
  | zero => simp [sinkScanAux]
  | succ f =>
    unfold sinkScanAux
    have hcond : ¬ (q < limit ∧ (pred q = true)) := fun hc => h hc.1
    simp only [if_neg hcond]

private theorem sinkScalarEe_lt_32 (b : Nat → UInt8) (p ip : Nat)
    (hp : p < 2 ^ 32) (hip : ip < 2 ^ 32) :
    sinkScalarEe b p ip < 2 ^ 32 := by
  unfold sinkScalarEe
  by_cases hle : p ≤ ip
  · by_cases hcond : ip > p ∧ ((!sinkIsWs (b (ip - 1))) = true)
    · rw [if_pos hcond]
      exact hip
    · rw [if_neg hcond]
      have hrec := sinkScanAux_le_of_le (fun q => !sinkIsWs (b q)) ip
        (ip - p + 1) p hle
      omega
  · have hlt : ip < p := by omega
    have hnotcond : ¬ (ip > p ∧ ((!sinkIsWs (b (ip - 1))) = true)) := by
      intro hc
      have hgt : ip > p := hc.1
      omega
    rw [if_neg hnotcond]
    have hnot : ¬ p < ip := by omega
    have hscan := sinkScanAux_eq_start_of_not (fun q => !sinkIsWs (b q))
      ip (ip - p + 1) p hnot
    rw [hscan]
    exact hp

private theorem sinkScalarEe_ge (b : Nat → UInt8) (p ip : Nat) :
    p ≤ sinkScalarEe b p ip := by
  unfold sinkScalarEe
  by_cases hcond : ip > p ∧ ((!sinkIsWs (b (ip - 1))) = true)
  · rw [if_pos hcond]
    have hgt : ip > p := hcond.1
    omega
  · rw [if_neg hcond]
    exact sinkScanAux_ge (fun q => !sinkIsWs (b q)) ip (ip - p + 1) p

private theorem sinkSecondTokenQ_lt_32 (b : Nat → UInt8) (ee ip : Nat)
    (hee : ee < 2 ^ 32) (hip : ip < 2 ^ 32) :
    sinkSecondTokenQ b ee ip < 2 ^ 32 := by
  unfold sinkSecondTokenQ
  by_cases hle : ee ≤ ip
  · have hrec := sinkScanAux_le_of_le (fun q => sinkIsWs (b q)) ip
      (ip - ee + 1) ee hle
    omega
  · have hnot : ¬ ee < ip := by omega
    have heq := sinkScanAux_eq_start_of_not (fun q => sinkIsWs (b q))
      ip (ip - ee + 1) ee hnot
    rw [heq]
    exact hee

private theorem ngDigitScanAux_le (pbytes : Nat → UInt8) (n : Nat) :
    ∀ (k i : Nat), i ≤ n → ngDigitScanAux pbytes n k i ≤ n := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simpa [ngDigitScanAux] using hi
  | succ k ih =>
    intro i hi
    unfold ngDigitScanAux
    by_cases hcond : (decide (i < n) && ngIsDigit (pbytes i)) = true
    · have hd : decide (i < n) = true := by
        cases d : decide (i < n) <;> simp_all
      have hilt : i < n := of_decide_eq_true hd
      have hrec := ih (i + 1) (by omega)
      simp [hcond]
      exact hrec
    · have hfalse : (decide (i < n) && ngIsDigit (pbytes i)) = false := by
        cases h : (decide (i < n) && ngIsDigit (pbytes i)) <;> simp_all
      simp [hfalse]
      exact hi

private theorem ngDigitScan_le (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i ≤ n) : ngDigitScan pbytes n i ≤ n := by
  unfold ngDigitScan
  exact ngDigitScanAux_le pbytes n (n - i) i hi

private theorem ngExpI2_le (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) : ngExpI2 pbytes n i ≤ n := by
  unfold ngExpI2 ngExpI1
  by_cases hsign :
      (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) = true
  · have hd : decide (i + 1 < n) = true := by
      cases d : decide (i + 1 < n) <;> simp_all
    have hilt : i + 1 < n := of_decide_eq_true hd
    simp [hsign]
    omega
  · have hfalse :
        (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) = false := by
      cases h : (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) <;>
        simp_all
    simp [hfalse]
    omega

private theorem ngFinal_reject_le (pbytes : Nat → UInt8) (n i j : Nat)
    (hi : i ≤ n) (h : ngFinal pbytes n i = (false, some j)) : j ≤ n := by
  unfold ngFinal at h
  by_cases hne : i ≠ n
  · rw [if_pos hne] at h
    have hs : some i = some j := congrArg Prod.snd h
    have hij : i = j := Option.some.inj hs
    omega
  · rw [if_neg hne] at h
    have hs : none = some j := congrArg Prod.snd h
    exact absurd hs (by simp)

private theorem ngExponent_reject_le (pbytes : Nat → UInt8) (n i j : Nat)
    (hi : i ≤ n) (h : ngExponent pbytes n i = (false, some j)) : j ≤ n := by
  unfold ngExponent at h
  by_cases hcond : (decide (i < n) && ngIsExp (pbytes i)) = true
  · have hd : decide (i < n) = true := by
      cases d : decide (i < n) <;> simp_all
    have hilt : i < n := of_decide_eq_true hd
    rw [if_pos hcond] at h
    have hi2 : ngExpI2 pbytes n i ≤ n := ngExpI2_le pbytes n i hilt
    by_cases hfail : ngFail pbytes n (ngExpI2 pbytes n i) = true
    · rw [if_pos hfail] at h
      have hs : some (ngExpI2 pbytes n i) = some j := congrArg Prod.snd h
      have hij : ngExpI2 pbytes n i = j := Option.some.inj hs
      omega
    · rw [if_neg hfail] at h
      have hscan : ngDigitScan pbytes n (ngExpI2 pbytes n i) ≤ n :=
        ngDigitScan_le pbytes n (ngExpI2 pbytes n i) hi2
      exact ngFinal_reject_le pbytes n (ngDigitScan pbytes n (ngExpI2 pbytes n i))
        j hscan h
  · rw [if_neg hcond] at h
    exact ngFinal_reject_le pbytes n i j hi h

private theorem ngAfterInt_reject_le (pbytes : Nat → UInt8) (n i j : Nat)
    (hi : i ≤ n) (h : ngAfterInt pbytes n i = (false, some j)) : j ≤ n := by
  unfold ngAfterInt at h
  by_cases hcond : (decide (i < n) && ngIsDot (pbytes i)) = true
  · have hd : decide (i < n) = true := by
      cases d : decide (i < n) <;> simp_all
    have hilt : i < n := of_decide_eq_true hd
    rw [if_pos hcond] at h
    have hi1 : i + 1 ≤ n := by omega
    by_cases hfail : ngFail pbytes n (i + 1) = true
    · rw [if_pos hfail] at h
      have hs : some (i + 1) = some j := congrArg Prod.snd h
      have hij : i + 1 = j := Option.some.inj hs
      omega
    · rw [if_neg hfail] at h
      have hscan : ngDigitScan pbytes n (i + 1) ≤ n :=
        ngDigitScan_le pbytes n (i + 1) hi1
      exact ngExponent_reject_le pbytes n (ngDigitScan pbytes n (i + 1))
        j hscan h
  · rw [if_neg hcond] at h
    exact ngExponent_reject_le pbytes n i j hi h

private theorem ngInteger_reject_le (pbytes : Nat → UInt8) (n i j : Nat)
    (hlt : i < n) (h : ngInteger pbytes n i = (false, some j)) : j ≤ n := by
  unfold ngInteger at h
  by_cases hz : ngIsZero (pbytes i) = true
  · rw [if_pos hz] at h
    exact ngAfterInt_reject_le pbytes n (i + 1) j (by omega) h
  · rw [if_neg hz] at h
    by_cases hnd : ngIsNonzeroDigit (pbytes i) = true
    · rw [if_pos hnd] at h
      have hscan : ngDigitScan pbytes n i ≤ n := ngDigitScan_le pbytes n i (by omega)
      exact ngAfterInt_reject_le pbytes n (ngDigitScan pbytes n i) j hscan h
    · rw [if_neg hnd] at h
      have hs : some i = some j := congrArg Prod.snd h
      have hij : i = j := Option.some.inj hs
      omega

private theorem ngAfterSign_reject_le (pbytes : Nat → UInt8) (n i j : Nat)
    (hi : i ≤ n) (h : ngAfterSign pbytes n i = (false, some j)) : j ≤ n := by
  unfold ngAfterSign at h
  by_cases hcond : decide (n ≤ i) = true
  · rw [if_pos hcond] at h
    have hs : some i = some j := congrArg Prod.snd h
    have hij : i = j := Option.some.inj hs
    omega
  · have hnot : ¬ n ≤ i := by
      intro hle
      exact hcond (decide_eq_true hle)
    have hlt : i < n := by omega
    rw [if_neg hcond] at h
    exact ngInteger_reject_le pbytes n i j hlt h

private theorem ngScalar_reject_le (pbytes : Nat → UInt8) (n j : Nat)
    (h : ngScalar pbytes n = (false, some j)) : j ≤ n := by
  unfold ngScalar at h
  dsimp only at h
  by_cases hminus : (decide (0 < n) && ngIsMinus (pbytes 0)) = true
  · have hd : decide (0 < n) = true := by
      cases d : decide (0 < n) <;> simp_all
    have hpos : 0 < n := of_decide_eq_true hd
    rw [if_pos hminus] at h
    exact ngAfterSign_reject_le pbytes n 1 j (by omega) h
  · rw [if_neg hminus] at h
    exact ngAfterSign_reject_le pbytes n 0 j (Nat.zero_le n) h

private theorem numGrammarModel_reject_le (pbytes : Nat → UInt8) (n ei : Nat)
    (h : numGrammarModel pbytes n = (false, some ei)) : ei ≤ n := by
  unfold numGrammarModel at h
  by_cases hf : ngFastCond pbytes n = true
  · rw [if_pos hf] at h
    have hs : none = some ei := congrArg Prod.snd h
    exact absurd hs (by simp)
  · rw [if_neg hf] at h
    exact ngScalar_reject_le pbytes n ei h

private theorem neLitLoopAux_some_le (qbytes : Nat → UInt8) (n lit ln : Nat) :
    ∀ k i w, i ≤ n → neLitLoopAux qbytes n lit ln k i = some w → w ≤ n := by
  intro k
  induction k with
  | zero =>
    intro i w hi h
    exact absurd h (by simp [neLitLoopAux])
  | succ k ih =>
    intro i w hi h
    unfold neLitLoopAux at h
    by_cases hilt : i < ln
    · rw [if_pos hilt] at h
      by_cases hge : i ≥ n
      · rw [if_pos hge] at h
        have hiw : i = w := Option.some.inj h
        omega
      · rw [if_neg hge] at h
        by_cases hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256
        · rw [if_pos hbad] at h
          have hiw : i = w := Option.some.inj h
          omega
        · rw [if_neg hbad] at h
          exact ih (i + 1) w (by omega) h
    · rw [if_neg hilt] at h
      exact absurd h (by simp)

private theorem neLitLoopAux_not_none (qbytes : Nat → UInt8) (n lit ln : Nat) :
    ∀ k i, i ≤ n → n < ln → n - i < k →
      neLitLoopAux qbytes n lit ln k i ≠ none := by
  intro k
  induction k with
  | zero =>
    intro i hi hn hdiff
    omega
  | succ k ih =>
    intro i hi hn hdiff
    unfold neLitLoopAux
    have hilt : i < ln := by omega
    rw [if_pos hilt]
    by_cases hge : i ≥ n
    · rw [if_pos hge]
      simp
    · rw [if_neg hge]
      by_cases hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256
      · rw [if_pos hbad]
        simp
      · rw [if_neg hbad]
        exact ih (i + 1) (by omega) hn (by omega)

private theorem neLitLoopOutcome_some_le (qbytes : Nat → UInt8) (n lit ln w : Nat)
    (h : neLitLoopOutcome qbytes n lit ln 0 = some w) : w ≤ n := by
  unfold neLitLoopOutcome at h
  exact neLitLoopAux_some_le qbytes n lit ln (ln - 0) 0 w (Nat.zero_le n) h

private theorem neLitLoopOutcome_some_of_n_lt (qbytes : Nat → UInt8)
    (n lit ln : Nat) (h : n < ln) :
    ∃ w, neLitLoopOutcome qbytes n lit ln 0 = some w := by
  unfold neLitLoopOutcome
  have hne : neLitLoopAux qbytes n lit ln (ln - 0) 0 ≠ none :=
    neLitLoopAux_not_none qbytes n lit ln (ln - 0) 0 (Nat.zero_le n) h (by omega)
  cases hres : neLitLoopAux qbytes n lit ln (ln - 0) 0 with
  | none => exact absurd hres hne
  | some w => exact ⟨w, rfl⟩

private theorem neLitModel_reject_le (qbytes : Nat → UInt8) (n lit ln w : Nat)
    (h : neLitModel qbytes n lit ln = (false, some w)) : w ≤ n := by
  unfold neLitModel at h
  by_cases hfast : n = ln ∧ (neLitWord qbytes &&& neLitMask ln) = lit
  · rw [if_pos hfast] at h
    have hs : none = some w := congrArg Prod.snd h
    exact absurd hs (by simp)
  · rw [if_neg hfast] at h
    cases hout : neLitLoopOutcome qbytes n lit ln 0 with
    | some v =>
      simp only [hout] at h
      have hs : some v = some w := congrArg Prod.snd h
      have hvw : v = w := Option.some.inj hs
      have hv : v ≤ n := neLitLoopOutcome_some_le qbytes n lit ln v hout
      omega
    | none =>
      simp only [hout] at h
      by_cases hne : n = ln
      · rw [if_pos hne] at h
        have hs : none = some w := congrArg Prod.snd h
        exact absurd hs (by simp)
      · rw [if_neg hne] at h
        have hs : some ln = some w := congrArg Prod.snd h
        have hlw : ln = w := Option.some.inj hs
        have hnlt : ¬ n < ln := by
          intro hlt
          obtain ⟨v, hv⟩ := neLitLoopOutcome_some_of_n_lt qbytes n lit ln hlt
          rw [hout] at hv
          exact absurd hv (by simp)
        omega

/-! ## Offset-width context invariant -/

private abbrev SinkCtxOffsetWidth {σ : Type} (c : SinkCtx σ) : Prop :=
  c.err_offset < 2 ^ 64 ∧ c.refuse_offset < 2 ^ 64 ∧
    c.err_reason < 2 ^ 64 ∧ ∀ i, c.ep i < 2 ^ 32

private theorem sinkCtxOffsetWidth_congr {σ : Type} {c c' : SinkCtx σ}
    (h : SinkCtxOffsetWidth c)
    (ho : c'.err_offset = c.err_offset)
    (hr : c'.refuse_offset = c.refuse_offset)
    (hrea : c'.err_reason = c.err_reason)
    (hep : ∀ i, c'.ep i = c.ep i) : SinkCtxOffsetWidth c' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ho]; exact h1
  · rw [hr]; exact h2
  · rw [hrea]; exact h3
  · intro i; rw [hep i]; exact h4 i

private theorem sinkCtxOffsetWidth_sink {σ : Type} (c : SinkCtx σ) (s : σ)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth ({ c with sink := s } : SinkCtx σ) :=
  sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)

private theorem sinkWalkInvalidModel_offsetSafe {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) (h : SinkCtxOffsetWidth c)
    (hreason : reason < 2 ^ 64) (hoffset : offset < 2 ^ 64) :
    SinkCtxOffsetWidth (sinkWalkInvalidModel c reason offset).1 := by
  rcases h with ⟨ho, hr, hrea, hep⟩
  unfold sinkWalkInvalidModel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hoffset
  · simpa using hr
  · simpa using hreason
  · intro i; simpa using hep i

private theorem sinkWalkLimitModel_offsetSafe {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) (h : SinkCtxOffsetWidth c)
    (hreason : reason < 2 ^ 64) (hoffset : offset < 2 ^ 64) :
    SinkCtxOffsetWidth (sinkWalkLimitModel c reason offset).1 := by
  rcases h with ⟨ho, hr, hrea, hep⟩
  unfold sinkWalkLimitModel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hoffset
  · simpa using hr
  · simpa using hreason
  · intro i; simpa using hep i

private theorem sinkFailModel_offsetSafe {σ : Type} (c : SinkCtx σ)
    (e : SinkFail) (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (sinkFailModel c e).1 := by
  rcases h with ⟨ho, hr, hrea, hep⟩
  unfold sinkFailModel
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ho
  · simpa using hr
  · simpa using hrea
  · intro i; simpa using hep i

private theorem swWithErr_offsetSafe {σ : Type} (c : SinkCtx σ)
    (code reason offset : Nat) (h : SinkCtxOffsetWidth c)
    (hreason : reason < 2 ^ 64) (hoffset : offset < 2 ^ 64) :
    SinkCtxOffsetWidth (swWithErr c code reason offset) := by
  rcases h with ⟨ho, hr, hrea, hep⟩
  unfold swWithErr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hoffset
  · simpa using hr
  · simpa using hreason
  · intro i; simpa using hep i

private theorem swWithK_offsetSafe {σ : Type} (c : SinkCtx σ) (k : Nat)
    (h : SinkCtxOffsetWidth c) : SinkCtxOffsetWidth (swWithK c k) := by
  unfold swWithK
  exact sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)

private theorem swWithSinkK_offsetSafe {σ : Type} (c : SinkCtx σ) (s : σ)
    (k : Nat) (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (swWithSinkK c s k) := by
  unfold swWithSinkK
  exact sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)

private theorem swWithSinkError_offsetSafe {σ : Type} (c : SinkCtx σ) (s : σ)
    (e : SinkFail) (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (swWithSinkError c s e) := by
  unfold swWithSinkError
  exact sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)

/-! ## Closed helper bodies preserve offset width -/

private theorem sinkWalkBodyFirst_offsetSafe {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat)
    (hext : SinkWalkExternsOutcomeWidth ext) (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (sinkWalkBodyFirst ext empty c quote close).1 := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simpa [hempty] using h
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        have hreason : reason < 2 ^ 64 := by
          have hb := validateBody_reason_lt_2_64 hext c.win quote close c.xp
            (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp
          simpa [hval] using hb
        have hoff : off < 2 ^ 64 := by
          have hb := validateBody_offset_lt_2_64 hext c.win quote close c.xp
            (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp
          simpa [hval] using hb
        have hbase : SinkCtxOffsetWidth ({ c with xj := xj' } : SinkCtx σ) :=
          sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)
        by_cases hret : ret = 0
        · have hres := sinkWalkInvalidModel_offsetSafe
            ({ c with xj := xj' } : SinkCtx σ) reason off hbase hreason hoff
          simpa [hval, hret] using hres
        · simpa [hval, hret] using hbase
    · rw [if_neg hcond]
      dsimp only
      have hc0 : SinkCtxOffsetWidth
          ({ c with xj := advanceXj c.xp (quote + 1) c.nxp c.xj } : SinkCtx σ) :=
        sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)
      exact hc0

private theorem sinkWalkBodyPolicy_offsetSafe {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat)
    (hext : SinkWalkExternsOutcomeWidth ext)
    (hquote : quote < 2 ^ 32) (hclose : close < 2 ^ 32)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (sinkWalkBodyPolicy ext policy c quote close).1 := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        by_cases htw : (pol &&& swTwBodyNoncharacter) ≠ 0
        · simp only [if_pos htw]
          have hat : atVal ≤ close - quote - 1 := by
            have hb := bodyScan_atVal_le_len hext
              (fun i => c.win (quote + 1 + i)) (close - quote - 1)
            simpa [hscan] using hb
          have hat_le_close : atVal ≤ close := by omega
          have hat_lt : atVal < 2 ^ 32 := by omega
          rcases h with ⟨ho, hr, hrea, hep⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa using add_one_lt_two_pow_64_of_lt_two_pow_32 hquote
          · simpa using add_one_add_lt_two_pow_64 hquote hat_lt
          · simpa using swReasonSinkAbort_lt
          · intro i; simpa using hep i
        · simp only [if_neg htw]
          simpa using h
    · simp only [if_neg hhi]
      simpa using h
  · simp only [if_neg hpol]
    simpa using h

private theorem sinkWalkBodySink_offsetSafe {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (sinkWalkBodySink ops c quote close is_key).1 := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    have hbase : SinkCtxOffsetWidth ({ c with sink := σ' } : SinkCtx σ) :=
      sinkCtxOffsetWidth_sink c σ' h
    cases r with
    | ok u => simpa [hcall] using hbase
    | error e =>
      have hres := sinkFailModel_offsetSafe
        ({ c with sink := σ' } : SinkCtx σ) e hbase
      simpa [hcall] using hres

private theorem sinkWalkBodyModel_offsetSafe {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool)
    (hext : SinkWalkExternsOutcomeWidth ext)
    (hquote : quote < 2 ^ 32) (hclose : close < 2 ^ 32)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth
      (sinkWalkBodyModel ops ext empty policy c quote close is_key).1 := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact sinkWalkBodyFirst_offsetSafe ext empty c quote close hext h
  · simp only [if_neg h1]
    have hfirst : SinkCtxOffsetWidth
        (sinkWalkBodyFirst ext empty c quote close).1 :=
      sinkWalkBodyFirst_offsetSafe ext empty c quote close hext h
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      exact sinkWalkBodyPolicy_offsetSafe ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close hext
        hquote hclose hfirst
    · simp only [if_neg h2]
      have hsecond : SinkCtxOffsetWidth
          (sinkWalkBodyPolicy ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close).1 :=
        sinkWalkBodyPolicy_offsetSafe ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close hext
          hquote hclose hfirst
      exact sinkWalkBodySink_offsetSafe ops
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
        quote close is_key hsecond

private theorem sinkStringValueAtModel_offsetSafe {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (hext : SinkWalkExternsOutcomeWidth ext)
    (hp : p < 2 ^ 32) (hclose : close < 2 ^ 32)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth
      (sinkStringValueAtModel ops ext empty policy c p close n).1 := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · simp only [if_pos hge]
    exact sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedEnd p h
      swReasonUnexpectedEnd_lt (lt_two_pow_64_of_lt_two_pow_32 hp)
  · simp only [if_neg hge]
    exact sinkWalkBodyModel_offsetSafe ops ext empty policy c p close false
      hext hp hclose h

private theorem gapOff_lt_two_pow_64 (gap : SinkGapRecoverOp)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64)
    (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat) (k pu base : Nat)
    (hbase : base < 2 ^ 64) (hpu : pu < 2 ^ 64) :
    (let (hasErr, gapOffVal) := gap.call b n ep (2 ^ 64 - 1) k pu
     if hasErr ≠ 0 then gapOffVal else base) < 2 ^ 64 := by
  cases hcall : gap.call b n ep (2 ^ 64 - 1) k pu with
  | mk hasErr gapVal =>
    have hgv : gapVal < 2 ^ 64 := by
      have hh := hgapWidth b n ep (2 ^ 64 - 1) k pu hpu
      simpa [hcall] using hh
    by_cases he : hasErr ≠ 0
    · simp [hcall, he, hgv]
    · simp [hcall, he, hbase]

private theorem sinkScalarAfter_offsetSafe {σ : Type} (c : SinkCtx σ)
    (b : Nat → UInt8) (ee ip : Nat) (σ' : σ) (r : Except SinkFail Unit)
    (hbase : SinkCtxOffsetWidth ({ c with sink := σ' } : SinkCtx σ))
    (hq : sinkSecondTokenQ b ee ip < 2 ^ 64) :
    SinkCtxOffsetWidth
      (let c' := { c with sink := σ' }
       match r with
       | .ok _ =>
           if ee < ip then
             let q := sinkSecondTokenQ b ee ip
             if q < ip then sinkWalkInvalidModel c' swReasonUnexpectedByte q
             else (c', swWalkOk)
           else (c', swWalkOk)
       | .error e => sinkFailModel c' e).1 := by
  cases r with
  | ok u =>
    cases u
    dsimp only
    by_cases h1 : ee < ip
    · simp only [if_pos h1]
      by_cases h2 : sinkSecondTokenQ b ee ip < ip
      · simp only [if_pos h2]
        exact sinkWalkInvalidModel_offsetSafe
          ({ c with sink := σ' } : SinkCtx σ) swReasonUnexpectedByte
          (sinkSecondTokenQ b ee ip) hbase swReasonUnexpectedByte_lt hq
      · simp only [if_neg h2]
        exact hbase
    · simp only [if_neg h1]
      exact hbase
  | error e =>
    dsimp only
    exact sinkFailModel_offsetSafe ({ c with sink := σ' } : SinkCtx σ) e hbase

private theorem sinkScalarAtModel_offsetSafe {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64)
    (hp : p < 2 ^ 32) (hip : ip < 2 ^ 32)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth (sinkScalarAtModel ops gap c p ip k n).1 := by
  have hp64 : p < 2 ^ 64 := lt_two_pow_64_of_lt_two_pow_32 hp
  have hee_lt32 : sinkScalarEe c.b p ip < 2 ^ 32 :=
    sinkScalarEe_lt_32 c.b p ip hp hip
  have hee_ge : p ≤ sinkScalarEe c.b p ip := sinkScalarEe_ge c.b p ip
  unfold sinkScalarAtModel
  dsimp only
  by_cases hlead : sinkNumberLead (c.b p) = true
  · simp only [if_pos hlead]
    cases hnum : numGrammarModel (fun j => c.b (p + j))
        (sinkScalarEe c.b p ip - p) with
    | mk okb eiOpt =>
      cases okb with
      | true =>
        cases hcall : ops.number c.sink p (sinkScalarEe c.b p ip) with
        | mk σ' r =>
          have hbase : SinkCtxOffsetWidth ({ c with sink := σ' } : SinkCtx σ) :=
            sinkCtxOffsetWidth_sink c σ' h
          have hq : sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < 2 ^ 64 := by
            have hq32 := sinkSecondTokenQ_lt_32 c.b
              (sinkScalarEe c.b p ip) ip hee_lt32 hip
            exact lt_two_pow_64_of_lt_two_pow_32 hq32
          have hres := sinkScalarAfter_offsetSafe c c.b
            (sinkScalarEe c.b p ip) ip σ' r hbase hq
          simp only [hnum, hcall]
          exact hres
      | false =>
        cases eiOpt with
        | none =>
          have hbase : p + 0 < 2 ^ 64 := by omega
          have hoff : (let (hasErr, gapOffVal) :=
                gap.call c.b n c.ep (2 ^ 64 - 1) k p
              if hasErr ≠ 0 then gapOffVal else p + 0) < 2 ^ 64 :=
            gapOff_lt_two_pow_64 gap hgapWidth c.b n c.ep k p (p + 0) hbase hp64
          have hres := sinkWalkInvalidModel_offsetSafe c swReasonBadNumber
            (let (hasErr, gapOffVal) :=
                gap.call c.b n c.ep (2 ^ 64 - 1) k p
             if hasErr ≠ 0 then gapOffVal else p + 0)
            h swReasonBadNumber_lt hoff
          simp only [hnum, Option.getD_none]
          exact hres
        | some ei =>
          have hgram : ei ≤ sinkScalarEe c.b p ip - p :=
            numGrammarModel_reject_le (fun j => c.b (p + j))
              (sinkScalarEe c.b p ip - p) ei hnum
          have hsum : p + ei < 2 ^ 32 := by
            have hle : p + ei ≤ sinkScalarEe c.b p ip := by omega
            omega
          have hbase : p + ei < 2 ^ 64 :=
            lt_two_pow_64_of_lt_two_pow_32 hsum
          have hoff : (let (hasErr, gapOffVal) :=
                gap.call c.b n c.ep (2 ^ 64 - 1) k p
              if hasErr ≠ 0 then gapOffVal else p + ei) < 2 ^ 64 :=
            gapOff_lt_two_pow_64 gap hgapWidth c.b n c.ep k p (p + ei) hbase hp64
          have hres := sinkWalkInvalidModel_offsetSafe c swReasonBadNumber
            (let (hasErr, gapOffVal) :=
                gap.call c.b n c.ep (2 ^ 64 - 1) k p
             if hasErr ≠ 0 then gapOffVal else p + ei)
            h swReasonBadNumber_lt hoff
          simp only [hnum, Option.getD_some]
          exact hres
  · simp only [if_neg hlead]
    cases hsel : sinkLiteralSelect (c.b p) with
    | none =>
      have hoff : (let (hasErr, gapOffVal) :=
            gap.call c.b n c.ep (2 ^ 64 - 1) k p
          if hasErr ≠ 0 then gapOffVal else p) < 2 ^ 64 :=
        gapOff_lt_two_pow_64 gap hgapWidth c.b n c.ep k p p hp64 hp64
      have hres := sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedByte
        (let (hasErr, gapOffVal) :=
            gap.call c.b n c.ep (2 ^ 64 - 1) k p
         if hasErr ≠ 0 then gapOffVal else p)
        h swReasonUnexpectedByte_lt hoff
      simp only [hsel]
      exact hres
    | some x =>
      rcases x with ⟨lit, ln, isBool, val⟩
      cases hlit : neLitModel (fun j => c.b (p + j))
          (sinkScalarEe c.b p ip - p) lit ln with
      | mk okb eiOpt =>
        cases okb with
        | true =>
          cases hcall :
              (if isBool then ops.boolean c.sink val
               else ops.nullValue c.sink) with
          | mk σ' r =>
            have hbase : SinkCtxOffsetWidth ({ c with sink := σ' } : SinkCtx σ) :=
              sinkCtxOffsetWidth_sink c σ' h
            have hq : sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < 2 ^ 64 := by
              have hq32 := sinkSecondTokenQ_lt_32 c.b
                (sinkScalarEe c.b p ip) ip hee_lt32 hip
              exact lt_two_pow_64_of_lt_two_pow_32 hq32
            have hres := sinkScalarAfter_offsetSafe c c.b
              (sinkScalarEe c.b p ip) ip σ' r hbase hq
            simp only [hsel, hlit, hcall]
            exact hres
        | false =>
          cases eiOpt with
          | none =>
            have hbase : p + 0 < 2 ^ 64 := by omega
            have hoff : (let (hasErr, gapOffVal) :=
                  gap.call c.b n c.ep (2 ^ 64 - 1) k p
                if hasErr ≠ 0 then gapOffVal else p + 0) < 2 ^ 64 :=
              gapOff_lt_two_pow_64 gap hgapWidth c.b n c.ep k p (p + 0) hbase hp64
            have hres := sinkWalkInvalidModel_offsetSafe c swReasonBadLiteral
              (let (hasErr, gapOffVal) :=
                  gap.call c.b n c.ep (2 ^ 64 - 1) k p
               if hasErr ≠ 0 then gapOffVal else p + 0)
              h swReasonBadLiteral_lt hoff
            simp only [hsel, hlit, Option.getD_none]
            exact hres
          | some ei =>
            have hgram : ei ≤ sinkScalarEe c.b p ip - p :=
              neLitModel_reject_le (fun j => c.b (p + j))
                (sinkScalarEe c.b p ip - p) lit ln ei hlit
            have hsum : p + ei < 2 ^ 32 := by
              have hle : p + ei ≤ sinkScalarEe c.b p ip := by omega
              omega
            have hbase : p + ei < 2 ^ 64 :=
              lt_two_pow_64_of_lt_two_pow_32 hsum
            have hoff : (let (hasErr, gapOffVal) :=
                  gap.call c.b n c.ep (2 ^ 64 - 1) k p
                if hasErr ≠ 0 then gapOffVal else p + ei) < 2 ^ 64 :=
              gapOff_lt_two_pow_64 gap hgapWidth c.b n c.ep k p (p + ei) hbase hp64
            have hres := sinkWalkInvalidModel_offsetSafe c swReasonBadLiteral
              (let (hasErr, gapOffVal) :=
                  gap.call c.b n c.ep (2 ^ 64 - 1) k p
               if hasErr ≠ 0 then gapOffVal else p + ei)
              h swReasonBadLiteral_lt hoff
            simp only [hsel, hlit, Option.getD_some]
            exact hres

/-! ## Mutual walk induction -/

private theorem sinkAux_offsetWidth {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool)
    (hext : SinkWalkExternsOutcomeWidth ext)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkCtxOffsetWidth c → p < 2 ^ 32 →
          SinkCtxOffsetWidth (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkCtxOffsetWidth c → quote < 2 ^ 32 →
          SinkCtxOffsetWidth (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k h hp
      simpa [sinkValueAtTokenAux] using h
    · intro c depth h
      simpa [sinkObjectLoopAux] using h
    · intro c depth k quote h hq
      simpa [sinkObjectMemberAux] using h
    · intro c depth h
      simpa [sinkArrayLoopAux] using h
    · intro c depth k h
      simpa [sinkArrayStepAux] using h
  | succ f ih =>
    have ihV : ∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkCtxOffsetWidth c → p < 2 ^ 32 →
          SinkCtxOffsetWidth (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1 := ih.1
    have ihObj : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1 := ih.2.1
    have ihMem : ∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkCtxOffsetWidth c → quote < 2 ^ 32 →
          SinkCtxOffsetWidth (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1 := ih.2.2.1
    have ihArr : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1 := ih.2.2.2.1
    have ihStep : ∀ (c : SinkCtx σ) (depth k : Nat),
        SinkCtxOffsetWidth c →
          SinkCtxOffsetWidth (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1 := ih.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k h hp
      by_cases hge : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hge]
        have hres := sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedByte p
          h swReasonUnexpectedByte_lt (lt_two_pow_64_of_lt_two_pow_32 hp)
        simpa [sinkWalkInvalidModel] using hres
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hge hb7b hd]
            have hres := sinkWalkLimitModel_offsetSafe c swReasonDepthExceeded p
              h swReasonDepthExceeded_lt (lt_two_pow_64_of_lt_two_pow_32 hp)
            simpa [sinkWalkLimitModel] using hres
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hge hb7b hd hcall]
                have hbase := sinkCtxOffsetWidth_sink c σ' h
                have hres := sinkFailModel_offsetSafe
                  ({ c with sink := σ' } : SinkCtx σ) e hbase
                simpa [sinkFailModel] using hres
              | ok u =>
                have hbase := sinkCtxOffsetWidth_sink c σ' h
                have hOL : SinkCtxOffsetWidth (sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1)).1 :=
                  ihObj { c with sink := σ', k := k } (depth + 1)
                    (sinkCtxOffsetWidth_congr hbase (by simp) (by simp) (by simp) (fun i => by simp))
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hc3 : SinkCtxOffsetWidth c3 := by simpa [hres] using hOL
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hd hcall hres hr]
                    simpa using hc3
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hd hcall hres hr]
                    simpa using hc3
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hge hb7b hb5b hd]
              have hres := sinkWalkLimitModel_offsetSafe c swReasonDepthExceeded p
                h swReasonDepthExceeded_lt (lt_two_pow_64_of_lt_two_pow_32 hp)
              simpa [sinkWalkLimitModel] using hres
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hge hb7b hb5b hd hcall]
                  have hbase := sinkCtxOffsetWidth_sink c σ' h
                  have hres := sinkFailModel_offsetSafe
                    ({ c with sink := σ' } : SinkCtx σ) e hbase
                  simpa [sinkFailModel] using hres
                | ok u =>
                  have hbase := sinkCtxOffsetWidth_sink c σ' h
                  have hAL : SinkCtxOffsetWidth (sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1)).1 :=
                    ihArr { c with sink := σ', k := k } (depth + 1)
                      (sinkCtxOffsetWidth_congr hbase (by simp) (by simp) (by simp) (fun i => by simp))
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hc3 : SinkCtxOffsetWidth c3 := by simpa [hres] using hAL
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hb5b hd hcall hres hr]
                      simpa using hc3
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hge hb7b hb5b hd hcall hres hr]
                      simpa using hc3
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hge hb7b hb5b hb22]
              dsimp only
              exact sinkStringValueAtModel_offsetSafe ops ext empty policy c p
                (c.ep k) c.n hext hp (h.2.2.2 k) h
            · rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hge hb7b hb5b hb22]
              dsimp only
              exact sinkScalarAtModel_offsetSafe ops gap c p (c.ep k) k c.n
                hgapWidth hp (h.2.2.2 k) h
    · -- objectLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        have hres := sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedByte
          (c.ep c.k) h swReasonUnexpectedByte_lt
          (lt_two_pow_64_of_lt_two_pow_32 (h.2.2.2 c.k))
        simpa [sinkWalkInvalidModel] using hres
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              have hbase := sinkCtxOffsetWidth_sink c σ' h
              have hres : SinkCtxOffsetWidth
                  ({ { c with sink := σ' } with k := c.k + 1 } : SinkCtx σ) :=
                sinkCtxOffsetWidth_congr hbase (by simp) (by simp) (by simp) (fun i => by simp)
              exact hres
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              have hbase := sinkCtxOffsetWidth_sink c σ' h
              have hres : SinkCtxOffsetWidth
                  ({ { c with sink := σ' } with sink_error := some e } : SinkCtx σ) :=
                sinkCtxOffsetWidth_congr hbase (by simp) (by simp) (by simp) (fun i => by simp)
              exact hres
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            exact ihMem c depth (c.k + 1) (c.ep c.k) h (h.2.2.2 c.k)
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            have hres := sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedByte
              (c.ep c.k) h swReasonUnexpectedByte_lt
              (lt_two_pow_64_of_lt_two_pow_32 (h.2.2.2 c.k))
            simpa [sinkWalkInvalidModel] using hres
    · -- objectMember
      intro c depth k quote h hquote
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        have hres := sinkWalkInvalidModel_offsetSafe c swReasonUnexpectedEnd quote
          h swReasonUnexpectedEnd_lt (lt_two_pow_64_of_lt_two_pow_32 hquote)
        simpa [sinkWalkInvalidModel] using hres
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbSafe : SinkCtxOffsetWidth wb.1 := by
          have hv := sinkWalkBodyModel_offsetSafe ops ext empty policy c quote
            (c.ep k) true hext hquote (h.2.2.2 k) h
          simpa [hwb] using hv
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            exact swWithErr_offsetSafe wb.1 swWalkInvalid swReasonExpectedColon
              (wb.1.ep (k + 1)) hwbSafe swReasonExpectedColon_lt
              (lt_two_pow_64_of_lt_two_pow_32 (hwbSafe.2.2.2 (k + 1)))
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              exact swWithErr_offsetSafe wb.1 swWalkInvalid swReasonExpectedColon
                (wb.1.ep (k + 1)) hwbSafe swReasonExpectedColon_lt
                (lt_two_pow_64_of_lt_two_pow_32 (hwbSafe.2.2.2 (k + 1)))
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hVP : SinkCtxOffsetWidth outV.1 := by
                have hv := ihV wb.1 (wb.1.ep (k + 2)) depth (k + 3) hwbSafe
                  (hwbSafe.2.2.2 (k + 2))
                simpa [houtV] using hv
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  exact swWithErr_offsetSafe outV.1 swWalkInvalid
                    swReasonExpectedComma (outV.1.ep outV.2.1) hVP
                    swReasonExpectedComma_lt
                    (lt_two_pow_64_of_lt_two_pow_32 (hVP.2.2.2 outV.2.1))
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact swWithSinkK_offsetSafe outV.1 σ' (outV.2.1 + 1) hVP
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact swWithSinkError_offsetSafe outV.1 σ' e hVP
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        exact swWithErr_offsetSafe outV.1 swWalkInvalid
                          swReasonUnexpectedByte (outV.1.ep (outV.2.1 + 1)) hVP
                          swReasonUnexpectedByte_lt
                          (lt_two_pow_64_of_lt_two_pow_32 (hVP.2.2.2 (outV.2.1 + 1)))
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        exact ihMem outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) hVP
                          (hVP.2.2.2 (outV.2.1 + 1))
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      exact swWithErr_offsetSafe outV.1 swWalkInvalid
                        swReasonExpectedComma (outV.1.ep outV.2.1) hVP
                        swReasonExpectedComma_lt
                        (lt_two_pow_64_of_lt_two_pow_32 (hVP.2.2.2 outV.2.1))
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact hVP
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact hwbSafe
    · -- arrayLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact swWithErr_offsetSafe c swWalkInvalid swReasonUnexpectedByte
          (c.ep c.k) h swReasonUnexpectedByte_lt
          (lt_two_pow_64_of_lt_two_pow_32 (h.2.2.2 c.k))
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact swWithSinkK_offsetSafe c σ' (c.k + 1) h
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact swWithSinkError_offsetSafe c σ' e h
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihStep c depth c.k h
    · -- arrayStep
      intro c depth k h
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hVP : SinkCtxOffsetWidth outV.1 := by
        have hv := ihV c (c.ep k) depth (k + 1) h (h.2.2.2 k)
        simpa [houtV] using hv
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          exact swWithErr_offsetSafe outV.1 swWalkInvalid swReasonExpectedComma
            (outV.1.ep outV.2.1) hVP swReasonExpectedComma_lt
            (lt_two_pow_64_of_lt_two_pow_32 (hVP.2.2.2 outV.2.1))
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                exact swWithSinkK_offsetSafe outV.1 σ' (outV.2.1 + 1) hVP
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                exact swWithSinkError_offsetSafe outV.1 σ' e hVP
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ihStep outV.1 depth (outV.2.1 + 1) hVP
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact swWithErr_offsetSafe outV.1 swWalkInvalid swReasonExpectedComma
                (outV.1.ep outV.2.1) hVP swReasonExpectedComma_lt
                (lt_two_pow_64_of_lt_two_pow_32 (hVP.2.2.2 outV.2.1))
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact hVP

/-! ## Parse and walk wrappers -/

private theorem sinkParseValueAtAux_offsetSafe {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (hext : SinkWalkExternsOutcomeWidth ext)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64)
    (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (h : SinkCtxOffsetWidth c) :
    SinkCtxOffsetWidth
      (sinkParseValueAtAux ops ext gap empty policy f c depth).1 := by
  have hc0 : SinkCtxOffsetWidth ({ c with k := c.k + 1 } : SinkCtx σ) :=
    sinkCtxOffsetWidth_congr h (by simp) (by simp) (by simp) (fun i => by simp)
  have hp : c.ep c.k < 2 ^ 32 := h.2.2.2 c.k
  have hv := (sinkAux_offsetWidth ops ext gap empty policy hext hgapWidth f).1
    { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) hc0 hp
  rw [sinkParseValueAtAux_eq ops ext gap empty policy f c depth]
  dsimp only
  exact swWithK_offsetSafe _ _ hv

private theorem sinkWalkAux_offsetSafe {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (hext : SinkWalkExternsOutcomeWidth ext)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64)
    (f : Nat) (a : SinkWalkArgs σ) (h : SinkCtxOffsetWidth (sinkWalkInitialCtx a)) :
    SinkCtxOffsetWidth (sinkWalkAux ops ext gap empty policy f a).1 := by
  have hparse : SinkCtxOffsetWidth
      (sinkParseValueAtAux ops ext gap empty policy f
        (sinkWalkInitialCtx a) 0).1 :=
    sinkParseValueAtAux_offsetSafe ops ext gap empty policy hext hgapWidth f
      (sinkWalkInitialCtx a) 0 h
  cases hres : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 with
  | mk c1 r =>
    have hc1 : SinkCtxOffsetWidth c1 := by simpa [hres] using hparse
    by_cases hr : r = swWalkOk
    · have hparse_ok : sinkParseValueAtAux ops ext gap empty policy f
          (sinkWalkInitialCtx a) 0 = (c1, swWalkOk) := by
        simpa [hr] using hres
      by_cases hnxt : c1.ep c1.k < a.n
      · rw [sinkWalk_trailing ops ext gap empty policy f a c1 hparse_ok hnxt]
        exact swWithErr_offsetSafe c1 swWalkInvalid swReasonTrailingData
          (c1.ep c1.k) hc1 swReasonTrailingData_lt
          (lt_two_pow_64_of_lt_two_pow_32 (hc1.2.2.2 c1.k))
      · rw [sinkWalk_ok ops ext gap empty policy f a c1 hparse_ok hnxt]
        exact swWithErr_offsetSafe c1 swWalkOk 0 0 hc1
          (Nat.two_pow_pos 64) (Nat.two_pow_pos 64)
    · rw [sinkWalk_parse_fail ops ext gap empty policy f a c1 r hres hr]
      exact hc1

/-! ## Public result-width theorem -/

/-- Under the source walk width, extern outcome-width, gap-offset width and
initial refusal-offset bounds, every error/refusal offset and error reason left
by the walk model fits in an 8-byte `Outcome` field. -/
theorem sinkWalkModel_result_width
    {ops : SinkOps FusedDomState} {ext : SinkWalkExterns}
    {gap : SinkGapRecoverOp} {empty policy : Bool} {L : Nat}
    (a : SinkWalkArgs FusedDomState)
    (hw : SinkWalkWidth a L)
    (hext : SinkWalkExternsOutcomeWidth ext)
    (hgapWidth : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (gap.call b n ep m k pu).2 < 2 ^ 64)
    (hrefuse : a.refuse_offset < 2 ^ 64)
    (hL : L + 20 < 2 ^ 64) :
    let c := (sinkWalkModel ops ext gap empty policy L a).1
    c.err_offset < 2 ^ 64 ∧ c.refuse_offset < 2 ^ 64 ∧
      c.err_reason < 2 ^ 64 := by
  have h0 : SinkCtxOffsetWidth (sinkWalkInitialCtx a) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [sinkWalkInitialCtx] using (Nat.two_pow_pos 64)
    · simpa [sinkWalkInitialCtx] using hrefuse
    · simpa [sinkWalkInitialCtx] using (Nat.two_pow_pos 64)
    · intro i
      simpa [sinkWalkInitialCtx] using hw.ep_lt i
  unfold sinkWalkModel
  have hres := sinkWalkAux_offsetSafe ops ext gap empty policy hext hgapWidth
    (swWalkFuel L a) a h0
  rcases hres with ⟨ho, hr, hrea, _⟩
  exact ⟨ho, hr, hrea⟩

end Zjson.ParserProof.FusedRefinement
