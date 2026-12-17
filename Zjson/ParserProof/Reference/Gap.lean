/-
# Reference gap bounds and first-difference offsets

The model's lexeme-end scan is bounded by `[p, ip]` and stops on whitespace, and
its rejection offset is the reference's first differing keyword position. This
module proves the scan's bounds, moves the reference's `firstDiff` from the
truncated document to the whole document, shows a failed prefix test finds a
keyword position, and identifies the model's written offset with `firstDiff`.
-/
import Zjson.ParserProof.Reference.Literal

namespace Zjson.ParserProof.Reference

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Core

/-! ## Instrumented-monad equations and the scan's bounds -/

private theorem M_bind_val {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).val = (f m.val).val := rfl

private theorem M_pure_val {α : Type} (a : M α) : (M.pure a).val = a := rfl

private theorem peek_val (s : PhaseState) (p : Nat) : (peek s p).val = s.doc.getD p 0 := rfl

private theorem gapEndM_zero (s : PhaseState) (p ip : Nat) :
    gapEndM s p ip 0 = M.pure p := rfl

private theorem gapEndM_succ (s : PhaseState) (p ip f : Nat) :
    gapEndM s p ip (f + 1) =
      (if ip ≤ p then M.pure p
       else M.bind (peek s (ip - 1)) (fun last =>
         if isWsSpace last then gapScanM s p ip f else M.pure ip)) := rfl

private theorem gapScanM_zero (s : PhaseState) (p ip : Nat) :
    gapScanM s p ip 0 = M.pure p := rfl

private theorem gapScanM_succ (s : PhaseState) (p ip f : Nat) :
    gapScanM s p ip (f + 1) =
      (if p < ip then
        M.bind (peek s p) (fun b =>
          if isWsSpace b then M.pure p else gapScanM s (p + 1) ip f)
       else M.pure p) := rfl

/-- With enough fuel and a whitespace fallback at the last scanned position, the
scan stops in `[p, ip]` and, short of `ip`, on a whitespace byte. -/
theorem gapScanM_bounds_aux (s : PhaseState) (ip : Nat) :
    ∀ (fuel p : Nat), p ≤ ip → ip ≤ p + fuel + 1 →
      (p + fuel < ip → isWsSpace (s.doc.getD (p + fuel) 0) = true) →
      let e := (gapScanM s p ip fuel).val
      p ≤ e ∧ e ≤ ip ∧ (e < ip → isWsSpace (s.doc.getD e 0) = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hp h hfb
      rw [gapScanM_zero]
      show p ≤ p ∧ p ≤ ip ∧ (p < ip → isWsSpace (s.doc.getD p 0) = true)
      exact ⟨Nat.le_refl p, hp, fun hlt => hfb (by omega)⟩
  | succ f ih =>
      intro p hp h hfb
      rw [gapScanM_succ]
      by_cases hlt : p < ip
      · rw [if_pos hlt]
        rw [M_bind_val, peek_val]
        by_cases hw : isWsSpace (s.doc.getD p 0) = true
        · rw [if_pos hw]
          show p ≤ p ∧ p ≤ ip ∧ (p < ip → isWsSpace (s.doc.getD p 0) = true)
          exact ⟨Nat.le_refl p, hp, fun hcontra => hw⟩
        · rw [if_neg hw]
          have h' : ip ≤ (p + 1) + f + 1 := by omega
          have hfb' : (p + 1) + f < ip → isWsSpace (s.doc.getD ((p + 1) + f) 0) = true := by
            intro hc
            have hcc : p + (f + 1) < ip := by omega
            have := hfb hcc
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          obtain ⟨h1, h2, h3⟩ := ih (p + 1) (Nat.succ_le_of_lt hlt) h' hfb'
          refine ⟨by omega, h2, h3⟩
      · rw [if_neg hlt]
        show p ≤ p ∧ p ≤ ip ∧ (p < ip → isWsSpace (s.doc.getD p 0) = true)
        have hip : ip ≤ p := Nat.le_of_not_gt hlt
        exact ⟨Nat.le_refl p, by omega, fun hc => by omega⟩

/-- On a nonempty gap the pinned lexeme-end rule returns an end in `[p, ip]`
that, short of `ip`, is whitespace. -/
theorem gapEndM_bounds (s : PhaseState) (p ip : Nat) (hp : p < ip) :
    let e := (gapEndM s p ip (ip - p)).val
    p ≤ e ∧ e ≤ ip ∧ (e < ip → isWsSpace (s.doc.getD e 0) = true) := by
  have hfuel : ip - p = (ip - p - 1) + 1 := by omega
  rw [hfuel, gapEndM_succ]
  rw [if_neg (by omega)]
  rw [M_bind_val, peek_val]
  by_cases hw : isWsSpace (s.doc.getD (ip - 1) 0) = true
  · rw [if_pos hw]
    have hlp : p ≤ ip := Nat.le_of_lt hp
    have hlen : ip ≤ p + (ip - p - 1) + 1 := by omega
    have hfb : p + (ip - p - 1) < ip → isWsSpace (s.doc.getD (p + (ip - p - 1)) 0) = true := by
      intro hc
      have hidx : p + (ip - p - 1) = ip - 1 := by omega
      rwa [hidx]
    exact gapScanM_bounds_aux s ip (ip - p - 1) p hlp hlen hfb
  · rw [if_neg hw]
    show p ≤ ip ∧ ip ≤ ip ∧ (ip < ip → isWsSpace (s.doc.getD ip 0) = true)
    exact ⟨Nat.le_of_lt hp, Nat.le_refl ip, fun hc => absurd hc (by omega)⟩

/-! ## First-difference facts -/

/-- `findSome?` is determined pointwise on the searched list. -/
private theorem findSome_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.findSome?_cons, List.findSome?_cons, h a (by simp)]
      cases g a with
      | none => exact ih (fun x hx => h x (by simp [hx]))
      | some b => rfl

/-- `firstDiff` over the first `n` bytes is `firstDiff` over the whole
document. -/
theorem firstDiff_take (doc : List Nat) (n : Nat) (lit : List Nat) :
    firstDiff (doc.take n) n 0 lit = firstDiff doc n 0 lit := by
  unfold firstDiff
  simp only [Nat.zero_add]
  congr 1
  apply findSome_congr
  intro j _
  by_cases hj : j < n
  · have hgd : (doc.take n).getD j 0 = doc.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take, if_pos hj]
    have hlt : ¬ n ≤ j := by omega
    by_cases hbyte : doc.getD j 0 = lit.getD j 0
    · have hbyte' : (doc.take n).getD j 0 = lit.getD j 0 := by rw [hgd, hbyte]
      have hc : ¬ (n ≤ j ∨ doc.getD j 0 ≠ lit.getD j 0) := by
        intro h; rcases h with h1 | h2
        · omega
        · exact h2 hbyte
      have hc' : ¬ (n ≤ j ∨ (doc.take n).getD j 0 ≠ lit.getD j 0) := by
        intro h; rcases h with h1 | h2
        · omega
        · exact h2 hbyte'
      rw [if_neg hc, if_neg hc']
    · have hbyte' : (doc.take n).getD j 0 ≠ lit.getD j 0 := by rw [hgd]; exact hbyte
      rw [if_pos (Or.inr hbyte), if_pos (Or.inr hbyte')]
  · have hge : n ≤ j := Nat.le_of_not_gt hj
    rw [if_pos (Or.inl hge), if_pos (Or.inl hge)]

/-- A failed reference prefix test means `firstDiff` finds a keyword position
rather than its end fallback. -/
theorem firstDiff_lt_of_not_prefix {s : PhaseState} {c n : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hn : 1 ≤ n) (hle : n ≤ literalLenOf c)
    (hb : s.doc.getD 0 0 = c) (hlen : n ≤ s.doc.length)
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hpre : HasPrefixB (docBytes s n) 0 (literalBytes c) = false) :
    firstDiff s.doc n 0 (literalOf c) < (literalOf c).length := by
  have hne : (List.range (literalOf c).length).findSome?
      (fun j => if j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0 then some j else none)
      ≠ none := by
    intro hnone
    have hall := List.findSome?_eq_none_iff.mp hnone
    have hpre' : HasPrefixB (docBytes s n) 0 (bytesOf (literalOf c)) = true := by
      rw [hasPrefix_lit_iff]
      intro j hj
      simp only [Nat.zero_add]
      have hpred := hall j (List.mem_range.mpr hj)
      have hjn : j < n := by
        by_cases hge : j ≥ n
        · rw [if_pos (Or.inl hge)] at hpred; cases hpred
        · omega
      have heq : s.doc.getD j 0 = (literalOf c).getD j 0 := by
        by_cases hd : s.doc.getD j 0 = (literalOf c).getD j 0
        · exact hd
        · rw [if_pos (Or.inr hd)] at hpred; cases hpred
      have hdlt : (literalOf c).getD j 0 < 256 := literalOf_getD_lt hj
      exact (docBytes_getElem? hjn hlen hdlt (fun k hk => hbytes k hk)).mpr heq
    rw [literalBytes_eq] at hpre
    rw [hpre'] at hpre
    cases hpre
  cases hm : (List.range (literalOf c).length).findSome?
      (fun j => if j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0 then some j else none) with
  | none => exact absurd hm hne
  | some k =>
      obtain ⟨l₁, a, l₂, hsplit, hfa, _hbefore⟩ := List.findSome?_eq_some_iff.mp hm
      have hamem : a ∈ List.range (literalOf c).length := by
        rw [hsplit]; simp
      have halt : a < (literalOf c).length := List.mem_range.mp hamem
      have hak : a = k := by
        by_cases hcnd : a ≥ n ∨ s.doc.getD a 0 ≠ (literalOf c).getD a 0
        · rw [if_pos hcnd] at hfa
          exact Option.some.inj hfa
        · rw [if_neg hcnd] at hfa
          cases hfa
      rw [firstDiff]
      simp only [Nat.zero_add]
      rw [hm]
      simp only [Option.getD_some]
      rw [← hak]
      exact halt


/-! ## The rejection offset -/

/-- A range splits at a member into the prefix, the member, and the suffix. -/
theorem range_split {k n : Nat} (hk : k < n) :
    List.range n =
      List.range k ++ k :: List.map (fun x => k + 1 + x) (List.range (n - k - 1)) := by
  have h : n = k + 1 + (n - k - 1) := by omega
  have h1 : List.range n = List.range (k + 1 + (n - k - 1)) := congrArg List.range h
  rw [h1, List.range_add, List.range_add, List.range_succ]
  simp [List.append_assoc, List.map_map, Function.comp_def]

/-- The first firing index of a scan over a range: below the range's end, its
own index, and nothing before it fires. -/
private theorem findSome_range_some_lt {ln : Nat} {f : Nat → Option Nat}
    (hf : ∀ j, f j = some j ∨ f j = none) :
    ∀ {k : Nat}, (List.range ln).findSome? f = some k →
      k < ln ∧ f k = some k ∧ ∀ j, j < k → f j = none := by
  induction ln with
  | zero => intro k h; simp at h
  | succ m ih =>
      intro k h
      rw [List.range_succ, List.findSome?_append] at h
      cases hm : (List.range m).findSome? f with
      | some a =>
          rw [hm] at h
          rw [Option.some_or] at h
          have hak : a = k := Option.some.inj h
          rw [← hak]
          obtain ⟨ha, hfa, hbefore⟩ := ih hm
          exact ⟨Nat.lt_succ_of_lt ha, hfa, hbefore⟩
      | none =>
          rw [hm] at h
          rw [Option.none_or] at h
          rw [List.findSome?_cons, List.findSome?_nil] at h
          cases hfm : f m with
          | none => rw [hfm] at h; cases h
          | some b =>
              rw [hfm] at h
              have hbm : b = m := by
                rcases hf m with h' | h'
                · rw [hfm] at h'
                  exact Option.some.inj h'
                · rw [hfm] at h'
                  cases h'
              have hbk : b = k := Option.some.inj h
              have hk : k = m := by rw [← hbk, hbm]
              rw [hk] at h ⊢
              have hnone := List.findSome?_eq_none_iff.mp hm
              exact ⟨Nat.lt_succ_self m, by rw [hfm]; exact h,
                fun j hj => hnone j (List.mem_range.mpr hj)⟩

/-- The model's written offset on a reject equals `firstDiff` at the same
document. -/
theorem neLitRef_off_eq_firstDiff {s : PhaseState} {c n ee : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hn : 1 ≤ n) (hle : n ≤ literalLenOf c)
    (hb : s.doc.getD 0 0 = c) (hlen : n ≤ s.doc.length)
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hee : ee = (gapEndM s 0 n n).val)
    (hrej : (neLitRef (LitInput.mk false (s.doc.take ee) ee
      (literalWord c) (literalLenOf c))).1 = false) :
    (neLitRef (LitInput.mk false (s.doc.take ee) ee
      (literalWord c) (literalLenOf c))).2.getD 0 =
        firstDiff s.doc n 0 (literalOf c) := by
  have hbnds : 0 ≤ ee ∧ ee ≤ n ∧
      (ee < n → isWsSpace (s.doc.getD ee 0) = true) := by
    have h := gapEndM_bounds s 0 n (by omega)
    rw [show n - 0 = n from rfl, ← hee] at h
    simpa using h
  obtain ⟨hb1, hb2, hb3⟩ := hbnds
  have hlen_eq : (literalOf c).length = literalLenOf c := literalOf_length c
  have hagree : ∀ j, j < ee → j < (literalOf c).length →
      (if j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j
        then some j else none) =
      (if j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0
        then some j else none) := by
    intro j hjlt hjlen
    have hqget : (s.doc.take ee).getD j 0 = s.doc.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take, if_pos hjlt]
    have hlget : litByte (literalWord c) j = (literalOf c).getD j 0 :=
      litByte_literalOf (c := c) (j := j) (by rw [literalOf_length]; omega)
    have hiff : (j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j) ↔
        (j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0) := by
      constructor
      · rintro (h | h)
        · left; omega
        · right
          rw [hqget, hlget] at h
          exact h
      · rintro (h | h)
        · exact absurd h (by omega)
        · right
          rw [hqget, hlget]
          exact h
    by_cases hP : (j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j)
    · rw [if_pos hP, if_pos (hiff.mp hP)]
    · rw [if_neg hP, if_neg (fun hQ => hP (hiff.mpr hQ))]
  cases hm : (List.range (literalLenOf c)).findSome?
      (fun j => if j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j
        then some j else none) with
  | none =>
      -- The model rejects with its end fallback; the reference takes the same
      -- fallback.
      have hee_n : ee = n := by
        by_cases hlt : ee < n
        · exfalso
          have hee_lt : ee < literalLenOf c := by omega
          have hfire : (if ee ≥ ee ∨
              (s.doc.take ee).getD ee 0 ≠ litByte (literalWord c) ee
              then some ee else none) = some ee := by
            rw [if_pos (Or.inl (by omega))]
          have hnone := List.findSome?_eq_none_iff.mp hm ee
            (List.mem_range.mpr hee_lt)
          rw [hfire] at hnone
          cases hnone
        · omega
      have hn_ln : n = literalLenOf c := by
        by_cases hlt : n < literalLenOf c
        · exfalso
          have hfire : (if n ≥ ee ∨
              (s.doc.take ee).getD n 0 ≠ litByte (literalWord c) n
              then some n else none) = some n := by
            rw [hee_n]
            rw [if_pos (Or.inl (by omega))]
          have hnone := List.findSome?_eq_none_iff.mp hm n (List.mem_range.mpr hlt)
          rw [hfire] at hnone
          cases hnone
        · omega
      have hne : ee ≠ literalLenOf c := by
        intro heq
        have hflag : (neLitRef (LitInput.mk false (s.doc.take ee) ee
            (literalWord c) (literalLenOf c))).1 = true := by
          unfold neLitRef
          rw [hm, if_pos heq]
        rw [hflag] at hrej
        cases hrej
      have hoff : (neLitRef (LitInput.mk false (s.doc.take ee) ee
          (literalWord c) (literalLenOf c))).2.getD 0 = literalLenOf c := by
        unfold neLitRef
        rw [hm, if_neg hne]
        rfl
      have hmR : (List.range (literalLenOf c)).findSome?
          (fun j => if j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0
            then some j else none) = none := by
        apply List.findSome?_eq_none_iff.mpr
        intro j hj
        have hjlen : j < (literalOf c).length := by
          rw [literalOf_length]
          exact List.mem_range.mp hj
        have hje : j < ee := by
          rw [hee_n]
          omega
        rw [← hagree j hje hjlen]
        exact List.findSome?_eq_none_iff.mp hm j (List.mem_range.mpr (by
          rw [← hlen_eq]; exact hjlen))
      have hfd : firstDiff s.doc n 0 (literalOf c) = literalLenOf c := by
        rw [firstDiff]
        simp only [Nat.zero_add]
        rw [hlen_eq, hmR]
        rfl
      rw [hfd, hoff]
  | some k =>
      have hoff : (neLitRef (LitInput.mk false (s.doc.take ee) ee
          (literalWord c) (literalLenOf c))).2.getD 0 = k := by
        unfold neLitRef
        rw [hm]
        rfl
      have hfshape : ∀ j, (if j ≥ ee ∨
          (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j
            then some j else none) = some j ∨
          (if j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j
            then some j else none) = none := by
        intro j
        by_cases hcnd : (j ≥ ee ∨ (s.doc.take ee).getD j 0 ≠ litByte (literalWord c) j)
        · exact Or.inl (if_pos hcnd)
        · exact Or.inr (if_neg hcnd)
      obtain ⟨hklt, hfMk, hfMnone⟩ := findSome_range_some_lt hfshape hm
      have hk_le_ee : k ≤ ee := by
        by_cases hle' : k ≤ ee
        · exact hle'
        · exfalso
          have hee_lt : ee < k := by omega
          have hfire : (if ee ≥ ee ∨
              (s.doc.take ee).getD ee 0 ≠ litByte (literalWord c) ee
              then some ee else none) = some ee := by
            rw [if_pos (Or.inl (by omega))]
          have hnone := hfMnone ee hee_lt
          rw [hfire] at hnone
          cases hnone
      have hRk : (if k ≥ n ∨ s.doc.getD k 0 ≠ (literalOf c).getD k 0
          then some k else none) = some k := by
        by_cases hklt_ee : k < ee
        · rw [← hagree k hklt_ee (by rw [hlen_eq]; exact hklt)]
          exact hfMk
        · have hke : k = ee := by omega
          rw [hke]
          by_cases hltn : ee < n
          · have hws : isWsSpace (s.doc.getD ee 0) = true := hb3 hltn
            have hnonws : isWsSpace ((literalOf c).getD ee 0) = false :=
              literalByte_not_ws (c := c) (j := ee) (by rw [hlen_eq]; omega)
            have hneq : s.doc.getD ee 0 ≠ (literalOf c).getD ee 0 := by
              intro heq
              rw [heq] at hws
              rw [hws] at hnonws
              cases hnonws
            rw [if_pos (Or.inr hneq)]
          · rw [if_pos (Or.inl (by omega))]
      have hmR : (List.range (literalLenOf c)).findSome?
          (fun j => if j ≥ n ∨ s.doc.getD j 0 ≠ (literalOf c).getD j 0
            then some j else none) = some k := by
        apply List.findSome?_eq_some_iff.mpr
        refine ⟨List.range k, k,
          List.map (fun x => k + 1 + x) (List.range (literalLenOf c - k - 1)),
          ?_, hRk, ?_⟩
        · exact range_split hklt
        · intro x hx
          have hxlt : x < k := List.mem_range.mp hx
          rw [← hagree x (by omega) (by rw [hlen_eq]; omega)]
          exact hfMnone x hxlt
      have hfd : firstDiff s.doc n 0 (literalOf c) = k := by
        rw [firstDiff]
        simp only [Nat.zero_add]
        rw [hlen_eq, hmR]
        rfl
      rw [hfd, hoff]

#print axioms gapScanM_bounds_aux
#print axioms gapEndM_bounds
#print axioms firstDiff_take
#print axioms firstDiff_lt_of_not_prefix
#print axioms neLitRef_off_eq_firstDiff
#print axioms range_split

end Zjson.ParserProof.Reference
