/-
# Scalar leaf support: the model's scalar end against the reference's scalar arms

The scalar branch of the value dispatch delegates to `scalarFull`, which is the
scalar contract run under `scalarPreB`. The reference dispatches at the same
byte to `parseNumber` or `parseLiteral`. This module carries the facts that
identify the model's scalar end with the reference's number-run end and that
read the literal prefix test, together with the scalar end's relation to the
stage-1 run end.
-/
import Zjson.ParserProof.ReferenceFull.SimRef
import Zjson.ParserProof.ReferenceFull.ScalarBridge
import Zjson.ParserProof.ReferenceFull.DiagLemmas
import Zjson.ParserProof.Reference.Gap
import Zjson.ParserProof.Reference.Literal

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Reference
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The scalar run end -/

/-- A scalar byte is not whitespace. -/
private theorem docScalar_alignByte_space_false {bs : List UInt8} {j : Nat}
    (h : docScalar bs j = true) : IsSpaceB (alignByte bs j) = false := by
  cases hv : IsSpaceB (alignByte bs j) with
  | false => rfl
  | true =>
      rw [docScalar_eq_false_of_space hv] at h
      exact absurd h (by simp)

private theorem findSome_range_eq_some_of_before_none {f : Nat → Option Nat} {n k v : Nat}
    (hk : k < n)
    (hbefore : ∀ t, t < k → f t = none)
    (hkf : f k = some v) :
    (List.range n).findSome? f = some v := by
  have hsplit := range_split hk
  have hnone : (List.range k).findSome? f = none :=
    List.findSome?_eq_none_iff.mpr (fun x hx => hbefore x (List.mem_range.mp hx))
  rw [hsplit, List.findSome?_append, hnone, Option.none_or, List.findSome?_cons, hkf]

private theorem scalarEnd_eq_of_scan {s : PhaseState} {p ip r : Nat}
    (hpr : p ≤ r) (hr_lt : r < ip)
    (hws : isWsSpace (s.doc.getD r 0) = true)
    (hbef : ∀ j, p ≤ j → j < r → isWsSpace (s.doc.getD j 0) = false)
    (hlip : isWsSpace (s.doc.getD (ip - 1) 0) = true) :
    scalarEnd s p ip = r := by
  unfold scalarEnd
  have h1 : ¬ (ip > p ∧ isWsSpace (s.doc.getD (ip - 1) 0) = false) := by
    rintro ⟨-, hf⟩
    rw [hf] at hlip
    exact absurd hlip (by simp)
  rw [if_neg h1, if_pos (by omega)]
  have hfind : (List.range (ip - p)).findSome?
      (fun j => if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none)
      = some r := by
    refine findSome_range_eq_some_of_before_none (f := fun j =>
      if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none)
      (n := ip - p) (k := r - p) (v := r) (by omega) ?_ ?_
    · intro t ht
      have htp : p + t < r := by omega
      have hfalse : isWsSpace (s.doc.getD (p + t) 0) = false := hbef (p + t) (by omega) htp
      rw [hfalse]
      rfl
    · have hsum : p + (r - p) = r := by omega
      rw [hsum, hws]
      rfl
  rw [hfind]
  rfl

theorem scalarEnd_eq_scalarRunEnd {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hip : ip = skipFrom (docView s.doc n) (scalarRunEnd (docU8 s.doc n) p)) :
    scalarEnd s p ip = scalarRunEnd (docU8 s.doc n) p := by
  have hlenBS : (docU8 s.doc n).length = n := by
    rw [docU8_length, Nat.min_eq_left hn]
  have hple : p ≤ (docU8 s.doc n).length := by rw [hlenBS]; omega
  have hpr : p ≤ scalarRunEnd (docU8 s.doc n) p := scalarRunEnd_ge (docU8 s.doc n) p
  have hrle : scalarRunEnd (docU8 s.doc n) p ≤ n := by
    have h := scalarRunEnd_le (docU8 s.doc n) hple
    rw [hlenBS] at h
    exact h
  have hrgt : p < scalarRunEnd (docU8 s.doc n) p := by
    by_cases hlt : p < scalarRunEnd (docU8 s.doc n) p
    · exact hlt
    · exfalso
      have hge : scalarRunEnd (docU8 s.doc n) p ≤ p := by omega
      have heq : scalarRunEnd (docU8 s.doc n) p = p := by omega
      rcases scalarRunEnd_stop (docU8 s.doc n) hple with h | h
      · rw [hlenBS] at h
        omega
      · rw [heq, hsc] at h
        exact absurd h (by simp)
  have hskipL : ip = skipFromL (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) := by
    rw [hip]
    have hdv : docView s.doc n = ByteString.literal (docU8 s.doc n) := rfl
    rw [hdv]
    exact skipFrom_literal_eq (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p)
  have hri : scalarRunEnd (docU8 s.doc n) p ≤ ip := by
    rw [hskipL]
    exact skipFromL_ge (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p)
  by_cases hlt : scalarRunEnd (docU8 s.doc n) p < ip
  · have hip_le_n : ip ≤ n := by
      have h1 : skipFromL (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) ≤ n := by
        have h := skipFromL_le (bs := docU8 s.doc n)
          (i := scalarRunEnd (docU8 s.doc n) p) (by rw [hlenBS]; exact hrle)
        rw [hlenBS] at h
        exact h
      rwa [hskipL]
    have hRn : scalarRunEnd (docU8 s.doc n) p < n := by omega
    have hprevn : ip - 1 < n := by omega
    have hspR : IsSpaceB ((docU8 s.doc n).getD (scalarRunEnd (docU8 s.doc n) p) 0) = true :=
      skipFromL_spaces (bs := docU8 s.doc n) (i := scalarRunEnd (docU8 s.doc n) p)
        (k := scalarRunEnd (docU8 s.doc n) p) (by omega) (by rw [← hskipL]; omega)
    have hsp_prev : IsSpaceB ((docU8 s.doc n).getD (ip - 1) 0) = true :=
      skipFromL_spaces (bs := docU8 s.doc n) (i := scalarRunEnd (docU8 s.doc n) p)
        (k := ip - 1) (by omega) (by rw [← hskipL]; omega)
    have hwsR : isWsSpace (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0) = true := by
      rw [isWsSpace_eq_isSpaceB (c := s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0)
        (hbytes (scalarRunEnd (docU8 s.doc n) p) hRn)]
      rw [← docU8_getD_eq (doc := s.doc) (n := n) hRn]
      exact hspR
    have hws_prev : isWsSpace (s.doc.getD (ip - 1) 0) = true := by
      rw [isWsSpace_eq_isSpaceB (c := s.doc.getD (ip - 1) 0) (hbytes (ip - 1) hprevn)]
      rw [← docU8_getD_eq (doc := s.doc) (n := n) hprevn]
      exact hsp_prev
    have hbef : ∀ j, p ≤ j → j < scalarRunEnd (docU8 s.doc n) p →
        isWsSpace (s.doc.getD j 0) = false := by
      intro j hpj hjR
      have hjn : j < n := by omega
      have hscj : docScalar (docU8 s.doc n) j = true :=
        scalarRunEnd_scalar_before (docU8 s.doc n) hple hpj hjR
      have hspj : IsSpaceB (alignByte (docU8 s.doc n) j) = false :=
        docScalar_alignByte_space_false hscj
      have hgd : (docU8 s.doc n).getD j 0 = UInt8.ofNat (s.doc.getD j 0) :=
        docU8_getD_eq hjn
      have hal : alignByte (docU8 s.doc n) j = (docU8 s.doc n).getD j 0 :=
        alignByte_of_lt (by rw [hlenBS]; omega)
      have h1 : IsSpaceB ((docU8 s.doc n).getD j 0) = false := by
        rw [← hal]
        exact hspj
      rw [isWsSpace_eq_isSpaceB (c := s.doc.getD j 0) (hbytes j hjn), ← hgd]
      exact h1
    exact scalarEnd_eq_of_scan (s := s) (p := p) (ip := ip)
      (r := scalarRunEnd (docU8 s.doc n) p) hpr hlt hwsR hbef hws_prev
  · have heq : scalarRunEnd (docU8 s.doc n) p = ip := by omega
    have hR1n : scalarRunEnd (docU8 s.doc n) p - 1 < n := by omega
    have hscprev : docScalar (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p - 1) = true :=
      scalarRunEnd_scalar_before (docU8 s.doc n) hple (by omega) (by omega)
    have hsprev : IsSpaceB (alignByte (docU8 s.doc n)
        (scalarRunEnd (docU8 s.doc n) p - 1)) = false :=
      docScalar_alignByte_space_false hscprev
    have hwsf : isWsSpace (s.doc.getD (scalarRunEnd (docU8 s.doc n) p - 1) 0) = false := by
      have hgd : (docU8 s.doc n).getD (scalarRunEnd (docU8 s.doc n) p - 1) 0 =
          UInt8.ofNat (s.doc.getD (scalarRunEnd (docU8 s.doc n) p - 1) 0) :=
        docU8_getD_eq hR1n
      have hal : alignByte (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p - 1) =
          (docU8 s.doc n).getD (scalarRunEnd (docU8 s.doc n) p - 1) 0 :=
        alignByte_of_lt (by rw [hlenBS]; omega)
      have h1 : IsSpaceB ((docU8 s.doc n).getD (scalarRunEnd (docU8 s.doc n) p - 1) 0) = false := by
        rw [← hal]
        exact hsprev
      rw [isWsSpace_eq_isSpaceB (c := s.doc.getD (scalarRunEnd (docU8 s.doc n) p - 1) 0)
        (hbytes (scalarRunEnd (docU8 s.doc n) p - 1) hR1n), ← hgd]
      exact h1
    have hwsf' : isWsSpace (s.doc.getD (ip - 1) 0) = false := by
      have hidx : ip - 1 = scalarRunEnd (docU8 s.doc n) p - 1 := by omega
      rw [hidx]
      exact hwsf
    unfold scalarEnd
    rw [if_pos ⟨by omega, hwsf'⟩]
    exact heq.symm

/-! ## The gap end scan -/

private theorem gapEndM_zero (s : PhaseState) (p ip : Nat) :
    gapEndM s p ip 0 = M.pure p := rfl

private theorem gapEndM_succ (s : PhaseState) (p ip f : Nat) :
    gapEndM s p ip (f + 1) =
      (if ip ≤ p then M.pure p
       else M.bind (peek s (ip - 1)) (fun last =>
         if isWsSpace last = true then gapScanM s p ip f else M.pure ip)) := rfl

private theorem gapScanM_zero (s : PhaseState) (e ip : Nat) :
    gapScanM s e ip 0 = M.pure e := rfl

private theorem gapScanM_succ (s : PhaseState) (e ip f : Nat) :
    gapScanM s e ip (f + 1) =
      (if e < ip then
        M.bind (peek s e) (fun b =>
          if isWsSpace b = true then M.pure e else gapScanM s (e + 1) ip f)
       else M.pure e) := rfl

private theorem gapScanM_eq_first {s : PhaseState} {ip : Nat} (t0 d : Nat)
    (hjip : t0 + d < ip)
    (hws : isWsSpace (s.doc.getD (t0 + d) 0) = true)
    (hbefore : ∀ t, t0 ≤ t → t < t0 + d → isWsSpace (s.doc.getD t 0) = false) :
    (gapScanM s t0 ip (ip - t0 - 1)).val = t0 + d := by
  induction d generalizing t0 with
  | zero =>
      cases hf : ip - t0 - 1 with
      | zero =>
          rw [gapScanM_zero]
          rfl
      | succ f =>
          rw [gapScanM_succ]
          rw [if_pos (by omega : t0 < ip)]
          rw [M_bind_val]
          have hws0 : isWsSpace (s.doc.getD t0 0) = true := by simpa using hws
          show (if isWsSpace (s.doc.getD t0 0) = true then M.pure t0
              else gapScanM s (t0 + 1) ip f).val = t0 + 0
          rw [hws0]
          simp [M_pure_val]
  | succ d ih =>
      have hlt : t0 < t0 + (d + 1) := by omega
      have hw0 : isWsSpace (s.doc.getD t0 0) = false :=
        hbefore t0 (Nat.le_refl _) hlt
      have hfuel : ip - t0 - 1 = (ip - (t0 + 1) - 1) + 1 := by omega
      rw [hfuel, gapScanM_succ]
      rw [if_pos (by omega : t0 < ip)]
      rw [M_bind_val]
      show (if isWsSpace (s.doc.getD t0 0) = true then M.pure t0
          else gapScanM s (t0 + 1) ip (ip - (t0 + 1) - 1)).val = t0 + (d + 1)
      rw [hw0]
      simp only [Bool.false_eq_true, ite_false]
      have hws' : isWsSpace (s.doc.getD ((t0 + 1) + d) 0) = true := by
        rw [show (t0 + 1) + d = t0 + (d + 1) by omega]
        exact hws
      rw [ih (t0 + 1) (by omega) hws'
        (fun t ht1 ht2 => hbefore t (by omega) (by omega))]
      omega

theorem gapEndM_eq_scalarEnd (s : PhaseState) {p ip : Nat} (hp : p < ip) :
    (gapEndM s p ip (ip - p)).val = scalarEnd s p ip := by
  have hfuel : ip - p = (ip - p - 1) + 1 := by omega
  rw [hfuel, gapEndM_succ]
  rw [if_neg (by omega : ¬ ip ≤ p)]
  rw [M_bind_val]
  show (if isWsSpace (s.doc.getD (ip - 1) 0) = true
      then gapScanM s p ip (ip - p - 1) else M.pure ip).val = scalarEnd s p ip
  cases hlast : isWsSpace (s.doc.getD (ip - 1) 0)
  · show (M.pure ip).val = scalarEnd s p ip
    rw [M_pure_val]
    unfold scalarEnd
    have hconj : ip > p ∧ isWsSpace (s.doc.getD (ip - 1) 0) = false := ⟨hp, hlast⟩
    rw [if_pos hconj]
  · show (gapScanM s p ip (ip - p - 1)).val = scalarEnd s p ip
    let P : Nat → Bool := fun j => isWsSpace (s.doc.getD (p + j) 0)
    have hmemlast : ip - 1 - p < ip - p := by omega
    have hPlast : P (ip - 1 - p) = true := by
      show isWsSpace (s.doc.getD (p + (ip - 1 - p)) 0) = true
      rw [show p + (ip - 1 - p) = ip - 1 by omega]
      exact hlast
    have hhead_ne : ((List.range (ip - p)).filter P).headD (ip - p) ≠ ip - p := by
      intro h
      have := headD_filter_range_length_spec (P := P) (n := ip - p) h
        (ip - 1 - p) hmemlast
      rw [hPlast] at this
      exact absurd this (by simp)
    have hhead_lt : ((List.range (ip - p)).filter P).headD (ip - p) < ip - p := by
      have := headD_filter_range_le (P := P) (n := ip - p)
      omega
    obtain ⟨hPj, hnone⟩ := headD_filter_range_spec (P := P) (n := ip - p) rfl hhead_lt
    let j0 : Nat := ((List.range (ip - p)).filter P).headD (ip - p)
    have hj0lt : j0 < ip - p := hhead_lt
    have hPj0 : P j0 = true := hPj
    have hnone0 : ∀ q, q < j0 → P q = false := hnone
    have hwsr : isWsSpace (s.doc.getD (p + j0) 0) = true := hPj0
    have hbef : ∀ j, p ≤ j → j < p + j0 → isWsSpace (s.doc.getD j 0) = false := by
      intro j hpj hjr
      have hq : j - p < j0 := by omega
      have h := hnone0 (j - p) hq
      change isWsSpace (s.doc.getD (p + (j - p)) 0) = false at h
      rw [show p + (j - p) = j by omega] at h
      exact h
    have hpr : p ≤ p + j0 := by omega
    have hrlt : p + j0 < ip := by omega
    have hscEnd : scalarEnd s p ip = p + j0 :=
      scalarEnd_eq_of_scan hpr hrlt hwsr hbef hlast
    have hscan : (gapScanM s p ip (ip - p - 1)).val = p + j0 :=
      gapScanM_eq_first (s := s) (ip := ip) p j0 (by omega) hwsr hbef
    rw [hscan, hscEnd]

private theorem gapCheckM_zero (s : PhaseState) (ee ip : Nat) :
    gapCheckM s ee ip 0 = M.pure none := rfl

private theorem gapCheckM_succ (s : PhaseState) (ee ip f : Nat) :
    gapCheckM s ee ip (f + 1) =
      (if ee < ip then
        M.bind (peek s ee) (fun b =>
          if isWsSpace b = true then gapCheckM s (ee + 1) ip f else M.pure (some ee))
       else M.pure none) := rfl

theorem gapCheckM_none_of_spaces {s : PhaseState} {ee ip : Nat}
    (hspace : ∀ j, ee ≤ j → j < ip → isWsSpace (s.doc.getD j 0) = true) :
    (gapCheckM s ee ip (ip - ee)).val = none := by
  have aux : ∀ fuel ee, ip - ee ≤ fuel →
      (∀ j, ee ≤ j → j < ip → isWsSpace (s.doc.getD j 0) = true) →
      (gapCheckM s ee ip fuel).val = none := by
    intro fuel
    induction fuel with
    | zero =>
        intro ee hle hsp
        rw [gapCheckM_zero]
        rfl
    | succ f ih =>
        intro ee hle hsp
        rw [gapCheckM_succ]
        by_cases hlt : ee < ip
        · rw [if_pos hlt]
          rw [M_bind_val]
          show (if isWsSpace (s.doc.getD ee 0) = true then gapCheckM s (ee + 1) ip f
              else M.pure (some ee)).val = none
          rw [if_pos (hsp ee (Nat.le_refl _) hlt)]
          exact ih (ee + 1) (by omega) (fun j hj1 hj2 => hsp j (by omega) hj2)
        · rw [if_neg hlt]
          rfl
  exact aux (ip - ee) ee (Nat.le_refl _) hspace

theorem gapCheckM_none_of_skipFrom {s : PhaseState} {n ee ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (heen : ee ≤ n)
    (hip : ip = skipFrom (docView s.doc n) ee) :
    (gapCheckM s ee ip (ip - ee)).val = none := by
  have hskip : ip = skipFromL (docU8 s.doc n) ee := by
    rw [hip]
    have hdv : docView s.doc n = ByteString.literal (docU8 s.doc n) := rfl
    rw [hdv]
    exact skipFrom_literal_eq (docU8 s.doc n) ee
  have hbslen : ee ≤ (docU8 s.doc n).length := by
    rw [docU8_length, Nat.min_eq_left hn]
    exact heen
  have hipn : ip ≤ n := by
    rw [hskip]
    have := skipFromL_le (bs := docU8 s.doc n) hbslen
    rw [docU8_length, Nat.min_eq_left hn] at this
    exact this
  apply gapCheckM_none_of_spaces
  intro j hje hjip
  have hlt : j < skipFromL (docU8 s.doc n) ee := by rw [← hskip]; exact hjip
  have hsp := skipFromL_spaces (bs := docU8 s.doc n) hje hlt
  have hjn : j < n := by omega
  rw [isWsSpace_eq_isSpaceB (hbytes j hjn), ← docU8_getD_eq hjn]
  exact hsp

/-! ## Byte classes -/

/-- A true scalar decision puts the carry outside a string. -/
private theorem inStringAfter_eq_false_of_docScalar {bs : List UInt8} {j : Nat}
    (h : docScalar bs j = true) :
    inStringAfter (alignCarry bs j) (alignByte bs j) = false := by
  have h' : (isUnescapedQuote (alignCarry bs j) (alignByte bs j) ||
      IsDelimB (alignByte bs j) ||
      inStringAfter (alignCarry bs j) (alignByte bs j) ||
      IsSpaceB (alignByte bs j)) = false := by
    have := h
    unfold docScalar at this
    simpa [Bool.not_eq_true'] using this
  simp only [Bool.or_eq_false_iff] at h'
  exact h'.1.2

private theorem ofNat_ne {v k : Nat} (hv : v < 256) (hk : k < 256) (h : v ≠ k) :
    UInt8.ofNat v ≠ UInt8.ofNat k :=
  fun e => h ((Zjson.ParserProof.Reference.ofNat_eq_iff hv hk).mp e)

/-- A decimal digit is not a quote, delimiter or whitespace. -/
private theorem digit_classes {v : Nat} (hlo : 0x30 ≤ v) (hhi : v ≤ 0x39)
    (hv : v < 256) :
    IsQuoteB (UInt8.ofNat v) = false ∧ IsDelimB (UInt8.ofNat v) = false ∧
      IsSpaceB (UInt8.ofNat v) = false := by
  have hq : IsQuoteB (UInt8.ofNat v) = false := by
    unfold IsQuoteB
    rw [decide_eq_false_iff_not]
    intro he
    have := (Zjson.ParserProof.Reference.ofNat_eq_iff hv (by decide : 34 < 256)).mp he
    omega
  have hd : IsDelimB (UInt8.ofNat v) = false := by
    have e1 : UInt8.ofNat v ≠ (0x2C : UInt8) := ofNat_ne (k := 44) hv (by decide) (by omega)
    have e2 : UInt8.ofNat v ≠ (0x3A : UInt8) := ofNat_ne (k := 58) hv (by decide) (by omega)
    have e3 : UInt8.ofNat v ≠ (0x7B : UInt8) := ofNat_ne (k := 123) hv (by decide) (by omega)
    have e4 : UInt8.ofNat v ≠ (0x7D : UInt8) := ofNat_ne (k := 125) hv (by decide) (by omega)
    have e5 : UInt8.ofNat v ≠ (0x5B : UInt8) := ofNat_ne (k := 91) hv (by decide) (by omega)
    have e6 : UInt8.ofNat v ≠ (0x5D : UInt8) := ofNat_ne (k := 93) hv (by decide) (by omega)
    simp [IsDelimB, e1, e2, e3, e4, e5, e6]
  have hs : IsSpaceB (UInt8.ofNat v) = false := by
    have e1 : UInt8.ofNat v ≠ (0x20 : UInt8) := ofNat_ne (k := 32) hv (by decide) (by omega)
    have e2 : UInt8.ofNat v ≠ (0x09 : UInt8) := ofNat_ne (k := 9) hv (by decide) (by omega)
    have e3 : UInt8.ofNat v ≠ (0x0A : UInt8) := ofNat_ne (k := 10) hv (by decide) (by omega)
    have e4 : UInt8.ofNat v ≠ (0x0D : UInt8) := ofNat_ne (k := 13) hv (by decide) (by omega)
    simp [IsSpaceB, e1, e2, e3, e4]
  exact ⟨hq, hd, hs⟩

/-- A number constituent is not a quote, delimiter or whitespace. -/
private theorem numConstituentN_classes {v : Nat} (hv : v < 256)
    (h : numConstituentN v = true) :
    IsQuoteB (UInt8.ofNat v) = false ∧ IsDelimB (UInt8.ofNat v) = false ∧
      IsSpaceB (UInt8.ofNat v) = false := by
  have hc : ((((numDigit v = true ∨ v = 0x2E) ∨ v = 0x65) ∨ v = 0x45) ∨ v = 0x2B) ∨
      v = 0x2D := by
    have := h
    unfold numConstituentN at this
    simpa [Bool.or_eq_true, decide_eq_true_eq] using this
  rcases hc with ((((hdigit | rfl) | rfl) | rfl) | rfl) | rfl
  · have hd : 0x30 ≤ v ∧ v ≤ 0x39 := by
      have := hdigit
      unfold numDigit at this
      simpa using this
    exact digit_classes hd.1 hd.2 hv
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Every keyword byte is below `256`. -/
private theorem literalOf_getD_lt {c j : Nat}
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hj : j < (literalOf c).length) :
    (literalOf c).getD j 0 < 256 := by
  rcases hlit with rfl | rfl | rfl
  · have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, hk => omega
  · have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega

/-- A keyword byte is not a quote, delimiter or whitespace. -/
private theorem literalOf_classes {c j : Nat}
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hj : j < (literalOf c).length) :
    IsQuoteB (UInt8.ofNat ((literalOf c).getD j 0)) = false ∧
      IsDelimB (UInt8.ofNat ((literalOf c).getD j 0)) = false ∧
      IsSpaceB (UInt8.ofNat ((literalOf c).getD j 0)) = false := by
  rcases hlit with rfl | rfl | rfl
  · have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, hk => omega
  · have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega

/-- The carry stays outside a string across a scalar span. -/
private theorem alignCarry_inside_false_of_scalar {bs : List UInt8} {p k : Nat}
    (hpk : p < k) (hk : k ≤ bs.length)
    (hall : ∀ j, p ≤ j → j < k → docScalar bs j = true) :
    (alignCarry bs k).inside = false := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [alignCarry_succ bs (by omega)]
  show inStringAfter (alignCarry bs k') (alignByte bs k') = false
  exact inStringAfter_eq_false_of_docScalar (hall k' (by omega) (by omega))

/-- A scalar-start byte that is a stage-1 entry is a scalar byte. -/
private theorem scalarStart_docScalar {bs : List UInt8} {j c : Nat}
    (hal : alignByte bs j = UInt8.ofNat c) (hc : c < 256)
    (hstart : scalarStart c = true) (hentry : docEntry bs j = true) :
    docScalar bs j = true := by
  have hc' : c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E := by
    have := hstart
    unfold scalarStart at this
    simpa [decide_eq_true_eq] using this
  have hcls : IsQuoteB (UInt8.ofNat c) = false ∧ IsDelimB (UInt8.ofNat c) = false ∧
      IsSpaceB (UInt8.ofNat c) = false := by
    rcases hc' with rfl | ⟨hlo, hhi⟩ | rfl | rfl | rfl
    · decide
    · exact digit_classes hlo hhi hc
    · decide
    · decide
    · decide
  obtain ⟨hq, hd, _hs⟩ := hcls
  unfold docEntry isUnescapedQuote at hentry
  rw [hal, hq, hd] at hentry
  simp only [Bool.false_and, Bool.false_or] at hentry
  simp only [Bool.and_eq_true] at hentry
  exact hentry.1

/-! ## The number run's endpoints -/

private theorem numRun_constituent (b : Bytes) :
    ∀ j, j < (numRun b).length → NumConstituent ((numRun b)[j]?.getD 0) = true := by
  refine ByteString.induction_on (C := fun b => ∀ j, j < (numRun b).length →
      NumConstituent ((numRun b)[j]?.getD 0) = true) b ?_ ?_
  · intro j hj
    rw [numRun_empty, ByteString.length_empty] at hj
    omega
  · intro a rest ih j hj
    by_cases hc : NumConstituent a = true
    · rw [numRun_cons, if_pos hc] at hj ⊢
      cases j with
      | zero =>
          rw [ByteString.getElem?_cons_zero]
          simpa using hc
      | succ j =>
          rw [ByteString.length_cons] at hj
          rw [ByteString.getElem?_cons_succ]
          exact ih j (by omega)
    · rw [numRun_cons, if_neg hc, ByteString.length_empty] at hj
      omega

private theorem numRun_stops (b : Bytes)
    (h : (numRun b).length < b.length) :
    NumConstituent (b[(numRun b).length]?.getD 0) = false := by
  have hne : b.drop (numRun b).length ≠ (ByteString.empty : Bytes) := by
    intro he
    have hlen : (b.drop (numRun b).length).length = 0 := by rw [he]; rfl
    rw [ByteString.length_drop] at hlen
    omega
  rcases ByteString.eq_empty_or_cons (b.drop (numRun b).length) with he | ⟨c, rest, hc⟩
  · exact absurd he hne
  · have hstop := (numRun_spec b).2 c rest hc
    have hget : b[(numRun b).length]? = some c := by
      have h0 := congrArg (fun x : Bytes => x[0]?) hc
      rw [ByteString.getElem?_cons_zero, ByteString.getElem?_drop] at h0
      simpa using h0
    rw [hget]
    simpa using hstop

private theorem numRun_getElem? {b : Bytes} {j : Nat} (hj : j < (numRun b).length) :
    (numRun b)[j]? = b[j]? := by
  have h := (numRun_spec b).1
  rw [← h, ByteString.getElem?_take, if_pos hj]

private theorem numRunFrom_constituent {bs : Bytes} {p j : Nat}
    (hj : j < (numRunFrom bs p).length) :
    NumConstituent ((bs.drop p)[j]?.getD 0) = true := by
  rw [numRunFrom_eq] at hj
  have h := numRun_constituent (bs.drop p) j hj
  rw [numRun_getElem? hj] at h
  exact h

private theorem numRunFrom_stops {bs : Bytes} {p : Nat}
    (h : (numRunFrom bs p).length < (bs.drop p).length) :
    NumConstituent ((bs.drop p)[(numRunFrom bs p).length]?.getD 0) = false := by
  rw [numRunFrom_eq] at h ⊢
  exact numRun_stops (bs.drop p) h

private theorem docView_length (doc : List Nat) (n : Nat) (hn : n ≤ doc.length) :
    (docView doc n).length = n := by
  show (bytesOf (doc.take n)).length = n
  rw [Zjson.ParserProof.Reference.bytesOf_length, List.length_take, Nat.min_eq_left hn]

private theorem docView_getD {doc : List Nat} {n j : Nat} (hn : n ≤ doc.length) (hj : j < n) :
    (docView doc n)[j]? = some (UInt8.ofNat (doc.getD j 0)) := by
  have h := bytesOf_getElem?_getD (q := doc.take n) (j := j) (by
    rw [List.length_take, Nat.min_eq_left hn]
    exact hj)
  rw [getD_take j hj] at h
  exact h

private theorem numRunStop_constituent_at {s : PhaseState} {n p j : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hj : p ≤ j) (hjn : j < n) (hjstop : j < numRunStop s.doc n p) :
    numConstituentN (s.doc.getD j 0) = true := by
  have hlen : j - p < (numRunFrom (docView s.doc n) p).length := by
    unfold numRunStop at hjstop
    omega
  have hraw := numRunFrom_constituent (bs := docView s.doc n) (p := p) hlen
  have hview : (docView s.doc n)[j]? = some (UInt8.ofNat (s.doc.getD j 0)) :=
    docView_getD hn hjn
  have hdrop : ((docView s.doc n).drop p)[j - p]? = (docView s.doc n)[j]? := by
    rw [ByteString.getElem?_drop, show p + (j - p) = j by omega]
  rw [hdrop, hview] at hraw
  simp only [Option.getD_some] at hraw
  rw [numConstituentN_eq (hbytes j hjn)]
  exact hraw

private theorem numRunStop_stop {s : PhaseState} {n p : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (h : numRunStop s.doc n p < n) :
    numConstituentN (s.doc.getD (numRunStop s.doc n p) 0) = false := by
  have hviewlen : (docView s.doc n).length = n := docView_length s.doc n hn
  have hlen : (numRunFrom (docView s.doc n) p).length < ((docView s.doc n).drop p).length := by
    unfold numRunStop at h
    rw [ByteString.length_drop, hviewlen]
    omega
  have hraw := numRunFrom_stops (bs := docView s.doc n) (p := p) hlen
  have hdrop : ((docView s.doc n).drop p)[(numRunFrom (docView s.doc n) p).length]? =
      (docView s.doc n)[p + (numRunFrom (docView s.doc n) p).length]? := by
    rw [ByteString.getElem?_drop]
  rw [hdrop] at hraw
  have hidx : p + (numRunFrom (docView s.doc n) p).length = numRunStop s.doc n p := rfl
  rw [hidx] at hraw
  have hview : (docView s.doc n)[numRunStop s.doc n p]? =
      some (UInt8.ofNat (s.doc.getD (numRunStop s.doc n p) 0)) :=
    docView_getD hn h
  rw [hview] at hraw
  simp only [Option.getD_some] at hraw
  rw [numConstituentN_eq (hbytes _ h)]
  exact hraw

private theorem scalarRunEnd_gt {s : PhaseState} {n p : Nat}
    (hn : n ≤ s.doc.length) (hsc : docScalar (docU8 s.doc n) p = true) (hpn : p < n) :
    p < scalarRunEnd (docU8 s.doc n) p := by
  by_cases hlt : p < scalarRunEnd (docU8 s.doc n) p
  · exact hlt
  · exfalso
    have hle : scalarRunEnd (docU8 s.doc n) p ≤ p := by omega
    have hge : p ≤ scalarRunEnd (docU8 s.doc n) p := scalarRunEnd_ge (docU8 s.doc n) p
    have heq : scalarRunEnd (docU8 s.doc n) p = p := by omega
    have hp_le : p ≤ (docU8 s.doc n).length := by
      rw [docU8_length, Nat.min_eq_left hn]
      omega
    rcases scalarRunEnd_stop (docU8 s.doc n) hp_le with hstop | hstop
    · rw [docU8_length, Nat.min_eq_left hn] at hstop
      omega
    · rw [heq, hsc] at hstop
      exact absurd hstop (by simp)

/-! ## The number run against the scalar end -/

theorem numRunStop_le_scalarEnd {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hip : ip = skipFrom (docView s.doc n) (scalarRunEnd (docU8 s.doc n) p)) :
    numRunStop s.doc n p ≤ scalarEnd s p ip := by
  have hR := scalarEnd_eq_scalarRunEnd hbytes hn hsc hpn hip
  rw [hR]
  by_cases hle : numRunStop s.doc n p ≤ scalarRunEnd (docU8 s.doc n) p
  · exact hle
  · exfalso
    have hRlt : scalarRunEnd (docU8 s.doc n) p < numRunStop s.doc n p := by omega
    have hviewlen : (docView s.doc n).length = n := docView_length s.doc n hn
    have hstop_le : numRunStop s.doc n p ≤ n := by
      unfold numRunStop
      have := numRunFrom_length_le (docView s.doc n) p
      rw [hviewlen] at this
      omega
    have hRn : scalarRunEnd (docU8 s.doc n) p < n := by omega
    have hpR : p ≤ scalarRunEnd (docU8 s.doc n) p := scalarRunEnd_ge (docU8 s.doc n) p
    have hconst := numRunStop_constituent_at (s := s) (n := n) (p := p)
      (j := scalarRunEnd (docU8 s.doc n) p) hbytes hn hpR hRn hRlt
    have hp_le : p ≤ (docU8 s.doc n).length := by
      rw [docU8_length, Nat.min_eq_left hn]
      omega
    have hins := alignCarry_inside_false_of_scalar (bs := docU8 s.doc n) (p := p)
      (k := scalarRunEnd (docU8 s.doc n) p) (scalarRunEnd_gt hn hsc hpn)
      (by rw [docU8_length, Nat.min_eq_left hn]; omega)
      (fun j hj1 hj2 => scalarRunEnd_scalar_before (docU8 s.doc n) hp_le hj1 hj2)
    have hal : alignByte (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) =
        UInt8.ofNat (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0) := by
      rw [alignByte_of_lt (by rw [docU8_length, Nat.min_eq_left hn]; omega),
        docU8_getD_eq hRn]
    obtain ⟨hq, hd, hs⟩ := numConstituentN_classes (hbytes _ hRn) hconst
    have hscR := docScalar_of_byte hal hins hq hd hs
    rcases scalarRunEnd_stop (docU8 s.doc n) hp_le with hstop | hstop
    · rw [docU8_length, Nat.min_eq_left hn] at hstop
      omega
    · rw [hscR] at hstop
      exact absurd hstop (by simp)

theorem numRunStop_lt_scalarEnd_residue {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hip : ip = skipFrom (docView s.doc n) (scalarRunEnd (docU8 s.doc n) p))
    (hlt : numRunStop s.doc n p < scalarEnd s p ip) :
    docScalar (docU8 s.doc n) (numRunStop s.doc n p) = true ∧
      numConstituentN (s.doc.getD (numRunStop s.doc n p) 0) = false := by
  have hR := scalarEnd_eq_scalarRunEnd hbytes hn hsc hpn hip
  have hltR : numRunStop s.doc n p < scalarRunEnd (docU8 s.doc n) p := by
    rw [hR] at hlt
    exact hlt
  have hp_le : p ≤ (docU8 s.doc n).length := by
    rw [docU8_length, Nat.min_eq_left hn]
    omega
  have hpstop : p ≤ numRunStop s.doc n p := by
    unfold numRunStop
    omega
  have hRle : scalarRunEnd (docU8 s.doc n) p ≤ n := by
    have := scalarRunEnd_le (docU8 s.doc n) hp_le
    rw [docU8_length, Nat.min_eq_left hn] at this
    exact this
  have hnstop : numRunStop s.doc n p < n := by omega
  exact ⟨scalarRunEnd_scalar_before (docU8 s.doc n) hp_le hpstop hltR,
    numRunStop_stop hbytes hn hnstop⟩

theorem scalarEnd_stop_fact {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hip : ip = skipFrom (docView s.doc n) (scalarRunEnd (docU8 s.doc n) p)) :
    scalarEnd s p ip = n ∨
      numConstituentN (s.doc.getD (scalarEnd s p ip) 0) = false := by
  have hR := scalarEnd_eq_scalarRunEnd hbytes hn hsc hpn hip
  have hp_le : p ≤ (docU8 s.doc n).length := by
    rw [docU8_length, Nat.min_eq_left hn]
    omega
  have hRle : scalarRunEnd (docU8 s.doc n) p ≤ n := by
    have := scalarRunEnd_le (docU8 s.doc n) hp_le
    rw [docU8_length, Nat.min_eq_left hn] at this
    exact this
  rw [hR]
  by_cases hRn : scalarRunEnd (docU8 s.doc n) p = n
  · exact Or.inl hRn
  · right
    have hRn' : scalarRunEnd (docU8 s.doc n) p < n := by omega
    rcases scalarRunEnd_stop (docU8 s.doc n) hp_le with hstop | hstop
    · rw [docU8_length, Nat.min_eq_left hn] at hstop
      omega
    · cases hv : numConstituentN (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0)
      · rfl
      · exfalso
        have hconstT : numConstituentN
            (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0) = true := hv
        have hins := alignCarry_inside_false_of_scalar (bs := docU8 s.doc n) (p := p)
          (k := scalarRunEnd (docU8 s.doc n) p) (scalarRunEnd_gt hn hsc hpn)
          (by rw [docU8_length, Nat.min_eq_left hn]; omega)
          (fun j hj1 hj2 => scalarRunEnd_scalar_before (docU8 s.doc n) hp_le hj1 hj2)
        have hal : alignByte (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) =
            UInt8.ofNat (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0) := by
          rw [alignByte_of_lt (by rw [docU8_length, Nat.min_eq_left hn]; omega),
            docU8_getD_eq hRn']
        obtain ⟨hq, hd, hs⟩ := numConstituentN_classes (hbytes _ hRn') hconstT
        have hscR := docScalar_of_byte hal hins hq hd hs
        rw [hscR] at hstop
        exact absurd hstop (by simp)

/-! ## The keyword prefix test -/

theorem neLitRef_accept_hasPrefix {doc : List Nat} {n p ee c : Nat}
    (hn : n ≤ doc.length) (heen : ee ≤ n)
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hacc : (neLitRef (LitInput.mk false ((doc.drop p).take (ee - p)) (ee - p)
      (literalWord c) (literalLenOf c))).1 = true) :
    HasPrefixB (docView doc n) p (literalBytes c) = true := by
  obtain ⟨hnlen, hbytes⟩ := (Zjson.ParserProof.Reference.neLitRef_accept_iff _).1 hacc
  have hnlen' : ee - p = literalLenOf c := hnlen
  rw [Zjson.ParserProof.Reference.literalBytes_eq,
    Zjson.ParserProof.Reference.hasPrefix_lit_iff]
  intro j hj
  have hjln : j < literalLenOf c := by
    rw [← Zjson.ParserProof.Reference.literalOf_length]
    exact hj
  have hjn : p + j < n := by
    have hjlt : j < ee - p := by rw [hnlen']; exact hjln
    have hadd : p + j < ee := by omega
    omega
  rw [docView_getD hn hjn]
  have hgd : ((doc.drop p).take (ee - p)).getD j 0 = doc.getD (p + j) 0 := by
    rw [getD_take j (by rw [hnlen']; exact hjln), getD_drop]
  have heq : ((doc.drop p).take (ee - p)).getD j 0 =
      (literalOf c).getD j 0 := by
    rw [hbytes j hjln,
      Zjson.ParserProof.Reference.litByte_literalOf (c := c) (j := j) (by
        rw [Zjson.ParserProof.Reference.literalOf_length]
        exact hjln)]
  have hdoc : doc.getD (p + j) 0 = (literalOf c).getD j 0 := by
    rw [← hgd]
    exact heq
  rw [hdoc]

/-- A true keyword prefix test keeps the scalar run past the keyword's span. -/
private theorem literal_run_end_le {s : PhaseState} {n p c : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hP : HasPrefixB (docView s.doc n) p (literalBytes c) = true) :
    p + literalLenOf c ≤ scalarRunEnd (docU8 s.doc n) p := by
  by_cases hle : p + literalLenOf c ≤ scalarRunEnd (docU8 s.doc n) p
  · exact hle
  · exfalso
    have hRlt : scalarRunEnd (docU8 s.doc n) p < p + literalLenOf c := by omega
    have hlnpos : 0 < literalLenOf c := by rcases hlit with rfl | rfl | rfl <;> decide
    have hP' : HasPrefixB (docView s.doc n) p (bytesOf (literalOf c)) = true := by
      rw [← Zjson.ParserProof.Reference.literalBytes_eq]
      exact hP
    have hprefix := (Zjson.ParserProof.Reference.hasPrefix_lit_iff
      (bs := docView s.doc n) (i := p) (lit := literalOf c)).1 hP'
    have hlastidx : p + (literalLenOf c - 1) < n := by
      have hj : literalLenOf c - 1 < (literalOf c).length := by
        rw [Zjson.ParserProof.Reference.literalOf_length]
        omega
      have hsome := hprefix (literalLenOf c - 1) hj
      have := (ByteString.getElem?_eq_some_iff.mp hsome).1
      rw [docView_length s.doc n hn] at this
      exact this
    have hRn : scalarRunEnd (docU8 s.doc n) p < n := by omega
    have hp_le : p ≤ (docU8 s.doc n).length := by
      rw [docU8_length, Nat.min_eq_left hn]
      omega
    have hpR : p ≤ scalarRunEnd (docU8 s.doc n) p := scalarRunEnd_ge (docU8 s.doc n) p
    have hj0 : scalarRunEnd (docU8 s.doc n) p - p < (literalOf c).length := by
      rw [Zjson.ParserProof.Reference.literalOf_length]
      omega
    have hpref := hprefix (scalarRunEnd (docU8 s.doc n) p - p) hj0
    have hview := docView_getD hn hRn
    have hidx : p + (scalarRunEnd (docU8 s.doc n) p - p) = scalarRunEnd (docU8 s.doc n) p := by
      omega
    rw [hidx] at hpref
    rw [hview] at hpref
    have hsome := Option.some.inj hpref
    have hdocR : s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0 =
        (literalOf c).getD (scalarRunEnd (docU8 s.doc n) p - p) 0 :=
      (Zjson.ParserProof.Reference.ofNat_eq_iff (hbytes _ hRn)
        (literalOf_getD_lt hlit hj0)).mp hsome
    have hins := alignCarry_inside_false_of_scalar (bs := docU8 s.doc n) (p := p)
      (k := scalarRunEnd (docU8 s.doc n) p) (scalarRunEnd_gt hn hsc hpn)
      (by rw [docU8_length, Nat.min_eq_left hn]; omega)
      (fun j hj1 hj2 => scalarRunEnd_scalar_before (docU8 s.doc n) hp_le hj1 hj2)
    have hal : alignByte (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) =
        UInt8.ofNat (s.doc.getD (scalarRunEnd (docU8 s.doc n) p) 0) := by
      rw [alignByte_of_lt (by rw [docU8_length, Nat.min_eq_left hn]; omega),
        docU8_getD_eq hRn]
    obtain ⟨hq, hdd, hss⟩ := literalOf_classes hlit hj0
    have hscR : docScalar (docU8 s.doc n) (scalarRunEnd (docU8 s.doc n) p) = true := by
      refine docScalar_of_byte hal hins ?_ ?_ ?_
      · rw [hdocR]; exact hq
      · rw [hdocR]; exact hdd
      · rw [hdocR]; exact hss
    rcases scalarRunEnd_stop (docU8 s.doc n) hp_le with hstop | hstop
    · rw [docU8_length, Nat.min_eq_left hn] at hstop
      omega
    · rw [hscR] at hstop
      exact absurd hstop (by simp)

/-- A rejected keyword test either fails the reference prefix test at the node, or
the model's scalar span overshoots a keyword the reference accepts at a strict
prefix. -/
theorem neLitRef_reject_hasPrefix_dichotomy {s : PhaseState} {n p ip c : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hip : ip = skipFrom (docView s.doc n) (scalarRunEnd (docU8 s.doc n) p))
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hrej : (neLitRef (LitInput.mk false ((s.doc.drop p).take (scalarEnd s p ip - p))
      (scalarEnd s p ip - p) (literalWord c) (literalLenOf c))).1 = false) :
    HasPrefixB (docView s.doc n) p (literalBytes c) = false ∨
      (HasPrefixB (docView s.doc n) p (literalBytes c) = true ∧
        p + literalLenOf c < scalarEnd s p ip ∧
        docScalar (docU8 s.doc n) (p + literalLenOf c) = true) := by
  have hR := scalarEnd_eq_scalarRunEnd hbytes hn hsc hpn hip
  have hp_le : p ≤ (docU8 s.doc n).length := by
    rw [docU8_length, Nat.min_eq_left hn]
    omega
  have hRle : scalarRunEnd (docU8 s.doc n) p ≤ n := by
    have := scalarRunEnd_le (docU8 s.doc n) hp_le
    rw [docU8_length, Nat.min_eq_left hn] at this
    exact this
  by_cases hP : HasPrefixB (docView s.doc n) p (literalBytes c) = true
  · right
    have hle := literal_run_end_le hbytes hn hsc hpn hlit hP
    have hle' : p + literalLenOf c ≤ scalarEnd s p ip := by
      rw [hR]
      exact hle
    have hne : scalarEnd s p ip - p ≠ literalLenOf c := by
      intro heq
      have hscn : scalarEnd s p ip ≤ n := by rw [hR]; exact hRle
      have hacc : (neLitRef (LitInput.mk false ((s.doc.drop p).take (scalarEnd s p ip - p))
          (scalarEnd s p ip - p) (literalWord c) (literalLenOf c))).1 = true := by
        rw [Zjson.ParserProof.Reference.neLitRef_accept_iff]
        refine ⟨heq, ?_⟩
        intro j hj
        have hlenj : j < (literalOf c).length := by
          rw [Zjson.ParserProof.Reference.literalOf_length]
          exact hj
        have hP' : HasPrefixB (docView s.doc n) p (bytesOf (literalOf c)) = true := by
          rw [← Zjson.ParserProof.Reference.literalBytes_eq]
          exact hP
        have hprefix := (Zjson.ParserProof.Reference.hasPrefix_lit_iff
          (bs := docView s.doc n) (i := p) (lit := literalOf c)).1 hP'
        have hpjn : p + j < n := by
          have hjlt : j < scalarEnd s p ip - p := by rw [heq]; exact hj
          have hadd : p + j < scalarEnd s p ip := by omega
          omega
        have hpref := hprefix j hlenj
        have hview : (docView s.doc n)[p + j]? =
            some (UInt8.ofNat (s.doc.getD (p + j) 0)) := docView_getD hn hpjn
        rw [hview] at hpref
        have hsome := Option.some.inj hpref
        have hdoc : s.doc.getD (p + j) 0 = (literalOf c).getD j 0 :=
          (Zjson.ParserProof.Reference.ofNat_eq_iff (hbytes _ hpjn)
            (literalOf_getD_lt hlit hlenj)).mp hsome
        have hgd : ((s.doc.drop p).take (scalarEnd s p ip - p)).getD j 0 =
            s.doc.getD (p + j) 0 := by
          rw [getD_take j (by rw [heq]; exact hj), getD_drop]
        rw [hgd, hdoc, Zjson.ParserProof.Reference.litByte_literalOf hlenj]
      rw [hacc] at hrej
      exact absurd hrej (by simp)
    have hlt : p + literalLenOf c < scalarEnd s p ip := by omega
    refine ⟨hP, hlt, ?_⟩
    have hltR : p + literalLenOf c < scalarRunEnd (docU8 s.doc n) p := by
      rw [← hR]
      exact hlt
    exact scalarRunEnd_scalar_before (docU8 s.doc n) hp_le (by omega) hltR
  · left
    cases hv : HasPrefixB (docView s.doc n) p (literalBytes c)
    · rfl
    · exact absurd hv hP

/-! ## Prefix witnesses -/

theorem scalar_prefix_witness_1x :
    scalarEnd xWitnessState 0 2 = 2 ∧
      numRunStop [0x31, 0x78] 2 0 = 1 ∧
      docScalar (docU8 [0x31, 0x78] 2) 1 = true ∧
      numConstituentN 0x78 = false := by
  decide +kernel

theorem value_prefix_witness_truex :
    (match LeanLLVM.JSON.parseValue (docView [0x74, 0x72, 0x75, 0x65, 0x78] 5) 0 0 with
      | .done pv => pv.next
      | .fail _ => 0) = 4 ∧
    docScalar (docU8 [0x74, 0x72, 0x75, 0x65, 0x78] 5) 4 = true ∧
    (neLitRef (LitInput.mk false [0x74, 0x72, 0x75, 0x65, 0x78] 5
      (literalWord 0x74) (literalLenOf 0x74))).1 = false := by
  decide +kernel

private theorem lt_skipFrom {bs : Bytes} {i j : Nat} (h : i < j) : i < skipFrom bs j := by
  have := skipFrom_ge bs j
  omega

/-! ## The reference scalar arms -/

private theorem parseLiteral_done {bs : Bytes} {p : Nat} {lit : Bytes}
    {tag : LeanLLVM.JSON.LitTag} (hpos : 0 < lit.length)
    (hP : HasPrefixB bs p lit = true) :
    ∃ pv : LeanLLVM.JSON.Parsed p,
      LeanLLVM.JSON.parseLiteral bs p lit tag hpos = .done pv ∧
      pv.next = p + lit.length ∧
      pv.tokens = [match tag with
        | .null => Token.null ⟨p, p + lit.length⟩
        | .true => Token.bool true ⟨p, p + lit.length⟩
        | .false => Token.bool false ⟨p, p + lit.length⟩] := by
  unfold LeanLLVM.JSON.parseLiteral
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  · rename_i h
    rw [h] at hP
    exact absurd hP (by simp)

private theorem parseLiteral_fail {bs : Bytes} {p : Nat} {lit : Bytes}
    {tag : LeanLLVM.JSON.LitTag} (hpos : 0 < lit.length)
    (hP : HasPrefixB bs p lit = false) :
    LeanLLVM.JSON.parseLiteral bs p lit tag hpos =
      .fail (.invalid (.badLiteral p lit)) := by
  unfold LeanLLVM.JSON.parseLiteral
  split
  · rename_i h
    rw [h] at hP
    exact absurd hP (by simp)
  · rfl

private theorem parseNumber_done {bs : Bytes} {p : Nat}
    (hlex : numLexB (numRunFrom bs p) = true) :
    ∃ pv : LeanLLVM.JSON.Parsed p,
      LeanLLVM.JSON.parseNumber bs p = .done pv ∧
      pv.tokens = [Token.number ⟨p, p + (numRunFrom bs p).length⟩] ∧
      pv.next = p + (numRunFrom bs p).length := by
  unfold LeanLLVM.JSON.parseNumber
  rw [dif_pos hlex]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem parseNumber_fail {bs : Bytes} {p : Nat}
    (hlex : numLexB (numRunFrom bs p) = false) :
    LeanLLVM.JSON.parseNumber bs p = .fail (.invalid (.badNumber p)) := by
  unfold LeanLLVM.JSON.parseNumber
  rw [dif_neg (by rw [hlex]; simp)]

private theorem number_dispatch {c : Nat} (hc : c < 256)
    (h : c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) :
    (decide (UInt8.ofNat c = 0x2D) || IsDigitB (UInt8.ofNat c)) = true := by
  rcases h with rfl | ⟨hlo, hhi⟩
  · decide
  · have hd : IsDigitB (UInt8.ofNat c) = true := by
      rw [← numDigit_eq_isDigitB hc]
      simp [numDigit, decide_eq_true_eq, hlo, hhi]
    simp [hd]

private theorem number_ok
    {i : EntryInput} {s : PhaseState} {vi : ValueInput} {ir : Nat}
    (hinv : SimInv i s) (hip : vi.ip = ModelFull.epAt i.base vi.k)
    (hpn : vi.p < i.base.n) (hpip : vi.p < vi.ip) (hipn : vi.ip ≤ i.base.n)
    (hsucc : vi.ip = skipFrom (refBytes i s) (scalarRunEnd (docU8 s.doc i.base.n) vi.p))
    (hR : scalarEnd s vi.p vi.ip = scalarRunEnd (docU8 s.doc i.base.n) vi.p)
    (hnumc : s.doc.getD vi.p 0 = 0x2D ∨
      (0x30 ≤ s.doc.getD vi.p 0 ∧ s.doc.getD vi.p 0 ≤ 0x39))
    (hacc : (numGrammarRef (NumInput.mk false
      ((s.doc.drop vi.p).take (scalarEnd s vi.p vi.ip - vi.p))
      (scalarEnd s vi.p vi.ip - vi.p))).1 = true)
    (hstop : scalarEnd s vi.p vi.ip = i.base.n ∨
      numConstituentN (s.doc.getD (scalarEnd s vi.p vi.ip) 0) = false) :
    ∃ pv : LeanLLVM.JSON.Parsed vi.p,
      LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
      ModelFull.Step s (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)) ∧
      (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)).tape =
        s.tape ++ packedTokens pv.tokens ∧
      (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)).count =
        s.count + pv.tokens.length ∧
      ModelFull.epAt i.base vi.k = skipFrom (refBytes i s) pv.next := by
  have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat (s.doc.getD vi.p 0)) :=
    (refBytes_getElem? hinv hpn (hinv.bytes _ hpn)).mpr rfl
  have hlex := numLexB_numRunFrom_of_grammar_accept hinv.bytes hpip hipn hacc hstop
  obtain ⟨pv, hparse, htok, hnext⟩ := parseNumber_done hlex
  have hpnext : vi.p + (numRunFrom (docView s.doc i.base.n) vi.p).length =
      scalarEnd s vi.p vi.ip := by
    have hnr := scalarEnd_eq_numRunStop hinv.bytes hpip hipn hacc hstop
    rw [hnr]
    rfl
  refine ⟨pv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [parseValue_number_eq hb (number_dispatch (hinv.bytes _ hpn) hnumc)]
    exact hparse
  · exact ModelFull.acceptPush_step (acceptPush_pushRecord s TAG_NUMBER vi.p
      (scalarEnd s vi.p vi.ip))
  · rw [htok, hpnext]
    simp [pushRecord, packedTokens, packedToken]
  · rw [htok]
    simp [pushRecord]
  · have hep : ModelFull.epAt i.base vi.k = vi.ip := hip.symm
    rw [hep, hnext, hpnext, hR]
    exact hsucc

private theorem number_span_identity
    {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hn : n ≤ s.doc.length)
    (hpip : p < ip) (hipn : ip ≤ n)
    (hacc_eq : numRunStop s.doc n p = scalarEnd s p ip)
    (hstop : scalarEnd s p ip = n ∨
      numConstituentN (s.doc.getD (scalarEnd s p ip) 0) = false)
    (hrej : (numGrammarRef (NumInput.mk false
      ((s.doc.drop p).take (scalarEnd s p ip - p))
      (scalarEnd s p ip - p))).1 = false) :
    numLexB (numRunFrom (docView s.doc n) p) = false := by
  have hp_le : p ≤ scalarEnd s p ip := (scalarEnd_bounds hpip).1
  have heen : scalarEnd s p ip ≤ n := by
    have hb : scalarEnd s p ip ≤ ip := (scalarEnd_bounds hpip).2
    omega
  have hall : ∀ j, p ≤ j → j < scalarEnd s p ip →
      numConstituentN (s.doc.getD j 0) = true := by
    intro j hpj hj
    exact numRunStop_constituent_at hbytes hn hpj (by omega)
      (by rw [hacc_eq]; exact hj)
  have hspan : numRunFrom (docView s.doc n) p =
      bytesOf ((s.doc.drop p).take (scalarEnd s p ip - p)) :=
    numRunFrom_eq_span hbytes hp_le heen hall hstop
  have hqlen : ((s.doc.drop p).take (scalarEnd s p ip - p)).length =
      scalarEnd s p ip - p := by
    rw [List.length_take, List.length_drop]
    omega
  have hbytes_q : ∀ j, j < ((s.doc.drop p).take (scalarEnd s p ip - p)).length →
      ((s.doc.drop p).take (scalarEnd s p ip - p)).getD j 0 < 256 := by
    intro j hj
    rw [hqlen] at hj
    rw [getD_take j (by omega), getD_drop]
    exact hbytes (p + j) (by omega)
  have hgram : (numGrammarRef (NumInput.mk false
      ((s.doc.drop p).take (scalarEnd s p ip - p))
      ((s.doc.drop p).take (scalarEnd s p ip - p)).length)).1 = false := by
    rw [hqlen]
    cases hv : (numGrammarRef (NumInput.mk false
        ((s.doc.drop p).take (scalarEnd s p ip - p))
        (scalarEnd s p ip - p))).1
    · rfl
    · rw [hrej] at hv
      exact absurd hv (by simp)
  rw [hspan, ← numGrammarRef_bool_eq_numLexB hbytes_q]
  exact hgram

/-- The scalar token end at a number start is the number-run end. -/
private theorem tokenEnd_of_num {doc : List Nat} {n p c : Nat}
    (hc : doc.getD p 0 = c) (h74 : c ≠ 0x74) (h66 : c ≠ 0x66) (h6E : c ≠ 0x6E) :
    tokenEnd doc n p = numRunStop doc n p := by
  simp only [tokenEnd, hc]
  simp [h74, h66, h6E]

/-- The scalar token end at a literal start is the keyword length. -/
private theorem tokenEnd_of_lit {doc : List Nat} {n p c : Nat}
    (hc : doc.getD p 0 = c) (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    tokenEnd doc n p = p + literalLenOf c := by
  simp only [tokenEnd, hc]
  rcases hlit with rfl | rfl | rfl <;> simp [literalLenOf]

private theorem number_invalid
    {i : EntryInput} {s : PhaseState} {vi : ValueInput} {ir : Nat}
    (hinv : SimInv i s) (hip : vi.ip = ModelFull.epAt i.base vi.k)
    (hpn : vi.p < i.base.n) (hpip : vi.p < vi.ip) (hipn : vi.ip ≤ i.base.n)
    (hsucc : vi.ip = skipFrom (refBytes i s) (scalarRunEnd (docU8 s.doc i.base.n) vi.p))
    (hR : scalarEnd s vi.p vi.ip = scalarRunEnd (docU8 s.doc i.base.n) vi.p)
    (hsc : docScalar (docU8 s.doc i.base.n) vi.p = true)
    (hstart : ModelFull.scalarStart (s.doc.getD vi.p 0) = true)
    (hnumc : s.doc.getD vi.p 0 = 0x2D ∨
      (0x30 ≤ s.doc.getD vi.p 0 ∧ s.doc.getD vi.p 0 ≤ 0x39))
    (hstop : scalarEnd s vi.p vi.ip = i.base.n ∨
      numConstituentN (s.doc.getD (scalarEnd s vi.p vi.ip) 0) = false)
    (hrej : (numGrammarRef (NumInput.mk false
      ((s.doc.drop vi.p).take (scalarEnd s vi.p vi.ip - vi.p))
      (scalarEnd s vi.p vi.ip - vi.p))).1 = false)
    (m : Option LoadsError) :
    (∃ e, LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .fail (.invalid e) ∧
        DiagOK i s m (.invalid e)) ∨
      (∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        pv.next < ModelFull.epAt i.base vi.k ∧
        pv.next = tokenEnd s.doc i.base.n vi.p ∧
        docScalar (docU8 s.doc i.base.n) vi.p = true ∧
        ModelFull.scalarStart (s.doc.getD vi.p 0) = true ∧
        docScalar (docU8 s.doc i.base.n) pv.next = true) := by
  have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat (s.doc.getD vi.p 0)) :=
    (refBytes_getElem? hinv hpn (hinv.bytes _ hpn)).mpr rfl
  by_cases heq : numRunStop s.doc i.base.n vi.p = scalarEnd s vi.p vi.ip
  · left
    have hlexF := number_span_identity hinv.bytes hinv.docLen hpip hipn heq hstop hrej
    have hfail := parseNumber_fail hlexF
    refine ⟨.badNumber vi.p, ?_, ?_⟩
    · rw [parseValue_number_eq hb (number_dispatch (hinv.bytes _ hpn) hnumc)]
      exact hfail
    · intro _ hex
      exact absurd hex (by simp [ExactRowClass])
  · have hlt : numRunStop s.doc i.base.n vi.p < scalarEnd s vi.p vi.ip := by
      have := numRunStop_le_scalarEnd hinv.bytes hinv.docLen hsc hpn hsucc
      omega
    obtain ⟨hresScalar, -⟩ :=
      numRunStop_lt_scalarEnd_residue hinv.bytes hinv.docLen hsc hpn hsucc hlt
    by_cases hlex : numLexB (numRunFrom (refBytes i s) vi.p) = true
    · right
      obtain ⟨pv, hparse, htok, hnext⟩ := parseNumber_done hlex
      have hpnext' : vi.p + (numRunFrom (refBytes i s) vi.p).length =
          numRunStop s.doc i.base.n vi.p := rfl
      have h74 : s.doc.getD vi.p 0 ≠ 0x74 := by
        intro h
        rcases hnumc with h' | ⟨h1, h2⟩ <;> omega
      have h66 : s.doc.getD vi.p 0 ≠ 0x66 := by
        intro h
        rcases hnumc with h' | ⟨h1, h2⟩ <;> omega
      have h6E : s.doc.getD vi.p 0 ≠ 0x6E := by
        intro h
        rcases hnumc with h' | ⟨h1, h2⟩ <;> omega
      refine ⟨pv, ?_, ?_, ?_, hsc, hstart, ?_⟩
      · rw [parseValue_number_eq hb (number_dispatch (hinv.bytes _ hpn) hnumc)]
        exact hparse
      · rw [hnext, hpnext', ← hip, hsucc, ← hR]
        exact lt_skipFrom hlt
      · rw [hnext, hpnext']
        exact (tokenEnd_of_num (doc := s.doc) (n := i.base.n) (p := vi.p)
          (c := s.doc.getD vi.p 0) rfl h74 h66 h6E).symm
      · rw [hnext, hpnext']
        exact hresScalar
    · left
      have hlexF : numLexB (numRunFrom (refBytes i s) vi.p) = false := by
        cases hv : numLexB (numRunFrom (refBytes i s) vi.p)
        · rfl
        · exact absurd hv hlex
      have hfail := parseNumber_fail hlexF
      refine ⟨.badNumber vi.p, ?_, ?_⟩
      · rw [parseValue_number_eq hb (number_dispatch (hinv.bytes _ hpn) hnumc)]
        exact hfail
      · intro _ hex
        exact absurd hex (by simp [ExactRowClass])

private theorem literal_ok
    {i : EntryInput} {s : PhaseState} {vi : ValueInput} {ir : Nat}
    {lit : Bytes} {tag : LeanLLVM.JSON.LitTag} (hpos : 0 < lit.length)
    (hinv : SimInv i s) (hip : vi.ip = ModelFull.epAt i.base vi.k)
    (hpn : vi.p < i.base.n) (hpip : vi.p < vi.ip)
    (hsucc : vi.ip = skipFrom (refBytes i s) (scalarRunEnd (docU8 s.doc i.base.n) vi.p))
    (hR : scalarEnd s vi.p vi.ip = scalarRunEnd (docU8 s.doc i.base.n) vi.p)
    (hlit : s.doc.getD vi.p 0 = 0x74 ∨ s.doc.getD vi.p 0 = 0x66 ∨
      s.doc.getD vi.p 0 = 0x6E)
    (hparseU : LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir =
      LeanLLVM.JSON.parseLiteral (refBytes i s) vi.p lit tag hpos)
    (hlitBytes : lit = literalBytes (s.doc.getD vi.p 0))
    (hlen : lit.length = literalLenOf (s.doc.getD vi.p 0))
    (htag : (tag = .true ∧ s.doc.getD vi.p 0 = 0x74) ∨
      (tag = .false ∧ s.doc.getD vi.p 0 = 0x66) ∨
      (tag = .null ∧ s.doc.getD vi.p 0 = 0x6E))
    (hacc : (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
      (scalarEnd s vi.p vi.ip - vi.p)) (scalarEnd s vi.p vi.ip - vi.p)
      (literalWord (s.doc.getD vi.p 0)) (literalLenOf (s.doc.getD vi.p 0)))).1 = true) :
    ∃ pv : LeanLLVM.JSON.Parsed vi.p,
      LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
      ModelFull.Step s (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
        (vi.p + literalLenOf (s.doc.getD vi.p 0))) ∧
      (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
        (vi.p + literalLenOf (s.doc.getD vi.p 0))).tape =
        s.tape ++ packedTokens pv.tokens ∧
      (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
        (vi.p + literalLenOf (s.doc.getD vi.p 0))).count =
        s.count + pv.tokens.length ∧
      ModelFull.epAt i.base vi.k = skipFrom (refBytes i s) pv.next := by
  have hp_le : vi.p ≤ scalarEnd s vi.p vi.ip := (scalarEnd_bounds hpip).1
  have hscn : scalarEnd s vi.p vi.ip ≤ i.base.n := by
    rw [hR]
    have hpl : vi.p ≤ (docU8 s.doc i.base.n).length := by
      rw [docU8_length, Nat.min_eq_left hinv.docLen]
      omega
    have h := scalarRunEnd_le (docU8 s.doc i.base.n) hpl
    rw [docU8_length, Nat.min_eq_left hinv.docLen] at h
    exact h
  have hP : HasPrefixB (refBytes i s) vi.p lit = true := by
    have h := neLitRef_accept_hasPrefix hinv.docLen hscn hlit hacc
    rw [hlitBytes]
    exact h
  obtain ⟨pv, hparse, hnext, htok⟩ := parseLiteral_done hpos hP
  obtain ⟨hnlen, -⟩ :=
    (Zjson.ParserProof.Reference.neLitRef_accept_iff _).1 hacc
  have hnlen' : scalarEnd s vi.p vi.ip - vi.p = lit.length := by
    rw [hlen]
    exact hnlen
  have hpnext : pv.next = scalarEnd s vi.p vi.ip := by
    rw [hnext]
    omega
  refine ⟨pv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hparseU]
    exact hparse
  · exact ModelFull.acceptPush_step (acceptPush_pushRecord s
      (literalTag (s.doc.getD vi.p 0)) vi.p (vi.p + literalLenOf (s.doc.getD vi.p 0)))
  · rw [htok]
    rcases htag with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, hlen, h2]
      simp [pushRecord, packedTokens, packedToken, literalTag, literalLenOf]
    · rw [h1, hlen, h2]
      simp [pushRecord, packedTokens, packedToken, literalTag, literalLenOf]
    · rw [h1, hlen, h2]
      simp [pushRecord, packedTokens, packedToken, literalTag, literalLenOf]
  · rw [htok]
    simp [pushRecord]
  · have hep : ModelFull.epAt i.base vi.k = vi.ip := hip.symm
    rw [hep, hpnext, hR]
    exact hsucc

private theorem literal_invalid
    {i : EntryInput} {s : PhaseState} {vi : ValueInput} {ir : Nat}
    {lit : Bytes} {tag : LeanLLVM.JSON.LitTag} (hpos : 0 < lit.length)
    (hinv : SimInv i s) (hip : vi.ip = ModelFull.epAt i.base vi.k)
    (hpn : vi.p < i.base.n) (hpip : vi.p < vi.ip) (hipn : vi.ip ≤ i.base.n)
    (hee : (gapEndM s vi.p vi.ip (vi.ip - vi.p)).val = scalarEnd s vi.p vi.ip)
    (hsucc : vi.ip = skipFrom (refBytes i s) (scalarRunEnd (docU8 s.doc i.base.n) vi.p))
    (hR : scalarEnd s vi.p vi.ip = scalarRunEnd (docU8 s.doc i.base.n) vi.p)
    (hsc : docScalar (docU8 s.doc i.base.n) vi.p = true)
    (hstart : ModelFull.scalarStart (s.doc.getD vi.p 0) = true)
    (hlit : s.doc.getD vi.p 0 = 0x74 ∨ s.doc.getD vi.p 0 = 0x66 ∨
      s.doc.getD vi.p 0 = 0x6E)
    (hparseU : LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir =
      LeanLLVM.JSON.parseLiteral (refBytes i s) vi.p lit tag hpos)
    (hlitBytes : lit = literalBytes (s.doc.getD vi.p 0))
    (hlen : lit.length = literalLenOf (s.doc.getD vi.p 0))
    (m : Option LoadsError)
    (hm : m = some ⟨.invalid, .badLiteral, vi.p + (neLitRef (LitInput.mk false
      ((s.doc.drop vi.p).take (scalarEnd s vi.p vi.ip - vi.p))
      (scalarEnd s vi.p vi.ip - vi.p)
      (literalWord (s.doc.getD vi.p 0))
      (literalLenOf (s.doc.getD vi.p 0)))).2.getD 0⟩)
    (hrej : (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
      (scalarEnd s vi.p vi.ip - vi.p)) (scalarEnd s vi.p vi.ip - vi.p)
      (literalWord (s.doc.getD vi.p 0)) (literalLenOf (s.doc.getD vi.p 0)))).1 = false) :
    (∃ e, LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .fail (.invalid e) ∧
        DiagOK i s m (.invalid e)) ∨
      (∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        pv.next < ModelFull.epAt i.base vi.k ∧
        pv.next = tokenEnd s.doc i.base.n vi.p ∧
        docScalar (docU8 s.doc i.base.n) vi.p = true ∧
        ModelFull.scalarStart (s.doc.getD vi.p 0) = true ∧
        docScalar (docU8 s.doc i.base.n) pv.next = true) := by
  have hdich := neLitRef_reject_hasPrefix_dichotomy hinv.bytes hinv.docLen hsc hpn
    hsucc hlit hrej
  rcases hdich with hP | ⟨hP, hlt, hscRes⟩
  · left
    have hPf : HasPrefixB (refBytes i s) vi.p lit = false := by
      rw [hlitBytes]
      exact hP
    have hfail := parseLiteral_fail (tag := tag) hpos hPf
    refine ⟨.badLiteral vi.p lit, ?_, ?_⟩
    · rw [hparseU]
      exact hfail
    · intro _ _
      rw [hm]
      simp only [pinErrorFull]
      rw [hlitBytes, Zjson.ParserProof.Reference.literalBytes_toNat]
      have hoff : vi.p + (neLitRef (LitInput.mk false
          ((s.doc.drop vi.p).take (scalarEnd s vi.p vi.ip - vi.p))
          (scalarEnd s vi.p vi.ip - vi.p)
          (literalWord (s.doc.getD vi.p 0))
          (literalLenOf (s.doc.getD vi.p 0)))).2.getD 0 =
          firstDiff s.doc i.base.n vi.p (literalOf (s.doc.getD vi.p 0)) :=
        neLitRef_off_eq_firstDiff_at_short (s := s) (c := s.doc.getD vi.p 0)
          (p := vi.p) (ip := vi.ip) (n := i.base.n) (ee := scalarEnd s vi.p vi.ip)
          hlit hpip hipn hinv.docLen rfl hinv.bytes hsc hpn hR
          (by rw [hlitBytes] at hPf; exact hPf) hee.symm hrej
      rw [hoff]
  · right
    have hPt : HasPrefixB (refBytes i s) vi.p lit = true := by
      rw [hlitBytes]
      exact hP
    obtain ⟨pv, hparse, hnext, -⟩ := parseLiteral_done hpos hPt
    refine ⟨pv, ?_, ?_, ?_, hsc, hstart, ?_⟩
    · rw [hparseU]
      exact hparse
    · rw [hnext, hlen, ← hip, hsucc, ← hR]
      exact lt_skipFrom hlt
    · rw [hnext, hlen]
      exact (tokenEnd_of_lit (doc := s.doc) (n := i.base.n) (p := vi.p)
        (c := s.doc.getD vi.p 0) rfl hlit).symm
    · rw [hnext, hlen]
      exact hscRes

/-! ## The scalar leaf -/

theorem scalarFull_parseValue_agrees
    {i : EntryInput} {s : PhaseState} {vi : ValueInput} {ir : Nat}
    (hinv : SimInv i s)
    (hdepth : vi.depth ≤ Limits.default.maxDepth)
    (hir : ir = Limits.default.maxDepth - vi.depth)
    (hk1 : 1 ≤ vi.k)
    (hp : vi.p = ModelFull.epAt i.base (vi.k - 1))
    (hip : vi.ip = ModelFull.epAt i.base vi.k)
    (hpn : vi.p < i.base.n)
    (hstart : scalarStart (s.doc.getD vi.p 0) = true)
    (hsucc : vi.ip = skipFrom (refBytes i s)
      (scalarRunEnd (docU8 s.doc i.base.n) vi.p))
    (hbase : vi.base = i.base)
    (hcount : s.count < vi.k)
    (hroom : s.count < s.capacity) :
    match ModelFull.scalarFull vi s with
    | ⟨s', ks, .ok⟩ =>
        ∃ pv : LeanLLVM.JSON.Parsed vi.p,
          LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
          ModelFull.Step s s' ∧
          s'.tape = s.tape ++ packedTokens pv.tokens ∧
          s'.count = s.count + pv.tokens.length ∧
          ModelFull.epAt i.base ks = skipFrom (refBytes i s) pv.next
    | ⟨s', _, .invalid⟩ =>
        (∃ e, LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .fail (.invalid e) ∧
          DiagOK i s s'.error (.invalid e)) ∨
        (∃ pv : LeanLLVM.JSON.Parsed vi.p,
          LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
          pv.next < ModelFull.epAt i.base vi.k ∧
          pv.next = tokenEnd s.doc i.base.n vi.p ∧
          docScalar (docU8 s.doc i.base.n) vi.p = true ∧
          ModelFull.scalarStart (s.doc.getD vi.p 0) = true ∧
          docScalar (docU8 s.doc i.base.n) pv.next = true)
    | ⟨_, _, .limit⟩ => False
    | ⟨_, _, .aborted⟩ => False := by
  have hbytes := hinv.bytes
  have hdocLen := hinv.docLen
  have hmem : vi.p ∈ stage1Positions (docU8 s.doc i.base.n) := by
    obtain ⟨hkL, hget⟩ := staged_index_real hinv hp.symm hpn
    refine List.mem_iff_getElem.mpr ⟨vi.k - 1, hkL, ?_⟩
    have h := hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL] at h
    exact h
  have hentry : docEntry (docU8 s.doc i.base.n) vi.p = true :=
    ((stage1Positions_mem_iff _ _).1 hmem).2
  have hcByte : s.doc.getD vi.p 0 < 256 := hbytes vi.p hpn
  have hal : alignByte (docU8 s.doc i.base.n) vi.p =
      UInt8.ofNat (s.doc.getD vi.p 0) := alignByte_eq_docU8_getD hinv hpn
  have hsc : docScalar (docU8 s.doc i.base.n) vi.p = true :=
    scalarStart_docScalar hal hcByte hstart hentry
  have hpip : vi.p < vi.ip := by
    have hlt := scalarRunEnd_gt hdocLen hsc hpn
    rw [hsucc]
    exact lt_skipFrom hlt
  have hR := scalarEnd_eq_scalarRunEnd hbytes hdocLen hsc hpn hsucc
  have hstop := scalarEnd_stop_fact hbytes hdocLen hsc hpn hsucc
  have hRle : scalarRunEnd (docU8 s.doc i.base.n) vi.p ≤ i.base.n := by
    have hpl : vi.p ≤ (docU8 s.doc i.base.n).length := by
      rw [docU8_length, Nat.min_eq_left hdocLen]
      omega
    have h := scalarRunEnd_le (docU8 s.doc i.base.n) hpl
    rw [docU8_length, Nat.min_eq_left hdocLen] at h
    exact h
  have hscn : scalarEnd s vi.p vi.ip ≤ i.base.n := by rw [hR]; exact hRle
  have hipn : vi.ip ≤ i.base.n := by
    have hreflen : (refBytes i s).length = i.base.n := by
      show (docView s.doc i.base.n).length = i.base.n
      exact docView_length s.doc i.base.n hdocLen
    have h := skipFrom_le_length (refBytes i s)
      (scalarRunEnd (docU8 s.doc i.base.n) vi.p) (by rw [hreflen]; exact hRle)
    rw [hsucc]
    rwa [hreflen] at h
  have hklt : vi.k < i.base.ep.length := by
    obtain ⟨hkL, -⟩ := staged_index_real hinv hp.symm hpn
    have hposle := stage1Positions_docU8_length_le s.doc i.base.n
    have heplen : i.base.ep.length = i.base.n + 8 := by rw [hinv.spec, entryArray_length]
    omega
  have hipEq : vi.ip = i.base.ep.getD vi.k 0 := by
    rw [hip, epAt_of_lt hklt]
  have hpre : scalarPreB vi s = true := by
    have hdep : i.base.depthLimit ≤ maxDepthBound := by rw [hinv.depthLimit]; decide
    have hep8 : i.base.n + 8 ≤ i.base.ep.length := by
      rw [hinv.spec, entryArray_length]
      omega
    unfold scalarPreB
    rw [hbase]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hinv.tapeCount, hroom⟩, hdocLen⟩, hinv.winLen⟩, hinv.surface⟩,
      hep8⟩, hinv.xpLen⟩, hdep⟩, hpn⟩, hklt⟩, hipEq⟩, hipn⟩
  have hee : (gapEndM s vi.p vi.ip (vi.ip - vi.p)).val = scalarEnd s vi.p vi.ip :=
    gapEndM_eq_scalarEnd s hpip
  have hgc : (gapCheckM s (gapEndM s vi.p vi.ip (vi.ip - vi.p)).val vi.ip
      (vi.ip - (gapEndM s vi.p vi.ip (vi.ip - vi.p)).val)).val = none := by
    rw [hee]
    exact gapCheckM_none_of_skipFrom hbytes hdocLen hscn (by rw [hR]; exact hsucc)
  have hcases : (s.doc.getD vi.p 0 = 0x2D ∨
      (0x30 ≤ s.doc.getD vi.p 0 ∧ s.doc.getD vi.p 0 ≤ 0x39)) ∨
      (s.doc.getD vi.p 0 = 0x74 ∨ s.doc.getD vi.p 0 = 0x66 ∨
        s.doc.getD vi.p 0 = 0x6E) := by
    have h := hstart
    unfold scalarStart at h
    simp only [decide_eq_true_eq] at h
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcases with hnum | hlit
  · by_cases hg : (numGrammarRef (NumInput.mk false ((s.doc.drop vi.p).take
        ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
        ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))).1 = true
    · have hrun := scalar_numVal { base := vi.base, p := vi.p, ip := vi.ip, k := vi.k } s
        (by
          show s.doc.getD vi.p 0 = 0x2D ∨
            (0x30 ≤ s.doc.getD vi.p 0 ∧ s.doc.getD vi.p 0 ≤ 0x39)
          exact hnum) hg hgc hroom
      have hsfull : ModelFull.scalarFull vi s =
          ⟨pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip), vi.k, .ok⟩ := by
        simp [ModelFull.scalarFull, Agreement.scalarAtRun, hpre, hrun]
      rw [hsfull]
      show ∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        ModelFull.Step s (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)) ∧
        (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)).tape =
          s.tape ++ packedTokens pv.tokens ∧
        (pushRecord s TAG_NUMBER vi.p (scalarEnd s vi.p vi.ip)).count =
          s.count + pv.tokens.length ∧
        ModelFull.epAt i.base vi.k = skipFrom (refBytes i s) pv.next
      exact number_ok hinv hip hpn hpip hipn hsucc hR hnum
        (by rw [← hee]; exact hg) hstop
    · have hrun := scalar_numRefuse { base := vi.base, p := vi.p, ip := vi.ip, k := vi.k } s
        (by
          show s.doc.getD vi.p 0 = 0x2D ∨
            (0x30 ≤ s.doc.getD vi.p 0 ∧ s.doc.getD vi.p 0 ≤ 0x39)
          exact hnum) hg
      have hsfull : ModelFull.scalarFull vi s =
          ⟨{ s with error := some ⟨.invalid, .badNumber,
              vi.p + (numGrammarRef (NumInput.mk false ((s.doc.drop vi.p).take
                ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
                ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))).2.getD 0⟩ },
            vi.k, .invalid⟩ := by
        simp [ModelFull.scalarFull, Agreement.scalarAtRun, hpre, hrun]
      rw [hsfull]
      exact number_invalid hinv hip hpn hpip hipn hsucc hR hsc hstart hnum hstop
        (by
          rw [← hee]
          cases hv : (numGrammarRef (NumInput.mk false ((s.doc.drop vi.p).take
              ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
              ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))).1
          · rfl
          · exact absurd hv hg) _
  · have hnumNeg : ¬ ((peek s vi.p).val = 0x2D ∨
        (0x30 ≤ (peek s vi.p).val ∧ (peek s vi.p).val ≤ 0x39)) := by
      rintro (h | ⟨h1, h2⟩)
      · have h' : s.doc.getD vi.p 0 = 0x2D := h
        rcases hlit with h3 | h3 | h3 <;> omega
      · have h1' : 0x30 ≤ s.doc.getD vi.p 0 := h1
        have h2' : s.doc.getD vi.p 0 ≤ 0x39 := h2
        rcases hlit with h3 | h3 | h3 <;> omega
    by_cases hl : (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
        ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
        ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p)
        (literalWord (s.doc.getD vi.p 0)) (literalLenOf (s.doc.getD vi.p 0)))).1 = true
    · have hrun := scalar_litVal { base := vi.base, p := vi.p, ip := vi.ip, k := vi.k } s
        hnumNeg (by
          show s.doc.getD vi.p 0 = 0x74 ∨ s.doc.getD vi.p 0 = 0x66 ∨
            s.doc.getD vi.p 0 = 0x6E
          exact hlit) hl hgc hroom
      have hsfull : ModelFull.scalarFull vi s =
          ⟨pushRecord s (literalTag (peek s vi.p).val) vi.p
            (vi.p + literalLenOf (peek s vi.p).val), vi.k, .ok⟩ := by
        simp [ModelFull.scalarFull, Agreement.scalarAtRun, hpre, hrun]
      rw [hsfull]
      show ∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        ModelFull.Step s (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
          (vi.p + literalLenOf (s.doc.getD vi.p 0))) ∧
        (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
          (vi.p + literalLenOf (s.doc.getD vi.p 0))).tape =
          s.tape ++ packedTokens pv.tokens ∧
        (pushRecord s (literalTag (s.doc.getD vi.p 0)) vi.p
          (vi.p + literalLenOf (s.doc.getD vi.p 0))).count =
          s.count + pv.tokens.length ∧
        ModelFull.epAt i.base vi.k = skipFrom (refBytes i s) pv.next
      rcases hlit with h74 | h66 | h6E
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x74) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h74] at h
          exact h
        exact literal_ok (lit := literalBytes 0x74) (tag := .true)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hsucc hR (Or.inl h74)
          (parseValue_true_eq hb)
          (by rw [h74])
          (by rw [h74]; exact Zjson.ParserProof.Reference.literalBytes_length 0x74)
          (Or.inl ⟨rfl, h74⟩)
          (by rw [← hee]; exact hl)
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x66) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h66] at h
          exact h
        exact literal_ok (lit := literalBytes 0x66) (tag := .false)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hsucc hR (Or.inr (Or.inl h66))
          (parseValue_false_eq hb)
          (by rw [h66])
          (by rw [h66]; exact Zjson.ParserProof.Reference.literalBytes_length 0x66)
          (Or.inr (Or.inl ⟨rfl, h66⟩))
          (by rw [← hee]; exact hl)
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x6E) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h6E] at h
          exact h
        exact literal_ok (lit := literalBytes 0x6E) (tag := .null)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hsucc hR (Or.inr (Or.inr h6E))
          (parseValue_null_eq hb)
          (by rw [h6E])
          (by rw [h6E]; exact Zjson.ParserProof.Reference.literalBytes_length 0x6E)
          (Or.inr (Or.inr ⟨rfl, h6E⟩))
          (by rw [← hee]; exact hl)
    · have hrun := scalar_litRefuse { base := vi.base, p := vi.p, ip := vi.ip, k := vi.k } s
        hnumNeg (by
          show s.doc.getD vi.p 0 = 0x74 ∨ s.doc.getD vi.p 0 = 0x66 ∨
            s.doc.getD vi.p 0 = 0x6E
          exact hlit) hl
      have hsfull : ModelFull.scalarFull vi s =
          ⟨{ s with error := some ⟨.invalid, .badLiteral,
              vi.p + (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
                ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
                ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p)
                (literalWord (peek s vi.p).val)
                (literalLenOf (peek s vi.p).val))).2.getD 0⟩ }, vi.k, .invalid⟩ := by
        simp [ModelFull.scalarFull, Agreement.scalarAtRun, hpre, hrun]
      rw [hsfull]
      have hm : ({ s with error := some ⟨.invalid, .badLiteral,
          vi.p + (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
            ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
            ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p)
            (literalWord (peek s vi.p).val)
            (literalLenOf (peek s vi.p).val))).2.getD 0⟩ }).error =
          some ⟨.invalid, .badLiteral,
          vi.p + (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
            (scalarEnd s vi.p vi.ip - vi.p)) (scalarEnd s vi.p vi.ip - vi.p)
            (literalWord (s.doc.getD vi.p 0))
            (literalLenOf (s.doc.getD vi.p 0)))).2.getD 0⟩ := by
        dsimp only [peek]
        rw [hee]
      have hrej : (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
          (scalarEnd s vi.p vi.ip - vi.p)) (scalarEnd s vi.p vi.ip - vi.p)
          (literalWord (s.doc.getD vi.p 0))
          (literalLenOf (s.doc.getD vi.p 0)))).1 = false := by
        rw [← hee]
        cases hv : (neLitRef (LitInput.mk false ((s.doc.drop vi.p).take
            ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p))
            ((gapEndM s vi.p vi.ip (vi.ip - vi.p)).val - vi.p)
            (literalWord (s.doc.getD vi.p 0))
            (literalLenOf (s.doc.getD vi.p 0)))).1
        · rfl
        · exact absurd hv hl
      rcases hlit with h74 | h66 | h6E
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x74) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h74] at h
          exact h
        exact literal_invalid (lit := literalBytes 0x74) (tag := .true)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hipn hee hsucc hR hsc hstart (Or.inl h74)
          (parseValue_true_eq hb)
          (by rw [h74])
          (by rw [h74]; exact Zjson.ParserProof.Reference.literalBytes_length 0x74)
          _ hm hrej
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x66) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h66] at h
          exact h
        exact literal_invalid (lit := literalBytes 0x66) (tag := .false)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hipn hee hsucc hR hsc hstart (Or.inr (Or.inl h66))
          (parseValue_false_eq hb)
          (by rw [h66])
          (by rw [h66]; exact Zjson.ParserProof.Reference.literalBytes_length 0x66)
          _ hm hrej
      · have hb : (refBytes i s)[vi.p]? = some (UInt8.ofNat 0x6E) := by
          have h := (refBytes_getElem? hinv hpn hcByte).mpr rfl
          rw [h6E] at h
          exact h
        exact literal_invalid (lit := literalBytes 0x6E) (tag := .null)
          (by rw [Zjson.ParserProof.Reference.literalBytes_length]; decide)
          hinv hip hpn hpip hipn hee hsucc hR hsc hstart (Or.inr (Or.inr h6E))
          (parseValue_null_eq hb)
          (by rw [h6E])
          (by rw [h6E]; exact Zjson.ParserProof.Reference.literalBytes_length 0x6E)
          _ hm hrej


#print axioms docScalar_alignByte_space_false
#print axioms findSome_range_eq_some_of_before_none
#print axioms scalarEnd_eq_of_scan
#print axioms scalarEnd_eq_scalarRunEnd
#print axioms gapEndM_zero
#print axioms gapEndM_succ
#print axioms gapScanM_zero
#print axioms gapScanM_succ
#print axioms gapScanM_eq_first
#print axioms gapEndM_eq_scalarEnd
#print axioms gapCheckM_zero
#print axioms gapCheckM_succ
#print axioms gapCheckM_none_of_spaces
#print axioms gapCheckM_none_of_skipFrom
#print axioms inStringAfter_eq_false_of_docScalar
#print axioms ofNat_ne
#print axioms digit_classes
#print axioms numConstituentN_classes
#print axioms literalOf_getD_lt
#print axioms literalOf_classes
#print axioms alignCarry_inside_false_of_scalar
#print axioms scalarStart_docScalar
#print axioms numRun_constituent
#print axioms numRun_stops
#print axioms numRun_getElem?
#print axioms numRunFrom_constituent
#print axioms numRunFrom_stops
#print axioms docView_length
#print axioms docView_getD
#print axioms numRunStop_constituent_at
#print axioms numRunStop_stop
#print axioms scalarRunEnd_gt
#print axioms numRunStop_le_scalarEnd
#print axioms numRunStop_lt_scalarEnd_residue
#print axioms scalarEnd_stop_fact
#print axioms neLitRef_accept_hasPrefix
#print axioms literal_run_end_le
#print axioms neLitRef_reject_hasPrefix_dichotomy
#print axioms scalar_prefix_witness_1x
#print axioms value_prefix_witness_truex
#print axioms lt_skipFrom
#print axioms parseLiteral_done
#print axioms parseLiteral_fail
#print axioms parseNumber_done
#print axioms parseNumber_fail
#print axioms number_dispatch
#print axioms Zjson.ParserProof.Agreement.acceptPush_pushRecord
#print axioms number_ok
#print axioms number_span_identity
#print axioms number_invalid
#print axioms literal_ok
#print axioms literal_invalid
#print axioms scalarFull_parseValue_agrees

end Zjson.ParserProof.ReferenceFull
