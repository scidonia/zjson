import Zjson.ParserProof.StringBody.ScanBridge
import LeanLLVM.JSON.Scan

namespace Zjson.ParserProof.StringBody

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement

/-! ## Refusal pair shifting -/

/-- Shift a refusal pair's offset by a constant. -/
private def shiftPair (p : Nat) : BodyReject × Nat → BodyReject × Nat
  | (r, o) => (r, p + o)

private theorem shiftPair_comp (p q : Nat) :
    shiftPair p ∘ shiftPair q = shiftPair (p + q) := by
  funext x
  obtain ⟨r, o⟩ := x
  simp [shiftPair, Nat.add_assoc]

private theorem map_shiftPair_comp (p q : Nat) (x : Option (BodyReject × Nat)) :
    Option.map (shiftPair p) (Option.map (shiftPair q) x) =
      Option.map (shiftPair (p + q)) x := by
  cases x with
  | none => rfl
  | some y =>
      obtain ⟨r, o⟩ := y
      simp [shiftPair, Nat.add_assoc]

/-! ## The reference error of a body refusal -/

/-- The reference scanner error a body refusal corresponds to. -/
private def BodyReject.toScanError : BodyReject → Nat → ScanError
  | .badEscape, k => .badEscape k
  | .unpairedSurrogate, k => .unpairedSurrogate k
  | .controlCharacter, k => .controlCharacter k
  | .noncharacter, k => .noncharacter k

private theorem bodyErr_toScanError (doc : List Nat) (n quote k : Nat) (r : BodyReject) :
    bodyErr doc n (r.toScanError k) quote = (r.toLoadsReason, quote + 1 + k) := by
  cases r <;> rfl

private theorem ofNat_22_lit : UInt8.ofNat 0x22 = (0x22 : UInt8) := by decide

private theorem ofNat_5C_lit : UInt8.ofNat 0x5C = (0x5C : UInt8) := by decide

private theorem ofNat_75_lit : UInt8.ofNat 0x75 = (0x75 : UInt8) := by decide

/-! ## Position additivity of the validator -/

private theorem bodyVerdictFrom_add_aux :
    ∀ (n : Nat) (body : List Nat), body.length = n →
      ∀ p : Nat, bodyVerdictFrom body p =
        (bodyVerdictFrom body 0).map (shiftPair p) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro body hlen p
    cases body with
    | nil => rfl
    | cons b rest =>
      by_cases hb : b < 0x20
      · rw [bodyVerdictFrom_control b rest p hb, bodyVerdictFrom_control b rest 0 hb]
        simp [shiftPair]
      · by_cases hs : b = 0x5C
        · subst hs
          cases rest with
          | nil => simp [bodyVerdictFrom, shiftPair]
          | cons e rest1 =>
            by_cases he : isEscByte e = true
            · rw [bodyVerdictFrom_simple e rest1 p he, bodyVerdictFrom_simple e rest1 0 he]
              simp only [Nat.zero_add]
              have hlt : rest1.length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              rw [ih rest1.length hlt rest1 rfl (p + 2)]
              rw [ih rest1.length hlt rest1 rfl 2]
              rw [map_shiftPair_comp]
            · by_cases hu : e = 0x75
              · subst hu
                by_cases hshort : rest1.length < 4
                · rw [bodyVerdictFrom_uchar_ended rest1 p hshort,
                      bodyVerdictFrom_uchar_ended rest1 0 hshort]
                  simp [shiftPair]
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
                              rw [bodyVerdictFrom_uchar_badHex hx,
                                  bodyVerdictFrom_uchar_badHex hx]
                              simp [shiftPair]
                          | some c =>
                              by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                              · by_cases hshape2 : ∃ l0 l1 l2 l3 rest3,
                                    rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hshape2
                                  cases hy : hex4Nat l0 l1 l2 l3 with
                                  | none =>
                                      rw [bodyVerdictFrom_pair_badHex hx hhi hy,
                                          bodyVerdictFrom_pair_badHex hx hhi hy]
                                      simp [shiftPair]
                                  | some lo =>
                                      by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                      · cases hnc : IsNoncharacter
                                            (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) with
                                        | true =>
                                            rw [bodyVerdictFrom_pair_noncharacter hx hhi hy hlo hnc,
                                                bodyVerdictFrom_pair_noncharacter hx hhi hy hlo hnc]
                                            simp [shiftPair]
                                        | false =>
                                            rw [bodyVerdictFrom_pair hx hhi hy hlo hnc,
                                                bodyVerdictFrom_pair hx hhi hy hlo hnc]
                                            simp only [Nat.zero_add]
                                            have hlt : rest3.length < n := by
                                              simp only [List.length_cons] at hlen ⊢; omega
                                            rw [ih rest3.length hlt rest3 rfl (p + 12)]
                                            rw [ih rest3.length hlt rest3 rfl 12]
                                            rw [map_shiftPair_comp]
                                      · rw [bodyVerdictFrom_pair_badLow hx hhi hy hlo,
                                            bodyVerdictFrom_pair_badLow hx hhi hy hlo]
                                        simp [shiftPair]
                                · rw [bodyVerdictFrom_pair_fail hx hhi (by
                                        intro l0 l1 l2 l3 rest3 heq
                                        exact hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩),
                                      bodyVerdictFrom_pair_fail hx hhi (by
                                        intro l0 l1 l2 l3 rest3 heq
                                        exact hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩)]
                                  simp [shiftPair]
                              · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                · rw [bodyVerdictFrom_uchar_low hx hhi hlo,
                                      bodyVerdictFrom_uchar_low hx hhi hlo]
                                  simp [shiftPair]
                                · cases hnc : IsNoncharacter c with
                                  | true =>
                                      rw [bodyVerdictFrom_noncharacter hx hhi hlo hnc,
                                          bodyVerdictFrom_noncharacter hx hhi hlo hnc]
                                      simp [shiftPair]
                                  | false =>
                                      rw [bodyVerdictFrom_uchar hx hhi hlo hnc,
                                          bodyVerdictFrom_uchar hx hhi hlo hnc]
                                      simp only [Nat.zero_add]
                                      have hlt : rest2.length < n := by
                                        simp only [List.length_cons] at hlen ⊢; omega
                                      rw [ih rest2.length hlt rest2 rfl (p + 6)]
                                      rw [ih rest2.length hlt rest2 rfl 6]
                                      rw [map_shiftPair_comp]
              · have he' : isEscByte e = false := by
                  cases h : isEscByte e <;> simp_all
                rw [bodyVerdictFrom_escape_bad e rest1 p he' hu,
                    bodyVerdictFrom_escape_bad e rest1 0 he' hu]
                simp [shiftPair]
        · rw [bodyVerdictFrom_ascii b rest p hb hs, bodyVerdictFrom_ascii b rest 0 hb hs]
          simp only [Nat.zero_add]
          have hlt : rest.length < n := by
            simp only [List.length_cons] at hlen ⊢; omega
          rw [ih rest.length hlt rest rfl (p + 1)]
          rw [ih rest.length hlt rest rfl 1]
          rw [map_shiftPair_comp]

private theorem bodyVerdictFrom_add (body : List Nat) (p : Nat) :
    bodyVerdictFrom body p =
      (bodyVerdictFrom body 0).map (shiftPair p) :=
  bodyVerdictFrom_add_aux body.length body rfl p

private theorem bodyVerdictFrom_add_some {body : List Nat} {p o : Nat} {r : BodyReject}
    (h : bodyVerdictFrom body p = some (r, o)) :
    ∃ o0, bodyVerdictFrom body 0 = some (r, o0) ∧ o = p + o0 := by
  have hmap := bodyVerdictFrom_add body p
  rw [h] at hmap
  cases h0 : bodyVerdictFrom body 0 with
  | none => rw [h0] at hmap; simp at hmap
  | some x =>
      obtain ⟨r0, o0⟩ := x
      rw [h0] at hmap
      have hsome : some (r, o) = some (r0, p + o0) := by
        simpa [shiftPair] using hmap
      have hpair : (r, o) = (r0, p + o0) :=
        (Option.some.injEq (r, o) (r0, p + o0)).mp hsome
      obtain ⟨hr, ho⟩ := (Prod.mk.injEq r o r0 (p + o0)).mp hpair
      exact ⟨o0, by rw [hr], ho⟩

/-! ## Well-formedness inclusions and exclusions -/

private theorem wfBody_ordinary {b : Nat} {rest : List Nat}
    (h : wfBody (b :: rest)) (hb : ¬ b < 0x20) (hs : b ≠ 0x5C) : wfBody rest := by
  unfold wfBody at h
  simpa [isEscByte, hb, hs] using h

private theorem wfBody_esc {e : Nat} {rest1 : List Nat}
    (h : wfBody (0x5C :: e :: rest1)) (he : isEscByte e = true) : wfBody rest1 := by
  unfold wfBody at h
  simpa [he] using h

private theorem wfBody_uchar_ok {h0 h1 h2 h3 : Nat} {rest2 : List Nat} {c : Nat}
    (h : wfBody (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2))
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnc : IsNoncharacter c = false) : wfBody rest2 := by
  unfold wfBody at h
  simpa [isEscByte, hx, hhi, hlo, hnc] using h

private theorem wfBody_pair_ok {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {hi lo : Nat}
    (h : wfBody (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
      0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3))
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = some lo)
    (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnc : IsNoncharacter (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = false) :
    wfBody rest3 := by
  unfold wfBody at h
  simpa [isEscByte, hx, hhi, hy, hlo, hnc] using h

private theorem wfBody_uchar_badHex {h0 h1 h2 h3 : Nat} {rest2 : List Nat}
    (hx : hex4Nat h0 h1 h2 h3 = none) :
    ¬ wfBody (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) := by
  intro h
  unfold wfBody at h
  simp [isEscByte, hx] at h

private theorem wfBody_pair_badHex {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest3 : List Nat}
    {hi : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = none) :
    ¬ wfBody (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
      0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) := by
  intro h
  unfold wfBody at h
  simp [isEscByte, hx, hhi, hy] at h

private theorem wfBody_uchar_short (l : List Nat) (hl : l.length < 4) :
    ¬ wfBody (0x5C :: 0x75 :: l) := by
  cases l with
  | nil => intro h; unfold wfBody at h; simp [isEscByte] at h
  | cons a l1 =>
      cases l1 with
      | nil => intro h; unfold wfBody at h; simp [isEscByte] at h
      | cons b l2 =>
          cases l2 with
          | nil => intro h; unfold wfBody at h; simp [isEscByte] at h
          | cons c l3 =>
              cases l3 with
              | nil => intro h; unfold wfBody at h; simp [isEscByte] at h
              | cons d l4 =>
                  exfalso
                  simp only [List.length_cons] at hl
                  omega

/-! ## The scanner's refusal on a short joined window -/

private theorem scanCharsFrom_pair_nofull_wf
    (off : Nat) (h0 h1 h2 h3 hi : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some hi)
    (hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1) (UInt8.ofNat h2)
      (UInt8.ofNat h3) = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (rest2 tail : List Nat)
    (hbound : ∀ j, j < rest2.length → rest2.getD j 0 < 0x80)
    (hwf : wfBody (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2))
    (hfail : ∀ l0 l1 l2 l3 rest3,
      rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    scanCharsFrom off (0x5C +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +:
      UInt8.ofNat h2 +: UInt8.ofNat h3 +:
      bytesOf (rest2 ++ 0x22 :: tail)) = .error (.unpairedSurrogate off) := by
  cases rest2 with
  | nil =>
      simp only [List.nil_append, bytesOf_cons, ofNat_22_lit]
      exact scanCharsFrom_pair_noEscape off (UInt8.ofNat h0) (UInt8.ofNat h1)
        (UInt8.ofNat h2) (UInt8.ofNat h3) 0x22 (bytesOf tail) hi hxU hhi (by decide)
  | cons z0 zs =>
      by_cases hz0 : z0 = 0x5C
      · subst hz0
        cases zs with
        | nil =>
            simp only [List.cons_append, List.nil_append, bytesOf_cons, ofNat_5C_lit]
            exact scanCharsFrom_pair_noU off (UInt8.ofNat h0) (UInt8.ofNat h1)
              (UInt8.ofNat h2) (UInt8.ofNat h3) 0x22 (bytesOf tail) hi hxU hhi (by decide)
        | cons z1 zs2 =>
            by_cases hz1 : z1 = 0x75
            · subst hz1
              cases zs2 with
              | nil => exfalso; simp [wfBody, isEscByte, hx, hhi] at hwf
              | cons l0 t1 => cases t1 with
                | nil => exfalso; simp [wfBody, isEscByte, hx, hhi] at hwf
                | cons l1 t2 => cases t2 with
                  | nil => exfalso; simp [wfBody, isEscByte, hx, hhi] at hwf
                  | cons l2 t3 => cases t3 with
                    | nil => exfalso; simp [wfBody, isEscByte, hx, hhi] at hwf
                    | cons l3 rest3 =>
                        exfalso
                        exact absurd rfl (hfail l0 l1 l2 l3 rest3)
            · have hz1_lt : z1 < 0x80 := by
                have := hbound 1 (by simp only [List.length_cons]; omega)
                simpa using this
              have hz1' : UInt8.ofNat z1 ≠ (0x75 : UInt8) := by
                rw [← ofNat_75_lit]
                exact ofNat_ne (by omega) (by decide) hz1
              simp only [List.cons_append, bytesOf_cons, ofNat_5C_lit]
              exact scanCharsFrom_pair_noU off (UInt8.ofNat h0) (UInt8.ofNat h1)
                (UInt8.ofNat h2) (UInt8.ofNat h3) (UInt8.ofNat z1)
                (bytesOf (zs2 ++ 0x22 :: tail)) hi hxU hhi hz1'
      · have hz0_lt : z0 < 0x80 := by
          have := hbound 0 (by simp only [List.length_cons]; omega)
          simpa using this
        have hz0' : UInt8.ofNat z0 ≠ (0x5C : UInt8) := by
          rw [← ofNat_5C_lit]
          exact ofNat_ne (by omega) (by decide) hz0
        simp only [List.cons_append, bytesOf_cons]
        exact scanCharsFrom_pair_noEscape off (UInt8.ofNat h0) (UInt8.ofNat h1)
          (UInt8.ofNat h2) (UInt8.ofNat h3) (UInt8.ofNat z0)
          (bytesOf (zs ++ 0x22 :: tail)) hi hxU hhi hz0'

/-! ## Byte-view decompositions on a span -/

private theorem spanOk_body_lt {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) {k : Nat} (hk : k < close - (quote + 1)) :
    (bodyList doc quote close).getD k 0 < 0x80 := by
  obtain ⟨_, _, _, _, _, hascii⟩ := h
  rw [bodyList_getD hk]
  exact hascii k hk

private theorem bodyView_decomp {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) :
    (docView doc n).drop (quote + 1) =
      bytesOf (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1)) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  rw [docView, bytesOf_drop, hdecomp]

private theorem bodySpan_eq {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) :
    spanFrom (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1))
      (quote + 1) = some ((quote + 1) + (bodyList doc quote close).length) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hsa := hspanAt
  unfold spanAt at hsa
  have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
      (doc.take n).drop (quote + 1) := by
    rw [List.drop_take]
  rw [htake, hdecomp] at hsa
  have hsum : (quote + 1) + (close - (quote + 1)) = close := by omega
  rw [hbodyLen, hsum]
  exact hsa

/-! ## Byte-view reductions for the refusal shapes -/

private theorem bytesOf_esc (e : Nat) (rest1 tail : List Nat) :
    bytesOf ((0x5C :: e :: rest1) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: UInt8.ofNat e +: bytesOf (rest1 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C_lit]

private theorem bytesOf_u (h0 h1 h2 h3 : Nat) (rest2 tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +:
        UInt8.ofNat h2 +: UInt8.ofNat h3 +: bytesOf (rest2 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C_lit, ofNat_75_lit]

private theorem bytesOf_pair (h0 h1 h2 h3 l0 l1 l2 l3 : Nat)
    (rest3 tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
        0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +:
        UInt8.ofNat h2 +: UInt8.ofNat h3 +: (0x5C : UInt8) +: 0x75 +:
        UInt8.ofNat l0 +: UInt8.ofNat l1 +: UInt8.ofNat l2 +:
        UInt8.ofNat l3 +: bytesOf (rest3 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C_lit, ofNat_75_lit]

/-! ## The refusal correspondence -/

private theorem bodyVerdictFrom_scanCharsFrom_error_aux :
    ∀ (n : Nat) (body : List Nat), body.length = n →
      ∀ (tail : List Nat) (r : BodyReject) (o q : Nat),
        (∀ j, j < body.length → body.getD j 0 < 0x80) →
        BodyShape body → wfBody body →
        bodyVerdictFrom body q = some (r, o) →
        scanCharsFrom q (bytesOf (body ++ 0x22 :: tail)) = .error (r.toScanError o) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro body hlen tail r o q hbody hshape hwf h
    cases body with
    | nil => exact absurd h (by simp [bodyVerdictFrom])
    | cons hd tl =>
      by_cases hq : hd = 0x22
      · subst hq
        exact (BodyShape_quote hshape).elim
      · by_cases hs : hd = 0x5C
        · subst hs
          cases tl with
          | nil => exact (BodyShape_dangling hshape).elim
          | cons e r1 =>
            have hshape_r1 : BodyShape r1 := BodyShape_escape hshape
            have hbody_r1 : ∀ j, j < r1.length → r1.getD j 0 < 0x80 := by
              intro j hj
              have := hbody (j + 2) (by simp only [List.length_cons]; omega)
              simpa using this
            have he80 : e < 0x80 := by
              have := hbody 1 (by simp only [List.length_cons]; omega)
              simpa using this
            have he256 : e < 256 := by omega
            have hlt_r1 : r1.length < n := by
              simp only [List.length_cons] at hlen ⊢; omega
            cases hes : isEscByte e with
            | true =>
                have hwf_r1 : wfBody r1 := wfBody_esc hwf hes
                have ihres := ih r1.length hlt_r1 r1 rfl tail r o (q + 2)
                  hbody_r1 hshape_r1 hwf_r1 (by
                    have h' := h
                    rw [bodyVerdictFrom_simple e r1 q hes] at h'
                    exact h')
                obtain ⟨c, hv⟩ := (escVal_iff he80).mp hes
                have hnc : IsNoncharacter c = false := escVal_noncharacter hv
                rw [bytesOf_esc e r1 tail]
                rw [scanCharsFrom_escape q (UInt8.ofNat e) (bytesOf (r1 ++ 0x22 :: tail))
                  c hv]
                simp only [scanCons]
                rw [ihres]
                simp [okCons, hnc]
            | false =>
                by_cases heu : e = 0x75
                · subst heu
                  by_cases hshort : r1.length < 4
                  · exact absurd hwf (wfBody_uchar_short r1 hshort)
                  · cases r1 with
                    | nil => simp at hshort
                    | cons h0 t1 => cases t1 with
                      | nil => simp at hshort
                      | cons h1 t2 => cases t2 with
                        | nil => simp at hshort
                        | cons h2 t3 => cases t3 with
                          | nil => simp at hshort
                          | cons h3 rest2 =>
                            have hb2 : h0 < 0x80 := by
                              have := hbody 2 (by simp only [List.length_cons]; omega)
                              simpa using this
                            have hb3 : h1 < 0x80 := by
                              have := hbody 3 (by simp only [List.length_cons]; omega)
                              simpa using this
                            have hb4 : h2 < 0x80 := by
                              have := hbody 4 (by simp only [List.length_cons]; omega)
                              simpa using this
                            have hb5 : h3 < 0x80 := by
                              have := hbody 5 (by simp only [List.length_cons]; omega)
                              simpa using this
                            have hbody_rest2 : ∀ j, j < rest2.length →
                                rest2.getD j 0 < 0x80 := by
                              intro j hj
                              have := hbody (j + 6)
                                (by simp only [List.length_cons]; omega)
                              simpa using this
                            have hlt_rest2 : rest2.length < n := by
                              simp only [List.length_cons] at hlen ⊢; omega
                            cases hxc : hex4Nat h0 h1 h2 h3 with
                            | none => exact absurd hwf (wfBody_uchar_badHex hxc)
                            | some c =>
                              have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1)
                                  (UInt8.ofNat h2) (UInt8.ofNat h3) = some c :=
                                (hex4Nat_iff (fun x hx' => by
                                  simp at hx'
                                  rcases hx' with rfl | rfl | rfl | rfl
                                  · exact hb2
                                  · exact hb3
                                  · exact hb4
                                  · exact hb5)).mp hxc
                              have hshape_rest2 : BodyShape rest2 := by
                                obtain ⟨⟨ha22, ha5C⟩, ⟨hb22, hb5C⟩,
                                  ⟨hc22, hc5C⟩, ⟨hd22, hd5C⟩⟩ :=
                                  hex4Nat_digit_ne hxc
                                exact BodyShape_skip4 hshape_r1 ha22 ha5C hb22 hb5C
                                  hc22 hc5C hd22 hd5C
                              by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                              · by_cases hshape2 : ∃ l0 l1 l2 l3 rest3,
                                    rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hshape2
                                  have hl8 : l0 < 0x80 := by
                                    have := hbody 8
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hl9 : l1 < 0x80 := by
                                    have := hbody 9
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hl10 : l2 < 0x80 := by
                                    have := hbody 10
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hl11 : l3 < 0x80 := by
                                    have := hbody 11
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hbody_rest3 : ∀ j, j < rest3.length →
                                      rest3.getD j 0 < 0x80 := by
                                    intro j hj
                                    have := hbody (j + 12)
                                      (by simp only [List.length_cons]; omega)
                                    simpa using this
                                  have hlt_rest3 : rest3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  cases hy4 : hex4Nat l0 l1 l2 l3 with
                                  | none => exact absurd hwf (wfBody_pair_badHex hxc hhi hy4)
                                  | some lo =>
                                    have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                        (UInt8.ofNat l2) (UInt8.ofNat l3) = some lo :=
                                      (hex4Nat_iff (fun x hx' => by
                                        simp at hx'
                                        rcases hx' with rfl | rfl | rfl | rfl
                                        · exact hl8
                                        · exact hl9
                                        · exact hl10
                                        · exact hl11)).mp hy4
                                    by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                    · cases hnc : IsNoncharacter
                                          (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) with
                                      | true =>
                                          rw [bodyVerdictFrom_pair_noncharacter hxc hhi hy4
                                            hlo hnc] at h
                                          have hp : (r, o) = (.noncharacter, q) :=
                                            ((Option.some.injEq _ _).mp h).symm
                                          have hr : r = .noncharacter :=
                                            congrArg Prod.fst hp
                                          have ho : o = q := congrArg Prod.snd hp
                                          rw [hr, ho]
                                          rw [bytesOf_pair h0 h1 h2 h3 l0 l1 l2 l3
                                            rest3 tail]
                                          rw [scanCharsFrom_pair q (UInt8.ofNat h0)
                                            (UInt8.ofNat h1) (UInt8.ofNat h2)
                                            (UInt8.ofNat h3) (UInt8.ofNat l0)
                                            (UInt8.ofNat l1) (UInt8.ofNat l2)
                                            (UInt8.ofNat l3)
                                            (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                            (by decide) hxU hyU hhi hlo]
                                          simp only [scanCons]
                                          rw [okCons_nc hnc]
                                          rfl
                                      | false =>
                                          have hshape_rest3 : BodyShape rest3 := by
                                            obtain ⟨⟨la22, la5C⟩, ⟨lb22, lb5C⟩,
                                              ⟨lc22, lc5C⟩, ⟨ld22, ld5C⟩⟩ :=
                                              hex4Nat_digit_ne hy4
                                            exact BodyShape_skip4
                                              (BodyShape_escape hshape_rest2)
                                              la22 la5C lb22 lb5C lc22 lc5C ld22 ld5C
                                          have hwf_rest3 : wfBody rest3 :=
                                            wfBody_pair_ok hwf hxc hhi hy4 hlo hnc
                                          rw [bodyVerdictFrom_pair hxc hhi hy4 hlo hnc] at h
                                          have ihres := ih rest3.length hlt_rest3 rest3 rfl
                                            tail r o (q + 12) hbody_rest3 hshape_rest3
                                            hwf_rest3 h
                                          rw [bytesOf_pair h0 h1 h2 h3 l0 l1 l2 l3
                                            rest3 tail]
                                          rw [scanCharsFrom_pair q (UInt8.ofNat h0)
                                            (UInt8.ofNat h1) (UInt8.ofNat h2)
                                            (UInt8.ofNat h3) (UInt8.ofNat l0)
                                            (UInt8.ofNat l1) (UInt8.ofNat l2)
                                            (UInt8.ofNat l3)
                                            (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                            (by decide) hxU hyU hhi hlo]
                                          simp only [scanCons]
                                          rw [ihres]
                                          simp [okCons, hnc]
                                    · rw [bodyVerdictFrom_pair_badLow hxc hhi hy4 hlo] at h
                                      have hp : (r, o) = (.unpairedSurrogate, q) :=
                                        ((Option.some.injEq _ _).mp h).symm
                                      have hr : r = .unpairedSurrogate :=
                                        congrArg Prod.fst hp
                                      have ho : o = q := congrArg Prod.snd hp
                                      rw [hr, ho]
                                      rw [bytesOf_pair h0 h1 h2 h3 l0 l1 l2 l3
                                        rest3 tail]
                                      exact scanCharsFrom_pair_badLow q (UInt8.ofNat h0)
                                        (UInt8.ofNat h1) (UInt8.ofNat h2)
                                        (UInt8.ofNat h3) (UInt8.ofNat l0)
                                        (UInt8.ofNat l1) (UInt8.ofNat l2)
                                        (UInt8.ofNat l3)
                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                        hxU hhi hyU hlo
                                · have hfail : ∀ l0 l1 l2 l3 rest3,
                                      rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 := by
                                    intro l0 l1 l2 l3 rest3 heq
                                    exact hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩
                                  rw [bodyVerdictFrom_pair_fail hxc hhi hfail] at h
                                  have hp : (r, o) = (.unpairedSurrogate, q) :=
                                    ((Option.some.injEq _ _).mp h).symm
                                  have hr : r = .unpairedSurrogate :=
                                    congrArg Prod.fst hp
                                  have ho : o = q := congrArg Prod.snd hp
                                  rw [hr, ho]
                                  rw [bytesOf_u h0 h1 h2 h3 rest2 tail]
                                  exact scanCharsFrom_pair_nofull_wf q h0 h1 h2 h3 c hxc
                                    hxU hhi rest2 tail hbody_rest2 hwf hfail
                              · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                · rw [bodyVerdictFrom_uchar_low hxc hhi hlo] at h
                                  have hp : (r, o) = (.unpairedSurrogate, q) :=
                                    ((Option.some.injEq _ _).mp h).symm
                                  have hr : r = .unpairedSurrogate :=
                                    congrArg Prod.fst hp
                                  have ho : o = q := congrArg Prod.snd hp
                                  rw [hr, ho]
                                  rw [bytesOf_u h0 h1 h2 h3 rest2 tail]
                                  exact scanCharsFrom_uchar_low q (UInt8.ofNat h0)
                                    (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                    (bytesOf (rest2 ++ 0x22 :: tail)) c hxU hlo
                                · cases hnc : IsNoncharacter c with
                                  | true =>
                                      rw [bodyVerdictFrom_noncharacter hxc hhi hlo hnc] at h
                                      have hp : (r, o) = (.noncharacter, q) :=
                                        ((Option.some.injEq _ _).mp h).symm
                                      have hr : r = .noncharacter :=
                                        congrArg Prod.fst hp
                                      have ho : o = q := congrArg Prod.snd hp
                                      rw [hr, ho]
                                      rw [bytesOf_u h0 h1 h2 h3 rest2 tail]
                                      rw [scanCharsFrom_uchar q (UInt8.ofNat h0)
                                        (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                        (bytesOf (rest2 ++ 0x22 :: tail)) c (by decide)
                                        hxU hhi hlo]
                                      simp only [scanCons]
                                      rw [okCons_nc hnc]
                                      rfl
                                  | false =>
                                      have hwf_rest2 : wfBody rest2 :=
                                        wfBody_uchar_ok hwf hxc hhi hlo hnc
                                      rw [bodyVerdictFrom_uchar hxc hhi hlo hnc] at h
                                      have ihres := ih rest2.length hlt_rest2 rest2 rfl
                                        tail r o (q + 6) hbody_rest2 hshape_rest2
                                        hwf_rest2 h
                                      rw [bytesOf_u h0 h1 h2 h3 rest2 tail]
                                      rw [scanCharsFrom_uchar q (UInt8.ofNat h0)
                                        (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                        (bytesOf (rest2 ++ 0x22 :: tail)) c (by decide)
                                        hxU hhi hlo]
                                      simp only [scanCons]
                                      rw [ihres]
                                      simp [okCons, hnc]
                · rw [bodyVerdictFrom_escape_bad e r1 q hes heu] at h
                  have hp : (r, o) = (.badEscape, q) :=
                    ((Option.some.injEq _ _).mp h).symm
                  have hr : r = .badEscape := congrArg Prod.fst hp
                  have ho : o = q := congrArg Prod.snd hp
                  rw [hr, ho]
                  rw [bytesOf_esc e r1 tail]
                  exact scanCharsFrom_escape_bad q (UInt8.ofNat e)
                    (bytesOf (r1 ++ 0x22 :: tail)) (escVal_none he80 hes) (by
                      rw [← ofNat_75_lit]
                      exact ofNat_ne (by omega) (by decide) heu)
        · by_cases hc : hd < 0x20
          · rw [bodyVerdictFrom_control hd tl q hc] at h
            have hp : (r, o) = (.controlCharacter, q) :=
              ((Option.some.injEq _ _).mp h).symm
            have hr : r = .controlCharacter := congrArg Prod.fst hp
            have ho : o = q := congrArg Prod.snd hp
            rw [hr, ho]
            have hdlt : hd < 0x80 := hbody 0 (by simp only [List.length_cons]; omega)
            have hd256 : hd < 256 := by omega
            simp only [List.cons_append, bytesOf_cons]
            exact scanCharsFrom_control q (UInt8.ofNat hd) (bytesOf (tl ++ 0x22 :: tail))
              (by rw [ofNat_toNat hd256]; exact hdlt)
              (by rw [ofNat_toNat hd256]; omega)
          · have hdlt : hd < 0x80 := hbody 0 (by simp only [List.length_cons]; omega)
            have hd256 : hd < 256 := by omega
            have hbody_tl : ∀ j, j < tl.length → tl.getD j 0 < 0x80 := by
              intro j hj
              have := hbody (j + 1) (by simp only [List.length_cons]; omega)
              simpa using this
            have hshape_tl : BodyShape tl := BodyShape_ordinary hshape hq hs
            have hwf_tl : wfBody tl := wfBody_ordinary hwf hc hs
            have hlt_tl : tl.length < n := by
              simp only [List.length_cons] at hlen ⊢; omega
            rw [bodyVerdictFrom_ascii hd tl q hc hs] at h
            have ihres := ih tl.length hlt_tl tl rfl tail r o (q + 1)
              hbody_tl hshape_tl hwf_tl h
            have hnc : IsNoncharacter hd = false := noncharacter_of_lt hdlt
            simp only [List.cons_append, bytesOf_cons]
            rw [scanCharsFrom_ascii q (UInt8.ofNat hd) (bytesOf (tl ++ 0x22 :: tail))
              (by rw [← ofNat_22_lit]; exact ofNat_ne (by omega) (by decide) hq)
              (by rw [← ofNat_5C_lit]; exact ofNat_ne (by omega) (by decide) hs)
              (ofNat_lt_80 hdlt)
              (by rw [ofNat_toNat hd256]; omega)]
            simp only [scanCons]
            rw [ofNat_toNat hd256]
            rw [ihres]
            simp [okCons, hnc]

private theorem bodyVerdictFrom_scanCharsFrom_error {body tail : List Nat}
    {r : BodyReject} {o q : Nat}
    (hbody : ∀ j, j < body.length → body.getD j 0 < 0x80)
    (hshape : BodyShape body) (hwf : wfBody body)
    (h : bodyVerdictFrom body q = some (r, o)) :
    scanCharsFrom q (bytesOf (body ++ 0x22 :: tail)) = .error (r.toScanError o) :=
  bodyVerdictFrom_scanCharsFrom_error_aux body.length body rfl tail r o q
    hbody hshape hwf h

/-! ## The refusal-shape theorem -/

theorem bodyVerdict_refusal_shape
    {doc : List Nat} {n quote close : Nat}
    (hspan : SpanOk doc n quote close)
    (hwf : WellFormedEscapes doc quote close)
    {r : BodyReject} {off : Nat}
    (h : bodyVerdict doc quote close = some (r, off)) :
    ∃ e : ScanError,
      scanCharsEnd (docView doc n) (quote + 1) 0 = .error e ∧
      r.toLoadsReason = (bodyErr doc n e quote).1 ∧
      off = (bodyErr doc n e quote).2 := by
  have hspanKeep := hspan
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := hspan
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hbody : ∀ j, j < (bodyList doc quote close).length →
      (bodyList doc quote close).getD j 0 < 0x80 := by
    intro j hj
    exact spanOk_body_lt hspanKeep (by omega)
  have hshape := bodyShape_of_span (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) (bodySpan_eq hspanKeep)
  have hview := bodyView_decomp (doc := doc) (n := n) (quote := quote) (close := close) hspanKeep
  have h0 : bodyVerdictFrom (bodyList doc quote close) (quote + 1) = some (r, off) := h
  obtain ⟨o0, hzero, hoff⟩ := bodyVerdictFrom_add_some h0
  have hcore := bodyVerdictFrom_scanCharsFrom_error (tail := (doc.take n).drop (close + 1))
    hbody hshape hwf hzero
  have hsc : scanCharsEnd (docView doc n) (quote + 1) 0 = .error (r.toScanError o0) := by
    rw [scanCharsEnd_error, hview]
    exact hcore
  refine ⟨r.toScanError o0, hsc, ?_, ?_⟩
  · rw [bodyErr_toScanError]
  · rw [bodyErr_toScanError]
    exact hoff

/-! ## The divergent refusal rows -/

theorem divergence_uchar_badHex
    {doc : List Nat} {n quote close : Nat} {h0 h1 h2 h3 : Nat} {rest : List Nat}
    (hspan : SpanOk doc n quote close)
    (hx : hex4Nat h0 h1 h2 h3 = none)
    (hr : bodyList doc quote close = 0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) :
    bodyVerdict doc quote close = some (.badEscape, quote + 1) ∧
    scanCharsEnd (docView doc n) (quote + 1) 0 = .error (.badEscape 2) ∧
    bodyErr doc n (.badEscape 2) quote = (.badEscape, quote + 3) ∧
    ¬ WellFormedEscapes doc quote close := by
  have hspanKeep := hspan
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := hspan
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hrlen : (bodyList doc quote close).length = 6 + rest.length := by
    rw [hr]; simp only [List.length_cons]; omega
  have h0lt : h0 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 2) (by omega)
    rw [hr] at this
    simpa using this
  have h1lt : h1 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 3) (by omega)
    rw [hr] at this
    simpa using this
  have h2lt : h2 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 4) (by omega)
    rw [hr] at this
    simpa using this
  have h3lt : h3 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 5) (by omega)
    rw [hr] at this
    simpa using this
  have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1) (UInt8.ofNat h2)
      (UInt8.ofNat h3) = none := hex4Nat_none h0lt h1lt h2lt h3lt hx
  have hview := bodyView_decomp (doc := doc) (n := n) (quote := quote) (close := close) hspanKeep
  have hbytes : bytesOf (bodyList doc quote close ++ 0x22 ::
      (doc.take n).drop (close + 1)) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +:
        UInt8.ofNat h2 +: UInt8.ofNat h3 +:
        bytesOf (rest ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [hr]
    exact bytesOf_u h0 h1 h2 h3 rest ((doc.take n).drop (close + 1))
  have hsc : scanCharsEnd (docView doc n) (quote + 1) 0 = .error (.badEscape 2) := by
    rw [scanCharsEnd_error, hview, hbytes]
    exact scanCharsFrom_uchar_badHex 0 (UInt8.ofNat h0) (UInt8.ofNat h1)
      (UInt8.ofNat h2) (UInt8.ofNat h3)
      (bytesOf (rest ++ 0x22 :: (doc.take n).drop (close + 1))) hxU
  refine ⟨?_, hsc, ?_, ?_⟩
  · unfold bodyVerdict
    rw [hr]
    exact bodyVerdictFrom_uchar_badHex hx
  · rfl
  · unfold WellFormedEscapes
    rw [hr]
    exact wfBody_uchar_badHex hx

theorem divergence_pair_badHex
    {doc : List Nat} {n quote close : Nat} {hi : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest : List Nat}
    (hspan : SpanOk doc n quote close)
    (hx : hex4Nat h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hy : hex4Nat l0 l1 l2 l3 = none)
    (hr : bodyList doc quote close =
      0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest) :
    bodyVerdict doc quote close = some (.unpairedSurrogate, quote + 1) ∧
    scanCharsEnd (docView doc n) (quote + 1) 0 = .error (.badEscape 8) ∧
    bodyErr doc n (.badEscape 8) quote = (.badEscape, quote + 9) ∧
    ¬ WellFormedEscapes doc quote close := by
  have hspanKeep := hspan
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := hspan
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hrlen : (bodyList doc quote close).length = 12 + rest.length := by
    rw [hr]; simp only [List.length_cons]; omega
  have h0lt : h0 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 2) (by omega)
    rw [hr] at this; simpa using this
  have h1lt : h1 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 3) (by omega)
    rw [hr] at this; simpa using this
  have h2lt : h2 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 4) (by omega)
    rw [hr] at this; simpa using this
  have h3lt : h3 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 5) (by omega)
    rw [hr] at this; simpa using this
  have l0lt : l0 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 8) (by omega)
    rw [hr] at this; simpa using this
  have l1lt : l1 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 9) (by omega)
    rw [hr] at this; simpa using this
  have l2lt : l2 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 10) (by omega)
    rw [hr] at this; simpa using this
  have l3lt : l3 < 0x80 := by
    have := spanOk_body_lt hspanKeep (k := 11) (by omega)
    rw [hr] at this; simpa using this
  have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1) (UInt8.ofNat h2)
      (UInt8.ofNat h3) = some hi :=
    (hex4Nat_iff (fun x hx' => by
      simp at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact h0lt
      · exact h1lt
      · exact h2lt
      · exact h3lt)).mp hx
  have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1) (UInt8.ofNat l2)
      (UInt8.ofNat l3) = none := hex4Nat_none l0lt l1lt l2lt l3lt hy
  have hview := bodyView_decomp (doc := doc) (n := n) (quote := quote) (close := close) hspanKeep
  have hbytes : bytesOf (bodyList doc quote close ++ 0x22 ::
      (doc.take n).drop (close + 1)) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +:
        UInt8.ofNat h2 +: UInt8.ofNat h3 +: (0x5C : UInt8) +: 0x75 +:
        UInt8.ofNat l0 +: UInt8.ofNat l1 +: UInt8.ofNat l2 +:
        UInt8.ofNat l3 +:
        bytesOf (rest ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [hr]
    exact bytesOf_pair h0 h1 h2 h3 l0 l1 l2 l3 rest
      ((doc.take n).drop (close + 1))
  have hsc : scanCharsEnd (docView doc n) (quote + 1) 0 = .error (.badEscape 8) := by
    rw [scanCharsEnd_error, hview, hbytes]
    exact scanCharsFrom_pair_badHex 0 (UInt8.ofNat h0) (UInt8.ofNat h1)
      (UInt8.ofNat h2) (UInt8.ofNat h3) (UInt8.ofNat l0) (UInt8.ofNat l1)
      (UInt8.ofNat l2) (UInt8.ofNat l3)
      (bytesOf (rest ++ 0x22 :: (doc.take n).drop (close + 1))) hi hxU hhi hyU
  refine ⟨?_, hsc, ?_, ?_⟩
  · unfold bodyVerdict
    rw [hr]
    exact bodyVerdictFrom_pair_badHex hx hhi hy
  · rfl
  · unfold WellFormedEscapes
    rw [hr]
    exact wfBody_pair_badHex hx hhi hy

/-! ## Kernel-checked witnesses -/

example : WellFormedEscapes [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 := by
  simp [WellFormedEscapes, bodyList, wfBody, isEscByte]

example : ¬ WellFormedEscapes
    [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 7 := by
  simp [WellFormedEscapes, bodyList, wfBody, isEscByte, hex4Nat, hexVal]

example : bodyVerdict
    [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 7 =
      some (.badEscape, 1) := by decide

example : bodyErr [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8
    (.badEscape 2) 0 = (.badEscape, 3) := by decide

example : (scanCharsEnd
    (docView [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8) 1 0).isOk =
      false := by decide

example : (match scanCharsEnd
    (docView [0x22, 0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 8) 1 0 with
      | .error e => some e
      | .ok _ => none) = some (.badEscape 2) := by decide

example : (scanCharsEnd
    (docView
      [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
        0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 14) 1 0).isOk = false := by decide

example : (match scanCharsEnd
    (docView
      [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
        0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 14) 1 0 with
      | .error e => some e
      | .ok _ => none) = some (.badEscape 8) := by decide

example : ¬ WellFormedEscapes
    [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44,
      0x5C, 0x75, 0x31, 0x32, 0x47, 0x34, 0x22] 0 13 := by
  simp [WellFormedEscapes, bodyList, wfBody, isEscByte, hex4Nat, hexVal]

#print axioms bodyVerdict_refusal_shape
#print axioms divergence_uchar_badHex
#print axioms divergence_pair_badHex

end Zjson.ParserProof.StringBody
