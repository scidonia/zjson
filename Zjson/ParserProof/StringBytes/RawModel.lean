/-
# The tape model's body verdict on the raw span domain

`ModelFull.bodyVerdict` and `StringBody.bodyVerdict` are the same decision up to
the reason vocabulary: both treat every byte at or above `0x20` that is not the
backslash as ordinary, both read the same escape and `\u` windows, and both use
the same noncharacter test. The only difference is the result type — the model
reports a `LoadsReason`, the validator a `BodyReject` — so the equality maps the
validator's reason through `BodyReject.toLoadsReason`.

`RawSpanOk` is exactly the domain this holds on: the span fits the prefix, the
opening byte is the quote, and every covered byte is below `256`. No ASCII
conjunct is used; the raw bytes above `0x7F` are ordinary to both decisions.
-/
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.ReferenceFull.BodyBridge

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON
open Zjson.ParserProof.Core

/-! ## Alignment helpers

`ReferenceFull.bodyScan_none_iff_aux` and the three alignment lemmas below it are
private in the read-only bridge, so they are re-declared here. The alignment
lemmas are restated with their original statements; the scan equality is the
pair-valued form the raw oracle consumes. -/

/-- The model's simple-escape test is the validator's escape-byte test. -/
private theorem simpleEscape_eq_isEscByte (c : Nat) :
    ModelFull.simpleEscape c = StringBody.isEscByte c := by
  simp [ModelFull.simpleEscape, StringBody.isEscByte, Bool.or_assoc]

/-- The model's noncharacter test is the reference's. -/
private theorem isNonchar_eq (cp : Nat) :
    ModelFull.isNonchar cp = LeanLLVM.JSON.IsNoncharacter cp := by
  simp [ModelFull.isNonchar, LeanLLVM.JSON.IsNoncharacter, Bool.or_assoc]

/-- Four document bytes below the two hex-digit readers. -/
private theorem hex4_eq_hex4Nat (doc : List Nat) (p a b c d : Nat)
    (h0 : (doc[p]?).getD 0 = a) (h1 : (doc[p + 1]?).getD 0 = b)
    (h2 : (doc[p + 2]?).getD 0 = c) (h3 : (doc[p + 3]?).getD 0 = d) :
    ModelFull.hex4 doc p = StringBody.hex4Nat a b c d := by
  have hv : ∀ x, ModelFull.hexVal x = StringBody.hexVal x := fun x => rfl
  unfold ModelFull.hex4 StringBody.hex4Nat
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [h0, h1, h2, h3]
  simp only [hv]
  cases StringBody.hexVal a <;> cases StringBody.hexVal b <;>
    cases StringBody.hexVal c <;> cases StringBody.hexVal d <;> rfl

/-! ## The scan equality -/

/-- **The model scan is the validator's, reason and offset included.** The model
scan is driven by the closing position and a fuel that is at least the body's
length; the validator is structural on the body list. Agreeing byte for byte on
the first `l.length` positions from `pos`, the two decisions coincide, with the
validator's reason mapped into the load-reason vocabulary. -/
theorem bodyScan_eq_map_bodyVerdictFrom_aux (doc : List Nat) (close : Nat) :
    ∀ (n : Nat) (l : List Nat), l.length ≤ n →
      ∀ (pos fuel : Nat), pos + l.length = close →
        (∀ k, k < l.length → doc.getD (pos + k) 0 = l.getD k 0) →
        l.length ≤ fuel →
        ModelFull.bodyScan doc close fuel pos =
          (StringBody.bodyVerdictFrom l pos).map
            (fun (r, o) => (r.toLoadsReason, o)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hln pos fuel hlen hbytes hfuel
    cases l with
    | nil =>
        have hcl : close ≤ pos := by
          have h := hlen
          simp at h
          omega
        have hverdict : StringBody.bodyVerdictFrom ([] : List Nat) pos = none :=
          StringBody.bodyVerdictFrom.eq_1 pos
        rw [hverdict]
        cases fuel with
        | zero => rfl
        | succ f => simp [ModelFull.bodyScan, hcl]
    | cons b rest =>
        have hcl : close = pos + (rest.length + 1) := by
          have h := hlen
          simp only [List.length_cons] at h
          omega
        have hclpos : ¬ close ≤ pos := by omega
        have hb : (doc[pos]?).getD 0 = b := by
          simpa using hbytes 0 (by simp)
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hfuel' : rest.length ≤ f := by
          simp only [List.length_cons] at hfuel
          omega
        by_cases hlt : b < 0x20
        · have hscan : ModelFull.bodyScan doc close (f + 1) pos =
              some (.controlCharacter, pos) := by
            simp [ModelFull.bodyScan, hb, hclpos, hlt]
          have hverdict : StringBody.bodyVerdictFrom (b :: rest) pos =
              some (.controlCharacter, pos) :=
            StringBody.bodyVerdictFrom_control b rest pos hlt
          rw [hscan, hverdict]
          rfl
        · by_cases hbs : b = 0x5C
          · subst hbs
            cases rest with
            | nil =>
                have hnext : close ≤ pos + 1 := by
                  have hcl' : close = pos + 1 := by simpa using hcl
                  omega
                have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                    some (.badEscape, pos) := by
                  simp [ModelFull.bodyScan, hb, hclpos, hnext]
                have hverdict : StringBody.bodyVerdictFrom (0x5C :: []) pos =
                    some (.badEscape, pos) := by
                  rw [StringBody.bodyVerdictFrom.eq_2]
                  simp
                rw [hscan, hverdict]
                rfl
            | cons e rest1 =>
                have hcl1 : close = pos + (rest1.length + 2) := by
                  have h := hcl
                  simp only [List.length_cons] at h
                  omega
                have he : (doc[pos + 1]?).getD 0 = e := by
                  have h := hbytes 1 (by simp only [List.length_cons]; omega)
                  simpa using h
                have hnext : ¬ close ≤ pos + 1 := by omega
                have hlen_rest1 : rest1.length ≤ f := by
                  simp only [List.length_cons] at hfuel'
                  omega
                by_cases hesc : StringBody.isEscByte e = true
                · have hescm : ModelFull.simpleEscape e = true := by
                    rw [simpleEscape_eq_isEscByte]; exact hesc
                  have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                      ModelFull.bodyScan doc close f (pos + 2) := by
                    simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm]
                  have hverdict : StringBody.bodyVerdictFrom (0x5C :: e :: rest1) pos =
                      StringBody.bodyVerdictFrom rest1 (pos + 2) :=
                    StringBody.bodyVerdictFrom_simple e rest1 pos hesc
                  rw [hscan, hverdict]
                  refine ih rest1.length (by omega) rest1 (by omega) (pos + 2) f
                    (by omega) ?_ (by omega)
                  intro k hk
                  have h := hbytes (k + 2) (by simp only [List.length_cons]; omega)
                  have hidx : pos + (k + 2) = pos + 2 + k := by omega
                  rw [hidx] at h
                  simpa [List.getD_cons_succ] using h
                · have hesc' : StringBody.isEscByte e = false := by simpa using hesc
                  have hescm' : ModelFull.simpleEscape e = false := by
                    rw [simpleEscape_eq_isEscByte]; exact hesc'
                  by_cases hu : e = 0x75
                  · subst hu
                    by_cases hshort : close < pos + 6
                    · have hr1 : rest1.length < 4 := by omega
                      have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                          some (.badEscape, pos) := by
                        simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm', hshort]
                      have hverdict : StringBody.bodyVerdictFrom (0x5C :: 0x75 :: rest1) pos =
                          some (.badEscape, pos) :=
                        StringBody.bodyVerdictFrom_uchar_ended rest1 pos hr1
                      rw [hscan, hverdict]
                      rfl
                    · have hr1 : 4 ≤ rest1.length := by omega
                      obtain ⟨h0, h1, h2, h3, rest2, rfl⟩ :
                          ∃ h0 h1 h2 h3 rest2,
                            rest1 = h0 :: h1 :: h2 :: h3 :: rest2 := by
                        cases rest1 with
                        | nil => exact absurd hr1 (by simp)
                        | cons h0 r1 =>
                          cases r1 with
                          | nil => exact absurd hr1 (by simp)
                          | cons h1 r2 =>
                            cases r2 with
                            | nil => exact absurd hr1 (by simp)
                            | cons h2 r3 =>
                              cases r3 with
                              | nil => exact absurd hr1 (by simp)
                              | cons h3 rest2 => exact ⟨h0, h1, h2, h3, rest2, rfl⟩
                      have hcl2 : close = pos + (rest2.length + 6) := by
                        have h := hcl1
                        simp only [List.length_cons] at h
                        omega
                      have hh0 : (doc[pos + 2]?).getD 0 = h0 := by
                        have h := hbytes 2 (by simp only [List.length_cons]; omega)
                        simpa using h
                      have hh1 : (doc[pos + 3]?).getD 0 = h1 := by
                        have h := hbytes 3 (by simp only [List.length_cons]; omega)
                        simpa using h
                      have hh2 : (doc[pos + 4]?).getD 0 = h2 := by
                        have h := hbytes 4 (by simp only [List.length_cons]; omega)
                        simpa using h
                      have hh3 : (doc[pos + 5]?).getD 0 = h3 := by
                        have h := hbytes 5 (by simp only [List.length_cons]; omega)
                        simpa using h
                      have hx0 : ModelFull.hex4 doc (pos + 2) =
                          StringBody.hex4Nat h0 h1 h2 h3 :=
                        hex4_eq_hex4Nat doc (pos + 2) h0 h1 h2 h3 hh0 hh1 hh2 hh3
                      cases hx : StringBody.hex4Nat h0 h1 h2 h3 with
                      | none =>
                          have hm : ModelFull.hex4 doc (pos + 2) = none := by
                            rw [hx0]; exact hx
                          have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                              some (.badEscape, pos) := by
                            simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                              hshort, hm]
                          have hverdict : StringBody.bodyVerdictFrom
                              (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                              some (.badEscape, pos) :=
                            StringBody.bodyVerdictFrom_uchar_badHex hx
                          rw [hscan, hverdict]
                          rfl
                      | some cp =>
                          have hm : ModelFull.hex4 doc (pos + 2) = some cp := by
                            rw [hx0]; exact hx
                          by_cases hhi : 0xD800 ≤ cp ∧ cp ≤ 0xDBFF
                          · by_cases huni : pos + 12 ≤ close ∧
                                (doc[pos + 6]?).getD 0 = 0x5C ∧
                                (doc[pos + 7]?).getD 0 = 0x75
                            · have hunilen := huni.1
                              have huni1 := huni.2.1
                              have huni2 := huni.2.2
                              have hr2 : 6 ≤ rest2.length := by omega
                              have hr0 : rest2.getD 0 0 = 0x5C := by
                                have h := hbytes 6 (by simp only [List.length_cons]; omega)
                                have h6 : (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                    rest2).getD 6 0 = rest2.getD 0 0 := by
                                  simp [List.getD_cons_succ]
                                rw [h6] at h
                                rw [List.getD_eq_getElem?_getD] at h
                                rw [huni1] at h
                                exact h.symm
                              have hr1 : rest2.getD 1 0 = 0x75 := by
                                have h := hbytes 7 (by simp only [List.length_cons]; omega)
                                have h7 : (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                    rest2).getD 7 0 = rest2.getD 1 0 := by
                                  simp [List.getD_cons_succ]
                                rw [h7] at h
                                rw [List.getD_eq_getElem?_getD] at h
                                rw [huni2] at h
                                exact h.symm
                              obtain ⟨z0, z1, l0, l1, l2, l3, rest3, rfl⟩ :
                                  ∃ z0 z1 l0 l1 l2 l3 rest3,
                                    rest2 = z0 :: z1 :: l0 :: l1 :: l2 :: l3 :: rest3 := by
                                cases rest2 with
                                | nil => exact absurd hr2 (by simp)
                                | cons z0 r1 =>
                                  cases r1 with
                                  | nil => exact absurd hr2 (by simp)
                                  | cons z1 r2' =>
                                    cases r2' with
                                    | nil => exact absurd hr2 (by simp)
                                    | cons l0 r3 =>
                                      cases r3 with
                                      | nil => exact absurd hr2 (by simp)
                                      | cons l1 r4 =>
                                        cases r4 with
                                        | nil => exact absurd hr2 (by simp)
                                        | cons l2 r5 =>
                                          cases r5 with
                                          | nil => exact absurd hr2 (by simp)
                                          | cons l3 rest3 => exact ⟨z0, z1, l0, l1, l2, l3, rest3, rfl⟩
                              have hz0 : z0 = 0x5C := by simpa using hr0
                              have hz1 : z1 = 0x75 := by simpa using hr1
                              subst hz0
                              subst hz1
                              have hcl3 : close = pos + (rest3.length + 12) := by
                                have h := hcl2
                                simp only [List.length_cons] at h
                                omega
                              have hl0 : (doc[pos + 8]?).getD 0 = l0 := by
                                have h := hbytes 8 (by simp only [List.length_cons]; omega)
                                simpa using h
                              have hl1 : (doc[pos + 9]?).getD 0 = l1 := by
                                have h := hbytes 9 (by simp only [List.length_cons]; omega)
                                simpa using h
                              have hl2 : (doc[pos + 10]?).getD 0 = l2 := by
                                have h := hbytes 10 (by simp only [List.length_cons]; omega)
                                simpa using h
                              have hl3 : (doc[pos + 11]?).getD 0 = l3 := by
                                have h := hbytes 11 (by simp only [List.length_cons]; omega)
                                simpa using h
                              have hy0 : ModelFull.hex4 doc (pos + 8) =
                                  StringBody.hex4Nat l0 l1 l2 l3 :=
                                hex4_eq_hex4Nat doc (pos + 8) l0 l1 l2 l3 hl0 hl1 hl2 hl3
                              cases hy : StringBody.hex4Nat l0 l1 l2 l3 with
                              | none =>
                                  have hmn : ModelFull.hex4 doc (pos + 8) = none := by
                                    rw [hy0]; exact hy
                                  have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                      some (.unpairedSurrogate, pos) := by
                                    simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                      hshort, hm, hhi, huni, hmn]
                                  have hverdict : StringBody.bodyVerdictFrom
                                      (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                        0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
                                      some (.unpairedSurrogate, pos) :=
                                    StringBody.bodyVerdictFrom_pair_badHex hx hhi hy
                                  rw [hscan, hverdict]
                                  rfl
                              | some lo =>
                                  have hmn : ModelFull.hex4 doc (pos + 8) = some lo := by
                                    rw [hy0]; exact hy
                                  by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                  · by_cases hnc : ModelFull.isNonchar
                                        (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = true
                                    · have hncr : LeanLLVM.JSON.IsNoncharacter
                                          (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = true := by
                                        rw [← isNonchar_eq]; exact hnc
                                      have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                          some (.noncharacter, pos) := by
                                        simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                          hshort, hm, hhi, huni, hmn, hlo, hnc]
                                      have hverdict : StringBody.bodyVerdictFrom
                                          (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                            0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
                                          some (.noncharacter, pos) :=
                                        StringBody.bodyVerdictFrom_pair_noncharacter hx hhi hy hlo hncr
                                      rw [hscan, hverdict]
                                      rfl
                                    · have hnc' : ModelFull.isNonchar
                                          (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = false := by
                                        simpa using hnc
                                      have hncr : LeanLLVM.JSON.IsNoncharacter
                                          (0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) = false := by
                                        rw [← isNonchar_eq]; exact hnc'
                                      have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                          ModelFull.bodyScan doc close f (pos + 12) := by
                                        simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                          hshort, hm, hhi, huni, hmn, hlo, hnc]
                                      have hverdict : StringBody.bodyVerdictFrom
                                          (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                            0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
                                          StringBody.bodyVerdictFrom rest3 (pos + 12) :=
                                        StringBody.bodyVerdictFrom_pair hx hhi hy hlo hncr
                                      rw [hscan, hverdict]
                                      refine ih rest3.length (by omega) rest3 (by omega)
                                        (pos + 12) f (by omega) ?_ (by omega)
                                      intro k hk
                                      have h := hbytes (k + 12)
                                        (by simp only [List.length_cons]; omega)
                                      have hidx : pos + (k + 12) = pos + 12 + k := by omega
                                      rw [hidx] at h
                                      simpa [List.getD_cons_succ] using h
                                  · have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                        some (.unpairedSurrogate, pos) := by
                                      simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                        hshort, hm, hhi, huni, hmn, hlo]
                                    have hverdict : StringBody.bodyVerdictFrom
                                        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) pos =
                                        some (.unpairedSurrogate, pos) :=
                                      StringBody.bodyVerdictFrom_pair_badLow hx hhi hy hlo
                                    rw [hscan, hverdict]
                                    rfl
                            · -- no joined pair: both refuse at the high surrogate
                              have hnotshape : ¬ ∃ l0 l1 l2 l3 rest3,
                                  rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 := by
                                rintro ⟨l0, l1, l2, l3, rest3, rfl⟩
                                apply huni
                                refine ⟨?_, ?_, ?_⟩
                                · have h := hcl2
                                  simp only [List.length_cons] at h
                                  omega
                                · have h := hbytes 6 (by simp only [List.length_cons]; omega)
                                  have h6 : (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                      0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3).getD 6 0 =
                                      0x5C := by
                                    simp [List.getD_cons_succ]
                                  rw [h6] at h
                                  rw [List.getD_eq_getElem?_getD] at h
                                  exact h
                                · have h := hbytes 7 (by simp only [List.length_cons]; omega)
                                  have h7 : (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
                                      0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3).getD 7 0 =
                                      0x75 := by
                                    simp [List.getD_cons_succ]
                                  rw [h7] at h
                                  rw [List.getD_eq_getElem?_getD] at h
                                  exact h
                              have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                  rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                fun l0 l1 l2 l3 rest3 heq => hnotshape ⟨l0, l1, l2, l3, rest3, heq⟩
                              have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                  some (.unpairedSurrogate, pos) := by
                                simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                  hshort, hm, hhi, huni]
                              have hverdict : StringBody.bodyVerdictFrom
                                  (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                  some (.unpairedSurrogate, pos) :=
                                StringBody.bodyVerdictFrom_pair_fail hx hhi hfail
                              rw [hscan, hverdict]
                              rfl
                          · by_cases hlo : 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF
                            · have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                  some (.unpairedSurrogate, pos) := by
                                simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                  hshort, hm, hhi, hlo]
                              have hverdict : StringBody.bodyVerdictFrom
                                  (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                  some (.unpairedSurrogate, pos) :=
                                StringBody.bodyVerdictFrom_uchar_low hx hhi hlo
                              rw [hscan, hverdict]
                              rfl
                            · by_cases hnc : ModelFull.isNonchar cp = true
                              · have hncr : LeanLLVM.JSON.IsNoncharacter cp = true := by
                                  rw [← isNonchar_eq]; exact hnc
                                have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                    some (.noncharacter, pos) := by
                                  simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                    hshort, hm, hhi, hlo, hnc]
                                have hverdict : StringBody.bodyVerdictFrom
                                    (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                    some (.noncharacter, pos) :=
                                  StringBody.bodyVerdictFrom_noncharacter hx hhi hlo hncr
                                rw [hscan, hverdict]
                                rfl
                              · have hnc' : ModelFull.isNonchar cp = false := by
                                  simpa using hnc
                                have hncr : LeanLLVM.JSON.IsNoncharacter cp = false := by
                                  rw [← isNonchar_eq]; exact hnc'
                                have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                    ModelFull.bodyScan doc close f (pos + 6) := by
                                  simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                    hshort, hm, hhi, hlo, hnc]
                                have hverdict : StringBody.bodyVerdictFrom
                                    (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                    StringBody.bodyVerdictFrom rest2 (pos + 6) :=
                                  StringBody.bodyVerdictFrom_uchar hx hhi hlo hncr
                                rw [hscan, hverdict]
                                refine ih rest2.length (by omega) rest2 (by omega) (pos + 6) f
                                  (by omega) ?_ (by omega)
                                intro k hk
                                have h := hbytes (k + 6) (by simp only [List.length_cons]; omega)
                                have hidx : pos + (k + 6) = pos + 6 + k := by omega
                                rw [hidx] at h
                                simpa [List.getD_cons_succ] using h
                  · -- the second byte is neither an escape nor `u`
                    have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                        some (.badEscape, pos) := by
                      simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm', hu]
                    have hverdict : StringBody.bodyVerdictFrom (0x5C :: e :: rest1) pos =
                        some (.badEscape, pos) :=
                      StringBody.bodyVerdictFrom_escape_bad e rest1 pos hesc' hu
                    rw [hscan, hverdict]
                    rfl
          · -- an ordinary byte advances both scans
            have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                ModelFull.bodyScan doc close f (pos + 1) := by
              simp [ModelFull.bodyScan, hb, hclpos, hlt, hbs]
            have hverdict : StringBody.bodyVerdictFrom (b :: rest) pos =
                StringBody.bodyVerdictFrom rest (pos + 1) :=
              StringBody.bodyVerdictFrom_ascii b rest pos hlt hbs
            rw [hscan, hverdict]
            refine ih rest.length (by omega) rest (by omega) (pos + 1) f
              (by omega) ?_ (by omega)
            intro k hk
            have h := hbytes (k + 1) (by simp only [List.length_cons]; omega)
            have hidx : pos + (k + 1) = pos + 1 + k := by omega
            rw [hidx] at h
            simpa [List.getD_cons_succ] using h

/-! ## The span theorem -/

/-- **On a raw span the model's body verdict is the validator's**, with the
reason mapped into the load-reason vocabulary. No ASCII hypothesis: the bytes at
or above `0x7F` are ordinary to both decisions. -/
theorem model_bodyVerdict_eq_map_stringBody_of_rawSpanOk
    {doc : List Nat} {n quote close : Nat} (h : RawSpanOk doc n quote close) :
    ModelFull.bodyVerdict doc quote close =
      (StringBody.bodyVerdict doc quote close).map
        (fun (r, o) => (r.toLoadsReason, o)) := by
  obtain ⟨-, -, hclosen, hlen, -⟩ := h
  have hblen : (StringBody.bodyList doc quote close).length = close - (quote + 1) :=
    StringBody.bodyList_length hclosen hlen
  unfold ModelFull.bodyVerdict StringBody.bodyVerdict
  by_cases hc : close ≤ quote + 1
  · rw [if_pos hc]
    have hnil : StringBody.bodyList doc quote close = [] := by
      unfold StringBody.bodyList
      have h0 : close - (quote + 1) = 0 := by omega
      rw [h0]
      simp
    rw [hnil]
    rfl
  · rw [if_neg hc]
    exact bodyScan_eq_map_bodyVerdictFrom_aux doc close
      (StringBody.bodyList doc quote close).length
      (StringBody.bodyList doc quote close) (Nat.le_refl _) (quote + 1)
      (close - (quote + 1)) (by rw [hblen]; omega)
      (fun k hk => by
        have hk' : k < close - (quote + 1) := by
          have h := hk
          rw [hblen] at h
          exact h
        exact (StringBody.bodyList_getD hk').symm)
      (by rw [hblen]; omega)

/-- On a raw span the model accepts exactly when the validator accepts. -/
theorem model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk
    {doc : List Nat} {n quote close : Nat} (h : RawSpanOk doc n quote close) :
    (ModelFull.bodyVerdict doc quote close = none ↔
      StringBody.bodyVerdict doc quote close = none) := by
  rw [model_bodyVerdict_eq_map_stringBody_of_rawSpanOk h]
  cases StringBody.bodyVerdict doc quote close <;> simp

/-! ## Non-triviality witness -/

private theorem rawSpanW1 : RawSpanOk [0x22, 0xC3, 0xA9, 0x22] 4 0 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => omega

/-- A non-ASCII raw span: the mapped equality is not vacuous. The validator
treats the two UTF-8 bytes as ordinary (that is the model's view), so the
acceptance corollary is decidable. -/
example : ModelFull.bodyVerdict [0x22, 0xC3, 0xA9, 0x22] 0 3 = none :=
  (model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk rawSpanW1).mpr
    (by decide)

#print axioms bodyScan_eq_map_bodyVerdictFrom_aux
#print axioms model_bodyVerdict_eq_map_stringBody_of_rawSpanOk
#print axioms model_bodyVerdict_none_iff_stringBody_none_of_rawSpanOk

end Zjson.ParserProof.StringBytes
