/-
# Full-domain body bridge: the body oracle, its counterexample, and the span bridge

`BodyOracle` is the named body hypothesis: every string-opening entry the model
reads carries a body whose verdict agrees with the reference's string scanner.
The guard is the stage-1 quote-open carry (`alignCarry ... .inside = false`):
only an opening quote carries a body span, because at a closing quote the next
entry is the following token, not the quote's body end. `BodyOracle` is an
explicit hypothesis of the acceptance statement, not a consequence of
`CoveredPre`.

Two facts are recorded here:

* `bodyOracle_not_implied` — `CoveredPre` does not imply `BodyOracle`. The
  document `[0x22, 0x80, 0x22]` (a string whose body is the lone byte `0x80`) is
  in `CoveredPre`; the model's body scan treats `0x80` as an ordinary body byte
  and accepts with `TAG_STRING 0 3`, while the pinned scanner refuses the body
  as `badUTF8` at index `1`, so `BodyVerdictAt doc 3 0 2` is false. This refutes
  the unconditional acceptance form; the covered statement carries `BodyOracle`
  explicitly.

* `bodyVerdictAt_of_spanOk` — on a span whose body is ASCII
  (`StringBody.SpanOk`), `BodyVerdictAt` holds. The proof relates the model's
  body scan to the string-body validator (`bodyVerdict_model_none_iff`, a
  fuel-adequacy and list-view bridge) and then rewrites through the scan bridge.

The document `[0x22, 0x80, 0x22]` is not ASCII inside its body, so it is outside
`SpanOk`; the two facts do not conflict. Non-ASCII string bodies are outside
`SpanOk` and are not covered here.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.StringBody.ScanBridge

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1

/-! ## The named body hypothesis -/

/-- The body relation at every string-opening entry the model reads: the
quote-open carry is set and the entry byte is the opening quote. -/
def BodyOracle (i : EntryInput) (s : PhaseState) : Prop :=
  ∀ k, k < i.base.ep.length →
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
    s.doc.getD (ModelFull.epAt i.base k) 0 = 0x22 →
    BodyVerdictAt s.doc i.base.n (ModelFull.epAt i.base k)
      (ModelFull.epAt i.base (k + 1))

/-! ## The model scan against the validator -/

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

/-- **The model scan is the validator's, at the verdict level.** The model scan
is driven by the closing position and a fuel that is at least the body's length;
the validator is structural on the body list. Agreeing byte for byte on the
first `l.length` positions from `pos`, the two refuse together. -/
private theorem bodyScan_none_iff_aux (doc : List Nat) (close : Nat) :
    ∀ (n : Nat) (l : List Nat), l.length ≤ n →
      ∀ (pos fuel : Nat), pos + l.length = close →
        (∀ k, k < l.length → doc.getD (pos + k) 0 = l.getD k 0) →
        l.length ≤ fuel →
        (ModelFull.bodyScan doc close fuel pos = none ↔
          StringBody.bodyVerdictFrom l pos = none) := by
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
        constructor
        · intro _; exact StringBody.bodyVerdictFrom.eq_1 pos
        · intro _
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
          constructor
          · intro h; rw [hscan] at h; exact absurd h (by simp)
          · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                constructor
                · intro h; rw [hscan] at h; exact absurd h (by simp)
                · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                      constructor
                      · intro h; rw [hscan] at h; exact absurd h (by simp)
                      · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                          constructor
                          · intro h; rw [hscan] at h; exact absurd h (by simp)
                          · intro h; rw [hverdict] at h; exact absurd h (by simp)
                      | some cp =>
                          have hm : ModelFull.hex4 doc (pos + 2) = some cp := by
                            rw [hx0]; exact hx
                          by_cases hhi : 0xD800 ≤ cp ∧ cp ≤ 0xDBFF
                          · by_cases huni : pos + 12 ≤ close ∧
                                (doc[pos + 6]?).getD 0 = 0x5C ∧
                                (doc[pos + 7]?).getD 0 = 0x75
                            · -- the joined pair is present on both sides
                              have hunilen := huni.1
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
                                  constructor
                                  · intro h; rw [hscan] at h; exact absurd h (by simp)
                                  · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                                      constructor
                                      · intro h; rw [hscan] at h; exact absurd h (by simp)
                                      · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                                    constructor
                                    · intro h; rw [hscan] at h; exact absurd h (by simp)
                                    · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                              have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                  some (.unpairedSurrogate, pos) := by
                                simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                  hshort, hm, hhi, huni]
                              have hverdict : StringBody.bodyVerdictFrom
                                  (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                  some (.unpairedSurrogate, pos) := by
                                unfold StringBody.bodyVerdictFrom
                                simp [StringBody.isEscByte, hx, hhi]
                                split
                                · rename_i l0 l1 l2 l3 rest3
                                  exact absurd ⟨l0, l1, l2, l3, rest3, rfl⟩ hnotshape
                                · rfl
                              constructor
                              · intro h; rw [hscan] at h; exact absurd h (by simp)
                              · intro h; rw [hverdict] at h; exact absurd h (by simp)
                          · by_cases hlo : 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF
                            · have hscan : ModelFull.bodyScan doc close (f + 1) pos =
                                  some (.unpairedSurrogate, pos) := by
                                simp [ModelFull.bodyScan, hb, hclpos, hnext, he, hescm',
                                  hshort, hm, hhi, hlo]
                              have hverdict : StringBody.bodyVerdictFrom
                                  (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) pos =
                                  some (.unpairedSurrogate, pos) :=
                                StringBody.bodyVerdictFrom_uchar_low hx hhi hlo
                              constructor
                              · intro h; rw [hscan] at h; exact absurd h (by simp)
                              · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                                constructor
                                · intro h; rw [hscan] at h; exact absurd h (by simp)
                                · intro h; rw [hverdict] at h; exact absurd h (by simp)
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
                    constructor
                    · intro h; rw [hscan] at h; exact absurd h (by simp)
                    · intro h; rw [hverdict] at h; exact absurd h (by simp)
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

/-- **The body verdicts agree on the span.** The model's body verdict and the
validator's are both `none` exactly together, so the model accepts exactly the
bodies the validator accepts; the corresponding scanner equivalence is
`bodyVerdictAt_of_spanOk`. -/
theorem bodyVerdict_model_none_iff {doc : List Nat} {n quote close : Nat}
    (h : StringBody.SpanOk doc n quote close) :
    (ModelFull.bodyVerdict doc quote close = none) ↔
      (StringBody.bodyVerdict doc quote close = none) := by
  obtain ⟨-, -, hclosen, hlen, -, -⟩ := h
  have hblen : (StringBody.bodyList doc quote close).length = close - (quote + 1) := by
    unfold StringBody.bodyList
    rw [List.length_take]
    have hle : close - (quote + 1) ≤ (doc.drop (quote + 1)).length := by
      rw [List.length_drop]
      omega
    omega
  unfold ModelFull.bodyVerdict StringBody.bodyVerdict
  by_cases hc : close ≤ quote + 1
  · rw [if_pos hc]
    have hnil : StringBody.bodyList doc quote close = [] := by
      unfold StringBody.bodyList
      have h0 : close - (quote + 1) = 0 := by omega
      rw [h0]
      simp
    rw [hnil]
    constructor
    · intro _; exact StringBody.bodyVerdictFrom.eq_1 (quote + 1)
    · intro _; rfl
  · rw [if_neg hc]
    exact bodyScan_none_iff_aux doc close (StringBody.bodyList doc quote close).length
      (StringBody.bodyList doc quote close) (Nat.le_refl _) (quote + 1)
      (close - (quote + 1)) (by rw [hblen]; omega)
      (fun k hk => by
        have hk' : k < close - (quote + 1) := by
          have h := hk
          rw [hblen] at h
          exact h
        exact (StringBody.bodyList_getD hk').symm)
      (by rw [hblen]; omega)

/-- **On a span, `BodyVerdictAt` holds.** The scan's three outcomes are the
model's: an accepting scan (stopping one past the close) means the model's body
is valid; an error means the model refuses it. -/
theorem bodyVerdictAt_of_spanOk {doc : List Nat} {n quote close : Nat}
    (h : StringBody.SpanOk doc n quote close) : BodyVerdictAt doc n quote close := by
  have hvn := bodyVerdict_model_none_iff h
  have hacc := StringBody.bodyVerdict_accept_iff_scanCharsEnd h
  have hrej := StringBody.bodyVerdict_reject_iff_scanCharsEnd_error h
  obtain ⟨-, -, hclosen, -, -, -⟩ := h
  have hsb_none_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (StringBody.docView doc n).size }),
      scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        StringBody.bodyVerdict doc quote close = none := by
    intro cs stop hsc
    by_cases hnv : StringBody.bodyVerdict doc quote close = none
    · exact hnv
    · obtain ⟨e, he⟩ := hrej.mp hnv
      rw [hsc] at he
      cases he
  have hstop_of_ok : ∀ (cs : List Nat)
      (stop : { m : Nat // m ≤ (StringBody.docView doc n).size }),
      scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .ok (cs, stop) →
        stop.val = close + 1 := by
    intro cs stop hsc
    obtain ⟨cs', stop', hsc', hstop'⟩ := hacc.mp (hsb_none_of_ok cs stop hsc)
    rw [hsc] at hsc'
    have hv : stop.val = stop'.val := by
      have h := congrArg
        (fun e : Except ScanError
            (List Nat × { m : Nat // m ≤ (StringBody.docView doc n).size }) =>
          match e with
          | .ok p => p.2.val
          | .error _ => 0) hsc'
      simpa using h
    rw [hv]
    exact hstop'
  have herr_of_error : ∀ (e : ScanError),
      scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .error e →
        ∃ reason off, ModelFull.bodyVerdict doc quote close = some (reason, off) := by
    intro e he
    have hne : StringBody.bodyVerdict doc quote close ≠ none := hrej.mpr ⟨e, he⟩
    have hne' : ModelFull.bodyVerdict doc quote close ≠ none := fun hn => hne (hvn.mp hn)
    cases hb : ModelFull.bodyVerdict doc quote close with
    | none => exact absurd hb hne'
    | some x =>
        obtain ⟨r, o⟩ := x
        exact ⟨r, o, rfl⟩
  unfold BodyVerdictAt
  rw [if_pos hclosen]
  change (match scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 with
    | Except.ok (_, stop) => ModelFull.bodyVerdict doc quote close = none ∧ stop.val = close + 1
    | Except.error _ =>
        ∃ reason off, ModelFull.bodyVerdict doc quote close = some (reason, off))
  cases hsc : scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 with
  | ok p =>
      obtain ⟨cs, stop⟩ := p
      exact ⟨hvn.mpr (hsb_none_of_ok cs stop hsc), hstop_of_ok cs stop hsc⟩
  | error e => exact herr_of_error e hsc

/-! ## The unconditional form is false -/

/-- The witness document: a string whose body is the lone byte `0x80`. -/
def bodyRefuteDoc : List Nat := [0x22, 0x80, 0x22]

/-- The witness state. -/
def bodyRefuteState : PhaseState :=
  { doc := bodyRefuteDoc, win := bodyRefuteDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

/-- The witness input: the covered configuration on the producer entry array. -/
def bodyRefuteInput : EntryInput where
  cfg := cfgCovered
  base := { n := 3, ep := entryArray bodyRefuteDoc 3, xp := [], nxp := 0,
            depthLimit := Limits.default.maxDepth }

/-- The witness is in the covered precondition. -/
theorem bodyRefute_pre : CoveredPre bodyRefuteInput bodyRefuteState := by
  have hpre : walkContract.pre bodyRefuteInput bodyRefuteState := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · change 3 + 8 ≤ (entryArray [0x22, 0x80, 0x22] 3).length
      rw [entryArray_length]
      omega
    · with_unfolding_all decide
    · with_unfolding_all decide
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · intro j hj
    have hd : bodyRefuteState.doc = [0x22, 0x80, 0x22] := rfl
    have hn : bodyRefuteInput.base.n = 3 := rfl
    rw [hn] at hj
    match j, hj with
    | 0, _ => rw [hd]; decide
    | 1, _ => rw [hd]; decide
    | 2, _ => rw [hd]; decide
    | k + 3, hk => omega

/-- The model accepts the witness: the body scan treats `0x80` as an ordinary
byte and emits `TAG_STRING 0 3`. -/
theorem bodyRefute_walk_ok :
    (walkFull bodyRefuteInput bodyRefuteState).res = .ok := by
  with_unfolding_all rfl

/-- The reference refuses the witness: the pinned scanner sees `0x80` as an
invalid UTF-8 start byte at body offset `0`, which `parseString` reports at
index `1`. -/
theorem bodyRefute_parse_error :
    parseBytes Limits.default (docBytes bodyRefuteState bodyRefuteInput.base.n) =
      .error (.invalid (.badUTF8 1)) := by
  with_unfolding_all rfl

/-- The scan error the witness produces. -/
theorem bodyRefute_scan :
    scanCharsEnd (docView bodyRefuteDoc 3) (0 + 1) 0 = .error (.badUTF8 0) := by
  with_unfolding_all rfl

/-- The model's body verdict on the witness is `none` (the `0x80` is an ordinary
byte). -/
theorem bodyRefute_verdict_none :
    ModelFull.bodyVerdict bodyRefuteDoc 0 2 = none := by
  decide +kernel

/-- `BodyVerdictAt` is false at the witness's span. -/
theorem bodyRefute_verdict_false : ¬ BodyVerdictAt bodyRefuteDoc 3 0 2 := by
  have hscan := bodyRefute_scan
  have hnone := bodyRefute_verdict_none
  unfold BodyVerdictAt
  rw [if_pos (by decide : 2 < 3), hscan]
  simp only [hnone]
  simp

/-- The witness's first entry is the document start, and its successor entry is
the closing quote at `2`. -/
theorem bodyRefute_ep_zero : ModelFull.epAt bodyRefuteInput.base 0 = 0 := by
  with_unfolding_all decide

theorem bodyRefute_ep_one : ModelFull.epAt bodyRefuteInput.base 1 = 2 := by
  with_unfolding_all decide

theorem bodyRefute_ep_len : bodyRefuteInput.base.ep.length = 11 := by
  change (entryArray [0x22, 0x80, 0x22] 3).length = 11
  rw [entryArray_length]

/-- The witness's opening quote is outside a string. -/
theorem bodyRefute_guard :
    (alignCarry (docU8 bodyRefuteState.doc bodyRefuteInput.base.n) 0).inside = false := by
  with_unfolding_all decide

/-- **`CoveredPre` does not imply `BodyOracle`.** The document `[0x22, 0x80,
0x22]` is covered, the model accepts it, the reference refuses it, and the body
oracle fails at the opening quote. This is why the body hypothesis is explicit. -/
theorem bodyOracle_not_implied :
    CoveredPre bodyRefuteInput bodyRefuteState ∧
      ¬ BodyOracle bodyRefuteInput bodyRefuteState ∧
      (walkFull bodyRefuteInput bodyRefuteState).res = .ok ∧
      parseBytes Limits.default (docBytes bodyRefuteState bodyRefuteInput.base.n) =
        .error (.invalid (.badUTF8 1)) := by
  refine ⟨bodyRefute_pre, ?_, bodyRefute_walk_ok, bodyRefute_parse_error⟩
  intro hO
  have hk : (0 : Nat) < bodyRefuteInput.base.ep.length := by
    rw [bodyRefute_ep_len]; decide
  have hg := bodyRefute_guard
  have hbyte : bodyRefuteState.doc.getD (ModelFull.epAt bodyRefuteInput.base 0) 0 = 0x22 := by
    rw [bodyRefute_ep_zero]
    decide
  have hbv := hO 0 hk hg hbyte
  rw [bodyRefute_ep_zero, bodyRefute_ep_one] at hbv
  exact bodyRefute_verdict_false hbv

end Zjson.ParserProof.ReferenceFull

#print axioms Zjson.ParserProof.ReferenceFull.simpleEscape_eq_isEscByte
#print axioms Zjson.ParserProof.ReferenceFull.isNonchar_eq
#print axioms Zjson.ParserProof.ReferenceFull.hex4_eq_hex4Nat
#print axioms Zjson.ParserProof.ReferenceFull.bodyScan_none_iff_aux
#print axioms Zjson.ParserProof.ReferenceFull.bodyVerdict_model_none_iff
#print axioms Zjson.ParserProof.ReferenceFull.bodyVerdictAt_of_spanOk
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_pre
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_walk_ok
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_parse_error
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_scan
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_verdict_none
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_verdict_false
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_ep_zero
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_ep_one
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_ep_len
#print axioms Zjson.ParserProof.ReferenceFull.bodyRefute_guard
#print axioms Zjson.ParserProof.ReferenceFull.bodyOracle_not_implied
