/-
# The per-body UTF-8 discharge

The staging gate accepts the whole logical document (`utf8Ok` on
`a.data.take a.n`, `StagedFields.utf8True`). This module derives the per-body
form `StagedBodyUtf8` for every read span the walk takes, from that gate and the
derived span branch, with no carried per-body premise.

The geometric fact is that UTF-8 is self-synchronizing at an ASCII byte: every
continuation byte is `0x80..0xBF`, so a position whose byte is below `0x80` is a
unit boundary. Both delimiters are `0x22`, so the document is valid before,
after, and between them. The read body is the slice between the quotes with the
opening delimiter removed; the unterminated arm (`close = st.n`, and
`st.doc.length = st.n` from the staging fields) is the same slice with its right
end at the document end, so no terminated-span premise is used here.

The relation to the whole-document gate is one-way and exact: staging's
`utf8Ok` acceptance implies every read body is valid; the converse is not
claimed. The four slicing lemmas take the whole-document gate as a hypothesis;
the discharge theorems (`stagedBodyUtf8_of_staged`, `producedExecution_utf8`)
take none, so malformed input stays in the public execution's domain.

On `.badUtf8 off` the staging run carries `utf8Ok = false` while `.staged st`
carries `utf8Ok = true`; the outcomes are disjoint, so no staged payload exists
there and no per-body UTF-8 claim is made on that arm. The refusal path is
stated separately in `Utf8Refusal.lean`.
-/
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ReleaseFast.Body.Fixtures
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Repaired
import Zjson.ParserProof.StringBody.Domains
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.StringBytes.Utf8Units
import Zjson.ParserProof.StringBytes.RawSpan

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body

/-! ## Slicing a UTF-8-valid document at ASCII boundaries -/

/-- An accepting unit inspects only its first `w - 1` continuation bytes, so the
same lead byte and truncated body still decode to the same unit. -/
private theorem rawUnit_take_append_ok {b cp w : Nat} {rest u : List Nat}
    (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp w) :
    rawUnit b (rest.take (w - 1) ++ u) = .ok cp w := by
  obtain ⟨hw2, hw4⟩ := rawUnit_ok_width hb hu
  have hw : w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hw with rfl | rfl | rfl
  · obtain ⟨b1, rest1, rfl, hA1, hA2, h1a, h1b, hcp⟩ := rawUnit_ok_two_shape hb hu
    have hstep : (b1 :: rest1).take (2 - 1) ++ u = b1 :: u := by simp
    rw [hcp, hstep]
    rw [rawUnit_two ⟨hA1, hA2⟩ ⟨h1a, h1b⟩]
  · rcases rawUnit_ok_three_shape hb hu with
      ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
    · have hstep : (b1 :: b2 :: rest2).take (3 - 1) ++ u = b1 :: b2 :: u := by simp
      rw [hcp, hstep]
      rw [rawUnit_e0 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
    · have hstep : (b1 :: b2 :: rest2).take (3 - 1) ++ u = b1 :: b2 :: u := by simp
      rw [hcp, hstep]
      rw [rawUnit_e1ec ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
    · have hstep : (b1 :: b2 :: rest2).take (3 - 1) ++ u = b1 :: b2 :: u := by simp
      rw [hcp, hstep]
      rw [rawUnit_ed ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
    · have hstep : (b1 :: b2 :: rest2).take (3 - 1) ++ u = b1 :: b2 :: u := by simp
      rw [hcp, hstep]
      rw [rawUnit_eeef ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩]
  · rcases rawUnit_ok_four_shape hb hu with
      ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
      ⟨hB1, hB2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
      ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
    · have hstep :
          (b1 :: b2 :: b3 :: rest3).take (4 - 1) ++ u = b1 :: b2 :: b3 :: u := by
        simp
      rw [hcp, hstep]
      rw [rawUnit_f0 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]
    · have hstep :
          (b1 :: b2 :: b3 :: rest3).take (4 - 1) ++ u = b1 :: b2 :: b3 :: u := by
        simp
      rw [hcp, hstep]
      rw [rawUnit_f1f3 ⟨hB1, hB2⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]
    · have hstep :
          (b1 :: b2 :: b3 :: rest3).take (4 - 1) ++ u = b1 :: b2 :: b3 :: u := by
        simp
      rw [hcp, hstep]
      rw [rawUnit_f4 ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩]

private theorem utf8Ok_drop_aux :
    ∀ d, ∀ (l : List Nat), l.length = d → ∀ p,
      utf8Ok l = true → p < l.length → l.getD p 0 < 0x80 →
      utf8Ok (l.drop p) = true := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l hd p hutf hp ha
    cases p with
    | zero => simpa using hutf
    | succ p =>
      cases l with
      | nil => simp at hp
      | cons b rest =>
        simp only [List.length_cons] at hd hp
        have ha' : rest.getD p 0 < 0x80 := by simpa [List.getD_cons_succ] using ha
        by_cases hb : b < 0x80
        · have hutf' : utf8Ok rest = true := by
            simpa [utf8Ok_cons_ascii hb] using hutf
          have hlt : rest.length < d := by omega
          have hres := ih rest.length hlt rest rfl p hutf' (by omega) ha'
          rw [List.drop_succ_cons]
          exact hres
        · have hb80 : ¬ b < 0x80 := hb
          cases hu : rawUnit b rest with
          | bad =>
              have hfalse : utf8Ok (b :: rest) = false := utf8Ok_bad hb80 hu
              rw [hfalse] at hutf
              exact absurd hutf (by simp)
          | ok cp w =>
              have hutf' : utf8Ok (rest.drop (w - 1)) = true := by
                simpa [utf8Ok_utf8 hb80 hu] using hutf
              obtain ⟨hw2, hw4⟩ := rawUnit_ok_width hb80 hu
              have hcont := rawUnit_ok_continuations (b := b) (cp := cp)
                (w := w) (rest := rest) hb80 hu
              have hple : w - 1 ≤ p := Nat.le_of_not_lt (by
                intro hpp
                have hge := (hcont p hpp).1
                omega)
              have hlt : (rest.drop (w - 1)).length < d := by
                rw [List.length_drop]
                omega
              have hidx : p - (w - 1) < (rest.drop (w - 1)).length := by
                rw [List.length_drop]
                omega
              have hbyte : (rest.drop (w - 1)).getD (p - (w - 1)) 0 =
                  rest.getD p 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_drop]
                have h1 : (w - 1) + (p - (w - 1)) = p := by omega
                rw [h1]
              have hres := ih (rest.drop (w - 1)).length hlt
                (rest.drop (w - 1)) rfl (p - (w - 1)) hutf' hidx
                (by rw [hbyte]; exact ha')
              have hsplit : rest.drop p =
                  (rest.drop (w - 1)).drop (p - (w - 1)) := by
                rw [List.drop_drop]
                congr 1
                omega
              rw [List.drop_succ_cons, hsplit]
              exact hres

theorem utf8Ok_drop_of_ascii {l : List Nat} {p : Nat}
    (h : utf8Ok l = true) (hp : p < l.length) (hbyte : l.getD p 0 < 0x80) :
    utf8Ok (l.drop p) = true :=
  utf8Ok_drop_aux l.length l rfl p h hp hbyte

private theorem utf8Ok_take_aux :
    ∀ d, ∀ (l : List Nat), l.length = d → ∀ q,
      utf8Ok l = true → q < l.length → l.getD q 0 < 0x80 →
      utf8Ok (l.take q) = true := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l hd q hutf hq ha
    cases q with
    | zero => simp
    | succ q =>
      cases l with
      | nil => simp at hq
      | cons b rest =>
        simp only [List.length_cons] at hd hq
        have ha' : rest.getD q 0 < 0x80 := by simpa [List.getD_cons_succ] using ha
        by_cases hb : b < 0x80
        · have hutf' : utf8Ok rest = true := by
            simpa [utf8Ok_cons_ascii hb] using hutf
          have hlt : rest.length < d := by omega
          have hres := ih rest.length hlt rest rfl q hutf' (by omega) ha'
          rw [List.take_succ_cons, utf8Ok_cons_ascii hb]
          exact hres
        · have hb80 : ¬ b < 0x80 := hb
          cases hu : rawUnit b rest with
          | bad =>
              have hfalse : utf8Ok (b :: rest) = false := utf8Ok_bad hb80 hu
              rw [hfalse] at hutf
              exact absurd hutf (by simp)
          | ok cp w =>
              have hutf' : utf8Ok (rest.drop (w - 1)) = true := by
                simpa [utf8Ok_utf8 hb80 hu] using hutf
              obtain ⟨hw2, hw4⟩ := rawUnit_ok_width hb80 hu
              have hcont := rawUnit_ok_continuations (b := b) (cp := cp)
                (w := w) (rest := rest) hb80 hu
              have hqle : w - 1 ≤ q := Nat.le_of_not_lt (by
                intro hqq
                have hge := (hcont q hqq).1
                omega)
              have hlt : (rest.drop (w - 1)).length < d := by
                rw [List.length_drop]
                omega
              have hidx : q - (w - 1) < (rest.drop (w - 1)).length := by
                rw [List.length_drop]
                omega
              have hbyte : (rest.drop (w - 1)).getD (q - (w - 1)) 0 =
                  rest.getD q 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_drop]
                have h1 : (w - 1) + (q - (w - 1)) = q := by omega
                rw [h1]
              have hres := ih (rest.drop (w - 1)).length hlt
                (rest.drop (w - 1)) rfl (q - (w - 1)) hutf' hidx
                (by rw [hbyte]; exact ha')
              have hsplit : rest.take q =
                  rest.take (w - 1) ++ (rest.drop (w - 1)).take (q - (w - 1)) := by
                rw [show q = (w - 1) + (q - (w - 1)) by omega, List.take_add,
                  Nat.add_sub_cancel_left]
              rw [List.take_succ_cons, hsplit,
                utf8Ok_utf8 hb80 (rawUnit_take_append_ok hb80 hu)]
              rw [← hsplit, List.drop_take]
              exact hres

theorem utf8Ok_take_of_ascii {l : List Nat} {q : Nat}
    (h : utf8Ok l = true) (hq : q ≤ l.length)
    (hbyte : q = l.length ∨ l.getD q 0 < 0x80) :
    utf8Ok (l.take q) = true := by
  by_cases hlen : q = l.length
  · rw [hlen, List.take_length]
    exact h
  · have hq' : q < l.length := by omega
    have hb : l.getD q 0 < 0x80 := by
      rcases hbyte with he | hb
      · exact absurd he hlen
      · exact hb
    exact utf8Ok_take_aux l.length l rfl q h hq' hb

theorem utf8Ok_slice_of_ascii {l : List Nat} {p q : Nat}
    (h : utf8Ok l = true) (hpq : p < q) (hq : q ≤ l.length)
    (hp : l.getD p 0 < 0x80) (hqbyte : q = l.length ∨ l.getD q 0 < 0x80) :
    utf8Ok ((l.drop p).take (q - p)) = true := by
  have hp_lt : p < l.length := by omega
  have hdrop : utf8Ok (l.drop p) = true := utf8Ok_drop_of_ascii h hp_lt hp
  have hq' : q - p ≤ (l.drop p).length := by rw [List.length_drop]; omega
  have hbyte : q - p = (l.drop p).length ∨ (l.drop p).getD (q - p) 0 < 0x80 := by
    by_cases hqlen : q = l.length
    · left
      rw [hqlen, List.length_drop]
    · right
      have hgd : (l.drop p).getD (q - p) 0 = l.getD q 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop]
        have h1 : p + (q - p) = q := by omega
        rw [h1]
      rw [hgd]
      rcases hqbyte with he | hb
      · exact absurd he hqlen
      · exact hb
  exact utf8Ok_take_of_ascii hdrop hq' hbyte

theorem utf8Ok_bodyList_of_ascii {doc : List Nat} {quote close : Nat}
    (h : utf8Ok doc = true) (hquote : doc.getD quote 0 = 0x22)
    (hq : quote < close) (hclose : close ≤ doc.length)
    (hcloseByte : close = doc.length ∨ doc.getD close 0 = 0x22) :
    utf8Ok (bodyList doc quote close) = true := by
  have hqlt : quote < doc.length := by omega
  have hslice : utf8Ok ((doc.drop quote).take (close - quote)) = true :=
    utf8Ok_slice_of_ascii h hq hclose
      (by rw [hquote]; decide)
      (by
        rcases hcloseByte with he | hb
        · left; exact he
        · right; rw [hb]; decide)
  have hhead : doc[quote]'hqlt = 0x22 := by
    have h' := hquote
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqlt] at h'
    simpa using h'
  have hcons : (doc.drop quote).take (close - quote) =
      0x22 :: bodyList doc quote close := by
    rw [List.drop_eq_getElem_cons hqlt]
    have hidx : close - quote = (close - (quote + 1)) + 1 := by omega
    rw [hidx, List.take_succ_cons, hhead]
    rfl
  rw [hcons, utf8Ok_cons_ascii (by decide : (0x22 : Nat) < 0x80)] at hslice
  exact hslice

/-! ## From the staging gate to every read body -/

theorem stagedBodyUtf8_of_staged {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    StagedBodyUtf8 st := by
  obtain ⟨hdoc, -, -, -⟩ := stagedBodyFields hpre hrun
  have hutf : utf8Ok st.doc = true := by
    have hs := staged_fields hrun
    rw [hs.docEq]
    exact hs.utf8True
  intro k hk hcarry hquote
  change (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false at hcarry
  change st.doc.getD (StagedBodyQuote st k) 0 = 0x22 at hquote
  change utf8Ok (bodyList st.doc (StagedBodyQuote st k) (StagedBodyClose st k)) = true
  rcases stagedBodySpanBranch hpre hrun k hk hcarry hquote with hraw | ⟨hclose, -, -⟩
  · obtain ⟨hspanAt, hquoteB, hclosen, hnle, -⟩ := hraw
    obtain ⟨hqclose, -, hcloseQuote⟩ := spanAt_spec hspanAt
    exact utf8Ok_bodyList_of_ascii hutf hquoteB hqclose (by omega) (Or.inr hcloseQuote)
  · rw [hclose]
    have hqlt : StagedBodyQuote st k < st.n := Nat.lt_of_not_le (by
      intro hle
      have hz : st.doc.getD (StagedBodyQuote st k) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hz] at hquote
      exact absurd hquote (by decide))
    exact utf8Ok_bodyList_of_ascii hutf hquote hqlt (by omega) (Or.inl (by omega))

theorem producedExecution_utf8 (bs : ByteArray) :
    ∀ st, (producedExecution bs).staging = .staged st → StagedBodyUtf8 st := by
  intro st hst
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]
    exact (producedExecution bs).stageRun
  have hcheck : adapterCheckPasses (adapterOf bs) := by
    cases hrun with
    | staged _ h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h1
  have hfit : bs.size ≤ Limits.default.maxInput := by
    have h := hcheck.1
    simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h
  exact stagedBodyUtf8_of_staged (adapterPre_adapterOf hfit) hrun

/-! ## The `.badUtf8` arm is outside the staged branch -/

theorem stageRun_badUtf8_not_staged {a : AdapterInput} {off : Nat} {st : Staged}
    (hbad : StageRun a (.badUtf8 off)) (hst : StageRun a (.staged st)) : False := by
  have hf : utf8Ok (a.data.take a.n) = false := by
    cases hbad with
    | badUtf8 _ _ _ _ _ _ h7 => exact h7
  have ht : utf8Ok (a.data.take a.n) = true := (staged_fields hst).utf8True
  rw [hf] at ht
  exact absurd ht (by simp)

theorem producedExecution_badUtf8_no_staged (bs : ByteArray) {off : Nat}
    (h : (producedExecution bs).staging = .badUtf8 off) :
    ¬ ∃ st, (producedExecution bs).staging = .staged st := by
  rintro ⟨st, hst⟩
  rw [h] at hst
  cases hst

/-! ## Check and axiom reports -/

#check utf8Ok_drop_of_ascii
#check utf8Ok_take_of_ascii
#check utf8Ok_slice_of_ascii
#check utf8Ok_bodyList_of_ascii
#check stagedBodyUtf8_of_staged
#check producedExecution_utf8
#check stageRun_badUtf8_not_staged
#check producedExecution_badUtf8_no_staged

#print axioms utf8Ok_drop_of_ascii
#print axioms utf8Ok_take_of_ascii
#print axioms utf8Ok_slice_of_ascii
#print axioms utf8Ok_bodyList_of_ascii
#print axioms stagedBodyUtf8_of_staged
#print axioms producedExecution_utf8
#print axioms stageRun_badUtf8_not_staged
#print axioms producedExecution_badUtf8_no_staged

/-! ## Non-triviality witnesses -/

example : utf8Ok ((([0x22, 0xC3, 0xA9, 0x22] : List Nat)).drop 3) = true :=
  utf8Ok_drop_of_ascii (l := [0x22, 0xC3, 0xA9, 0x22]) (p := 3)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide)

example : utf8Ok ((([0x22, 0xC3, 0xA9, 0x22] : List Nat)).take 3) = true :=
  utf8Ok_take_of_ascii (l := [0x22, 0xC3, 0xA9, 0x22]) (q := 3)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide)

example : utf8Ok (((([0x22, 0xC3, 0xA9, 0x22] : List Nat)).drop 0).take (3 - 0)) = true :=
  utf8Ok_slice_of_ascii (l := [0x22, 0xC3, 0xA9, 0x22]) (p := 0) (q := 3)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide)

example : utf8Ok (bodyList [0x22, 0xC3, 0xA9, 0x22] 0 3) = true :=
  utf8Ok_bodyList_of_ascii (doc := [0x22, 0xC3, 0xA9, 0x22]) (quote := 0) (close := 3)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide) (by with_unfolding_all decide)
    (by with_unfolding_all decide)

example : StagedBodyUtf8 stNoncharacterPol :=
  stagedBodyUtf8_of_staged (a := aNoncharacter) (st := stNoncharacterPol)
    aNoncharacter_pre stNoncharacterPol_run

example : StagedBodyUtf8
    (stagedOf (adapterOf eAcuteBytes) (producedRuntime eAcuteBytes)) :=
  producedExecution_utf8 eAcuteBytes _ eAcute_staged

example : StagedBodyUtf8 loneQuoteStaged :=
  producedExecution_utf8 loneQuoteBytes _ loneQuote_staged

example : StageRun aBadUtf8 (.badUtf8 3) := badUtf8_run
example : StageRun aAbc (.staged stAbc) := stAbc_run

private def badUtf8Bytes : ByteArray := ByteString.literal [0x22, 0x80, 0x22]

private theorem badUtf8Bytes_staging :
    (producedExecution badUtf8Bytes).staging = .badUtf8 3 := by
  have h : (producedExecution badUtf8Bytes).staging =
      .badUtf8 (adapterOf badUtf8Bytes).n := by
    change stageOutcomeOf (adapterOf badUtf8Bytes) (producedRuntime badUtf8Bytes) = _
    apply stageOutcomeOf_badUtf8 <;>
      (try simp only [adapterCheckPasses, capGuardPasses, fallbackPasses,
        stagingCheckPasses, allocPasses]) <;>
      with_unfolding_all decide
  have hn : (adapterOf badUtf8Bytes).n = 3 := by with_unfolding_all decide
  simpa [hn] using h

example : ¬ ∃ st, (producedExecution badUtf8Bytes).staging = .staged st :=
  producedExecution_badUtf8_no_staged badUtf8Bytes badUtf8Bytes_staging

end Zjson.ReleaseFast.Public
