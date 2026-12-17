/-
# Reference-side literal parse agreement

The reference-side agreement between the abstract walk model and the pinned
scalar reference parser, for the literal-only covered class. The model's entry
dispatch, first-byte dispatch, scalar literal branch, and root walk are reduced
against the reference's `parseBytes`, and the accept, reject, and tape
obligations are proved for that class.

## Coverage limit

The agreement proved here covers exactly `Agreement.CoveredPre`: one JSON
literal keyword — `true`, `false`, or `null` — whose staged entry array is
`literalStage n`, with `1 ≤ n ≤ literalLenOf` the first byte, the first document
byte one of `0x74`, `0x66`, `0x6E`, and every covered byte below 256. The prefix
may be truncated or byte-mismatched; whitespace bytes may occur inside the `n`
prefix, and they only ever produce a rejection. Nothing else is covered:
containers, numbers, strings, and leading whitespace are outside the class, and
no accepted input contains a whitespace byte.

The reference is `LeanLLVM.JSON.Parse.parseBytes` at `Limits.default`, applied to
`docBytes s n`. The producer/native reference stack is absent from the built
package (T5), so there is no producer or compiled-model bridge: the agreement is
the abstract `walkRun` model against the scalar `parseBytes` parser only, and no
theorem relates either to the compiled `walk.zig` body.
-/
import Zjson.ParserProof.Reference.ParseValue
import Zjson.ParserProof.Agreement.ContractEntry

set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.Reference

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

namespace Entry

private theorem peekEp_val (i : PhaseInput) (k : Nat) : (peekEp i k).val = i.ep.getD k 0 := rfl

private def litIn (s : PhaseState) (n : Nat) : LitInput :=
  LitInput.mk false ((s.doc.drop 0).take ((gapEndM s 0 n (n - 0)).val - 0))
    ((gapEndM s 0 n (n - 0)).val - 0)
    (literalWord (peek s 0).val) (literalLenOf (peek s 0).val)

private def finalState (s : PhaseState) : PhaseState :=
  { s with count := s.tape.length, error := some ⟨.ok, .none, 0⟩ }

private theorem parseValueAt_root_val (i : EntryInput) (s : PhaseState)
    (hep : i.base.ep = literalStage i.base.n) (hn : 0 < i.base.n) :
    parseValueAtRun (rootParseInput i) s =
      (valueAtTokenM (adaptValue (stagedInput i)) s).val := by
  have hep0 : i.base.ep.getD 0 0 = 0 := by simp [hep, literalStage]
  have hep1 : i.base.ep.getD 1 0 = i.base.n := by simp [hep, literalStage]
  have heplen : 1 < i.base.ep.length := by simp [hep, literalStage]
  have hcond : 0 + 1 < i.base.ep.length ∧
      (peekEp i.base 1).val ≤ i.base.n ∧
      ((peekEp i.base 0).val < (peekEp i.base 1).val ∨
        i.base.n ≤ (peekEp i.base 0).val) := by
    refine ⟨heplen, ?_, Or.inl ?_⟩
    · rw [peekEp_val]; simp [hep, literalStage]
    · rw [peekEp_val, peekEp_val]; simp [hep, literalStage]; exact hn
  rw [parseValueAtRun, parseCore_val]
  have hcond' : (rootParseInput i).k + 1 < (rootParseInput i).base.ep.length ∧
      (peekEp (rootParseInput i).base ((rootParseInput i).k + 1)).val ≤
        (rootParseInput i).base.n ∧
      ((peekEp (rootParseInput i).base (rootParseInput i).k).val <
        (peekEp (rootParseInput i).base ((rootParseInput i).k + 1)).val ∨
        (rootParseInput i).base.n ≤
          (peekEp (rootParseInput i).base (rootParseInput i).k).val) := by
    simpa [rootParseInput] using hcond
  rw [if_pos hcond']
  have hveq : valueInputAt (rootParseInput i) = adaptValue (stagedInput i) := rfl
  rw [hveq]

private theorem walk_ok_of_core_ok (i : EntryInput) (s s' : PhaseState)
    (h : (parseValueAtCore (rootParseInput i) s).val = some (s', .ok))
    (hq : ¬ (peekEp i.base 1).val < i.base.n) :
    walkRun i s = some (finalState s', .ok) := by
  simp only [walkRun, walkM, M_bind_val, M_pure_val, h, if_neg hq, finalState]

private theorem walk_bad_of_core_bad (i : EntryInput) (s s' : PhaseState)
    (h : (parseValueAtCore (rootParseInput i) s).val = some (s', .invalid)) :
    walkRun i s = some (s', .invalid) := by
  simp only [walkRun, walkM, M_bind_val, M_pure_val, h]

private theorem litIn_eq (s : PhaseState) (n : Nat) :
    litIn s n = LitInput.mk false (s.doc.take ((gapEndM s 0 n n).val))
      ((gapEndM s 0 n n).val) (literalWord (s.doc.getD 0 0))
      (literalLenOf (s.doc.getD 0 0)) := by
  unfold litIn
  rw [List.drop_zero, Nat.sub_zero]
  rfl

private theorem valueAtToken_root_val (i : EntryInput) (s : PhaseState)
    (h : CoveredPre i s) :
    (valueAtTokenM (adaptValue (stagedInput i)) s).val =
      (scalarAtM { base := i.base, p := 0, ip := i.base.n, k := 1 } s).val := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hpeek : (peek s 0).val = s.doc.getD 0 0 := rfl
  have hobj : ¬ (peek s 0).val = 0x7B := by
    rw [hpeek]
    rintro h
    rcases hhead with h' | h' | h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
  have harr : ¬ (peek s 0).val = 0x5B := by
    rw [hpeek]
    rintro h
    rcases hhead with h' | h' | h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
  have hstr : ¬ (peek s 0).val = 0x22 := by
    rw [hpeek]
    rintro h
    rcases hhead with h' | h' | h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
    · exact absurd (h.symm.trans h') (by decide)
  have hsc : (peek s 0).val = 0x2D ∨
      (0x30 ≤ (peek s 0).val ∧ (peek s 0).val ≤ 0x39) ∨
      (peek s 0).val = 0x74 ∨ (peek s 0).val = 0x66 ∨ (peek s 0).val = 0x6E := by
    rw [hpeek]
    rcases hhead with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hp0 : (adaptValue (stagedInput i)).p = 0 := by
    simp [adaptValue, stagedInput, hep, literalStage]
  have hnp' : ¬ (adaptValue (stagedInput i)).base.n ≤ (adaptValue (stagedInput i)).p := by
    rw [hp0]
    show ¬ i.base.n ≤ 0
    omega
  have hobj' : ¬ (peek s (adaptValue (stagedInput i)).p).val = 0x7B := by
    rw [hp0]; exact hobj
  have harr' : ¬ (peek s (adaptValue (stagedInput i)).p).val = 0x5B := by
    rw [hp0]; exact harr
  have hstr' : ¬ (peek s (adaptValue (stagedInput i)).p).val = 0x22 := by
    rw [hp0]; exact hstr
  have hsc' : (peek s (adaptValue (stagedInput i)).p).val = 0x2D ∨
      (0x30 ≤ (peek s (adaptValue (stagedInput i)).p).val ∧
        (peek s (adaptValue (stagedInput i)).p).val ≤ 0x39) ∨
      (peek s (adaptValue (stagedInput i)).p).val = 0x74 ∨
      (peek s (adaptValue (stagedInput i)).p).val = 0x66 ∨
      (peek s (adaptValue (stagedInput i)).p).val = 0x6E := by
    rw [hp0]; exact hsc
  simpa [adaptValue, stagedInput, hep, literalStage] using
    valueM_scalar (adaptValue (stagedInput i)) s hnp' hobj' harr' hstr' hsc'


private theorem scalar_accept (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hl : (neLitRef (litIn s i.base.n)).1 = true) :
    (scalarAtM { base := i.base, p := 0, ip := i.base.n, k := 1 } s).val =
      some (pushRecord s (literalTag (s.doc.getD 0 0)) 0
        (literalLenOf (s.doc.getD 0 0)), .ok) := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hroom : s.count < s.capacity := hphase.1.room
  have hpeek : (peek s 0).val = s.doc.getD 0 0 := rfl
  have hnum : ¬ ((peek s 0).val = 0x2D ∨
      (0x30 ≤ (peek s 0).val ∧ (peek s 0).val ≤ 0x39)) := by
    rw [hpeek]
    rintro (h | ⟨h1, h2⟩) <;>
      (rcases hhead with h' | h' | h' <;> omega)
  have hlit : (peek s 0).val = 0x74 ∨ (peek s 0).val = 0x66 ∨
      (peek s 0).val = 0x6E := by
    rw [hpeek]; exact hhead
  let eu := (gapEndM s 0 i.base.n i.base.n).val
  have hlclean : (neLitRef (LitInput.mk false (s.doc.take eu) eu
      (literalWord (s.doc.getD 0 0)) (literalLenOf (s.doc.getD 0 0)))).1 = true := by
    have hh := hl
    rw [litIn_eq] at hh
    exact hh
  have hee_ln : eu = literalLenOf (s.doc.getD 0 0) :=
    (neLitRef_accept_iff (LitInput.mk false (s.doc.take eu) eu
      (literalWord (s.doc.getD 0 0)) (literalLenOf (s.doc.getD 0 0)))).mp hlclean |>.1
  have hbnds : 0 ≤ eu ∧ eu ≤ i.base.n ∧
      (eu < i.base.n → isWsSpace (s.doc.getD eu 0) = true) := by
    have hb := gapEndM_bounds s 0 i.base.n hnpos
    simpa [eu] using hb
  have heu_n : eu = i.base.n := by
    have h1 := hbnds.2.1
    omega
  have hraw : (gapEndM s 0 i.base.n (i.base.n - 0)).val = i.base.n := by
    show eu = i.base.n
    exact heu_n
  have hgc : (gapCheckM s (gapEndM s 0 i.base.n (i.base.n - 0)).val i.base.n
      (i.base.n - (gapEndM s 0 i.base.n (i.base.n - 0)).val)).val = none := by
    rw [hraw, Nat.sub_self]
    rfl
  have := scalar_litVal { base := i.base, p := 0, ip := i.base.n, k := 1 } s
    hnum hlit hl hgc hroom
  simpa [hpeek] using this

private theorem scalar_reject (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hl : ¬ (neLitRef (litIn s i.base.n)).1 = true) :
    (scalarAtM { base := i.base, p := 0, ip := i.base.n, k := 1 } s).val =
      some ({ s with error := some ⟨.invalid, .badLiteral,
        (neLitRef (litIn s i.base.n)).2.getD 0⟩ }, .invalid) := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hpeek : (peek s 0).val = s.doc.getD 0 0 := rfl
  have hnum : ¬ ((peek s 0).val = 0x2D ∨
      (0x30 ≤ (peek s 0).val ∧ (peek s 0).val ≤ 0x39)) := by
    rw [hpeek]
    rintro (h | ⟨h1, h2⟩) <;>
      (rcases hhead with h' | h' | h' <;> omega)
  have hlit : (peek s 0).val = 0x74 ∨ (peek s 0).val = 0x66 ∨
      (peek s 0).val = 0x6E := by
    rw [hpeek]; exact hhead
  have := scalar_litRefuse { base := i.base, p := 0, ip := i.base.n, k := 1 } s
    hnum hlit hl
  simpa [litIn] using this

private theorem walk_accept (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hl : (neLitRef (litIn s i.base.n)).1 = true) :
    walkRun i s = some (finalState (pushRecord s (literalTag (s.doc.getD 0 0)) 0
      (literalLenOf (s.doc.getD 0 0))), .ok) := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hcore : (parseValueAtCore (rootParseInput i) s).val =
      some (pushRecord s (literalTag (s.doc.getD 0 0)) 0
        (literalLenOf (s.doc.getD 0 0)), .ok) := by
    rw [show (parseValueAtCore (rootParseInput i) s).val =
      parseValueAtRun (rootParseInput i) s from rfl]
    rw [parseValueAt_root_val i s hep hnpos]
    rw [valueAtToken_root_val i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩]
    exact scalar_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
  have hq : ¬ (peekEp i.base 1).val < i.base.n := by
    rw [peekEp_val]
    have : i.base.ep.getD 1 0 = i.base.n := by simp [hep, literalStage]
    omega
  exact walk_ok_of_core_ok i s _ hcore hq

private theorem walk_reject (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hl : ¬ (neLitRef (litIn s i.base.n)).1 = true) :
    walkRun i s = some ({ s with error := some ⟨.invalid, .badLiteral,
      (neLitRef (litIn s i.base.n)).2.getD 0⟩ }, .invalid) := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hcore : (parseValueAtCore (rootParseInput i) s).val =
      some ({ s with error := some ⟨.invalid, .badLiteral,
        (neLitRef (litIn s i.base.n)).2.getD 0⟩ }, .invalid) := by
    rw [show (parseValueAtCore (rootParseInput i) s).val =
      parseValueAtRun (rootParseInput i) s from rfl]
    rw [parseValueAt_root_val i s hep hnpos]
    rw [valueAtToken_root_val i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩]
    exact scalar_reject i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
  exact walk_bad_of_core_bad i s _ hcore

theorem seq_link {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    valueAtTokenContract.pre (adaptValue (stagedInput i)) s := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hep0 : i.base.ep.getD 0 0 = 0 := by simp [hep, literalStage]
  have hep1 : i.base.ep.getD 1 0 = i.base.n := by simp [hep, literalStage]
  have heplen : 1 < i.base.ep.length := by simp [hep, literalStage]
  refine ⟨?_, Nat.zero_le _, heplen, rfl, ?_, ?_⟩
  · show PhasePre i.base s
    exact hphase.1
  · show i.base.ep.getD 1 0 ≤ i.base.n
    rw [hep1]
    exact Nat.le_refl _
  · show i.base.ep.getD 0 0 < i.base.ep.getD 1 0 ∨ i.base.n ≤ i.base.ep.getD 0 0
    left
    rw [hep0, hep1]
    exact hnpos


private theorem docBytes_length {s : PhaseState} {n : Nat} (hlen : n ≤ s.doc.length) :
    (docBytes s n).length = n := by
  unfold docBytes
  rw [bytesOf_length, List.length_take, Nat.min_eq_left hlen]

private theorem docBytes_none {s : PhaseState} {n : Nat} :
    (docBytes s n)[n]? = none := by
  unfold docBytes
  rw [bytesOf_getElem?_map, List.getElem?_take, if_neg (by omega)]
  rfl

private theorem prefix_of_accept (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hl : (neLitRef (litIn s i.base.n)).1 = true) :
    HasPrefixB (docBytes s i.base.n) 0 (literalBytes (s.doc.getD 0 0)) = true := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hlen_doc : i.base.n ≤ s.doc.length := hphase.1.docLen
  have hlclean : (neLitRef (LitInput.mk false
      (s.doc.take ((gapEndM s 0 i.base.n i.base.n).val))
      ((gapEndM s 0 i.base.n i.base.n).val) (literalWord (s.doc.getD 0 0))
      (literalLenOf (s.doc.getD 0 0)))).1 = true := by
    have hh := hl
    rw [litIn_eq] at hh
    exact hh
  obtain ⟨hee_ln, hall⟩ := (neLitRef_accept_iff _).mp hlclean
  have hee_ln' : (gapEndM s 0 i.base.n i.base.n).val =
      literalLenOf (s.doc.getD 0 0) := hee_ln
  have hbnds : 0 ≤ (gapEndM s 0 i.base.n i.base.n).val ∧
      (gapEndM s 0 i.base.n i.base.n).val ≤ i.base.n ∧
      ((gapEndM s 0 i.base.n i.base.n).val < i.base.n →
        isWsSpace (s.doc.getD (gapEndM s 0 i.base.n i.base.n).val 0) = true) := by
    have hb := gapEndM_bounds s 0 i.base.n hnpos
    simpa using hb
  have hee_n : (gapEndM s 0 i.base.n i.base.n).val = i.base.n := by
    have h1 := hbnds.2.1
    omega
  have hpre' : HasPrefixB (docBytes s i.base.n) 0 (bytesOf (literalOf (s.doc.getD 0 0))) = true := by
    rw [hasPrefix_lit_iff]
    intro j hj
    have hjln : j < literalLenOf (s.doc.getD 0 0) := by
      rw [← literalOf_length]; exact hj
    have hjlen : j < (literalOf (s.doc.getD 0 0)).length := hj
    have hje : j < (gapEndM s 0 i.base.n i.base.n).val := by
      rw [hee_ln']; exact hjln
    have hjn : j < i.base.n := by rw [← hee_n]; exact hje
    have hd : s.doc.getD j 0 = (literalOf (s.doc.getD 0 0)).getD j 0 := by
      have h1 := hall j hjln
      have htake : (s.doc.take (gapEndM s 0 i.base.n i.base.n).val).getD j 0 =
          s.doc.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos hje]
      have h2 := litByte_literalOf (c := s.doc.getD 0 0) (j := j) hjlen
      rw [← htake, h1, ← h2]
    have hdlt : (literalOf (s.doc.getD 0 0)).getD j 0 < 256 := literalOf_getD_lt hjlen
    simpa only [Nat.zero_add] using
      (docBytes_getElem? hjn hlen_doc hdlt (fun k hk => hbytes k hk)).mpr hd
  rw [literalBytes_eq]
  exact hpre'

private theorem accept_of_prefix (i : EntryInput) (s : PhaseState) (h : CoveredPre i s)
    (hpre : HasPrefixB (docBytes s i.base.n) 0 (literalBytes (s.doc.getD 0 0)) = true) :
    (neLitRef (litIn s i.base.n)).1 = true := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hlen_doc : i.base.n ≤ s.doc.length := hphase.1.docLen
  have hpre' : HasPrefixB (docBytes s i.base.n) 0 (bytesOf (literalOf (s.doc.getD 0 0))) = true := by
    rwa [literalBytes_eq] at hpre
  have hall := (hasPrefix_lit_iff).mp hpre'
  have hlen_le : (literalOf (s.doc.getD 0 0)).length ≤ i.base.n := by
    by_cases hlt : i.base.n < (literalOf (s.doc.getD 0 0)).length
    · exfalso
      have hsome := hall i.base.n hlt
      have hnone : (docBytes s i.base.n)[0 + i.base.n]? = none := by
        rw [Nat.zero_add]
        exact docBytes_none
      rw [hnone] at hsome
      cases hsome
    · omega
  have heqlen : (literalOf (s.doc.getD 0 0)).length = i.base.n := by
    apply Nat.le_antisymm hlen_le
    rw [literalOf_length]
    exact hle
  have hbnds : 0 ≤ (gapEndM s 0 i.base.n i.base.n).val ∧
      (gapEndM s 0 i.base.n i.base.n).val ≤ i.base.n ∧
      ((gapEndM s 0 i.base.n i.base.n).val < i.base.n →
        isWsSpace (s.doc.getD (gapEndM s 0 i.base.n i.base.n).val 0) = true) := by
    have hb := gapEndM_bounds s 0 i.base.n hnpos
    simpa using hb
  have hee_len : (gapEndM s 0 i.base.n i.base.n).val =
      (literalOf (s.doc.getD 0 0)).length := by
    by_cases hlt : (gapEndM s 0 i.base.n i.base.n).val < i.base.n
    · exfalso
      have hee_lt : (gapEndM s 0 i.base.n i.base.n).val <
          (literalOf (s.doc.getD 0 0)).length := by omega
      have hsome := hall (gapEndM s 0 i.base.n i.base.n).val hee_lt
      have hje : (gapEndM s 0 i.base.n i.base.n).val < i.base.n := hlt
      have hd : s.doc.getD (gapEndM s 0 i.base.n i.base.n).val 0 =
          (literalOf (s.doc.getD 0 0)).getD (gapEndM s 0 i.base.n i.base.n).val 0 := by
        have hdlt : (literalOf (s.doc.getD 0 0)).getD
            (gapEndM s 0 i.base.n i.base.n).val 0 < 256 := literalOf_getD_lt hee_lt
        have hlookup := (docBytes_getElem? hje hlen_doc hdlt
          (fun k hk => hbytes k hk)).mp (by simpa only [Nat.zero_add] using hsome)
        exact hlookup
      have hws := hbnds.2.2 hlt
      have hnonws : isWsSpace ((literalOf (s.doc.getD 0 0)).getD
          (gapEndM s 0 i.base.n i.base.n).val 0) = false :=
        literalByte_not_ws (c := s.doc.getD 0 0) (j := (gapEndM s 0 i.base.n i.base.n).val)
          hee_lt
      rw [← hd] at hnonws
      rw [hws] at hnonws
      cases hnonws
    · have h1 := hbnds.2.1
      omega
  have hlclean : (neLitRef (LitInput.mk false
      (s.doc.take ((gapEndM s 0 i.base.n i.base.n).val))
      ((gapEndM s 0 i.base.n i.base.n).val) (literalWord (s.doc.getD 0 0))
      (literalLenOf (s.doc.getD 0 0)))).1 = true := by
    apply (neLitRef_accept_iff _).mpr
    constructor
    · show (gapEndM s 0 i.base.n i.base.n).val = literalLenOf (s.doc.getD 0 0)
      rw [hee_len]
      exact literalOf_length (s.doc.getD 0 0)
    · intro j hj
      have hjlen : j < (literalOf (s.doc.getD 0 0)).length := by
        rw [literalOf_length]; exact hj
      have hjn : j < i.base.n := by rw [← heqlen]; exact hjlen
      have hje : j < (gapEndM s 0 i.base.n i.base.n).val := by rw [hee_len]; exact hjlen
      have hsome := hall j hjlen
      have hd : s.doc.getD j 0 = (literalOf (s.doc.getD 0 0)).getD j 0 := by
        have hdlt : (literalOf (s.doc.getD 0 0)).getD j 0 < 256 := literalOf_getD_lt hjlen
        exact (docBytes_getElem? hjn hlen_doc hdlt (fun k hk => hbytes k hk)).mp
          (by simpa only [Nat.zero_add] using hsome)
      have htake : (s.doc.take (gapEndM s 0 i.base.n i.base.n).val).getD j 0 =
          s.doc.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos hje]
      have h2 := litByte_literalOf (c := s.doc.getD 0 0) (j := j) hjlen
      rw [htake, hd, ← h2]
  rw [litIn_eq]
  exact hlclean

theorem accepts_iff_reference {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) :
    (∃ s', walkRun i s = some (s', .ok)) ↔
      ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hlen_doc : i.base.n ≤ s.doc.length := hphase.1.docLen
  have hc : s.doc.getD 0 0 = 0x74 ∨ s.doc.getD 0 0 = 0x66 ∨
      s.doc.getD 0 0 = 0x6E := hhead
  have hb0 : (docBytes s i.base.n)[0]? = some (UInt8.ofNat (s.doc.getD 0 0)) := by
    have hdlt : s.doc.getD 0 0 < 256 := hbytes 0 hnpos
    exact (docBytes_getElem? hnpos hlen_doc hdlt (fun k hk => hbytes k hk)).mpr rfl
  have hlenC : (docBytes s i.base.n).length ≤ literalLenOf (s.doc.getD 0 0) := by
    rw [docBytes_length hlen_doc]
    exact hle
  constructor
  · rintro ⟨s', hr⟩
    by_cases hl : (neLitRef (litIn s i.base.n)).1 = true
    · have hpre := prefix_of_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
      exact ⟨_, parseBytes_lit_ok hc hb0 hlenC hpre⟩
    · have hbad := walk_reject i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
      rw [hbad] at hr
      cases hr
  · rintro ⟨tape, hok⟩
    by_cases hpre : HasPrefixB (docBytes s i.base.n) 0
        (literalBytes (s.doc.getD 0 0)) = true
    · have hl := accept_of_prefix i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hpre
      exact ⟨_, walk_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl⟩
    · have hfalse : HasPrefixB (docBytes s i.base.n) 0
          (literalBytes (s.doc.getD 0 0)) = false := by
        cases hp : HasPrefixB (docBytes s i.base.n) 0
            (literalBytes (s.doc.getD 0 0)) with
        | false => rfl
        | true => exact absurd hp hpre
      have herr := parseBytes_lit_error hc hb0 hlenC hfalse
      rw [herr] at hok
      cases hok

theorem reject_error {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {s' : PhaseState} {r : LoadsResult}
    (hr : walkRun i s = some (s', r)) (hbad : r = .invalid) :
    ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error e ∧
      s'.error = pinError (s.doc.take i.base.n) i.base.n e ∧
      s'.refusal = s.refusal ∧ s'.tape = s.tape ∧ s'.count = s.count := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hlen_doc : i.base.n ≤ s.doc.length := hphase.1.docLen
  have hc : s.doc.getD 0 0 = 0x74 ∨ s.doc.getD 0 0 = 0x66 ∨
      s.doc.getD 0 0 = 0x6E := hhead
  have hb0 : (docBytes s i.base.n)[0]? = some (UInt8.ofNat (s.doc.getD 0 0)) := by
    have hdlt : s.doc.getD 0 0 < 256 := hbytes 0 hnpos
    exact (docBytes_getElem? hnpos hlen_doc hdlt (fun k hk => hbytes k hk)).mpr rfl
  have hlenC : (docBytes s i.base.n).length ≤ literalLenOf (s.doc.getD 0 0) := by
    rw [docBytes_length hlen_doc]
    exact hle
  by_cases hl : (neLitRef (litIn s i.base.n)).1 = true
  · have hok := walk_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
    rw [hok] at hr
    rw [hbad] at hr
    cases hr
  · have hrej := walk_reject i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
    rw [hrej] at hr
    have hpair := Option.some.inj hr
    cases hpair
    have hfalse : HasPrefixB (docBytes s i.base.n) 0
        (literalBytes (s.doc.getD 0 0)) = false := by
      cases hp : HasPrefixB (docBytes s i.base.n) 0
          (literalBytes (s.doc.getD 0 0)) with
      | false => rfl
      | true => exact absurd (accept_of_prefix i s
          ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hp) hl
    have hrejclean : (neLitRef (LitInput.mk false
        (s.doc.take ((gapEndM s 0 i.base.n i.base.n).val))
        ((gapEndM s 0 i.base.n i.base.n).val) (literalWord (s.doc.getD 0 0))
        (literalLenOf (s.doc.getD 0 0)))).1 = false := by
      cases hb : (neLitRef (LitInput.mk false
          (s.doc.take ((gapEndM s 0 i.base.n i.base.n).val))
          ((gapEndM s 0 i.base.n i.base.n).val) (literalWord (s.doc.getD 0 0))
          (literalLenOf (s.doc.getD 0 0)))).1 with
      | false => rfl
      | true => exact absurd (by rw [litIn_eq]; exact hb) hl
    have hoff := neLitRef_off_eq_firstDiff
      (s := s) (c := s.doc.getD 0 0) (n := i.base.n)
      (ee := (gapEndM s 0 i.base.n i.base.n).val)
      hc hn1 hle rfl hlen_doc hbytes rfl hrejclean
    have hpin : pinError (s.doc.take i.base.n) i.base.n
        (.invalid (.badLiteral 0 (literalBytes (s.doc.getD 0 0)))) =
        some ⟨.invalid, .badLiteral,
          firstDiff s.doc i.base.n 0 (literalOf (s.doc.getD 0 0))⟩ := by
      simp only [pinError]
      rw [literalBytes_toNat, firstDiff_take]
    refine ⟨.invalid (.badLiteral 0 (literalBytes (s.doc.getD 0 0))),
      parseBytes_lit_error hc hb0 hlenC hfalse, ?_, rfl, rfl, rfl⟩
    rw [litIn_eq, hpin, hoff]

theorem accept_tape {i : EntryInput} {s : PhaseState} (h : CoveredPre i s)
    {s' : PhaseState} {r : LoadsResult}
    (hr : walkRun i s = some (s', r)) (hok : r = .ok) :
    ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape ∧
      s'.tape = packedTokens tape.tokens ∧
      s'.count = tape.tokens.length ∧
      s'.error = some ⟨.ok, .none, 0⟩ ∧
      s'.refusal = s.refusal := by
  obtain ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ := h
  have hnpos : 0 < i.base.n := by omega
  have hlen_doc : i.base.n ≤ s.doc.length := hphase.1.docLen
  have htape : s.tape = [] := hphase.2.1
  have hcount : s.count = 0 := hphase.2.2.1
  have hc : s.doc.getD 0 0 = 0x74 ∨ s.doc.getD 0 0 = 0x66 ∨
      s.doc.getD 0 0 = 0x6E := hhead
  have hb0 : (docBytes s i.base.n)[0]? = some (UInt8.ofNat (s.doc.getD 0 0)) := by
    have hdlt : s.doc.getD 0 0 < 256 := hbytes 0 hnpos
    exact (docBytes_getElem? hnpos hlen_doc hdlt (fun k hk => hbytes k hk)).mpr rfl
  have hlenC : (docBytes s i.base.n).length ≤ literalLenOf (s.doc.getD 0 0) := by
    rw [docBytes_length hlen_doc]
    exact hle
  by_cases hl : (neLitRef (litIn s i.base.n)).1 = true
  · have hwalk := walk_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
    rw [hwalk] at hr
    have hpair := Option.some.inj hr
    cases hpair
    have hpre := prefix_of_accept i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
    have hokp := parseBytes_lit_ok hc hb0 hlenC hpre
    refine ⟨⟨docBytes s i.base.n, [literalToken (s.doc.getD 0 0)]⟩, hokp, ?_, ?_, ?_, ?_⟩
    · simp [finalState, pushRecord, packedTokens, htape]
      have hc' : s.doc[0]?.getD 0 = 0x74 ∨ s.doc[0]?.getD 0 = 0x66 ∨
          s.doc[0]?.getD 0 = 0x6E := hc
      rw [packedToken_literalToken (c := s.doc[0]?.getD 0) hc']
    · simp [finalState, pushRecord, htape]
    · simp [finalState]
    · simp [finalState, pushRecord]
  · have hrej := walk_reject i s ⟨hphase, hpad, hep, hn1, hhead, hle, hbytes⟩ hl
    rw [hrej] at hr
    rw [hok] at hr
    cases hr

/-! ## Non-triviality witnesses -/

private def trueState : PhaseState :=
  { doc := [0x74, 0x72, 0x75, 0x65], win := [0x74, 0x72, 0x75, 0x65],
    scratch := [], tape := [], count := 0, capacity := 8, anyHi := false,
    error := none, refusal := none }

private def trueInput : EntryInput where
  cfg := { validateOnly := false, «empty» := false, policy := false, paddedBase := false, fastNum := false }
  base := { n := 4, ep := literalStage 4, xp := [], nxp := 0, depthLimit := 520 }

private def truState : PhaseState :=
  { doc := [0x74, 0x72, 0x75], win := [0x74, 0x72, 0x75],
    scratch := [], tape := [], count := 0, capacity := 8, anyHi := false,
    error := none, refusal := none }

private def truInput : EntryInput where
  cfg := { validateOnly := false, «empty» := false, policy := false, paddedBase := false, fastNum := false }
  base := { n := 3, ep := literalStage 3, xp := [], nxp := 0, depthLimit := 520 }

private def trXeState : PhaseState :=
  { doc := [0x74, 0x72, 0x58, 0x65], win := [0x74, 0x72, 0x58, 0x65],
    scratch := [], tape := [], count := 0, capacity := 8, anyHi := false,
    error := none, refusal := none }

private def trXeInput : EntryInput where
  cfg := { validateOnly := false, «empty» := false, policy := false, paddedBase := false, fastNum := false }
  base := { n := 4, ep := literalStage 4, xp := [], nxp := 0, depthLimit := 520 }

private theorem true_covered : CoveredPre trueInput trueState := by
  refine ⟨⟨⟨rfl, by simp [trueInput, trueState], by simp [trueInput, trueState],
    by simp [trueInput, trueState], rfl, by simp [trueInput, literalStage],
    by simp [trueInput], by simp [trueInput, maxDepthBound]⟩,
    rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [trueInput],
    Or.inl rfl, by simp [trueInput, trueState, literalLenOf], ?_⟩
  intro j hj
  have hd : trueState.doc = [0x74, 0x72, 0x75, 0x65] := rfl
  have hn : trueInput.base.n = 4 := rfl
  rw [hn] at hj
  match j, hj with
  | 0, _ => rw [hd]; decide
  | 1, _ => rw [hd]; decide
  | 2, _ => rw [hd]; decide
  | 3, _ => rw [hd]; decide
  | k + 4, hk => rw [hd]; exfalso; omega

private theorem tru_covered : CoveredPre truInput truState := by
  refine ⟨⟨⟨rfl, by simp [truInput, truState], by simp [truInput, truState],
    by simp [truInput, truState], rfl, by simp [truInput, literalStage],
    by simp [truInput], by simp [truInput, maxDepthBound]⟩,
    rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [truInput],
    Or.inl rfl, by simp [truInput, truState, literalLenOf], ?_⟩
  intro j hj
  have hd : truState.doc = [0x74, 0x72, 0x75] := rfl
  have hn : truInput.base.n = 3 := rfl
  rw [hn] at hj
  match j, hj with
  | 0, _ => rw [hd]; decide
  | 1, _ => rw [hd]; decide
  | 2, _ => rw [hd]; decide
  | k + 3, hk => rw [hd]; exfalso; omega

private theorem trXe_covered : CoveredPre trXeInput trXeState := by
  refine ⟨⟨⟨rfl, by simp [trXeInput, trXeState], by simp [trXeInput, trXeState],
    by simp [trXeInput, trXeState], rfl, by simp [trXeInput, literalStage],
    by simp [trXeInput], by simp [trXeInput, maxDepthBound]⟩,
    rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [trXeInput],
    Or.inl rfl, by simp [trXeInput, trXeState, literalLenOf], ?_⟩
  intro j hj
  have hd : trXeState.doc = [0x74, 0x72, 0x58, 0x65] := rfl
  have hn : trXeInput.base.n = 4 := rfl
  rw [hn] at hj
  match j, hj with
  | 0, _ => rw [hd]; decide
  | 1, _ => rw [hd]; decide
  | 2, _ => rw [hd]; decide
  | 3, _ => rw [hd]; decide
  | k + 4, hk => rw [hd]; exfalso; omega

example : ∃ s', walkRun trueInput trueState = some (s', .ok) := by
  have h : CoveredPre trueInput trueState := true_covered
  have hpre : HasPrefixB (docBytes trueState trueInput.base.n) 0
      (literalBytes (trueState.doc.getD 0 0)) = true := by decide
  exact ⟨_, walk_accept trueInput trueState h
    (accept_of_prefix trueInput trueState h hpre)⟩

example : ∃ s', walkRun truInput truState = some (s', .invalid) := by
  have h : CoveredPre truInput truState := tru_covered
  have hpre : HasPrefixB (docBytes truState truInput.base.n) 0
      (literalBytes (truState.doc.getD 0 0)) = false := by decide
  have hl : ¬ (neLitRef (litIn truState truInput.base.n)).1 = true := by
    intro hh
    have hp := prefix_of_accept truInput truState h hh
    rw [hpre] at hp
    cases hp
  exact ⟨_, walk_reject truInput truState h hl⟩

example : ∃ s', walkRun trXeInput trXeState = some (s', .invalid) := by
  have h : CoveredPre trXeInput trXeState := trXe_covered
  have hpre : HasPrefixB (docBytes trXeState trXeInput.base.n) 0
      (literalBytes (trXeState.doc.getD 0 0)) = false := by decide
  have hl : ¬ (neLitRef (litIn trXeState trXeInput.base.n)).1 = true := by
    intro hh
    have hp := prefix_of_accept trXeInput trXeState h hh
    rw [hpre] at hp
    cases hp
  exact ⟨_, walk_reject trXeInput trXeState h hl⟩

#print axioms seq_link
#print axioms accepts_iff_reference
#print axioms reject_error
#print axioms accept_tape

end Entry

end Zjson.ParserProof.Reference
