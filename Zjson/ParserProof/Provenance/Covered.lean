/-
# The covered-run bridge

`Covered.lean` ties the finite push-form table of `Tape.lean` to the full walk
model. On a `CoveredPre` input — the root precondition, the literal staged entry
array, a nonempty document headed by one of the three keyword bytes and no
longer than that keyword's length — every word the model records in
`(walkFull i s).state.tape` is one of the recorded push forms at its site.

The proof follows the pinned root (`walk.zig:767-831`) and first-byte dispatch
(`walk.zig:435-484`): the staged entry sends the dispatch to position `0` with
`ip = ep[1] = n`, the literal branch reaches the scalar run
(`walk.zig:681-765`), and the root's trailing check reads `ep[r.k] = n`, so an
accepted literal finalizes over the single scalar record while a rejected run
keeps the empty incoming tape. The literal acceptance is the model's own
`neLitRef` guard on the staged gap, so the recorded word is exactly the
constructor's push.

Anchors: `Zjson/ParserProof/ModelFull/GapTrailing.lean:43,54-58` (root),
`Zjson/ParserProof/ModelFull/Containers.lean:130` (`valueAtFull`),
`Zjson/ParserProof/ModelFull/Contracts.lean:43` (`scalarAtRun`),
`Zjson/ParserProof/Agreement/ContractScalar.lean:306,331,354` (the literal
run outcomes), `Zjson/ParserProof/Agreement/Defs.lean:124-133` (`CoveredPre`).
-/
import Zjson.ParserProof.Provenance.Tape
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.ModelFull.Contracts
import Zjson.ParserProof.Agreement.ContractScalar

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.Provenance

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The lexeme-end scan never passes its `ip` -/

private theorem M_val_bind {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).val = (f m.val).val := rfl
#print axioms M_val_bind

private theorem M_val_pure {α : Type} (a : α) : (M.pure a).val = a := rfl
#print axioms M_val_pure

private theorem gapScanM_succ (s : PhaseState) (e ip f : Nat) :
    gapScanM s e ip (f + 1) =
      (if e < ip then
        M.bind (peek s e) (fun b =>
          if isWsSpace b then M.pure e else gapScanM s (e + 1) ip f)
       else M.pure e) := rfl
#print axioms gapScanM_succ

private theorem gapScanM_val_le (s : PhaseState) (ip : Nat) :
    ∀ (e f : Nat), e ≤ ip → (gapScanM s e ip f).val ≤ ip := by
  intro e f
  induction f generalizing e with
  | zero =>
      intro he
      exact he
  | succ f ih =>
      intro he
      rw [gapScanM_succ]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [M_val_bind]
        by_cases hw : isWsSpace (peek s e).val = true
        · rw [if_pos hw]
          exact he
        · rw [if_neg hw]
          exact ih (e + 1) (by omega)
      · rw [if_neg hlt]
        exact he
#print axioms gapScanM_val_le

private theorem gapEndM_val_le (s : PhaseState) (p ip : Nat) :
    ∀ f, p ≤ ip → (gapEndM s p ip f).val ≤ ip := by
  intro f
  induction f with
  | zero =>
      intro h
      rw [gapEndM_zero]
      exact h
  | succ f ih =>
      intro h
      rw [gapEndM_succ]
      by_cases hip : ip ≤ p
      · rw [if_pos hip]
        exact h
      · rw [if_neg hip]
        simp only [M_val_bind]
        by_cases hw : isWsSpace (peek s (ip - 1)).val = true
        · rw [if_pos hw]
          exact gapScanM_val_le s ip p f h
        · rw [if_neg hw]
          exact Nat.le_refl ip
#print axioms gapEndM_val_le

/-! ## The covered root -/

/-- On a covered input, every word the full walk records is the push form of the
literal branch at its site. -/
theorem covered_walk_tape_emitted {i : EntryInput} {s : PhaseState}
    (hpre : CoveredPre i s) :
    ∀ w ∈ (walkFull i s).state.tape,
      ∃ tag start stop, w = packedWord tag start stop ∧
        Emitted s i.base.n tag start stop := by
  obtain ⟨⟨hphase, htape, hcount, herr, href⟩, hpad, hep, hn1, hhead, hle, hbytes⟩ := hpre
  have hnpos : 0 < i.base.n := by omega
  have hroom : s.count < s.capacity := hphase.room
  -- The scalar run's precondition at the staged dispatch.
  have hscpre : scalarAtContract.pre
      { base := i.base, p := 0, ip := i.base.n, k := 1 } s := by
    refine ⟨hphase, hnpos, ?_, ?_, Nat.le_refl i.base.n⟩
    · rw [hep]
      simp only [literalStage, List.length_cons, List.length_replicate]
      omega
    · rw [hep]
      simp [literalStage]
  have hsp : scalarPreB
      { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s = true :=
    (scalarPreB_iff
      { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s).2 hscpre
  -- The dispatch's first byte is a keyword byte, not a number or container.
  have hnum : ¬ ((peek s 0).val = 0x2D ∨
      (0x30 ≤ (peek s 0).val ∧ (peek s 0).val ≤ 0x39)) := by
    rw [show (peek s 0).val = s.doc.getD 0 0 from rfl]
    rintro (h | ⟨h1, h2⟩) <;>
      (rcases hhead with h' | h' | h' <;> omega)
  have hlit : (peek s 0).val = 0x74 ∨ (peek s 0).val = 0x66 ∨
      (peek s 0).val = 0x6E := by
    rw [show (peek s 0).val = s.doc.getD 0 0 from rfl]
    exact hhead
  have h7B : s.doc.getD 0 0 ≠ 0x7B := by
    rintro h
    rcases hhead with h' | h' | h' <;> omega
  have h5B : s.doc.getD 0 0 ≠ 0x5B := by
    rintro h
    rcases hhead with h' | h' | h' <;> omega
  have h22 : s.doc.getD 0 0 ≠ 0x22 := by
    rintro h
    rcases hhead with h' | h' | h' <;> omega
  have hstart : scalarStart (s.doc.getD 0 0) = true := by
    rcases hhead with h | h | h <;> rw [h] <;> decide
  -- The staged dispatch reduces to the scalar run.
  have hvalue :
      valueAtFull (machineFuel i.base)
        { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s =
      scalarFull
        { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s := by
    rw [show machineFuel i.base = 2 * (i.base.ep.length + 1) + 4 from rfl]
    simp only [valueAtFull]
    rw [if_neg (by show ¬ i.base.n ≤ 0; omega)]
    rw [if_neg h7B]
    rw [if_neg h5B]
    rw [if_neg h22]
    rw [if_pos hstart]
    rw [if_pos hroom]
  have hparse :
      parseValueAtFull { base := i.base, depth := 0, k := 0 } s =
      valueAtFull (machineFuel i.base)
        { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s := by
    have hcond : 0 + 1 < i.base.ep.length ∧ epAt i.base (0 + 1) ≤ i.base.n ∧
        (epAt i.base 0 < epAt i.base (0 + 1) ∨ i.base.n ≤ epAt i.base 0) := by
      simp only [epAt, hep, literalStage]
      refine ⟨?_, ?_, Or.inl ?_⟩
      · simp only [List.length_cons, List.length_replicate]
        omega
      · simpa using Nat.le_refl i.base.n
      · simpa using hnpos
    unfold parseValueAtFull
    rw [if_pos hcond]
    simp only [epAt, hep, literalStage]
    rfl
  -- The two scalar-run outcomes: an accepted literal or a clean rejection.
  by_cases hlc : (neLitRef (LitInput.mk false
      ((s.doc.drop 0).take
        ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
      ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0)
      (literalWord (peek s 0).val)
      (literalLenOf (peek s 0).val))).1 = true
  · cases hgc : (gapCheckM s
        (gapEndM s 0 i.base.n (i.base.n - 0)).val i.base.n
        (i.base.n - (gapEndM s 0 i.base.n (i.base.n - 0)).val)).val with
    | none =>
        have hval := scalar_litVal
          { base := i.base, p := 0, ip := i.base.n, k := 1 } s
          hnum hlit hlc hgc hroom
        have hrun : scalarAtRun
            { base := i.base, p := 0, ip := i.base.n, k := 1 } s =
            some (pushRecord s (literalTag ((peek s 0).val)) 0
              (0 + literalLenOf ((peek s 0).val)), .ok) := hval
        have hsf : scalarFull
            { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s =
            ⟨pushRecord s (literalTag ((peek s 0).val)) 0
              (0 + literalLenOf ((peek s 0).val)), 1, .ok⟩ := by
          simp [scalarFull, if_pos hsp, hrun]
        have hwalk : walkFull i s =
            ⟨{ pushRecord s (literalTag ((peek s 0).val)) 0
                  (0 + literalLenOf ((peek s 0).val)) with
                count := (pushRecord s (literalTag ((peek s 0).val)) 0
                  (0 + literalLenOf ((peek s 0).val))).tape.length
                error := some ⟨.ok, .none, 0⟩ }, 1, .ok⟩ := by
          unfold walkFull rootCheck
          rw [hparse, hvalue, hsf]
          rw [if_pos (by rfl)]
          rw [if_neg (by
            show ¬ epAt i.base 1 < i.base.n
            rw [epAt]
            simp [hep, literalStage])]
          rfl
        have htape' : (walkFull i s).state.tape =
            [packedWord (literalTag ((peek s 0).val)) 0
              (0 + literalLenOf ((peek s 0).val))] := by
          rw [hwalk]
          simp [pushRecord, htape]
        intro w hw
        rw [htape'] at hw
        rw [List.mem_singleton] at hw
        have hee : (gapEndM s 0 i.base.n (i.base.n - 0)).val ≤ i.base.n :=
          gapEndM_val_le s 0 i.base.n (i.base.n - 0) (by omega)
        rcases hhead with hc | hc | hc
        · have hcp : (peek s 0).val = 0x74 := by
            rw [show (peek s 0).val = s.doc.getD 0 0 from rfl]
            exact hc
          have hacc : (neLitRef
              ⟨false, (s.doc.drop 0).take
                  ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0),
                (gapEndM s 0 i.base.n (i.base.n - 0)).val - 0,
                LIT_TRUE, 4⟩).1 = true := by
            have hh := hlc
            rw [hcp] at hh
            simpa [literalWord, literalLenOf] using hh
          refine ⟨TAG_TRUE, 0, 4, ?_, ?_⟩
          · rw [hw, hcp]
            simp [literalTag, literalLenOf]
          · exact Emitted.literalTrue (s := s) (n := i.base.n) (p := 0)
              (ip := (gapEndM s 0 i.base.n (i.base.n - 0)).val)
              (q := (s.doc.drop 0).take
                ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
              hacc (by omega) hee
        · have hcp : (peek s 0).val = 0x66 := by
            rw [show (peek s 0).val = s.doc.getD 0 0 from rfl]
            exact hc
          have hacc : (neLitRef
              ⟨false, (s.doc.drop 0).take
                  ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0),
                (gapEndM s 0 i.base.n (i.base.n - 0)).val - 0,
                LIT_FALSE, 5⟩).1 = true := by
            have hh := hlc
            rw [hcp] at hh
            simpa [literalWord, literalLenOf] using hh
          refine ⟨TAG_FALSE, 0, 5, ?_, ?_⟩
          · rw [hw, hcp]
            simp [literalTag, literalLenOf]
          · exact Emitted.literalFalse (s := s) (n := i.base.n) (p := 0)
              (ip := (gapEndM s 0 i.base.n (i.base.n - 0)).val)
              (q := (s.doc.drop 0).take
                ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
              hacc (by omega) hee
        · have hcp : (peek s 0).val = 0x6E := by
            rw [show (peek s 0).val = s.doc.getD 0 0 from rfl]
            exact hc
          have hacc : (neLitRef
              ⟨false, (s.doc.drop 0).take
                  ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0),
                (gapEndM s 0 i.base.n (i.base.n - 0)).val - 0,
                LIT_NULL, 4⟩).1 = true := by
            have hh := hlc
            rw [hcp] at hh
            simpa [literalWord, literalLenOf] using hh
          refine ⟨TAG_NULL, 0, 4, ?_, ?_⟩
          · rw [hw, hcp]
            simp [literalTag, literalLenOf]
          · exact Emitted.literalNull (s := s) (n := i.base.n) (p := 0)
              (ip := (gapEndM s 0 i.base.n (i.base.n - 0)).val)
              (q := (s.doc.drop 0).take
                ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
              hacc (by omega) hee
    | some q =>
        have hval := scalar_litGapRefuse
          { base := i.base, p := 0, ip := i.base.n, k := 1 } s
          hnum hlit hlc hgc
        have hrun : scalarAtRun
            { base := i.base, p := 0, ip := i.base.n, k := 1 } s =
            some ({ s with error := some ⟨.invalid, .unexpectedByte, q⟩ },
              .invalid) := hval
        have hsf : scalarFull
            { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s =
            ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, 1,
              .invalid⟩ := by
          simp [scalarFull, if_pos hsp, hrun]
        have hwalk : walkFull i s =
            ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, 1,
              .invalid⟩ := by
          unfold walkFull rootCheck
          rw [hparse, hvalue, hsf]
          simp
        have htape_empty : (walkFull i s).state.tape = [] := by
          rw [hwalk]
          simp [htape]
        intro w hw
        rw [htape_empty] at hw
        simp at hw
  · have hval := scalar_litRefuse
        { base := i.base, p := 0, ip := i.base.n, k := 1 } s
        hnum hlit hlc
    have hrun : scalarAtRun
        { base := i.base, p := 0, ip := i.base.n, k := 1 } s =
        some ({ s with error := some ⟨.invalid, .badLiteral,
          0 + (neLitRef (LitInput.mk false
            ((s.doc.drop 0).take
              ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
            ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0)
            (literalWord (peek s 0).val)
            (literalLenOf (peek s 0).val))).2.getD 0⟩ }, .invalid) := hval
    have hsf : scalarFull
        { base := i.base, p := 0, depth := 0, k := 1, ip := i.base.n } s =
        ⟨{ s with error := some ⟨.invalid, .badLiteral,
          0 + (neLitRef (LitInput.mk false
            ((s.doc.drop 0).take
              ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
            ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0)
            (literalWord (peek s 0).val)
            (literalLenOf (peek s 0).val))).2.getD 0⟩ }, 1, .invalid⟩ := by
      simp [scalarFull, if_pos hsp, hrun]
    have hwalk : walkFull i s =
        ⟨{ s with error := some ⟨.invalid, .badLiteral,
          0 + (neLitRef (LitInput.mk false
            ((s.doc.drop 0).take
              ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0))
            ((gapEndM s 0 i.base.n (i.base.n - 0)).val - 0)
            (literalWord (peek s 0).val)
            (literalLenOf (peek s 0).val))).2.getD 0⟩ }, 1, .invalid⟩ := by
      unfold walkFull rootCheck
      rw [hparse, hvalue, hsf]
      simp
    have htape_empty : (walkFull i s).state.tape = [] := by
      rw [hwalk]
      simp [htape]
    intro w hw
    rw [htape_empty] at hw
    simp at hw
#print axioms covered_walk_tape_emitted

/-! ## Witness and negative control

The `true` covered input records exactly the single `literalTrue` word, and the
truncated `tru` input is rejected without recording one. -/

private def trueState : PhaseState :=
  { doc := [0x74, 0x72, 0x75, 0x65]
    win := [0x74, 0x72, 0x75, 0x65]
    scratch := []
    tape := []
    count := 0
    capacity := 8
    anyHi := false
    error := none
    refusal := none }

private def trueInput : EntryInput where
  cfg := { validateOnly := false, «empty» := false, policy := false,
           paddedBase := false, fastNum := false }
  base := { n := 4, ep := literalStage 4, xp := [], nxp := 0, depthLimit := 520 }

private theorem true_covered_pre : CoveredPre trueInput trueState := by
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
#print axioms true_covered_pre

/-- Witness: the `true` covered input records exactly the `literalTrue` push. -/
theorem covered_true_tape_emitted :
    (walkFull trueInput trueState).state.tape = [packedWord TAG_TRUE 0 4] ∧
    (∃ tag start stop, packedWord TAG_TRUE 0 4 = packedWord tag start stop ∧
      Emitted trueState trueInput.base.n tag start stop) := by
  refine ⟨?_, ⟨TAG_TRUE, 0, 4, rfl, ?_⟩⟩
  · with_unfolding_all rfl
  · exact Emitted.literalTrue (s := trueState) (n := trueInput.base.n) (p := 0)
      (ip := 4) (q := (trueState.doc.drop 0).take 4)
      (by decide) (by decide) (by decide)
#print axioms covered_true_tape_emitted

private def truState : PhaseState :=
  { doc := [0x74, 0x72, 0x75]
    win := [0x74, 0x72, 0x75]
    scratch := []
    tape := []
    count := 0
    capacity := 8
    anyHi := false
    error := none
    refusal := none }

private def truInput : EntryInput where
  cfg := { validateOnly := false, «empty» := false, policy := false,
           paddedBase := false, fastNum := false }
  base := { n := 3, ep := literalStage 3, xp := [], nxp := 0, depthLimit := 520 }

private theorem tru_covered_pre : CoveredPre truInput truState := by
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
#print axioms tru_covered_pre

/-- Negative control: the truncated `tru` covered input records no word. -/
theorem covered_truncated_tape_empty :
    (walkFull truInput truState).state.tape = [] := by
  with_unfolding_all rfl
#print axioms covered_truncated_tape_empty

end Zjson.ParserProof.Provenance
