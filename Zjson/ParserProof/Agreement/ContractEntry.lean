/-
# Entry runs: parse dispatch and the covered walk

The staged parse dispatcher reads the consumed value position and the next entry,
checks the caller's staging link, and calls the first-byte dispatch; the root walk
runs the dispatcher at depth zero and cursor zero, checks for trailing data, and
finalizes the public success or propagates the rejection. The wrappers are the
root run itself. The dispatch's exact behaviour is consumed from
`ContractScalar.valueAtToken_exact`; these modules add no theorem about the
compiled Zig body.
-/
import Zjson.ParserProof.Agreement.ContractScalar

set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.Agreement

open Zjson.ParserProof.Core

/-! ## Instrumented-monad equations -/

private theorem peekEp_val (i : PhaseInput) (k : Nat) : (peekEp i k).val = i.ep.getD k 0 := rfl

/-! ## The staged parse dispatch -/

def parseValueAtCore (i : ParseInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  M.bind (peekEp i.base i.k) (fun p =>
    M.bind (peekEp i.base (i.k + 1)) (fun ip =>
      if i.k + 1 < i.base.ep.length ∧ ip ≤ i.base.n ∧ (p < ip ∨ i.base.n ≤ p) then
        valueAtTokenM { base := i.base, p := p, depth := i.depth, k := i.k + 1, ip := ip } s
      else
        M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, p⟩ }, .invalid))))

def parseValueAtRun (i : ParseInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (parseValueAtCore i s).val

def valueInputAt (i : ParseInput) : ValueInput :=
  { base := i.base
    p := (peekEp i.base i.k).val
    depth := i.depth
    k := i.k + 1
    ip := (peekEp i.base (i.k + 1)).val }

theorem parseCore_val (i : ParseInput) (s : PhaseState) :
    (parseValueAtCore i s).val =
      (if i.k + 1 < i.base.ep.length ∧ (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
          ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
            i.base.n ≤ (peekEp i.base i.k).val) then
        (valueAtTokenM (valueInputAt i) s).val
      else
        some ({ s with error := some ⟨.invalid, .unexpectedByte,
          (peekEp i.base i.k).val⟩ }, .invalid)) := by
  simp only [parseValueAtCore, M_bind_val]
  split <;> simp [valueInputAt, M_pure_val]

/-- The staged dispatcher's exact behaviour on its precondition. -/
theorem parseValueAt_exact (i : ParseInput) (s : PhaseState)
    (hpre : parseValueAtContract.pre i s) :
    (∃ s', parseValueAtRun i s = some (s', .ok) ∧ TapeExtends s s' ∧
      s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
    (∃ s' reason off, parseValueAtRun i s = some (s', .invalid) ∧
      Reject s s' .invalid reason off) := by
  obtain ⟨hphase, hk, hdepth⟩ := hpre
  by_cases hg : i.k + 1 < i.base.ep.length ∧
      i.base.ep.getD (i.k + 1) 0 ≤ i.base.n ∧
      (i.base.ep.getD i.k 0 < i.base.ep.getD (i.k + 1) 0 ∨
        i.base.n ≤ i.base.ep.getD i.k 0)
  · obtain ⟨hk1, hipn, horder⟩ := hg
    have hpeekcond : i.k + 1 < i.base.ep.length ∧
        (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
        ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
          i.base.n ≤ (peekEp i.base i.k).val) := ⟨hk1, hipn, horder⟩
    have hvpre : valueAtTokenContract.pre
        (valueInputAt i) s :=
      ⟨hphase, hdepth, hk1, rfl, hipn, horder⟩
    have hrun : parseValueAtRun i s =
        (valueAtTokenM (valueInputAt i) s).val := by
      rw [show parseValueAtRun i s = (parseValueAtCore i s).val from rfl, parseCore_val]
      rw [if_pos hpeekcond]
    rcases valueAtToken_exact _ s hvpre with
      ⟨s', hr, htext, herr, href, hframe⟩ | ⟨s', reason, off, hr, hrej⟩
    · exact Or.inl ⟨s', hrun.trans hr, htext, herr, href, hframe⟩
    · exact Or.inr ⟨s', reason, off, hrun.trans hr, hrej⟩
  · have hpeekneg : ¬(i.k + 1 < i.base.ep.length ∧
        (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
        ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
          i.base.n ≤ (peekEp i.base i.k).val)) := hg
    have hrun : parseValueAtRun i s =
        some ({ s with error := some ⟨.invalid, .unexpectedByte,
          i.base.ep.getD i.k 0⟩ }, .invalid) := by
      rw [show parseValueAtRun i s = (parseValueAtCore i s).val from rfl, parseCore_val]
      rw [if_neg hpeekneg]
      rfl
    exact Or.inr ⟨_, .unexpectedByte, i.base.ep.getD i.k 0, hrun,
      (rejectClean_state s .invalid .unexpectedByte _).1⟩

theorem Entry.parseValueAt_contract :
    parseValueAtContract.Realized parseValueAtRun := by
  intro i s hpre
  rcases parseValueAt_exact i s hpre with
    ⟨s', hrun, htext, herr, href, hframe⟩ |
    ⟨s', reason, off, hrun, hrej⟩
  · exact ⟨s', .ok, hrun, Or.inl ⟨rfl, htext, herr, href, hframe⟩⟩
  · exact ⟨s', .invalid, hrun, Or.inr (Or.inl ⟨rfl, reason, off, hrej⟩)⟩

/-! ## The root walk and its wrappers -/

/-- The root's staged parse input: depth `0`, cursor `0`. -/
def rootParseInput (i : EntryInput) : ParseInput :=
  { base := i.base, depth := 0, k := 0 }

def walkM (i : EntryInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  M.bind (parseValueAtCore (rootParseInput i) s) (fun out =>
    match out with
    | some (s', .ok) =>
        M.bind (peekEp i.base 1) (fun q =>
          if q < i.base.n then
            M.pure (some ({ s' with error := some ⟨.invalid, .trailingData, q⟩ }, .invalid))
          else
            M.pure (some ({ s' with count := s'.tape.length, error := some ⟨.ok, .none, 0⟩ }, .ok)))
    | some (s', r) => M.pure (some (s', r))
    | none => M.pure none)

def walkRun (i : EntryInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (walkM i s).val

def walkNopolRun (i : EntryInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  walkRun i s

def walkPolRun (i : EntryInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  walkRun i s

theorem rootCore_pre (i : EntryInput) (s : PhaseState)
    (h : PhasePre i.base s) : parseValueAtContract.pre (rootParseInput i) s :=
  ⟨h, by show 0 < i.base.ep.length; have := h.epLen; omega, Nat.zero_le _⟩

theorem Entry.walk_contract : walkContract.Realized walkRun := by
  intro i s hpre
  obtain ⟨hphase, htape, hcount, herr, href⟩ := hpre
  rcases parseValueAt_exact _ s (rootCore_pre i s hphase) with
    ⟨s', hrun, htext, herr', href', hframe⟩ |
    ⟨s', reason, off, hrun, hrej⟩
  · have hcore : (parseValueAtCore (rootParseInput i) s).val = some (s', .ok) := hrun
    by_cases hq : (peekEp i.base 1).val < i.base.n
    · refine ⟨{ s' with error := some ⟨.invalid, .trailingData, (peekEp i.base 1).val⟩ },
        .invalid, ?_, Or.inr (Or.inl ⟨rfl, .trailingData, (peekEp i.base 1).val, ?_⟩)⟩
      · rw [show walkRun i s = (walkM i s).val from rfl]
        simp only [walkM, M_bind_val, hcore]
        rw [if_pos hq]
        rfl
      · exact ⟨rfl, href', htext, hframe⟩
    · refine ⟨{ s' with count := s'.tape.length, error := some ⟨.ok, .none, 0⟩ }, .ok, ?_,
        Or.inl ⟨rfl, s'.tape, htape, hcount, rfl, rfl, rfl, href', hframe⟩⟩
      · rw [show walkRun i s = (walkM i s).val from rfl]
        simp only [walkM, M_bind_val, hcore]
        rw [if_neg hq]
        rfl
  · have hcore : (parseValueAtCore (rootParseInput i) s).val = some (s', .invalid) := hrun
    refine ⟨s', .invalid, ?_, Or.inr (Or.inl ⟨rfl, reason, off, hrej⟩)⟩
    rw [show walkRun i s = (walkM i s).val from rfl]
    simp only [walkM, M_bind_val, M_pure_val, hcore]

theorem Entry.walkNopol_contract :
    walkNopolContract.Realized walkNopolRun := by
  intro i s hpre
  obtain ⟨hphase, htape, hcount, herr, href, _⟩ := hpre
  simpa [walkNopolRun, walkNopolContract, walkContract] using
    Entry.walk_contract i s ⟨hphase, htape, hcount, herr, href⟩

theorem Entry.walkPol_contract :
    walkPolContract.Realized walkPolRun := by
  intro i s hpre
  obtain ⟨hphase, htape, hcount, herr, href, _⟩ := hpre
  simpa [walkPolRun, walkPolContract, walkContract] using
    Entry.walk_contract i s ⟨hphase, htape, hcount, herr, href⟩

end Zjson.ParserProof.Agreement

#print axioms Zjson.ParserProof.Agreement.Entry.parseValueAt_contract
#print axioms Zjson.ParserProof.Agreement.Entry.walk_contract
#print axioms Zjson.ParserProof.Agreement.Entry.walkNopol_contract
#print axioms Zjson.ParserProof.Agreement.Entry.walkPol_contract