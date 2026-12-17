/-
# Scalar phase runs: string, scalar, and first-byte dispatch

The string body push, the scalar lexeme scan and dispatch, and the first-byte
value dispatch, each written over the instrumented monad and proved to realize
its inventory contract. The scalar run reproduces the pinned lexeme-end rule,
the number/literal helper calls, and the second-token whitespace check; the
dispatch reproduces the pinned first-byte cases. Nested containers are not
parsed here: the object and array opening branches refuse, which the dispatch
contract's invalid branch admits.

The literal word compared against the document is `literalWord`, the pinned
little-endian `neLit` word; the number and literal helpers are the inventory's
reference functions `numGrammarRef` and `neLitRef`.
-/
import Zjson.ParserProof.Agreement.Defs

set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.Agreement

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Instrumented-monad equations -/

theorem M_bind_val {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).val = (f m.val).val := rfl

theorem M_pure_val {α : Type} (a : α) : (M.pure a).val = a := rfl

private theorem M_bind_fault {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).fault = (m.fault || (f m.val).fault) := rfl

private theorem M_pure_fault {α : Type} (a : α) : (M.pure a).fault = false := rfl

private theorem M_bind_steps {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).steps = m.steps + (f m.val).steps := rfl

private theorem M_pure_steps {α : Type} (a : α) : (M.pure a).steps = 0 := rfl

theorem peek_val (s : PhaseState) (p : Nat) : (peek s p).val = s.doc.getD p 0 := rfl

private theorem peekEp_val (i : PhaseInput) (k : Nat) : (peekEp i k).val = i.ep.getD k 0 := rfl

private theorem peek_fault_eq (s : PhaseState) (p : Nat) :
    (peek s p).fault = decide (¬ p < s.doc.length) := rfl

private theorem peekEp_fault_eq (i : PhaseInput) (k : Nat) :
    (peekEp i k).fault = decide (¬ k < i.ep.length) := rfl

private theorem peek_steps (s : PhaseState) (p : Nat) : (peek s p).steps = 1 := rfl

private theorem peekEp_steps (i : PhaseInput) (k : Nat) : (peekEp i k).steps = 1 := rfl

private theorem pushM_val_of_room (s : PhaseState) (w : Nat)
    (h : s.count < s.capacity) :
    (pushM s w).val = { s with tape := s.tape ++ [w], count := s.count + 1 } := by
  simp [pushM, h]

private theorem pushM_fault_of_room (s : PhaseState) (w : Nat)
    (h : s.count < s.capacity) : (pushM s w).fault = false := by
  simp [pushM, h]

theorem gapEndM_zero (s : PhaseState) (p ip : Nat) :
    gapEndM s p ip 0 = M.pure p := rfl

theorem gapEndM_succ (s : PhaseState) (p ip f : Nat) :
    gapEndM s p ip (f + 1) =
      (if ip ≤ p then M.pure p
       else M.bind (peek s (ip - 1)) (fun last =>
         if isWsSpace last then gapScanM s p ip f else M.pure ip)) := rfl

theorem gapEndM_val_of_le (s : PhaseState) (p ip : Nat) (h : ip ≤ p) :
    (gapEndM s p ip (ip - p)).val = p := by
  have hz : ip - p = 0 := by omega
  rw [hz, gapEndM_zero, M_pure_val]

/-! ## Helper facts about the reference helpers -/

/-- The number helper accepts only a nonempty lexeme. -/
private theorem numGrammarRef_accept_pos (i : NumInput)
    (h : (numGrammarRef i).1 = true) : 0 < i.n := by
  by_cases hn : 0 < i.n
  · exact hn
  · exfalso
    have hn0 : i.n = 0 := by omega
    unfold numGrammarRef at h
    rw [hn0] at h
    simp [numGrammarTail, numFracStep, numExpStep, numDigitRun] at h

/-- The literal helper accepts only when the gap length is the keyword length. -/
theorem neLitRef_accept_len (i : LitInput)
    (h : (neLitRef i).1 = true) : i.n = i.ln := by
  unfold neLitRef at h
  cases hf : (List.range i.ln).findSome?
      (fun j => if j ≥ i.n ∨ i.q.getD j 0 ≠ litByte i.lit j then some j else none) with
  | some j =>
    rw [hf] at h
    cases h
  | none =>
    rw [hf] at h
    by_cases hn : i.n = i.ln
    · exact hn
    · rw [if_neg hn] at h
      cases h

/-! ## Tape-extension and push helpers -/

private theorem tapeExtends_of_tapePush {s s' : PhaseState} {tag start stop : Nat}
    (h : TapePush s s' tag start stop) : TapeExtends s s' :=
  ⟨[packedWord tag start stop], h.1, by rw [h.2]; simp⟩

private theorem tapeExtends_of_acceptPush {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPush s s' tag start stop) : TapeExtends s s' :=
  tapeExtends_of_tapePush h.1

private theorem tapeExtends_of_acceptPushBody {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPushBody s s' tag start stop) : TapeExtends s s' :=
  tapeExtends_of_tapePush h.1

private theorem tapeExtends_of_openObject {s s' : PhaseState} {p : Nat} {extra : List Nat}
    (htape : s'.tape = s.tape ++ [packedWord TAG_OPEN_OBJECT p (p + 1)] ++ extra)
    (hcount : s'.count = s.count + 1 + extra.length) : TapeExtends s s' :=
  ⟨[packedWord TAG_OPEN_OBJECT p (p + 1)] ++ extra, by rw [htape, List.append_assoc],
    by rw [hcount, List.length_append]; simp; omega⟩

private theorem tapeExtends_of_openArray {s s' : PhaseState} {p : Nat} {extra : List Nat}
    (htape : s'.tape = s.tape ++ [packedWord TAG_OPEN_ARRAY p (p + 1)] ++ extra)
    (hcount : s'.count = s.count + 1 + extra.length) : TapeExtends s s' :=
  ⟨[packedWord TAG_OPEN_ARRAY p (p + 1)] ++ extra, by rw [htape, List.append_assoc],
    by rw [hcount, List.length_append]; simp; omega⟩

theorem getElem?_of_getD_lt {l : List Nat} {p c : Nat}
    (h : l.getD p 0 = c) (hp : p < l.length) : l[p]? = some c := by
  have h' : l[p]?.getD 0 = c := by
    rwa [← List.getD_eq_getElem?_getD]
  cases hl : l[p]? with
  | none => exact absurd hp (by simpa using (List.getElem?_eq_none_iff.mp hl))
  | some b =>
    have hb : b = c := by
      have hh := h'
      rw [hl] at hh
      simpa using hh
    rw [hb]

theorem acceptPush_pushRecord (s : PhaseState) (tag start stop : Nat) :
    AcceptPush s (pushRecord s tag start stop) tag start stop := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  simp [Frame, pushRecord]

private theorem acceptPushBody_pushRecord (s : PhaseState) (tag start stop : Nat) :
    AcceptPushBody s (pushRecord s tag start stop) tag start stop := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  simp [Frame, pushRecord]

theorem rejectClean_state (s : PhaseState) (res : LoadsResult)
    (reason : LoadsReason) (off : Nat) :
    RejectClean s { s with error := some ⟨res, reason, off⟩ } res reason off := by
  refine ⟨⟨rfl, rfl, ⟨[], by simp, by simp⟩, ?_⟩, rfl⟩
  simp [Frame]

/-! ## The string-body run -/

def stringValueAtM (i : StringInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  if i.close < i.base.n then
    M.bind (pushM s (packedWord TAG_STRING i.p (i.close + 1)))
      (fun s' => M.pure (some (s', .ok)))
  else
    M.pure (some ({ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .invalid))

def stringValueAtRun (i : StringInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (stringValueAtM i s).val

private theorem stringValueAtM_val_accept (i : StringInput) (s : PhaseState)
    (hclose : i.close < i.base.n) (hroom : s.count < s.capacity) :
    (stringValueAtM i s).val =
      some (pushRecord s TAG_STRING i.p (i.close + 1), .ok) := by
  simp only [stringValueAtM, if_pos hclose, M_bind_val, M_pure_val,
    pushM_val_of_room s _ hroom, pushRecord]

private theorem stringValueAtM_val_reject (i : StringInput) (s : PhaseState)
    (hclose : ¬ i.close < i.base.n) :
    (stringValueAtM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .invalid) := by
  simp only [stringValueAtM, if_neg hclose, M_pure_val]

theorem Value.stringValueAt_contract :
    stringValueAtContract.Realized stringValueAtRun := by
  intro i s hpre
  obtain ⟨hphase, hp, hpc⟩ := hpre
  have hroom := hphase.room
  by_cases hclose : i.close < i.base.n
  · refine ⟨pushRecord s TAG_STRING i.p (i.close + 1), .ok, ?_, ?_⟩
    · rw [show stringValueAtRun i s = (stringValueAtM i s).val from rfl]
      exact stringValueAtM_val_accept i s hclose hroom
    · exact Or.inl ⟨hclose, Or.inl ⟨rfl,
        acceptPushBody_pushRecord s TAG_STRING i.p (i.close + 1)⟩⟩
  · refine ⟨{ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .invalid,
      ?_, ?_⟩
    · rw [show stringValueAtRun i s = (stringValueAtM i s).val from rfl]
      exact stringValueAtM_val_reject i s hclose
    · exact Or.inr ⟨Nat.le_of_not_gt hclose, rfl,
        rejectClean_state s .invalid .unexpectedEnd i.p⟩

/-! ## The scalar run -/

def scalarAtM (i : ScalarInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  M.bind (gapEndM s i.p i.ip (i.ip - i.p)) (fun ee =>
    M.bind (peek s i.p) (fun c =>
      if c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) then
        (if (numGrammarRef (NumInput.mk false ((s.doc.drop i.p).take (ee - i.p))
            (ee - i.p))).1 then
          M.bind (gapCheckM s ee i.ip (i.ip - ee)) (fun found =>
            match found with
            | some q => M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid))
            | none =>
              M.bind (pushM s (packedWord TAG_NUMBER i.p (scalarEnd s i.p i.ip)))
                (fun s' => M.pure (some (s', .ok))))
        else
          M.pure (some ({ s with error := some ⟨.invalid, .badNumber,
            i.p + (numGrammarRef (NumInput.mk false ((s.doc.drop i.p).take (ee - i.p))
              (ee - i.p))).2.getD 0⟩ }, .invalid)))
      else if c = 0x74 ∨ c = 0x66 ∨ c = 0x6E then
        (if (neLitRef (LitInput.mk false ((s.doc.drop i.p).take (ee - i.p))
            (ee - i.p) (literalWord c) (literalLenOf c))).1 then
          M.bind (gapCheckM s ee i.ip (i.ip - ee)) (fun found =>
            match found with
            | some q => M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid))
            | none =>
              M.bind (pushM s (packedWord (literalTag c) i.p (i.p + literalLenOf c)))
                (fun s' => M.pure (some (s', .ok))))
        else
          M.pure (some ({ s with error := some ⟨.invalid, .badLiteral,
            i.p + (neLitRef (LitInput.mk false ((s.doc.drop i.p).take (ee - i.p))
              (ee - i.p) (literalWord c) (literalLenOf c))).2.getD 0⟩ }, .invalid)))
      else
        M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid))))

def scalarAtRun (i : ScalarInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (scalarAtM i s).val

theorem scalar_numVal (i : ScalarInput) (s : PhaseState)
    (hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39))
    (hg : (numGrammarRef (NumInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true)
    (hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
      (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none)
    (hroom : s.count < s.capacity) :
    (scalarAtM i s).val =
      some (pushRecord s TAG_NUMBER i.p (scalarEnd s i.p i.ip), .ok) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_pos hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hg]
  try simp only [M_bind_val, M_pure_val]
  rw [hgc]
  try simp only [M_bind_val, M_pure_val, pushM_val_of_room s _ hroom, pushRecord]

theorem scalar_numGapRefuse (i : ScalarInput) (s : PhaseState)
    (hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39))
    (hg : (numGrammarRef (NumInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true)
    (hq : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
      (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q) :
    (scalarAtM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_pos hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hg]
  try simp only [M_bind_val, M_pure_val]
  rw [hq]
  try simp only [M_bind_val, M_pure_val]

theorem scalar_numRefuse (i : ScalarInput) (s : PhaseState)
    (hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39))
    (hg : ¬ (numGrammarRef (NumInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true) :
    (scalarAtM i s).val =
      some ({ s with error := some ⟨.invalid, .badNumber,
        i.p + (numGrammarRef (NumInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).2.getD 0⟩ }, .invalid) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_pos hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hg]
  try simp only [M_pure_val]

theorem scalar_litVal (i : ScalarInput) (s : PhaseState)
    (hnum : ¬ ((peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)))
    (hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
      (peek s i.p).val = 0x6E)
    (hlc : (neLitRef (LitInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
      (literalLenOf (peek s i.p).val))).1 = true)
    (hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
      (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none)
    (hroom : s.count < s.capacity) :
    (scalarAtM i s).val =
      some (pushRecord s (literalTag (peek s i.p).val) i.p
        (i.p + literalLenOf (peek s i.p).val), .ok) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_neg hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hlit]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hlc]
  try simp only [M_bind_val, M_pure_val]
  rw [hgc]
  try simp only [M_bind_val, M_pure_val, pushM_val_of_room s _ hroom, pushRecord]

theorem scalar_litGapRefuse (i : ScalarInput) (s : PhaseState)
    (hnum : ¬ ((peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)))
    (hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
      (peek s i.p).val = 0x6E)
    (hlc : (neLitRef (LitInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
      (literalLenOf (peek s i.p).val))).1 = true)
    (hq : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
      (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q) :
    (scalarAtM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_neg hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hlit]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hlc]
  try simp only [M_bind_val, M_pure_val]
  rw [hq]
  try simp only [M_bind_val, M_pure_val]

theorem scalar_litRefuse (i : ScalarInput) (s : PhaseState)
    (hnum : ¬ ((peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)))
    (hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
      (peek s i.p).val = 0x6E)
    (hlc : ¬ (neLitRef (LitInput.mk false
      ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
      ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
      (literalLenOf (peek s i.p).val))).1 = true) :
    (scalarAtM i s).val =
      some ({ s with error := some ⟨.invalid, .badLiteral,
        i.p + (neLitRef (LitInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
          (literalLenOf (peek s i.p).val))).2.getD 0⟩ }, .invalid) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_neg hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hlit]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hlc]
  try simp only [M_pure_val]

theorem scalar_byteRefuse (i : ScalarInput) (s : PhaseState)
    (hnum : ¬ ((peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)))
    (hlit : ¬ ((peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
      (peek s i.p).val = 0x6E)) :
    (scalarAtM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid) := by
  simp only [scalarAtM, M_bind_val, M_pure_val]
  rw [if_neg hnum]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hlit]
  try simp only [M_pure_val]

theorem Value.scalarAt_contract : scalarAtContract.Realized scalarAtRun := by
  intro i s hpre
  obtain ⟨hphase, hp, hk, hip, hipn⟩ := hpre
  have hroom := hphase.room
  have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hp hphase.docLen
  have hpeek : (peek s i.p).val = s.doc.getD i.p 0 := rfl
  have heele : i.ip ≤ i.p → (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := by
    intro hle
    exact gapEndM_val_of_le s i.p i.ip hle
  by_cases hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)
  · by_cases hg : (numGrammarRef (NumInput.mk false
        ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
        ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true
    · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
          (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
      · have hpip : i.p < i.ip := by
          have hpos : 0 < (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p := by
            have hn := numGrammarRef_accept_pos (NumInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)) hg
            simpa using hn
          by_cases hlt : i.p < i.ip
          · exact hlt
          · have hle : i.ip ≤ i.p := Nat.le_of_not_gt hlt
            have he : (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := heele hle
            omega
        refine ⟨pushRecord s TAG_NUMBER i.p (scalarEnd s i.p i.ip), .ok, ?_, ?_⟩
        · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
          exact scalar_numVal i s hnum hg hgc hroom
        · refine Or.inl (Or.inl ⟨rfl, ⟨hpip, ?_, ?_⟩⟩)
          · exact ⟨s.doc.getD i.p 0, getElem?_of_getD_lt rfl hdoclen,
              by rw [hpeek] at hnum; exact hnum⟩
          · exact acceptPush_pushRecord s TAG_NUMBER i.p (scalarEnd s i.p i.ip)
      · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val
            i.ip (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
          cases h : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
          | none => exact absurd h hgc
          | some q => exact ⟨q, rfl⟩
        refine ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid,
          ?_, ?_⟩
        · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
          exact scalar_numGapRefuse i s hnum hg hq
        · exact Or.inr ⟨rfl, .unexpectedByte, q,
            Or.inr (Or.inl rfl), rejectClean_state s .invalid .unexpectedByte q⟩
    · refine ⟨{ s with error := some ⟨.invalid, .badNumber,
          i.p + (numGrammarRef (NumInput.mk false
            ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
            ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).2.getD 0⟩ }, .invalid,
          ?_, ?_⟩
      · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
        exact scalar_numRefuse i s hnum hg
      · exact Or.inr ⟨rfl, .badNumber, _,
          Or.inl rfl, rejectClean_state s .invalid .badNumber _⟩
  · by_cases hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
        (peek s i.p).val = 0x6E
    · by_cases hlc : (neLitRef (LitInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
          (literalLenOf (peek s i.p).val))).1 = true
      · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
        · have hpip : i.p < i.ip := by
            have hlen := neLitRef_accept_len (LitInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
              (literalLenOf (peek s i.p).val)) hlc
            have hlnpos : 0 < literalLenOf (peek s i.p).val := by
              rcases hlit with h | h | h
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            have hpos : 0 < (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p := by
              have hlen' : (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p =
                  literalLenOf (peek s i.p).val := hlen
              rw [hlen']; exact hlnpos
            by_cases hlt : i.p < i.ip
            · exact hlt
            · have hle : i.ip ≤ i.p := Nat.le_of_not_gt hlt
              have he : (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := heele hle
              omega
          refine ⟨pushRecord s (literalTag (peek s i.p).val) i.p
              (i.p + literalLenOf (peek s i.p).val), .ok, ?_, ?_⟩
          · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
            exact scalar_litVal i s hnum hlit hlc hgc hroom
          · rcases hlit with h | h | h
            · exact Or.inl (Or.inr (Or.inl ⟨hpip,
                getElem?_of_getD_lt (by rw [← hpeek]; exact h) hdoclen,
                by simpa [h, literalTag, literalLenOf] using acceptPush_pushRecord s TAG_TRUE i.p (i.p + 4)⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hpip,
                getElem?_of_getD_lt (by rw [← hpeek]; exact h) hdoclen,
                by simpa [h, literalTag, literalLenOf] using acceptPush_pushRecord s TAG_FALSE i.p (i.p + 5)⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hpip,
                getElem?_of_getD_lt (by rw [← hpeek]; exact h) hdoclen,
                by simpa [h, literalTag, literalLenOf] using acceptPush_pushRecord s TAG_NULL i.p (i.p + 4)⟩)))
        · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val
              i.ip (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
            cases h : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
                (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
            | none => exact absurd h hgc
            | some q => exact ⟨q, rfl⟩
          refine ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ }, .invalid,
            ?_, ?_⟩
          · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
            exact scalar_litGapRefuse i s hnum hlit hlc hq
          · exact Or.inr ⟨rfl, .unexpectedByte, q,
              Or.inr (Or.inl rfl), rejectClean_state s .invalid .unexpectedByte q⟩
      · refine ⟨{ s with error := some ⟨.invalid, .badLiteral,
            i.p + (neLitRef (LitInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)
              (literalWord (peek s i.p).val) (literalLenOf (peek s i.p).val))).2.getD 0⟩ },
          .invalid, ?_, ?_⟩
        · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
          exact scalar_litRefuse i s hnum hlit hlc
        · exact Or.inr ⟨rfl, .badLiteral, _,
            Or.inr (Or.inr rfl), rejectClean_state s .invalid .badLiteral _⟩
    · refine ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid,
        ?_, ?_⟩
      · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
        exact scalar_byteRefuse i s hnum hlit
      · exact Or.inr ⟨rfl, .unexpectedByte, i.p,
          Or.inr (Or.inl rfl), rejectClean_state s .invalid .unexpectedByte i.p⟩

/-! ## The first-byte dispatch run -/

def valueAtTokenM (i : ValueInput) (s : PhaseState) :
    M (Option (PhaseState × LoadsResult)) :=
  if i.base.n ≤ i.p then
    M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid))
  else M.bind (peek s i.p) (fun c =>
    if c = 0x7B then
      M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid))
    else if c = 0x5B then
      M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid))
    else if c = 0x22 then
      (if i.ip < i.base.n then
        M.bind (pushM s (packedWord TAG_STRING i.p (i.ip + 1)))
          (fun s' => M.pure (some (s', .ok)))
       else
        M.pure (some ({ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .invalid)))
    else if c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E then
      scalarAtM { base := i.base, p := i.p, ip := i.ip, k := i.k } s
    else
      M.pure (some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid)))

def valueAtTokenRun (i : ValueInput) (s : PhaseState) :
    Option (PhaseState × LoadsResult) :=
  (valueAtTokenM i s).val

theorem valueM_ge (i : ValueInput) (s : PhaseState) (h : i.base.n ≤ i.p) :
    (valueAtTokenM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid) := by
  simp only [valueAtTokenM, if_pos h, M_pure_val]

theorem valueM_obj (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (h : (peek s i.p).val = 0x7B) :
    (valueAtTokenM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid) := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_pos h]
  simp only [M_pure_val]

theorem valueM_arr (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (hobj : ¬ (peek s i.p).val = 0x7B)
    (h : (peek s i.p).val = 0x5B) :
    (valueAtTokenM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid) := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_neg hobj]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos h]
  simp only [M_pure_val]

theorem valueM_str_ok (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (hobj : ¬ (peek s i.p).val = 0x7B)
    (harr : ¬ (peek s i.p).val = 0x5B) (hstr : (peek s i.p).val = 0x22)
    (hclose : i.ip < i.base.n) (hroom : s.count < s.capacity) :
    (valueAtTokenM i s).val =
      some (pushRecord s TAG_STRING i.p (i.ip + 1), .ok) := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_neg hobj]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg harr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hstr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hclose]
  simp only [M_bind_val, M_pure_val, pushM_val_of_room s _ hroom, pushRecord]

theorem valueM_str_bad (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (hobj : ¬ (peek s i.p).val = 0x7B)
    (harr : ¬ (peek s i.p).val = 0x5B) (hstr : (peek s i.p).val = 0x22)
    (hclose : ¬ i.ip < i.base.n) :
    (valueAtTokenM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .invalid) := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_neg hobj]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg harr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hstr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hclose]
  simp only [M_pure_val]

theorem valueM_scalar (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (hobj : ¬ (peek s i.p).val = 0x7B)
    (harr : ¬ (peek s i.p).val = 0x5B) (hstr : ¬ (peek s i.p).val = 0x22)
    (hsc : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
      (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨ (peek s i.p).val = 0x6E) :
    (valueAtTokenM i s).val =
      (scalarAtM { base := i.base, p := i.p, ip := i.ip, k := i.k } s).val := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_neg hobj]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg harr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hstr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_pos hsc]

theorem valueM_byte (i : ValueInput) (s : PhaseState)
    (hnp : ¬ i.base.n ≤ i.p) (hobj : ¬ (peek s i.p).val = 0x7B)
    (harr : ¬ (peek s i.p).val = 0x5B) (hstr : ¬ (peek s i.p).val = 0x22)
    (hsc : ¬ ((peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
      (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨ (peek s i.p).val = 0x6E)) :
    (valueAtTokenM i s).val =
      some ({ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .invalid) := by
  simp only [valueAtTokenM, if_neg hnp, M_bind_val, M_pure_val]
  rw [if_neg hobj]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg harr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hstr]
  try simp only [M_bind_val, M_pure_val]
  rw [if_neg hsc]
  simp only [M_pure_val]

private theorem valuePost_ok_str {i : ValueInput} {s s' : PhaseState}
    (hpn : i.p < i.base.n) (hstr : s.doc[i.p]? = some 0x22)
    (hpip : i.p < i.ip) (hipn : i.ip < i.base.n)
    (h : AcceptPushBody s s' TAG_STRING i.p (i.ip + 1)) :
    valueAtTokenContract.post i s s' .ok :=
  Or.inl ⟨rfl, hpn, Or.inr (Or.inr (Or.inl ⟨hstr, hpip, hipn, h⟩))⟩

private theorem valuePost_ok_n {i : ValueInput} {s s' : PhaseState} {c : Nat}
    (hpn : i.p < i.base.n) (hpip : i.p < i.ip) (hc : s.doc[i.p]? = some c)
    (hcd : c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39))
    (hspan : AcceptPush s s' TAG_NUMBER i.p (scalarEnd s i.p i.ip)) :
    valueAtTokenContract.post i s s' .ok :=
  Or.inl ⟨rfl, hpn, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpip, ⟨c, hc, hcd⟩, hspan⟩)))⟩

private theorem valuePost_ok_t {i : ValueInput} {s s' : PhaseState}
    (hpn : i.p < i.base.n) (hpip : i.p < i.ip) (hc : s.doc[i.p]? = some 0x74)
    (hspan : AcceptPush s s' TAG_TRUE i.p (i.p + 4)) :
    valueAtTokenContract.post i s s' .ok :=
  Or.inl ⟨rfl, hpn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpip, hc, hspan⟩))))⟩

private theorem valuePost_ok_f {i : ValueInput} {s s' : PhaseState}
    (hpn : i.p < i.base.n) (hpip : i.p < i.ip) (hc : s.doc[i.p]? = some 0x66)
    (hspan : AcceptPush s s' TAG_FALSE i.p (i.p + 5)) :
    valueAtTokenContract.post i s s' .ok :=
  Or.inl ⟨rfl, hpn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨hpip, hc, hspan⟩)))))⟩

private theorem valuePost_ok_nu {i : ValueInput} {s s' : PhaseState}
    (hpn : i.p < i.base.n) (hpip : i.p < i.ip) (hc : s.doc[i.p]? = some 0x6E)
    (hspan : AcceptPush s s' TAG_NULL i.p (i.p + 4)) :
    valueAtTokenContract.post i s s' .ok :=
  Or.inl ⟨rfl, hpn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hpip, hc, hspan⟩)))))⟩

private theorem valuePost_bad {i : ValueInput} {s s' : PhaseState}
    {reason : LoadsReason} {off : Nat} (h : Reject s s' .invalid reason off) :
    valueAtTokenContract.post i s s' .invalid :=
  Or.inr (Or.inl ⟨rfl, Or.inr ⟨reason, off, h⟩⟩)

private theorem valuePost_bad_ge {i : ValueInput} {s s' : PhaseState}
    (hge : i.base.n ≤ i.p) (h : RejectClean s s' .invalid .unexpectedByte i.p) :
    valueAtTokenContract.post i s s' .invalid :=
  Or.inr (Or.inl ⟨rfl, Or.inl ⟨hge, h⟩⟩)

/-- The scalar run's exact behaviour on its precondition: an accept with the
pinned tag and span, or a clean rejection naming one of the three scalar
reasons. The inventory contract's ok disjunction guards only its number branch,
so this stronger statement is what the dispatch proof consumes. -/
theorem scalarAt_strong (i : ScalarInput) (s : PhaseState)
    (hpre : scalarAtContract.pre i s) :
    (∃ s' c, scalarAtRun i s = some (s', .ok) ∧ i.p < i.ip ∧
      s.doc[i.p]? = some c ∧
      (((c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) ∧
          AcceptPush s s' TAG_NUMBER i.p (scalarEnd s i.p i.ip)) ∨
       (c = 0x74 ∧ AcceptPush s s' TAG_TRUE i.p (i.p + 4)) ∨
       (c = 0x66 ∧ AcceptPush s s' TAG_FALSE i.p (i.p + 5)) ∨
       (c = 0x6E ∧ AcceptPush s s' TAG_NULL i.p (i.p + 4)))) ∨
    (∃ s' reason off, scalarAtRun i s = some (s', .invalid) ∧
      (reason = .badNumber ∨ reason = .unexpectedByte ∨ reason = .badLiteral) ∧
      RejectClean s s' .invalid reason off) := by
  obtain ⟨hphase, hp, hk, hip, hipn⟩ := hpre
  have hroom := hphase.room
  have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hp hphase.docLen
  have hpeek : (peek s i.p).val = s.doc.getD i.p 0 := rfl
  have hcget : s.doc[i.p]? = some (s.doc.getD i.p 0) :=
    getElem?_of_getD_lt rfl hdoclen
  have heele : i.ip ≤ i.p → (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := by
    intro hle
    exact gapEndM_val_of_le s i.p i.ip hle
  by_cases hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)
  · by_cases hg : (numGrammarRef (NumInput.mk false
        ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
        ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true
    · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
          (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
      · have hpip : i.p < i.ip := by
          have hpos : 0 < (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p := by
            have hn := numGrammarRef_accept_pos (NumInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)) hg
            simpa using hn
          by_cases hlt : i.p < i.ip
          · exact hlt
          · have hle : i.ip ≤ i.p := Nat.le_of_not_gt hlt
            have he : (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := heele hle
            omega
        refine Or.inl ⟨pushRecord s TAG_NUMBER i.p (scalarEnd s i.p i.ip),
          s.doc.getD i.p 0, ?_, hpip, hcget, Or.inl ⟨?_, ?_⟩⟩
        · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
          exact scalar_numVal i s hnum hg hgc hroom
        · rw [hpeek] at hnum; exact hnum
        · exact acceptPush_pushRecord s TAG_NUMBER i.p (scalarEnd s i.p i.ip)
      · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val
            i.ip (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
          cases h : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
          | none => exact absurd h hgc
          | some q => exact ⟨q, rfl⟩
        refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ },
          .unexpectedByte, q, ?_, Or.inr (Or.inl rfl), rejectClean_state s .invalid .unexpectedByte q⟩
        rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
        exact scalar_numGapRefuse i s hnum hg hq
    · refine Or.inr ⟨{ s with error := some ⟨.invalid, .badNumber,
          i.p + (numGrammarRef (NumInput.mk false
            ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
            ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).2.getD 0⟩ }, .badNumber, _,
        ?_, Or.inl rfl, rejectClean_state s .invalid .badNumber _⟩
      rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
      exact scalar_numRefuse i s hnum hg
  · by_cases hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
        (peek s i.p).val = 0x6E
    · by_cases hlc : (neLitRef (LitInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
          (literalLenOf (peek s i.p).val))).1 = true
      · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
        · have hpip : i.p < i.ip := by
            have hlen := neLitRef_accept_len (LitInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p) (literalWord (peek s i.p).val)
              (literalLenOf (peek s i.p).val)) hlc
            have hlnpos : 0 < literalLenOf (peek s i.p).val := by
              rcases hlit with h | h | h
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            have hpos : 0 < (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p := by
              have hlen' : (gapEndM s i.p i.ip (i.ip - i.p)).val - i.p =
                  literalLenOf (peek s i.p).val := hlen
              rw [hlen']; exact hlnpos
            by_cases hlt : i.p < i.ip
            · exact hlt
            · have hle : i.ip ≤ i.p := Nat.le_of_not_gt hlt
              have he : (gapEndM s i.p i.ip (i.ip - i.p)).val = i.p := heele hle
              omega
          refine Or.inl ⟨pushRecord s (literalTag (peek s i.p).val) i.p
            (i.p + literalLenOf (peek s i.p).val), s.doc.getD i.p 0, ?_, hpip,
            hcget, ?_⟩
          · rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
            exact scalar_litVal i s hnum hlit hlc hgc hroom
          · rcases hlit with h | h | h
            · exact Or.inr (Or.inl ⟨by rw [hpeek] at h; exact h, by
                simpa [h, literalTag, literalLenOf] using
                  acceptPush_pushRecord s TAG_TRUE i.p (i.p + 4)⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpeek] at h; exact h, by
                simpa [h, literalTag, literalLenOf] using
                  acceptPush_pushRecord s TAG_FALSE i.p (i.p + 5)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by rw [hpeek] at h; exact h, by
                simpa [h, literalTag, literalLenOf] using
                  acceptPush_pushRecord s TAG_NULL i.p (i.p + 4)⟩))
        · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val
              i.ip (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
            cases h : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
                (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
            | none => exact absurd h hgc
            | some q => exact ⟨q, rfl⟩
          refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, q⟩ },
            .unexpectedByte, q, ?_, Or.inr (Or.inl rfl),
            rejectClean_state s .invalid .unexpectedByte q⟩
          rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
          exact scalar_litGapRefuse i s hnum hlit hlc hq
      · refine Or.inr ⟨{ s with error := some ⟨.invalid, .badLiteral,
            i.p + (neLitRef (LitInput.mk false
              ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
              ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)
              (literalWord (peek s i.p).val) (literalLenOf (peek s i.p).val))).2.getD 0⟩ },
          .badLiteral, _, ?_, Or.inr (Or.inr rfl),
          rejectClean_state s .invalid .badLiteral _⟩
        rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
        exact scalar_litRefuse i s hnum hlit hlc
    · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ },
        .unexpectedByte, i.p, ?_, Or.inr (Or.inl rfl),
        rejectClean_state s .invalid .unexpectedByte i.p⟩
      rw [show scalarAtRun i s = (scalarAtM i s).val from rfl]
      exact scalar_byteRefuse i s hnum hlit

theorem Value.valueAtToken_contract :
    valueAtTokenContract.Realized valueAtTokenRun := by
  intro i s hpre
  obtain ⟨hphase, hdepth, hk, hip, hipn, horder⟩ := hpre
  have hpeek : (peek s i.p).val = s.doc.getD i.p 0 := rfl
  by_cases hnp : i.base.n ≤ i.p
  · refine ⟨_, .invalid, valueM_ge i s hnp, ?_⟩
    exact valuePost_bad_ge hnp (rejectClean_state s .invalid .unexpectedByte i.p)
  · have hpn : i.p < i.base.n := Nat.lt_of_not_ge hnp
    have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hpn hphase.docLen
    have hpip : i.p < i.ip := by
      rcases horder with h | h
      · exact h
      · omega
    by_cases hobj : (peek s i.p).val = 0x7B
    · refine ⟨_, .invalid, valueM_obj i s hnp hobj, ?_⟩
      exact valuePost_bad (rejectClean_state s .invalid .unexpectedByte i.p).1
    · by_cases harr : (peek s i.p).val = 0x5B
      · refine ⟨_, .invalid, valueM_arr i s hnp hobj harr, ?_⟩
        exact valuePost_bad (rejectClean_state s .invalid .unexpectedByte i.p).1
      · by_cases hstr : (peek s i.p).val = 0x22
        · by_cases hclose : i.ip < i.base.n
          · refine ⟨pushRecord s TAG_STRING i.p (i.ip + 1), .ok,
              valueM_str_ok i s hnp hobj harr hstr hclose hphase.room, ?_⟩
            exact valuePost_ok_str hpn
              (getElem?_of_getD_lt (by rw [← hpeek]; exact hstr) hdoclen)
              hpip hclose
              (acceptPushBody_pushRecord s TAG_STRING i.p (i.ip + 1))
          · refine ⟨_, .invalid, valueM_str_bad i s hnp hobj harr hstr hclose, ?_⟩
            exact valuePost_bad (rejectClean_state s .invalid .unexpectedEnd i.p).1
        · by_cases hsc : (peek s i.p).val = 0x2D ∨
              (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
              (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
              (peek s i.p).val = 0x6E
          · have hspr : scalarAtContract.pre
                { base := i.base, p := i.p, ip := i.ip, k := i.k } s :=
              ⟨hphase, hpn, hk, hip, hipn⟩
            rcases scalarAt_strong { base := i.base, p := i.p, ip := i.ip, k := i.k } s hspr
              with ⟨s', c, hrun, hpip', hc, hpost⟩ |
                ⟨s', reason, off, hrun, hreason, hrej⟩
            · refine ⟨s', .ok, ?_, ?_⟩
              · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                rw [valueM_scalar i s hnp hobj harr hstr hsc]
                exact hrun
              · rcases hpost with ⟨hcd, hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩
                · exact valuePost_ok_n hpn hpip' hc hcd hacc
                · exact valuePost_ok_t hpn hpip' (hc.trans (congrArg some hc')) hacc
                · exact valuePost_ok_f hpn hpip' (hc.trans (congrArg some hc')) hacc
                · exact valuePost_ok_nu hpn hpip' (hc.trans (congrArg some hc')) hacc
            · refine ⟨s', .invalid, ?_, ?_⟩
              · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                rw [valueM_scalar i s hnp hobj harr hstr hsc]
                exact hrun
              · exact valuePost_bad hrej.1
          · refine ⟨_, .invalid, valueM_byte i s hnp hobj harr hstr hsc, ?_⟩
            exact valuePost_bad (rejectClean_state s .invalid .unexpectedByte i.p).1

theorem acceptPush_facts {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPush s s' tag start stop) :
    TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s' :=
  ⟨tapeExtends_of_acceptPush h, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem acceptPushBody_facts {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPushBody s s' tag start stop) :
    TapeExtends s s' ∧ s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s' :=
  ⟨tapeExtends_of_acceptPushBody h, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The dispatch run's exact behaviour on its precondition: either an accept
that extends the tape and preserves the error, refusal, and read surface, or a
rejection that writes the public error without dropping already emitted
records. -/
theorem valueAtToken_exact (i : ValueInput) (s : PhaseState)
    (hpre : valueAtTokenContract.pre i s) :
    (∃ s', valueAtTokenRun i s = some (s', .ok) ∧ TapeExtends s s' ∧
      s'.error = s.error ∧ s'.refusal = s.refusal ∧ Frame s s') ∨
    (∃ s' reason off, valueAtTokenRun i s = some (s', .invalid) ∧
      Reject s s' .invalid reason off) := by
  obtain ⟨hphase, hdepth, hk, hip, hipn, horder⟩ := hpre
  have hpeek : (peek s i.p).val = s.doc.getD i.p 0 := rfl
  by_cases hnp : i.base.n ≤ i.p
  · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .unexpectedByte, i.p, ?_, ?_⟩
    · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
      exact valueM_ge i s hnp
    · exact (rejectClean_state s .invalid .unexpectedByte i.p).1
  · have hpn : i.p < i.base.n := Nat.lt_of_not_ge hnp
    have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hpn hphase.docLen
    have hpip : i.p < i.ip := by
      rcases horder with h | h
      · exact h
      · omega
    by_cases hobj : (peek s i.p).val = 0x7B
    · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .unexpectedByte, i.p, ?_, ?_⟩
      · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
        exact valueM_obj i s hnp hobj
      · exact (rejectClean_state s .invalid .unexpectedByte i.p).1
    · by_cases harr : (peek s i.p).val = 0x5B
      · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .unexpectedByte, i.p, ?_, ?_⟩
        · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
          exact valueM_arr i s hnp hobj harr
        · exact (rejectClean_state s .invalid .unexpectedByte i.p).1
      · by_cases hstr : (peek s i.p).val = 0x22
        · by_cases hclose : i.ip < i.base.n
          · refine Or.inl ⟨pushRecord s TAG_STRING i.p (i.ip + 1), ?_, ?_, ?_, ?_, ?_⟩
            · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
              exact valueM_str_ok i s hnp hobj harr hstr hclose hphase.room
            · exact (acceptPushBody_facts
                (acceptPushBody_pushRecord s TAG_STRING i.p (i.ip + 1))).1
            · exact (acceptPushBody_facts
                (acceptPushBody_pushRecord s TAG_STRING i.p (i.ip + 1))).2.1
            · exact (acceptPushBody_facts
                (acceptPushBody_pushRecord s TAG_STRING i.p (i.ip + 1))).2.2.1
            · exact (acceptPushBody_facts
                (acceptPushBody_pushRecord s TAG_STRING i.p (i.ip + 1))).2.2.2
          · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedEnd, i.p⟩ }, .unexpectedEnd, i.p, ?_, ?_⟩
            · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
              exact valueM_str_bad i s hnp hobj harr hstr hclose
            · exact (rejectClean_state s .invalid .unexpectedEnd i.p).1
        · by_cases hsc : (peek s i.p).val = 0x2D ∨
              (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
              (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
              (peek s i.p).val = 0x6E
          · have hspr : scalarAtContract.pre
                { base := i.base, p := i.p, ip := i.ip, k := i.k } s :=
              ⟨hphase, hpn, hk, hip, hipn⟩
            rcases scalarAt_strong { base := i.base, p := i.p, ip := i.ip, k := i.k } s hspr
              with ⟨s', c, hrun, hpip', hc, hpost⟩ |
                ⟨s', reason, off, hrun, hreason, hrej⟩
            · rcases hpost with ⟨hcd, hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩ | ⟨hc', hacc⟩
              · exact Or.inl ⟨s', by
                  rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                  rw [valueM_scalar i s hnp hobj harr hstr hsc]
                  exact hrun,
                  (acceptPush_facts hacc).1, (acceptPush_facts hacc).2.1,
                  (acceptPush_facts hacc).2.2.1, (acceptPush_facts hacc).2.2.2⟩
              · exact Or.inl ⟨s', by
                  rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                  rw [valueM_scalar i s hnp hobj harr hstr hsc]
                  exact hrun,
                  (acceptPush_facts hacc).1, (acceptPush_facts hacc).2.1,
                  (acceptPush_facts hacc).2.2.1, (acceptPush_facts hacc).2.2.2⟩
              · exact Or.inl ⟨s', by
                  rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                  rw [valueM_scalar i s hnp hobj harr hstr hsc]
                  exact hrun,
                  (acceptPush_facts hacc).1, (acceptPush_facts hacc).2.1,
                  (acceptPush_facts hacc).2.2.1, (acceptPush_facts hacc).2.2.2⟩
              · exact Or.inl ⟨s', by
                  rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                  rw [valueM_scalar i s hnp hobj harr hstr hsc]
                  exact hrun,
                  (acceptPush_facts hacc).1, (acceptPush_facts hacc).2.1,
                  (acceptPush_facts hacc).2.2.1, (acceptPush_facts hacc).2.2.2⟩
            · exact Or.inr ⟨s', reason, off, by
                rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
                rw [valueM_scalar i s hnp hobj harr hstr hsc]
                exact hrun, hrej.1⟩
          · refine Or.inr ⟨{ s with error := some ⟨.invalid, .unexpectedByte, i.p⟩ }, .unexpectedByte, i.p, ?_, ?_⟩
            · rw [show valueAtTokenRun i s = (valueAtTokenM i s).val from rfl]
              exact valueM_byte i s hnp hobj harr hstr hsc
            · exact (rejectClean_state s .invalid .unexpectedByte i.p).1

end Zjson.ParserProof.Agreement

#print axioms Zjson.ParserProof.Agreement.Value.stringValueAt_contract
#print axioms Zjson.ParserProof.Agreement.Value.scalarAt_contract
#print axioms Zjson.ParserProof.Agreement.Value.valueAtToken_contract
