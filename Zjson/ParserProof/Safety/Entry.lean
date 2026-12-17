/-
# Parser safety: the covered entry's termination and memory-safety statements

The two root statements for the covered entry, stated over the agreement
contract: `walkContract.pre` supplies the caller's invariant, and both exported
wrappers run the same `walkRun`.

The witness instantiates the root precondition at a `true` document,
`[0x74, 0x72, 0x75, 0x65]`, with empty scratch and tape, count `0`, capacity
`1`, `anyHi = false`, no error or refusal, `cfgNopol`, and a literal stage of
`literalStage 4`, twelve slots (`n + 8` for `n = 4`).

The root walk reads the document and entry array through index-guarded
primitives, performs at most one tape push, and returns within a linear step
bound. The abstract state is a list of bytes plus a tape and count; allocation,
deallocation, aliasing, pointer provenance, and byte initialization are not
represented, so the safety claim is index bounds, capacity, and the tape/count
invariants. An in-bounds read returns the stored element, an out-of-bounds read
returns the default `0` and sets the fault, and `fault = false` is exactly the
statement that no executed read or push was out of bounds.

## Limits

`walk_mem_safe` establishes fault-freedom for the model's reads (`peek`,
`peekEp`) and pushes (`pushM`) under the root precondition, together with the
frame and tape/count invariants it states. It establishes nothing beyond the
model: `PhaseState` and `M` carry no initialization or pointer-provenance
state, so "no use of uninitialized bytes" and provenance are not modelled here,
and the relation between this model and the compiled Zig is the trust boundary,
not a theorem proved in this file. The termination bound is
`2 * i.base.n + 6`.
-/
import Zjson.ParserProof.Agreement.ContractEntry

set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.Safety

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Instrumented monad and primitives -/

private theorem bind_steps_M {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).steps = m.steps + (f m.val).steps := rfl

private theorem bind_steps {α β : Type} (m : M α) (f : α → M β) :
    (m >>= f).steps = m.steps + (f m.val).steps := rfl

private theorem bind_fault_M {α β : Type} (m : M α) (f : α → M β) :
    (M.bind m f).fault = (m.fault || (f m.val).fault) := rfl

private theorem bind_fault {α β : Type} (m : M α) (f : α → M β) :
    (m >>= f).fault = (m.fault || (f m.val).fault) := rfl

private theorem bind_val {α β : Type} (m : M α) (f : α → M β) :
    (m >>= f).val = (f m.val).val := rfl

private theorem pure_steps {α : Type} (a : α) : (M.pure a).steps = 0 := rfl

private theorem pure_fault {α : Type} (a : α) : (M.pure a).fault = false := rfl

private theorem peek_steps (s : PhaseState) (p : Nat) : (peek s p).steps = 1 := rfl

private theorem peekEp_steps (i : PhaseInput) (k : Nat) : (peekEp i k).steps = 1 := rfl

private theorem pushM_steps (s : PhaseState) (w : Nat) : (pushM s w).steps = 1 := by
  unfold pushM
  split <;> rfl

private theorem peek_val_of_lt (s : PhaseState) (p : Nat)
    (h : p < s.doc.length) : (peek s p).val = s.doc[p] := by
  show s.doc.getD p 0 = s.doc[p]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem peekEp_val_of_lt (i : PhaseInput) (k : Nat)
    (h : k < i.ep.length) : (peekEp i k).val = i.ep[k] := by
  show i.ep.getD k 0 = i.ep[k]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem pushM_val_of_room (s : PhaseState) (w : Nat)
    (h : s.count < s.capacity) :
    (pushM s w).val = { s with tape := s.tape ++ [w], count := s.count + 1 } := by
  simp [pushM, h]

private theorem peek_fault_of_lt (s : PhaseState) (p : Nat)
    (h : p < s.doc.length) : (peek s p).fault = false := by
  simp [peek, h]

private theorem peek_fault_iff (s : PhaseState) (p : Nat) :
    (peek s p).fault = false ↔ p < s.doc.length := by
  simp [peek]

private theorem peekEp_fault_iff (i : PhaseInput) (k : Nat) :
    (peekEp i k).fault = false ↔ k < i.ep.length := by
  simp [peekEp]

private theorem pushM_fault_iff (s : PhaseState) (w : Nat) :
    (pushM s w).fault = false ↔ s.count < s.capacity := by
  by_cases h : s.count < s.capacity <;> simp [pushM, h]

/-! ## Scan fuel, fault, and count lemmas -/

private theorem gapScanM_steps_le : ∀ (s : PhaseState) (e ip f : Nat),
    (gapScanM s e ip f).steps ≤ f
  | s, e, ip, 0 => by simp [gapScanM, M.pure]
  | s, e, ip, f + 1 => by
      rw [gapScanM]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [bind_steps, peek_steps, pure_steps]
        by_cases hw : isWsSpace ((peek s e).val) = true
        · rw [if_pos hw]
          simp [M.pure]
        · rw [if_neg hw]
          have ih := gapScanM_steps_le s (e + 1) ip f
          omega
      · rw [if_neg hlt]
        simp [M.pure]

private theorem gapScanM_fault_free (s : PhaseState) (e ip f : Nat)
    (h : ip ≤ s.doc.length) : (gapScanM s e ip f).fault = false := by
  induction f generalizing e with
  | zero => simp [gapScanM, M.pure]
  | succ f ih =>
      rw [gapScanM]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [bind_fault]
        rw [peek_fault_of_lt s e (by omega)]
        simp only [Bool.false_or]
        by_cases hw : isWsSpace ((peek s e).val) = true
        · rw [if_pos hw]
          simp [M.pure]
        · rw [if_neg hw]
          exact ih (e + 1)
      · rw [if_neg hlt]
        simp [M.pure]

private theorem gapScanM_val_ge (s : PhaseState) (e ip f : Nat) :
    e ≤ (gapScanM s e ip f).val := by
  induction f generalizing e with
  | zero => simp [gapScanM, M.pure]
  | succ f ih =>
      rw [gapScanM]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [bind_val]
        by_cases hw : isWsSpace ((peek s e).val) = true
        · rw [if_pos hw]
          simp [M.pure]
        · rw [if_neg hw]
          have := ih (e + 1)
          omega
      · rw [if_neg hlt]
        simp [M.pure]

private theorem gapEndM_steps_le : ∀ (s : PhaseState) (p ip f : Nat),
    (gapEndM s p ip f).steps ≤ f
  | s, p, ip, 0 => by simp [gapEndM, M.pure]
  | s, p, ip, f + 1 => by
      rw [gapEndM]
      by_cases hle : ip ≤ p
      · rw [if_pos hle]
        simp [M.pure]
      · rw [if_neg hle]
        simp only [bind_steps, peek_steps]
        by_cases hw : isWsSpace ((peek s (ip - 1)).val) = true
        · rw [if_pos hw]
          have ih := gapScanM_steps_le s p ip f
          omega
        · rw [if_neg hw]
          simp [M.pure]

private theorem gapEndM_fault_free (s : PhaseState) (p ip f : Nat)
    (h : ip ≤ s.doc.length) : (gapEndM s p ip f).fault = false := by
  induction f with
  | zero => simp [gapEndM, M.pure]
  | succ f ih =>
      rw [gapEndM]
      by_cases hle : ip ≤ p
      · rw [if_pos hle]
        simp [M.pure]
      · rw [if_neg hle]
        simp only [bind_fault]
        rw [peek_fault_of_lt s (ip - 1) (by omega)]
        simp only [Bool.false_or]
        by_cases hw : isWsSpace ((peek s (ip - 1)).val) = true
        · rw [if_pos hw]
          exact gapScanM_fault_free s p ip f h
        · rw [if_neg hw]
          simp [M.pure]

private theorem gapEndM_val_ge (s : PhaseState) (p ip f : Nat) :
    p ≤ (gapEndM s p ip f).val := by
  induction f with
  | zero => simp [gapEndM, M.pure]
  | succ f ih =>
      rw [gapEndM]
      by_cases hle : ip ≤ p
      · rw [if_pos hle]
        simp [M.pure]
      · rw [if_neg hle]
        simp only [bind_val]
        by_cases hw : isWsSpace ((peek s (ip - 1)).val) = true
        · rw [if_pos hw]
          exact gapScanM_val_ge s p ip f
        · rw [if_neg hw]
          simp [M.pure]
          omega

private theorem gapCheckM_steps_le : ∀ (s : PhaseState) (e ip f : Nat),
    (gapCheckM s e ip f).steps ≤ f
  | s, e, ip, 0 => by simp [gapCheckM, M.pure]
  | s, e, ip, f + 1 => by
      rw [gapCheckM]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [bind_steps, peek_steps, pure_steps]
        by_cases hw : isWsSpace ((peek s e).val) = true
        · rw [if_pos hw]
          have ih := gapCheckM_steps_le s (e + 1) ip f
          omega
        · rw [if_neg hw]
          simp [M.pure]
      · rw [if_neg hlt]
        simp [M.pure]

private theorem gapCheckM_fault_free (s : PhaseState) (e ip f : Nat)
    (h : ip ≤ s.doc.length) : (gapCheckM s e ip f).fault = false := by
  induction f generalizing e with
  | zero => simp [gapCheckM, M.pure]
  | succ f ih =>
      rw [gapCheckM]
      by_cases hlt : e < ip
      · rw [if_pos hlt]
        simp only [bind_fault]
        rw [peek_fault_of_lt s e (by omega)]
        simp only [Bool.false_or]
        by_cases hw : isWsSpace ((peek s e).val) = true
        · rw [if_pos hw]
          exact ih (e + 1)
        · rw [if_neg hw]
          simp [M.pure]
      · rw [if_neg hlt]
        simp [M.pure]

/-! ## Scalar run and first-byte dispatch bounds -/

private theorem scalarAtM_steps_le (i : ScalarInput) (s : PhaseState) :
    (scalarAtM i s).steps ≤ 2 * (i.ip - i.p) + 2 := by
  have h1 : (gapEndM s i.p i.ip (i.ip - i.p)).steps ≤ i.ip - i.p :=
    gapEndM_steps_le s i.p i.ip (i.ip - i.p)
  have hge : i.p ≤ (gapEndM s i.p i.ip (i.ip - i.p)).val :=
    gapEndM_val_ge s i.p i.ip (i.ip - i.p)
  have hge' : i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val ≤ i.ip - i.p := by
    omega
  simp only [scalarAtM]
  try simp only [bind_steps_M, peek_steps, pure_steps]
  by_cases hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)
  · rw [if_pos hnum]
    try simp only [bind_steps_M, peek_steps, pure_steps]
    by_cases hg : (numGrammarRef (NumInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true
    · rw [if_pos hg]
      try simp only [bind_steps_M, peek_steps, pure_steps]
      have h2 : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).steps ≤
          i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val :=
        gapCheckM_steps_le s _ i.ip _
      cases hv : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
      | none => simp only [hv, bind_steps_M, pushM_steps, pure_steps]; omega
      | some q => simp only [hv, pure_steps]; omega
    · rw [if_neg hg]
      try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
      omega
  · rw [if_neg hnum]
    try simp only [bind_steps_M, peek_steps, pure_steps]
    by_cases hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
        (peek s i.p).val = 0x6E
    · rw [if_pos hlit]
      try simp only [bind_steps_M, peek_steps, pure_steps]
      by_cases hlc : (neLitRef (LitInput.mk false
            ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
            ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)
            (literalWord (peek s i.p).val) (literalLenOf (peek s i.p).val))).1 = true
      · rw [if_pos hlc]
        try simp only [bind_steps_M, peek_steps, pure_steps]
        have h2 : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).steps ≤
            i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val :=
          gapCheckM_steps_le s _ i.ip _
        cases hv : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
        | none => simp only [hv, bind_steps_M, pushM_steps, pure_steps]; omega
        | some q => simp only [hv, pure_steps]; omega
      · rw [if_neg hlc]
        try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
        omega
    · rw [if_neg hlit]
      try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
      omega

private theorem scalarAtM_fault_free (i : ScalarInput) (s : PhaseState)
    (h : scalarAtContract.pre i s) : (scalarAtM i s).fault = false := by
  obtain ⟨hphase, hp, hk, hip, hipn⟩ := h
  have hdoclen : i.p < s.doc.length := Nat.lt_of_lt_of_le hp hphase.docLen
  have hdle : i.ip ≤ s.doc.length := Nat.le_trans hipn hphase.docLen
  have hroom := hphase.room
  simp only [scalarAtM]
  try simp only [bind_fault_M, Bool.false_or]
  rw [gapEndM_fault_free s i.p i.ip (i.ip - i.p) hdle]
  simp only [Bool.false_or]
  try simp only [bind_fault_M]
  rw [peek_fault_of_lt s i.p hdoclen]
  simp only [Bool.false_or]
  by_cases hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)
  · rw [if_pos hnum]
    try simp only [bind_fault_M, Bool.false_or]
    by_cases hg : (numGrammarRef (NumInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true
    · rw [if_pos hg]
      try simp only [bind_fault_M, Bool.false_or]
      rw [gapCheckM_fault_free s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
        (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val) hdle]
      simp only [Bool.false_or]
      cases hv : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
      | none =>
          try simp only [bind_fault_M, Bool.false_or]
          simp [pushM, hroom, M.pure]
      | some q => simp [M.pure]
    · rw [if_neg hg]
      simp [M.pure]
  · rw [if_neg hnum]
    try simp only [bind_fault_M, Bool.false_or]
    by_cases hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
        (peek s i.p).val = 0x6E
    · rw [if_pos hlit]
      try simp only [bind_fault_M, Bool.false_or]
      by_cases hlc : (neLitRef (LitInput.mk false
            ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
            ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)
            (literalWord (peek s i.p).val) (literalLenOf (peek s i.p).val))).1 = true
      · rw [if_pos hlc]
        try simp only [bind_fault_M, Bool.false_or]
        rw [gapCheckM_fault_free s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
          (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val) hdle]
        simp only [Bool.false_or]
        cases hv : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
        | none =>
            try simp only [bind_fault_M, Bool.false_or]
            simp [pushM, hroom, M.pure]
        | some q => simp [M.pure]
      · rw [if_neg hlc]
        simp [M.pure]
    · rw [if_neg hlit]
      simp [M.pure]

private theorem valueAtTokenM_steps_le (i : ValueInput) (s : PhaseState) :
    (valueAtTokenM i s).steps ≤ 2 * (i.ip - i.p) + 3 := by
  have hscalar := scalarAtM_steps_le { base := i.base, p := i.p, ip := i.ip, k := i.k } s
  simp only [valueAtTokenM]
  by_cases hnp : i.base.n ≤ i.p
  · rw [if_pos hnp]
    simp only [pure_steps]
    omega
  · rw [if_neg hnp]
    try simp only [bind_steps_M, peek_steps, pure_steps]
    by_cases hobj : (peek s i.p).val = 0x7B
    · rw [if_pos hobj]
      try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
      omega
    · rw [if_neg hobj]
      try simp only [bind_steps_M, peek_steps, pure_steps]
      by_cases harr : (peek s i.p).val = 0x5B
      · rw [if_pos harr]
        try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
        omega
      · rw [if_neg harr]
        try simp only [bind_steps_M, peek_steps, pure_steps]
        by_cases hstr : (peek s i.p).val = 0x22
        · rw [if_pos hstr]
          try simp only [bind_steps_M, peek_steps, pure_steps]
          by_cases hclose : i.ip < i.base.n
          · rw [if_pos hclose]
            try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
            omega
          · rw [if_neg hclose]
            try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
            omega
        · rw [if_neg hstr]
          try simp only [bind_steps_M, peek_steps, pure_steps]
          by_cases hsc : (peek s i.p).val = 0x2D ∨
              (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
              (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
              (peek s i.p).val = 0x6E
          · rw [if_pos hsc]
            try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
            have hb : (scalarAtM { base := i.base, p := i.p, ip := i.ip, k := i.k } s).steps
                ≤ 2 * (i.ip - i.p) + 2 := by
              simpa using hscalar
            omega
          · rw [if_neg hsc]
            try simp only [bind_steps_M, peek_steps, pure_steps, pushM_steps]
            omega

private theorem valueAtTokenM_fault_free (i : ValueInput) (s : PhaseState)
    (h : valueAtTokenContract.pre i s) : (valueAtTokenM i s).fault = false := by
  obtain ⟨hphase, hdepth, hk, hip, hipn, horder⟩ := h
  have hdle : i.ip ≤ s.doc.length := Nat.le_trans hipn hphase.docLen
  have hroom := hphase.room
  simp only [valueAtTokenM]
  by_cases hnp : i.base.n ≤ i.p
  · rw [if_pos hnp]
    simp [M.pure]
  · have hdoclen : i.p < s.doc.length := by omega
    rw [if_neg hnp]
    try simp only [bind_fault_M, Bool.false_or]
    rw [peek_fault_of_lt s i.p hdoclen]
    simp only [Bool.false_or]
    by_cases hobj : (peek s i.p).val = 0x7B
    · rw [if_pos hobj]
      simp [M.pure]
    · rw [if_neg hobj]
      try simp only [bind_fault_M, Bool.false_or]
      by_cases harr : (peek s i.p).val = 0x5B
      · rw [if_pos harr]
        simp [M.pure]
      · rw [if_neg harr]
        try simp only [bind_fault_M, Bool.false_or]
        by_cases hstr : (peek s i.p).val = 0x22
        · rw [if_pos hstr]
          try simp only [bind_fault_M, Bool.false_or]
          by_cases hclose : i.ip < i.base.n
          · rw [if_pos hclose]
            try simp only [bind_fault_M, Bool.false_or]
            simp [pushM, hroom, M.pure]
          · rw [if_neg hclose]
            simp [M.pure]
        · rw [if_neg hstr]
          try simp only [bind_fault_M, Bool.false_or]
          by_cases hsc : (peek s i.p).val = 0x2D ∨
              (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
              (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
              (peek s i.p).val = 0x6E
          · rw [if_pos hsc]
            exact scalarAtM_fault_free
              { base := i.base, p := i.p, ip := i.ip, k := i.k } s
              ⟨hphase, Nat.lt_of_not_ge hnp, hk, hip, hipn⟩
          · rw [if_neg hsc]
            simp [M.pure]

/-! ## Root parse and walk bounds -/

private theorem parseValueAtCore_steps_le (i : ParseInput) (s : PhaseState) :
    (parseValueAtCore i s).steps ≤
      2 + (if i.k + 1 < i.base.ep.length ∧
              (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
              ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
                i.base.n ≤ (peekEp i.base i.k).val)
           then (valueAtTokenM (valueInputAt i) s).steps else 0) := by
  by_cases hg : i.k + 1 < i.base.ep.length ∧
      (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
      ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
        i.base.n ≤ (peekEp i.base i.k).val)
  · simp only [parseValueAtCore, valueInputAt, bind_steps_M, peekEp_steps, pure_steps,
      if_pos hg]
    omega
  · simp only [parseValueAtCore, valueInputAt, bind_steps_M, peekEp_steps, pure_steps,
      if_neg hg]
    omega

private theorem parseValueAtCore_fault_free (i : ParseInput) (s : PhaseState)
    (h : parseValueAtContract.pre i s) (hk1 : i.k + 1 < i.base.ep.length) :
    (parseValueAtCore i s).fault = false := by
  obtain ⟨hphase, hk, hdepth⟩ := h
  simp only [parseValueAtCore]
  try simp only [bind_fault_M, Bool.false_or]
  have hpk : (peekEp i.base i.k).fault = false := by simp [peekEp, hk]
  rw [hpk]
  simp only [Bool.false_or]
  try simp only [bind_fault_M]
  have hpk1 : (peekEp i.base (i.k + 1)).fault = false := by simp [peekEp, hk1]
  rw [hpk1]
  simp only [Bool.false_or]
  by_cases hg : i.k + 1 < i.base.ep.length ∧
      (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
      ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
        i.base.n ≤ (peekEp i.base i.k).val)
  · rw [if_pos hg]
    exact valueAtTokenM_fault_free (valueInputAt i) s
      ⟨hphase, hdepth, hk1, rfl, hg.2.1, hg.2.2⟩
  · rw [if_neg hg]
    simp [M.pure]

private theorem scalarAtM_shape (i : ScalarInput) (s : PhaseState)
    (h : scalarAtContract.pre i s) :
    (∃ tag start stop, (scalarAtM i s).val = some (pushRecord s tag start stop, .ok)) ∨
    (∃ e : LoadsError,
      (scalarAtM i s).val = some ({ s with error := some e }, .invalid)) := by
  obtain ⟨hphase, hp, hk, hip, hipn⟩ := h
  have hroom := hphase.room
  by_cases hnum : (peek s i.p).val = 0x2D ∨
      (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39)
  · by_cases hg : (numGrammarRef (NumInput.mk false
        ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
        ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))).1 = true
    · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
          (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
      · exact Or.inl ⟨TAG_NUMBER, i.p, scalarEnd s i.p i.ip,
          scalar_numVal i s hnum hg hgc hroom⟩
      · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
          cases hh : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
          | none => exact absurd hh hgc
          | some q => exact ⟨q, rfl⟩
        exact Or.inr ⟨⟨.invalid, .unexpectedByte, q⟩,
          scalar_numGapRefuse i s hnum hg hq⟩
    · exact Or.inr ⟨⟨.invalid, .badNumber, _⟩, scalar_numRefuse i s hnum hg⟩
  · by_cases hlit : (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
        (peek s i.p).val = 0x6E
    · by_cases hlc : (neLitRef (LitInput.mk false
          ((s.doc.drop i.p).take ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p))
          ((gapEndM s i.p i.ip (i.ip - i.p)).val - i.p)
          (literalWord (peek s i.p).val) (literalLenOf (peek s i.p).val))).1 = true
      · by_cases hgc : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
            (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = none
        · exact Or.inl ⟨literalTag (peek s i.p).val, i.p,
            i.p + literalLenOf (peek s i.p).val,
            scalar_litVal i s hnum hlit hlc hgc hroom⟩
        · obtain ⟨q, hq⟩ : ∃ q, (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
              (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val = some q := by
            cases hh : (gapCheckM s (gapEndM s i.p i.ip (i.ip - i.p)).val i.ip
                (i.ip - (gapEndM s i.p i.ip (i.ip - i.p)).val)).val with
            | none => exact absurd hh hgc
            | some q => exact ⟨q, rfl⟩
          exact Or.inr ⟨⟨.invalid, .unexpectedByte, q⟩,
            scalar_litGapRefuse i s hnum hlit hlc hq⟩
      · exact Or.inr ⟨⟨.invalid, .badLiteral, _⟩, scalar_litRefuse i s hnum hlit hlc⟩
    · exact Or.inr ⟨⟨.invalid, .unexpectedByte, i.p⟩, scalar_byteRefuse i s hnum hlit⟩

private theorem valueAtTokenM_shape (i : ValueInput) (s : PhaseState)
    (h : valueAtTokenContract.pre i s) :
    (∃ tag start stop,
      (valueAtTokenM i s).val = some (pushRecord s tag start stop, .ok)) ∨
    (∃ e : LoadsError,
      (valueAtTokenM i s).val = some ({ s with error := some e }, .invalid)) := by
  obtain ⟨hphase, hdepth, hk, hip, hipn, horder⟩ := h
  by_cases hnp : i.base.n ≤ i.p
  · exact Or.inr ⟨⟨.invalid, .unexpectedByte, i.p⟩, valueM_ge i s hnp⟩
  · have hpn : i.p < i.base.n := Nat.lt_of_not_ge hnp
    by_cases hobj : (peek s i.p).val = 0x7B
    · exact Or.inr ⟨⟨.invalid, .unexpectedByte, i.p⟩, valueM_obj i s hnp hobj⟩
    · by_cases harr : (peek s i.p).val = 0x5B
      · exact Or.inr ⟨⟨.invalid, .unexpectedByte, i.p⟩, valueM_arr i s hnp hobj harr⟩
      · by_cases hstr : (peek s i.p).val = 0x22
        · by_cases hclose : i.ip < i.base.n
          · exact Or.inl ⟨TAG_STRING, i.p, i.ip + 1,
              valueM_str_ok i s hnp hobj harr hstr hclose hphase.room⟩
          · exact Or.inr ⟨⟨.invalid, .unexpectedEnd, i.p⟩,
              valueM_str_bad i s hnp hobj harr hstr hclose⟩
        · by_cases hsc : (peek s i.p).val = 0x2D ∨
              (0x30 ≤ (peek s i.p).val ∧ (peek s i.p).val ≤ 0x39) ∨
              (peek s i.p).val = 0x74 ∨ (peek s i.p).val = 0x66 ∨
              (peek s i.p).val = 0x6E
          · rcases scalarAtM_shape { base := i.base, p := i.p, ip := i.ip, k := i.k } s
                ⟨hphase, hpn, hk, hip, hipn⟩ with ⟨tag, start, stop, hv⟩ | ⟨e, hv⟩
            · exact Or.inl ⟨tag, start, stop,
                by rw [valueM_scalar i s hnp hobj harr hstr hsc]; exact hv⟩
            · exact Or.inr ⟨e,
                by rw [valueM_scalar i s hnp hobj harr hstr hsc]; exact hv⟩
          · exact Or.inr ⟨⟨.invalid, .unexpectedByte, i.p⟩,
              valueM_byte i s hnp hobj harr hstr hsc⟩

private theorem parseValueAtCore_shape (i : ParseInput) (s : PhaseState)
    (h : parseValueAtContract.pre i s) (hk1 : i.k + 1 < i.base.ep.length) :
    ∀ s' r, parseValueAtRun i s = some (s', r) →
      (∃ tag start stop, s' = pushRecord s tag start stop ∧ r = .ok) ∨
      (∃ e : LoadsError, s' = { s with error := some e } ∧ r = .invalid) := by
  obtain ⟨hphase, hk, hdepth⟩ := h
  intro s' r hrun
  rw [show parseValueAtRun i s = (parseValueAtCore i s).val from rfl, parseCore_val] at hrun
  by_cases hg : i.k + 1 < i.base.ep.length ∧
      (peekEp i.base (i.k + 1)).val ≤ i.base.n ∧
      ((peekEp i.base i.k).val < (peekEp i.base (i.k + 1)).val ∨
        i.base.n ≤ (peekEp i.base i.k).val)
  · rw [if_pos hg] at hrun
    have hvpre : valueAtTokenContract.pre (valueInputAt i) s :=
      ⟨hphase, hdepth, hk1, rfl, hg.2.1, hg.2.2⟩
    rcases valueAtTokenM_shape (valueInputAt i) s hvpre with ⟨tag, start, stop, hv⟩ | ⟨e, hv⟩
    · rw [hv] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact Or.inl ⟨tag, start, stop, rfl, rfl⟩
    · rw [hv] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact Or.inr ⟨e, rfl, rfl⟩
  · rw [if_neg hg] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact Or.inr ⟨⟨.invalid, .unexpectedByte, (peekEp i.base i.k).val⟩, rfl, rfl⟩

/-! ## The walk's continuation -/

private def walkTail (i : EntryInput) :
    Option (PhaseState × LoadsResult) → M (Option (PhaseState × LoadsResult)) :=
  fun out =>
    match out with
    | some (s', .ok) =>
        M.bind (peekEp i.base 1) (fun q =>
          if q < i.base.n then
            M.pure (some ({ s' with error := some ⟨.invalid, .trailingData, q⟩ }, .invalid))
          else
            M.pure (some ({ s' with count := s'.tape.length, error := some ⟨.ok, .none, 0⟩ }, .ok)))
    | some (s', r) => M.pure (some (s', r))
    | none => M.pure none

private theorem walkTail_steps_le (i : EntryInput) :
    ∀ out, (walkTail i out).steps ≤ 1 := by
  intro out
  rcases out with _ | ⟨s', r⟩
  · simp [walkTail, M.pure, Nat.zero_le]
  · rcases r with _ | _ | _ | _
    · simp only [walkTail, bind_steps_M, peekEp_steps]
      by_cases hq : (peekEp i.base 1).val < i.base.n
      · rw [if_pos hq]; simp only [pure_steps]; omega
      · rw [if_neg hq]; simp only [pure_steps]; omega
    · simp [walkTail, M.pure, Nat.zero_le]
    · simp [walkTail, M.pure, Nat.zero_le]
    · simp [walkTail, M.pure, Nat.zero_le]

private theorem walkTail_fault_free (i : EntryInput) (hk : 1 < i.base.ep.length) :
    ∀ out, (walkTail i out).fault = false := by
  intro out
  rcases out with _ | ⟨s', r⟩
  · simp [walkTail, M.pure]
  · rcases r with _ | _ | _ | _
    · simp only [walkTail, bind_fault_M]
      have hpk : (peekEp i.base 1).fault = false := by simp [peekEp, hk]
      rw [hpk]
      simp only [Bool.false_or]
      by_cases hq : (peekEp i.base 1).val < i.base.n
      · rw [if_pos hq]; simp [M.pure]
      · rw [if_neg hq]; simp [M.pure]
    · simp [walkTail, M.pure]
    · simp [walkTail, M.pure]
    · simp [walkTail, M.pure]

private theorem frame_tape_of_acceptFinal {s s0 : PhaseState} {records : List Nat}
    (h : AcceptFinal s s0 records) :
    s0.doc = s.doc ∧ s0.win = s.win ∧ s0.capacity = s.capacity ∧
      s0.anyHi = s.anyHi ∧ s0.tape.length = s0.count := by
  obtain ⟨-, -, ht, hcnt, -, -, hframe⟩ := h
  refine ⟨hframe.1, hframe.2.1, hframe.2.2.1, hframe.2.2.2, ?_⟩
  rw [ht, hcnt]

private theorem frame_tape_of_tapeExtends {s s0 : PhaseState}
    (hframe : Frame s s0) (h : TapeExtends s s0) (htape : s.tape = [])
    (hcount : s.count = 0) :
    s0.doc = s.doc ∧ s0.win = s.win ∧ s0.capacity = s.capacity ∧
      s0.anyHi = s.anyHi ∧ s0.tape.length = s0.count := by
  obtain ⟨extra, hte, htc⟩ := h
  refine ⟨hframe.1, hframe.2.1, hframe.2.2.1, hframe.2.2.2, ?_⟩
  rw [hte, htc, htape, hcount]
  simp

private theorem walkM_steps_le {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) : (walkM i s).steps ≤ 2 * i.base.n + 6 := by
  obtain ⟨hphase, htape, hcount, herr, href⟩ := h
  have hk : 1 < i.base.ep.length := by have := hphase.epLen; omega
  have hcore := parseValueAtCore_steps_le (rootParseInput i) s
  have hb := walkTail_steps_le i (parseValueAtCore (rootParseInput i) s).val
  have hsteps : (walkM i s).steps =
      (parseValueAtCore (rootParseInput i) s).steps +
        (walkTail i (parseValueAtCore (rootParseInput i) s).val).steps := by
    unfold walkM
    exact bind_steps_M _ (walkTail i)
  rw [hsteps]
  have hc := hcore
  by_cases hg : (rootParseInput i).k + 1 < (rootParseInput i).base.ep.length ∧
      (peekEp (rootParseInput i).base ((rootParseInput i).k + 1)).val ≤
        (rootParseInput i).base.n ∧
      ((peekEp (rootParseInput i).base (rootParseInput i).k).val <
          (peekEp (rootParseInput i).base ((rootParseInput i).k + 1)).val ∨
        (rootParseInput i).base.n ≤
          (peekEp (rootParseInput i).base (rootParseInput i).k).val)
  · rw [if_pos hg] at hc
    have hv := valueAtTokenM_steps_le (valueInputAt (rootParseInput i)) s
    have hipn : (valueInputAt (rootParseInput i)).ip ≤ i.base.n := hg.2.1
    omega
  · rw [if_neg hg] at hc
    omega

private theorem walkM_fault_free {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) : (walkM i s).fault = false := by
  obtain ⟨hphase, htape, hcount, herr, href⟩ := h
  have hk : 1 < i.base.ep.length := by have := hphase.epLen; omega
  have hcore := parseValueAtCore_fault_free (rootParseInput i) s
    (rootCore_pre i s hphase) hk
  have hb := walkTail_fault_free i hk (parseValueAtCore (rootParseInput i) s).val
  have hf : (walkM i s).fault =
      ((parseValueAtCore (rootParseInput i) s).fault ||
        (walkTail i (parseValueAtCore (rootParseInput i) s).val).fault) := by
    unfold walkM
    exact bind_fault_M _ (walkTail i)
  rw [hf, hcore]
  simp only [Bool.false_or]
  exact hb

private theorem walkM_frame_tape {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) :
    ∀ s' r, walkRun i s = some (s', r) →
      s'.doc = s.doc ∧ s'.win = s.win ∧ s'.capacity = s.capacity ∧
      s'.anyHi = s.anyHi ∧ s'.tape.length = s'.count := by
  intro s' r hr
  obtain ⟨hphase, htape, hcount, herr, href⟩ := h
  obtain ⟨s0, r0, h0, hpost⟩ :=
    Entry.walk_contract i s ⟨hphase, htape, hcount, herr, href⟩
  rw [hr] at h0
  have hEq : (s', r) = (s0, r0) := Option.some.inj h0
  have hs : s' = s0 := congrArg Prod.fst hEq
  rw [hs]
  rcases hpost with ⟨-, records, hacc⟩ | ⟨-, reason, off, hrej⟩ |
    ⟨-, off, hoff, hrej⟩ | ⟨-, ro, eo, hab⟩
  · exact frame_tape_of_acceptFinal hacc
  · obtain ⟨-, -, htext, hframe⟩ := hrej
    exact frame_tape_of_tapeExtends hframe htext htape hcount
  · obtain ⟨-, -, htext, hframe⟩ := hrej
    exact frame_tape_of_tapeExtends hframe htext htape hcount
  · obtain ⟨-, -, htext, hframe⟩ := hab
    exact frame_tape_of_tapeExtends hframe htext htape hcount

private theorem walkM_count_le {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) :
    ∀ s' r, walkRun i s = some (s', r) → s'.count ≤ s.count + 1 := by
  intro s' r hr
  obtain ⟨hphase, htape, hcount, herr, href⟩ := h
  have hk : 1 < i.base.ep.length := by have := hphase.epLen; omega
  have htc : s.count = s.tape.length := hphase.tapeCount
  have hpre : parseValueAtContract.pre (rootParseInput i) s := rootCore_pre i s hphase
  cases hc : (parseValueAtCore (rootParseInput i) s).val with
  | none =>
      exfalso
      rw [show walkRun i s = (walkM i s).val from rfl] at hr
      simp only [walkM, walkTail, M_bind_val, hc] at hr
      cases hr
  | some p =>
      obtain ⟨s0, r0⟩ := p
      have hcrun : parseValueAtRun (rootParseInput i) s = some (s0, r0) := hc
      rcases parseValueAtCore_shape (rootParseInput i) s hpre hk s0 r0 hcrun with
        ⟨tag, start, stop, hs0, hr0⟩ | ⟨e, hs0, hr0⟩
      · subst s0
        subst r0
        rw [show walkRun i s = (walkM i s).val from rfl] at hr
        simp only [walkM, walkTail, M_bind_val, hc] at hr
        by_cases hq : (peekEp i.base 1).val < i.base.n
        · simp only [if_pos hq, M_bind_val, M_pure_val, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [pushRecord]
          omega
        · simp only [if_neg hq, M_bind_val, M_pure_val, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [pushRecord]
          have hlen : (s.tape ++ [packedWord tag start stop]).length = s.tape.length + 1 := by
            simp
          omega
      · subst s0
        subst r0
        rw [show walkRun i s = (walkM i s).val from rfl] at hr
        simp only [walkM, walkTail, M_bind_val, hc, M_pure_val, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        show s.count ≤ s.count + 1
        omega

theorem walk_terminates {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) :
    (walkM i s).steps ≤ 2 * i.base.n + 6 ∧
      ∃ s' r, walkRun i s = some (s', r) := by
  refine ⟨walkM_steps_le h, ?_⟩
  obtain ⟨s', r, hr, _⟩ := Entry.walk_contract i s h
  exact ⟨s', r, hr⟩

theorem walk_mem_safe {i : EntryInput} {s : PhaseState}
    (h : walkContract.pre i s) :
    (walkM i s).fault = false ∧
      (∀ s' r, walkRun i s = some (s', r) →
        s'.doc = s.doc ∧ s'.win = s.win ∧ s'.capacity = s.capacity ∧
        s'.anyHi = s.anyHi ∧
        s'.tape.length = s'.count ∧
        s'.count ≤ s'.capacity ∧
        s'.count ≤ s.count + 1) := by
  refine ⟨walkM_fault_free h, ?_⟩
  intro s' r hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := walkM_frame_tape h s' r hr
  obtain hcount := walkM_count_le h s' r hr
  obtain ⟨hphase, htape, hcount0, herr, href⟩ := h
  have hcap : s'.count ≤ s'.capacity := by
    rw [h3]
    have := hphase.room
    omega
  exact ⟨h1, h2, h3, h4, h5, hcap, hcount⟩

/-! ## Witness: the root precondition is satisfiable -/

/-- The `true` document in a state with one tape slot. -/
private def sTrue : PhaseState :=
  { doc := [0x74, 0x72, 0x75, 0x65]
    win := [0x74, 0x72, 0x75, 0x65]
    scratch := []
    tape := []
    count := 0
    capacity := 1
    anyHi := false
    error := none
    refusal := none }

/-- The policy-free pinned configuration over a four-byte literal stage. -/
private def iTrue : EntryInput :=
  { cfg := cfgNopol
    base := { n := 4, ep := literalStage 4, xp := [], nxp := 0, depthLimit := 520 } }

example : walkContract.pre iTrue sTrue := by
  show PhasePre iTrue.base sTrue ∧ sTrue.tape = [] ∧ sTrue.count = 0 ∧
    sTrue.error = none ∧ sTrue.refusal = none
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, by decide, by decide, by decide, rfl, ?_, by decide, by decide⟩
  simp [iTrue, literalStage]

/-! ## Witness: the measured paths and the fault detector -/

/-- The `true` run performs seven instrumented operations, not zero. -/
example : (walkM iTrue sTrue).steps = 7 := by decide

/-- The `true` run accepts with one `TAG_TRUE` record and a matching count. -/
example : walkRun iTrue sTrue =
    some ({ sTrue with tape := [packedWord TAG_TRUE 0 4], count := 1, error := some ⟨.ok, .none, 0⟩ },
      .ok) := by decide

/-- The run leaves no fault bit set. -/
example : (walkM iTrue sTrue).fault = false := by decide

/-- The exported policy-free wrapper's precondition instantiates the entry
theorem's root precondition. -/
example (h : walkNopolContract.pre iTrue sTrue) :
    (walkM iTrue sTrue).steps ≤ 2 * iTrue.base.n + 6 ∧
      ∃ s' r, walkNopolRun iTrue sTrue = some (s', r) := by
  obtain ⟨hp, ht, hc, he, hr, _⟩ := h
  exact walk_terminates ⟨hp, ht, hc, he, hr⟩

/-- The exported policy wrapper's precondition instantiates the entry theorem's
root precondition. -/
example (h : walkPolContract.pre iTrue sTrue) :
    (walkM iTrue sTrue).steps ≤ 2 * iTrue.base.n + 6 ∧
      ∃ s' r, walkPolRun iTrue sTrue = some (s', r) := by
  obtain ⟨hp, ht, hc, he, hr, _⟩ := h
  exact walk_terminates ⟨hp, ht, hc, he, hr⟩

/-- Affirmative control: a document read one past the end faults. -/
example : (peek sTrue 4).fault = true := by decide

/-- Affirmative control: the out-of-bounds read returns the default byte. -/
example : (peek sTrue 4).val = 0 := by decide

/-- Affirmative control: a push at `count = capacity` faults. -/
example : (pushM { sTrue with count := 1 } 0).fault = true := by decide

/-- Affirmative control: an entry read past an empty entry array faults. -/
example : (peekEp { n := 0, ep := [], xp := [], nxp := 0, depthLimit := 520 } 0).fault =
    true := by decide

#print axioms Zjson.ParserProof.Safety.walk_terminates
#print axioms Zjson.ParserProof.Safety.walk_mem_safe

end Zjson.ParserProof.Safety
