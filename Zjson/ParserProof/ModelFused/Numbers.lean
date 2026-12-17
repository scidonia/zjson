/-
# The number leaf

The fused number grammar scan, for the document verdict only.  The extension's
mantissa, overflow and exponent machinery never refuses a lexeme, so the model
keeps the scan and the run-end boundary and records the exact source span as
`Value.number`; construction is not modelled.
-/
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- The length of the digit run at the head of a byte list. -/
def digitRunLen : List UInt8 → Nat
  | [] => 0
  | b :: t => if isDigit b then digitRunLen t + 1 else 0

/-- The finished lexeme: its end is the token run's end, and its value is the
exact source span. -/
def numberDone (bs : Bytes) (start j : Nat) (h : start < j) : Step (Parsed start) :=
  match bs[j]? with
  | some b =>
      if isRunEnd b then
        .done ⟨.number ((bs.drop start).take (j - start)), j, h⟩
      else .bad ⟨.badNumber, j⟩
  | none => .done ⟨.number ((bs.drop start).take (j - start)), j, h⟩

/-- The exponent tail, or the lexeme's end when there is no exponent. -/
def numberFinishExp (bs : Bytes) (start j : Nat) (h : start < j) : Step (Parsed start) :=
  match bs[j]? with
  | some e =>
      if (e = 0x65 ∨ e = 0x45) then
        let k0 := j + 1
        let k :=
          if (bs[k0]? = some 0x2B ∨ bs[k0]? = some 0x2D) then k0 + 1 else k0
        have hk : j < k := by
          have hk0 : j < k0 := by
            dsimp only [k0]
            omega
          have hkk : k0 ≤ k := by
            dsimp only [k]
            split <;> omega
          omega
        match bs[k]? with
        | some b =>
            if isDigit b then
              numberDone bs start (k + digitRunLen ((bs.drop k).toList)) (by omega)
            else .bad ⟨.badNumber, k⟩
        | none => .bad ⟨.badNumber, k⟩
      else numberDone bs start j h
  | none => numberDone bs start j h

/-- The fraction tail, then the exponent tail. -/
def numberFinish (bs : Bytes) (start j : Nat) (h : start < j) : Step (Parsed start) :=
  match bs[j]? with
  | some 0x2E =>
      let k := j + 1
      have hk : j < k := by omega
      match bs[k]? with
      | some b =>
          if isDigit b then
            numberFinishExp bs start (k + digitRunLen ((bs.drop k).toList)) (by omega)
          else .bad ⟨.badNumber, k⟩
      | none => .bad ⟨.badNumber, k⟩
  | _ => numberFinishExp bs start j h

/-- The first significant byte's dispatch, after the optional minus. -/
def numberFirst (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hsome : bs[j0]? = some c0) (hj : start ≤ j0) : Step (Parsed start) :=
  if c0 = 0x30 then
    numberFinish bs start (j0 + 1) (by omega)
  else if hle : (0x31 ≤ c0 ∧ c0 ≤ 0x39) then
    have hdigit : isDigit c0 = true := by
      have h30 : (0x30 : UInt8) ≤ c0 := by
        have h31 : (0x31 : UInt8) ≤ c0 := hle.1
        have h49 : 49 ≤ c0.toNat :=
          (UInt8.ofNat_le_iff (n := c0) (m := 49) (by decide)).mp h31
        have h48 : 48 ≤ c0.toNat := by omega
        exact (UInt8.ofNat_le_iff (n := c0) (m := 48) (by decide)).mpr h48
      simp [isDigit, h30, hle.2]
    have hdrop : bs.drop j0 = c0 +: bs.drop (j0 + 1) :=
      ByteString.drop_eq_getElem_cons hsome
    have hlist : (bs.drop j0).toList = c0 :: (bs.drop (j0 + 1)).toList := by
      rw [hdrop, ByteString.toList_cons]
    have hpos : 0 < digitRunLen ((bs.drop j0).toList) := by
      rw [hlist]
      simp [digitRunLen, hdigit]
    have hj0 : start ≤ j0 := hj
    numberFinish bs start (j0 + digitRunLen ((bs.drop j0).toList)) (by omega)
  else .bad ⟨.badNumber, j0⟩

/-- The number at `start`: `[ minus ] int [ frac ] [ exp ]`, where the lexeme
ends at a run end. -/
def numberAt (bs : Bytes) (start : Nat) : Step (Parsed start) :=
  match hneg : bs[start]? with
  | some 0x2D =>
      match hsome : bs[(start + 1)]? with
      | none => .bad ⟨.badNumber, start + 1⟩
      | some c0 => numberFirst bs start (start + 1) c0 hsome (by omega)
  | _ =>
      match hsome : bs[start]? with
      | none => .bad ⟨.badNumber, start⟩
      | some c0 => numberFirst bs start start c0 hsome (by omega)

end Zjson.ParserProof.ModelFused
