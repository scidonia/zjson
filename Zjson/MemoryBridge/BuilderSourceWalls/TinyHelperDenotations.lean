/-
Helper denotation integration for the bounded tiny builder
(`python/src/zigolean_tiny_ext.zig:43-97`).

The standalone helper models in `TinySourcePilot` (`tinyIsWsByte`,
`tinyIsDigit`, `tinyIsRunEnd`, `tinyIsNoncharacter`, `tinyHex4At`, `tinyPow10`)
are tied to the exact source predicates, the shared `Hex4` expressions, the
readable-byte bridge over `Utf8Strict`/`Mem.Readable`, and the exact binary64
`pow10` table used by `Tiny.number`.
-/
import Zjson.MemoryBridge.TinySourcePilot
import Zjson.MemoryBridge.BuilderSourceWalls.TinySourceBoundary
import Zjson.MemoryBridge.Utf8Strict
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.UnicodeSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

private theorem tinyHelperUInt8BeqEqDecide (a b : UInt8) :
    (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hb : (a == b) = false := by
      cases hbb : (a == b) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hbb) h
    rw [hb]
    simp [h]

private theorem tinyHelperDecideAndBool (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem tinyHelperDecideOrBool (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∨ Q) = (decide P || decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-- The readable four-byte bridge from an M1 byte span to the source `hex4At`
expression.  The four byte reads are the `Utf8Strict` byte reader
`utf8MemByte` at the pointer, and the source nibble/bitwise expression is the
shared `hex4Ok`/`hex4Cp` denotation. -/
theorem tinyHex4At_mem_contract {p : Ptr} {m : Mem}
    (hread : ∀ k, k < 4 → p.Readable m k) :
    tinyHex4At (fun k => utf8MemByte p m k) 0 =
      if hex4Ok (utf8MemByte p m 0) (utf8MemByte p m 1)
          (utf8MemByte p m 2) (utf8MemByte p m 3) then
        some (hex4Cp (utf8MemByte p m 0) (utf8MemByte p m 1)
          (utf8MemByte p m 2) (utf8MemByte p m 3))
      else none := by
  exact tinyHex4At_eq_hex4 (fun k => utf8MemByte p m k) 0
    (utf8MemByte p m 0) (utf8MemByte p m 1)
    (utf8MemByte p m 2) (utf8MemByte p m 3) rfl rfl rfl rfl

/-- Exact helper denotation integration for the tiny builder scalar helpers. -/
theorem tinyHelperDenotation_contract :
    (∀ c : UInt8, tinyIsWsByte c = tinyIsWs c) ∧
    (∀ c : UInt8, tinyIsDigit c = decide (0x30 ≤ c ∧ c ≤ 0x39)) ∧
    (∀ c : UInt8, tinyIsRunEnd c =
      decide (c = 0x20 ∨ c = 0x09 ∨ c = 0x0A ∨ c = 0x0D ∨ c = 0x7B ∨
        c = 0x7D ∨ c = 0x5B ∨ c = 0x5D ∨ c = 0x2C ∨ c = 0x3A ∨ c = 0x22)) ∧
    (∀ cp : Nat, tinyIsNoncharacter cp = LeanLLVM.JSON.IsNoncharacter cp) ∧
    (∀ get p b0 b1 b2 b3, get p = b0 → get (p + 1) = b1 →
      get (p + 2) = b2 → get (p + 3) = b3 →
      tinyHex4At get p =
        if hex4Ok b0 b1 b2 b3 then some (hex4Cp b0 b1 b2 b3) else none) ∧
    (∀ p m, (∀ k, k < 4 → p.Readable m k) →
      tinyHex4At (fun k => utf8MemByte p m k) 0 =
        if hex4Ok (utf8MemByte p m 0) (utf8MemByte p m 1)
            (utf8MemByte p m 2) (utf8MemByte p m 3) then
          some (hex4Cp (utf8MemByte p m 0) (utf8MemByte p m 1)
            (utf8MemByte p m 2) (utf8MemByte p m 3))
        else none) ∧
    (tinyPow10.length = 23) ∧
    (∀ e < 23, tinyPow10At e = some (pow10FusedFloats.getD e 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact tinyIsWsByte_eq c
  · intro c
    unfold tinyIsDigit
    rw [tinyHelperDecideAndBool]
  · intro c
    unfold tinyIsRunEnd Zjson.ParserProof.ModelFused.isRunEnd
    simp only [tinyHelperUInt8BeqEqDecide, tinyHelperDecideOrBool, Bool.or_assoc]
  · intro cp
    exact tinyIsNoncharacter_eq_IsNoncharacter cp
  · intro get p b0 b1 b2 b3 h0 h1 h2 h3
    exact tinyHex4At_eq_hex4 get p b0 b1 b2 b3 h0 h1 h2 h3
  · intro p m hread
    exact tinyHex4At_mem_contract hread
  · exact tinyPow10_length
  · intro e he
    exact tinyPow10At_of_lt he

/-- Concrete readable four-byte `tinyDocArena` witness for the `hex4At`
byte-reader bridge. -/
theorem witness_tinyHex4At_mem_readable :
    let a := tinyDocArena [0x30, 0x61, 0x46, 0x39]
    (∀ k, k < 4 → a.1.Readable a.2 k) ∧
      tinyHex4At (fun k => utf8MemByte a.1 a.2 k) 0 = some 0x0AF9 := by
  dsimp only
  have hread : ∀ k, k < 4 →
      (tinyDocArena [0x30, 0x61, 0x46, 0x39]).1.Readable
        (tinyDocArena [0x30, 0x61, 0x46, 0x39]).2 k := by
    intro k hk
    exact tinyDocArena_readable [0x30, 0x61, 0x46, 0x39] k (by simpa using hk)
  constructor
  · exact hread
  · rw [tinyHex4At_mem_contract hread]
    have h0 : utf8MemByte (tinyDocArena [0x30, 0x61, 0x46, 0x39]).1
        (tinyDocArena [0x30, 0x61, 0x46, 0x39]).2 0 = 0x30 := by
      rw [tinyDocArena_byte [0x30, 0x61, 0x46, 0x39] 0 (by decide)]
      rfl
    have h1 : utf8MemByte (tinyDocArena [0x30, 0x61, 0x46, 0x39]).1
        (tinyDocArena [0x30, 0x61, 0x46, 0x39]).2 1 = 0x61 := by
      rw [tinyDocArena_byte [0x30, 0x61, 0x46, 0x39] 1 (by decide)]
      rfl
    have h2 : utf8MemByte (tinyDocArena [0x30, 0x61, 0x46, 0x39]).1
        (tinyDocArena [0x30, 0x61, 0x46, 0x39]).2 2 = 0x46 := by
      rw [tinyDocArena_byte [0x30, 0x61, 0x46, 0x39] 2 (by decide)]
      rfl
    have h3 : utf8MemByte (tinyDocArena [0x30, 0x61, 0x46, 0x39]).1
        (tinyDocArena [0x30, 0x61, 0x46, 0x39]).2 3 = 0x39 := by
      rw [tinyDocArena_byte [0x30, 0x61, 0x46, 0x39] 3 (by decide)]
      rfl
    rw [h0, h1, h2, h3]
    decide

#print axioms tinyHex4At_mem_contract
#print axioms tinyHelperDenotation_contract
#print axioms witness_tinyHex4At_mem_readable

end Zjson.MemoryBridge
