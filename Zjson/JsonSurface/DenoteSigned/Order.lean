/-
Signed comparison over the two's-complement erasure.

The sign of a 32-bit pattern is its high bit. Ordering two patterns as signed
integers is the high-bit comparison, and within equal signs the unsigned
comparison of the patterns. The four encodings below are exactly the surface
expandible form (`@as(u32, ·)`, `>=`,`<`,`==`, `!`, `&&`, `||`); each is proved
equal to the `Int` order of the `u32ToSInt` readings, and the positive-range
lemmas record that below `2^31` the signed and unsigned comparisons coincide.

`eq`/`ne` need no expansion: the erasure is injective on the whole 32-bit
range, so equality of patterns is equality of signed values.
-/

import Zjson.JsonSurface.DenoteSigned.SInt
import Zjson.Core.Basic

namespace Zjson.JsonSurface.DenoteSigned

open Zjson.Core (CmpOp)

/-- The sign bit of a 32-bit pattern: the high bit (`2^31`) is set. -/
def signBit (u : UInt32) : Bool := decide (2 ^ 31 ≤ u.toNat)

/-- The sign constant the surface expansion compares against: `2^31`. -/
def signConst : UInt32 := 2147483648

/-- Signed `<` through the sign bit. -/
def sLtEnc (a b : UInt32) : Bool :=
  (signBit a && !signBit b) ||
    ((signBit a == signBit b) && decide (a.toNat < b.toNat))

/-- Signed `<=` through the sign bit. -/
def sLeEnc (a b : UInt32) : Bool :=
  (signBit a && !signBit b) ||
    ((signBit a == signBit b) && decide (a.toNat ≤ b.toNat))

/-- Signed `>` through the sign bit. -/
def sGtEnc (a b : UInt32) : Bool :=
  (!signBit a && signBit b) ||
    ((signBit a == signBit b) && decide (b.toNat < a.toNat))

/-- Signed `>=` through the sign bit. -/
def sGeEnc (a b : UInt32) : Bool :=
  (!signBit a && signBit b) ||
    ((signBit a == signBit b) && decide (b.toNat ≤ a.toNat))

/-- The signed comparison the expansion denotes. `eq`/`ne` are the pattern
comparison itself; the four orderings use the sign-bit encodings. -/
def sCmp : CmpOp → UInt32 → UInt32 → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => sLtEnc a b
  | .le, a, b => sLeEnc a b
  | .gt, a, b => sGtEnc a b
  | .ge, a, b => sGeEnc a b

/-! ## The sign bit -/

/-- A pattern below `2^31` has sign bit false. -/
theorem signBit_false {u : UInt32} (h : u.toNat < 2 ^ 31) : signBit u = false := by
  unfold signBit
  simp [h]

/-- A pattern at or above `2^31` has sign bit true. -/
theorem signBit_true {u : UInt32} (h : 2 ^ 31 ≤ u.toNat) : signBit u = true := by
  unfold signBit
  simp [h]

/-- The non-negative branch of the signed reading. -/
theorem u32ToSInt_of_lt {u : UInt32} (h : u.toNat < 2 ^ 31) :
    u32ToSInt u = (u.toNat : Int) := by
  simp [u32ToSInt, h]

/-- The negative branch of the signed reading. -/
theorem u32ToSInt_of_ge {u : UInt32} (h : ¬ u.toNat < 2 ^ 31) :
    u32ToSInt u = (u.toNat : Int) - 2 ^ 32 := by
  simp [u32ToSInt, h]

/-- The sign bit is the sign of the signed reading. -/
theorem signBit_spec (u : UInt32) : signBit u = decide (u32ToSInt u < 0) := by
  by_cases h : u.toNat < 2 ^ 31
  · rw [signBit_false h, u32ToSInt_of_lt h]
    have hP : ¬ ((u.toNat : Int) < 0) := by omega
    rw [decide_eq_false hP]
  · rw [signBit_true (Nat.le_of_not_lt h), u32ToSInt_of_ge h]
    have hlt := UInt32.toNat_lt u
    have hP : ((u.toNat : Int) - 2 ^ 32 < 0) := by omega
    rw [decide_eq_true hP]

/-! ## Per-operator specifications -/

/-- Signed `<` agrees with the `Int` order of the readings. -/
theorem sLtEnc_spec (a b : UInt32) :
    sLtEnc a b = decide (u32ToSInt a < u32ToSInt b) := by
  have halt := UInt32.toNat_lt a
  have hblt := UInt32.toNat_lt b
  by_cases ha : a.toNat < 2 ^ 31 <;> by_cases hb : b.toNat < 2 ^ 31
  · rw [sLtEnc, signBit_false ha, signBit_false hb, u32ToSInt_of_lt ha,
      u32ToSInt_of_lt hb]
    simp
  · have h1 := u32ToSInt_of_lt ha
    have h2 := u32ToSInt_of_ge hb
    have hP : ¬ u32ToSInt a < u32ToSInt b := by rw [h1, h2]; omega
    rw [sLtEnc, signBit_false ha, signBit_true (Nat.le_of_not_lt hb),
      decide_eq_false hP]
    simp
  · have h1 := u32ToSInt_of_ge ha
    have h2 := u32ToSInt_of_lt hb
    have hP : u32ToSInt a < u32ToSInt b := by rw [h1, h2]; omega
    rw [sLtEnc, signBit_true (Nat.le_of_not_lt ha), signBit_false hb,
      decide_eq_true hP]
    simp
  · rw [sLtEnc, signBit_true (Nat.le_of_not_lt ha), signBit_true (Nat.le_of_not_lt hb),
      u32ToSInt_of_ge ha, u32ToSInt_of_ge hb]
    simp

/-- Signed `<=` agrees with the `Int` order of the readings. -/
theorem sLeEnc_spec (a b : UInt32) :
    sLeEnc a b = decide (u32ToSInt a ≤ u32ToSInt b) := by
  have halt := UInt32.toNat_lt a
  have hblt := UInt32.toNat_lt b
  by_cases ha : a.toNat < 2 ^ 31 <;> by_cases hb : b.toNat < 2 ^ 31
  · rw [sLeEnc, signBit_false ha, signBit_false hb, u32ToSInt_of_lt ha,
      u32ToSInt_of_lt hb]
    simp
  · have h1 := u32ToSInt_of_lt ha
    have h2 := u32ToSInt_of_ge hb
    have hP : ¬ u32ToSInt a ≤ u32ToSInt b := by rw [h1, h2]; omega
    rw [sLeEnc, signBit_false ha, signBit_true (Nat.le_of_not_lt hb),
      decide_eq_false hP]
    simp
  · have h1 := u32ToSInt_of_ge ha
    have h2 := u32ToSInt_of_lt hb
    have hP : u32ToSInt a ≤ u32ToSInt b := by rw [h1, h2]; omega
    rw [sLeEnc, signBit_true (Nat.le_of_not_lt ha), signBit_false hb,
      decide_eq_true hP]
    simp
  · rw [sLeEnc, signBit_true (Nat.le_of_not_lt ha), signBit_true (Nat.le_of_not_lt hb),
      u32ToSInt_of_ge ha, u32ToSInt_of_ge hb]
    simp

/-- Signed `>` agrees with the `Int` order of the readings. -/
theorem sGtEnc_spec (a b : UInt32) :
    sGtEnc a b = decide (u32ToSInt b < u32ToSInt a) := by
  have halt := UInt32.toNat_lt a
  have hblt := UInt32.toNat_lt b
  by_cases ha : a.toNat < 2 ^ 31 <;> by_cases hb : b.toNat < 2 ^ 31
  · rw [sGtEnc, signBit_false ha, signBit_false hb, u32ToSInt_of_lt ha,
      u32ToSInt_of_lt hb]
    simp
  · have h1 := u32ToSInt_of_lt ha
    have h2 := u32ToSInt_of_ge hb
    have hP : u32ToSInt b < u32ToSInt a := by rw [h1, h2]; omega
    rw [sGtEnc, signBit_false ha, signBit_true (Nat.le_of_not_lt hb),
      decide_eq_true hP]
    simp
  · have h1 := u32ToSInt_of_ge ha
    have h2 := u32ToSInt_of_lt hb
    have hP : ¬ u32ToSInt b < u32ToSInt a := by rw [h1, h2]; omega
    rw [sGtEnc, signBit_true (Nat.le_of_not_lt ha), signBit_false hb,
      decide_eq_false hP]
    simp
  · rw [sGtEnc, signBit_true (Nat.le_of_not_lt ha), signBit_true (Nat.le_of_not_lt hb),
      u32ToSInt_of_ge ha, u32ToSInt_of_ge hb]
    simp

/-- Signed `>=` agrees with the `Int` order of the readings. -/
theorem sGeEnc_spec (a b : UInt32) :
    sGeEnc a b = decide (u32ToSInt b ≤ u32ToSInt a) := by
  have halt := UInt32.toNat_lt a
  have hblt := UInt32.toNat_lt b
  by_cases ha : a.toNat < 2 ^ 31 <;> by_cases hb : b.toNat < 2 ^ 31
  · rw [sGeEnc, signBit_false ha, signBit_false hb, u32ToSInt_of_lt ha,
      u32ToSInt_of_lt hb]
    simp
  · have h1 := u32ToSInt_of_lt ha
    have h2 := u32ToSInt_of_ge hb
    have hP : u32ToSInt b ≤ u32ToSInt a := by rw [h1, h2]; omega
    rw [sGeEnc, signBit_false ha, signBit_true (Nat.le_of_not_lt hb),
      decide_eq_true hP]
    simp
  · have h1 := u32ToSInt_of_ge ha
    have h2 := u32ToSInt_of_lt hb
    have hP : ¬ u32ToSInt b ≤ u32ToSInt a := by rw [h1, h2]; omega
    rw [sGeEnc, signBit_true (Nat.le_of_not_lt ha), signBit_false hb,
      decide_eq_false hP]
    simp
  · rw [sGeEnc, signBit_true (Nat.le_of_not_lt ha), signBit_true (Nat.le_of_not_lt hb),
      u32ToSInt_of_ge ha, u32ToSInt_of_ge hb]
    simp

/-- The erasure is injective on the whole 32-bit range: equal signed readings
are equal patterns. -/
theorem u32ToSInt_injective {a b : UInt32} (h : u32ToSInt a = u32ToSInt b) :
    a = b := by
  have h' : sIntToU32 (u32ToSInt a) = sIntToU32 (u32ToSInt b) := by rw [h]
  rwa [sIntToU32_u32ToSInt, sIntToU32_u32ToSInt] at h'

/-- Signed equality is pattern equality. -/
theorem sCmp_eq_spec (a b : UInt32) :
    sCmp .eq a b = decide (u32ToSInt a = u32ToSInt b) := by
  rw [sCmp, decide_eq_decide]
  constructor
  · intro h; rw [h]
  · exact u32ToSInt_injective

/-- Signed inequality is pattern inequality. -/
theorem sCmp_ne_spec (a b : UInt32) :
    sCmp .ne a b = decide (u32ToSInt a ≠ u32ToSInt b) := by
  rw [sCmp, decide_eq_decide]
  constructor
  · intro h e; exact h (u32ToSInt_injective e)
  · intro h e; exact h (by rw [e])

/-- The signed comparison at any operator is the `Int` relation of the
readings. -/
theorem sCmp_spec (op : CmpOp) (a b : UInt32) :
    sCmp op a b =
      (match op with
       | .eq => decide (u32ToSInt a = u32ToSInt b)
       | .ne => decide (u32ToSInt a ≠ u32ToSInt b)
       | .lt => decide (u32ToSInt a < u32ToSInt b)
       | .le => decide (u32ToSInt a ≤ u32ToSInt b)
       | .gt => decide (u32ToSInt b < u32ToSInt a)
       | .ge => decide (u32ToSInt b ≤ u32ToSInt a)) := by
  cases op
  · exact sCmp_eq_spec a b
  · exact sCmp_ne_spec a b
  · exact sLtEnc_spec a b
  · exact sLeEnc_spec a b
  · exact sGtEnc_spec a b
  · exact sGeEnc_spec a b

/-! ## Positive range and the offset equivalence -/

/-- Below `2^31` the signed `<` is the unsigned `<`. -/
theorem sLtEnc_pos {a b : UInt32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    sLtEnc a b = decide (a.toNat < b.toNat) := by
  rw [sLtEnc, signBit_false ha, signBit_false hb]
  simp

/-- Below `2^31` the signed `<=` is the unsigned `<=`. -/
theorem sLeEnc_pos {a b : UInt32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    sLeEnc a b = decide (a.toNat ≤ b.toNat) := by
  rw [sLeEnc, signBit_false ha, signBit_false hb]
  simp

/-- Below `2^31` the signed `>` is the unsigned `>`. -/
theorem sGtEnc_pos {a b : UInt32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    sGtEnc a b = decide (b.toNat < a.toNat) := by
  rw [sGtEnc, signBit_false ha, signBit_false hb]
  simp

/-- Below `2^31` the signed `>=` is the unsigned `>=`. -/
theorem sGeEnc_pos {a b : UInt32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    sGeEnc a b = decide (b.toNat ≤ a.toNat) := by
  rw [sGeEnc, signBit_false ha, signBit_false hb]
  simp

/-- The offset-by-`2^31` reading of a pattern is its signed value plus
`2^31`. -/
theorem offset_toSInt (u : UInt32) :
    (((u.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) = u32ToSInt u + 2 ^ 31 := by
  have hlt := UInt32.toNat_lt u
  by_cases h : u.toNat < 2 ^ 31
  · have hmod : (u.toNat + 2 ^ 31) % 2 ^ 32 = u.toNat + 2 ^ 31 := by
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, u32ToSInt_of_lt h, Int.natCast_add]
    omega
  · have hge : 2 ^ 31 ≤ u.toNat := Nat.le_of_not_lt h
    have hsplit : u.toNat + 2 ^ 31 = 2 ^ 32 + (u.toNat - 2 ^ 31) := by omega
    have hmod : (u.toNat + 2 ^ 31) % 2 ^ 32 = u.toNat - 2 ^ 31 := by
      rw [hsplit, Nat.add_mod_left]
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, u32ToSInt_of_ge h, Int.natCast_sub hge]
    omega

/-- The signed order is the unsigned order of the `2^31`-offset readings. -/
theorem signed_offset_iff (a b : UInt32) :
    u32ToSInt a < u32ToSInt b ↔
      ((a.toNat + 2 ^ 31) % 2 ^ 32) < ((b.toNat + 2 ^ 31) % 2 ^ 32) := by
  have ha := offset_toSInt a
  have hb := offset_toSInt b
  constructor
  · intro h
    have h' : (((a.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) <
        (((b.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) := by omega
    exact Int.ofNat_lt.mp h'
  · intro h
    have h' : (((a.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) <
        (((b.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) := Int.ofNat_lt.mpr h
    omega

end Zjson.JsonSurface.DenoteSigned
