/-
The signed 32-bit value domain and its exact two's-complement erasure to
`UInt32`.

A signed `c_int` is the whole range `-2^31 .. 2^31 - 1`. Its runtime image is
the two's-complement `u32` pattern: `sIntToU32` is the erasure every later
module uses, and `u32ToSInt` is its inverse on the range. The pair is a
bijection between the signed range and every 32-bit pattern, which is why a
signed `c_int` has no runtime range fault: every value the machine can carry
denotes exactly one signed integer.

The definitions are total on `Int` and `UInt32`; range membership is the
separate predicate `SInt.inRange`, proved for the `u32ToSInt` image and used as
the hypothesis of the round-trip lemma.
-/

namespace Zjson.JsonSurface.DenoteSigned

/-- Membership in the signed 32-bit range `-2^31 .. 2^31 - 1`. -/
def SInt.inRange (v : Int) : Prop := -(2 ^ 31) ≤ v ∧ v ≤ 2 ^ 31 - 1

/-- The smallest signed `c_int`: `-2^31`. -/
def sIntMin : Int := -(2 ^ 31)

/-- The largest signed `c_int`: `2^31 - 1`. -/
def sIntMax : Int := 2 ^ 31 - 1

/-- The two's-complement `u32` image of a signed value. A non-negative value
is its numeral; a negative value is `2^32 - |v|`. -/
def sIntToU32 (v : Int) : UInt32 :=
  if 0 ≤ v then UInt32.ofNat v.toNat
  else UInt32.ofNat (2 ^ 32 - (-v).toNat)

/-- The signed reading of a 32-bit pattern: the pattern itself below `2^31`,
and the pattern minus `2^32` above it. -/
def u32ToSInt (u : UInt32) : Int :=
  if u.toNat < 2 ^ 31 then (u.toNat : Int) else (u.toNat : Int) - 2 ^ 32

/-- The numeral reading of `UInt32.ofNat`, stated in the constructor's own
shape so it rewrites the definition's applications. -/
theorem uint32_ofNat_toNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 :=
  UInt32.toNat_ofNat

/-- Every 32-bit pattern denotes a value in the signed range. -/
theorem u32ToSInt_in_range (u : UInt32) : SInt.inRange (u32ToSInt u) := by
  have hlt : u.toNat < 2 ^ 32 := UInt32.toNat_lt u
  unfold u32ToSInt SInt.inRange
  split
  · next h => constructor <;> omega
  · next h =>
      have hge : 2 ^ 31 ≤ u.toNat := Nat.le_of_not_lt h
      constructor <;> omega

/-- The erasure of a range value reads back exactly. -/
theorem u32ToSInt_sIntToU32 {v : Int} (h : SInt.inRange v) :
    u32ToSInt (sIntToU32 v) = v := by
  obtain ⟨hlo, hhi⟩ := h
  unfold sIntToU32
  split
  · next hv =>
      have hnat : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
      have hmod : v.toNat % 2 ^ 32 = v.toNat := by
        apply Nat.mod_eq_of_lt
        omega
      have hto : (UInt32.ofNat v.toNat).toNat = v.toNat := by
        rw [uint32_ofNat_toNat, hmod]
      unfold u32ToSInt
      rw [hto]
      split <;> omega
  · next hv =>
      have hneg : 0 ≤ -v := by omega
      have hnat : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg hneg
      have hle : (-v).toNat ≤ 2 ^ 31 := by omega
      have hmod : (2 ^ 32 - (-v).toNat) % 2 ^ 32 = 2 ^ 32 - (-v).toNat := by
        apply Nat.mod_eq_of_lt
        omega
      have hto : (UInt32.ofNat (2 ^ 32 - (-v).toNat)).toNat = 2 ^ 32 - (-v).toNat := by
        rw [uint32_ofNat_toNat, hmod]
      unfold u32ToSInt
      rw [hto]
      split <;> omega

/-- The signed reading of an erased value is that value. -/
theorem sIntToU32_u32ToSInt (u : UInt32) : sIntToU32 (u32ToSInt u) = u := by
  have hlt : u.toNat < 2 ^ 32 := UInt32.toNat_lt u
  unfold u32ToSInt
  split
  · next h =>
      unfold sIntToU32
      split
      · next hv =>
          have hnat : ((u.toNat : Int)).toNat = u.toNat := Int.toNat_natCast u.toNat
          rw [hnat, UInt32.ofNat_toNat]
      · next hv => omega
  · next h =>
      have hge : 2 ^ 31 ≤ u.toNat := Nat.le_of_not_lt h
      unfold sIntToU32
      split
      · next hv => omega
      · next hv =>
          have hpos : (-(((u.toNat : Int) - 2 ^ 32))).toNat = 2 ^ 32 - u.toNat := by
            have hcast : -(((u.toNat : Int) - 2 ^ 32)) = ((2 ^ 32 - u.toNat : Nat) : Int) := by
              omega
            rw [hcast, Int.toNat_natCast]
          rw [hpos]
          have hsub : 2 ^ 32 - (2 ^ 32 - u.toNat) = u.toNat := by omega
          rw [hsub, UInt32.ofNat_toNat]

/-- `-1` erases to the all-ones pattern. -/
theorem sIntToU32_neg_one : sIntToU32 (-1) = 4294967295 := by decide

/-- `-2^31` erases to the high-bit-only pattern. -/
theorem sIntToU32_min : sIntToU32 (-(2 ^ 31)) = 2147483648 := by decide

/-- `0` erases to the zero pattern. -/
theorem sIntToU32_zero : sIntToU32 0 = 0 := by decide

/-- `2^31 - 1` erases to the all-ones-below-the-high-bit pattern. -/
theorem sIntToU32_max : sIntToU32 (2 ^ 31 - 1) = 2147483647 := by decide

end Zjson.JsonSurface.DenoteSigned
