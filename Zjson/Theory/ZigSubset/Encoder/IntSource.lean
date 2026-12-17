/-
Integer text writers of the encoder (`python/src/zigolean_dumps.zig`): the
decimal spelling model and its bridge to D1's `decimalDigitList`/`decimalDigits`/
`intText`, the two-digit LUT and `writePair`, `write4`, `write4Pad`,
`writeDigits32`, `writeDigits` and `digitCount`/`writeIntText`.

Source slices pinned by exact text and SHA-256 below.  Whole file
`python/src/zigolean_dumps.zig`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`.
Each transcribed slice covers a whole function; the ranges are:

| definition | lines | sha256 |
|---|---|---|
| `digitCount` | 238-240 | `b79e5a8d…` |
| `writeIntText` | 244-246 | `489faea7…` |
| `writeDigits32` | 360-388 | `6742769a…` |
| `writeDigits` | 399-455 | `5748849a…` |
| `dec_digits_lut` | 1130-1138 | `f16ff0e1…` |
| `writePair` | 1141-1144 | `86f9402c…` |
| `write4` | 1147-1164 | `137c598f…` |
| `write4Pad` | 1167-1170 | `f03bff8f…` |

Each range is the exact function extent in the working file: `writeIntText`
ends at `:246`, `writeDigits32` ends at `:388` (its doc comment belongs to
`writeDigits`, which starts at `:399`), and `writeDigits` ends at `:455` with
its final `return` line.  Every transcription occurs verbatim in the working
file.

Byte addressing.  Every byte-addressed statement carries `p.width = 1` (the
source's `[*]u8`), as the module `Externs` requires: `Ptr.store?` addresses
element `i` at `p.offset + i * p.width`, so only a width-one pointer makes the
byte offsets of the text coincide with the element indices of `storeBytesFrom`.

The digit count of `decimalDigitCount` is taken as data (`n`) or proved
directly; the `@clz`/`1233 >> 12` estimate is not proved in this module and is
never assumed in the statement of any writer theorem.
-/
import Zjson.Theory.ZigSubset.Encoder.Externs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open ByteString
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `digitCount` (`python/src/zigolean_dumps.zig:238-240`),
sha256 `b79e5a8d14707cad201f58d820a7d747a716f811965615a92204f327bdeb3a66`. -/
def digitCountSourceText : String :=
  "inline fn digitCount(negative: bool, magnitude: u64) usize {\n" ++
  "    return decimalDigitCount(magnitude) + @intFromBool(negative);\n" ++
  "}\n"

/-- Digest of `digitCountSourceText` in the working source file. -/
def digitCountSha256 : String :=
  "b79e5a8d14707cad201f58d820a7d747a716f811965615a92204f327bdeb3a66"

/-- Exact text of `writeIntText` (`python/src/zigolean_dumps.zig:244-246`),
sha256 `489faea77cd6102da40c759bc11a7097dfc0fe39b7a82393e9c5b9edb1a9cfed`. -/
def writeIntTextSourceText : String :=
  "pub fn writeIntText(out: *[key_text_cap]u8, negative: bool, magnitude: u64) []const u8 {\n" ++
  "    return out[0..writeDigits(out, negative, magnitude)];\n" ++
  "}\n"

/-- Digest of `writeIntTextSourceText` in the working source file. -/
def writeIntTextSha256 : String :=
  "489faea77cd6102da40c759bc11a7097dfc0fe39b7a82393e9c5b9edb1a9cfed"

/-- Exact text of `writeDigits32` (`python/src/zigolean_dumps.zig:360-388`),
sha256 `6742769a81f750ffc084cf519657bd0a2ebc9d3fc8b341b5cd2bde15b0c72bb5`. -/
def writeDigits32SourceText : String :=
  "inline fn writeDigits32(p_in: [*]u8, negative: bool, magnitude: u32) usize {\n" ++
  "    var p = p_in;\n" ++
  "    if (negative) {\n" ++
  "        p[0] = '-';\n" ++
  "        p += 1;\n" ++
  "    }\n" ++
  "    var len: usize = 0;\n" ++
  "    if (magnitude < 10_000) {\n" ++
  "        len = write4(p, magnitude);\n" ++
  "    } else if (magnitude < 100_000_000) {\n" ++
  "        len = write4(p, magnitude / 10_000);\n" ++
  "        write4Pad(p + len, magnitude % 10_000);\n" ++
  "        len += 4;\n" ++
  "    } else {\n" ++
  "        const high = magnitude / 100_000_000;\n" ++
  "        if (high >= 10) {\n" ++
  "            writePair(p, high);\n" ++
  "            len = 2;\n" ++
  "        } else {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(high));\n" ++
  "            len = 1;\n" ++
  "        }\n" ++
  "        const low = magnitude % 100_000_000;\n" ++
  "        write4Pad(p + len, low / 10_000);\n" ++
  "        write4Pad(p + len + 4, low % 10_000);\n" ++
  "        len += 8;\n" ++
  "    }\n" ++
  "    return @intFromPtr(p) - @intFromPtr(p_in) + len;\n" ++
  "}\n"

/-- Digest of `writeDigits32SourceText` in the working source file. -/
def writeDigits32Sha256 : String :=
  "6742769a81f750ffc084cf519657bd0a2ebc9d3fc8b341b5cd2bde15b0c72bb5"

/-- Exact text of `writeDigits` (`python/src/zigolean_dumps.zig:399-455`),
sha256 `5748849a3e5013919504ef7554457af31436be9c0e28d3a3a50a801707ee39b4`. -/
def writeDigitsSourceText : String :=
  "inline fn writeDigits(p_in: [*]u8, negative: bool, magnitude: u64) usize {\n" ++
  "    var p = p_in;\n" ++
  "    if (negative) {\n" ++
  "        p[0] = '-';\n" ++
  "        p += 1;\n" ++
  "    }\n" ++
  "    const n = decimalDigitCount(magnitude);\n" ++
  "    if (magnitude < 100) {\n" ++
  "        if (n == 1) {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(magnitude));\n" ++
  "        } else {\n" ++
  "            writePair(p, @intCast(magnitude));\n" ++
  "        }\n" ++
  "    } else if (magnitude < 10000) {\n" ++
  "        const q1 = magnitude / 100;\n" ++
  "        if (n == 3) {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(q1));\n" ++
  "            writePair(p + 1, @intCast(magnitude - q1 * 100));\n" ++
  "        } else {\n" ++
  "            writePair(p, @intCast(q1));\n" ++
  "            writePair(p + 2, @intCast(magnitude - q1 * 100));\n" ++
  "        }\n" ++
  "    } else if (magnitude < 1000000) {\n" ++
  "        const q1 = magnitude / 100;\n" ++
  "        const q2 = magnitude / 10000;\n" ++
  "        writePair(p + n - 2, @intCast(magnitude - q1 * 100));\n" ++
  "        writePair(p + n - 4, @intCast(q1 - q2 * 100));\n" ++
  "        if (n == 6) {\n" ++
  "            writePair(p, @intCast(q2));\n" ++
  "        } else {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(q2));\n" ++
  "        }\n" ++
  "    } else if (magnitude < 100000000) {\n" ++
  "        const q1 = magnitude / 100;\n" ++
  "        const q2 = magnitude / 10000;\n" ++
  "        const q3 = magnitude / 1000000;\n" ++
  "        writePair(p + n - 2, @intCast(magnitude - q1 * 100));\n" ++
  "        writePair(p + n - 4, @intCast(q1 - q2 * 100));\n" ++
  "        writePair(p + n - 6, @intCast(q2 - q3 * 100));\n" ++
  "        if (n == 8) {\n" ++
  "            writePair(p, @intCast(q3));\n" ++
  "        } else {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(q3));\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        var x = magnitude;\n" ++
  "        var i = n;\n" ++
  "        while (i >= 2) {\n" ++
  "            const q = x / 100;\n" ++
  "            writePair(p + i - 2, @intCast(x - q * 100));\n" ++
  "            x = q;\n" ++
  "            i -= 2;\n" ++
  "        }\n" ++
  "        if (i == 1) p[0] = '0' + @as(u8, @intCast(x));\n" ++
  "    }\n" ++
  "    return n + @intFromBool(negative);\n" ++
  "}\n"

/-- Digest of `writeDigitsSourceText` in the working source file. -/
def writeDigitsSha256 : String :=
  "5748849a3e5013919504ef7554457af31436be9c0e28d3a3a50a801707ee39b4"

/-- Exact text of the `dec_digits_lut` comptime table
(`python/src/zigolean_dumps.zig:1130-1138`), sha256
`f16ff0e15b9fd285f055545b97e2aa03baa79fbc510f91890185832560fe6e01`. -/
def decDigitsLutSourceText : String :=
  "const dec_digits_lut: [200]u8 = blk: {\n" ++
  "    var table: [200]u8 = undefined;\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < 100) : (i += 1) {\n" ++
  "        table[i * 2] = '0' + @as(u8, @intCast(i / 10));\n" ++
  "        table[i * 2 + 1] = '0' + @as(u8, @intCast(i % 10));\n" ++
  "    }\n" ++
  "    break :blk table;\n" ++
  "};\n"

/-- Digest of `decDigitsLutSourceText` in the working source file. -/
def decDigitsLutSha256 : String :=
  "f16ff0e15b9fd285f055545b97e2aa03baa79fbc510f91890185832560fe6e01"

/-- Exact text of `writePair` (`python/src/zigolean_dumps.zig:1141-1144`),
sha256 `86f9402cf86a59ddf4e66916ea2814645b11e997605b7ab0b78063355a939d6d`. -/
def writePairSourceText : String :=
  "inline fn writePair(p: [*]u8, index: u32) void {\n" ++
  "    const src = dec_digits_lut[index * 2 ..].ptr;\n" ++
  "    @as(*align(1) u16, @ptrCast(p)).* = @as(*align(1) const u16, @ptrCast(src)).*;\n" ++
  "}\n"

/-- Digest of `writePairSourceText` in the working source file. -/
def writePairSha256 : String :=
  "86f9402cf86a59ddf4e66916ea2814645b11e997605b7ab0b78063355a939d6d"

/-- Exact text of `write4` (`python/src/zigolean_dumps.zig:1147-1164`),
sha256 `137c598f36d1d258d91ffa9e72c89390f4973cf149524300caf3b455d3a96cc1`. -/
def write4SourceText : String :=
  "inline fn write4(p: [*]u8, n: u32) usize {\n" ++
  "    if (n < 100) {\n" ++
  "        if (n < 10) {\n" ++
  "            p[0] = '0' + @as(u8, @intCast(n));\n" ++
  "            return 1;\n" ++
  "        }\n" ++
  "        writePair(p, n);\n" ++
  "        return 2;\n" ++
  "    }\n" ++
  "    if (n < 1000) {\n" ++
  "        p[0] = '0' + @as(u8, @intCast(n / 100));\n" ++
  "        writePair(p + 1, n % 100);\n" ++
  "        return 3;\n" ++
  "    }\n" ++
  "    writePair(p, n / 100);\n" ++
  "    writePair(p + 2, n % 100);\n" ++
  "    return 4;\n" ++
  "}\n"

/-- Digest of `write4SourceText` in the working source file. -/
def write4Sha256 : String :=
  "137c598f36d1d258d91ffa9e72c89390f4973cf149524300caf3b455d3a96cc1"

/-- Exact text of `write4Pad` (`python/src/zigolean_dumps.zig:1167-1170`),
sha256 `f03bff8f11598e6906c361da451a8d68872a167bcbca56df28778ab85a7261bf`. -/
def write4PadSourceText : String :=
  "inline fn write4Pad(p: [*]u8, n: u32) void {\n" ++
  "    writePair(p, n / 100);\n" ++
  "    writePair(p + 2, n % 100);\n" ++
  "}\n"

/-- Digest of `write4PadSourceText` in the working source file. -/
def write4PadSha256 : String :=
  "f03bff8f11598e6906c361da451a8d68872a167bcbca56df28778ab85a7261bf"

/-- Exact text of the `pow10` table (`python/src/zigolean_dumps.zig:1106-1127`),
sha256 `d3d8772aa4015dfbbc5d5ef670c965a8803697bc2aa6aaa3d95689b33660a5e0`. -/
def pow10SourceText : String :=
  "const pow10 = [20]u64{\n" ++
  "    1,\n" ++
  "    10,\n" ++
  "    100,\n" ++
  "    1000,\n" ++
  "    10000,\n" ++
  "    100000,\n" ++
  "    1000000,\n" ++
  "    10000000,\n" ++
  "    100000000,\n" ++
  "    1000000000,\n" ++
  "    10000000000,\n" ++
  "    100000000000,\n" ++
  "    1000000000000,\n" ++
  "    10000000000000,\n" ++
  "    100000000000000,\n" ++
  "    1000000000000000,\n" ++
  "    10000000000000000,\n" ++
  "    100000000000000000,\n" ++
  "    1000000000000000000,\n" ++
  "    10000000000000000000,\n" ++
  "};\n"

/-- Digest of `pow10SourceText` in the working source file. -/
def pow10Sha256 : String :=
  "d3d8772aa4015dfbbc5d5ef670c965a8803697bc2aa6aaa3d95689b33660a5e0"

/-- Exact text of `decimalDigitCount`
(`python/src/zigolean_dumps.zig:1172-1179`),
sha256 `5c02b88ee527cd605d1242bc7b4e025061a4e44ca6f4eb6fea0a87e3aa12b3a5`. -/
def decimalDigitCountSourceText : String :=
  "/// Decimal digit count of a `u64`: a base-2 logarithm scaled by log10(2)\n" ++
  "/// gives a guess that one comparison against a power of ten corrects.\n" ++
  "inline fn decimalDigitCount(v: u64) usize {\n" ++
  "    const log2v: u32 = 63 - @clz(v | 1);\n" ++
  "    var d: usize = @intCast((log2v * 1233) >> 12);\n" ++
  "    if (v >= pow10[d + 1]) d += 1;\n" ++
  "    return d + 1;\n" ++
  "}\n"

/-- Digest of `decimalDigitCountSourceText` in the working source file. -/
def decimalDigitCountSha256 : String :=
  "5c02b88ee527cd605d1242bc7b4e025061a4e44ca6f4eb6fea0a87e3aa12b3a5"

/-! ## The arithmetic decimal spelling -/

/-- The decimal spelling of `m` as arithmetic digits, most significant first.
`m < 10` is the one-digit base case; otherwise the quotient is spelled and the
last digit appended.  This is identified with D1's `decimalDigitList`. -/
def decSpelling (m : Nat) : List UInt8 :=
  if h : m < 10 then [0x30 + UInt8.ofNat m]
  else decSpelling (m / 10) ++ [0x30 + UInt8.ofNat (m % 10)]
termination_by m
decreasing_by
  have hge : 10 ≤ m := by omega
  exact Nat.div_lt_self (by omega) (by decide)

theorem decSpelling_lt (m : Nat) (h : m < 10) :
    decSpelling m = [0x30 + UInt8.ofNat m] := by
  rw [decSpelling]
  exact dite_eq_left h

theorem decSpelling_ge (m : Nat) (h : ¬ m < 10) :
    decSpelling m = decSpelling (m / 10) ++ [0x30 + UInt8.ofNat (m % 10)] := by
  rw [decSpelling]
  exact dite_eq_right h

/-! ### Byte arithmetic helpers -/

private theorem uint8_30_toNat : (0x30 : UInt8).toNat = 48 := by decide

private theorem digit_byte_toNat {d : Nat} (hd : d < 10) :
    (0x30 + UInt8.ofNat d).toNat = 48 + d := by
  rw [UInt8.toNat_add, UInt8.toNat_ofNat_of_lt' (show d < 256 by omega), uint8_30_toNat,
    Nat.mod_eq_of_lt (show 48 + d < 2 ^ 8 by omega)]

/-- The byte `'0' + d` as `UInt8.ofNat (d + 48)` for a decimal digit `d`. -/
theorem ofNat_add_48 {d : Nat} (hd : d < 10) :
    UInt8.ofNat (d + 48) = 0x30 + UInt8.ofNat d := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat_of_lt' (show d + 48 < 256 by omega), digit_byte_toNat hd]
  omega

/-- `q * 10 + r` holds `q` as its tens and `r` as its units for `r < 10`. -/
private theorem div_ten_mul_add {q r : Nat} (hr : r < 10) : (q * 10 + r) / 10 = q := by
  rw [Nat.mul_comm q 10, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mod_ten_mul_add {q r : Nat} (hr : r < 10) : (q * 10 + r) % 10 = r := by
  rw [Nat.mul_comm q 10, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Appending one digit to a nonzero prefix. -/
theorem decSpelling_mul_ten_add {q r : Nat} (hq : 0 < q) (hr : r < 10) :
    decSpelling (q * 10 + r) = decSpelling q ++ [0x30 + UInt8.ofNat r] := by
  have hge : ¬ (q * 10 + r < 10) := by
    have h1 : 1 * 10 ≤ q * 10 := Nat.mul_le_mul_right 10 hq
    omega
  rw [decSpelling_ge (q * 10 + r) hge, div_ten_mul_add hr, mod_ten_mul_add hr]

/-! ### The D1 bridge -/

/-- The core `Nat.toDigits` recurrence at the `UInt8` level. -/
theorem decimalDigitList_step {m : Nat} (h : 10 ≤ m) :
    decimalDigitList m = decimalDigitList (m / 10) ++ [0x30 + UInt8.ofNat (m % 10)] := by
  have hm : ¬ (m < 10) := by omega
  have hmod : m % 10 < 10 := Nat.mod_lt m (by decide)
  unfold decimalDigitList
  rw [Nat.toDigits_eq_ite (by decide : 1 < 10), ite_eq_right hm, List.map_append]
  rw [List.map_cons, List.map_nil]
  rw [Nat.toNat_digitChar_of_lt_ten hmod, Nat.add_comm 48 (m % 10)]
  simp only [ofNat_add_48 hmod]

/-- The source's arithmetic spelling is D1's `decimalDigitList`. -/
theorem decSpelling_eq_decimalDigitList (m : Nat) :
    decSpelling m = decimalDigitList m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [decSpelling_lt m hm]
      unfold decimalDigitList
      rw [Nat.toDigits_of_lt_base (show m < 10 from hm), List.map_cons, List.map_nil]
      rw [Nat.toNat_digitChar_of_lt_ten hm, Nat.add_comm 48 m]
      simp only [ofNat_add_48 hm]
    · have h10 : 10 ≤ m := by omega
      rw [decSpelling_ge m hm, decimalDigitList_step h10,
        ih (m / 10) (Nat.div_lt_self (by omega) (by decide))]

/-! ### Spelling properties: non-emptiness, digit range, length -/

private theorem ofNat_char_digit_bounds (c : Char) (h : c.isDigit = true) :
    0x30 ≤ UInt8.ofNat c.toNat ∧ UInt8.ofNat c.toNat ≤ 0x39 := by
  have hd := (Char.isDigit_iff_toNat (c := c)).mp h
  obtain ⟨h1, h2⟩ := hd
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  have hcval : c.toNat < 256 := by omega
  have hR : (UInt8.ofNat c.toNat).toNat = c.toNat := UInt8.toNat_ofNat_of_lt' hcval
  have hL30 : (0x30 : UInt8).toNat = 48 := by decide
  have hL39 : (0x39 : UInt8).toNat = 57 := by decide
  constructor
  · rw [UInt8.le_iff_toNat_le, hR, hL30]
    omega
  · rw [UInt8.le_iff_toNat_le, hR, hL39]
    omega

private theorem decimalDigitList_ne (m : Nat) : decimalDigitList m ≠ [] := by
  intro h
  have h2 := congrArg List.length h
  simp only [decimalDigitList, List.length_map, List.length_nil] at h2
  have hpos := Nat.length_toDigits_pos (b := 10) (n := m)
  omega

/-- Every spelling is nonempty and consists of ASCII digits. -/
theorem decSpelling_spec (m : Nat) :
    decSpelling m ≠ [] ∧ ∀ b ∈ decSpelling m, 0x30 ≤ b ∧ b ≤ 0x39 := by
  constructor
  · rw [decSpelling_eq_decimalDigitList]
    exact decimalDigitList_ne m
  · intro b hb
    rw [decSpelling_eq_decimalDigitList] at hb
    simp only [decimalDigitList, List.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact ofNat_char_digit_bounds c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

/-- The digit count `n` pins the magnitude to `[10^(n-1), 10^n)`. -/
theorem decSpelling_length_spec {m n : Nat} (hm : 0 < m)
    (hn : n = (decSpelling m).length) :
    10 ^ (n - 1) ≤ m ∧ m < 10 ^ n := by
  have hlen : n = (Nat.toDigits 10 m).length := by
    rw [hn, decSpelling_eq_decimalDigitList]
    unfold decimalDigitList
    exact List.length_map _
  have hpos : 0 < n := by
    rw [hlen]
    exact Nat.length_toDigits_pos
  constructor
  · refine Nat.le_of_not_lt (fun hlt => ?_)
    by_cases hk : 0 < n - 1
    · have hle : (Nat.toDigits 10 m).length ≤ n - 1 :=
        (Nat.length_toDigits_le_iff (b := 10) (n := m) (k := n - 1) (by decide) hk).mpr hlt
      omega
    · have hn1 : n - 1 = 0 := by omega
      have hlt1 : m < 1 := by simpa [hn1] using hlt
      omega
  · have hle : (Nat.toDigits 10 m).length ≤ n := by omega
    exact (Nat.length_toDigits_le_iff (b := 10) (n := m) (k := n) (by decide) hpos).mp hle

/-- `length ≤ k` exactly for magnitudes below `10^k`. -/
theorem decSpelling_length_le_iff {m k : Nat} (hm : 0 < m) (hk : 0 < k) :
    (decSpelling m).length ≤ k ↔ m < 10 ^ k := by
  rw [decSpelling_eq_decimalDigitList]
  unfold decimalDigitList
  rw [List.length_map]
  exact Nat.length_toDigits_le_iff (b := 10) (n := m) (k := k) (by decide) hk

/-- The length bound including magnitude zero: `m < 10^k` implies the
spelling has at most `k` digits. -/
theorem decSpelling_length_le_of_lt {m k : Nat} (hk : 0 < k) (h : m < 10 ^ k) :
    (decSpelling m).length ≤ k := by
  by_cases hm : m = 0
  · subst hm
    rw [decSpelling_lt 0 (by decide)]
    simp only [List.length_singleton]
    omega
  · exact (decSpelling_length_le_iff (Nat.pos_of_ne_zero hm) hk).mpr h

/-- `length = k` exactly on the magnitude interval `[10^(k-1), 10^k)`. -/
theorem decSpelling_length_eq_iff {m k : Nat} (hm : 0 < m) (hk : 0 < k) :
    (decSpelling m).length = k ↔ 10 ^ (k - 1) ≤ m ∧ m < 10 ^ k := by
  constructor
  · intro h
    exact decSpelling_length_spec hm h.symm
  · intro ⟨h1, h2⟩
    have hle : (decSpelling m).length ≤ k := (decSpelling_length_le_iff hm hk).mpr h2
    have hge : ¬ ((decSpelling m).length ≤ k - 1) := by
      intro hbad
      by_cases hk1 : 0 < k - 1
      · have := (decSpelling_length_le_iff hm hk1).mp hbad
        omega
      · have hk1e : k = 1 := by omega
        have hne : decSpelling m ≠ [] := (decSpelling_spec m).1
        have hpos : 0 < (decSpelling m).length := List.length_pos_iff.mpr hne
        omega
    omega

/-- The digit count is determined by the magnitude interval. -/
theorem decSpelling_length_of_bounds {m k : Nat} (hk : 0 < k)
    (h1 : 10 ^ (k - 1) ≤ m) (h2 : m < 10 ^ k) :
    (decSpelling m).length = k := by
  have hm : 0 < m := by
    have hle1 : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  exact (decSpelling_length_eq_iff hm hk).mpr ⟨h1, h2⟩

/-! ### Integer spelling with sign, and the D1 `intText` bridge -/

/-- The signed decimal spelling: a leading `'-'` byte when `negative`, then the
magnitude's digits. -/
def intSpelling (negative : Bool) (magnitude : Nat) : List UInt8 :=
  (if negative then [0x2D] else []) ++ decSpelling magnitude

theorem intSpelling_length {negative : Bool} {magnitude : Nat} :
    (intSpelling negative magnitude).length =
      (if negative then 1 else 0) + (decSpelling magnitude).length := by
  unfold intSpelling
  rw [List.length_append]
  cases negative <;> simp

theorem intSpelling_nonempty (negative : Bool) (magnitude : Nat) :
    intSpelling negative magnitude ≠ [] := by
  unfold intSpelling
  cases negative with
  | false => simpa using (decSpelling_spec magnitude).1
  | true => simp

/-- D1's integer text of `±magnitude` is the byte string of `intSpelling`
excluding the `-0` spelling the writer never produces. -/
theorem intSpelling_eq_intText {negative : Bool} {magnitude : Nat}
    (h : ¬ (negative = true ∧ magnitude = 0)) :
    Zjson.Python.Dumps.intText
        (if negative then -(magnitude : Int) else (magnitude : Int)) =
      ByteString.literal (intSpelling negative magnitude) := by
  apply ByteString.eq_of_data_toList_eq
  cases negative with
  | false =>
    have hnn : ¬ ((magnitude : Int) < 0) := by
      simp only [Int.not_lt]
      exact Int.natCast_nonneg magnitude
    simp only [Bool.false_eq_true, ite_false]
    unfold Zjson.Python.Dumps.intText decimalDigits intSpelling
    rw [ite_eq_right hnn, Int.natAbs_natCast]
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    rw [ByteString.data_toList_literal, ByteString.data_toList_literal,
      decSpelling_eq_decimalDigitList]
  | true =>
    have hm : magnitude ≠ 0 := fun h0 => h ⟨rfl, h0⟩
    have hpos : 0 < magnitude := Nat.pos_of_ne_zero hm
    have hnat : (0 : Int) < (magnitude : Int) := Int.natCast_pos.mpr hpos
    have hneg : -(magnitude : Int) < 0 := by omega
    simp only [ite_true]
    unfold Zjson.Python.Dumps.intText decimalDigits intSpelling
    rw [ite_eq_left hneg, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [ite_true]
    rw [ByteString.data_toList_cons, ByteString.data_toList_literal,
      ByteString.data_toList_literal, List.singleton_append, decSpelling_eq_decimalDigitList]

/-! ## The `decimalDigitCount` estimate (`:1172-1179`) -/

/-- Leading-zero count of a 64-bit word — the source's `@clz` — written over
`Nat.log2`: for the nonzero word `v | 1` it is `64 - (Nat.log2 (v | 1) + 1)`. -/
def clz64 (x : Nat) : Nat :=
  if x = 0 then 64 else 64 - (Nat.log2 x + 1)

/-- The source's comptime `pow10` table (`:1106-1127`): the twenty entries
`10 ^ 0 … 10 ^ 19`. -/
def pow10Src : List Nat :=
  [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000,
   10000000000, 100000000000, 1000000000000, 10000000000000, 100000000000000,
   1000000000000000, 10000000000000000, 100000000000000000,
   1000000000000000000, 10000000000000000000]

/-- The `pow10[k]` lookup (the source indexes `d + 1 < 20`; outside the table
this returns `0`). -/
def pow10SrcAt (k : Nat) : Nat := pow10Src.getD k 0

/-- The source's `d`: `(log2v * 1233) >> 12`, where `log2v = 63 - @clz(v | 1)`
scales the base-2 logarithm by `log10(2)`. -/
def estimateD (v : Nat) : Nat := ((63 - clz64 (v ||| 1)) * 1233) >>> 12

/-- The source's `decimalDigitCount`: the estimate `d`, one `pow10[d + 1]`
comparison, and the count `d + 1` (or `d + 2` when the comparison fires). -/
def decimalDigitCountSrc (v : Nat) : Nat :=
  let d := estimateD v
  if v ≥ pow10SrcAt (d + 1) then d + 2 else d + 1

/-- The `pow10` table is the list of the first twenty powers of ten. -/
theorem pow10Src_eq_range :
    pow10Src = (List.range 20).map (fun k => 10 ^ k) := by decide

private theorem getD_map_range {α : Type} (f : Nat → α) (d : α) :
    ∀ (n k : Nat), k < n → ((List.range n).map f).getD k d = f k := by
  intro n
  induction n generalizing f d with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [List.range_succ_eq_map]
    cases k with
    | zero =>
      rw [List.map_cons, List.getD_cons_zero]
    | succ k' =>
      have hk' : k' < n := by omega
      show ((0 :: List.map Nat.succ (List.range n)).map f).getD (k' + 1) d = f (k' + 1)
      rw [List.map_cons, List.getD_cons_succ, List.map_map]
      have h := ih (f := fun j => f (j + 1)) (d := d) k' hk'
      exact h

/-- Table lookup inside the table: `pow10[k] = 10 ^ k` for `k < 20`. -/
theorem pow10SrcAt_eq {k : Nat} (hk : k < 20) : pow10SrcAt k = 10 ^ k := by
  rw [pow10SrcAt, pow10Src_eq_range]
  exact getD_map_range (fun j => 10 ^ j) 0 20 k hk

/-- `x >>> 12` is `x / 4096`, the source's `>> 12`. -/
theorem shiftRight_12 (x : Nat) : x >>> 12 = x / 4096 := by
  rw [Nat.shiftRight_eq_div_pow]

/-- `v ≤ v ||| 1`: setting the low bit never clears a bit. -/
theorem le_or_one (v : Nat) : v ≤ v ||| 1 := by
  apply Nat.le_of_testBit
  intro i h
  rw [Nat.testBit_or, h]
  rfl

private theorem log2_one : Nat.log2 1 = 0 := by
  rw [Nat.log2_def]
  rw [ite_eq_right (by decide : ¬ (2 : Nat) ≤ 1)]

/-- The estimate's two brackets hold for every 6-bit `log2v`: with
`d = (k * 1233) / 4096`, `10 ^ d ≤ 2 ^ k` and `2 ^ (k + 1) ≤ 10 ^ (d + 2)`.
Checked over the sixty-four possible values of `k` by kernel evaluation. -/
private theorem estimate_lower_all :
    (List.range 64).all (fun k =>
      decide (10 ^ ((k * 1233) / 4096) ≤ 2 ^ k)) = true := by decide

private theorem estimate_upper_all :
    (List.range 64).all (fun k =>
      decide (2 ^ (k + 1) ≤ 10 ^ ((k * 1233) / 4096 + 2))) = true := by decide

private theorem estimate_lower {k : Nat} (hk : k < 64) :
    10 ^ ((k * 1233) / 4096) ≤ 2 ^ k :=
  of_decide_eq_true (List.all_eq_true.mp estimate_lower_all k (List.mem_range.mpr hk))

private theorem estimate_upper {k : Nat} (hk : k < 64) :
    2 ^ (k + 1) ≤ 10 ^ ((k * 1233) / 4096 + 2) :=
  of_decide_eq_true (List.all_eq_true.mp estimate_upper_all k (List.mem_range.mpr hk))

/-- The estimate of zero is the one-digit count. -/
private theorem decimalDigitCountSrc_zero : decimalDigitCountSrc 0 = 1 := by
  have h01 : (0 ||| 1) = 1 := by rw [Nat.or_comm, Nat.or_zero]
  have hclz : clz64 (0 ||| 1) = 63 := by
    rw [h01]
    unfold clz64
    rw [ite_eq_right (by decide : ¬ (1 : Nat) = 0), log2_one]
  have hd : estimateD 0 = 0 := by
    unfold estimateD
    rw [hclz, shiftRight_12]
  unfold decimalDigitCountSrc
  dsimp only
  rw [hd]
  have hget : pow10SrcAt (0 + 1) = 10 := by
    have h := pow10SrcAt_eq (k := 1) (by decide : 1 < 20)
    simpa using h
  rw [hget]
  rw [ite_eq_right (by decide : ¬ (0 : Nat) ≥ 10)]

/-- The estimate agrees with the spelling on every positive `u64`. -/
private theorem decimalDigitCountSrc_eq_of_pos {v : Nat} (hv : 1 ≤ v)
    (h64 : v < 2 ^ 64) :
    decimalDigitCountSrc v = (decSpelling v).length := by
  have hv0 : v ≠ 0 := by omega
  have hm0 : (v ||| 1) ≠ 0 := by
    have hle : v ≤ v ||| 1 := le_or_one v
    intro h; rw [h] at hle; omega
  have hlog : Nat.log2 (v ||| 1) = Nat.log2 v := by
    apply (Nat.log2_eq_iff hm0).mpr
    constructor
    · exact Nat.le_trans (Nat.log2_self_le hv0) (le_or_one v)
    · apply Nat.or_lt_two_pow Nat.lt_log2_self
      have h1 : Nat.log2 1 < Nat.log2 v + 1 := by
        rw [log2_one]; omega
      exact (Nat.log2_lt (by decide : (1 : Nat) ≠ 0)).mp h1
  have hklt : Nat.log2 v < 64 := (Nat.log2_lt hv0).mpr h64
  have hk63 : Nat.log2 v ≤ 63 := by omega
  have hclz : 63 - clz64 (v ||| 1) = Nat.log2 v := by
    have hc : clz64 (v ||| 1) = 64 - (Nat.log2 (v ||| 1) + 1) := by
      unfold clz64
      rw [ite_eq_right hm0]
    rw [hc, hlog]
    omega
  have hd_lt : (Nat.log2 v * 1233) / 4096 < 19 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)]
    have h1 : Nat.log2 v * 1233 ≤ 63 * 1233 := Nat.mul_le_mul_right 1233 hk63
    have h2 : 63 * 1233 < 19 * 4096 := by decide
    omega
  have hdec : decimalDigitCountSrc v =
      (if v ≥ 10 ^ ((Nat.log2 v * 1233) / 4096 + 1) then
        (Nat.log2 v * 1233) / 4096 + 2
       else (Nat.log2 v * 1233) / 4096 + 1) := by
    unfold decimalDigitCountSrc
    dsimp only
    rw [show estimateD v = (Nat.log2 v * 1233) / 4096 from by
      unfold estimateD
      rw [hclz, shiftRight_12]]
    rw [pow10SrcAt_eq (k := (Nat.log2 v * 1233) / 4096 + 1) (by omega)]
  rw [hdec]
  by_cases hge : v ≥ 10 ^ ((Nat.log2 v * 1233) / 4096 + 1)
  · rw [ite_eq_left hge]
    have hkpos : 0 < (Nat.log2 v * 1233) / 4096 + 2 := by omega
    refine ((decSpelling_length_eq_iff (by omega : 0 < v) hkpos).mpr ?_).symm
    constructor
    · simpa using hge
    · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (estimate_upper hklt)
  · rw [ite_eq_right hge]
    have hlt : v < 10 ^ ((Nat.log2 v * 1233) / 4096 + 1) := by omega
    have hkpos : 0 < (Nat.log2 v * 1233) / 4096 + 1 := by omega
    refine ((decSpelling_length_eq_iff (by omega : 0 < v) hkpos).mpr ?_).symm
    constructor
    · simpa using Nat.le_trans (estimate_lower hklt) (Nat.log2_self_le hv0)
    · exact hlt

/-- The `@clz` + `(log2v * 1233) >> 12` + `pow10` correction estimate of the
source computes the digit count of every `u64` magnitude, zero included. -/
def DecimalDigitCountSpec : Prop :=
  ∀ v : Nat, v < 2 ^ 64 → decimalDigitCountSrc v = (decSpelling v).length

/-- `DecimalDigitCountSpec` holds: the sixty-four bracket checks above close
the estimate.  The transcription of `@clz` as `Nat.log2` and of the `pow10`
global as `pow10Src` are the two representational steps; both are named and
checked here, not assumed. -/
theorem decimalDigitCountSpec_holds : DecimalDigitCountSpec := by
  intro v h64
  by_cases hv : v = 0
  · subst hv
    rw [decimalDigitCountSrc_zero]
    have hdec0 : decSpelling 0 = [0x30 + UInt8.ofNat 0] := decSpelling_lt 0 (by decide)
    rw [hdec0]
    rfl
  · have hv1 : 1 ≤ v := by omega
    exact decimalDigitCountSrc_eq_of_pos hv1 h64

/-! ## The two-digit table and `writePair` -/

/-- Byte `j` of the `dec_digits_lut` comptime table: the initializer writes
`'0' + i / 10` at `2 * i` and `'0' + i % 10` at `2 * i + 1`. -/
def decDigitsLut (j : Nat) : UInt8 :=
  if j % 2 = 0 then 0x30 + UInt8.ofNat (j / 2 / 10)
  else 0x30 + UInt8.ofNat (j / 2 % 10)

/-- The two-byte decimal spelling of `i` (`00`..`99`), the table's row. -/
def pairBytes (i : Nat) : List UInt8 :=
  [0x30 + UInt8.ofNat (i / 10), 0x30 + UInt8.ofNat (i % 10)]

/-- The comptime table's row at `2 * index` is `pairBytes index` for every
index the table holds (`index < 100`), and the aligned two-byte load of the
row reads that row within the table's 200 bytes. -/
theorem decDigitsLut_pair {index : Nat} (h : index < 100) :
    index * 2 + 2 ≤ 200 ∧
    [decDigitsLut (index * 2), decDigitsLut (index * 2 + 1)] = pairBytes index := by
  have heven : index * 2 % 2 = 0 := Nat.mul_mod_left index 2
  have hodd : (index * 2 + 1) % 2 = 1 := by
    rw [Nat.mul_comm index 2, Nat.mul_add_mod_self_left 2 index 1,
      Nat.mod_eq_of_lt (by decide : (1 : Nat) < 2)]
  have hdiv : index * 2 / 2 = index := Nat.mul_div_left index (by decide : 0 < 2)
  have hdiv' : (index * 2 + 1) / 2 = index := by
    rw [Nat.mul_comm index 2, Nat.mul_add_div (by decide : 0 < 2),
      Nat.div_eq_of_lt (by decide : (1 : Nat) < 2), Nat.add_zero]
  refine ⟨by omega, ?_⟩
  unfold decDigitsLut pairBytes
  rw [ite_eq_left heven, ite_eq_right (by omega : ¬ (index * 2 + 1) % 2 = 0), hdiv, hdiv']
/-- Two digits with a leading zero only when `i ≥ 10`: `pairBytes i` is
`decSpelling i` exactly on the two-digit range. -/
theorem pairBytes_eq_decSpelling {i : Nat} (hlo : 10 ≤ i) (hhi : i < 100) :
    pairBytes i = decSpelling i := by
  have hge : ¬ i < 10 := by omega
  have hdiv : i / 10 < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  rw [decSpelling_ge i hge, decSpelling_lt (i / 10) hdiv]
  rfl

theorem pairBytes_length (i : Nat) : (pairBytes i).length = 2 := rfl

/-- A one-byte list has length one. -/
theorem singleton_length (b : UInt8) : ([b] : List UInt8).length = 1 := rfl

/-! ## Observation combinators over `storeBytesFrom` -/

private theorem getD_append_left {l₁ l₂ : List UInt8} {k : Nat} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k 0 = l₁.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_left hk]

private theorem getD_append_right (l₁ l₂ : List UInt8) (k : Nat) :
    (l₁ ++ l₂).getD (l₁.length + k) 0 = l₂.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_right (by omega : ¬ (l₁.length + k < l₁.length))]
  have hidx : l₁.length + k - l₁.length = k := by omega
  rw [hidx]

/-- Observations of adjacent spans of the same memory concatenate. -/
theorem observedFrom_concat {m : Mem} {p : Ptr} {off : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : ObservedFrom m p off bs₁.length bs₁)
    (h₂ : ObservedFrom m p (off + bs₁.length) bs₂.length bs₂) :
    ObservedFrom m p off (bs₁ ++ bs₂).length (bs₁ ++ bs₂) := by
  obtain ⟨_, c₁, hc₁, hg₁, hpt₁⟩ := h₁
  obtain ⟨_, c₂, hc₂, hg₂, hpt₂⟩ := h₂
  have hcc : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂)
  subst hcc
  refine ⟨Nat.le_refl _, c₁, hc₁, hg₁, ?_⟩
  intro k hk
  rw [List.length_append] at hk
  by_cases hk1 : k < bs₁.length
  · obtain ⟨hb, hi⟩ := hpt₁ k hk1
    refine ⟨?_, hi⟩
    rw [getD_append_left hk1]
    exact hb
  · have hkge : bs₁.length ≤ k := Nat.le_of_not_lt hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = bs₁.length + j := ⟨k - bs₁.length, by omega⟩
    have hj : j < bs₂.length := by omega
    obtain ⟨hb, hi⟩ := hpt₂ j hj
    have hoff : p.offset + off + (bs₁.length + j) = p.offset + (off + bs₁.length) + j := by omega
    refine ⟨?_, ?_⟩
    · rw [hoff, hb, getD_append_right]
    · rw [hoff]
      exact hi

/-- A successful byte-list store observes its own bytes at its own span. -/
theorem observedFrom_store {m m' : Mem} {p : Ptr} {off : Nat} {bs : List UInt8}
    (hpw : p.width = 1) (hne : 0 < bs.length)
    (hw : ∀ i, i < bs.length → p.Writable m (off + i))
    (h : storeBytesFrom m p off bs = some m') :
    ObservedFrom m' p off bs.length bs := by
  refine observedFrom_of_points rfl hne ?_
  intro k hk
  obtain ⟨c, hc, hg, hb, hi⟩ := storeBytesFrom_observed hpw hw h k hk
  exact ⟨c, hc, hg, by simpa only [Nat.add_assoc] using hb,
    by simpa only [Nat.add_assoc] using hi⟩

/-- A store below an observed span leaves that observation intact. -/
theorem observedFrom_prepend {m m' : Mem} {p : Ptr} {off k len : Nat} {bs pre : List UInt8}
    (hpw : p.width = 1) (h : storeBytesFrom m p k bs = some m')
    (hle : k + bs.length ≤ off) (hobs : ObservedFrom m p off len pre) :
    ObservedFrom m' p off len pre := by
  refine storeBytesFrom_frame hpw h ?_ hobs
  intro i hi
  left
  omega

/-- A store at or above an observed span leaves that observation intact. -/
theorem observedFrom_append_store {m m' : Mem} {p : Ptr} {off k len : Nat}
    {bs pre : List UInt8}
    (hpw : p.width = 1) (h : storeBytesFrom m p k bs = some m')
    (hge : off + len ≤ k) (hobs : ObservedFrom m p off len pre) :
    ObservedFrom m' p off len pre := by
  refine storeBytesFrom_frame hpw h ?_ hobs
  intro i hi
  right
  omega

/-! ## Store-sequence arithmetic helpers -/

private theorem storeBytesFrom_nil' {m m' : Mem} {p : Ptr} {k : Nat}
    (h : storeBytesFrom m p k [] = some m') : m' = m := by
  have h' : some m = some m' := by simpa only [storeBytesFrom] using h
  exact (Option.some.inj h').symm

private theorem storeBytesFrom_cons' {m m' : Mem} {p : Ptr} {k : Nat} {b : UInt8}
    {bs : List UInt8} (h : storeBytesFrom m p k (b :: bs) = some m') :
    ∃ m1, p.store? m k b.toNat = .ok m1 ∧ storeBytesFrom m1 p (k + 1) bs = some m' := by
  cases hst : p.store? m k b.toNat with
  | ok m1 => exact ⟨m1, rfl, by simpa only [storeBytesFrom, hst] using h⟩
  | error e => simp only [storeBytesFrom, hst] at h; cases h

/-- A store sequence preserves every writable element of a pointer. -/
theorem writable_of_storeBytesFrom {m m' : Mem} {p q : Ptr} {k : Nat} {bs : List UInt8}
    (h : storeBytesFrom m p k bs = some m') {j : Nat} (hq : q.Writable m j) :
    q.Writable m' j := by
  induction bs generalizing m k with
  | nil =>
      rw [storeBytesFrom_nil' h]
      exact hq
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons' h
      exact ih hrest ⟨hq.1, Ptr.store_preserves_bounds hstep hq.2⟩

/-- A store sequence preserves writability of a whole window. -/
theorem writable_window_of_storeBytesFrom {m m' : Mem} {p q : Ptr} {k n base : Nat}
    {bs : List UInt8} (h : storeBytesFrom m p k bs = some m')
    (hw : ∀ i, i < n → q.Writable m (base + i)) :
    ∀ i, i < n → q.Writable m' (base + i) :=
  fun i hi => writable_of_storeBytesFrom h (hw i hi)

/-- Observations of adjacent spans concatenate, with the length parameters
given explicitly rather than as `.length` projections. -/
theorem observedFrom_concat_len {m : Mem} {p : Ptr} {off len₁ len₂ : Nat}
    {bs₁ bs₂ : List UInt8}
    (h₁ : ObservedFrom m p off len₁ bs₁) (h₂ : ObservedFrom m p (off + len₁) len₂ bs₂)
    (hla : len₁ = bs₁.length) (hlb : len₂ = bs₂.length) :
    ObservedFrom m p off (bs₁ ++ bs₂).length (bs₁ ++ bs₂) := by
  subst hla
  subst hlb
  exact observedFrom_concat h₁ h₂

/-- Two observations of the same pointer's span concatenate when their lengths
are the lists' lengths and the second starts where the first ends. -/
theorem observed_concat_of_len {m : Mem} {p : Ptr} {oa ob la lb : Nat}
    {bsa bsb : List UInt8}
    (h1 : ObservedFrom m p oa la bsa) (h2 : ObservedFrom m p ob lb bsb)
    (hla : la = bsa.length) (hlb : lb = bsb.length) (hab : oa + bsa.length = ob) :
    ObservedFrom m p oa (la + lb) (bsa ++ bsb) := by
  subst hla
  subst hlb
  have h2' : ObservedFrom m p (oa + bsa.length) bsb.length bsb := by
    rw [hab]; exact h2
  have hc := observedFrom_concat h1 h2'
  simpa using hc

/-- A one-byte store observes that byte. -/
theorem observedFrom_single {m m' : Mem} {p : Ptr} {off : Nat} (b : UInt8)
    (hpw : p.width = 1) (hw : p.Writable m off)
    (h : storeBytesFrom m p off [b] = some m') :
    ObservedFrom m' p off 1 [b] := by
  refine observedFrom_store (bs := [b]) hpw (by simp) ?_ h
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simpa using hw

/-- A two-byte pair store observes its two bytes. -/
theorem observedFrom_pair {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (hw : ∀ k, k < 2 → p.Writable m (off + k))
    (h : storeBytesFrom m p off (pairBytes i) = some m') :
    ObservedFrom m' p off 2 (pairBytes i) :=
  observedFrom_store (bs := pairBytes i) hpw (by simp [pairBytes]) hw h

/-! ## `writePair` -/

/-- The source-level run of `writePair`: a two-byte store of the LUT row
`pairBytes i` at the write head. -/
def writePairM (m : Mem) (p : Ptr) (off : Nat) (i : Nat) : Option Mem :=
  storeBytesFrom m p off (pairBytes i)

theorem writePair_spec {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (hlo : 10 ≤ i) (hhi : i < 100)
    (hw : ∀ k, k < 2 → p.Writable m (off + k))
    (h : writePairM m p off i = some m') :
    ObservedFrom m' p off 2 (pairBytes i) :=
  observedFrom_pair hpw hw h

/-- A successful `writePairM` preserves writability and every observation
below the write head. -/
private theorem writePairM_stable {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (h : writePairM m p off i = some m') :
    (∀ {q : Ptr} {j : Nat}, q.Writable m j → q.Writable m' j) ∧
    (∀ {offPre : Nat} {pre : List UInt8}, offPre + pre.length ≤ off →
      ObservedFrom m p offPre pre.length pre → ObservedFrom m' p offPre pre.length pre) :=
  ⟨fun hq => writable_of_storeBytesFrom h hq,
    fun hle hpre => observedFrom_append_store hpw h hle hpre⟩

theorem writePairM_writable {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (h : writePairM m p off i = some m') {q : Ptr} {j : Nat}
    (hq : q.Writable m j) : q.Writable m' j :=
  (writePairM_stable hpw h).1 hq

theorem writePairM_frame {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (h : writePairM m p off i = some m')
    {offPre : Nat} {pre : List UInt8} (hle : offPre + pre.length ≤ off)
    (hpre : ObservedFrom m p offPre pre.length pre) :
    ObservedFrom m' p offPre pre.length pre :=
  (writePairM_stable hpw h).2 hle hpre

/-! ## Decimal group decompositions -/

private theorem div_div_100 (m : Nat) : m / 100 / 100 = m / 10000 := by
  rw [Nat.div_div_eq_div_mul, show (100 * 100 : Nat) = 10000 from by decide]

private theorem div_div_100_10000 (m : Nat) : m / 10000 / 100 = m / 1000000 := by
  rw [Nat.div_div_eq_div_mul, show (10000 * 100 : Nat) = 1000000 from by decide]

private theorem div_div_10000 (m : Nat) : m / 10000 / 10000 = m / 100000000 := by
  rw [Nat.div_div_eq_div_mul, show (10000 * 10000 : Nat) = 100000000 from by decide]

/-- The row of the two-digit table at an index below ten: a leading `'0'` and
the digit. -/
private theorem pairBytes_of_lt_ten {i : Nat} (h : i < 10) :
    pairBytes i = [0x30, 0x30 + UInt8.ofNat i] := by
  unfold pairBytes
  have h0 : 0x30 + UInt8.ofNat 0 = 0x30 := by decide
  simp only [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, h0]

/-- The last two digits of a spelling of at least three digits. -/
theorem decSpelling_pair_tail (m : Nat) (h : 100 ≤ m) :
    decSpelling m = decSpelling (m / 100) ++ pairBytes (m % 100) := by
  have hge : ¬ m < 10 := by omega
  rw [decSpelling_ge m hge]
  have hge10 : ¬ m / 10 < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
    omega
  rw [decSpelling_ge (m / 10) hge10]
  have hdiv : (m / 10) / 10 = m / 100 := by
    rw [Nat.div_div_eq_div_mul, show (10 * 10 : Nat) = 100 from by decide]
  have ha : (m / 10) % 10 = (m % 100) / 10 := by
    rw [show (100 : Nat) = 10 * 10 from by decide]
    exact (Nat.mod_mul_right_div_self m 10 10).symm
  have hb : m % 10 = (m % 100) % 10 := by
    rw [show (100 : Nat) = 10 * 10 from by decide]
    exact (Nat.mod_mul_right_mod m 10 10).symm
  simp only [hdiv, ha, hb, pairBytes, List.append_assoc, List.singleton_append]

theorem decSpelling_two {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) :
    decSpelling n = pairBytes n := (pairBytes_eq_decSpelling h1 h2).symm

theorem decSpelling_three {n : Nat} (h1 : 100 ≤ n) (h2 : n < 1000) :
    decSpelling n = [0x30 + UInt8.ofNat (n / 100)] ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hdiv : n / 100 < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100)]
    omega
  rw [decSpelling_lt (n / 100) hdiv]

theorem decSpelling_four {n : Nat} (h1 : 1000 ≤ n) (h2 : n < 10000) :
    decSpelling n = pairBytes (n / 100) ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hge : 10 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]
    omega
  have hlt : n / 100 < 100 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100)]
    omega
  rw [pairBytes_eq_decSpelling hge hlt]

theorem decSpelling_five {n : Nat} (h1 : 10000 ≤ n) (h2 : n < 100000) :
    decSpelling n =
      [0x30 + UInt8.ofNat (n / 10000)] ++ pairBytes (n / 100 % 100) ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hge100 : 100 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]; omega
  rw [decSpelling_pair_tail (n / 100) hge100]
  have hlt : n / 10000 < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]; omega
  simp only [div_div_100, pairBytes, decSpelling_lt (n / 10000) hlt]

theorem decSpelling_six {n : Nat} (h1 : 100000 ≤ n) (h2 : n < 1000000) :
    decSpelling n =
      pairBytes (n / 10000) ++ pairBytes (n / 100 % 100) ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hge100 : 100 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]; omega
  rw [decSpelling_pair_tail (n / 100) hge100]
  have hge : 10 ≤ n / 10000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]; omega
  have hlt : n / 10000 < 100 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]; omega
  simp only [div_div_100, (pairBytes_eq_decSpelling hge hlt).symm]

theorem decSpelling_seven {n : Nat} (h1 : 1000000 ≤ n) (h2 : n < 10000000) :
    decSpelling n =
      [0x30 + UInt8.ofNat (n / 1000000)] ++ pairBytes (n / 10000 % 100)
        ++ pairBytes (n / 100 % 100) ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hge100 : 100 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]; omega
  rw [decSpelling_pair_tail (n / 100) hge100]
  rw [div_div_100 n]
  have hge10000 : 100 ≤ n / 10000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]; omega
  rw [decSpelling_pair_tail (n / 10000) hge10000]
  have hlt : n / 1000000 < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000)]; omega
  simp only [div_div_100_10000, pairBytes, decSpelling_lt (n / 1000000) hlt]

theorem decSpelling_eight {n : Nat} (h1 : 10000000 ≤ n) (h2 : n < 100000000) :
    decSpelling n =
      pairBytes (n / 1000000) ++ pairBytes (n / 10000 % 100)
        ++ pairBytes (n / 100 % 100) ++ pairBytes (n % 100) := by
  rw [decSpelling_pair_tail n (by omega : 100 ≤ n)]
  have hge100 : 100 ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]; omega
  rw [decSpelling_pair_tail (n / 100) hge100]
  rw [div_div_100 n]
  have hge10000 : 100 ≤ n / 10000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]; omega
  rw [decSpelling_pair_tail (n / 10000) hge10000]
  have hge : 10 ≤ n / 1000000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000000)]; omega
  have hlt : n / 1000000 < 100 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000)]; omega
  simp only [div_div_100_10000, (pairBytes_eq_decSpelling hge hlt).symm]

/-! ## `write4` -/

/-- The source-level run of `write4`: one to four digits of `n < 10000` with no
leading zero, returning the byte count. -/
def write4M (m : Mem) (p : Ptr) (off n : Nat) : Option (Nat × Mem) :=
  if n < 100 then
    if n < 10 then
      (storeBytesFrom m p off [0x30 + UInt8.ofNat n]).map (fun m' => (1, m'))
    else (storeBytesFrom m p off (pairBytes n)).map (fun m' => (2, m'))
  else if n < 1000 then
    match storeBytesFrom m p off [0x30 + UInt8.ofNat (n / 100)] with
    | none => none
    | some m1 =>
      (storeBytesFrom m1 p (off + 1) (pairBytes (n % 100))).map (fun m' => (3, m'))
  else
    match storeBytesFrom m p off (pairBytes (n / 100)) with
    | none => none
    | some m1 =>
      (storeBytesFrom m1 p (off + 2) (pairBytes (n % 100))).map (fun m' => (4, m'))

theorem write4_spec {m m' : Mem} {p : Ptr} {off n : Nat}
    (hpw : p.width = 1) (hn : n < 10000)
    (hw : ∀ k, k < 4 → p.Writable m (off + k))
    (h : write4M m p off n = some ((decSpelling n).length, m')) :
    ObservedFrom m' p off (decSpelling n).length (decSpelling n) := by
  unfold write4M at h
  by_cases h100 : n < 100
  · rw [ite_eq_left h100] at h
    by_cases h10 : n < 10
    · rw [ite_eq_left h10] at h
      cases hst : storeBytesFrom m p off [0x30 + UInt8.ofNat n] with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hlen, rfl⟩ := h
        have hdec : decSpelling n = [0x30 + UInt8.ofNat n] := decSpelling_lt n h10
        have hnew : ObservedFrom m1 p off 1 [0x30 + UInt8.ofNat n] :=
          observedFrom_single _ hpw (hw 0 (by omega)) hst
        have hlen1 : (decSpelling n).length = 1 := by rw [hdec]; rfl
        rw [hlen1, hdec]
        exact hnew
    · rw [ite_eq_right h10] at h
      cases hst : storeBytesFrom m p off (pairBytes n) with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hlen, rfl⟩ := h
        have hdec : decSpelling n = pairBytes n := decSpelling_two (by omega) h100
        have hlen2 : (decSpelling n).length = 2 := by rw [hdec]; rfl
        rw [hlen2, hdec]
        exact observedFrom_pair hpw (fun k hk => hw k (by omega)) hst
  · rw [ite_eq_right h100] at h
    by_cases h1000 : n < 1000
    · rw [ite_eq_left h1000] at h
      cases hst : storeBytesFrom m p off [0x30 + UInt8.ofNat (n / 100)] with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        cases hst2 : storeBytesFrom m1 p (off + 1) (pairBytes (n % 100)) with
        | none => rw [hst2] at h; cases h
        | some m2 =>
          rw [hst2] at h
          try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hlen, rfl⟩ := h
          have hdec : decSpelling n =
              [0x30 + UInt8.ofNat (n / 100)] ++ pairBytes (n % 100) :=
            decSpelling_three (by omega) h1000
          have hlen3 : (decSpelling n).length = 3 := hlen.symm
          rw [hlen3, hdec]
          have hobs1 : ObservedFrom m2 p off 1 [0x30 + UInt8.ofNat (n / 100)] := by
            have h0 := observedFrom_single _ hpw (hw 0 (by omega)) hst
            exact observedFrom_append_store hpw hst2 (by omega) h0
          have hw1 : ∀ k, k < 4 → p.Writable m1 (off + k) :=
            writable_window_of_storeBytesFrom hst hw
          have hobs2 : ObservedFrom m2 p (off + 1) 2 (pairBytes (n % 100)) :=
            observedFrom_pair hpw (fun k hk => by
              simpa only [Nat.add_assoc] using hw1 (1 + k) (by omega)) hst2
          exact observedFrom_concat_len hobs1 hobs2 rfl rfl
    · rw [ite_eq_right h1000] at h
      cases hst : storeBytesFrom m p off (pairBytes (n / 100)) with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        cases hst2 : storeBytesFrom m1 p (off + 2) (pairBytes (n % 100)) with
        | none => rw [hst2] at h; cases h
        | some m2 =>
          rw [hst2] at h
          try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hlen, rfl⟩ := h
          have hdec : decSpelling n = pairBytes (n / 100) ++ pairBytes (n % 100) :=
            decSpelling_four (by omega) hn
          have hlen4 : (decSpelling n).length = 4 := hlen.symm
          rw [hlen4, hdec]
          have hobs1 : ObservedFrom m2 p off 2 (pairBytes (n / 100)) := by
            have h0 := observedFrom_pair hpw (fun k hk => hw k (by omega)) hst
            exact observedFrom_append_store hpw hst2 (by omega) h0
          have hw1 : ∀ k, k < 4 → p.Writable m1 (off + k) :=
            writable_window_of_storeBytesFrom hst hw
          have hobs2 : ObservedFrom m2 p (off + 2) 2 (pairBytes (n % 100)) :=
            observedFrom_pair hpw (fun k hk => by
              simpa only [Nat.add_assoc] using hw1 (2 + k) (by omega)) hst2
          exact observedFrom_concat_len hobs1 hobs2 rfl rfl

/-- A successful `write4M` preserves writability and every observation below
the write head. -/
private theorem write4M_stable {m m' : Mem} {p : Ptr} {off n r : Nat}
    (hpw : p.width = 1) (h : write4M m p off n = some (r, m')) :
    (∀ {q : Ptr} {j : Nat}, q.Writable m j → q.Writable m' j) ∧
    (∀ {offPre : Nat} {pre : List UInt8}, offPre + pre.length ≤ off →
      ObservedFrom m p offPre pre.length pre → ObservedFrom m' p offPre pre.length pre) := by
  unfold write4M at h
  by_cases h100 : n < 100
  · rw [ite_eq_left h100] at h
    by_cases h10 : n < 10
    · rw [ite_eq_left h10] at h
      cases hst : storeBytesFrom m p off [0x30 + UInt8.ofNat n] with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hm⟩ := h
        subst hm
        exact ⟨fun hq => writable_of_storeBytesFrom hst hq,
          fun hle hpre => observedFrom_append_store hpw hst hle hpre⟩
    · rw [ite_eq_right h10] at h
      cases hst : storeBytesFrom m p off (pairBytes n) with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hm⟩ := h
        subst hm
        exact ⟨fun hq => writable_of_storeBytesFrom hst hq,
          fun hle hpre => observedFrom_append_store hpw hst hle hpre⟩
  · rw [ite_eq_right h100] at h
    by_cases h1000 : n < 1000
    · rw [ite_eq_left h1000] at h
      cases hst : storeBytesFrom m p off [0x30 + UInt8.ofNat (n / 100)] with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        cases hst2 : storeBytesFrom m1 p (off + 1) (pairBytes (n % 100)) with
        | none => rw [hst2] at h; cases h
        | some m2 =>
          rw [hst2] at h
          try dsimp only at h
          try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, hm⟩ := h
          subst hm
          exact ⟨fun hq => writable_of_storeBytesFrom hst2 (writable_of_storeBytesFrom hst hq),
            fun hle hpre => observedFrom_append_store hpw hst2 (by omega)
              (observedFrom_append_store hpw hst hle hpre)⟩
    · rw [ite_eq_right h1000] at h
      cases hst : storeBytesFrom m p off (pairBytes (n / 100)) with
      | none => rw [hst] at h; cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        cases hst2 : storeBytesFrom m1 p (off + 2) (pairBytes (n % 100)) with
        | none => rw [hst2] at h; cases h
        | some m2 =>
          rw [hst2] at h
          try dsimp only at h
          try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, hm⟩ := h
          subst hm
          exact ⟨fun hq => writable_of_storeBytesFrom hst2 (writable_of_storeBytesFrom hst hq),
            fun hle hpre => observedFrom_append_store hpw hst2 (by omega)
              (observedFrom_append_store hpw hst hle hpre)⟩

theorem write4M_writable {m m' : Mem} {p : Ptr} {off n r : Nat}
    (hpw : p.width = 1) (h : write4M m p off n = some (r, m')) {q : Ptr} {j : Nat}
    (hq : q.Writable m j) : q.Writable m' j :=
  (write4M_stable hpw h).1 hq

theorem write4M_frame {m m' : Mem} {p : Ptr} {off n r : Nat}
    (hpw : p.width = 1) (h : write4M m p off n = some (r, m'))
    {offPre : Nat} {pre : List UInt8} (hle : offPre + pre.length ≤ off)
    (hpre : ObservedFrom m p offPre pre.length pre) :
    ObservedFrom m' p offPre pre.length pre :=
  (write4M_stable hpw h).2 hle hpre

/-! ## `pad4` and `write4Pad` -/

/-- The zero-padded four-digit group. -/
def pad4 (n : Nat) : List UInt8 :=
  List.replicate (4 - (decSpelling n).length) 0x30 ++ decSpelling n

def write4PadM (m : Mem) (p : Ptr) (off n : Nat) : Option Mem :=
  match storeBytesFrom m p off (pairBytes (n / 100)) with
  | none => none
  | some m1 => storeBytesFrom m1 p (off + 2) (pairBytes (n % 100))

theorem pad4_eq_pair_pair {n : Nat} (hn : n < 10000) :
    pad4 n = pairBytes (n / 100) ++ pairBytes (n % 100) := by
  by_cases h10 : n < 10
  · have hdec : decSpelling n = [0x30 + UInt8.ofNat n] := decSpelling_lt n h10
    have hlen : (decSpelling n).length = 1 := by rw [hdec]; rfl
    have hdiv0 : n / 100 = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : n % 100 = n := Nat.mod_eq_of_lt (by omega)
    have hp0 : pairBytes (n / 100) = [0x30, 0x30] := by
      rw [hdiv0]
      have h0 : pairBytes 0 = [0x30, 0x30] := by decide
      exact h0
    have hpn : pairBytes (n % 100) = [0x30, 0x30 + UInt8.ofNat n] := by
      rw [hmod]
      exact pairBytes_of_lt_ten h10
    rw [pad4, hlen, hdec, hp0, hpn]
    rfl
  · by_cases h100 : n < 100
    · have hdec : decSpelling n = pairBytes n := decSpelling_two (by omega) h100
      have hlen : (decSpelling n).length = 2 := by rw [hdec]; rfl
      have hdiv0 : n / 100 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : n % 100 = n := Nat.mod_eq_of_lt (by omega)
      have hp0 : pairBytes (n / 100) = [0x30, 0x30] := by
        rw [hdiv0]
        have h0 : pairBytes 0 = [0x30, 0x30] := by decide
        exact h0
      rw [pad4, hlen, hdec, hp0, hmod]
      unfold pairBytes
      rfl
    · by_cases h1000 : n < 1000
      · have hdec : decSpelling n =
            [0x30 + UInt8.ofNat (n / 100)] ++ pairBytes (n % 100) :=
          decSpelling_three (by omega) h1000
        have hlen : (decSpelling n).length = 3 := by rw [hdec]; rfl
        have hp : pairBytes (n / 100) = [0x30, 0x30 + UInt8.ofNat (n / 100)] := by
          exact pairBytes_of_lt_ten (by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100)]; omega)
        rw [pad4, hlen, hdec, hp]
        rfl
      · have hdec : decSpelling n = pairBytes (n / 100) ++ pairBytes (n % 100) :=
          decSpelling_four (by omega) hn
        have hlen : (decSpelling n).length = 4 := by rw [hdec]; rfl
        rw [pad4, hlen, hdec]
        simp only [Nat.sub_self, List.replicate_zero, List.nil_append]

theorem pad4_length {n : Nat} (hn : n < 10000) : (pad4 n).length = 4 := by
  rw [pad4_eq_pair_pair hn]
  rfl

theorem write4Pad_spec {m m' : Mem} {p : Ptr} {off n : Nat}
    (hpw : p.width = 1) (hn : n < 10000)
    (hw : ∀ k, k < 4 → p.Writable m (off + k))
    (h : write4PadM m p off n = some m') :
    ObservedFrom m' p off 4 (pad4 n) := by
  unfold write4PadM at h
  cases hst : storeBytesFrom m p off (pairBytes (n / 100)) with
  | none => rw [hst] at h; cases h
  | some m1 =>
    rw [hst] at h
    try dsimp only at h
    cases hst2 : storeBytesFrom m1 p (off + 2) (pairBytes (n % 100)) with
    | none => rw [hst2] at h; cases h
    | some m2 =>
      rw [hst2] at h
      have hsub : m2 = m' := Option.some.inj h
      rw [← hsub]
      have hobs1 : ObservedFrom m2 p off 2 (pairBytes (n / 100)) := by
        have h0 := observedFrom_pair hpw (fun k hk => hw k (by omega)) hst
        exact observedFrom_append_store hpw hst2 (by omega : off + 2 ≤ off + 2) h0
      have hw1 : ∀ k, k < 4 → p.Writable m1 (off + k) :=
        writable_window_of_storeBytesFrom hst hw
      have hobs2 : ObservedFrom m2 p (off + 2) 2 (pairBytes (n % 100)) :=
        observedFrom_pair hpw (fun k hk => by
          simpa only [Nat.add_assoc] using hw1 (2 + k) (by omega)) hst2
      have hjoin := observedFrom_concat_len hobs1 hobs2 rfl rfl
      rw [pad4_eq_pair_pair hn]
      exact hjoin

/-- A successful `write4PadM` preserves writability and every observation below
the write head. -/
private theorem write4PadM_stable {m m' : Mem} {p : Ptr} {off n : Nat}
    (hpw : p.width = 1) (h : write4PadM m p off n = some m') :
    (∀ {q : Ptr} {j : Nat}, q.Writable m j → q.Writable m' j) ∧
    (∀ {offPre : Nat} {pre : List UInt8}, offPre + pre.length ≤ off →
      ObservedFrom m p offPre pre.length pre → ObservedFrom m' p offPre pre.length pre) := by
  unfold write4PadM at h
  cases hst : storeBytesFrom m p off (pairBytes (n / 100)) with
  | none => rw [hst] at h; cases h
  | some m1 =>
    rw [hst] at h
    try dsimp only at h
    cases hst2 : storeBytesFrom m1 p (off + 2) (pairBytes (n % 100)) with
    | none => rw [hst2] at h; cases h
    | some m2 =>
      rw [hst2] at h
      have hm : m2 = m' := Option.some.inj h
      subst hm
      exact ⟨fun hq => writable_of_storeBytesFrom hst2 (writable_of_storeBytesFrom hst hq),
        fun hle hpre => observedFrom_append_store hpw hst2 (by omega)
          (observedFrom_append_store hpw hst hle hpre)⟩

theorem write4PadM_writable {m m' : Mem} {p : Ptr} {off n : Nat}
    (hpw : p.width = 1) (h : write4PadM m p off n = some m') {q : Ptr} {j : Nat}
    (hq : q.Writable m j) : q.Writable m' j :=
  (write4PadM_stable hpw h).1 hq

theorem write4PadM_frame {m m' : Mem} {p : Ptr} {off n : Nat}
    (hpw : p.width = 1) (h : write4PadM m p off n = some m')
    {offPre : Nat} {pre : List UInt8} (hle : offPre + pre.length ≤ off)
    (hpre : ObservedFrom m p offPre pre.length pre) :
    ObservedFrom m' p offPre pre.length pre :=
  (write4PadM_stable hpw h).2 hle hpre

/-! ## `writeDigits32` -/

/-- The magnitude branches of `writeDigits32` once the sign is written;
`signLen` is the sign's byte length, `off1` the post-sign offset and `m0` the
memory after the sign store. -/
private def writeDigits32Body (m0 : Mem) (p : Ptr) (off1 signLen : Nat)
    (magnitude : Nat) : Option (Nat × Mem) :=
  if magnitude < 10000 then
    (write4M m0 p off1 magnitude).map (fun r => (signLen + r.1, r.2))
  else if magnitude < 100000000 then
    match write4M m0 p off1 (magnitude / 10000) with
    | none => none
    | some (l1, m1) =>
      (write4PadM m1 p (off1 + l1) (magnitude % 10000)).map
        (fun m2 => (signLen + l1 + 4, m2))
  else
    match (if magnitude / 100000000 ≥ 10 then
             (writePairM m0 p off1 (magnitude / 100000000)).map (fun m1 => (2, m1))
           else
             (storeBytesFrom m0 p off1
               [0x30 + UInt8.ofNat (magnitude / 100000000)]).map
               (fun m1 => (1, m1))) with
    | none => none
    | some (l1, m1) =>
      match write4PadM m1 p (off1 + l1) (magnitude % 100000000 / 10000) with
      | none => none
      | some m2 =>
        (write4PadM m2 p (off1 + l1 + 4) (magnitude % 10000)).map
          (fun m3 => (signLen + l1 + 8, m3))

/-- The source-level run of `writeDigits32`: the sign byte when `negative`,
then `write4` below ten thousand, two four-digit groups below a hundred
million, and three groups above, returning the byte count. -/
def writeDigits32M (m : Mem) (p : Ptr) (off : Nat) (negative : Bool)
    (magnitude : Nat) : Option (Nat × Mem) :=
  match (if negative then storeBytesFrom m p off [0x2D] else some m) with
  | none => none
  | some m0 =>
    let off1 := if negative then off + 1 else off
    let signLen := if negative then 1 else 0
    if magnitude < 10000 then
      (write4M m0 p off1 magnitude).map (fun r => (signLen + r.1, r.2))
    else if magnitude < 100000000 then
      match write4M m0 p off1 (magnitude / 10000) with
      | none => none
      | some (l1, m1) =>
        (write4PadM m1 p (off1 + l1) (magnitude % 10000)).map
          (fun m2 => (signLen + l1 + 4, m2))
    else
      match (if magnitude / 100000000 ≥ 10 then
               (writePairM m0 p off1 (magnitude / 100000000)).map (fun m1 => (2, m1))
             else
               (storeBytesFrom m0 p off1
                 [0x30 + UInt8.ofNat (magnitude / 100000000)]).map
                 (fun m1 => (1, m1))) with
      | none => none
      | some (l1, m1) =>
        match write4PadM m1 p (off1 + l1) (magnitude % 100000000 / 10000) with
        | none => none
        | some m2 =>
          (write4PadM m2 p (off1 + l1 + 4) (magnitude % 10000)).map
            (fun m3 => (signLen + l1 + 8, m3))

private theorem writeDigits32M_eq_body (m : Mem) (p : Ptr) (off : Nat)
    (negative : Bool) (magnitude : Nat) :
    writeDigits32M m p off negative magnitude =
      match (if negative then storeBytesFrom m p off [0x2D] else some m) with
      | none => none
      | some m0 =>
        writeDigits32Body m0 p (if negative then off + 1 else off)
          (if negative then 1 else 0) magnitude := rfl

/-- Splitting at `10^4`: the spelling is the quotient's digits, then one
zero-padded four-digit group. -/
theorem decSpelling_split_1e4 {m : Nat} (h : 10000 ≤ m) :
    decSpelling m = decSpelling (m / 10000) ++ pad4 (m % 10000) := by
  rw [decSpelling_pair_tail m (by omega : 100 ≤ m)]
  have hge : 100 ≤ m / 100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]; omega
  rw [decSpelling_pair_tail (m / 100) hge]
  have hd : m / 100 / 100 = m / 10000 := div_div_100 m
  have h1 : (m / 100) % 100 = (m % 10000) / 100 := by
    rw [show (10000 : Nat) = 100 * 100 from by decide]
    exact (Nat.mod_mul_right_div_self m 100 100).symm
  have h2 : m % 100 = (m % 10000) % 100 := by
    rw [show (10000 : Nat) = 100 * 100 from by decide]
    exact (Nat.mod_mul_right_mod m 100 100).symm
  rw [pad4_eq_pair_pair (Nat.mod_lt m (by decide : 0 < 10000)), h1, h2, hd,
    List.append_assoc]

/-- Splitting at `10^8`: the spelling is the high group's digits, then two
zero-padded four-digit groups. -/
theorem decSpelling_split_1e8 {m : Nat} (h : 100000000 ≤ m) :
    decSpelling m =
      decSpelling (m / 100000000)
        ++ pad4 (m % 100000000 / 10000) ++ pad4 (m % 10000) := by
  rw [decSpelling_split_1e4 (by omega : 10000 ≤ m)]
  have hge : 10000 ≤ m / 10000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000)]; omega
  rw [decSpelling_split_1e4 hge]
  have hd : m / 10000 / 10000 = m / 100000000 := div_div_10000 m
  have hm : (m / 10000) % 10000 = m % 100000000 / 10000 := by
    rw [show (100000000 : Nat) = 10000 * 10000 from by decide]
    exact (Nat.mod_mul_right_div_self m 10000 10000).symm
  simp only [hd, hm]

private theorem writeDigits32Body_spec {m0 m' : Mem} {p : Ptr} {off1 signLen : Nat}
    {magnitude : Nat} {offPre : Nat} {pre : List UInt8}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 32)
    (hw : ∀ k, k < 11 → p.Writable m0 (off1 + k))
    (hlenpre : offPre + pre.length = off1)
    (hpre : ObservedFrom m0 p offPre pre.length pre)
    (h : writeDigits32Body m0 p off1 signLen magnitude =
      some (signLen + (decSpelling magnitude).length, m')) :
    ObservedFrom m' p offPre (pre.length + (decSpelling magnitude).length)
      (pre ++ decSpelling magnitude) := by
  have hconc : ∀ {ma : Mem} {oa la ob lb : Nat} {bsa bsb : List UInt8},
      oa + bsa.length = ob → la = bsa.length → lb = bsb.length →
      ObservedFrom ma p oa la bsa → ObservedFrom ma p ob lb bsb →
      ObservedFrom ma p oa (la + lb) (bsa ++ bsb) := by
    intro ma oa la ob lb bsa bsb hab hla hlb ha hb
    subst hla
    subst hlb
    have hb' : ObservedFrom ma p (oa + bsa.length) bsb.length bsb := by
      rw [hab]; exact hb
    have hc := observedFrom_concat ha hb'
    simpa using hc
  unfold writeDigits32Body at h
  by_cases h1 : magnitude < 10000
  · rw [ite_eq_left h1] at h
    cases hw4 : write4M m0 p off1 magnitude with
    | none => rw [hw4] at h; cases h
    | some r =>
      obtain ⟨l1, m1⟩ := r
      rw [hw4] at h
      try dsimp only at h
      try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hlen, hm⟩ := h
      subst hm
      have hl1 : l1 = (decSpelling magnitude).length := by omega
      rw [hl1] at hw4
      have hobs : ObservedFrom m1 p off1 (decSpelling magnitude).length (decSpelling magnitude) :=
        write4_spec hpw h1 (fun k hk => hw k (by omega)) hw4
      have hpre' : ObservedFrom m1 p offPre pre.length pre :=
        write4M_frame hpw hw4 (by rw [hlenpre]; omega) hpre
      exact hconc (by rw [hlenpre]) rfl rfl hpre' hobs
  · rw [ite_eq_right h1] at h
    by_cases h2 : magnitude < 100000000
    · rw [ite_eq_left h2] at h
      cases hw4 : write4M m0 p off1 (magnitude / 10000) with
      | none => rw [hw4] at h; cases h
      | some r =>
        obtain ⟨l1, m1⟩ := r
        rw [hw4] at h
        try dsimp only at h
        cases hp4 : write4PadM m1 p (off1 + l1) (magnitude % 10000) with
        | none => rw [hp4] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
        | some m2 =>
          rw [hp4] at h
          try dsimp only at h
          try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hlen, hm⟩ := h
          subst hm
          have hd1 : magnitude / 10000 < 10000 := by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]; omega
          have hmod10000 : magnitude % 10000 < 10000 :=
            Nat.mod_lt magnitude (by decide : 0 < 10000)
          have hdec : decSpelling magnitude =
              decSpelling (magnitude / 10000) ++ pad4 (magnitude % 10000) :=
            decSpelling_split_1e4 (by omega : 10000 ≤ magnitude)
          have hL1 : (decSpelling magnitude).length =
              (decSpelling (magnitude / 10000)).length + 4 := by
            rw [hdec, List.length_append, pad4_length hmod10000]
          have hl1 : l1 = (decSpelling (magnitude / 10000)).length := by omega
          have hl1le : l1 ≤ 4 := by
            rw [hl1]
            exact (decSpelling_length_le_iff (by omega) (by decide : 0 < 4)).mpr hd1
          rw [hl1] at hw4
          have hobs1 : ObservedFrom m1 p off1 (decSpelling (magnitude / 10000)).length
              (decSpelling (magnitude / 10000)) :=
            write4_spec hpw hd1 (fun k hk => hw k (by omega)) hw4
          have hw1 : ∀ k, k < 11 → p.Writable m1 (off1 + k) :=
            fun k hk => write4M_writable hpw hw4 (hw k hk)
          have hpad : ObservedFrom m2 p (off1 + (decSpelling (magnitude / 10000)).length) 4
              (pad4 (magnitude % 10000)) := by
            have hsub := write4Pad_spec (m := m1) (m' := m2) (p := p)
              (off := off1 + l1) (n := magnitude % 10000) hpw hmod10000
              (fun k hk => by
                simpa only [Nat.add_assoc] using hw1 (l1 + k) (by omega)) hp4
            rwa [hl1] at hsub
          have hobs1' : ObservedFrom m2 p off1 (decSpelling (magnitude / 10000)).length
              (decSpelling (magnitude / 10000)) :=
            write4PadM_frame hpw hp4 (by rw [hl1]; exact Nat.le_refl _) hobs1
          have hpad' : ObservedFrom m2 p (off1 + (decSpelling (magnitude / 10000)).length)
              (pad4 (magnitude % 10000)).length (pad4 (magnitude % 10000)) := by
            rw [pad4_length hmod10000]
            exact hpad
          have hjoin : ObservedFrom m2 p off1
              (decSpelling (magnitude / 10000) ++ pad4 (magnitude % 10000)).length
              (decSpelling (magnitude / 10000) ++ pad4 (magnitude % 10000)) :=
            observedFrom_concat_len hobs1' hpad' rfl rfl
          have hbody : ObservedFrom m2 p off1 (decSpelling magnitude).length
              (decSpelling magnitude) := by
            rw [hdec]; exact hjoin
          have hpre' : ObservedFrom m2 p offPre pre.length pre :=
            write4PadM_frame hpw hp4 (by rw [hlenpre]; omega)
              (write4M_frame hpw hw4 (by rw [hlenpre]; omega) hpre)
          exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
    · rw [ite_eq_right h2] at h
      have hge8 : 100000000 ≤ magnitude := by omega
      have hmod10000 : magnitude % 10000 < 10000 :=
        Nat.mod_lt magnitude (by decide : 0 < 10000)
      have hlow : magnitude % 100000000 / 10000 < 10000 := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]
        have hlt := Nat.mod_lt magnitude (by decide : 0 < 100000000)
        omega
      have hdec : decSpelling magnitude =
          decSpelling (magnitude / 100000000)
            ++ pad4 (magnitude % 100000000 / 10000) ++ pad4 (magnitude % 10000) :=
        decSpelling_split_1e8 hge8
      by_cases hhigh : magnitude / 100000000 ≥ 10
      · rw [ite_eq_left hhigh] at h
        cases hpair : writePairM m0 p off1 (magnitude / 100000000) with
        | none =>
          rw [hpair] at h
          try dsimp only at h
          cases h
        | some m1 =>
          rw [hpair] at h
          try dsimp only at h
          try simp only [Option.map_some] at h
          cases hp4 : write4PadM m1 p (off1 + 2) (magnitude % 100000000 / 10000) with
          | none => rw [hp4] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m2 =>
            rw [hp4] at h
            try dsimp only at h
            cases hp4b : write4PadM m2 p (off1 + 2 + 4) (magnitude % 10000) with
            | none => rw [hp4b] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
            | some m3 =>
              rw [hp4b] at h
              try dsimp only at h
              try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hlen, hm⟩ := h
              subst hm
              have hhigh_lt : magnitude / 100000000 < 100 := by
                rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100000000)]; omega
              have hhigh_ge : 10 ≤ magnitude / 100000000 := by omega
              have hdecl : decSpelling (magnitude / 100000000) =
                  pairBytes (magnitude / 100000000) :=
                decSpelling_two hhigh_ge hhigh_lt
              have hpair_spec : ObservedFrom m1 p off1 2
                  (pairBytes (magnitude / 100000000)) :=
                writePair_spec hpw hhigh_ge hhigh_lt (fun k hk => hw k (by omega)) hpair
              have hpre' : ObservedFrom m3 p offPre pre.length pre :=
                write4PadM_frame hpw hp4b (by rw [hlenpre]; omega)
                  (write4PadM_frame hpw hp4 (by rw [hlenpre]; omega)
                    (writePairM_frame hpw hpair (by rw [hlenpre]; omega) hpre))
              have hpn : ObservedFrom m3 p off1 2 (pairBytes (magnitude / 100000000)) :=
                write4PadM_frame hpw hp4b
                  (offPre := off1) (pre := pairBytes (magnitude / 100000000))
                  (by rw [pairBytes_length]; omega)
                  (write4PadM_frame hpw hp4
                    (offPre := off1) (pre := pairBytes (magnitude / 100000000))
                    (by rw [pairBytes_length]; omega) hpair_spec)
              have hw1 : ∀ k, k < 11 → p.Writable m1 (off1 + k) :=
                fun k hk => writePairM_writable hpw hpair (hw k hk)
              have hpad1 : ObservedFrom m2 p (off1 + 2) 4
                  (pad4 (magnitude % 100000000 / 10000)) :=
                write4Pad_spec (m := m1) (m' := m2) (p := p) (off := off1 + 2)
                  (n := magnitude % 100000000 / 10000) hpw hlow
                  (fun k hk => by
                    simpa only [Nat.add_assoc] using hw1 (2 + k) (by omega)) hp4
              have hw2 : ∀ k, k < 11 → p.Writable m2 (off1 + k) :=
                fun k hk => write4PadM_writable hpw hp4 (hw1 k hk)
              have hpad2 : ObservedFrom m3 p (off1 + 2 + 4) 4
                  (pad4 (magnitude % 10000)) :=
                write4Pad_spec (m := m2) (m' := m3) (p := p) (off := off1 + 2 + 4)
                  (n := magnitude % 10000) hpw hmod10000
                  (fun k hk => by
                    simpa only [Nat.add_assoc] using hw2 (2 + 4 + k) (by omega)) hp4b
              have hpad1' : ObservedFrom m3 p (off1 + 2) 4
                  (pad4 (magnitude % 100000000 / 10000)) := by
                have hpad1l : ObservedFrom m2 p (off1 + 2)
                    (pad4 (magnitude % 100000000 / 10000)).length
                    (pad4 (magnitude % 100000000 / 10000)) := by
                  rw [pad4_length hlow]; exact hpad1
                have hstep := write4PadM_frame hpw hp4b (offPre := off1 + 2)
                  (pre := pad4 (magnitude % 100000000 / 10000))
                  (by rw [pad4_length hlow]; omega) hpad1l
                rwa [pad4_length hlow] at hstep
              have hA : ObservedFrom m3 p off1 (2 + 4)
                  (pairBytes (magnitude / 100000000)
                    ++ pad4 (magnitude % 100000000 / 10000)) :=
                hconc (by rw [pairBytes_length]) rfl (pad4_length hlow).symm hpn hpad1'
              have hB : ObservedFrom m3 p off1 ((2 + 4) + 4)
                  (pairBytes (magnitude / 100000000)
                    ++ pad4 (magnitude % 100000000 / 10000) ++ pad4 (magnitude % 10000)) :=
                hconc (by rw [List.length_append, pairBytes_length, pad4_length hlow])
                  (by rw [List.length_append, pairBytes_length, pad4_length hlow])
                  (pad4_length hmod10000).symm hA hpad2
              have hlen10 : (pairBytes (magnitude / 100000000)
                    ++ pad4 (magnitude % 100000000 / 10000)
                    ++ pad4 (magnitude % 10000)).length = 10 := by
                rw [List.length_append, List.length_append, pairBytes_length, pad4_length hlow,
                  pad4_length hmod10000]
              have hbody : ObservedFrom m3 p off1 (decSpelling magnitude).length
                  (decSpelling magnitude) := by
                rw [hdec, hdecl, hlen10]
                exact hB
              exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
      · rw [ite_eq_right hhigh] at h
        have hhigh_lt : magnitude / 100000000 < 10 := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100000000)]; omega
        cases hst : storeBytesFrom m0 p off1
            [0x30 + UInt8.ofNat (magnitude / 100000000)] with
        | none =>
          rw [hst] at h
          try dsimp only at h
          cases h
        | some m1 =>
          rw [hst] at h
          try dsimp only at h
          try simp only [Option.map_some] at h
          cases hp4 : write4PadM m1 p (off1 + 1) (magnitude % 100000000 / 10000) with
          | none => rw [hp4] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m2 =>
            rw [hp4] at h
            try dsimp only at h
            cases hp4b : write4PadM m2 p (off1 + 1 + 4) (magnitude % 10000) with
            | none => rw [hp4b] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
            | some m3 =>
              rw [hp4b] at h
              try dsimp only at h
              try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hlen, hm⟩ := h
              subst hm
              have hdecl : decSpelling (magnitude / 100000000) =
                  [0x30 + UInt8.ofNat (magnitude / 100000000)] :=
                decSpelling_lt (magnitude / 100000000) hhigh_lt
              have hpre' : ObservedFrom m3 p offPre pre.length pre :=
                write4PadM_frame hpw hp4b (by rw [hlenpre]; omega)
                  (write4PadM_frame hpw hp4 (by rw [hlenpre]; omega)
                    (observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre))
              have hd0 : ObservedFrom m1 p off1 1
                  [0x30 + UInt8.ofNat (magnitude / 100000000)] :=
                observedFrom_single _ hpw (hw 0 (by omega)) hst
              have hd0' : ObservedFrom m3 p off1 1
                  [0x30 + UInt8.ofNat (magnitude / 100000000)] :=
                write4PadM_frame hpw hp4b
                  (offPre := off1) (pre := [0x30 + UInt8.ofNat (magnitude / 100000000)])
                  (by rw [singleton_length]; omega)
                  (write4PadM_frame hpw hp4
                    (offPre := off1) (pre := [0x30 + UInt8.ofNat (magnitude / 100000000)])
                    (by rw [singleton_length]; omega) hd0)
              have hw1 : ∀ k, k < 11 → p.Writable m1 (off1 + k) :=
                fun k hk => writable_of_storeBytesFrom hst (hw k hk)
              have hpad1 : ObservedFrom m2 p (off1 + 1) 4
                  (pad4 (magnitude % 100000000 / 10000)) :=
                write4Pad_spec (m := m1) (m' := m2) (p := p) (off := off1 + 1)
                  (n := magnitude % 100000000 / 10000) hpw hlow
                  (fun k hk => by
                    simpa only [Nat.add_assoc] using hw1 (1 + k) (by omega)) hp4
              have hw2 : ∀ k, k < 11 → p.Writable m2 (off1 + k) :=
                fun k hk => write4PadM_writable hpw hp4 (hw1 k hk)
              have hpad2 : ObservedFrom m3 p (off1 + 1 + 4) 4
                  (pad4 (magnitude % 10000)) :=
                write4Pad_spec (m := m2) (m' := m3) (p := p) (off := off1 + 1 + 4)
                  (n := magnitude % 10000) hpw hmod10000
                  (fun k hk => by
                    simpa only [Nat.add_assoc] using hw2 (1 + 4 + k) (by omega)) hp4b
              have hpad1' : ObservedFrom m3 p (off1 + 1) 4
                  (pad4 (magnitude % 100000000 / 10000)) := by
                have hpad1l : ObservedFrom m2 p (off1 + 1)
                    (pad4 (magnitude % 100000000 / 10000)).length
                    (pad4 (magnitude % 100000000 / 10000)) := by
                  rw [pad4_length hlow]; exact hpad1
                have hstep := write4PadM_frame hpw hp4b (offPre := off1 + 1)
                  (pre := pad4 (magnitude % 100000000 / 10000))
                  (by rw [pad4_length hlow]; omega) hpad1l
                rwa [pad4_length hlow] at hstep
              have hA : ObservedFrom m3 p off1 (1 + 4)
                  ([0x30 + UInt8.ofNat (magnitude / 100000000)]
                    ++ pad4 (magnitude % 100000000 / 10000)) :=
                hconc (by rw [singleton_length]) (singleton_length _).symm
                  (pad4_length hlow).symm hd0' hpad1'
              have hB : ObservedFrom m3 p off1 ((1 + 4) + 4)
                  ([0x30 + UInt8.ofNat (magnitude / 100000000)]
                    ++ pad4 (magnitude % 100000000 / 10000) ++ pad4 (magnitude % 10000)) :=
                hconc (by rw [List.length_append, singleton_length, pad4_length hlow])
                  (by rw [List.length_append, singleton_length, pad4_length hlow])
                  (pad4_length hmod10000).symm hA hpad2
              have hlen9 : ([0x30 + UInt8.ofNat (magnitude / 100000000)]
                    ++ pad4 (magnitude % 100000000 / 10000)
                    ++ pad4 (magnitude % 10000)).length = 9 := by
                rw [List.length_append, List.length_append, singleton_length, pad4_length hlow,
                  pad4_length hmod10000]
              have hbody : ObservedFrom m3 p off1 (decSpelling magnitude).length
                  (decSpelling magnitude) := by
                rw [hdec, hdecl, hlen9]
                exact hB
              exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody

theorem writeDigits32_spec {m m' : Mem} {p : Ptr} {off : Nat} {negative : Bool}
    {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 32)
    (hw : ∀ k, k < 12 → p.Writable m (off + k))
    (h : writeDigits32M m p off negative magnitude =
      some ((intSpelling negative magnitude).length, m')) :
    ObservedFrom m' p off (intSpelling negative magnitude).length
      (intSpelling negative magnitude) := by
  rw [writeDigits32M_eq_body] at h
  have hfalse : intSpelling false magnitude = decSpelling magnitude := by
    unfold intSpelling; simp
  have htrue : intSpelling true magnitude = [0x2D] ++ decSpelling magnitude := by
    unfold intSpelling; simp
  have hlen_eq : ([0x2D] ++ decSpelling magnitude).length =
      1 + (decSpelling magnitude).length := by
    rw [List.singleton_append, List.length_cons, Nat.add_comm]
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    try dsimp only at h
    rw [hfalse] at h ⊢
    have hpre : ObservedFrom m p off 0 [] := by
      have hw0 : p.Writable m off := by simpa using hw 0 (by omega)
      obtain ⟨c, hc, hg, _⟩ := hw0.2
      exact ⟨Nat.zero_le _, c, hc, hg, by intro k hk; exact absurd hk (Nat.not_lt_zero k)⟩
    have h' : writeDigits32Body m p off 0 magnitude =
        some (0 + (decSpelling magnitude).length, m') := by
      rw [Nat.zero_add]; exact h
    have hres := writeDigits32Body_spec (m0 := m) (m' := m') (p := p) (off1 := off)
      (signLen := 0) (magnitude := magnitude) (offPre := off) (pre := []) hpw hmag
      (fun k hk => hw k (by omega)) (by simp) hpre h'
    simpa using hres
  | true =>
    simp only [ite_true] at h
    try dsimp only at h
    rw [htrue] at h ⊢
    rw [hlen_eq] at h ⊢
    cases hst : storeBytesFrom m p off [0x2D] with
    | none => rw [hst] at h; cases h
    | some m0 =>
      rw [hst] at h
      try dsimp only at h
      have hsign : ObservedFrom m0 p off 1 [0x2D] :=
        observedFrom_single _ hpw (hw 0 (by omega)) hst
      have hw0 : ∀ k, k < 11 → p.Writable m0 (off + 1 + k) := by
        intro k hk
        have hsh : ∀ j, j < 12 → p.Writable m0 (off + j) :=
          fun j hj => writable_of_storeBytesFrom hst (hw j hj)
        have := hsh (1 + k) (by omega)
        simpa only [Nat.add_assoc] using this
      have hres := writeDigits32Body_spec (m0 := m0) (m' := m') (p := p) (off1 := off + 1)
        (signLen := 1) (magnitude := magnitude) (offPre := off) (pre := [0x2D]) hpw hmag
        hw0 (by simp) hsign h
      exact hres

/-! ## Observations independent of a writability premise -/

private theorem writeBytes_out_bytes {c : Cell} {base v n j : Nat}
    (h : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  simp only [Cell.writeBytes]
  exact ite_eq_right h

private theorem writeBytes_out_init {c : Cell} {base v n j : Nat}
    (h : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).init j = c.init j := by
  simp only [Cell.writeBytes]
  exact ite_eq_right h

/-- A store sequence keeps the stored span's cell, generation and extent. -/
private theorem storeBytesFrom_cell_gen {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (h : storeBytesFrom m p k bs = some m') {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧ c'.extent = c.extent := by
  induction bs generalizing m k c with
  | nil =>
      rw [storeBytesFrom_nil' h]
      exact ⟨c, hc, rfl, rfl⟩
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons' h
      obtain ⟨c0, hc0, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      have hceq : c0 = c := Option.some.inj (hc0.symm.trans hc)
      have hcell1 : m1.cells p.prov.id =
          some (c.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
        rw [hm1, hceq]; simp [Mem.setCell]
      obtain ⟨c', hc', hgen, hext⟩ := ih hrest hcell1
      exact ⟨c', hc', by rw [hgen, Cell.writeBytes_gen], by rw [hext, Cell.writeBytes_extent]⟩

/-- A store sequence leaves an absolute byte index untouched when none of its
stores lands there. -/
private theorem storeBytesFrom_untouched_gen {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (hpw : p.width = 1) (h : storeBytesFrom m p k bs = some m')
    {c c' : Cell} (hc : m.cells p.prov.id = some c) (hc' : m'.cells p.prov.id = some c')
    {j : Nat} (hj : ∀ i, i < bs.length → p.offset + (k + i) ≠ j) :
    c'.bytes j = c.bytes j ∧ c'.init j = c.init j := by
  induction bs generalizing m k c c' with
  | nil =>
      rw [storeBytesFrom_nil' h] at hc'
      have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
      rw [hcc]
      exact ⟨rfl, rfl⟩
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons' h
      obtain ⟨c0, hc0, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      have hceq : c0 = c := Option.some.inj (hc0.symm.trans hc)
      have hcell1 : m1.cells p.prov.id =
          some (c.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
        rw [hm1, hceq]; simp [Mem.setCell]
      have hout : ¬ (j < p.offset + k * p.width + p.width ∧
          p.offset + k * p.width ≤ j) := by
        rintro ⟨h1, h2⟩
        rw [hpw] at h1 h2
        have h0 := hj 0 (by simp)
        simp only [Nat.add_zero] at h0
        omega
      have hj' : ∀ i, i < bs.length → p.offset + ((k + 1) + i) ≠ j := by
        intro i hi'
        have h' := hj (i + 1) (by simpa using hi')
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rwa [hidx] at h'
      obtain ⟨hb', hi'⟩ := ih hrest hcell1 hc' hj'
      exact ⟨by rw [hb', writeBytes_out_bytes hout],
        by rw [hi', writeBytes_out_init hout]⟩

/-- A successful byte-list store observes its bytes at its span: the
successful stores supply the cell facts, with no writability premise. -/
theorem storeBytesFrom_obs {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hpw : p.width = 1) (h : storeBytesFrom m p k bs = some m') :
    ∀ i, i < bs.length → ∃ c, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.bytes (p.offset + (k + i)) = bs.getD i 0 ∧
      c.init (p.offset + (k + i)) = true := by
  induction bs generalizing m k with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons b bs ih =>
    obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons' h
    obtain ⟨c0, hc0, _, hgen0, _, hm1⟩ := Ptr.store?_ok_shape hstep
    have hcell1 : m1.cells p.prov.id =
        some (c0.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
      rw [hm1]; simp [Mem.setCell]
    have hbase : p.offset + k * p.width = p.offset + k := by rw [hpw, Nat.mul_one]
    have hge : ∀ i, i < bs.length →
        p.offset + ((k + 1) + i) ≠ p.offset + k := by
      intro i hi'; omega
    intro i hi
    cases i with
    | zero =>
        obtain ⟨c', hc', hgen', _⟩ := storeBytesFrom_cell_gen hrest hcell1
        have hnt := storeBytesFrom_untouched_gen hpw hrest hcell1 hc' hge
        refine ⟨c', hc', by rw [hgen', Cell.writeBytes_gen, hgen0], ?_, ?_⟩
        · have hb0 : c'.bytes (p.offset + k) = b := by
            rw [hnt.1, ← hbase,
              Cell.writeBytes_bytes_self (n := p.width) (by omega), UInt8.ofNat_toNat]
          simpa using hb0
        · have hi0 : c'.init (p.offset + k) = true := by
            rw [hnt.2, ← hbase]
            exact Cell.writeBytes_init_self (by omega) c0 (p.offset + k * p.width) b.toNat
          simpa using hi0
    | succ i' =>
        have hi' : i' < bs.length := by simpa using hi
        obtain ⟨c', hc', hgen', hb', hiinit⟩ := ih hrest i' hi'
        refine ⟨c', hc', hgen', ?_, ?_⟩
        · have hidx : p.offset + (k + (i' + 1)) = p.offset + (k + 1 + i') := by omega
          rw [hidx, hb']
          simp only [List.getD_cons_succ]
        · have hidx : p.offset + (k + (i' + 1)) = p.offset + (k + 1 + i') := by omega
          rw [hidx]
          exact hiinit

/-- A successful byte-list store observes its own span (no writability
premise). -/
theorem observedFrom_store_any {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hpw : p.width = 1) (hne : 0 < bs.length)
    (h : storeBytesFrom m p k bs = some m') :
    ObservedFrom m' p k bs.length bs := by
  refine observedFrom_of_points rfl hne ?_
  intro j hj
  obtain ⟨c, hc, hg, hb, hi⟩ := storeBytesFrom_obs hpw h j hj
  exact ⟨c, hc, hg, by simpa only [Nat.add_assoc] using hb,
    by simpa only [Nat.add_assoc] using hi⟩

/-- A one-byte store observes that byte. -/
theorem observedFrom_single_any {m m' : Mem} {p : Ptr} {off : Nat} (b : UInt8)
    (hpw : p.width = 1) (h : storeBytesFrom m p off [b] = some m') :
    ObservedFrom m' p off 1 [b] := by
  have h1 : ([b] : List UInt8).length = 1 := rfl
  have := observedFrom_store_any (bs := [b]) hpw (by simp) h
  rwa [h1] at this

/-- A two-byte pair store observes its two bytes. -/
theorem observedFrom_pair_any {m m' : Mem} {p : Ptr} {off i : Nat}
    (hpw : p.width = 1) (h : storeBytesFrom m p off (pairBytes i) = some m') :
    ObservedFrom m' p off 2 (pairBytes i) := by
  have h2 : (pairBytes i).length = 2 := rfl
  have := observedFrom_store_any (bs := pairBytes i) hpw (by simp [pairBytes]) h
  rwa [h2] at this

/-! ## `writeDigits` -/

/-- The two-digit group loop: repeatedly peel `x % 100` into the text from the
right, at `off + i - 2`, while two digits remain; the terminal single digit is
stored only when `i = 1`, matching the source's `if (i == 1)` guard.

Regression note (the transcription defect corrected before this proof): an
unguarded terminal store executes at even digit counts.  At `magnitude =
1234567890`, `n = 10`, the loop writes the pairs at offsets `0, 2, 4, 6, 8`
and then exits with `i = 0`, `x = 0`; an unguarded store would write `0x30`
at offset `0`, where `intSpelling false 1234567890` needs `0x31`.  The guard
`i = 1` is what the source at `:452` has and what keeps the observed bytes
`decSpelling 1234567890`. -/
def writeDigitsLoopAux (p : Ptr) (off : Nat) :
    Nat → Mem → Nat → Nat → Option Mem
  | 0, m, _, _ => some m
  | fuel + 1, m, x, i =>
      if 2 ≤ i then
        match storeBytesFrom m p (off + i - 2) (pairBytes (x % 100)) with
        | none => none
        | some m' => writeDigitsLoopAux p off fuel m' (x / 100) (i - 2)
      else if i = 1 then
        storeBytesFrom m p off [0x30 + UInt8.ofNat x]
      else some m

/-- The loop entry: `n / 2 + 1` steps suffice for both parities of the digit
count `n`. -/
def writeDigitsLoop (m : Mem) (p : Ptr) (off : Nat) (magnitude n : Nat) : Option Mem :=
  writeDigitsLoopAux p off (n / 2 + 1) m magnitude n

private theorem sub_two_div_two {i : Nat} (h : 2 ≤ i) : (i - 2) / 2 = i / 2 - 1 := by
  have hdm := Nat.div_add_mod i 2
  have hr : i % 2 < 2 := Nat.mod_lt i (by decide)
  have hq : 1 ≤ i / 2 := by
    by_cases hq0 : i / 2 = 0
    · omega
    · omega
  have hsub : i - 2 = 2 * (i / 2 - 1) + i % 2 := by omega
  rw [hsub, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- One step of the two-digit loop: the leading `i - 2` digits are what the
loop state `(x / 100, i - 2)` spells, and the last two digits are `x % 100`. -/
private theorem loop_step_digits {x i : Nat} (hx0 : x ≠ 0) (hi2 : 2 ≤ i)
    (hlen : (decSpelling x).length = i) :
    (decSpelling x).take (i - 2) = (if x / 100 = 0 then [] else decSpelling (x / 100)) ∧
    (decSpelling x).drop (i - 2) = pairBytes (x % 100) := by
  have hx10 : 10 ≤ x := by
    by_cases hlt : x < 10
    · have hle1 : (decSpelling x).length ≤ 1 :=
        (decSpelling_length_le_iff (by omega) (by decide : 0 < 1)).mpr (by simpa using hlt)
      omega
    · omega
  by_cases h100 : x < 100
  · have hdiv0 : x / 100 = 0 := Nat.div_eq_of_lt h100
    have hi2eq : i = 2 := by
      have hle2 : (decSpelling x).length ≤ 2 :=
        (decSpelling_length_le_iff (by omega) (by decide : 0 < 2)).mpr (by simpa using h100)
      omega
    have hmod100 : x % 100 = x := Nat.mod_eq_of_lt h100
    have hdec : decSpelling x = pairBytes x := decSpelling_two hx10 h100
    constructor
    · rw [hi2eq, Nat.sub_self, List.take_zero, hdiv0]
      rfl
    · rw [hi2eq, Nat.sub_self, List.drop_zero, hmod100, hdec]
  · have hge100 : 100 ≤ x := by omega
    have hne : x / 100 ≠ 0 := by
      have hpos : 0 < x / 100 := Nat.div_pos_iff.mpr ⟨by decide, hge100⟩
      omega
    have htail : decSpelling x = decSpelling (x / 100) ++ pairBytes (x % 100) :=
      decSpelling_pair_tail x hge100
    have hL : (decSpelling (x / 100)).length = i - 2 := by
      have hlen' : i = (decSpelling (x / 100)).length + 2 := by
        rw [← hlen, htail, List.length_append]
        rfl
      omega
    constructor
    · have htake : (decSpelling x).take (i - 2) = decSpelling (x / 100) := by
        rw [htail, ← hL]
        exact List.take_left
      rw [htake, ite_eq_right hne]
    · rw [htail, ← hL]
      exact List.drop_left

private theorem writeDigitsLoopAux_spec (p : Ptr) (hpw : p.width = 1) (off : Nat)
    (target : List UInt8) :
    ∀ (fuel : Nat) (m m' : Mem) (x i : Nat) {offPre : Nat} {pre : List UInt8},
      fuel = i / 2 + 1 →
      i ≤ target.length →
      target.take i = (if x = 0 then [] else decSpelling x) →
      offPre + pre.length = off →
      ObservedFrom m p offPre pre.length pre →
      ObservedFrom m p (off + i) (target.length - i) (target.drop i) →
      writeDigitsLoopAux p off fuel m x i = some m' →
      ObservedFrom m' p offPre (pre.length + target.length) (pre ++ target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m m' x i offPre pre hf
    omega
  | succ fuel ih =>
    intro m m' x i offPre pre hf hi htake hlenpre hpre hobs hloop
    unfold writeDigitsLoopAux at hloop
    by_cases h2 : 2 ≤ i
    · rw [ite_eq_left h2] at hloop
      cases hst : storeBytesFrom m p (off + i - 2) (pairBytes (x % 100)) with
      | none => rw [hst] at hloop; cases hloop
      | some m1 =>
        rw [hst] at hloop
        try dsimp only at hloop
        have hx0 : x ≠ 0 := by
          intro hx0'
          rw [hx0'] at htake
          rw [ite_eq_left rfl] at htake
          have hl : (target.take i).length = 0 := by rw [htake]; rfl
          rw [List.length_take_of_le hi] at hl
          omega
        rw [ite_eq_right hx0] at htake
        have hlenx : (decSpelling x).length = i := by
          have := congrArg List.length htake
          rw [List.length_take_of_le hi] at this
          exact this.symm
        have hl := loop_step_digits hx0 h2 hlenx
        have htake' : target.take (i - 2) =
            (if x / 100 = 0 then [] else decSpelling (x / 100)) := by
          have ht : (target.take i).take (i - 2) = target.take (i - 2) := by
            rw [List.take_take, show min (i - 2) i = i - 2 from by omega]
          calc target.take (i - 2) = (target.take i).take (i - 2) := ht.symm
            _ = (decSpelling x).take (i - 2) := by rw [htake]
            _ = _ := hl.1
        have hdrop : target.drop (i - 2) = pairBytes (x % 100) ++ target.drop i := by
          have h1 : target.drop (i - 2) =
              (target.take i).drop (i - 2) ++ target.drop i := by
            calc target.drop (i - 2) = (target.take i ++ target.drop i).drop (i - 2) := by
                  rw [List.take_append_drop]
              _ = (target.take i).drop (i - 2) ++ target.drop i :=
                  List.drop_append_of_le_length (by rw [List.length_take_of_le hi]; omega)
          rw [h1, htake]
          congr 1
          exact hl.2
        have hpair_obs : ObservedFrom m1 p (off + i - 2) (pairBytes (x % 100)).length
            (pairBytes (x % 100)) := by
          rw [pairBytes_length]
          exact observedFrom_pair_any hpw hst
        have hobs_frame : ObservedFrom m1 p (off + i) (target.length - i) (target.drop i) :=
          observedFrom_prepend hpw hst
            (by rw [pairBytes_length]; omega) hobs
        have hobs_frame' : ObservedFrom m1 p ((off + i - 2) + (pairBytes (x % 100)).length)
            (target.length - i) (target.drop i) := by
          have hidx : (off + i - 2) + (pairBytes (x % 100)).length = off + i := by
            rw [pairBytes_length]; omega
          rw [hidx]
          exact hobs_frame
        have hjoin : ObservedFrom m1 p (off + (i - 2)) (target.length - (i - 2))
            (target.drop (i - 2)) := by
          have hjo := observedFrom_concat_len hpair_obs hobs_frame' rfl
            (by rw [List.length_drop])
          rw [show off + i - 2 = off + (i - 2) from by omega] at hjo
          rw [← hdrop] at hjo
          rw [List.length_drop] at hjo
          exact hjo
        have hpre' : ObservedFrom m1 p offPre pre.length pre :=
          observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre
        exact ih m1 m' (x / 100) (i - 2) (offPre := offPre) (pre := pre)
          (by omega) (by omega) htake' hlenpre hpre' hjoin hloop
    · rw [ite_eq_right h2] at hloop
      have hi1 : i ≤ 1 := by omega
      by_cases hi_eq : i = 1
      · rw [ite_eq_left hi_eq] at hloop
        rw [hi_eq] at htake hobs
        have hx0 : x ≠ 0 := by
          intro hx0'
          rw [hx0'] at htake
          rw [ite_eq_left rfl] at htake
          have hl : (target.take 1).length = 0 := by rw [htake]; rfl
          rw [List.length_take_of_le (by omega : 1 ≤ target.length)] at hl
          omega
        rw [ite_eq_right hx0] at htake
        have hlenx : (decSpelling x).length = 1 := by
          have := congrArg List.length htake
          rw [List.length_take_of_le (by omega : 1 ≤ target.length)] at this
          exact this.symm
        have hx10 : x < 10 := by
          have hle1 : (decSpelling x).length ≤ 1 := by omega
          have hlt : x < 10 ^ 1 :=
            (decSpelling_length_le_iff (by omega : 0 < x) (by decide : 0 < 1)).mp hle1
          simpa using hlt
        have hdec : decSpelling x = [0x30 + UInt8.ofNat x] := decSpelling_lt x hx10
        have htake1 : target.take 1 = [0x30 + UInt8.ofNat x] := by
          rw [htake, hdec]
        have htarget : target = [0x30 + UInt8.ofNat x] ++ target.drop 1 := by
          have h := List.take_append_drop 1 target
          rw [htake1] at h
          exact h.symm
        have hnew : ObservedFrom m' p off 1 [0x30 + UInt8.ofNat x] :=
          observedFrom_single_any _ hpw hloop
        have hobs' : ObservedFrom m' p (off + 1) (target.length - 1) (target.drop 1) :=
          observedFrom_prepend hpw hloop (by rw [singleton_length]; omega) hobs
        have hobs'' : ObservedFrom m' p (off + ([0x30 + UInt8.ofNat x]).length)
            (target.length - 1) (target.drop 1) := by
          have heq : off + ([0x30 + UInt8.ofNat x]).length = off + 1 := by
            rw [show ([0x30 + UInt8.ofNat x]).length = 1 from rfl]
          rw [heq]
          exact hobs'
        have hjoin := observedFrom_concat_len hnew hobs'' rfl (by rw [List.length_drop])
        have hbody : ObservedFrom m' p off target.length target := by
          rw [htarget]
          exact hjoin
        have hpre' : ObservedFrom m' p offPre pre.length pre :=
          observedFrom_append_store hpw hloop (by omega) hpre
        have hbody' : ObservedFrom m' p (offPre + pre.length) target.length target := by
          rw [hlenpre]; exact hbody
        exact observed_concat_of_len hpre' hbody' rfl rfl rfl
      · have hi0 : i = 0 := by omega
        rw [ite_eq_right hi_eq] at hloop
        have hm : m' = m := (Option.some.inj hloop).symm
        rw [hi0] at hobs
        have hbody : ObservedFrom m p off target.length target := by
          simpa using hobs
        have hbody' : ObservedFrom m' p (offPre + pre.length) target.length target := by
          rw [hm, hlenpre]; exact hbody
        have hpre' : ObservedFrom m' p offPre pre.length pre := by
          rw [hm]; exact hpre
        exact observed_concat_of_len hpre' hbody' rfl rfl rfl

private theorem writeDigitsLoop_spec {m m' : Mem} {p : Ptr} {off magnitude n : Nat}
    {offPre : Nat} {pre : List UInt8}
    (hpw : p.width = 1) (hn : n = (decSpelling magnitude).length)
    (hmin : magnitude ≠ 0)
    (hlenpre : offPre + pre.length = off)
    (hpre : ObservedFrom m p offPre pre.length pre)
    (hw : ∀ k, k < 20 → p.Writable m (off + k))
    (h : writeDigitsLoop m p off magnitude n = some m') :
    ObservedFrom m' p offPre (pre.length + (decSpelling magnitude).length)
      (pre ++ decSpelling magnitude) := by
  have hinit_obs : ObservedFrom m p (off + n) ((decSpelling magnitude).length - n)
      (List.drop n (decSpelling magnitude)) := by
    rw [hn, Nat.sub_self, List.drop_length]
    have hw0 : p.Writable m (off + 0) := hw 0 (by omega)
    obtain ⟨c, hc, hg, _⟩ := hw0.2
    exact ⟨Nat.zero_le _, c, hc, hg, by intro k hk; exact absurd hk (Nat.not_lt_zero k)⟩
  have htake_init : (decSpelling magnitude).take (decSpelling magnitude).length =
      (if magnitude = 0 then [] else decSpelling magnitude) := by
    rw [List.take_length, ite_eq_right hmin]
  have hres := writeDigitsLoopAux_spec p hpw off (decSpelling magnitude) (n / 2 + 1)
    m m' magnitude n (offPre := offPre) (pre := pre) (by omega) (by omega)
    (by rw [hn]; exact htake_init)
    hlenpre
    hpre
    hinit_obs
    h
  exact hres

/-- The magnitude branches of `writeDigits` once the sign is written. -/
private def writeDigitsBody (m0 : Mem) (p : Ptr) (off1 signLen : Nat)
    (magnitude n : Nat) : Option (Nat × Mem) :=
  if magnitude < 100 then
    if n = 1 then
      (storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat magnitude]).map
        (fun m' => (signLen + n, m'))
    else (storeBytesFrom m0 p off1 (pairBytes magnitude)).map
      (fun m' => (signLen + n, m'))
  else if magnitude < 10000 then
    if n = 3 then
      match storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat (magnitude / 100)] with
      | none => none
      | some m1 =>
        (storeBytesFrom m1 p (off1 + 1) (pairBytes (magnitude % 100))).map
          (fun m' => (signLen + n, m'))
    else
      match storeBytesFrom m0 p off1 (pairBytes (magnitude / 100)) with
      | none => none
      | some m1 =>
        (storeBytesFrom m1 p (off1 + 2) (pairBytes (magnitude % 100))).map
          (fun m' => (signLen + n, m'))
  else if magnitude < 1000000 then
    match storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
    | none => none
    | some m1 =>
      match storeBytesFrom m1 p (off1 + (n - 4)) (pairBytes (magnitude / 100 % 100)) with
      | none => none
      | some m2 =>
        if n = 6 then
          (storeBytesFrom m2 p off1 (pairBytes (magnitude / 10000))).map
            (fun m' => (signLen + n, m'))
        else
          (storeBytesFrom m2 p off1 [0x30 + UInt8.ofNat (magnitude / 10000)]).map
            (fun m' => (signLen + n, m'))
  else if magnitude < 100000000 then
    match storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
    | none => none
    | some m1 =>
      match storeBytesFrom m1 p (off1 + (n - 4)) (pairBytes (magnitude / 100 % 100)) with
      | none => none
      | some m2 =>
        match storeBytesFrom m2 p (off1 + (n - 6)) (pairBytes (magnitude / 10000 % 100)) with
        | none => none
        | some m3 =>
          if n = 8 then
            (storeBytesFrom m3 p off1 (pairBytes (magnitude / 1000000))).map
              (fun m' => (signLen + n, m'))
          else
            (storeBytesFrom m3 p off1 [0x30 + UInt8.ofNat (magnitude / 1000000)]).map
              (fun m' => (signLen + n, m'))
  else
    (writeDigitsLoop m0 p off1 magnitude n).map
      (fun m' => (signLen + n, m'))

/-- The source-level run of `writeDigits`: the sign byte when `negative`, then
the magnitude split by digit count (`writePair`, single digits, or the
two-digit loop) returning `n + signLen`. -/
def writeDigitsM (m : Mem) (p : Ptr) (off : Nat) (negative : Bool)
    (magnitude n : Nat) : Option (Nat × Mem) :=
  match (if negative then storeBytesFrom m p off [0x2D] else some m) with
  | none => none
  | some m0 =>
    let off1 := if negative then off + 1 else off
    let signLen := if negative then 1 else 0
    if magnitude < 100 then
      if n = 1 then
        (storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat magnitude]).map
          (fun m' => (signLen + n, m'))
      else (storeBytesFrom m0 p off1 (pairBytes magnitude)).map
        (fun m' => (signLen + n, m'))
    else if magnitude < 10000 then
      if n = 3 then
        match storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat (magnitude / 100)] with
        | none => none
        | some m1 =>
          (storeBytesFrom m1 p (off1 + 1) (pairBytes (magnitude % 100))).map
            (fun m' => (signLen + n, m'))
      else
        match storeBytesFrom m0 p off1 (pairBytes (magnitude / 100)) with
        | none => none
        | some m1 =>
          (storeBytesFrom m1 p (off1 + 2) (pairBytes (magnitude % 100))).map
            (fun m' => (signLen + n, m'))
    else if magnitude < 1000000 then
      match storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
      | none => none
      | some m1 =>
        match storeBytesFrom m1 p (off1 + (n - 4)) (pairBytes (magnitude / 100 % 100)) with
        | none => none
        | some m2 =>
          if n = 6 then
            (storeBytesFrom m2 p off1 (pairBytes (magnitude / 10000))).map
              (fun m' => (signLen + n, m'))
          else
            (storeBytesFrom m2 p off1 [0x30 + UInt8.ofNat (magnitude / 10000)]).map
              (fun m' => (signLen + n, m'))
    else if magnitude < 100000000 then
      match storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
      | none => none
      | some m1 =>
        match storeBytesFrom m1 p (off1 + (n - 4)) (pairBytes (magnitude / 100 % 100)) with
        | none => none
        | some m2 =>
          match storeBytesFrom m2 p (off1 + (n - 6)) (pairBytes (magnitude / 10000 % 100)) with
          | none => none
          | some m3 =>
            if n = 8 then
              (storeBytesFrom m3 p off1 (pairBytes (magnitude / 1000000))).map
                (fun m' => (signLen + n, m'))
            else
              (storeBytesFrom m3 p off1 [0x30 + UInt8.ofNat (magnitude / 1000000)]).map
                (fun m' => (signLen + n, m'))
    else
      (writeDigitsLoop m0 p off1 magnitude n).map
        (fun m' => (signLen + n, m'))

private theorem writeDigitsM_eq_body (m : Mem) (p : Ptr) (off : Nat)
    (negative : Bool) (magnitude n : Nat) :
    writeDigitsM m p off negative magnitude n =
      match (if negative then storeBytesFrom m p off [0x2D] else some m) with
      | none => none
      | some m0 =>
        writeDigitsBody m0 p (if negative then off + 1 else off)
          (if negative then 1 else 0) magnitude n := rfl

private theorem writeDigitsBody_spec {m0 m' : Mem} {p : Ptr} {off1 signLen n magnitude : Nat}
    {offPre : Nat} {pre : List UInt8}
    (hpw : p.width = 1) (hn : n = (decSpelling magnitude).length)
    (hw : ∀ k, k < 20 → p.Writable m0 (off1 + k))
    (hlenpre : offPre + pre.length = off1)
    (hpre : ObservedFrom m0 p offPre pre.length pre)
    (h : writeDigitsBody m0 p off1 signLen magnitude n = some (signLen + n, m')) :
    ObservedFrom m' p offPre (pre.length + (decSpelling magnitude).length)
      (pre ++ decSpelling magnitude) := by
  have hconc : ∀ {ma : Mem} {oa la ob lb : Nat} {bsa bsb : List UInt8},
      oa + bsa.length = ob → la = bsa.length → lb = bsb.length →
      ObservedFrom ma p oa la bsa → ObservedFrom ma p ob lb bsb →
      ObservedFrom ma p oa (la + lb) (bsa ++ bsb) := by
    intro ma oa la ob lb bsa bsb hab hla hlb ha hb
    subst hla
    subst hlb
    have hb' : ObservedFrom ma p (oa + bsa.length) bsb.length bsb := by
      rw [hab]; exact hb
    have hc := observedFrom_concat ha hb'
    simpa using hc
  have hlen_pos : 0 < (decSpelling magnitude).length :=
    List.length_pos_iff.mpr (decSpelling_spec magnitude).1
  unfold writeDigitsBody at h
  by_cases h100 : magnitude < 100
  · rw [ite_eq_left h100] at h
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1] at h
      cases hst : storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat magnitude] with
      | none => rw [hst] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, hm⟩ := h
        subst hm
        have hlt10 : magnitude < 10 := by
          have hle1 : (decSpelling magnitude).length ≤ 1 := by omega
          by_cases hz : magnitude = 0
          · omega
          · have hlt : magnitude < 10 ^ 1 :=
              (decSpelling_length_le_iff (Nat.pos_of_ne_zero hz) (by decide : 0 < 1)).mp hle1
            simpa using hlt
        have hdec : decSpelling magnitude = [0x30 + UInt8.ofNat magnitude] :=
          decSpelling_lt magnitude hlt10
        have hobs : ObservedFrom m1 p off1 1 [0x30 + UInt8.ofNat magnitude] :=
          observedFrom_single_any _ hpw hst
        have hbody : ObservedFrom m1 p off1 (decSpelling magnitude).length
            (decSpelling magnitude) := by
          rw [hdec]; exact hobs
        have hpre' : ObservedFrom m1 p offPre pre.length pre :=
          observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre
        exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
    · rw [ite_eq_right hn1] at h
      have hmpos : 0 < magnitude := by
        by_cases hz : magnitude = 0
        · have hzlen : (decSpelling magnitude).length = 1 := by
            rw [hz, decSpelling_lt 0 (by decide)]
            rfl
          omega
        · exact Nat.pos_of_ne_zero hz
      have hlen2 : (decSpelling magnitude).length = 2 := by
        have hle2 : (decSpelling magnitude).length ≤ 2 :=
          (decSpelling_length_le_iff hmpos (by decide : 0 < 2)).mpr (by simpa using h100)
        omega
      have hge10 : 10 ≤ magnitude :=
        ((decSpelling_length_eq_iff hmpos (by decide : 0 < 2)).mp hlen2).1
      cases hst : storeBytesFrom m0 p off1 (pairBytes magnitude) with
      | none => rw [hst] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
      | some m1 =>
        rw [hst] at h
        try dsimp only at h
        try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, hm⟩ := h
        subst hm
        have hdec : decSpelling magnitude = pairBytes magnitude :=
          (pairBytes_eq_decSpelling hge10 h100).symm
        have hobs : ObservedFrom m1 p off1 2 (pairBytes magnitude) :=
          observedFrom_pair_any hpw hst
        have hbody : ObservedFrom m1 p off1 (decSpelling magnitude).length
            (decSpelling magnitude) := by
          rw [hdec]; exact hobs
        have hpre' : ObservedFrom m1 p offPre pre.length pre :=
          observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre
        exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
  · rw [ite_eq_right h100] at h
    by_cases h10000 : magnitude < 10000
    · rw [ite_eq_left h10000] at h
      have hmpos : 0 < magnitude := by omega
      by_cases hn3 : n = 3
      · rw [ite_eq_left hn3] at h
        cases hst : storeBytesFrom m0 p off1 [0x30 + UInt8.ofNat (magnitude / 100)] with
        | none => rw [hst] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
        | some m1 =>
          rw [hst] at h
          try dsimp only at h
          cases hst2 : storeBytesFrom m1 p (off1 + 1) (pairBytes (magnitude % 100)) with
          | none => rw [hst2] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m2 =>
            rw [hst2] at h
            try dsimp only at h
            try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, hm⟩ := h
            subst hm
            have h3len : (decSpelling magnitude).length = 3 := by omega
            have hlt1000 : magnitude < 1000 := by
              have hlt := ((decSpelling_length_eq_iff hmpos (by decide : 0 < 3)).mp h3len).2
              simpa using hlt
            have hdec : decSpelling magnitude =
                [0x30 + UInt8.ofNat (magnitude / 100)] ++ pairBytes (magnitude % 100) :=
              decSpelling_three (by omega) hlt1000
            have hobs1 : ObservedFrom m2 p off1 1 [0x30 + UInt8.ofNat (magnitude / 100)] := by
              have h0 := observedFrom_single_any _ hpw hst
              exact observedFrom_append_store hpw hst2 (by omega) h0
            have hobs2 : ObservedFrom m2 p (off1 + 1) 2 (pairBytes (magnitude % 100)) :=
              observedFrom_pair_any hpw hst2
            have hjoin := observedFrom_concat_len hobs1 hobs2 rfl rfl
            have hbody : ObservedFrom m2 p off1 (decSpelling magnitude).length
                (decSpelling magnitude) := by
              rw [hdec]; exact hjoin
            have hpre' : ObservedFrom m2 p offPre pre.length pre :=
              observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                (observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre)
            exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
      · rw [ite_eq_right hn3] at h
        have hlen4 : (decSpelling magnitude).length = 4 := by
          have hle4 : (decSpelling magnitude).length ≤ 4 :=
            (decSpelling_length_le_iff hmpos (by decide : 0 < 4)).mpr (by simpa using h10000)
          have hge3 : ¬ ((decSpelling magnitude).length ≤ 2) := by
            intro hbad
            have hlt := (decSpelling_length_le_iff hmpos (by decide : 0 < 2)).mp hbad
            have hlt' : magnitude < 100 := by simpa using hlt
            omega
          omega
        have hge1000 : 1000 ≤ magnitude :=
          ((decSpelling_length_eq_iff hmpos (by decide : 0 < 4)).mp hlen4).1
        cases hst : storeBytesFrom m0 p off1 (pairBytes (magnitude / 100)) with
        | none => rw [hst] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
        | some m1 =>
          rw [hst] at h
          try dsimp only at h
          cases hst2 : storeBytesFrom m1 p (off1 + 2) (pairBytes (magnitude % 100)) with
          | none => rw [hst2] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m2 =>
            rw [hst2] at h
            try dsimp only at h
            try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, hm⟩ := h
            subst hm
            have hdec : decSpelling magnitude =
                pairBytes (magnitude / 100) ++ pairBytes (magnitude % 100) :=
              decSpelling_four hge1000 h10000
            have hobs1 : ObservedFrom m2 p off1 2 (pairBytes (magnitude / 100)) := by
              have h0 := observedFrom_pair_any hpw hst
              exact observedFrom_append_store hpw hst2 (by omega) h0
            have hobs2 : ObservedFrom m2 p (off1 + 2) 2 (pairBytes (magnitude % 100)) :=
              observedFrom_pair_any hpw hst2
            have hjoin := observedFrom_concat_len hobs1 hobs2 rfl rfl
            have hbody : ObservedFrom m2 p off1 (decSpelling magnitude).length
                (decSpelling magnitude) := by
              rw [hdec]; exact hjoin
            have hpre' : ObservedFrom m2 p offPre pre.length pre :=
              observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                (observedFrom_append_store hpw hst (by rw [hlenpre]; omega) hpre)
            exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
    · rw [ite_eq_right h10000] at h
      by_cases h1e6 : magnitude < 1000000
      · rw [ite_eq_left h1e6] at h
        have hmpos : 0 < magnitude := by omega
        have hlen_ge : 5 ≤ n := by
          have hgt : 4 < (decSpelling magnitude).length :=
            Nat.lt_of_not_le (fun hle => by
              have := (decSpelling_length_le_iff hmpos (by decide : 0 < 4)).mp hle
              have h' : magnitude < 10000 := by simpa using this
              omega)
          omega
        have hlen_le : n ≤ 6 := by
          have hlt6 : magnitude < 10 ^ 6 := h1e6
          have hle := (decSpelling_length_le_iff hmpos (by decide : 0 < 6)).mpr hlt6
          omega
        cases hst1 : storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
        | none => rw [hst1] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
        | some m1 =>
          rw [hst1] at h
          try dsimp only at h
          cases hst2 : storeBytesFrom m1 p (off1 + (n - 4))
              (pairBytes (magnitude / 100 % 100)) with
          | none => rw [hst2] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m2 =>
            rw [hst2] at h
            try dsimp only at h
            by_cases hn6 : n = 6
            · rw [ite_eq_left hn6] at h
              subst hn6
              cases hst3 : storeBytesFrom m2 p off1 (pairBytes (magnitude / 10000)) with
              | none => rw [hst3] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
              | some m3 =>
                rw [hst3] at h
                try dsimp only at h
                try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, hm⟩ := h
                subst hm
                have h1e5 : 100000 ≤ magnitude := by
                  have h6 : (decSpelling magnitude).length = 6 := hn.symm
                  have hlo := ((decSpelling_length_eq_iff hmpos (by decide : 0 < 6)).mp h6).1
                  simpa using hlo
                have hdec : decSpelling magnitude =
                    pairBytes (magnitude / 10000) ++ pairBytes (magnitude / 100 % 100)
                      ++ pairBytes (magnitude % 100) :=
                  decSpelling_six h1e5 h1e6
                have hobs1 : ObservedFrom m1 p (off1 + 4) 2 (pairBytes (magnitude % 100)) :=
                  observedFrom_pair_any hpw hst1
                have hobs1' : ObservedFrom m2 p (off1 + 4) 2 (pairBytes (magnitude % 100)) :=
                  observedFrom_prepend hpw hst2 (by rw [pairBytes_length]; omega) hobs1
                have hobs2 : ObservedFrom m2 p (off1 + 2) 2
                    (pairBytes (magnitude / 100 % 100)) :=
                  observedFrom_pair_any hpw hst2
                have hobs3 : ObservedFrom m3 p off1 2 (pairBytes (magnitude / 10000)) :=
                  observedFrom_pair_any hpw hst3
                have hobs2' : ObservedFrom m3 p (off1 + 2) 2
                    (pairBytes (magnitude / 100 % 100)) :=
                  observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs2
                have hobs1'' : ObservedFrom m3 p (off1 + 4) 2
                    (pairBytes (magnitude % 100)) :=
                  observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs1'
                have hjoin := observedFrom_concat_len (observedFrom_concat_len hobs3 hobs2' rfl rfl) hobs1'' rfl rfl
                have hbody : ObservedFrom m3 p off1 (decSpelling magnitude).length
                    (decSpelling magnitude) := by
                  rw [hdec]; exact hjoin
                have hpre' : ObservedFrom m3 p offPre pre.length pre :=
                  observedFrom_append_store hpw hst3 (by rw [hlenpre]; omega)
                    (observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                      (observedFrom_append_store hpw hst1 (by rw [hlenpre]; omega) hpre))
                exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
            · rw [ite_eq_right hn6] at h
              have hn5 : n = 5 := by omega
              subst hn5
              cases hst3 : storeBytesFrom m2 p off1 [0x30 + UInt8.ofNat (magnitude / 10000)] with
              | none => rw [hst3] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
              | some m3 =>
                rw [hst3] at h
                try dsimp only at h
                try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, hm⟩ := h
                subst hm
                have h5len : (decSpelling magnitude).length = 5 := hn.symm
                have hlt1e5 : magnitude < 100000 :=
                  ((decSpelling_length_eq_iff hmpos (by decide : 0 < 5)).mp h5len).2
                have hdec : decSpelling magnitude =
                    [0x30 + UInt8.ofNat (magnitude / 10000)] ++ pairBytes (magnitude / 100 % 100)
                      ++ pairBytes (magnitude % 100) :=
                  decSpelling_five (by omega) hlt1e5
                have hobs1 : ObservedFrom m1 p (off1 + 3) 2 (pairBytes (magnitude % 100)) :=
                  observedFrom_pair_any hpw hst1
                have hobs1' : ObservedFrom m2 p (off1 + 3) 2 (pairBytes (magnitude % 100)) :=
                  observedFrom_prepend hpw hst2 (by rw [pairBytes_length]; omega) hobs1
                have hobs2 : ObservedFrom m2 p (off1 + 1) 2
                    (pairBytes (magnitude / 100 % 100)) :=
                  observedFrom_pair_any hpw hst2
                have hobs3 : ObservedFrom m3 p off1 1
                    [0x30 + UInt8.ofNat (magnitude / 10000)] :=
                  observedFrom_single_any _ hpw hst3
                have hobs2' : ObservedFrom m3 p (off1 + 1) 2
                    (pairBytes (magnitude / 100 % 100)) :=
                  observedFrom_prepend hpw hst3 (by rw [singleton_length]; omega) hobs2
                have hobs1'' : ObservedFrom m3 p (off1 + 3) 2
                    (pairBytes (magnitude % 100)) :=
                  observedFrom_prepend hpw hst3 (by rw [singleton_length]; omega) hobs1'
                have hjoin := observedFrom_concat_len (observedFrom_concat_len hobs3 hobs2' rfl rfl) hobs1'' rfl rfl
                have hbody : ObservedFrom m3 p off1 (decSpelling magnitude).length
                    (decSpelling magnitude) := by
                  rw [hdec]; exact hjoin
                have hpre' : ObservedFrom m3 p offPre pre.length pre :=
                  observedFrom_append_store hpw hst3 (by rw [hlenpre]; omega)
                    (observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                      (observedFrom_append_store hpw hst1 (by rw [hlenpre]; omega) hpre))
                exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
      · rw [ite_eq_right h1e6] at h
        by_cases h1e8 : magnitude < 100000000
        · rw [ite_eq_left h1e8] at h
          have hmpos : 0 < magnitude := by omega
          have hlen_ge : 7 ≤ n := by
            have hgt : 6 < (decSpelling magnitude).length :=
              Nat.lt_of_not_le (fun hle => by
                have := (decSpelling_length_le_iff hmpos (by decide : 0 < 6)).mp hle
                have h' : magnitude < 1000000 := by simpa using this
                omega)
            omega
          have hlen_le : n ≤ 8 := by
            have hlt8 : magnitude < 10 ^ 8 := h1e8
            have hle := (decSpelling_length_le_iff hmpos (by decide : 0 < 8)).mpr hlt8
            omega
          cases hst1 : storeBytesFrom m0 p (off1 + (n - 2)) (pairBytes (magnitude % 100)) with
          | none => rw [hst1] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m1 =>
            rw [hst1] at h
            try dsimp only at h
            cases hst2 : storeBytesFrom m1 p (off1 + (n - 4))
                (pairBytes (magnitude / 100 % 100)) with
            | none => rw [hst2] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
            | some m2 =>
              rw [hst2] at h
              try dsimp only at h
              cases hst3 : storeBytesFrom m2 p (off1 + (n - 6))
                  (pairBytes (magnitude / 10000 % 100)) with
              | none => rw [hst3] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
              | some m3 =>
                rw [hst3] at h
                try dsimp only at h
                by_cases hn8 : n = 8
                · rw [ite_eq_left hn8] at h
                  subst hn8
                  cases hst4 : storeBytesFrom m3 p off1 (pairBytes (magnitude / 1000000)) with
                  | none => rw [hst4] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
                  | some m4 =>
                    rw [hst4] at h
                    try dsimp only at h
                    try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨-, hm⟩ := h
                    subst hm
                    have h1e7 : 10000000 ≤ magnitude := by
                      have h8 : (decSpelling magnitude).length = 8 := hn.symm
                      have hlo := ((decSpelling_length_eq_iff hmpos (by decide : 0 < 8)).mp h8).1
                      simpa using hlo
                    have hdec : decSpelling magnitude =
                        pairBytes (magnitude / 1000000) ++ pairBytes (magnitude / 10000 % 100)
                          ++ pairBytes (magnitude / 100 % 100) ++ pairBytes (magnitude % 100) :=
                      decSpelling_eight h1e7 h1e8
                    have hobs1 : ObservedFrom m1 p (off1 + 6) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_pair_any hpw hst1
                    have hobs1' : ObservedFrom m2 p (off1 + 6) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst2 (by rw [pairBytes_length]; omega) hobs1
                    have hobs1'' : ObservedFrom m3 p (off1 + 6) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs1'
                    have hobs2 : ObservedFrom m2 p (off1 + 4) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_pair_any hpw hst2
                    have hobs2' : ObservedFrom m3 p (off1 + 4) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs2
                    have hobs3 : ObservedFrom m3 p (off1 + 2) 2
                        (pairBytes (magnitude / 10000 % 100)) :=
                      observedFrom_pair_any hpw hst3
                    have hobs4 : ObservedFrom m4 p off1 2 (pairBytes (magnitude / 1000000)) :=
                      observedFrom_pair_any hpw hst4
                    have hobs3' : ObservedFrom m4 p (off1 + 2) 2
                        (pairBytes (magnitude / 10000 % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [pairBytes_length]; omega) hobs3
                    have hobs2'' : ObservedFrom m4 p (off1 + 4) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [pairBytes_length]; omega) hobs2'
                    have hobs1''' : ObservedFrom m4 p (off1 + 6) 2
                        (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [pairBytes_length]; omega) hobs1''
                    have hjoin := observedFrom_concat_len
                      (observedFrom_concat_len (observedFrom_concat_len hobs4 hobs3' rfl rfl) hobs2'' rfl rfl) hobs1''' rfl rfl
                    have hbody : ObservedFrom m4 p off1 (decSpelling magnitude).length
                        (decSpelling magnitude) := by
                      rw [hdec]; exact hjoin
                    have hpre' : ObservedFrom m4 p offPre pre.length pre :=
                      observedFrom_append_store hpw hst4 (by rw [hlenpre]; omega)
                        (observedFrom_append_store hpw hst3 (by rw [hlenpre]; omega)
                          (observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                            (observedFrom_append_store hpw hst1 (by rw [hlenpre]; omega) hpre)))
                    exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
                · rw [ite_eq_right hn8] at h
                  have hn7 : n = 7 := by omega
                  subst hn7
                  cases hst4 : storeBytesFrom m3 p off1
                      [0x30 + UInt8.ofNat (magnitude / 1000000)] with
                  | none => rw [hst4] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
                  | some m4 =>
                    rw [hst4] at h
                    try dsimp only at h
                    try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨-, hm⟩ := h
                    subst hm
                    have h7len : (decSpelling magnitude).length = 7 := hn.symm
                    have hlt1e7 : magnitude < 10000000 :=
                      ((decSpelling_length_eq_iff hmpos (by decide : 0 < 7)).mp h7len).2
                    have hdec : decSpelling magnitude =
                        [0x30 + UInt8.ofNat (magnitude / 1000000)]
                          ++ pairBytes (magnitude / 10000 % 100)
                          ++ pairBytes (magnitude / 100 % 100) ++ pairBytes (magnitude % 100) :=
                      decSpelling_seven (by omega) hlt1e7
                    have hobs1 : ObservedFrom m1 p (off1 + 5) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_pair_any hpw hst1
                    have hobs1' : ObservedFrom m2 p (off1 + 5) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst2 (by rw [pairBytes_length]; omega) hobs1
                    have hobs1'' : ObservedFrom m3 p (off1 + 5) 2 (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs1'
                    have hobs2 : ObservedFrom m2 p (off1 + 3) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_pair_any hpw hst2
                    have hobs2' : ObservedFrom m3 p (off1 + 3) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_prepend hpw hst3 (by rw [pairBytes_length]; omega) hobs2
                    have hobs3 : ObservedFrom m3 p (off1 + 1) 2
                        (pairBytes (magnitude / 10000 % 100)) :=
                      observedFrom_pair_any hpw hst3
                    have hobs4 : ObservedFrom m4 p off1 1
                        [0x30 + UInt8.ofNat (magnitude / 1000000)] :=
                      observedFrom_single_any _ hpw hst4
                    have hobs3' : ObservedFrom m4 p (off1 + 1) 2
                        (pairBytes (magnitude / 10000 % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [singleton_length]; omega) hobs3
                    have hobs2'' : ObservedFrom m4 p (off1 + 3) 2
                        (pairBytes (magnitude / 100 % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [singleton_length]; omega) hobs2'
                    have hobs1''' : ObservedFrom m4 p (off1 + 5) 2
                        (pairBytes (magnitude % 100)) :=
                      observedFrom_prepend hpw hst4 (by rw [singleton_length]; omega) hobs1''
                    have hjoin := observedFrom_concat_len
                      (observedFrom_concat_len (observedFrom_concat_len hobs4 hobs3' rfl rfl) hobs2'' rfl rfl) hobs1''' rfl rfl
                    have hbody : ObservedFrom m4 p off1 (decSpelling magnitude).length
                        (decSpelling magnitude) := by
                      rw [hdec]; exact hjoin
                    have hpre' : ObservedFrom m4 p offPre pre.length pre :=
                      observedFrom_append_store hpw hst4 (by rw [hlenpre]; omega)
                        (observedFrom_append_store hpw hst3 (by rw [hlenpre]; omega)
                          (observedFrom_append_store hpw hst2 (by rw [hlenpre]; omega)
                            (observedFrom_append_store hpw hst1 (by rw [hlenpre]; omega) hpre)))
                    exact hconc (by rw [hlenpre]) rfl rfl hpre' hbody
        · rw [ite_eq_right h1e8] at h
          have hmin : magnitude ≠ 0 := by omega
          cases hl : writeDigitsLoop m0 p off1 magnitude n with
          | none => rw [hl] at h; (try dsimp only at h); (try simp only [Option.map_none] at h); cases h
          | some m3 =>
            rw [hl] at h
            try dsimp only at h
            try simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, hm⟩ := h
            subst hm
            exact writeDigitsLoop_spec hpw hn hmin hlenpre hpre
              (fun k hk => hw k (by omega)) hl

/-- The generic `writeDigits` refinement, for every magnitude (zero included)
and every sign, given the digit-count equality `n = (decSpelling magnitude).length`. -/
theorem writeDigits_spec {m m' : Mem} {p : Ptr} {off : Nat} {negative : Bool}
    {magnitude n : Nat}
    (hpw : p.width = 1) (hn : n = (decSpelling magnitude).length)
    (hw : ∀ k, k < 21 → p.Writable m (off + k))
    (h : writeDigitsM m p off negative magnitude n =
      some ((intSpelling negative magnitude).length, m')) :
    ObservedFrom m' p off (intSpelling negative magnitude).length
      (intSpelling negative magnitude) := by
  rw [writeDigitsM_eq_body] at h
  have hfalse : intSpelling false magnitude = decSpelling magnitude := by
    unfold intSpelling; simp
  have htrue : intSpelling true magnitude = [0x2D] ++ decSpelling magnitude := by
    unfold intSpelling; simp
  have hlen_eq : ([0x2D] ++ decSpelling magnitude).length =
      1 + (decSpelling magnitude).length := by
    rw [List.singleton_append, List.length_cons, Nat.add_comm]
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    try dsimp only at h
    rw [hfalse] at h ⊢
    rw [← hn] at h
    have hpre : ObservedFrom m p off 0 [] := by
      have hw0 : p.Writable m off := by simpa using hw 0 (by omega)
      obtain ⟨c, hc, hg, _⟩ := hw0.2
      exact ⟨Nat.zero_le _, c, hc, hg, by intro k hk; exact absurd hk (Nat.not_lt_zero k)⟩
    have h' : writeDigitsBody m p off 0 magnitude n = some (0 + n, m') := by
      rw [Nat.zero_add]; exact h
    have hres := writeDigitsBody_spec (m0 := m) (m' := m') (p := p) (off1 := off)
      (signLen := 0) (n := n) (magnitude := magnitude) (offPre := off) (pre := [])
      hpw hn (fun k hk => hw k (by omega)) (by simp) hpre h'
    simpa using hres
  | true =>
    simp only [ite_true] at h
    try dsimp only at h
    rw [htrue] at h ⊢
    rw [hlen_eq] at h ⊢
    rw [← hn] at h
    cases hst : storeBytesFrom m p off [0x2D] with
    | none => rw [hst] at h; cases h
    | some m0 =>
      rw [hst] at h
      try dsimp only at h
      have hsign : ObservedFrom m0 p off 1 [0x2D] :=
        observedFrom_single_any _ hpw hst
      have hw0 : ∀ k, k < 20 → p.Writable m0 (off + 1 + k) := by
        intro k hk
        have hsh : ∀ j, j < 21 → p.Writable m0 (off + j) :=
          fun j hj => writable_of_storeBytesFrom hst (hw j hj)
        have := hsh (1 + k) (by omega)
        simpa only [Nat.add_assoc] using this
      have hres := writeDigitsBody_spec (m0 := m0) (m' := m') (p := p) (off1 := off + 1)
        (signLen := 1) (n := n) (magnitude := magnitude) (offPre := off) (pre := [0x2D])
        hpw hn hw0 (by simp) hsign h
      simpa using hres

/-- D1's `decimalDigits 0 = literal [0x30]`. -/
theorem decimalDigits_zero :
    Zjson.Python.Dumps.decimalDigits 0 = ByteString.literal [0x30] := by
  apply ByteString.eq_of_data_toList_eq
  rw [Zjson.Python.Dumps.decimalDigits, ByteString.data_toList_literal,
    ByteString.data_toList_literal]
  unfold Zjson.Python.Dumps.decimalDigitList
  rw [Nat.toDigits_of_lt_base (by decide : (0 : Nat) < 10)]
  simp only [List.map_cons, List.map_nil]
  rw [Nat.toNat_digitChar_of_lt_ten (by decide : (0 : Nat) < 10)]
  have h0 : UInt8.ofNat (0 + 48) = 0x30 := by decide
  rw [h0]

/-- The arithmetic spelling of zero is `[0x30]`. -/
theorem decSpelling_zero : decSpelling 0 = [0x30] := by
  have h0 : (0x30 + UInt8.ofNat 0 : UInt8) = 0x30 := by decide
  rw [decSpelling_lt 0 (by decide), h0]

/-- Magnitude zero at the writer: the unsigned `writeDigits_spec` instance
writes D1's `[0x30]` with digit count one.  No positivity hypothesis remains
on the generic theorem. -/
theorem writeDigits_zero {m m' : Mem} {p : Ptr} {off : Nat}
    (hpw : p.width = 1) (hw : ∀ k, k < 21 → p.Writable m (off + k))
    (h : writeDigitsM m p off false 0 1 = some (1, m')) :
    ObservedFrom m' p off 1 [0x30] := by
  have hlen : (1 : Nat) = (decSpelling 0).length := by
    rw [decSpelling_zero]; rfl
  have h' : writeDigitsM m p off false 0 1 =
      some ((intSpelling false 0).length, m') := by
    rw [show (intSpelling false 0).length = 1 from hlen.symm]
    exact h
  have hres := writeDigits_spec (m := m) (m' := m') (p := p) (off := off)
    (negative := false) (magnitude := 0) (n := 1) hpw hlen hw h'
  simpa [intSpelling, decSpelling_zero] using hres

/-- Magnitude zero for the 32-bit writer: `[0x30]` with digit count one. -/
theorem writeDigits32_zero {m m' : Mem} {p : Ptr} {off : Nat}
    (hpw : p.width = 1) (hw : ∀ k, k < 12 → p.Writable m (off + k))
    (h : writeDigits32M m p off false 0 = some (1, m')) :
    ObservedFrom m' p off 1 [0x30] := by
  have hsp : intSpelling false 0 = decSpelling 0 := by
    unfold intSpelling; simp
  have hlen : (intSpelling false 0).length = 1 := by
    rw [hsp, decSpelling_zero]
    rfl
  have h' : writeDigits32M m p off false 0 =
      some ((intSpelling false 0).length, m') := by
    rw [hlen]
    exact h
  have hres := writeDigits32_spec (m := m) (m' := m') (p := p) (off := off)
    (negative := false) (magnitude := 0) hpw (by decide : (0 : Nat) < 2 ^ 32) hw h'
  simpa [intSpelling, decSpelling_zero] using hres

/-- The source writer called with the source's own `decimalDigitCount` estimate
refines D1's `intSpelling` at every `u64` magnitude (zero included) and sign,
conditional on `DecimalDigitCountSpec`. -/
theorem writeDigits_with_digitCount {m m' : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hw : ∀ k, k < 21 → p.Writable m (off + k))
    (hcount : DecimalDigitCountSpec)
    (h : writeDigitsM m p off negative magnitude (decimalDigitCountSrc magnitude) =
      some ((intSpelling negative magnitude).length, m')) :
    ObservedFrom m' p off (intSpelling negative magnitude).length
      (intSpelling negative magnitude) := by
  have hlen : decimalDigitCountSrc magnitude = (decSpelling magnitude).length :=
    hcount magnitude hmag
  rw [hlen] at h
  exact writeDigits_spec hpw rfl hw h

/-- Unconditional form (with `DecimalDigitCountSpec` supplied by
`decimalDigitCountSpec_holds`): the source's own integer writer, driven by its
`@clz` estimate, refines D1 for every `u64` magnitude and sign. -/
theorem writeDigits_with_digitCount_closed {m m' : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hw : ∀ k, k < 21 → p.Writable m (off + k))
    (h : writeDigitsM m p off negative magnitude (decimalDigitCountSrc magnitude) =
      some ((intSpelling negative magnitude).length, m')) :
    ObservedFrom m' p off (intSpelling negative magnitude).length
      (intSpelling negative magnitude) :=
  writeDigits_with_digitCount hpw hmag hw decimalDigitCountSpec_holds h

/-! ## Success of the writers under a reserved span -/

/-- A byte-store sequence succeeds from an explicit writable window. -/
theorem storeBytesFrom_some {m : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hw : ∀ i, i < bs.length → p.Writable m (k + i)) :
    ∃ m', storeBytesFrom m p k bs = some m' := by
  induction bs generalizing m k with
  | nil => exact ⟨m, rfl⟩
  | cons b bs ih =>
      have hk : p.Writable m k := by
        have h0 := hw 0 (by simp)
        simpa using h0
      obtain ⟨m1, hst⟩ := Ptr.writable_store (i := k) (v := b.toNat) hk
      have hrest : ∃ m2, storeBytesFrom m1 p (k + 1) bs = some m2 := by
        refine ih ?_
        intro i hi
        have hwi : p.Writable m (k + (i + 1)) := hw (i + 1) (by simp [hi])
        have hq0 : p.Writable m1 (k + (i + 1)) :=
          ⟨hwi.1, Ptr.store_preserves_bounds hst hwi.2⟩
        have heq : k + (i + 1) = k + 1 + i := by omega
        rwa [heq] at hq0
      obtain ⟨m2, hm2⟩ := hrest
      refine ⟨m2, ?_⟩
      simp only [storeBytesFrom, hst]
      exact hm2

theorem writePairM_some {m : Mem} {p : Ptr} {off i : Nat}
    (hw : ∀ k, k < 2 → p.Writable m (off + k)) :
    ∃ m', writePairM m p off i = some m' := by
  unfold writePairM
  exact storeBytesFrom_some (p := p) (k := off) (bs := pairBytes i) (by
    intro k hk
    rw [pairBytes_length] at hk
    exact hw k hk)

theorem write4PadM_some {m : Mem} {p : Ptr} {off n : Nat}
    (hw : ∀ k, k < 4 → p.Writable m (off + k)) :
    ∃ m', write4PadM m p off n = some m' := by
  unfold write4PadM
  have hfirst : ∃ m1, storeBytesFrom m p off (pairBytes (n / 100)) = some m1 := by
    refine storeBytesFrom_some ?_
    intro k hk
    rw [pairBytes_length] at hk
    exact hw k (by omega)
  obtain ⟨m1, hm1⟩ := hfirst
  have hw1 : ∀ k, k < 2 → p.Writable m1 ((off + 2) + k) := by
    intro k hk
    have hwi : p.Writable m (off + (2 + k)) := hw (2 + k) (by omega)
    have hq := writable_of_storeBytesFrom (p := p) (bs := pairBytes (n / 100)) hm1 hwi
    have heq : off + (2 + k) = off + 2 + k := by omega
    rwa [heq] at hq
  obtain ⟨m2, hm2⟩ := storeBytesFrom_some (p := p) (bs := pairBytes (n % 100))
    (k := off + 2) (by
      intro k hk
      rw [pairBytes_length] at hk
      exact hw1 k hk)
  refine ⟨m2, ?_⟩
  simp only [hm1, hm2]

theorem write4M_some {m : Mem} {p : Ptr} {off n : Nat}
    (hn : n < 10000)
    (hw : ∀ k, k < 4 → p.Writable m (off + k)) :
    ∃ m', write4M m p off n = some ((decSpelling n).length, m') := by
  unfold write4M
  by_cases h100 : n < 100
  · rw [if_pos h100]
    by_cases h10 : n < 10
    · rw [if_pos h10]
      have hlen : (decSpelling n).length = 1 := by
        rw [decSpelling_lt n h10]
        rfl
      obtain ⟨m', hm'⟩ := storeBytesFrom_some (p := p) (k := off)
        (bs := [0x30 + UInt8.ofNat n]) (by
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using hw 0 (by omega))
      refine ⟨m', ?_⟩
      simp [hm', hlen]
    · rw [if_neg h10]
      have hdec : decSpelling n = pairBytes n := decSpelling_two (by omega) h100
      have hlen : (decSpelling n).length = 2 := by
        rw [hdec]
        rfl
      obtain ⟨m', hm'⟩ := storeBytesFrom_some (p := p) (k := off)
        (bs := pairBytes n) (by
          intro i hi
          rw [pairBytes_length] at hi
          exact hw i (by omega))
      refine ⟨m', ?_⟩
      simp [hm', hlen]
  · rw [if_neg h100]
    by_cases h1000 : n < 1000
    · rw [if_pos h1000]
      have hdec : decSpelling n =
          [0x30 + UInt8.ofNat (n / 100)] ++ pairBytes (n % 100) :=
        decSpelling_three (by omega) h1000
      have hlen : (decSpelling n).length = 3 := by
        rw [hdec]
        simp [pairBytes_length]
      obtain ⟨m1, hm1⟩ := storeBytesFrom_some (p := p) (k := off)
        (bs := [0x30 + UInt8.ofNat (n / 100)]) (by
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using hw 0 (by omega))
      obtain ⟨m2, hm2⟩ := storeBytesFrom_some (p := p)
        (k := off + 1) (bs := pairBytes (n % 100)) (by
          intro i hi
          rw [pairBytes_length] at hi
          have hwi : p.Writable m (off + (1 + i)) := hw (1 + i) (by omega)
          have hq := writable_of_storeBytesFrom (p := p)
            (bs := [0x30 + UInt8.ofNat (n / 100)]) hm1 hwi
          simpa [Nat.add_assoc] using hq)
      refine ⟨m2, ?_⟩
      simp [hm1, hm2, hlen]
    · rw [if_neg h1000]
      have hdec : decSpelling n =
          pairBytes (n / 100) ++ pairBytes (n % 100) :=
        decSpelling_four (by omega) hn
      have hlen : (decSpelling n).length = 4 := by
        rw [hdec]
        simp [pairBytes_length]
      obtain ⟨m1, hm1⟩ := storeBytesFrom_some (p := p) (k := off)
        (bs := pairBytes (n / 100)) (by
          intro i hi
          rw [pairBytes_length] at hi
          exact hw i (by omega))
      obtain ⟨m2, hm2⟩ := storeBytesFrom_some (p := p)
        (k := off + 2) (bs := pairBytes (n % 100)) (by
          intro i hi
          rw [pairBytes_length] at hi
          have hwi : p.Writable m (off + (2 + i)) := hw (2 + i) (by omega)
          have hq := writable_of_storeBytesFrom (p := p)
            (bs := pairBytes (n / 100)) hm1 hwi
          simpa [Nat.add_assoc] using hq)
      refine ⟨m2, ?_⟩
      simp [hm1, hm2, hlen]

private theorem writeDigits32Body_some {m0 : Mem} {p : Ptr} {off1 signLen magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 32)
    (hw : ∀ k, k < 11 → p.Writable m0 (off1 + k)) :
    ∃ m', writeDigits32Body m0 p off1 signLen magnitude =
      some (signLen + (decSpelling magnitude).length, m') := by
  unfold writeDigits32Body
  by_cases h4 : magnitude < 10000
  · rw [if_pos h4]
    obtain ⟨m1, hm1⟩ := write4M_some (m := m0) (p := p) (off := off1)
      (n := magnitude) h4 (fun k hk => hw k (by omega))
    refine ⟨m1, ?_⟩
    simp [hm1]
  · rw [if_neg h4]
    by_cases h8 : magnitude < 100000000
    · rw [if_pos h8]
      have hle4 : (decSpelling (magnitude / 10000)).length ≤ 4 := by
        refine decSpelling_length_le_of_lt (k := 4) (by decide) ?_
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]
        omega
      obtain ⟨m1, hm1⟩ := write4M_some (m := m0) (p := p) (off := off1)
        (n := magnitude / 10000) (by omega) (fun k hk => hw k (by omega))
      have hw1 : ∀ k, k < 4 →
          p.Writable m1 ((off1 + (decSpelling (magnitude / 10000)).length) + k) := by
        intro k hk
        have hwi : p.Writable m0
            (off1 + ((decSpelling (magnitude / 10000)).length + k)) :=
          hw _ (by omega)
        have hq := write4M_writable hpw hm1 hwi
        simpa [Nat.add_assoc] using hq
      obtain ⟨m2, hm2⟩ := write4PadM_some (m := m1) (p := p)
        (off := off1 + (decSpelling (magnitude / 10000)).length)
        (n := magnitude % 10000) hw1
      have hdec := decSpelling_split_1e4 (by omega : 10000 ≤ magnitude)
      have hlen : (decSpelling magnitude).length =
          (decSpelling (magnitude / 10000)).length + 4 := by
        rw [hdec, List.length_append,
          pad4_length (Nat.mod_lt magnitude (by decide : 0 < 10000))]
      refine ⟨m2, ?_⟩
      rw [hlen]
      simp [hm1, hm2, Nat.add_assoc]
    · rw [if_neg h8]
      have hbase : 100000000 ≤ magnitude := by omega
      have hqlt : magnitude / 100000000 < 100 := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100000000)]
        have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
        omega
      by_cases hhi : magnitude / 100000000 ≥ 10
      · rw [if_pos hhi]
        obtain ⟨m1, hm1⟩ := writePairM_some (m := m0) (p := p) (off := off1)
          (i := magnitude / 100000000) (fun k hk => hw k (by omega))
        have hwAll1 : ∀ j, j < 11 → p.Writable m1 (off1 + j) := by
          intro j hj
          have hwi : p.Writable m0 (off1 + j) := hw j hj
          exact writePairM_writable hpw hm1 hwi
        have hw1 : ∀ k, k < 4 → p.Writable m1 ((off1 + 2) + k) := by
          intro k hk
          have := hwAll1 (2 + k) (by omega)
          simpa [Nat.add_assoc] using this
        obtain ⟨m2, hm2⟩ := write4PadM_some (m := m1) (p := p) (off := off1 + 2)
          (n := magnitude % 100000000 / 10000) hw1
        have hwAll2 : ∀ j, j < 11 → p.Writable m2 (off1 + j) := by
          intro j hj
          have hwi : p.Writable m1 (off1 + j) := hwAll1 j hj
          exact write4PadM_writable hpw hm2 hwi
        have hw2 : ∀ k, k < 4 → p.Writable m2 ((off1 + 2 + 4) + k) := by
          intro k hk
          have := hwAll2 (6 + k) (by omega)
          simpa [show off1 + 2 + 4 + k = off1 + (6 + k) from by omega] using this
        obtain ⟨m3, hm3⟩ := write4PadM_some (m := m2) (p := p)
          (off := off1 + 2 + 4) (n := magnitude % 10000) hw2
        have hlenq : (decSpelling (magnitude / 100000000)).length = 2 := by
          rw [decSpelling_two hhi hqlt]
          rfl
        have hmod1 : magnitude % 100000000 / 10000 < 10000 := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000),
            show (10000 : Nat) * 10000 = 100000000 from by decide]
          exact Nat.mod_lt magnitude (by decide : 0 < 100000000)
        have hlen : (decSpelling magnitude).length = 2 + 4 + 4 := by
          rw [decSpelling_split_1e8 hbase, List.length_append, List.length_append,
            hlenq, pad4_length hmod1,
            pad4_length (Nat.mod_lt magnitude (by decide : 0 < 10000))]
        refine ⟨m3, ?_⟩
        rw [hlen]
        simp [hm1, hm2, hm3, Nat.add_assoc]
      · rw [if_neg hhi]
        obtain ⟨m1, hm1⟩ := storeBytesFrom_some (p := p) (k := off1)
          (bs := [0x30 + UInt8.ofNat (magnitude / 100000000)]) (by
            intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simpa using hw 0 (by omega))
        have hwAll1 : ∀ j, j < 11 →
            p.Writable m1 (off1 + j) := by
          intro j hj
          have hwi : p.Writable m0 (off1 + j) := hw j hj
          have hq := writable_of_storeBytesFrom (p := p)
            (bs := [0x30 + UInt8.ofNat (magnitude / 100000000)]) hm1 hwi
          exact hq
        have hw1 : ∀ k, k < 4 → p.Writable m1 ((off1 + 1) + k) := by
          intro k hk
          have := hwAll1 (1 + k) (by omega)
          simpa [Nat.add_assoc] using this
        obtain ⟨m2, hm2⟩ := write4PadM_some (m := m1) (p := p) (off := off1 + 1)
          (n := magnitude % 100000000 / 10000) hw1
        have hwAll2 : ∀ j, j < 11 → p.Writable m2 (off1 + j) := by
          intro j hj
          have hwi : p.Writable m1 (off1 + j) := hwAll1 j hj
          exact write4PadM_writable hpw hm2 hwi
        have hw2 : ∀ k, k < 4 → p.Writable m2 ((off1 + 1 + 4) + k) := by
          intro k hk
          have := hwAll2 (5 + k) (by omega)
          simpa [show off1 + 1 + 4 + k = off1 + (5 + k) from by omega] using this
        obtain ⟨m3, hm3⟩ := write4PadM_some (m := m2) (p := p)
          (off := off1 + 1 + 4) (n := magnitude % 10000) hw2
        have hltq : magnitude / 100000000 < 10 := by omega
        have hlenq : (decSpelling (magnitude / 100000000)).length = 1 := by
          rw [decSpelling_lt (magnitude / 100000000) hltq]
          rfl
        have hmod1 : magnitude % 100000000 / 10000 < 10000 := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10000),
            show (10000 : Nat) * 10000 = 100000000 from by decide]
          exact Nat.mod_lt magnitude (by decide : 0 < 100000000)
        have hlen : (decSpelling magnitude).length = 1 + 4 + 4 := by
          rw [decSpelling_split_1e8 hbase, List.length_append, List.length_append,
            hlenq, pad4_length hmod1,
            pad4_length (Nat.mod_lt magnitude (by decide : 0 < 10000))]
        refine ⟨m3, ?_⟩
        rw [hlen]
        simp [hm1, hm2, hm3, Nat.add_assoc]

theorem writeDigits32M_some {m : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 32)
    (hw : ∀ k, k < 12 → p.Writable m (off + k)) :
    ∃ m', writeDigits32M m p off negative magnitude =
      some ((intSpelling negative magnitude).length, m') := by
  rw [writeDigits32M_eq_body]
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨m', hm'⟩ := writeDigits32Body_some (m0 := m) (p := p) (off1 := off)
      (signLen := 0) (magnitude := magnitude) hpw hmag (fun k hk => hw k (by omega))
    refine ⟨m', ?_⟩
    rw [hm', intSpelling_length]
    simp
  | true =>
    simp only [ite_true]
    obtain ⟨m0, hm0⟩ := storeBytesFrom_some (p := p) (k := off)
      (bs := [0x2D]) (by
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa using hw 0 (by omega))
    simp only [hm0]
    have hw0 : ∀ k, k < 11 → p.Writable m0 (off + 1 + k) := by
      intro k hk
      have hwi : p.Writable m (off + (1 + k)) := hw (1 + k) (by omega)
      have hq := writable_of_storeBytesFrom (p := p) (bs := [0x2D]) hm0 hwi
      simpa [Nat.add_assoc] using hq
    obtain ⟨m', hm'⟩ := writeDigits32Body_some (m0 := m0) (p := p) (off1 := off + 1)
      (signLen := 1) (magnitude := magnitude) hpw hmag hw0
    refine ⟨m', ?_⟩
    rw [hm', intSpelling_length]
    simp

theorem writeDigitsLoopAux_some (p : Ptr) (off : Nat) :
    ∀ (fuel x i : Nat) (m : Mem),
      (∀ k, k < i → p.Writable m (off + k)) →
      ∃ m', writeDigitsLoopAux p off fuel m x i = some m' := by
  intro fuel
  induction fuel with
  | zero => intro x i m _; exact ⟨m, rfl⟩
  | succ fuel ih =>
      intro x i m hw
      unfold writeDigitsLoopAux
      by_cases h2 : 2 ≤ i
      · rw [if_pos h2]
        have hpair : ∀ k, k < (pairBytes (x % 100)).length →
            p.Writable m ((off + i - 2) + k) := by
          intro k hk
          rw [pairBytes_length] at hk
          have heq : (off + i - 2) + k = off + (i - 2 + k) := by omega
          rw [heq]
          exact hw (i - 2 + k) (by omega)
        obtain ⟨m1, hm1⟩ := storeBytesFrom_some (p := p)
          (k := off + i - 2) (bs := pairBytes (x % 100)) hpair
        rw [hm1]
        have hw1 : ∀ k, k < i - 2 → p.Writable m1 (off + k) := by
          intro k hk
          have hwin := writable_window_of_storeBytesFrom (p := p) (q := p)
            (bs := pairBytes (x % 100)) (k := off + i - 2) (n := i) (base := off) hm1
            (fun j hj => hw j hj)
          exact hwin k (by omega)
        exact ih (x / 100) (i - 2) m1 hw1
      · rw [if_neg h2]
        by_cases h1 : i = 1
        · rw [if_pos h1]
          have hw0 : p.Writable m off := by simpa using hw 0 (by omega)
          obtain ⟨m', hm'⟩ := storeBytesFrom_some (p := p) (k := off)
            (bs := [0x30 + UInt8.ofNat x]) (by
              intro k hk
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0
              simpa using hw0)
          exact ⟨m', by simp [hm']⟩
        · rw [if_neg h1]
          exact ⟨m, rfl⟩

private theorem writeDigitsBody_large_some {m0 : Mem} {p : Ptr}
    {off1 signLen magnitude n : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hge : 100000000 ≤ magnitude) (hn : n = decimalDigitCountSrc magnitude)
    (hw : ∀ k, k < 20 → p.Writable m0 (off1 + k)) :
    ∃ m', writeDigitsBody m0 p off1 signLen magnitude n =
      some (signLen + n, m') := by
  have hlen : n = (decSpelling magnitude).length := by
    rw [hn]
    exact decimalDigitCountSpec_holds magnitude hmag
  have hnle : n ≤ 20 := by
    rw [hlen]
    exact decSpelling_length_le_of_lt (k := 20) (by decide)
      (by
        have hpow : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
        omega)
  unfold writeDigitsBody
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨m', hm'⟩ := writeDigitsLoopAux_some p off1 (n / 2 + 1) magnitude n m0
    (fun k hk => hw k (by omega))
  refine ⟨m', ?_⟩
  simp [writeDigitsLoop, hm']

theorem writeDigitsM_large_some {m : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hge : 100000000 ≤ magnitude)
    (hw : ∀ k, k < 21 → p.Writable m (off + k)) :
    ∃ m', writeDigitsM m p off negative magnitude
        (decimalDigitCountSrc magnitude) =
      some ((intSpelling negative magnitude).length, m') := by
  rw [writeDigitsM_eq_body]
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨m', hm'⟩ := writeDigitsBody_large_some (m0 := m) (p := p) (off1 := off)
      (signLen := 0) (magnitude := magnitude) (n := decimalDigitCountSrc magnitude)
      hpw hmag hge rfl (fun k hk => hw k (by omega))
    refine ⟨m', ?_⟩
    rw [hm', intSpelling_length, decimalDigitCountSpec_holds magnitude hmag]
    simp
  | true =>
    simp only [ite_true]
    obtain ⟨m0, hm0⟩ := storeBytesFrom_some (p := p) (k := off)
      (bs := [0x2D]) (by
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa using hw 0 (by omega))
    simp only [hm0]
    have hw0 : ∀ k, k < 20 → p.Writable m0 (off + 1 + k) := by
      intro k hk
      have hwi : p.Writable m (off + (1 + k)) := hw (1 + k) (by omega)
      have hq := writable_of_storeBytesFrom (p := p) (bs := [0x2D]) hm0 hwi
      simpa [Nat.add_assoc] using hq
    obtain ⟨m', hm'⟩ := writeDigitsBody_large_some (m0 := m0) (p := p) (off1 := off + 1)
      (signLen := 1) (magnitude := magnitude) (n := decimalDigitCountSrc magnitude)
      hpw hmag hge rfl hw0
    refine ⟨m', ?_⟩
    rw [hm', intSpelling_length, decimalDigitCountSpec_holds magnitude hmag]
    simp

/-! ## Non-vacuity witnesses -/

/-- The `-0` spelling never arises, and the source's spelling of zero is a single
digit byte (the D1 `Nat.toDigits 10 0 = ['0']` convention). -/
theorem witness_decSpelling_zero : decSpelling 0 = [0x30] := by
  rw [decSpelling_lt 0 (by decide)]
  decide

theorem witness_decSpelling_42 : decSpelling 42 = [0x34, 0x32] := by
  rw [decSpelling_mul_ten_add (q := 4) (r := 2) (by decide) (by decide),
    decSpelling_lt 4 (by decide)]
  decide

theorem witness_pairBytes_42 : pairBytes 42 = [0x34, 0x32] := by decide

theorem witness_decDigitsLut_row_42 :
    [decDigitsLut 84, decDigitsLut 85] = [0x34, 0x32] := by
  have := (decDigitsLut_pair (by decide : (42 : Nat) < 100)).2
  rw [show (42 : Nat) * 2 = 84 from rfl, show (42 : Nat) * 2 + 1 = 85 from rfl] at this
  rw [this, witness_pairBytes_42]

theorem witness_pad4_5 : pad4 5 = [0x30, 0x30, 0x30, 0x35] := by
  rw [pad4_eq_pair_pair (by decide : 5 < 10000)]
  decide

theorem witness_intSpelling_neg42 : intSpelling true 42 = [0x2D, 0x34, 0x32] := by
  unfold intSpelling
  rw [witness_decSpelling_42]
  decide

theorem witness_decSpelling_1234567890_length :
    (decSpelling 1234567890).length = 10 := by
  rw [decSpelling_mul_ten_add (q := 123456789) (r := 0) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 12345678) (r := 9) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 1234567) (r := 8) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 123456) (r := 7) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 12345) (r := 6) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 1234) (r := 5) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 123) (r := 4) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 12) (r := 3) (by decide) (by decide)]
  rw [decSpelling_mul_ten_add (q := 1) (r := 2) (by decide) (by decide)]
  rw [decSpelling_lt 1 (by decide)]
  simp

/-- The concrete memory the writers' witnesses run against: one 64-byte
allocation, a byte view with 64 writable bytes. -/
def witnessMem : Mem := (Mem.empty.alloc 64 .zig).2

def witnessPtr : Ptr := (Mem.empty.alloc 64 .zig).1

theorem witnessPtr_width : witnessPtr.width = 1 :=
  Mem.alloc_ptr_width Mem.empty 64 .zig

theorem witnessPtr_writable {k : Nat} (hk : k < 64) : witnessPtr.Writable witnessMem k := by
  refine ⟨Mem.alloc_ptr_not_const Mem.empty 64 .zig, ?_⟩
  obtain ⟨c, hc, hgen, hext⟩ := Mem.alloc_cell Mem.empty 64 .zig
  refine ⟨c, hc, hgen, ?_⟩
  have hoff : witnessPtr.offset = 0 := Mem.alloc_ptr_offset Mem.empty 64 .zig
  have hw : witnessPtr.width = 1 := witnessPtr_width
  rw [hoff, hw, hext]
  omega

/-- Every premise of `writePair_spec` is inhabited at `index = 42`. -/
theorem witness_writePair_applies {m' : Mem}
    (h : writePairM witnessMem witnessPtr 0 42 = some m') :
    ObservedFrom m' witnessPtr 0 2 (pairBytes 42) :=
  writePair_spec witnessPtr_width (by decide) (by decide)
    (fun k hk => witnessPtr_writable (by omega)) h

/-- Every premise of `write4_spec` is inhabited at `n = 42`. -/
theorem witness_write4_applies {m' : Mem}
    (h : write4M witnessMem witnessPtr 0 42 = some ((decSpelling 42).length, m')) :
    ObservedFrom m' witnessPtr 0 (decSpelling 42).length (decSpelling 42) :=
  write4_spec witnessPtr_width (by decide)
    (fun k hk => witnessPtr_writable (by omega)) h

/-- Every premise of `write4Pad_spec` is inhabited at `n = 5`. -/
theorem witness_write4Pad_applies {m' : Mem}
    (h : write4PadM witnessMem witnessPtr 0 5 = some m') :
    ObservedFrom m' witnessPtr 0 4 (pad4 5) :=
  write4Pad_spec witnessPtr_width (by decide)
    (fun k hk => witnessPtr_writable (by omega)) h

/-- Every premise of `writeDigits32_spec` is inhabited at `±42`. -/
theorem witness_writeDigits32_applies {negative : Bool} {m' : Mem}
    (h : writeDigits32M witnessMem witnessPtr 0 negative 42 =
      some ((intSpelling negative 42).length, m')) :
    ObservedFrom m' witnessPtr 0 (intSpelling negative 42).length
      (intSpelling negative 42) :=
  writeDigits32_spec witnessPtr_width (by decide)
    (fun k hk => witnessPtr_writable (by omega)) h

/-- Every premise of `writeDigits_spec` is inhabited at `±42` with digit count
two. -/
theorem witness_writeDigits_applies {negative : Bool} {m' : Mem}
    (h : writeDigitsM witnessMem witnessPtr 0 negative 42 2 =
      some ((intSpelling negative 42).length, m')) :
    ObservedFrom m' witnessPtr 0 (intSpelling negative 42).length
      (intSpelling negative 42) := by
  have hlen : (2 : Nat) = (decSpelling 42).length := by rw [witness_decSpelling_42]; rfl
  exact writeDigits_spec witnessPtr_width hlen
    (fun k hk => witnessPtr_writable (by omega)) h

/-- `writeDigits_spec` applies at magnitude zero with the witness memory. -/
theorem witness_writeDigits_zero_applies {m' : Mem}
    (h : writeDigitsM witnessMem witnessPtr 0 false 0 1 =
      some ((intSpelling false 0).length, m')) :
    ObservedFrom m' witnessPtr 0 (intSpelling false 0).length
      (intSpelling false 0) :=
  writeDigits_spec witnessPtr_width
    (by rw [decSpelling_zero]; rfl)
    (fun k hk => witnessPtr_writable (by omega)) h

/-- `writeDigits32_spec` applies at magnitude zero with the witness memory. -/
theorem witness_writeDigits32_zero_applies {m' : Mem}
    (h : writeDigits32M witnessMem witnessPtr 0 false 0 =
      some ((intSpelling false 0).length, m')) :
    ObservedFrom m' witnessPtr 0 (intSpelling false 0).length
      (intSpelling false 0) :=
  writeDigits32_spec witnessPtr_width (by decide : (0 : Nat) < 2 ^ 32)
    (fun k hk => witnessPtr_writable (by omega)) h

#print axioms pow10Src_eq_range
#print axioms pow10SrcAt_eq
#print axioms shiftRight_12
#print axioms le_or_one
#print axioms getD_map_range
#print axioms log2_one
#print axioms estimate_lower_all
#print axioms estimate_upper_all
#print axioms estimate_lower
#print axioms estimate_upper
#print axioms decimalDigitCountSrc_zero
#print axioms decimalDigitCountSrc_eq_of_pos
#print axioms decimalDigitCountSpec_holds
#print axioms decimalDigits_zero
#print axioms decSpelling_zero
#print axioms writeDigits_zero
#print axioms writeDigits32_zero
#print axioms writeDigits_with_digitCount
#print axioms writeDigits_with_digitCount_closed
#print axioms storeBytesFrom_some
#print axioms writePairM_some
#print axioms write4M_some
#print axioms write4PadM_some
#print axioms writeDigits32Body_some
#print axioms writeDigits32M_some
#print axioms writeDigitsLoopAux_some
#print axioms writeDigitsBody_large_some
#print axioms writeDigitsM_large_some
#print axioms witness_writeDigits_zero_applies
#print axioms witness_writeDigits32_zero_applies
#print axioms decSpelling_lt
#print axioms decSpelling_ge
#print axioms ofNat_add_48
#print axioms decSpelling_mul_ten_add
#print axioms decimalDigitList_step
#print axioms decSpelling_eq_decimalDigitList
#print axioms decSpelling_spec
#print axioms decSpelling_length_spec
#print axioms decSpelling_length_le_iff
#print axioms decSpelling_length_le_of_lt
#print axioms decSpelling_length_eq_iff
#print axioms decSpelling_length_of_bounds
#print axioms intSpelling_length
#print axioms intSpelling_nonempty
#print axioms intSpelling_eq_intText
#print axioms decDigitsLut_pair
#print axioms pairBytes_eq_decSpelling
#print axioms pairBytes_length
#print axioms singleton_length
#print axioms observedFrom_concat
#print axioms observedFrom_concat_len
#print axioms observed_concat_of_len
#print axioms observedFrom_store
#print axioms observedFrom_prepend
#print axioms observedFrom_append_store
#print axioms writable_of_storeBytesFrom
#print axioms writable_window_of_storeBytesFrom
#print axioms observedFrom_single
#print axioms observedFrom_pair
#print axioms writePair_spec
#print axioms writePairM_writable
#print axioms writePairM_frame
#print axioms decSpelling_pair_tail
#print axioms decSpelling_two
#print axioms decSpelling_three
#print axioms decSpelling_four
#print axioms decSpelling_five
#print axioms decSpelling_six
#print axioms decSpelling_seven
#print axioms decSpelling_eight
#print axioms write4_spec
#print axioms write4M_writable
#print axioms write4M_frame
#print axioms pad4_eq_pair_pair
#print axioms pad4_length
#print axioms write4Pad_spec
#print axioms write4PadM_writable
#print axioms write4PadM_frame
#print axioms decSpelling_split_1e4
#print axioms decSpelling_split_1e8
#print axioms writeDigits32Body_spec
#print axioms writeDigits32_spec
#print axioms writePairM_stable
#print axioms write4M_stable
#print axioms write4PadM_stable
#print axioms storeBytesFrom_obs
#print axioms observedFrom_store_any
#print axioms observedFrom_single_any
#print axioms observedFrom_pair_any
#print axioms sub_two_div_two
#print axioms loop_step_digits
#print axioms writeDigitsLoopAux_spec
#print axioms writeDigitsLoop_spec
#print axioms writeDigitsBody_spec
#print axioms writeDigits_spec
#print axioms witness_decSpelling_zero
#print axioms witness_decSpelling_42
#print axioms witness_pairBytes_42
#print axioms witness_decDigitsLut_row_42
#print axioms witness_pad4_5
#print axioms witness_intSpelling_neg42
#print axioms witness_decSpelling_1234567890_length
#print axioms witnessPtr_width
#print axioms witnessPtr_writable
#print axioms witness_writePair_applies
#print axioms witness_write4_applies
#print axioms witness_write4Pad_applies
#print axioms witness_writeDigits32_applies
#print axioms witness_writeDigits_applies

end Zjson.Theory.ZigSubset.Encoder
