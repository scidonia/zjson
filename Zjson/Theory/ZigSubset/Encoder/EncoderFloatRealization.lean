/-
Source-level model and realization boundary for the shipped encoder's float
text, pinning Zig 0.17.1 `lib/zig/std/fmt/float.zig` (sha256
`f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c`) and the
concrete f64 primitive obligations behind `roundToInteger` / `writeShortFloat`
(`python/src/zigolean_dumps.zig`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`).

The module closes every part of the renderer boundary that is a pure source or
formatting fact:

* `render` -> `formatScientific` with default (null) precision writes exactly
  `keyMantissaBytes sign mantissa` followed by `e` and the unpadded signed
  decimal exponent (no plus, `0e0` / `-0e0` for both zeros, and `nan`/`inf`
  only on the special exponent).  The full scientific output for an f64
  decimal is a `ZigScientificSpelling` and fits within `min_buffer_size = 53`
  and the encoder's 64-byte temporary buffer when the mantissa and exponent
  are within the pinned f64 decimal range.
* `binaryToDecimal`'s decode, interval step and Step-4 shortest/trailing-zero
  loop and shortest-decimal tie-to-even rule are modeled as source relations
  over the pinned backend operations.  The Step-4 control and its retained
  digit/rounding facts are proved for terminating runs (only the trailing-zero
  loop relation carries its positive-`vm` progress side condition).  The
  `backend_shape`'s `mulShift_lt` field (the pinned backend's `mulShift`
  returns `u64`, proved for the concrete model by `zigMulShift64_lt`) bounds
  every interval endpoint and, through the total Step-4 loop bound, the
  removed-digit count by 40.  The binary64 exponent-field range and the pinned
  base-10 logarithm estimates bound the Step-3 decimal exponent, so every
  finite decoded exponent lies in `[-2000, 2040]` and never equals the special
  exponent; the normalized exponent is in range once the selected mantissa is
  below `10^17`.  The pinned table interval arithmetic (including the table
  lower bounds giving positive Step-3 trailing-flagged `vm` endpoints), the
  selected mantissa bound and the `DecimalModel` round trip remain named wall
  facts; the Step-4 shortest loop preserves positive `vm` on trailing-flagged
  states, so the trailing-loop control is unconditional once the entry
  endpoint is positive.
* The concrete `roundToInteger` and `writeShortFloat` branch models over a
  primitive operation record coincide with the pinned `EncoderFloatSearchSource`
  branch model when the primitive wall holds, so the primitive obligation is
  reduced to the named machine/IEEE-754 lowering wall rather than a new
  assumption about the branch shape.

`ZigFloatRealizationWall` carries the still-open facts (alongside the supplied
renderer identities and policies): the pinned Ryu backend table/interval
correctness (including the table lower bounds giving positive Step-3
trailing-flagged `vm` endpoints), the selected mantissa bound and DecimalModel
round trip, the short-form observation bridge, the X3 compiler lowering
between Zig f64 operations/literals and Lean's `Float.Model`, and Lean
`Float.round`'s opacity.  The concrete `roundToInteger` source is realized
over the Lean primitive record
(`zigRoundToIntegerFromOps_lean_realization`), the Step-4 shortest loop
preserves positive trailing-`vm` (`zigFloatRealization_trailing_vm_positive`),
the zero/below-minimum short-form observations are matched, and the finite
Float/Model bit-field absence of exponent 2047 is proved
(`float_ofBits_ieeeExponent_ne_2047`).  Existing statements in
`EncoderFloatBoundary`, `EncoderFloatSource`, `EncoderFloatKeySource` and
`EncoderFloatSearchSource` are unchanged.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatKeySource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSearchSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open Float.Model
open Float.Model.UnpackedFloat

/-! ## Pinned Zig 0.17.1 float.zig slices -/

/-- One pinned slice of the Zig 0.17.1 scientific float source. -/
structure ZigFloatSourceSlice where
  symbol : String
  startLine : Nat
  endLine : Nat
  lineAnchor : String
deriving Repr, DecidableEq

/-- The pinned slices of `std.fmt.float` used by the scientific renderer and
its Ryu Step-4/formatting helpers, at exact line ranges in the source whose
sha256 is `zigFloatSourceSha256`. -/
def zigFloatRyuSlices : List ZigFloatSourceSlice :=
  [ { symbol := "std.fmt.float.render"
      startLine := 55
      endLine := 80
      lineAnchor := "pub fn render(buf: []u8, value: anytype, options: Options) Error![]const u8 {" },
    { symbol := "std.fmt.float.copySpecialStr"
      startLine := 91
      endLine := 102
      lineAnchor := "fn copySpecialStr(buf: []u8, f: anytype) []const u8 {" },
    { symbol := "std.fmt.float.writeDecimal"
      startLine := 104
      endLine := 120
      lineAnchor := "fn writeDecimal(buf: []u8, value: anytype, count: usize) void {" },
    { symbol := "std.fmt.float.isPowerOf10"
      startLine := 122
      endLine := 128
      lineAnchor := "fn isPowerOf10(n_: u128) bool {" },
    { symbol := "std.fmt.float.round"
      startLine := 137
      endLine := 185
      lineAnchor := "fn round(comptime T: type, f: FloatDecimal(T), mode: RoundMode, precision: usize) FloatDecimal(T) {" },
    { symbol := "std.fmt.float.formatScientific"
      startLine := 195
      endLine := 259
      lineAnchor := "pub fn formatScientific(comptime T: type, buf: []u8, f_: FloatDecimal(T), precision: ?usize) Error![]const u8 {" },
    { symbol := "std.fmt.float.binaryToDecimal"
      startLine := 361
      endLine := 496
      lineAnchor := "pub fn binaryToDecimal(comptime T: type, bits: T, mantissa_bits: std.math.Log2Int(T), exponent_bits: u5, explicit_leading_bit: bool, comptime tables: anytype) FloatDecimal(T) {" },
    { symbol := "std.fmt.float.decimalLength"
      startLine := 498
      endLine := 532
      lineAnchor := "fn decimalLength(v: anytype) u32 {" },
    { symbol := "std.fmt.float.log10Pow2"
      startLine := 535
      endLine := 538
      lineAnchor := "fn log10Pow2(e: u32) u32 {" },
    { symbol := "std.fmt.float.log10Pow5"
      startLine := 541
      endLine := 544
      lineAnchor := "fn log10Pow5(e: u32) u32 {" },
    { symbol := "std.fmt.float.pow5Bits"
      startLine := 547
      endLine := 550
      lineAnchor := "fn pow5Bits(e: u32) u32 {" },
    { symbol := "std.fmt.float.pow5Factor"
      startLine := 552
      endLine := 562
      lineAnchor := "fn pow5Factor(value_: anytype) u32 {" },
    { symbol := "std.fmt.float.multipleOfPowerOf5"
      startLine := 564
      endLine := 568
      lineAnchor := "fn multipleOfPowerOf5(value: anytype, p: u32) bool {" },
    { symbol := "std.fmt.float.multipleOfPowerOf2"
      startLine := 570
      endLine := 574
      lineAnchor := "fn multipleOfPowerOf2(value: anytype, p: u32) bool {" },
    { symbol := "std.fmt.float.mulShift64"
      startLine := 677
      endLine := 688
      lineAnchor := "fn mulShift64(m: u64, mul: *const [2]u64, j: u32) u64 {" },
    { symbol := "std.fmt.float.Backend64_TablesFull"
      startLine := 690
      endLine := 707
      lineAnchor := "pub const Backend64_TablesFull = struct {" },
    { symbol := "std.fmt.float.Backend64_TablesSmall"
      startLine := 709
      endLine := 754
      lineAnchor := "pub const Backend64_TablesSmall = struct {" } ]

/-- The pinned Zig scientific float source is 0.17.1 at the exact 64-character
digest, and every pinned slice is ordered and nonempty. -/
theorem zigFloatRyuSlices_shape :
    zigFloatSourceVersion = "0.17.1" ∧
      zigFloatSourcePath = "lib/zig/std/fmt/float.zig" ∧
      zigFloatSourceSha256.length = 64 ∧
      zigFloatRyuSlices.length = 17 ∧
      zigFloatRyuSlices.all (fun s =>
        decide (0 < s.startLine) && decide (s.startLine ≤ s.endLine) &&
          !s.symbol.isEmpty && !s.lineAnchor.isEmpty) = true := by
  decide

/-- Exact text of the pinned `std.fmt.float.formatScientific` slice
(`lib/zig/std/fmt/float.zig:195-259`),
sha256 `0a4db074714b3449fcaed9dd0bdbfad8ea70bbd5192b1384fc4a1ac209b6e8ea`. -/
def formatScientificSourceText : String :=
  "pub fn formatScientific(comptime T: type, buf: []u8, f_: FloatDecimal(T), precision: ?usize) Error![]const u8 {\n" ++
  "    std.debug.assert(buf.len >= min_buffer_size);\n" ++
  "    var f = f_;\n" ++
  "\n" ++
  "    if (f.exponent == special_exponent) {\n" ++
  "        return copySpecialStr(buf, f);\n" ++
  "    }\n" ++
  "\n" ++
  "    if (precision) |prec| {\n" ++
  "        f = round(T, f, .scientific, prec);\n" ++
  "    }\n" ++
  "\n" ++
  "    var output = f.mantissa;\n" ++
  "    const olength = decimalLength(output);\n" ++
  "\n" ++
  "    if (precision) |prec| {\n" ++
  "        // fixed bound: sign(1) + leading_digit(1) + point(1) + exp_sign(1) + exp_max(4)\n" ++
  "        const req_bytes = 8 + prec;\n" ++
  "        if (buf.len < req_bytes) {\n" ++
  "            return error.BufferTooSmall;\n" ++
  "        }\n" ++
  "    }\n" ++
  "\n" ++
  "    // Step 5: Print the scientific representation\n" ++
  "    var index: usize = 0;\n" ++
  "    if (f.sign) {\n" ++
  "        buf[index] = '-';\n" ++
  "        index += 1;\n" ++
  "    }\n" ++
  "\n" ++
  "    // 1.12345\n" ++
  "    writeDecimal(buf[index + 2 ..], &output, olength - 1);\n" ++
  "    buf[index] = '0' + @as(u8, @intCast(output % 10));\n" ++
  "    buf[index + 1] = '.';\n" ++
  "    index += 2;\n" ++
  "    const dp_index = index;\n" ++
  "    if (olength > 1) index += olength - 1 else index -= 1;\n" ++
  "\n" ++
  "    if (precision) |prec| {\n" ++
  "        index += @intFromBool(olength == 1);\n" ++
  "        if (prec > olength - 1) {\n" ++
  "            const len = prec - (olength - 1);\n" ++
  "            @memset(buf[index..][0..len], '0');\n" ++
  "            index += len;\n" ++
  "        } else {\n" ++
  "            index = dp_index + prec - @intFromBool(prec == 0);\n" ++
  "        }\n" ++
  "    }\n" ++
  "\n" ++
  "    // e100\n" ++
  "    buf[index] = 'e';\n" ++
  "    index += 1;\n" ++
  "    var exp = f.exponent + @as(i32, @intCast(olength)) - 1;\n" ++
  "    if (exp < 0) {\n" ++
  "        buf[index] = '-';\n" ++
  "        index += 1;\n" ++
  "        exp = -exp;\n" ++
  "    }\n" ++
  "    var uexp: u32 = @intCast(exp);\n" ++
  "    const elength = decimalLength(uexp);\n" ++
  "    writeDecimal(buf[index..], &uexp, elength);\n" ++
  "    index += elength;\n" ++
  "\n" ++
  "    return buf[0..index];\n" ++
  "}\n"

def formatScientificSha256 : String :=
  "0a4db074714b3449fcaed9dd0bdbfad8ea70bbd5192b1384fc4a1ac209b6e8ea"

theorem formatScientific_pin_shape :
    formatScientificSourceText.length > 0 ∧ formatScientificSha256.length = 64 := by
  constructor
  · unfold formatScientificSourceText
    simp only [String.length_append]
    have h1 : ("pub fn formatScientific(comptime T: type, buf: []u8, f_: FloatDecimal(T), precision: ?usize) Error![]const u8 {\n").length > 0 := by decide
    omega
  · decide

/-- The pinned source constants used by the rendering model. -/
def zigSpecialExponent : Int := 0x7fffffff
def zigMinBufferSize : Nat := 53
def zigFloatBufferSize : Nat := 64
def zigMantissaLimit : Nat := 100000000000000000

/-! ## `decimalLength` and `writeDecimal` -/

/-- The source `decimalLength` if-chain for 32/64-bit integers. -/
def zigDecimalLength (v : Nat) : Nat :=
  if 10000000000000000 ≤ v then 17
  else if 1000000000000000 ≤ v then 16
  else if 100000000000000 ≤ v then 15
  else if 10000000000000 ≤ v then 14
  else if 1000000000000 ≤ v then 13
  else if 100000000000 ≤ v then 12
  else if 10000000000 ≤ v then 11
  else if 1000000000 ≤ v then 10
  else if 100000000 ≤ v then 9
  else if 10000000 ≤ v then 8
  else if 1000000 ≤ v then 7
  else if 100000 ≤ v then 6
  else if 10000 ≤ v then 5
  else if 1000 ≤ v then 4
  else if 100 ≤ v then 3
  else if 10 ≤ v then 2
  else 1

private theorem digitCount_eq_of_bounds {v k : Nat}
    (hlo : 10 ^ (k - 1) ≤ v) (hhi : v < 10 ^ k) (hk : 0 < k) :
    digitCount v = k := by
  have hv : 0 < v := by
    have : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [digitCount, ← decSpelling_eq_decimalDigitList]
  exact (decSpelling_length_eq_iff hv hk).mpr ⟨hlo, hhi⟩

/-- Any value below the source's `100000000000000000` assertion has at most
seventeen decimal digits. -/
private theorem digitCount_le_of_lt_1e17 {v : Nat}
    (hv : v < 100000000000000000) : digitCount v ≤ 17 := by
  by_cases h0 : v = 0
  · subst h0
    have hd : digitCount 0 = 1 := by
      rw [digitCount, ← decSpelling_eq_decimalDigitList,
        decSpelling_lt 0 (by decide)]
      simp
    omega
  · have hpos : 0 < v := Nat.pos_of_ne_zero h0
    have hlen : (decSpelling v).length ≤ 17 :=
      (decSpelling_length_le_iff hpos (by decide)).mpr hv
    have hdig : digitCount v = (decSpelling v).length := by
      rw [digitCount, ← decSpelling_eq_decimalDigitList]
    omega

/-- For every value below the source's `100000000000000000` assertion,
`decimalLength` returns the digit count of the decimal spelling. -/
theorem zigDecimalLength_eq_digitCount {v : Nat}
    (hv : v < 100000000000000000) :
    zigDecimalLength v = digitCount v := by
  by_cases h16 : 10000000000000000 ≤ v
  · simp only [zigDecimalLength, if_pos h16]
    exact (digitCount_eq_of_bounds (v := v) (k := 17)
      (by omega) (by omega) (by decide)).symm
  · have hv16 : v < 10000000000000000 := by omega
    by_cases h15 : 1000000000000000 ≤ v
    · simp only [zigDecimalLength, if_neg h16, if_pos h15]
      exact (digitCount_eq_of_bounds (v := v) (k := 16)
        (by omega) (by omega) (by decide)).symm
    · have hv15 : v < 1000000000000000 := by omega
      by_cases h14 : 100000000000000 ≤ v
      · simp only [zigDecimalLength, if_neg h16, if_neg h15, if_pos h14]
        exact (digitCount_eq_of_bounds (v := v) (k := 15)
          (by omega) (by omega) (by decide)).symm
      · have hv14 : v < 100000000000000 := by omega
        by_cases h13 : 10000000000000 ≤ v
        · simp only [zigDecimalLength, if_neg h16, if_neg h15,
            if_neg h14, if_pos h13]
          exact (digitCount_eq_of_bounds (v := v) (k := 14)
            (by omega) (by omega) (by decide)).symm
        · have hv13 : v < 10000000000000 := by omega
          by_cases h12 : 1000000000000 ≤ v
          · simp only [zigDecimalLength, if_neg h16, if_neg h15,
              if_neg h14, if_neg h13, if_pos h12]
            exact (digitCount_eq_of_bounds (v := v) (k := 13)
              (by omega) (by omega) (by decide)).symm
          · have hv12 : v < 1000000000000 := by omega
            by_cases h11 : 100000000000 ≤ v
            · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                if_neg h14, if_neg h13, if_neg h12, if_pos h11]
              exact (digitCount_eq_of_bounds (v := v) (k := 12)
                (by omega) (by omega) (by decide)).symm
            · have hv11 : v < 100000000000 := by omega
              by_cases h10 : 10000000000 ≤ v
              · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                  if_neg h14, if_neg h13, if_neg h12, if_neg h11, if_pos h10]
                exact (digitCount_eq_of_bounds (v := v) (k := 11)
                  (by omega) (by omega) (by decide)).symm
              · have hv10 : v < 10000000000 := by omega
                by_cases h9 : 1000000000 ≤ v
                · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                    if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                    if_neg h10, if_pos h9]
                  exact (digitCount_eq_of_bounds (v := v) (k := 10)
                    (by omega) (by omega) (by decide)).symm
                · have hv9 : v < 1000000000 := by omega
                  by_cases h8 : 100000000 ≤ v
                  · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                      if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                      if_neg h10, if_neg h9, if_pos h8]
                    exact (digitCount_eq_of_bounds (v := v) (k := 9)
                      (by omega) (by omega) (by decide)).symm
                  · have hv8 : v < 100000000 := by omega
                    by_cases h7 : 10000000 ≤ v
                    · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                        if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                        if_neg h10, if_neg h9, if_neg h8, if_pos h7]
                      exact (digitCount_eq_of_bounds (v := v) (k := 8)
                        (by omega) (by omega) (by decide)).symm
                    · have hv7 : v < 10000000 := by omega
                      by_cases h6 : 1000000 ≤ v
                      · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                          if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                          if_neg h10, if_neg h9, if_neg h8, if_neg h7,
                          if_pos h6]
                        exact (digitCount_eq_of_bounds (v := v) (k := 7)
                          (by omega) (by omega) (by decide)).symm
                      · have hv6 : v < 1000000 := by omega
                        by_cases h5 : 100000 ≤ v
                        · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                            if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                            if_neg h10, if_neg h9, if_neg h8, if_neg h7,
                            if_neg h6, if_pos h5]
                          exact (digitCount_eq_of_bounds (v := v) (k := 6)
                            (by omega) (by omega) (by decide)).symm
                        · have hv5 : v < 100000 := by omega
                          by_cases h4 : 10000 ≤ v
                          · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                              if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                              if_neg h10, if_neg h9, if_neg h8, if_neg h7,
                              if_neg h6, if_neg h5, if_pos h4]
                            exact (digitCount_eq_of_bounds (v := v) (k := 5)
                              (by omega) (by omega) (by decide)).symm
                          · have hv4 : v < 10000 := by omega
                            by_cases h3 : 1000 ≤ v
                            · simp only [zigDecimalLength, if_neg h16, if_neg h15,
                                if_neg h14, if_neg h13, if_neg h12, if_neg h11,
                                if_neg h10, if_neg h9, if_neg h8, if_neg h7,
                                if_neg h6, if_neg h5, if_neg h4, if_pos h3]
                              exact (digitCount_eq_of_bounds (v := v) (k := 4)
                                (by omega) (by omega) (by decide)).symm
                            · have hv3 : v < 1000 := by omega
                              by_cases h2 : 100 ≤ v
                              · simp only [zigDecimalLength, if_neg h16,
                                  if_neg h15, if_neg h14, if_neg h13,
                                  if_neg h12, if_neg h11, if_neg h10,
                                  if_neg h9, if_neg h8, if_neg h7, if_neg h6,
                                  if_neg h5, if_neg h4, if_neg h3, if_pos h2]
                                exact (digitCount_eq_of_bounds (v := v) (k := 3)
                                  (by omega) (by omega) (by decide)).symm
                              · have hv2 : v < 100 := by omega
                                by_cases h1 : 10 ≤ v
                                · simp only [zigDecimalLength, if_neg h16,
                                    if_neg h15, if_neg h14, if_neg h13,
                                    if_neg h12, if_neg h11, if_neg h10,
                                    if_neg h9, if_neg h8, if_neg h7, if_neg h6,
                                    if_neg h5, if_neg h4, if_neg h3, if_neg h2,
                                    if_pos h1]
                                  exact (digitCount_eq_of_bounds (v := v) (k := 2)
                                    (by omega) (by omega) (by decide)).symm
                                · by_cases hv0 : v = 0
                                  · subst hv0
                                    have h0 : zigDecimalLength 0 = 1 := by decide
                                    have hd0 : digitCount 0 = 1 := by
                                      rw [digitCount,
                                        ← decSpelling_eq_decimalDigitList,
                                        decSpelling_lt 0 (by decide)]
                                      simp
                                    rw [h0, hd0]
                                  · have hvpos : 0 < v := by omega
                                    simp only [zigDecimalLength, if_neg h16,
                                      if_neg h15, if_neg h14, if_neg h13,
                                      if_neg h12, if_neg h11, if_neg h10,
                                      if_neg h9, if_neg h8, if_neg h7, if_neg h6,
                                      if_neg h5, if_neg h4, if_neg h3, if_neg h2,
                                      if_neg h1]
                                    exact (digitCount_eq_of_bounds (v := v) (k := 1)
                                      (by omega) (by omega) (by decide)).symm

/-- The source `writeDecimal` writes the low `count` decimal digits of `value`
from most to least significant, dividing the value by ten once per digit. -/
def zigWriteDecimal (value count : Nat) : List UInt8 :=
  match count with
  | 0 => []
  | n + 1 =>
      zigWriteDecimal (value / 10) n ++ [0x30 + UInt8.ofNat (value % 10)]

theorem zigWriteDecimal_length (value count : Nat) :
    (zigWriteDecimal value count).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ n ih =>
      simp [zigWriteDecimal, ih]

/-- `zigWriteDecimal` is the suffix of the decimal spelling obtained by
dropping all but its low `count` digits, with leading zero padding. -/
theorem zigWriteDecimal_eq_drop (value count : Nat)
    (hcount : count ≤ digitCount value) :
    zigWriteDecimal value count =
      (decSpelling value).drop (digitCount value - count) := by
  induction count generalizing value with
  | zero =>
      show [] = (decSpelling value).drop (digitCount value - 0)
      have hlen : (decSpelling value).length = digitCount value := by
        rw [decSpelling_eq_decimalDigitList, digitCount]
      rw [Nat.sub_zero, ← hlen, List.drop_length]
  | succ n ih =>
      by_cases hv10 : value < 10
      · have hlen : digitCount value = 1 := by
          rw [digitCount, ← decSpelling_eq_decimalDigitList,
            decSpelling_lt value hv10]
          simp
        have hn : n = 0 := by omega
        subst hn
        rw [zigWriteDecimal]
        rw [show zigWriteDecimal (value / 10) 0 = [] from rfl]
        rw [hlen, Nat.sub_self, List.drop_zero, decSpelling_lt value hv10,
          Nat.mod_eq_of_lt hv10]
        simp
      · have hge : 10 ≤ value := by omega
        have hstep : decSpelling value =
            decSpelling (value / 10) ++ [0x30 + UInt8.ofNat (value % 10)] := by
          rw [decSpelling_eq_decimalDigitList,
            decSpelling_eq_decimalDigitList (value / 10)]
          exact decimalDigitList_step hge
        have hlenOf : ∀ x : Nat, (decSpelling x).length = digitCount x := by
          intro x
          rw [decSpelling_eq_decimalDigitList, digitCount]
        have hdec : digitCount value = digitCount (value / 10) + 1 := by
          rw [← hlenOf value, ← hlenOf (value / 10), hstep]
          simp
        have hcount' : n ≤ digitCount (value / 10) := by omega
        have hih := ih (value / 10) hcount'
        have hdrop : digitCount value - (n + 1) =
            digitCount (value / 10) - n := by omega
        rw [zigWriteDecimal, hih, hstep, hdrop]
        have hle : digitCount (value / 10) - n ≤
            (decSpelling (value / 10)).length := by
          rw [hlenOf]
          omega
        rw [List.drop_append_of_le_length hle]

theorem zigWriteDecimal_digitCount (value : Nat) :
    zigWriteDecimal value (digitCount value) = decSpelling value := by
  rw [zigWriteDecimal_eq_drop value (digitCount value) (Nat.le_refl _)]
  simp

private theorem decimalDigitList_ne' (m : Nat) : decimalDigitList m ≠ [] := by
  rw [← decSpelling_eq_decimalDigitList]
  exact (decSpelling_spec m).1

private theorem head_decimalDigitList (m : Nat) :
    (decimalDigitList m).head? =
      some (0x30 + UInt8.ofNat
        ((m / 10 ^ (digitCount m - 1)) % 10)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h10 : m < 10
    · have hL : digitCount m = 1 := by
        rw [digitCount, ← decSpelling_eq_decimalDigitList,
          decSpelling_lt m h10]
        simp
      have hds : decimalDigitList m = [0x30 + UInt8.ofNat m] := by
        rw [← decSpelling_eq_decimalDigitList]
        exact decSpelling_lt m h10
      rw [hds, hL, Nat.sub_self, Nat.pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt h10]
      rfl
    · have hge : 10 ≤ m := by omega
      have hstep := decimalDigitList_step hge
      have hdec : digitCount m = digitCount (m / 10) + 1 := by
        have hstep' : decSpelling m =
            decSpelling (m / 10) ++ [0x30 + UInt8.ofNat (m % 10)] := by
          rw [decSpelling_eq_decimalDigitList,
            decSpelling_eq_decimalDigitList (m / 10)]
          exact hstep
        have hlen1 : (decSpelling m).length = digitCount m := by
          rw [decSpelling_eq_decimalDigitList, digitCount]
        have hlen2 : (decSpelling (m / 10)).length =
            digitCount (m / 10) := by
          rw [decSpelling_eq_decimalDigitList, digitCount]
        rw [← hlen1, ← hlen2, hstep']
        simp
      have hLq : 1 ≤ digitCount (m / 10) := by
        have hne : decSpelling (m / 10) ≠ [] :=
          (decSpelling_spec (m / 10)).1
        have hpos : 0 < (decSpelling (m / 10)).length :=
          List.length_pos_iff.mpr hne
        have hlen2 : (decSpelling (m / 10)).length =
            digitCount (m / 10) := by
          rw [decSpelling_eq_decimalDigitList, digitCount]
        omega
      have hih := ih (m / 10) (Nat.div_lt_self (by omega) (by decide))
      rw [hstep, List.head?_append, hih]
      simp only [Option.some_or]
      congr 1
      congr 1
      congr 1
      have hpow : 10 ^ (digitCount m - 1) =
          10 * 10 ^ (digitCount (m / 10) - 1) := by
        have hexp : digitCount m - 1 =
            (digitCount (m / 10) - 1) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.div_div_eq_div_mul]

/-! ## `formatScientific` default-precision bytes -/

/-- The scientific spelling bytes of an integer mantissa and decimal exponent:
the source writes no `+` on a nonnegative exponent and no zero padding. -/
def zigScientificExponentBytes (exp : Int) : List UInt8 :=
  (if exp < 0 then [0x2D] else []) ++
    zigWriteDecimal exp.natAbs (zigDecimalLength exp.natAbs)

theorem zigScientificExponentBytes_eq_keyExponentBytes {exp : Int}
    (hexp : exp.natAbs < 100000000000000000) :
    zigScientificExponentBytes exp = keyExponentBytes exp := by
  unfold zigScientificExponentBytes keyExponentBytes
  rw [zigDecimalLength_eq_digitCount hexp,
    zigWriteDecimal_digitCount, decSpelling_eq_decimalDigitList]

/-- The pinned `FloatDecimal` result of `binaryToDecimal` for an f64. -/
structure ZigFloatDecimal where
  mantissa : Nat
  exponent : Int
  sign : Bool
deriving Repr, DecidableEq

/-- The default-precision scientific bytes for a finite decimal: optional
minus, leading digit, a point and remaining digits when there is more than one
digit (the point is overwritten by `e` for a single digit), `e`, and the
unpadded signed exponent. -/
def zigFormatScientificPlain (d : ZigFloatDecimal) : List UInt8 :=
  let olength := zigDecimalLength d.mantissa
  let signBytes : List UInt8 := if d.sign then [0x2D] else []
  let lead : UInt8 :=
    0x30 + UInt8.ofNat ((d.mantissa / 10 ^ (olength - 1)) % 10)
  let body : List UInt8 :=
    if 1 < olength then
      [lead, 0x2E] ++ zigWriteDecimal d.mantissa (olength - 1)
    else
      [lead]
  let exp : Int := d.exponent + (olength : Int) - 1
  signBytes ++ body ++ [0x65] ++ zigScientificExponentBytes exp

/-- The special-value bytes written by `copySpecialStr`: optional minus then
`nan` when the mantissa payload is nonzero, otherwise `inf`. -/
def zigCopySpecialStr (d : ZigFloatDecimal) : List UInt8 :=
  (if d.sign then [0x2D] else []) ++
    (if d.mantissa ≠ 0 then [0x6E, 0x61, 0x6E] else [0x69, 0x6E, 0x66])

/-- The source's `isPowerOf10` loop for `u128` values. -/
def zigIsPowerOf10 (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 10 = 0 then zigIsPowerOf10 (n / 10)
  else false
termination_by n

/-- The scientific-precision `round` branch of the source `round` function for
a decimal mantissa/exponent. -/
def zigRoundScientific (d : ZigFloatDecimal) (prec : Nat) : ZigFloatDecimal :=
  let olength := zigDecimalLength d.mantissa
  let roundDigit := 1 + prec
  if roundDigit < olength then
    let steps := olength - (roundDigit + 1)
    let output := d.mantissa / 10 ^ steps
    let exp := d.exponent + (steps : Int)
    if output % 10 ≥ 5 then
      let output1 := output / 10 + 1
      let exp1 := exp + 1
      if zigIsPowerOf10 output1 then
        { d with mantissa := output1 / 10, exponent := exp1 + 1 }
      else
        { d with mantissa := output1, exponent := exp1 }
    else
      { d with mantissa := output, exponent := exp }
  else d

/-- The exact successful bytes of the source's precision branch for a
non-special decimal, assuming the caller's buffer has length at least
`8 + prec`.  At source lines 210-216 a shorter buffer returns
`error.BufferTooSmall` before writing; the shipped encoder calls
`formatScientific` with `precision = none`, which takes no precision check and
whose buffer fit is proved separately. -/
def zigFormatScientificPrecision (d : ZigFloatDecimal) (prec : Nat) : List UInt8 :=
  let r := zigRoundScientific d prec
  let olength := zigDecimalLength r.mantissa
  let signBytes : List UInt8 := if r.sign then [0x2D] else []
  let ds := zigWriteDecimal r.mantissa olength
  let lead := ds.take 1
  let rest := ds.drop 1
  let mant : List UInt8 :=
    if prec = 0 then
      lead
    else
      lead ++ [0x2E] ++
        (if prec ≤ olength - 1 then
          rest.take prec
        else
          rest ++ List.replicate (prec - (olength - 1)) 0x30)
  let exp : Int := r.exponent + (olength : Int) - 1
  signBytes ++ mant ++ [0x65] ++ zigScientificExponentBytes exp

/-- The model's `formatScientific` result: special copy, default-precision
plain bytes, or the exact successful precision bytes. -/
def zigFormatScientific (d : ZigFloatDecimal) (precision : Option Nat) :
    List UInt8 :=
  if d.exponent = zigSpecialExponent then
    zigCopySpecialStr d
  else
    match precision with
    | none => zigFormatScientificPlain d
    | some prec => zigFormatScientificPrecision d prec

/-- The default-precision scientific bytes are exactly the key scientific
spelling of the mantissa digits and normalized exponent. -/
theorem zigFormatScientificPlain_eq_spelling (d : ZigFloatDecimal)
    (hm : d.mantissa < 100000000000000000) :
    zigFormatScientificPlain d =
      keyMantissaBytes d.sign d.mantissa ++ 0x65 ::
        zigScientificExponentBytes
          (d.exponent + (digitCount d.mantissa : Int) - 1) := by
  unfold zigFormatScientificPlain keyMantissaBytes
  rw [zigDecimalLength_eq_digitCount hm]
  dsimp only
  have hbody :
      (if 1 < digitCount d.mantissa then
        [0x30 + UInt8.ofNat
            ((d.mantissa / 10 ^ (digitCount d.mantissa - 1)) % 10), 0x2E] ++
          zigWriteDecimal d.mantissa (digitCount d.mantissa - 1)
       else
        [0x30 + UInt8.ofNat
            ((d.mantissa / 10 ^ (digitCount d.mantissa - 1)) % 10)]) =
      keyMantissaBody d.mantissa := by
    have hdsne := decimalDigitList_ne' d.mantissa
    cases hds : decimalDigitList d.mantissa with
    | nil => exact absurd hds hdsne
    | cons d0 rest =>
        have hL : digitCount d.mantissa = rest.length + 1 := by
          rw [digitCount, hds]
          simp
        have hhead := head_decimalDigitList d.mantissa
        rw [hds] at hhead
        simp at hhead
        have hlead : 0x30 + UInt8.ofNat
            ((d.mantissa / 10 ^ (digitCount d.mantissa - 1)) % 10) = d0 :=
          hhead.symm
        have htail : zigWriteDecimal d.mantissa (digitCount d.mantissa - 1) =
            rest := by
          have hc : digitCount d.mantissa - 1 ≤ digitCount d.mantissa := by
            omega
          rw [zigWriteDecimal_eq_drop _ _ hc]
          rw [show digitCount d.mantissa - (digitCount d.mantissa - 1) = 1 by
            omega]
          rw [decSpelling_eq_decimalDigitList, hds]
          simp
        cases rest with
        | nil =>
            have hL1 : digitCount d.mantissa = 1 := by rw [hL]; simp
            have hlead1 : 0x30 + UInt8.ofNat
                ((d.mantissa / 10 ^ (1 - 1)) % 10) = d0 := by
              simpa [hL1] using hlead
            have htail1 : zigWriteDecimal d.mantissa (1 - 1) = [] := by
              simpa [hL1] using htail
            rw [hL1, hlead1, htail1]
            simp [keyMantissaBody, hds]
        | cons r rs =>
            have hLgt : 1 < digitCount d.mantissa := by rw [hL]; simp
            rw [if_pos hLgt, hlead, htail]
            simp [keyMantissaBody, hds]
  rw [hbody]
  simp only [List.append_assoc]
  rfl


/-! ## Ryu helper arithmetic and `binaryToDecimal` source model -/

/-- The source `log10Pow2` integer estimate for `e ≤ 2^15`. -/
def zigLog10Pow2 (e : Nat) : Nat := (e * 169464822037455) / 2 ^ 49

/-- The source `log10Pow5` integer estimate for `e ≤ 2^15`. -/
def zigLog10Pow5 (e : Nat) : Nat := (e * 196742565691928) / 2 ^ 48

/-- The source `pow5Bits` integer estimate for `e ≤ 2^15`. -/
def zigPow5Bits (e : Nat) : Nat := ((e * 163391164108059) / 2 ^ 46) + 1

/-- The source `pow5Factor` loop; note the source returns `0` at `value = 0`. -/
def zigPow5Factor (value : Nat) : Nat :=
  if value = 0 then 0
  else if value % 5 ≠ 0 then 0
  else 1 + zigPow5Factor (value / 5)
termination_by value
decreasing_by
  have hne : value ≠ 0 := by omega
  have hmod : value % 5 = 0 := by omega
  have hge : 5 ≤ value := by
    rcases Nat.lt_or_ge value 5 with hlt5 | hge
    · rw [Nat.mod_eq_of_lt hlt5] at hmod
      omega
    · exact hge
  exact Nat.div_lt_self (by omega) (by decide)

/-- The source `multipleOfPowerOf5` predicate. -/
def zigMultipleOfPowerOf5 (value p : Nat) : Bool :=
  decide (p ≤ zigPow5Factor value)

/-- The source `multipleOfPowerOf2` bitmask predicate, written as a modulus. -/
def zigMultipleOfPowerOf2 (value p : Nat) : Bool :=
  decide (value % 2 ^ p = 0)

/-- The `[2]u64`-valued power table entry as a pair. -/
abbrev ZigU64Pair := Nat × Nat

/-- The source `mulShift64` on a `[2]u64` table entry: exact products are kept
in `Nat`, with the final `u64` cast modeled as reduction modulo `2^64`. -/
def zigMulShift64 (m : Nat) (mul : ZigU64Pair) (j : Int) : Nat :=
  if j < 128 then
    if 64 ≤ j then
      let shift : Nat := (j - 64).toNat
      let b0 : Nat := m * mul.1
      let b2 : Nat := m * mul.2
      ((((b0 / 2 ^ 64) + b2) / 2 ^ shift) % 2 ^ 64)
    else 0
  else 0

/-- The source `mulShift64` returns a `u64`, so every shift result is below
`2^64`. -/
theorem zigMulShift64_lt (m : Nat) (mul : ZigU64Pair) (j : Int) :
    zigMulShift64 m mul j < 2 ^ 64 := by
  unfold zigMulShift64
  by_cases h1 : j < 128
  · by_cases h2 : 64 ≤ j
    · simp only [if_pos h1, if_pos h2]
      exact Nat.mod_lt _ (by decide)
    · simp only [if_pos h1, if_neg h2]
      exact Nat.two_pow_pos 64
  · simp only [if_neg h1]
    exact Nat.two_pow_pos 64

/-- The pinned backend interface used by `binaryToDecimal` for `T = u64`. -/
structure ZigRyu64Backend where
  Pow5 : Type
  pow5InvBitCount : Nat
  pow5BitCount : Nat
  bound1 : Nat
  bound2 : Nat
  adjustQ : Bool
  computeInvPow5 : Nat → Pow5
  computePow5 : Nat → Pow5
  mulShift : Nat → Pow5 → Int → Nat

/-- The IEEE-754 binary64 sign, mantissa and exponent fields of a bit pattern,
as extracted by the pinned `binaryToDecimal` source for `T = u64`. -/
def zigIeeeSign (bits : UInt64) : Bool :=
  (bits.toNat / 2 ^ 63) % 2 = 1

def zigIeeeMantissa (bits : UInt64) : Nat :=
  bits.toNat % 2 ^ 52

def zigIeeeExponent (bits : UInt64) : Nat :=
  (bits.toNat / 2 ^ 52) % 2 ^ 11

/-- The decoded finite-form inputs to Ryu's interval step: `m2`, `e2`, the
`accept_bounds` tie flag, and the `mm_shift` interval-width adjustment. -/
structure ZigDecodedF64 where
  sign : Bool
  ieeeMantissa : Nat
  ieeeExponent : Nat
  m2 : Nat
  e2 : Int
  acceptBounds : Bool
  mmShift : Nat
deriving Repr, DecidableEq

/-- The finite decode branch of `binaryToDecimal` for binary64
(`explicit_leading_bit = false`, 52 mantissa bits, exponent bias 1023).
The pinned Zig 0.17.1 source line 409 uses `ieee_exponent == 0` (not
`<= 1`) in the `mm_shift` test; this model follows that source exactly. -/
def zigDecodeFiniteF64 (bits : UInt64) : ZigDecodedF64 :=
  let sign := zigIeeeSign bits
  let ieeeMantissa := zigIeeeMantissa bits
  let ieeeExponent := zigIeeeExponent bits
  let m2 : Nat :=
    if ieeeExponent = 0 then ieeeMantissa
    else 2 ^ 52 + ieeeMantissa
  let e2 : Int :=
    if ieeeExponent = 0 then -1076
    else (ieeeExponent : Int) - 1077
  { sign := sign
    ieeeMantissa := ieeeMantissa
    ieeeExponent := ieeeExponent
    m2 := m2
    e2 := e2
    acceptBounds := decide (m2 % 2 = 0)
    mmShift := if ieeeMantissa ≠ 0 ∨ ieeeExponent = 0 then 1 else 0 }

/-- The source Step 2/3 interval result: the decimal scale `e10`, the lower,
round and upper scaled interval integers `vm ≤ vr ≤ vp`, the two trailing-zero
interval flags, and `accept_bounds`. -/
structure ZigRyuInterval where
  e10 : Int
  vr : Nat
  vp : Nat
  vm : Nat
  vrIsTrailingZeros : Bool
  vmIsTrailingZeros : Bool
  acceptBounds : Bool
deriving Repr, DecidableEq

/-- The pinned compile-time `tables` dispatch split: `render` chooses
`Backend64_TablesFull` outside `.small` and `Backend64_TablesSmall` in `.small`.
Both share the same structural shape; the exact table data and interval proof
are the residual backend facts. -/
def zigStep3Finite (t : ZigRyu64Backend) (d : ZigDecodedF64) : ZigRyuInterval :=
  let mv := 4 * d.m2
  let mmShift := d.mmShift
  let accept := d.acceptBounds
  if 0 ≤ d.e2 then
    let q := zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0)
    let e10 : Int := (q : Int)
    let k : Int := (t.pow5InvBitCount : Int) + (zigPow5Bits q : Int) - 1
    let i : Int := -d.e2 + (q : Int) + k
    let pow5 := t.computeInvPow5 q
    let vr0 := t.mulShift (4 * d.m2) pow5 i
    let vp0 := t.mulShift (4 * d.m2 + 2) pow5 i
    let vm0 := t.mulShift (4 * d.m2 - 1 - mmShift) pow5 i
    let bound1Hit := decide (q ≤ t.bound1)
    let vrTrailing :=
      if bound1Hit then
        if decide (mv % 5 = 0) then
          zigMultipleOfPowerOf5 mv (if t.adjustQ then q - 1 else q)
        else false
      else false
    let vmTrailing :=
      if bound1Hit then
        if decide (mv % 5 ≠ 0) && accept then
          zigMultipleOfPowerOf5 (mv - 1 - mmShift) q
        else false
      else false
    let vp :=
      if bound1Hit then
        if decide (mv % 5 ≠ 0) && (!accept) then
          if zigMultipleOfPowerOf5 (mv + 2) q then vp0 - 1 else vp0
        else vp0
      else vp0
    { e10 := e10
      vr := vr0
      vp := vp
      vm := vm0
      vrIsTrailingZeros := vrTrailing
      vmIsTrailingZeros := vmTrailing
      acceptBounds := accept }
  else
    let e2neg : Nat := (-d.e2).toNat
    let q := zigLog10Pow5 e2neg - (if 1 < -d.e2 then 1 else 0)
    let e10 : Int := (q : Int) + d.e2
    let i : Nat := e2neg - q
    let k : Int := (zigPow5Bits i : Int) - (t.pow5BitCount : Int)
    let j : Int := (q : Int) - k
    let pow5 := t.computePow5 i
    let vr0 := t.mulShift (4 * d.m2) pow5 j
    let vp0 := t.mulShift (4 * d.m2 + 2) pow5 j
    let vm0 := t.mulShift (4 * d.m2 - 1 - mmShift) pow5 j
    let qLe1 := decide (q ≤ 1)
    let vrTrailing :=
      if qLe1 then true
      else if decide (q < t.bound2) then
        zigMultipleOfPowerOf2 mv (if t.adjustQ then q - 1 else q)
      else false
    let vmTrailing :=
      if qLe1 then
        if accept then decide (mmShift = 1) else false
      else false
    let vp :=
      if qLe1 then
        if !accept then vp0 - 1 else vp0
      else vp0
    { e10 := e10
      vr := vr0
      vp := vp
      vm := vm0
      vrIsTrailingZeros := vrTrailing
      vmIsTrailingZeros := vmTrailing
      acceptBounds := accept }

/-- The structural constants of either pinned Zig 0.17.1 `Backend64` table set
(`Backend64_TablesFull` and `Backend64_TablesSmall` agree on all of these),
the `u64` range of its `mulShift64` results, and the table lower-bound
positivity of Step-3 lower endpoints whose trailing-zero flag is set. -/
structure ZigRyu64BackendShape (t : ZigRyu64Backend) : Prop where
  pow5InvBitCount_eq : t.pow5InvBitCount = 125
  pow5BitCount_eq : t.pow5BitCount = 125
  bound1_eq : t.bound1 = 21
  bound2_eq : t.bound2 = 63
  adjustQ_eq : t.adjustQ = false
  mulShift_lt : ∀ (m : Nat) (pow5 : t.Pow5) (j : Int),
    t.mulShift m pow5 j < 2 ^ 64
  step3_trailing_vm_positive : ∀ bits : UInt64,
    Float.isFinite (Float.ofBits bits) = true →
    (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
    (zigStep3Finite t (zigDecodeFiniteF64 bits)).vmIsTrailingZeros = true →
    0 < (zigStep3Finite t (zigDecodeFiniteF64 bits)).vm

/-- The Step-4 loop state of `binaryToDecimal`. -/
structure ZigStep4State where
  vr : Nat
  vp : Nat
  vm : Nat
  vrIsTrailingZeros : Bool
  vmIsTrailingZeros : Bool
  removed : Nat
  lastRemovedDigit : Nat
deriving Repr, DecidableEq

def zigStep4Init (iv : ZigRyuInterval) : ZigStep4State :=
  { vr := iv.vr
    vp := iv.vp
    vm := iv.vm
    vrIsTrailingZeros := iv.vrIsTrailingZeros
    vmIsTrailingZeros := iv.vmIsTrailingZeros
    removed := 0
    lastRemovedDigit := 0 }

def zigStep4Cond (s : ZigStep4State) : Prop := s.vp / 10 > s.vm / 10

def zigStep4Step (s : ZigStep4State) : ZigStep4State :=
  { vr := s.vr / 10
    vp := s.vp / 10
    vm := s.vm / 10
    vrIsTrailingZeros :=
      s.vrIsTrailingZeros && decide (s.lastRemovedDigit = 0)
    vmIsTrailingZeros :=
      s.vmIsTrailingZeros && decide (s.vm % 10 = 0)
    removed := s.removed + 1
    lastRemovedDigit := s.vr % 10 }

def zigStep4TrailCond (s : ZigStep4State) : Prop := s.vm % 10 = 0

def zigStep4TrailStep (s : ZigStep4State) : ZigStep4State :=
  { vr := s.vr / 10
    vp := s.vp / 10
    vm := s.vm / 10
    vrIsTrailingZeros :=
      s.vrIsTrailingZeros && decide (s.lastRemovedDigit = 0)
    vmIsTrailingZeros := s.vmIsTrailingZeros
    removed := s.removed + 1
    lastRemovedDigit := s.vr % 10 }

/-- The source shortest-digit loop as a terminating relation; the condition
strictly reduces `vp`, so every execution terminates uniquely. -/
inductive ZigShortestLoop : ZigStep4State → ZigStep4State → Prop where
  | stop {s : ZigStep4State} (h : ¬ zigStep4Cond s) : ZigShortestLoop s s
  | step {s t : ZigStep4State} (h : zigStep4Cond s) :
      ZigShortestLoop (zigStep4Step s) t → ZigShortestLoop s t

/-- The source trailing-zero loop as a relation, total on states with positive
`vm`.  The source itself loops without a progress guard if `vm = 0` and
`vm % 10 = 0`; the positive-`vm` side condition records the invariant needed
by the terminating run. -/
inductive ZigTrailingLoop : ZigStep4State → ZigStep4State → Prop where
  | stop {s : ZigStep4State} (h : ¬ zigStep4TrailCond s) :
      ZigTrailingLoop s s
  | step {s t : ZigStep4State} (h : zigStep4TrailCond s) (hpos : 0 < s.vm) :
      ZigTrailingLoop (zigStep4TrailStep s) t → ZigTrailingLoop s t

/-- The source Step-4 composite: shortest-loop first, then the trailing-zero
loop exactly when `vm_is_trailing_zeros` is set. -/
def ZigStep4Run (s fin : ZigStep4State) : Prop :=
  ∃ t, ZigShortestLoop s t ∧
    ((t.vmIsTrailingZeros = true ∧ ZigTrailingLoop t fin) ∨
      (t.vmIsTrailingZeros = false ∧ fin = t))

/-- The total shortest-loop function selecting the unique loop outcome. -/
def zigShortestLoopFn (s : ZigStep4State) : ZigStep4State :=
  if h : s.vp / 10 > s.vm / 10 then zigShortestLoopFn (zigStep4Step s) else s
termination_by s.vp
decreasing_by
  have hvp : s.vp / 10 > s.vm / 10 := h
  have hpos : 0 < s.vp / 10 :=
    Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) hvp
  have hge : 10 ≤ s.vp := by
    rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
    · rw [Nat.div_eq_of_lt hlt10] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    · exact hge
  unfold zigStep4Step
  exact Nat.div_lt_self (by omega) (by decide)

/-- The total trailing-zero function; on `vm = 0` it stops at the initial
state rather than diverging.  Under the `0 < vm` invariant it agrees with the
source loop relation. -/
def zigTrailingLoopFn (s : ZigStep4State) : ZigStep4State :=
  if s.vm = 0 then s
  else if h : s.vm % 10 = 0 then zigTrailingLoopFn (zigStep4TrailStep s)
  else s
termination_by s.vm
decreasing_by
  have hne : s.vm ≠ 0 := by assumption
  have hcond : s.vm % 10 = 0 := h
  have hge : 10 ≤ s.vm := by
    rcases Nat.lt_or_ge s.vm 10 with hlt10 | hge
    · have hmod : s.vm % 10 = s.vm := Nat.mod_eq_of_lt hlt10
      omega
    · exact hge
  unfold zigStep4TrailStep
  exact Nat.div_lt_self (by omega) (by decide)

def zigStep4Fn (s : ZigStep4State) : ZigStep4State :=
  let t := zigShortestLoopFn s
  if t.vmIsTrailingZeros then zigTrailingLoopFn t else t

/-- The source Step-4 tie-to-even adjustment: a removed exact `5` rounds down
when the retained digit is even and the retained digits are trailing zeros. -/
def zigStep4TieLast (s : ZigStep4State) : Nat :=
  if s.vrIsTrailingZeros && decide (s.lastRemovedDigit = 5) &&
      decide (s.vr % 2 = 0) then
    4
  else s.lastRemovedDigit

/-- The source Step-4 round-up decision. -/
def zigStep4RoundUp (acceptBounds : Bool) (s : ZigStep4State) : Bool :=
  (decide (s.vr = s.vm) && (!acceptBounds || !s.vmIsTrailingZeros)) ||
    decide (5 ≤ zigStep4TieLast s)

/-- The final decimal mantissa of Step 4. -/
def zigStep4Mantissa (acceptBounds : Bool) (s : ZigStep4State) : Nat :=
  s.vr + if zigStep4RoundUp acceptBounds s then 1 else 0

/-- The pinned `binaryToDecimal` output for a finite binary64 bit pattern. -/
def zigBinaryToDecimalF64 (t : ZigRyu64Backend) (bits : UInt64) :
    ZigFloatDecimal :=
  let sign := zigIeeeSign bits
  let mant := zigIeeeMantissa bits
  let exp := zigIeeeExponent bits
  if exp = 0 ∧ mant = 0 then
    { mantissa := 0, exponent := 0, sign := sign }
  else if exp = 2047 then
    { mantissa := mant, exponent := zigSpecialExponent, sign := sign }
  else
    let d := zigDecodeFiniteF64 bits
    let iv := zigStep3Finite t d
    let fin := zigStep4Fn (zigStep4Init iv)
    { mantissa := zigStep4Mantissa iv.acceptBounds fin
      exponent := iv.e10 + (fin.removed : Int)
      sign := sign }

private def zigDummyBackend : ZigRyu64Backend :=
  { Pow5 := PUnit
    pow5InvBitCount := 0
    pow5BitCount := 0
    bound1 := 0
    bound2 := 0
    adjustQ := false
    computeInvPow5 := fun _ => PUnit.unit
    computePow5 := fun _ => PUnit.unit
    mulShift := fun _ _ _ => 0 }

theorem zigBinaryToDecimalF64_zero :
    zigBinaryToDecimalF64 zigDummyBackend 0 =
      { mantissa := 0, exponent := 0, sign := false } := by
  unfold zigBinaryToDecimalF64
  have hs : zigIeeeSign 0 = false := by decide
  have hm : zigIeeeMantissa 0 = 0 := by decide
  have he : zigIeeeExponent 0 = 0 := by decide
  simp [hs, hm, he]

theorem zigBinaryToDecimalF64_negZero :
    zigBinaryToDecimalF64 zigDummyBackend (UInt64.ofNat (2 ^ 63)) =
      { mantissa := 0, exponent := 0, sign := true } := by
  have hbits : (UInt64.ofNat (2 ^ 63)).toNat = 2 ^ 63 := by decide
  simp [zigBinaryToDecimalF64, zigIeeeSign, zigIeeeMantissa,
    zigIeeeExponent, hbits]

/-! ## Finite bit-field decode -/

/-- The source `zigIeeeExponent` extraction agrees with the model's
`UnpackedFloat.unpackExponent` field on the binary64 bit pattern. -/
theorem zigIeeeExponent_eq_unpackExponent_toNat (bits : UInt64) :
    zigIeeeExponent bits =
      (UnpackedFloat.unpackExponent (spec := Format.binary64) bits.toBitVec).toNat := by
  unfold zigIeeeExponent UnpackedFloat.unpackExponent
  rw [BitVec.extractLsb'_toNat]
  simp only [Format.binary64, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]

/-- `Float.ofBits` has the model unpacking of the given binary64 bit pattern. -/
theorem unpack_float_ofBits (bits : UInt64) :
    (Float.ofBits bits).toModel.unpack =
      UnpackedFloat.unpack Format.binary64 bits.toBitVec := by
  unfold Float.ofBits Float.Model.ofBits
  rw [Zjson.Python.FloatGlue.model_unpack_pack_apply]
  exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
    (Zjson.Python.FloatGlue.canonical_unpack bits.toBitVec)

/-- A finite `Float.ofBits` has no all-ones binary64 exponent field. -/
theorem float_ofBits_ieeeExponent_ne_2047 (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    zigIeeeExponent bits ≠ 2047 := by
  intro he
  have hfin' :
      (UnpackedFloat.unpack Format.binary64 bits.toBitVec).isFinite = true := by
    rw [← unpack_float_ofBits bits]
    simpa [Float.isFinite, Float.Model.isFinite] using hfin
  have hexpVec :
      UnpackedFloat.unpackExponent (spec := Format.binary64) bits.toBitVec =
        (-1#11) := by
    apply BitVec.toNat_inj.mp
    rw [← zigIeeeExponent_eq_unpackExponent_toNat bits, he]
    decide
  have hbad :
      (UnpackedFloat.unpack Format.binary64 bits.toBitVec).isFinite = false := by
    unfold UnpackedFloat.unpack
    dsimp only
    rw [hexpVec]
    rw [if_pos rfl]
    by_cases hm :
        UnpackedFloat.unpackMantissa (spec := Format.binary64) bits.toBitVec =
          (0#52) <;> simp [UnpackedFloat.isFinite, hm]
  rw [hbad] at hfin'
  cases hfin'

/-! ## Backend range and decimal-exponent bounds -/

/-- Under `backend_shape`'s `mulShift_lt` field (the pinned backend's
`mulShift` returns `u64`, proved for the concrete model by `zigMulShift64_lt`),
every `zigStep3Finite` endpoint is below `2^64`. -/
theorem zigStep3Finite_endpoints_lt {t : ZigRyu64Backend}
    (ht : ZigRyu64BackendShape t) (d : ZigDecodedF64) :
    (zigStep3Finite t d).vr < 2 ^ 64 ∧
      (zigStep3Finite t d).vp < 2 ^ 64 ∧
      (zigStep3Finite t d).vm < 2 ^ 64 := by
  have hlt := ht.mulShift_lt
  by_cases he2 : 0 ≤ d.e2
  · simp only [zigStep3Finite, if_pos he2]
    refine ⟨hlt _ _ _, ?_, hlt _ _ _⟩
    by_cases h1 : (decide (zigLog10Pow2 d.e2.toNat -
        (if 3 < d.e2 then 1 else 0) ≤ t.bound1)) = true
    · simp only [if_pos h1]
      by_cases h2 : (decide (4 * d.m2 % 5 ≠ 0) && !d.acceptBounds) = true
      · simp only [if_pos h2]
        by_cases h3 : zigMultipleOfPowerOf5 (4 * d.m2 + 2)
            (zigLog10Pow2 d.e2.toNat - (if 3 < d.e2 then 1 else 0)) = true
        · simp only [if_pos h3]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlt _ _ _)
        · simp only [if_neg h3]
          exact hlt _ _ _
      · simp only [if_neg h2]
        exact hlt _ _ _
    · simp only [if_neg h1]
      exact hlt _ _ _
  · simp only [zigStep3Finite, if_neg he2]
    refine ⟨hlt _ _ _, ?_, hlt _ _ _⟩
    by_cases h1 : (decide (zigLog10Pow5 (-d.e2).toNat -
        (if 1 < -d.e2 then 1 else 0) ≤ 1)) = true
    · simp only [if_pos h1]
      by_cases h2 : (!d.acceptBounds) = true
      · simp only [if_pos h2]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlt _ _ _)
      · simp only [if_neg h2]
        exact hlt _ _ _
    · simp only [if_neg h1]
      exact hlt _ _ _

/-- A finite binary64 value has decoded exponent in `[-1076, 969]`. -/
theorem zigDecodeFiniteF64_e2_bounds (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    -1076 ≤ (zigDecodeFiniteF64 bits).e2 ∧
      (zigDecodeFiniteF64 bits).e2 ≤ 969 := by
  have hexpne : zigIeeeExponent bits ≠ 2047 :=
    float_ofBits_ieeeExponent_ne_2047 bits hfin
  have hexple : zigIeeeExponent bits ≤ 2046 := by
    have hmod : zigIeeeExponent bits < 2 ^ 11 := by
      unfold zigIeeeExponent
      exact Nat.mod_lt _ (by decide)
    omega
  unfold zigDecodeFiniteF64
  dsimp only
  by_cases hexp0 : zigIeeeExponent bits = 0
  · simp only [if_pos hexp0]
    decide
  · have h1 : 1 ≤ zigIeeeExponent bits := by omega
    simp only [if_neg hexp0]
    constructor <;> omega

private theorem int_toNat_le {z : Int} {hi : Nat} (hhi : z ≤ (hi : Int)) :
    z.toNat ≤ hi := by
  cases z with
  | ofNat n =>
      have hn : n ≤ hi := by simpa using hhi
      simpa [Int.toNat] using hn
  | negSucc n =>
      simp [Int.toNat]

private theorem zigLog10Pow2_le (e : Nat) (he : e ≤ 1000) :
    zigLog10Pow2 e ≤ 1000 := by
  unfold zigLog10Pow2
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 2 ^ 49)]
  have h1 : e * 169464822037455 ≤ 1000 * 169464822037455 :=
    Nat.mul_le_mul_right _ he
  have h2 : (1000 : Nat) * 169464822037455 ≤
      1000 * 2 ^ 49 + 2 ^ 49 - 1 := by decide
  exact Nat.le_trans h1 h2

private theorem zigLog10Pow5_le (e : Nat) (he : e ≤ 1100) :
    zigLog10Pow5 e ≤ 2000 := by
  unfold zigLog10Pow5
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 2 ^ 48)]
  have h1 : e * 196742565691928 ≤ 1100 * 196742565691928 :=
    Nat.mul_le_mul_right _ he
  have h2 : (1100 : Nat) * 196742565691928 ≤
      2000 * 2 ^ 48 + 2 ^ 48 - 1 := by decide
  exact Nat.le_trans h1 h2

/-- The Step-3 decimal exponent is bounded away from the special exponent for
every finite binary64 bit pattern, from the binary64 exponent-field range and
the pinned base-10 logarithm estimates. -/
theorem zigStep3Finite_e10_bounds {t : ZigRyu64Backend}
    (bits : UInt64) (hfin : Float.isFinite (Float.ofBits bits) = true) :
    -2000 ≤ (zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 ∧
      (zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 ≤ 2000 := by
  have he2 := zigDecodeFiniteF64_e2_bounds bits hfin
  unfold zigStep3Finite
  dsimp only
  by_cases hnn : 0 ≤ (zigDecodeFiniteF64 bits).e2
  · simp only [if_pos hnn]
    have hq : zigLog10Pow2 (zigDecodeFiniteF64 bits).e2.toNat ≤ 1000 := by
      apply zigLog10Pow2_le
      have h969 : (zigDecodeFiniteF64 bits).e2.toNat ≤ 969 :=
        int_toNat_le he2.2
      omega
    have hq' : zigLog10Pow2 (zigDecodeFiniteF64 bits).e2.toNat -
        (if 3 < (zigDecodeFiniteF64 bits).e2 then 1 else 0) ≤ 1000 :=
      Nat.le_trans (Nat.sub_le _ _) hq
    constructor <;> omega
  · simp only [if_neg hnn]
    have hm := he2.1
    have hneg : (zigDecodeFiniteF64 bits).e2 < 0 := by omega
    have he2neg_le : (-(zigDecodeFiniteF64 bits).e2).toNat ≤ 1076 := by
      apply int_toNat_le
      omega
    have hq : zigLog10Pow5 (-(zigDecodeFiniteF64 bits).e2).toNat ≤ 2000 := by
      apply zigLog10Pow5_le
      omega
    have hq' : zigLog10Pow5 (-(zigDecodeFiniteF64 bits).e2).toNat -
        (if 1 < -(zigDecodeFiniteF64 bits).e2 then 1 else 0) ≤ 2000 :=
      Nat.le_trans (Nat.sub_le _ _) hq
    omega

/-! ## Step-4 run and tie control -/

/-- The shortest-loop relation holds for the total function. -/
theorem zigShortestLoopFn_run (s : ZigStep4State) :
    ZigShortestLoop s (zigShortestLoopFn s) := by
  let P (n : Nat) : Prop :=
    ∀ s : ZigStep4State, s.vp = n → ZigShortestLoop s (zigShortestLoopFn s)
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs
      by_cases hc : s.vp / 10 > s.vm / 10
      · have hpos : 0 < s.vp / 10 :=
          Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) hc
        have hge : 10 ≤ s.vp := by
          rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
          · rw [Nat.div_eq_of_lt hlt10] at hpos
            exact absurd hpos (Nat.lt_irrefl 0)
          · exact hge
        have hlt : (zigStep4Step s).vp < s.vp := by
          unfold zigStep4Step
          exact Nat.div_lt_self (by omega) (by decide)
        have hdef : zigShortestLoopFn s = zigShortestLoopFn (zigStep4Step s) := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_pos hc]
        rw [hdef]
        exact ZigShortestLoop.step (s := s) (by unfold zigStep4Cond; exact hc)
          (ih (zigStep4Step s).vp (by omega) (zigStep4Step s) rfl)
      · have hnot : ¬ zigStep4Cond s := by
          unfold zigStep4Cond
          exact hc
        have hdef : zigShortestLoopFn s = s := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_neg hc]
        rw [hdef]
        exact ZigShortestLoop.stop hnot
  exact hP s.vp s rfl

private theorem zigStep4Step_vmIsTrailingZeros_eq_true {s : ZigStep4State}
    (h : (zigStep4Step s).vmIsTrailingZeros = true) :
    s.vmIsTrailingZeros = true ∧ s.vm % 10 = 0 := by
  unfold zigStep4Step at h
  simpa [Bool.and_eq_true] using h

private theorem zigShortestLoopFn_vmIsTrailingZeros_imp (s : ZigStep4State) :
    (zigShortestLoopFn s).vmIsTrailingZeros = true →
    s.vmIsTrailingZeros = true := by
  let P (n : Nat) : Prop := ∀ s : ZigStep4State, s.vp = n →
    (zigShortestLoopFn s).vmIsTrailingZeros = true →
    s.vmIsTrailingZeros = true
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hflag
      by_cases hc : s.vp / 10 > s.vm / 10
      · have hpos : 0 < s.vp / 10 :=
          Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) hc
        have hge : 10 ≤ s.vp := by
          rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
          · rw [Nat.div_eq_of_lt hlt10] at hpos
            exact absurd hpos (Nat.lt_irrefl 0)
          · exact hge
        have hlt : (zigStep4Step s).vp < s.vp := by
          unfold zigStep4Step
          exact Nat.div_lt_self (by omega) (by decide)
        have hdef : zigShortestLoopFn s = zigShortestLoopFn (zigStep4Step s) := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_pos hc]
        rw [hdef] at hflag
        have hstep := ih (zigStep4Step s).vp (by omega) (zigStep4Step s) rfl hflag
        exact (zigStep4Step_vmIsTrailingZeros_eq_true hstep).1
      · have hdef : zigShortestLoopFn s = s := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_neg hc]
        rw [hdef] at hflag
        exact hflag
  exact hP s.vp s rfl

private theorem zigShortestLoopFn_vm_pos_of_initial (s : ZigStep4State)
    (hpos : 0 < s.vm)
    (hflag : (zigShortestLoopFn s).vmIsTrailingZeros = true) :
    0 < (zigShortestLoopFn s).vm := by
  let P (n : Nat) : Prop := ∀ s : ZigStep4State, s.vp = n → 0 < s.vm →
    (zigShortestLoopFn s).vmIsTrailingZeros = true →
    0 < (zigShortestLoopFn s).vm
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hpos hflag
      by_cases hc : s.vp / 10 > s.vm / 10
      · have hvpPos : 0 < s.vp / 10 :=
          Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) hc
        have hvpGe : 10 ≤ s.vp := by
          rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
          · rw [Nat.div_eq_of_lt hlt10] at hvpPos
            exact absurd hvpPos (Nat.lt_irrefl 0)
          · exact hge
        have hlt : (zigStep4Step s).vp < s.vp := by
          unfold zigStep4Step
          exact Nat.div_lt_self (by omega) (by decide)
        have hdef : zigShortestLoopFn s = zigShortestLoopFn (zigStep4Step s) := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_pos hc]
        rw [hdef] at hflag ⊢
        have hstepFlag : (zigStep4Step s).vmIsTrailingZeros = true :=
          zigShortestLoopFn_vmIsTrailingZeros_imp (zigStep4Step s) hflag
        have hmod : s.vm % 10 = 0 :=
          (zigStep4Step_vmIsTrailingZeros_eq_true hstepFlag).2
        have hvmGe : 10 ≤ s.vm := by
          rcases Nat.lt_or_ge s.vm 10 with hlt10 | hge
          · have hmod' : s.vm % 10 = s.vm := Nat.mod_eq_of_lt hlt10
            omega
          · exact hge
        have hposStep : 0 < (zigStep4Step s).vm := by
          unfold zigStep4Step
          exact Nat.div_pos hvmGe (by decide)
        exact ih (zigStep4Step s).vp (by omega) (zigStep4Step s) rfl
          hposStep hflag
      · have hdef : zigShortestLoopFn s = s := by
          conv =>
            lhs
            rw [zigShortestLoopFn]
          rw [dif_neg hc]
        rw [hdef] at hflag ⊢
        exact hpos
  exact hP s.vp s rfl hpos hflag

/-- The trailing-zero relation holds for the total function on positive `vm`. -/
theorem zigTrailingLoopFn_run {s : ZigStep4State} (hpos : 0 < s.vm) :
    ZigTrailingLoop s (zigTrailingLoopFn s) := by
  let P (n : Nat) : Prop :=
    ∀ s : ZigStep4State, s.vm = n → 0 < s.vm →
      ZigTrailingLoop s (zigTrailingLoopFn s)
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hpos
      by_cases h0 : s.vm = 0
      · omega
      · by_cases hc : s.vm % 10 = 0
        · have hge : 10 ≤ s.vm := by
            rcases Nat.lt_or_ge s.vm 10 with hlt10 | hge
            · have hmod : s.vm % 10 = s.vm := Nat.mod_eq_of_lt hlt10
              omega
            · exact hge
          have hlt : (zigStep4TrailStep s).vm < s.vm := by
            unfold zigStep4TrailStep
            exact Nat.div_lt_self hpos (by decide)
          have hpos' : 0 < (zigStep4TrailStep s).vm := by
            unfold zigStep4TrailStep
            exact Nat.div_pos hge (by decide)
          have hdef : zigTrailingLoopFn s =
              zigTrailingLoopFn (zigStep4TrailStep s) := by
            conv =>
              lhs
              rw [zigTrailingLoopFn]
            rw [if_neg h0, dif_pos hc]
          rw [hdef]
          exact ZigTrailingLoop.step (s := s) (by unfold zigStep4TrailCond; exact hc) hpos
            (ih (zigStep4TrailStep s).vm (by omega)
              (zigStep4TrailStep s) rfl hpos')
        · have hnot : ¬ zigStep4TrailCond s := by
            unfold zigStep4TrailCond
            exact hc
          have hdef : zigTrailingLoopFn s = s := by
            conv =>
              lhs
              rw [zigTrailingLoopFn]
            rw [if_neg h0, dif_neg hc]
          rw [hdef]
          exact ZigTrailingLoop.stop hnot
  exact hP s.vm s rfl hpos

/-- The complete Step-4 relation holds for the total Step-4 function when a
trailing loop is entered and `vm > 0` at its entry. -/
theorem zigStep4RunFn (s : ZigStep4State)
    (hvm : (zigShortestLoopFn s).vmIsTrailingZeros = true →
      0 < (zigShortestLoopFn s).vm) :
    ZigStep4Run s (zigStep4Fn s) := by
  let t := zigShortestLoopFn s
  refine ⟨t, zigShortestLoopFn_run s, ?_⟩
  unfold zigStep4Fn
  dsimp only
  by_cases ht : t.vmIsTrailingZeros = true
  · rw [if_pos ht]
    exact Or.inl ⟨ht, zigTrailingLoopFn_run (hvm ht)⟩
  · have hf : t.vmIsTrailingZeros = false := by
      cases h : t.vmIsTrailingZeros <;> simp_all
    rw [if_neg ht]
    exact Or.inr ⟨hf, rfl⟩

/-! ### Step-4 proved control and tie/trailing-zero facts -/

theorem zigStep4Cond_vp_ge_ten {s : ZigStep4State} (h : zigStep4Cond s) :
    10 ≤ s.vp := by
  unfold zigStep4Cond at h
  have hpos : 0 < s.vp / 10 :=
    Nat.lt_of_le_of_lt (Nat.zero_le (s.vm / 10)) h
  rcases Nat.lt_or_ge s.vp 10 with hlt10 | hge
  · rw [Nat.div_eq_of_lt hlt10] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  · exact hge

theorem zigShortestLoop_step_digits {s t : ZigStep4State}
    (h : ZigShortestLoop s t) :
    ∃ n, t.vr = s.vr / 10 ^ n ∧ t.vp = s.vp / 10 ^ n ∧
      t.vm = s.vm / 10 ^ n ∧ t.removed = s.removed + n ∧
      ¬ zigStep4Cond t := by
  induction h with
  | stop hstop =>
      exact ⟨0, by simp, by simp, by simp, by simp, hstop⟩
  | step hcond hloop ih =>
      obtain ⟨n, hvr, hvp, hvm, hrem, hstop⟩ := ih
      simp only [zigStep4Step] at hvr hvp hvm hrem
      have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨n + 1, ?_, ?_, ?_, ?_, hstop⟩
      · rw [hvr, hpow, Nat.div_div_eq_div_mul]
      · rw [hvp, hpow, Nat.div_div_eq_div_mul]
      · rw [hvm, hpow, Nat.div_div_eq_div_mul]
      · rw [hrem]
        omega

theorem zigTrailingLoop_step_digits {s t : ZigStep4State}
    (h : ZigTrailingLoop s t) :
    ∃ n, t.vr = s.vr / 10 ^ n ∧ t.vp = s.vp / 10 ^ n ∧
      t.vm = s.vm / 10 ^ n ∧ t.removed = s.removed + n ∧
      t.vmIsTrailingZeros = s.vmIsTrailingZeros ∧
      ¬ zigStep4TrailCond t := by
  induction h with
  | stop hstop =>
      exact ⟨0, by simp, by simp, by simp, by simp, rfl, hstop⟩
  | step hcond hpos hloop ih =>
      obtain ⟨n, hvr, hvp, hvm, hrem, hvmT, hstop⟩ := ih
      simp only [zigStep4TrailStep] at hvr hvp hvm hrem hvmT
      have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨n + 1, ?_, ?_, ?_, ?_, ?_, hstop⟩
      · rw [hvr, hpow, Nat.div_div_eq_div_mul]
      · rw [hvp, hpow, Nat.div_div_eq_div_mul]
      · rw [hvm, hpow, Nat.div_div_eq_div_mul]
      · rw [hrem]
        omega
      · rw [hvmT]

/-- The Step-4 exit condition: another decimal digit can no longer be removed
by the shortest loop because the scaled lower and upper bounds share the same
next quotient. -/
theorem zigShortestLoop_final_no_further_reduction {s t : ZigStep4State}
    (h : ZigShortestLoop s t) :
    t.vp / 10 ≤ t.vm / 10 := by
  obtain ⟨n, hvr, hvp, hvm, hrem, hnot⟩ := zigShortestLoop_step_digits h
  unfold zigStep4Cond at hnot
  omega

/-- The Step-4 trailing-zero loop exits only when `vm` is no longer a multiple
of ten. -/
theorem zigTrailingLoop_final_vm_nondivisible {s t : ZigStep4State}
    (h : ZigTrailingLoop s t) :
    t.vm % 10 ≠ 0 := by
  obtain ⟨n, hvr, hvp, hvm, hrem, hvmT, hnot⟩ :=
    zigTrailingLoop_step_digits h
  unfold zigStep4TrailCond at hnot
  exact hnot


private theorem zigShortestLoopFn_removed_le_pow (s : ZigStep4State) :
    ∀ k : Nat, s.vp < 10 ^ k →
      (zigShortestLoopFn s).removed ≤ s.removed + k := by
  intro k
  induction k generalizing s with
  | zero =>
      intro h
      have hvp0 : s.vp = 0 := by simpa using h
      have hc : ¬ s.vp / 10 > s.vm / 10 := by
        rw [hvp0]
        simp
      have hdef : zigShortestLoopFn s = s := by
        conv => lhs; rw [zigShortestLoopFn]
        rw [dif_neg hc]
      rw [hdef]
      simp
  | succ k ih =>
      intro h
      by_cases hc : s.vp / 10 > s.vm / 10
      · have hdef : zigShortestLoopFn s = zigShortestLoopFn (zigStep4Step s) := by
          conv => lhs; rw [zigShortestLoopFn]
          rw [dif_pos hc]
        rw [hdef]
        have hvp' : (zigStep4Step s).vp < 10 ^ k := by
          unfold zigStep4Step
          have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow] at h
          exact Nat.div_lt_of_lt_mul h
        have hrec := ih (zigStep4Step s) hvp'
        have hsteprem : (zigStep4Step s).removed = s.removed + 1 := rfl
        omega
      · have hdef : zigShortestLoopFn s = s := by
          conv => lhs; rw [zigShortestLoopFn]
          rw [dif_neg hc]
        rw [hdef]
        omega

private theorem zigTrailingLoopFn_removed_le_pow (s : ZigStep4State) :
    ∀ k : Nat, s.vm < 10 ^ k →
      (zigTrailingLoopFn s).removed ≤ s.removed + k := by
  intro k
  induction k generalizing s with
  | zero =>
      intro h
      have hvm0 : s.vm = 0 := by simpa using h
      have hdef : zigTrailingLoopFn s = s := by
        conv => lhs; rw [zigTrailingLoopFn]
        rw [if_pos hvm0]
      rw [hdef]
      simp
  | succ k ih =>
      intro h
      by_cases h0 : s.vm = 0
      · have hdef : zigTrailingLoopFn s = s := by
          conv => lhs; rw [zigTrailingLoopFn]
          rw [if_pos h0]
        rw [hdef]
        omega
      · by_cases hc : s.vm % 10 = 0
        · have hdef : zigTrailingLoopFn s =
              zigTrailingLoopFn (zigStep4TrailStep s) := by
            conv => lhs; rw [zigTrailingLoopFn]
            rw [if_neg h0, dif_pos hc]
          rw [hdef]
          have hvm' : (zigStep4TrailStep s).vm < 10 ^ k := by
            unfold zigStep4TrailStep
            have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow] at h
            exact Nat.div_lt_of_lt_mul h
          have hrec := ih (zigStep4TrailStep s) hvm'
          have hsteprem : (zigStep4TrailStep s).removed = s.removed + 1 := rfl
          omega
        · have hdef : zigTrailingLoopFn s = s := by
            conv => lhs; rw [zigTrailingLoopFn]
            rw [if_neg h0, dif_neg hc]
          rw [hdef]
          omega

private theorem zigShortestLoopFn_removed_le (s : ZigStep4State)
    (hvp : s.vp < 2 ^ 64) :
    (zigShortestLoopFn s).removed ≤ s.removed + 20 := by
  apply zigShortestLoopFn_removed_le_pow s 20
  have hc : 2 ^ 64 < 10 ^ 20 := by decide
  omega

private theorem zigTrailingLoopFn_removed_le (s : ZigStep4State)
    (hvm : s.vm < 2 ^ 64) :
    (zigTrailingLoopFn s).removed ≤ s.removed + 20 := by
  apply zigTrailingLoopFn_removed_le_pow s 20
  have hc : 2 ^ 64 < 10 ^ 20 := by decide
  omega

private theorem nat_div_pow10_le_self (a n : Nat) : a / 10 ^ n ≤ a := by
  have hpow : 0 < 10 ^ n := Nat.pow_pos (by decide : 0 < 10)
  have h1 : 1 ≤ 10 ^ n := hpow
  have hmul := Nat.mul_le_mul_left (a + 1) h1
  simp only [Nat.mul_one] at hmul
  have hle : a < (a + 1) * 10 ^ n := by omega
  have hlt : a / 10 ^ n < a + 1 :=
    (Nat.div_lt_iff_lt_mul hpow).mpr hle
  omega

private theorem zigShortestLoopFn_bounds (s : ZigStep4State)
    (hvp : s.vp < 2 ^ 64) (hvm : s.vm < 2 ^ 64) :
    (zigShortestLoopFn s).vp < 2 ^ 64 ∧
      (zigShortestLoopFn s).vm < 2 ^ 64 := by
  obtain ⟨n, _, hvpEq, hvmEq, _, _⟩ :=
    zigShortestLoop_step_digits (zigShortestLoopFn_run s)
  constructor
  · rw [hvpEq]
    exact Nat.lt_of_le_of_lt (nat_div_pow10_le_self _ _) hvp
  · rw [hvmEq]
    exact Nat.lt_of_le_of_lt (nat_div_pow10_le_self _ _) hvm

private theorem zigStep4Fn_removed_le (s : ZigStep4State)
    (hvp : s.vp < 2 ^ 64) (hvm : s.vm < 2 ^ 64) :
    (zigStep4Fn s).removed ≤ s.removed + 40 := by
  have ht_bounds := zigShortestLoopFn_bounds s hvp hvm
  have ht_rem : (zigShortestLoopFn s).removed ≤ s.removed + 20 :=
    zigShortestLoopFn_removed_le s hvp
  unfold zigStep4Fn
  dsimp only
  by_cases htr : (zigShortestLoopFn s).vmIsTrailingZeros = true
  · rw [if_pos htr]
    have htrail : (zigTrailingLoopFn (zigShortestLoopFn s)).removed ≤
        (zigShortestLoopFn s).removed + 20 :=
      zigTrailingLoopFn_removed_le _ ht_bounds.2
    omega
  · rw [if_neg htr]
    omega

/-- Every finite binary64 decimal exponent is far from the special exponent. -/
theorem zigBinaryToDecimalF64_exponent_bounds {t : ZigRyu64Backend}
    (ht : ZigRyu64BackendShape t) (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    -2000 ≤ (zigBinaryToDecimalF64 t bits).exponent ∧
      (zigBinaryToDecimalF64 t bits).exponent ≤ 2040 := by
  have he10 := zigStep3Finite_e10_bounds (t := t) bits hfin
  have hexpne := float_ofBits_ieeeExponent_ne_2047 bits hfin
  unfold zigBinaryToDecimalF64
  dsimp only
  by_cases hzero : zigIeeeExponent bits = 0 ∧ zigIeeeMantissa bits = 0
  · simp only [if_pos hzero]
    constructor <;> decide
  · simp only [if_neg hzero]
    by_cases hsp : zigIeeeExponent bits = 2047
    · exact absurd hsp hexpne
    · simp only [if_neg hsp]
      have hend := zigStep3Finite_endpoints_lt ht (zigDecodeFiniteF64 bits)
      have hrem : (zigStep4Fn
          (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed ≤ 40 := by
        have h := zigStep4Fn_removed_le
          (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))
          hend.2.1 hend.2.2
        have hs0 : (zigStep4Init
            (zigStep3Finite t (zigDecodeFiniteF64 bits))).removed = 0 := rfl
        rw [hs0, Nat.add_zero] at h
        exact h
      have hremInt : ((zigStep4Fn
          (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))).removed : Int) ≤ 40 := by
        omega
      have he10' : -2000 ≤ (zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 ∧
          (zigStep3Finite t (zigDecodeFiniteF64 bits)).e10 ≤ 2000 := he10
      constructor <;> omega

/-- Finite `binaryToDecimal` output never carries the special exponent. -/
theorem zigBinaryToDecimalF64_finite_decode {t : ZigRyu64Backend}
    (ht : ZigRyu64BackendShape t) (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true) :
    (zigBinaryToDecimalF64 t bits).exponent ≠ zigSpecialExponent := by
  have hb := zigBinaryToDecimalF64_exponent_bounds ht bits hfin
  unfold zigSpecialExponent
  omega

private theorem int_natAbs_le_of_bounds {x : Int} {k : Nat}
    (hlo : -(k : Int) ≤ x) (hhi : x ≤ (k : Int)) : x.natAbs ≤ k := by
  cases x with
  | ofNat n =>
      have hn : n ≤ k := by simpa using hhi
      simpa [Int.natAbs] using hn
  | negSucc n =>
      have hn : n + 1 ≤ k := by omega
      simpa [Int.natAbs] using hn

/-- The normalized decimal exponent of a finite binary64 value is within the
formatter's decimal range once the selected mantissa is below `10^17`. -/
theorem zigBinaryToDecimalF64_normalized_exponent_bound {t : ZigRyu64Backend}
    (ht : ZigRyu64BackendShape t) (bits : UInt64)
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hm : (zigBinaryToDecimalF64 t bits).mantissa < 100000000000000000) :
    ((zigBinaryToDecimalF64 t bits).exponent +
      (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) - 1).natAbs <
        100000000000000000 := by
  have hb := zigBinaryToDecimalF64_exponent_bounds ht bits hfin
  have hd : digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ 17 :=
    digitCount_le_of_lt_1e17 hm
  have hdInt : (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) ≤ 17 := by
    omega
  have hbound : -2001 ≤ (zigBinaryToDecimalF64 t bits).exponent +
      (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) - 1 ∧
      (zigBinaryToDecimalF64 t bits).exponent +
      (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) - 1 ≤ 2056 := by
    omega
  have hle : ((zigBinaryToDecimalF64 t bits).exponent +
      (digitCount (zigBinaryToDecimalF64 t bits).mantissa : Int) - 1).natAbs ≤ 2056 :=
    int_natAbs_le_of_bounds (by omega) (by omega)
  omega

/-- The exact source tie rule: when the loop recorded a removed `5`, the
retained digits are trailing zeros and `vr` is even, the tie is changed to `4`
so the final increment rounds down. -/
theorem zigStep4TieLast_even_tie {s : ZigStep4State}
    (hT : s.vrIsTrailingZeros = true) (h5 : s.lastRemovedDigit = 5)
    (heven : s.vr % 2 = 0) :
    zigStep4TieLast s = 4 := by
  simp [zigStep4TieLast, hT, h5, heven]

/-- Outside the exact even tie, the tie adjustment is the identity. -/
theorem zigStep4TieLast_other {s : ZigStep4State}
    (h : ¬ (s.vrIsTrailingZeros = true ∧ s.lastRemovedDigit = 5 ∧
      s.vr % 2 = 0)) :
    zigStep4TieLast s = s.lastRemovedDigit := by
  unfold zigStep4TieLast
  have : ¬ (s.vrIsTrailingZeros && decide (s.lastRemovedDigit = 5) &&
      decide (s.vr % 2 = 0)) = true := by
    intro hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact h ⟨hh.1.1, hh.1.2, hh.2⟩
  simp only [Bool.not_eq_true] at this
  rw [this]
  simp

/-- An exact even tie with `vr ≠ vm` or no boundary round-up leaves the final
mantissa at the even `vr`; it does not increment. -/
theorem zigStep4RoundUp_even_tie_down {acceptBounds : Bool}
    {s : ZigStep4State} (hT : s.vrIsTrailingZeros = true)
    (h5 : s.lastRemovedDigit = 5) (heven : s.vr % 2 = 0)
    (hboundary : ¬ (s.vr = s.vm ∧ (!acceptBounds || !s.vmIsTrailingZeros))) :
    zigStep4RoundUp acceptBounds s = false := by
  unfold zigStep4RoundUp
  rw [zigStep4TieLast_even_tie hT h5 heven]
  have hnot : ¬ (decide (s.vr = s.vm) &&
      (!acceptBounds || !s.vmIsTrailingZeros)) = true := by
    intro hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hboundary ⟨hh.1, hh.2⟩
  simp only [Bool.not_eq_true] at hnot
  rw [hnot]
  decide

/-- The special-value bytes of the source `formatScientific` branch. -/
theorem zigFormatScientific_special (d : ZigFloatDecimal)
    (h : d.exponent = zigSpecialExponent) (prec : Option Nat) :
    zigFormatScientific d prec = zigCopySpecialStr d := by
  unfold zigFormatScientific
  rw [if_pos h]

/-- The default-precision finite branch of `formatScientific`. -/
theorem zigFormatScientific_default (d : ZigFloatDecimal)
    (h : d.exponent ≠ zigSpecialExponent) :
    zigFormatScientific d none = zigFormatScientificPlain d := by
  unfold zigFormatScientific
  rw [if_neg h]

/-- The plain scientific bytes of a finite decimal are a `ZigScientificSpelling`
whenever the mantissa and normalized exponent are in the formatter's decimal
range. -/
theorem zigFormatScientificPlain_scientificSpelling (d : ZigFloatDecimal)
    (hm : d.mantissa < 100000000000000000)
    (hexp : (d.exponent + (digitCount d.mantissa : Int) - 1).natAbs <
      100000000000000000) :
    ZigScientificSpelling d.sign d.mantissa
      (d.exponent + (digitCount d.mantissa : Int) - 1)
      (zigFormatScientificPlain d) := by
  unfold ZigScientificSpelling
  rw [zigFormatScientificPlain_eq_spelling d hm,
    zigScientificExponentBytes_eq_keyExponentBytes hexp]
  rfl

/-- The plain scientific spelling length is at most 38 bytes when both the
mantissa and exponent are below `10^17`; in particular it fits the source
`min_buffer_size = 53` and the encoder's `[64]u8` temporary buffer. -/
theorem zigFormatScientificPlain_length_le (d : ZigFloatDecimal)
    (hm : d.mantissa < 100000000000000000)
    (hexp : (d.exponent + (digitCount d.mantissa : Int) - 1).natAbs <
      100000000000000000) :
    (zigFormatScientificPlain d).length ≤ 38 ∧
      (zigFormatScientificPlain d).length ≤ zigMinBufferSize ∧
      (zigFormatScientificPlain d).length ≤ zigFloatBufferSize := by
  have hdigit_le : ∀ v : Nat, v < 100000000000000000 → digitCount v ≤ 17 := by
    intro v hv
    by_cases h0 : v = 0
    · subst h0
      have hd : digitCount 0 = 1 := by
        rw [digitCount, ← decSpelling_eq_decimalDigitList,
          decSpelling_lt 0 (by decide)]
        simp
      omega
    · have hpos : 0 < v := Nat.pos_of_ne_zero h0
      have hlen : (decSpelling v).length ≤ 17 :=
        (decSpelling_length_le_iff hpos (by decide)).mpr hv
      have hdig : digitCount v = (decSpelling v).length := by
        rw [digitCount, ← decSpelling_eq_decimalDigitList]
      omega
  have hmn : digitCount d.mantissa ≤ 17 := hdigit_le _ hm
  have hexpLe : digitCount
      ((d.exponent + (digitCount d.mantissa : Int) - 1).natAbs) ≤ 17 :=
    hdigit_le _ hexp
  have hsign :
      (if d.sign then [0x2D] else ([] : List UInt8)).length ≤ 1 := by
    by_cases hs : d.sign <;> simp [hs]
  have hbody :
      (if 1 < digitCount d.mantissa then
        [0x30 + UInt8.ofNat
            ((d.mantissa / 10 ^ (digitCount d.mantissa - 1)) % 10), 0x2E] ++
          zigWriteDecimal d.mantissa (digitCount d.mantissa - 1)
       else
        [0x30 + UInt8.ofNat
            ((d.mantissa / 10 ^ (digitCount d.mantissa - 1)) % 10)]).length ≤ 18 := by
    by_cases hgt : 1 < digitCount d.mantissa
    · rw [if_pos hgt]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [zigWriteDecimal_length]
      omega
    · rw [if_neg hgt]
      simp
  have hexpLen :
      (zigScientificExponentBytes
        (d.exponent + (digitCount d.mantissa : Int) - 1)).length ≤ 18 := by
    unfold zigScientificExponentBytes
    rw [zigDecimalLength_eq_digitCount hexp]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [zigWriteDecimal_length]
    have hneg :
        (if d.exponent + (digitCount d.mantissa : Int) - 1 < 0 then
          [0x2D] else ([] : List UInt8)).length ≤ 1 := by
      by_cases hn : d.exponent + (digitCount d.mantissa : Int) - 1 < 0 <;>
        simp [hn]
    omega
  have hlen38 : (zigFormatScientificPlain d).length ≤ 38 := by
    unfold zigFormatScientificPlain
    rw [zigDecimalLength_eq_digitCount hm]
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  unfold zigMinBufferSize zigFloatBufferSize
  exact ⟨hlen38, by omega, by omega⟩

/-! ## Exact `formatScientific` grammar and zero forms -/

private theorem digitByte_bounds (d : Nat) (hd : d < 10) :
    (0x30 : UInt8) ≤ 0x30 + UInt8.ofNat d ∧
      0x30 + UInt8.ofNat d ≤ 0x39 := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Every byte written by `zigWriteDecimal` is an ASCII decimal digit. -/
theorem zigWriteDecimal_digit_bounds (value count : Nat) :
    ∀ b ∈ zigWriteDecimal value count, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
  induction count generalizing value with
  | zero => simp [zigWriteDecimal]
  | succ n ih =>
      intro b hb
      rw [zigWriteDecimal] at hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact ih (value / 10) b hb
      · exact digitByte_bounds (value % 10) (Nat.mod_lt _ (by decide))

/-- `decimalLength` is always at least one. -/
theorem zigDecimalLength_pos (v : Nat) : 0 < zigDecimalLength v := by
  by_cases h : v < 100000000000000000
  · rw [zigDecimalLength_eq_digitCount h]
    rw [digitCount]
    have hne := decimalDigitList_ne' v
    cases hds : decimalDigitList v with
    | nil => exact absurd hds hne
    | cons _ _ => simp [hds]
  · have h16 : 10000000000000000 ≤ v := by omega
    simp [zigDecimalLength, h16]

/-- The scientific-format output with an explicit fractional digit count: one
leading decimal digit, then (when the precision is nonzero) a point and exactly
`prec` decimal digits, then `e` and the unpadded signed exponent. -/
def ZigScientificFormatSpec (neg : Bool) (lead : UInt8) (frac : List UInt8)
    (prec : Nat) (exp : Int) (sci : List UInt8) : Prop :=
  (0x30 : UInt8) ≤ lead ∧ lead ≤ 0x39 ∧
    (∀ b ∈ frac, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39) ∧
    frac.length = prec ∧
    sci = (if neg then [0x2D] else []) ++ [lead] ++
      (if prec = 0 then [] else [0x2E] ++ frac) ++
      [0x65] ++ zigScientificExponentBytes exp

/-- Every precision-format result has the source scientific grammar. -/
theorem zigFormatScientificPrecision_grammar (d : ZigFloatDecimal) (prec : Nat) :
    ∃ lead frac,
      ZigScientificFormatSpec (zigRoundScientific d prec).sign lead frac prec
        ((zigRoundScientific d prec).exponent +
          (zigDecimalLength (zigRoundScientific d prec).mantissa : Int) - 1)
        (zigFormatScientificPrecision d prec) := by
  let r : ZigFloatDecimal := zigRoundScientific d prec
  let olength : Nat := zigDecimalLength r.mantissa
  let ds : List UInt8 := zigWriteDecimal r.mantissa olength
  have hds_len : ds.length = olength := by
    show (zigWriteDecimal r.mantissa olength).length = olength
    exact zigWriteDecimal_length r.mantissa olength
  have hol_pos : 0 < olength := by
    show 0 < zigDecimalLength r.mantissa
    exact zigDecimalLength_pos r.mantissa
  cases hds : ds with
  | nil =>
      have hlen0 : ds.length = 0 := by rw [hds]; rfl
      omega
  | cons lead rest =>
      have hZig : zigWriteDecimal r.mantissa (zigDecimalLength r.mantissa) =
          lead :: rest := by
        show ds = lead :: rest
        rw [hds]
      have hrest_len : rest.length = olength - 1 := by
        have hl : ds.length = rest.length + 1 := by rw [hds]; rfl
        omega
      have hlead_digit : (0x30 : UInt8) ≤ lead ∧ lead ≤ 0x39 := by
        have hmem : lead ∈ zigWriteDecimal r.mantissa olength := by
          show lead ∈ ds
          rw [hds]; simp
        exact zigWriteDecimal_digit_bounds r.mantissa olength lead hmem
      have hrest_digit : ∀ b ∈ rest,
          (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        have hmem : b ∈ zigWriteDecimal r.mantissa olength := by
          show b ∈ ds
          rw [hds]; simp [hb]
        exact zigWriteDecimal_digit_bounds r.mantissa olength b hmem
      let frac : List UInt8 :=
        if prec ≤ olength - 1 then rest.take prec
        else rest ++ List.replicate (prec - (olength - 1)) 0x30
      have hfrac_len : frac.length = prec := by
        unfold frac
        by_cases hle : prec ≤ olength - 1
        · rw [if_pos hle, List.length_take]
          rw [Nat.min_eq_left]
          omega
        · rw [if_neg hle, List.length_append, hrest_len,
            List.length_replicate]
          omega
      have hfrac_digit : ∀ b ∈ frac,
          (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
        intro b hb
        unfold frac at hb
        by_cases hle : prec ≤ olength - 1
        · rw [if_pos hle] at hb
          exact hrest_digit b (List.mem_of_mem_take hb)
        · rw [if_neg hle, List.mem_append] at hb
          rcases hb with hb | hb
          · exact hrest_digit b hb
          · rw [List.mem_replicate] at hb
            rw [hb.2]
            decide
      have hZig' :
          zigWriteDecimal (zigRoundScientific d prec).mantissa
              (zigDecimalLength (zigRoundScientific d prec).mantissa) =
            lead :: rest := by
        simpa [r, olength] using hZig
      refine ⟨lead, frac, ?_⟩
      unfold ZigScientificFormatSpec
      refine ⟨hlead_digit.1, hlead_digit.2, hfrac_digit, hfrac_len, ?_⟩
      show zigFormatScientificPrecision d prec =
        (if r.sign then [0x2D] else []) ++ [lead] ++
          (if prec = 0 then [] else [0x2E] ++ frac) ++
          [0x65] ++ zigScientificExponentBytes
            (r.exponent + (olength : Int) - 1)
      unfold zigFormatScientificPrecision
      dsimp only [r, olength]
      by_cases hprec0 : prec = 0
      · simp only [if_pos hprec0, hZig', List.take_succ_cons,
          List.take_zero, List.nil_append, List.append_assoc]
      · dsimp only [r, olength, frac]
        simp only [if_neg hprec0, hZig', List.take_succ_cons,
          List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.append_assoc]

/-- The default-precision finite format is the exact Zig scientific spelling. -/
theorem zigFormatScientific_default_grammar (d : ZigFloatDecimal)
    (hm : d.mantissa < 100000000000000000)
    (hexp : (d.exponent + (digitCount d.mantissa : Int) - 1).natAbs <
      100000000000000000)
    (hns : d.exponent ≠ zigSpecialExponent) :
    ZigScientificSpelling d.sign d.mantissa
      (d.exponent + (digitCount d.mantissa : Int) - 1)
      (zigFormatScientific d none) := by
  rw [zigFormatScientific_default d hns]
  exact zigFormatScientificPlain_scientificSpelling d hm hexp

/-- The source `formatScientific` zero forms are exactly `0e0` and `-0e0`. -/
theorem zigFormatScientific_zero_forms :
    zigFormatScientific { mantissa := 0, exponent := 0, sign := false } none =
        [0x30, 0x65, 0x30] ∧
      zigFormatScientific { mantissa := 0, exponent := 0, sign := true } none =
        [0x2D, 0x30, 0x65, 0x30] := by
  constructor <;> decide

/-- The special-value branch is exactly optional minus plus `nan` (nonzero
mantissa payload) or `inf` (zero payload). -/
theorem zigFormatScientific_special_bytes (d : ZigFloatDecimal)
    (h : d.exponent = zigSpecialExponent) (prec : Option Nat) :
    zigFormatScientific d prec =
      (if d.sign then [0x2D] else []) ++
        (if d.mantissa ≠ 0 then [0x6E, 0x61, 0x6E]
          else [0x69, 0x6E, 0x66]) := by
  rw [zigFormatScientific_special d h]
  rfl

/-! ## Concrete `roundToInteger` / `writeShortFloat` source composition -/

/-- Total-downward machine f64 primitive lowering: every operation and
conversion in `FloatPrimitiveOps` coincides on all inputs with Lean's
`Float`/`UInt64.toFloat` logical operation (whose logical model is
`Float.Model`).  The finite-input restrictions of `FloatPrimitiveWall` are
consequences of this total wall. -/
structure FloatPrimitiveMachineWall (ops : FloatPrimitiveOps) : Prop where
  isFinite_eq : ∀ f : Float, ops.isFinite f = Float.isFinite f
  signbit_eq : ∀ f : Float, ops.signbit f =
    decide (Float.lt f 0 = true ∨ f = (-0.0 : Float))
  abs_eq : ∀ f : Float, ops.abs f = Float.abs f
  lt_eq : ∀ f g : Float, ops.lt f g = Float.lt f g
  le_eq : ∀ f g : Float, ops.le f g = Float.le f g
  beq_eq : ∀ f g : Float, ops.beq f g = Float.beq f g
  add_eq : ∀ f g : Float, ops.add f g = Float.add f g
  sub_eq : ∀ f g : Float, ops.sub f g = Float.sub f g
  mul_eq : ∀ f g : Float, ops.mul f g = Float.mul f g
  div_eq : ∀ f g : Float, ops.div f g = Float.div f g
  round_eq : ∀ f : Float, ops.round f = Float.round f
  ofNat_eq : ∀ n : Nat, ops.ofNat n = Float.ofNat n
  ofUInt64_eq : ∀ n : UInt64, ops.ofUInt64 n = UInt64.toFloat n
  toUInt64_eq : ∀ f : Float, ops.toUInt64 f = Float.toUInt64 f

/-- The total machine wall implies the finite-input primitive wall. -/
theorem floatPrimitiveWall_of_machineWall {ops : FloatPrimitiveOps}
    (h : FloatPrimitiveMachineWall ops) : FloatPrimitiveWall ops where
  isFinite_eq := h.isFinite_eq
  signbit_eq := fun f _ => h.signbit_eq f
  abs_eq := fun f _ => h.abs_eq f
  lt_eq := fun f g _ _ => h.lt_eq f g
  le_eq := fun f g _ _ => h.le_eq f g
  beq_eq := fun f g _ _ => h.beq_eq f g
  add_eq := fun f g _ _ => h.add_eq f g
  sub_eq := fun f g _ _ => h.sub_eq f g
  mul_eq := fun f g _ _ => h.mul_eq f g
  div_eq := fun f g _ _ => h.div_eq f g
  round_eq := fun f _ => h.round_eq f
  ofNat_eq := fun m _ => h.ofNat_eq m
  ofUInt64_eq := fun n _ => h.ofUInt64_eq n
  toUInt64_eq := fun f _ _ _ => h.toUInt64_eq f

/-- The pinned `roundToInteger` function over a primitive operation record:
`shift = 2^52`, the add/subtract shift branch with the exact `0.5` tie nudge,
and the `@round` fallback. -/
def zigRoundToIntegerFromOps (ops : FloatPrimitiveOps) (value : Float) : Float :=
  if ops.lt value (4503599627370496.0 : Float) then
    let rounded :=
      ops.sub (ops.add value (4503599627370496.0 : Float))
        (4503599627370496.0 : Float)
    if ops.beq (ops.sub value rounded) (0.5 : Float) then
      ops.add rounded (1.0 : Float)
    else
      rounded
  else
    ops.round value

/-- Under the total machine wall, the composed source `roundToInteger` realizes
the pinned `RoundObs` branch model on every finite input. -/
theorem zigRoundToIntegerFromOps_realization {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveMachineWall ops) :
    RoundToIntegerRealization (zigRoundToIntegerFromOps ops) := by
  intro value _hfin
  unfold zigRoundToIntegerFromOps roundToIntegerSource roundToIntegerObs
  simp only [hw.lt_eq, hw.add_eq, hw.sub_eq, hw.beq_eq, hw.round_eq]

/-- Lean's own primitive record satisfies the total machine wall by definition. -/
theorem leanFloatOps_machineWall : FloatPrimitiveMachineWall leanFloatOps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> rfl

/-- The concrete source `roundToInteger` over the Lean primitive record equals
the pinned branch observation, without any extra premise. -/
theorem zigRoundToIntegerFromOps_lean_eq_obs (value : Float) :
    zigRoundToIntegerFromOps leanFloatOps value =
      roundToIntegerSource (roundToIntegerObs value) := by
  unfold zigRoundToIntegerFromOps roundToIntegerSource roundToIntegerObs
    leanFloatOps
  rfl

/-- The pinned `roundToInteger` source is realized on the Lean f64 primitive
record; only the X3 lowering from Zig f64 operations/literals to those
primitives remains external. -/
theorem zigRoundToIntegerFromOps_lean_realization :
    RoundToIntegerRealization (zigRoundToIntegerFromOps leanFloatOps) :=
  zigRoundToIntegerFromOps_realization leanFloatOps_machineWall

/-- The pinned `pow10_f64` entry used by `writeShortFloat`. -/
def zigPow10F64 (k : Nat) : Float := pow10F64Source.getD k 0

/-- One candidate search step over the primitive operation record. -/
def zigCandidateObsFromOps (ops : FloatPrimitiveOps) (value : Float)
    (k : Nat) : CandidateObs :=
  let scaled := ops.mul (ops.abs value) (zigPow10F64 k)
  let rounded := zigRoundToIntegerFromOps ops scaled
  let inRange :=
    ops.le (1.0 : Float) rounded &&
      ops.le rounded (9007199254740992.0 : Float)
  let m := ops.toUInt64 rounded
  let roundTrips :=
    ops.beq (ops.div (ops.ofUInt64 m) (zigPow10F64 k)) (ops.abs value)
  { inRange := inRange, m := m.toNat, roundTrips := roundTrips }

/-- The concrete `ShortObs` produced by the primitive operation record. -/
def zigShortObsFromOps (ops : FloatPrimitiveOps) (value : Float) : ShortObs :=
  { negative := ops.signbit value
    absZero := ops.beq (ops.abs value) (0.0 : Float)
    belowMin := ops.lt (ops.abs value) (1e-9 : Float)
    atLeastMax := ops.le (1e15 : Float) (ops.abs value)
    integerMatch :=
      ops.beq (zigRoundToIntegerFromOps ops (ops.abs value))
        (ops.abs value)
    integerMagnitude := (ops.toUInt64 (ops.abs value)).toNat
    candidate := fun k => zigCandidateObsFromOps ops value k }

/-- The source's bounded `k = 1..9` short-form search over the primitive
operation record, mirroring `shortSearchAux`. -/
def zigShortSearchFromOps (ops : FloatPrimitiveOps) (value : Float)
    (k fuel : Nat) : Option (List UInt8) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      if k ≤ 9 then
        let c := zigCandidateObsFromOps ops value k
        if c.inRange then
          if c.roundTrips then
            some (shortFormBytesList (ops.signbit value) c.m k)
          else
            zigShortSearchFromOps ops value (k + 1) f
        else
          zigShortSearchFromOps ops value (k + 1) f
      else
        none

/-- The pinned `writeShortFloat` branch order over the primitive operation
record: the sign bit and absolute value, zero, the `1e-9`/`1e15` refusal, the
integral `e0` form, then the `k = 1..9` hit search. -/
def zigWriteShortFloatFromOps (ops : FloatPrimitiveOps) (value : Float) :
    Option (List UInt8) :=
  let negative := ops.signbit value
  let abs := ops.abs value
  if ops.beq abs (0.0 : Float) then
    some (shortFormBytesList negative 0 0)
  else if ops.lt abs (1e-9 : Float) ∨ ops.le (1e15 : Float) abs then
    none
  else if ops.beq (zigRoundToIntegerFromOps ops abs) abs then
    some (shortFormBytesList negative (ops.toUInt64 abs).toNat 0)
  else
    zigShortSearchFromOps ops value 1 9

def zigOutcomeOfOption : Option (List UInt8) → ShortFloatSourceOutcome
  | some bytes => .text bytes
  | none => .none

private theorem zigShortSearchFromOps_eq_aux (ops : FloatPrimitiveOps)
    (value : Float) :
    ∀ k fuel,
      shortSearchAux (zigShortObsFromOps ops value) k fuel =
        zigOutcomeOfOption (zigShortSearchFromOps ops value k fuel) := by
  intro k fuel
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih =>
      unfold zigShortSearchFromOps shortSearchAux
      dsimp only [zigShortObsFromOps, zigOutcomeOfOption]
      by_cases hk : k ≤ 9
      · simp only [if_pos hk]
        by_cases hin : (zigCandidateObsFromOps ops value k).inRange = true
        · simp only [if_pos hin]
          by_cases hrt : (zigCandidateObsFromOps ops value k).roundTrips = true
          · simp only [if_pos hrt]
          · simp only [if_neg hrt]
            exact ih (k + 1)
        · simp only [if_neg hin]
          exact ih (k + 1)
      · simp only [if_neg hk]

/-- The concrete `writeShortFloat` branch model produces exactly the pinned
`writeShortFloatSource` outcome of its observation record. -/
theorem zigWriteShortFloatFromOps_eq_source (ops : FloatPrimitiveOps)
    (value : Float) :
    writeShortFloatSource (zigShortObsFromOps ops value) =
      zigOutcomeOfOption (zigWriteShortFloatFromOps ops value) := by
  unfold zigWriteShortFloatFromOps writeShortFloatSource zigShortObsFromOps
  dsimp only
  by_cases hzero : ops.beq (ops.abs value) (0.0 : Float) = true
  · simp only [if_pos hzero, zigOutcomeOfOption]
  · simp only [if_neg hzero]
    by_cases hrange :
        ops.lt (ops.abs value) (1e-9 : Float) ∨
          ops.le (1e15 : Float) (ops.abs value)
    · simp only [if_pos hrange, zigOutcomeOfOption]
    · simp only [if_neg hrange]
      by_cases hint : ops.beq
          (zigRoundToIntegerFromOps ops (ops.abs value)) (ops.abs value) = true
      · simp only [if_pos hint, zigOutcomeOfOption]
      · simp only [if_neg hint]
        exact zigShortSearchFromOps_eq_aux ops value 1 9

/-! ## Source renderer functions and the refined residual wall -/

/-- `Float.ofBits (Float.toBits f) = f` from `FloatGlue.model_pack_unpack`: the
logical `Float` value is its packed binary64 model. -/
theorem zigFloat_ofBits_toBits (f : Float) :
    Float.ofBits (Float.toBits f) = f := by
  rcases f with ⟨m⟩
  show Float.ofModel (Float.Model.ofBits m.toBits) = Float.ofModel m
  congr 1
  show Float.Model.ofBits m.toBits = m
  unfold Float.Model.ofBits
  change Float.Model.pack m.unpack = m
  exact Zjson.Python.FloatGlue.model_pack_unpack m

/-- The source `render` scientific bytes for a `Float` bit pattern: bitcast to
`u64`, `binaryToDecimal` with the pinned backend, then `formatScientific` with
default precision. -/
def zigRenderScientific (t : ZigRyu64Backend) (f : Float) : Bytes :=
  literal (zigFormatScientific
    (zigBinaryToDecimalF64 t (Float.toBits f)) none)

/-- The source `writeShortFloat` bytes lifted to `Bytes`. -/
def zigShortFormBytes (ops : FloatPrimitiveOps) (f : Float) :
    Option Bytes :=
  match zigWriteShortFloatFromOps ops f with
  | some bytes => some (literal bytes)
  | none => none

/-- The source `floatValue`: the short form when present, else scientific. -/
def zigValueText (t : ZigRyu64Backend) (ops : FloatPrimitiveOps)
    (f : Float) : Bytes :=
  match zigShortFormBytes ops f with
  | some text => text
  | none => zigRenderScientific t f

/-- The source `keyFloatText` finite reformatting of the scientific render. -/
def zigKeyFloatText (t : ZigRyu64Backend) (f : Float) : Bytes :=
  keyTextFromScientific (zigRenderScientific t f)

/-- The concrete source-function bundle over a backend and operation record. -/
def zigFloatSourceFunctions (t : ZigRyu64Backend) (ops : FloatPrimitiveOps) :
    ZigFloatSourceFunctions :=
  { ops := ops
    renderScientific := zigRenderScientific t
    writeShortFloat := zigShortFormBytes ops
    floatValueText := zigValueText t ops
    keyFloatText := zigKeyFloatText t }

theorem zigFloatSourceFunctions_valueText_composition
    (t : ZigRyu64Backend) (ops : FloatPrimitiveOps) (f : Float) :
    (zigFloatSourceFunctions t ops).floatValueText f =
      match (zigFloatSourceFunctions t ops).writeShortFloat f with
      | some text => text
      | none => (zigFloatSourceFunctions t ops).renderScientific f := rfl

theorem zigFloatSourceFunctions_keyText_composition
    (t : ZigRyu64Backend) (ops : FloatPrimitiveOps) (f : Float) :
    (zigFloatSourceFunctions t ops).keyFloatText f =
      keyTextFromScientific
        ((zigFloatSourceFunctions t ops).renderScientific f) := rfl

/-- The short-form observation realization follows from observation matching. -/
theorem zigShortForm_observation_of_obs {ops : FloatPrimitiveOps}
    (hobs : ∀ f : Float, Float.isFinite f = true →
      ShortObsMatches f (zigShortObsFromOps ops f)) :
    ShortFormObservationRealization (zigShortFormBytes ops) := by
  intro f hfin
  refine ⟨zigShortObsFromOps ops f, hobs f hfin, ?_⟩
  have hsrc := zigWriteShortFloatFromOps_eq_source ops f
  cases h : zigWriteShortFloatFromOps ops f with
  | none =>
      simp only [zigShortFormBytes, h, zigOutcomeOfOption] at hsrc ⊢
      exact hsrc
  | some bytes =>
      simp only [zigShortFormBytes, h, zigOutcomeOfOption] at hsrc ⊢
      exact hsrc

private theorem float_zero_point_eq : (0.0 : Float) = 0 := by decide

private theorem float_beq_zero_eq_true_iff {f : Float}
    (hfin : Float.isFinite f = true) :
    Float.beq f (0.0 : Float) = true ↔ f = 0 ∨ f = (-0.0 : Float) := by
  show f.toModel.unpack.beq (0.0 : Float).toModel.unpack = true ↔
    f = 0 ∨ f = (-0.0 : Float)
  rw [float_zero_point_eq, Zjson.Python.FloatGlue.unpack_zero_model]
  constructor
  · intro hb
    have hf' : f.toModel.unpack.isFinite = true := hfin
    have hcmp :
        f.toModel.unpack.compare
            (Float.Model.UnpackedFloat.zero .positive) = some .eq := by
      unfold Float.Model.UnpackedFloat.beq at hb
      simpa using hb
    cases hu : f.toModel.unpack with
    | notANumber =>
        rw [hu] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | infinity s =>
        rw [hu] at hf'
        simp [Float.Model.UnpackedFloat.isFinite] at hf'
    | zero s =>
        rw [hu] at hcmp
        cases s
        · right
          have hm : f.toModel = (-0.0 : Float).toModel := by
            rw [← Zjson.Python.FloatGlue.model_pack_unpack f.toModel, hu,
              Zjson.Python.FloatGlue.pack_negZero_model]
          exact congrArg Float.ofModel hm
        · left
          have hm : f.toModel = (0 : Float).toModel := by
            rw [← Zjson.Python.FloatGlue.model_pack_unpack f.toModel, hu,
              Zjson.Python.FloatGlue.pack_zero_model]
          exact congrArg Float.ofModel hm
    | finite s m e hm =>
        rw [hu] at hcmp
        cases s <;>
          simp [Float.Model.UnpackedFloat.compare] at hcmp
  · rintro (rfl | rfl)
    · decide
    · decide

private theorem float_abs_ne_neg_zero {f : Float}
    (hfin : Float.isFinite f = true) :
    Float.abs f ≠ (-0.0 : Float) := by
  intro h
  have hmodel : (Float.abs f).toModel = (-0.0 : Float).toModel := by
    simpa using congrArg Float.toModel h
  have hunpack : (Float.Model.abs f.toModel).unpack =
      (-0.0 : Float).toModel.unpack := by
    simpa [Float.abs] using congrArg Float.Model.unpack hmodel
  rw [Zjson.Python.FloatGlue.model_abs_unpack] at hunpack
  have hneg : (-0.0 : Float).toModel.unpack =
      Float.Model.UnpackedFloat.zero .negative := by
    have hpack : (-0.0 : Float).toModel =
        Float.Model.pack (Float.Model.UnpackedFloat.zero .negative) :=
      Zjson.Python.FloatGlue.pack_negZero_model.symm
    rw [hpack, Zjson.Python.FloatGlue.model_unpack_pack_apply]
    exact Zjson.Python.FloatGlue.unpack_pack_of_canonical
      (by simp [Zjson.Python.FloatGlue.CanonicalBinary64])
  rw [hneg] at hunpack
  have hf' : f.toModel.unpack.isFinite = true := hfin
  cases hu : f.toModel.unpack with
  | notANumber =>
      rw [hu] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | infinity s =>
      rw [hu] at hf'
      simp [Float.Model.UnpackedFloat.isFinite] at hf'
  | zero s =>
      rw [hu] at hunpack
      cases s <;> simp [Float.Model.UnpackedFloat.abs] at hunpack
  | finite s m e hm =>
      rw [hu] at hunpack
      simp [Float.Model.UnpackedFloat.abs] at hunpack

private theorem float_beq_abs_zero_eq_false {f : Float}
    (hfin : Float.isFinite f = true) (habs : Float.abs f ≠ 0) :
    Float.beq (Float.abs f) (0.0 : Float) = false := by
  have habsfin : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using
      (Zjson.Python.FloatGlue.abs_isFinite f hfin)
  cases hb : Float.beq (Float.abs f) (0.0 : Float) with
  | false => rfl
  | true =>
      have hz := (float_beq_zero_eq_true_iff habsfin).mp hb
      rcases hz with h0 | hneg
      · exact absurd h0 habs
      · exact absurd hneg (float_abs_ne_neg_zero hfin)

/-- The zero and negative-zero source observations match the D1 short-form
observation clauses under the primitive machine wall. -/
theorem zigShortObsFromOps_zero_matches {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveMachineWall ops) :
    ShortObsMatches 0 (zigShortObsFromOps ops 0) ∧
      ShortObsMatches (-0.0) (zigShortObsFromOps ops (-0.0)) := by
  constructor
  · left
    refine ⟨rfl, ?_, ?_⟩
    · change ops.beq (ops.abs (0 : Float)) (0.0 : Float) = true
      rw [hw.beq_eq, hw.abs_eq]
      decide
    · change ops.signbit (0 : Float) = false
      rw [hw.signbit_eq]
      decide
  · right
    left
    refine ⟨rfl, ?_, ?_⟩
    · change ops.beq (ops.abs (-0.0 : Float)) (0.0 : Float) = true
      rw [hw.beq_eq, hw.abs_eq]
      decide
    · change ops.signbit (-0.0 : Float) = true
      rw [hw.signbit_eq]
      decide

/-- Every finite nonzero source observation below `1e-9` matches the
below-minimum D1 short-form observation clause under the primitive machine
wall. -/
theorem zigShortObsFromOps_belowMin_matches {ops : FloatPrimitiveOps}
    (hw : FloatPrimitiveMachineWall ops) {f : Float}
    (hfin : Float.isFinite f = true) (habs : Float.abs f ≠ 0)
    (hlt : Float.lt (Float.abs f) (1e-9 : Float) = true) :
    ShortObsMatches f (zigShortObsFromOps ops f) := by
  refine Or.inr (Or.inr (Or.inl ⟨hfin, habs, hlt, ?_, ?_⟩))
  · change ops.beq (ops.abs f) (0.0 : Float) = false
    rw [hw.beq_eq, hw.abs_eq]
    exact float_beq_abs_zero_eq_false hfin habs
  · change ops.lt (ops.abs f) (1e-9 : Float) = true
    rw [hw.lt_eq, hw.abs_eq]
    exact hlt


private theorem shortFormBytesList_length_le {neg : Bool} {m k : Nat}
    (hm : m < 2 ^ 64) (hk : k ≤ 9) :
    (shortFormBytesList neg m k).length ≤ 32 := by
  unfold shortFormBytesList
  have hdecM : (decSpelling m).length ≤ 20 := by
    have hm20 : m < 10 ^ 20 := by
      have hc : 2 ^ 64 < 10 ^ 20 := by decide
      omega
    exact decSpelling_length_le_of_lt (by decide : 0 < 20) hm20
  have hneg : (if neg then 1 else 0) ≤ 1 := by
    cases neg <;> simp
  rw [List.length_append, List.length_append, intSpelling_length]
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    simp only [List.length_cons, List.length_nil]
    omega
  · have hdecK : (decSpelling k).length ≤ 1 := by
      have hk10 : k < 10 ^ 1 := by omega
      exact decSpelling_length_le_of_lt (by decide : 0 < 1) hk10
    rw [if_neg hk0]
    simp only [List.length_append, List.length_cons, List.length_nil,
      intSpelling_length, Bool.false_eq_true, ite_false, Nat.zero_add]
    omega

private theorem candidateObs_m_lt_two_pow_64 (ops : FloatPrimitiveOps)
    (value : Float) (k : Nat) :
    (zigCandidateObsFromOps ops value k).m < 2 ^ 64 := by
  unfold zigCandidateObsFromOps
  dsimp only
  exact (ops.toUInt64 _).toNat_lt

private theorem zigShortSearchFromOps_length_le (ops : FloatPrimitiveOps)
    (value : Float) :
    ∀ (k fuel : Nat) (bytes : List UInt8),
      zigShortSearchFromOps ops value k fuel = some bytes →
        bytes.length ≤ 32 := by
  intro k fuel
  induction fuel generalizing k with
  | zero =>
      intro bytes h
      simp [zigShortSearchFromOps] at h
  | succ fuel ih =>
      intro bytes h
      unfold zigShortSearchFromOps at h
      dsimp only at h
      by_cases hk : k ≤ 9
      · simp only [if_pos hk] at h
        by_cases hin : (zigCandidateObsFromOps ops value k).inRange = true
        · simp only [if_pos hin] at h
          by_cases hrt : (zigCandidateObsFromOps ops value k).roundTrips = true
          · simp only [if_pos hrt] at h
            rw [Option.some.injEq] at h
            rw [← h]
            exact shortFormBytesList_length_le
              (candidateObs_m_lt_two_pow_64 ops value k) hk
          · simp only [if_neg hrt] at h
            exact ih (k + 1) bytes h
        · simp only [if_neg hin] at h
          exact ih (k + 1) bytes h
      · simp only [if_neg hk] at h
        simp at h

private theorem zigWriteShortFloatFromOps_length_le (ops : FloatPrimitiveOps)
    (value : Float) :
    ∀ bytes, zigWriteShortFloatFromOps ops value = some bytes →
      bytes.length ≤ 32 := by
  intro bytes h
  unfold zigWriteShortFloatFromOps at h
  dsimp only at h
  by_cases hzero : ops.beq (ops.abs value) (0.0 : Float) = true
  · simp only [if_pos hzero] at h
    rw [Option.some.injEq] at h
    rw [← h]
    exact shortFormBytesList_length_le (by decide) (by decide)
  · simp only [if_neg hzero] at h
    by_cases hrange : ops.lt (ops.abs value) (1e-9 : Float) ∨
        ops.le (1e15 : Float) (ops.abs value)
    · simp only [if_pos hrange] at h
      simp at h
    · simp only [if_neg hrange] at h
      by_cases hint : ops.beq (zigRoundToIntegerFromOps ops (ops.abs value))
          (ops.abs value) = true
      · simp only [if_pos hint] at h
        rw [Option.some.injEq] at h
        rw [← h]
        exact shortFormBytesList_length_le
          (by simpa using (ops.toUInt64 (ops.abs value)).toNat_lt) (by decide)
      · simp only [if_neg hint] at h
        exact zigShortSearchFromOps_length_le ops value 1 9 bytes h

private theorem zigShortFormBytes_length (ops : FloatPrimitiveOps) (f : Float)
    {t : Bytes} (ht : zigShortFormBytes ops f = some t) :
    t.length ≤ floatShortReserve := by
  unfold zigShortFormBytes at ht
  cases hw : zigWriteShortFloatFromOps ops f with
  | none => simp [hw] at ht
  | some bytes =>
      simp only [hw, Option.some.injEq] at ht
      subst t
      rw [ByteString.length_eq_size, ByteString.size_literal]
      have hlen := zigWriteShortFloatFromOps_length_le ops f bytes hw
      unfold floatShortReserve
      omega

/-- Every source short-form output fits the encoder's 32-byte reserve. -/
theorem zigShortFormBytes_bound (ops : FloatPrimitiveOps) :
    ShortFormBound
      (floatRenderersOf (fun _ : Float => literal [0x30])
        (zigShortFormBytes ops)) := by
  intro f t ht
  exact zigShortFormBytes_length ops f ht

/-- The rendered scientific bytes of a finite float, with all default-precision
formatting and grammar proved, reduce `ScientificRenderSpec` to the Ryu
correctness and finite-decode facts. -/
theorem zigRenderScientific_scientificSpec
    {t : ZigRyu64Backend}
    (hdecode : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 t bits).exponent ≠ zigSpecialExponent)
    (hbounds : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      let d := zigBinaryToDecimalF64 t bits
      d.mantissa < 100000000000000000 ∧
        (d.exponent + (digitCount d.mantissa : Int) - 1).natAbs <
          100000000000000000)
    (hmodel : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      DecimalModel
        (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)))
        (Float.ofBits bits))
    (hshort : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      ∀ (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8),
        ZigScientificSpelling neg m exp sci →
        DecimalModel (literal sci) (Float.ofBits bits) →
        digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ digitCount m)
    {f : Float} (hf : Float.isFinite f = true) :
    ScientificRenderSpec (zigRenderScientific t f) f := by
  let bits : UInt64 := Float.toBits f
  have hbitsfin : Float.isFinite (Float.ofBits bits) = true := by
    rw [zigFloat_ofBits_toBits]
    exact hf
  let d := zigBinaryToDecimalF64 t bits
  have hns : d.exponent ≠ zigSpecialExponent := hdecode bits hbitsfin
  have hfmt : zigRenderScientific t f =
      literal (zigFormatScientificPlain d) := by
    unfold zigRenderScientific
    show literal (zigFormatScientific d none) = literal (zigFormatScientificPlain d)
    rw [zigFormatScientific_default d hns]
  have hbd := hbounds bits hbitsfin
  have hspell :
      ZigScientificSpelling d.sign d.mantissa
        (d.exponent + (digitCount d.mantissa : Int) - 1)
        (zigFormatScientificPlain d) :=
    zigFormatScientificPlain_scientificSpelling d hbd.1 hbd.2
  refine ⟨d.sign, d.mantissa,
    d.exponent + (digitCount d.mantissa : Int) - 1, ?_, ?_, ?_⟩
  · rw [hfmt]
    rw [ByteString.data_toList_literal]
    exact hspell
  · rw [hfmt]
    have hdm := hmodel bits hbitsfin
    rwa [zigFloat_ofBits_toBits] at hdm
  · intro neg' m' exp' sci' hspell' hdec'
    exact hshort bits hbitsfin neg' m' exp' sci' hspell'
      (by simpa [bits, zigFloat_ofBits_toBits f] using hdec')

/-- The shape and mantissa-bound form of the scientific spec: the decode and
normalized-exponent bounds are now consequences of the `u64` backend range. -/
theorem zigRenderScientific_scientificSpec_of_shape
    {t : ZigRyu64Backend}
    (ht : ZigRyu64BackendShape t)
    (hmant : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 t bits).mantissa < 100000000000000000)
    (hmodel : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      DecimalModel
        (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)))
        (Float.ofBits bits))
    (hshort : ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      ∀ (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8),
        ZigScientificSpelling neg m exp sci →
        DecimalModel (literal sci) (Float.ofBits bits) →
        digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ digitCount m)
    {f : Float} (hf : Float.isFinite f = true) :
    ScientificRenderSpec (zigRenderScientific t f) f := by
  refine zigRenderScientific_scientificSpec
    (hdecode := zigBinaryToDecimalF64_finite_decode ht)
    (hbounds := ?_) (hmodel := hmodel) (hshort := hshort) hf
  intro bits hfin
  have hm := hmant bits hfin
  exact ⟨hm,
    zigBinaryToDecimalF64_normalized_exponent_bound ht bits hfin hm⟩

/-- One named residual float-realization gap: identifier, source, source
digest, line range, anchor, and the exact missing fact. -/
structure FloatRealizationResidualGap where
  gap : String
  source : String
  sourceSha256 : String
  lineStart : Nat
  lineEnd : Nat
  lineAnchor : String
  missing : String
deriving Repr, DecidableEq

/-- The remaining facts outside the proved renderer boundary. -/
def floatRealizationResidualGaps : List FloatRealizationResidualGap :=
  [ { gap := "zig-ryu64-table-data"
      source := zigFloatSourcePath
      sourceSha256 := zigFloatSourceSha256
      lineStart := 765
      lineEnd := 1176
      lineAnchor := "const FLOAT64_POW5_TABLE: [26]u64 = .{"
      missing := "exact FLOAT64_POW5_TABLE, FLOAT64_POW5_SPLIT/SPLIT2, FLOAT64_POW5_INV_SPLIT/SPLIT2 and offsets; that Backend64_TablesFull/Small computePow5/computeInvPow5 and mulShift64 implement the pinned binary64 interval arithmetic, including the table lower bounds giving positive Step-3 trailing-flagged vm endpoints" },
    { gap := "zig-ryu64-interval-roundtrip"
      source := zigFloatSourcePath
      sourceSha256 := zigFloatSourceSha256
      lineStart := 361
      lineEnd := 496
      lineAnchor := "pub fn binaryToDecimal(comptime T: type, bits: T, mantissa_bits: std.math.Log2Int(T), exponent_bits: u5, explicit_leading_bit: bool, comptime tables: anytype) FloatDecimal(T) {"
      missing := "the Step-4 selected mantissa upper bound (< 100000000000000000) required by decimalLength, table interval containment, the DecimalModel round trip of the Step-4 selected decimal, and that Step-4 rejects every shorter spelling (ScientificRenderSpec shortest-digit clause); the Step-4 shortest-loop and tie control is unconditional, the trailing-zero loop control is proved under positive-vm termination, and the Step-3/Step-4 decimal-exponent range is proved" },
    { gap := "zig-f64-literal-operation-lowering"
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 461
      lineEnd := 535
      lineAnchor := "inline fn roundToInteger(value: f64) f64 {"
      missing := "X3 lowering of every Zig f64 operator, comparison, @abs, the exact literals 2^52/0.5/1e-9/1e15/9007199254740992.0 and pow10_f64 entries to IEEE-754 binary64 matching Lean Float/Model, and @round to Lean Float.round" },
    { gap := "lean-float-round-opaque"
      source := "Init/Data/Float/Float.lean"
      sourceSha256 := "f2f8ac59421cbe52453ef4962101d81db27cb6fa805a782d9a83032d20ae4983"
      lineStart := 525
      lineEnd := 525
      lineAnchor := "opaque Float.round : Float → Float"
      missing := "Lean Float.round is opaque and Float.Model has no round operation, so no model-level equation for the source @round fallback is available (the source branch-model equality over Float.round is proved in zigRoundToIntegerFromOps_lean_eq_obs)" },
    { gap := "zig-f64-int-conversion-short-obs"
      source := "python/src/zigolean_dumps.zig"
      sourceSha256 := "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"
      lineStart := 485
      lineEnd := 535
      lineAnchor := "fn writeShortFloat(p: [*]u8, value: f64) ?usize {"
      missing := "the zero, negative-zero and below-1e-9 ShortObsMatches observations are proved in zigShortObsFromOps_zero_matches and zigShortObsFromOps_belowMin_matches; remaining observations of roundToInteger/@intFromFloat/@floatFromInt and /pow10_f64 for the at-least-1e15, integral and candidate-search branches matching ShortObsMatches and ShortRoundTrips (including Float.Model.toUInt64/ofUInt64 and the DecimalModel value of m/10^k), so the concrete branch model matches the D1 short-form policy observations" } ]

theorem floatRealizationResidualGaps_shape :
    floatRealizationResidualGaps.length = 5 ∧
      floatRealizationResidualGaps.all (fun r =>
        !r.gap.isEmpty && !r.source.isEmpty &&
          decide (r.sourceSha256.length = 64) &&
          !r.lineAnchor.isEmpty && !r.missing.isEmpty &&
          decide (0 < r.lineStart) &&
          decide (r.lineStart ≤ r.lineEnd)) = true := by
  decide

/-- The Step-4 entry state for a finite nonzero binary64 bit pattern. -/
def zigStep4Entry (t : ZigRyu64Backend) (bits : UInt64) : ZigStep4State :=
  zigShortestLoopFn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))

/-- The refined residual float-renderer wall.  Every field is a named missing
fact or a renderer/policy equality; the proved source composition and
formatting lemmas above transport these facts to the exact shipped spelling,
`0e0`/`-0e0`, tie/trailing-zero control and `ScientificRenderSpec`. -/
structure ZigFloatRealizationWall (t : ZigRyu64Backend)
    (ops : FloatPrimitiveOps) (r : FloatRenderers) : Prop where
  machine : FloatPrimitiveMachineWall ops
  backend_shape : ZigRyu64BackendShape t
  ryu_mantissa_bound : ∀ bits : UInt64,
    Float.isFinite (Float.ofBits bits) = true →
    (zigBinaryToDecimalF64 t bits).mantissa < 100000000000000000
  ryu_decimal_model : ∀ bits : UInt64,
    Float.isFinite (Float.ofBits bits) = true →
    DecimalModel
      (literal (zigFormatScientificPlain (zigBinaryToDecimalF64 t bits)))
      (Float.ofBits bits)
  ryu_shortest : ∀ bits : UInt64,
    Float.isFinite (Float.ofBits bits) = true →
    ∀ (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8),
      ZigScientificSpelling neg m exp sci →
      DecimalModel (literal sci) (Float.ofBits bits) →
      digitCount (zigBinaryToDecimalF64 t bits).mantissa ≤ digitCount m
  short_observation : ∀ f : Float, Float.isFinite f = true →
    ShortObsMatches f (zigShortObsFromOps ops f)
  scientific_eq : ∀ f : Float, Float.isFinite f = true →
    r.scientific f = zigRenderScientific t f
  shortForm_eq : ∀ f : Float, Float.isFinite f = true →
    r.shortForm f = zigShortFormBytes ops f
  valueText_eq : ∀ f : Float, Float.isFinite f = true →
    r.valueText f = zigValueText t ops f
  keyText_eq : ∀ f : Float, Float.isFinite f = true →
    r.keyText f = zigKeyFloatText t f
  shortPolicy : ShortFormPolicy r.shortForm
  shortBound : ShortFormBound r

/-- The scientific renderer field of the refined wall. -/
theorem zigFloatRealization_scientific_spec {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r)
    {f : Float} (hf : Float.isFinite f = true) :
    ScientificRenderSpec (zigRenderScientific t f) f :=
  zigRenderScientific_scientificSpec_of_shape h.backend_shape
    h.ryu_mantissa_bound h.ryu_decimal_model h.ryu_shortest hf

/-- The finite-decode exponent fact follows from the backend range shape. -/
theorem zigFloatRealization_finite_decode {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 t bits).exponent ≠ zigSpecialExponent :=
  zigBinaryToDecimalF64_finite_decode h.backend_shape

/-- The formatter range bounds follow from the backend shape and the selected
mantissa bound. -/
theorem zigFloatRealization_ryu_bounds {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      let d := zigBinaryToDecimalF64 t bits
      d.mantissa < 100000000000000000 ∧
        (d.exponent + (digitCount d.mantissa : Int) - 1).natAbs <
          100000000000000000 := by
  intro bits hfin
  have hm := h.ryu_mantissa_bound bits hfin
  exact ⟨hm, zigBinaryToDecimalF64_normalized_exponent_bound
    h.backend_shape bits hfin hm⟩

/-- The value-text policy follows from the renderer equality fields. -/
theorem zigFloatRealization_valuePolicy {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    ValueTextPolicy r := by
  intro f hf
  rw [h.valueText_eq f hf, h.shortForm_eq f hf, h.scientific_eq f hf]
  rfl

/-- The key-text policy follows from the renderer equality fields. -/
theorem zigFloatRealization_keyPolicy {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    KeyTextPolicy r := by
  intro f hf
  rw [h.keyText_eq f hf, h.scientific_eq f hf]
  rfl

/-- The Step-4 shortest loop preserves a positive `vm` for trailing-flagged
states: whenever the final `vm_is_trailing_zeros` flag is set, the final `vm`
stays positive provided the Step-3 trailing-flagged endpoint is positive. -/
theorem zigFloatRealization_trailing_vm_positive {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    ∀ bits : UInt64,
      Float.isFinite (Float.ofBits bits) = true →
      (zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) →
      (zigStep4Entry t bits).vmIsTrailingZeros = true →
      0 < (zigStep4Entry t bits).vm := by
  intro bits hfin hnz hflag
  let s : ZigStep4State :=
    zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits))
  have hdef : zigStep4Entry t bits = zigShortestLoopFn s := rfl
  have hflag' : (zigShortestLoopFn s).vmIsTrailingZeros = true := by
    simpa [hdef] using hflag
  have hinitFlag : s.vmIsTrailingZeros = true :=
    zigShortestLoopFn_vmIsTrailingZeros_imp s hflag'
  have hstep3Flag :
      (zigStep3Finite t (zigDecodeFiniteF64 bits)).vmIsTrailingZeros = true :=
    hinitFlag
  have hpos : 0 < s.vm :=
    h.backend_shape.step3_trailing_vm_positive bits hfin hnz hstep3Flag
  have hfinal := zigShortestLoopFn_vm_pos_of_initial s hpos hflag'
  simpa [hdef, s] using hfinal

/-- Under the Step-3 trailing endpoint positivity and the proved shortest-loop
`vm` preservation, the source Step-4 function yields a `ZigStep4Run`
(positive-`vm` trailing-relation semantics). -/
theorem zigFloatRealization_step4_run {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) {bits : UInt64}
    (hfin : Float.isFinite (Float.ofBits bits) = true)
    (hnz : zigIeeeExponent bits ≠ 0 ∨ zigIeeeMantissa bits ≠ 0) :
    ZigStep4Run (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))
      (zigStep4Fn (zigStep4Init (zigStep3Finite t (zigDecodeFiniteF64 bits)))) :=
  zigStep4RunFn _
    (fun htr => zigFloatRealization_trailing_vm_positive h bits hfin hnz
      (by simpa [zigStep4Entry] using htr))

/-- The composed source `roundToInteger` realizes the pinned branch model under
the machine primitive wall. -/
theorem zigFloatRealization_roundToInteger {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    RoundToIntegerRealization (zigRoundToIntegerFromOps ops) :=
  zigRoundToIntegerFromOps_realization h.machine

/-- The concrete short-form function realizes the observation model under the
short-observation bridge. -/
theorem zigFloatRealization_shortForm_observation {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    ShortFormObservationRealization (zigShortFormBytes ops) :=
  zigShortForm_observation_of_obs h.short_observation

/-- The renderers relate to the source bundle by the wall's equality fields. -/
theorem zigFloatRealization_renderer_eqs {t : ZigRyu64Backend}
    {ops : FloatPrimitiveOps} {r : FloatRenderers}
    (h : ZigFloatRealizationWall t ops r) :
    (∀ f : Float, Float.isFinite f = true →
      r.scientific f = (zigFloatSourceFunctions t ops).renderScientific f) ∧
    (∀ f : Float, Float.isFinite f = true →
      r.shortForm f = (zigFloatSourceFunctions t ops).writeShortFloat f) ∧
    (∀ f : Float, Float.isFinite f = true →
      r.valueText f = (zigFloatSourceFunctions t ops).floatValueText f) ∧
    (∀ f : Float, Float.isFinite f = true →
      r.keyText f = (zigFloatSourceFunctions t ops).keyFloatText f) :=
  ⟨h.scientific_eq, h.shortForm_eq, h.valueText_eq, h.keyText_eq⟩

/-! ## Concrete format, zero and tie witnesses -/

theorem witness_zigFormatScientific_zero :
    zigFormatScientificPlain { mantissa := 0, exponent := 0, sign := false } =
        [0x30, 0x65, 0x30] ∧
      zigFormatScientificPlain { mantissa := 0, exponent := 0, sign := true } =
        [0x2D, 0x30, 0x65, 0x30] := by
  decide

theorem witness_zigFormatScientific_precision_single :
    zigFormatScientificPrecision
        { mantissa := 5, exponent := 0, sign := false } 2 =
      [0x35, 0x2E, 0x30, 0x30, 0x65, 0x30] := by
  decide

theorem witness_zigFormatScientific_precision_pad :
    zigFormatScientificPrecision
        { mantissa := 1234, exponent := 0, sign := false } 5 =
      [0x31, 0x2E, 0x32, 0x33, 0x34, 0x30, 0x30, 0x65, 0x33] := by
  decide

theorem witness_zigFormatScientific_precision_truncate :
    zigFormatScientificPrecision
        { mantissa := 1234, exponent := 0, sign := false } 2 =
      [0x31, 0x2E, 0x32, 0x33, 0x65, 0x33] := by
  decide

theorem witness_zigFormatScientific_15eMinus1 :
    zigFormatScientificPlain { mantissa := 15, exponent := -2, sign := false } =
      [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x31] := by
  decide

theorem witness_zigCopySpecialStr :
    zigCopySpecialStr
        ({ mantissa := 0, exponent := zigSpecialExponent, sign := false } : ZigFloatDecimal) =
          [0x69, 0x6E, 0x66] ∧
      zigCopySpecialStr
        ({ mantissa := 1, exponent := zigSpecialExponent, sign := true } : ZigFloatDecimal) =
          [0x2D, 0x6E, 0x61, 0x6E] := by
  decide

theorem witness_zigDecode_mmShift_minNormal :
    (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).ieeeExponent = 1 ∧
      (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).ieeeMantissa = 0 ∧
      (zigDecodeFiniteF64 (UInt64.ofNat 0x0010000000000000)).mmShift = 0 := by
  decide

theorem witness_zigStep4_step :
    zigStep4Step
        { vr := 120, vp := 130, vm := 100, vrIsTrailingZeros := true,
          vmIsTrailingZeros := true, removed := 0, lastRemovedDigit := 0 } =
      { vr := 12, vp := 13, vm := 10, vrIsTrailingZeros := true,
        vmIsTrailingZeros := true, removed := 1, lastRemovedDigit := 0 } := by
  decide

theorem witness_zigStep4_even_tie_rounds_down :
    let s : ZigStep4State :=
      { vr := 12, vp := 12, vm := 11, vrIsTrailingZeros := true,
        vmIsTrailingZeros := false, removed := 1, lastRemovedDigit := 5 }
    zigStep4TieLast s = 4 ∧ zigStep4Mantissa false s = 12 := by
  decide

theorem witness_zigStep4_odd_tie_rounds_up :
    let s : ZigStep4State :=
      { vr := 13, vp := 13, vm := 11, vrIsTrailingZeros := true,
        vmIsTrailingZeros := false, removed := 1, lastRemovedDigit := 5 }
    zigStep4TieLast s = 5 ∧ zigStep4Mantissa false s = 14 := by
  decide

#print axioms zigFloatRyuSlices_shape
#print axioms digitCount_eq_of_bounds
#print axioms decimalDigitList_ne'
#print axioms head_decimalDigitList
#print axioms zigDecimalLength_eq_digitCount
#print axioms zigWriteDecimal_length
#print axioms zigWriteDecimal_eq_drop
#print axioms zigWriteDecimal_digitCount
#print axioms zigScientificExponentBytes_eq_keyExponentBytes
#print axioms zigFormatScientificPlain_eq_spelling
#print axioms zigBinaryToDecimalF64_zero
#print axioms zigBinaryToDecimalF64_negZero
#print axioms zigIeeeExponent_eq_unpackExponent_toNat
#print axioms unpack_float_ofBits
#print axioms float_ofBits_ieeeExponent_ne_2047
#print axioms zigMulShift64_lt
#print axioms zigStep3Finite_endpoints_lt
#print axioms zigDecodeFiniteF64_e2_bounds
#print axioms zigStep3Finite_e10_bounds
#print axioms zigBinaryToDecimalF64_exponent_bounds
#print axioms zigBinaryToDecimalF64_finite_decode
#print axioms zigBinaryToDecimalF64_normalized_exponent_bound
#print axioms zigShortestLoopFn_run
#print axioms zigTrailingLoopFn_run
#print axioms zigStep4RunFn
#print axioms zigStep4Cond_vp_ge_ten
#print axioms zigShortestLoop_step_digits
#print axioms zigTrailingLoop_step_digits
#print axioms zigShortestLoop_final_no_further_reduction
#print axioms zigTrailingLoop_final_vm_nondivisible
#print axioms zigStep4TieLast_even_tie
#print axioms zigStep4TieLast_other
#print axioms zigStep4RoundUp_even_tie_down
#print axioms zigFormatScientific_special
#print axioms zigFormatScientific_default
#print axioms zigFormatScientificPlain_scientificSpelling
#print axioms zigFormatScientificPlain_length_le
#print axioms formatScientific_pin_shape
#print axioms zigWriteDecimal_digit_bounds
#print axioms zigDecimalLength_pos
#print axioms zigFormatScientificPrecision_grammar
#print axioms zigFormatScientific_default_grammar
#print axioms zigFormatScientific_zero_forms
#print axioms zigFormatScientific_special_bytes
#print axioms floatPrimitiveWall_of_machineWall
#print axioms zigRoundToIntegerFromOps_realization
#print axioms leanFloatOps_machineWall
#print axioms zigRoundToIntegerFromOps_lean_eq_obs
#print axioms zigRoundToIntegerFromOps_lean_realization
#print axioms zigShortSearchFromOps_eq_aux
#print axioms zigWriteShortFloatFromOps_eq_source
#print axioms zigFloat_ofBits_toBits
#print axioms zigFloatSourceFunctions_valueText_composition
#print axioms zigFloatSourceFunctions_keyText_composition
#print axioms zigShortForm_observation_of_obs
#print axioms zigShortObsFromOps_zero_matches
#print axioms zigShortObsFromOps_belowMin_matches
#print axioms zigShortFormBytes_bound
#print axioms zigRenderScientific_scientificSpec
#print axioms zigRenderScientific_scientificSpec_of_shape
#print axioms floatRealizationResidualGaps_shape
#print axioms zigFloatRealization_scientific_spec
#print axioms zigFloatRealization_finite_decode
#print axioms zigFloatRealization_ryu_bounds
#print axioms zigFloatRealization_valuePolicy
#print axioms zigFloatRealization_keyPolicy
#print axioms zigFloatRealization_trailing_vm_positive
#print axioms zigFloatRealization_step4_run
#print axioms zigFloatRealization_roundToInteger
#print axioms zigFloatRealization_shortForm_observation
#print axioms zigFloatRealization_renderer_eqs
#print axioms witness_zigFormatScientific_zero
#print axioms witness_zigFormatScientific_precision_single
#print axioms witness_zigFormatScientific_precision_pad
#print axioms witness_zigFormatScientific_precision_truncate
#print axioms witness_zigFormatScientific_15eMinus1
#print axioms witness_zigCopySpecialStr
#print axioms witness_zigDecode_mmShift_minNormal
#print axioms witness_zigStep4_step
#print axioms witness_zigStep4_even_tie_rounds_down
#print axioms witness_zigStep4_odd_tie_rounds_up

end Zjson.Theory.ZigSubset.Encoder
