/-
Source pins and pure denotations for the `zigolean_tiny_ext.zig` scalar helper
functions used by the remaining tiny-builder methods: `isDigit`, `isRunEnd`,
`isNoncharacter`, the `hex_nibble` table, `hex4At` and the `pow10` table.

The helper predicates reuse the existing source-closure models for the shared
token table and code-point predicates; the tiny `hex4At` reads four consecutive
bytes as the little-endian word of the pinned 64-bit target and computes the
same nibble validity/code-point expression as `SourceClosure.hex4Ok` /
`SourceClosure.hex4Cp`.  The `pow10` table is the same 23-entry exact binary64
table as the fused number path (`SourceFormsClosures.pow10FusedFloats`).
-/
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.Theory.ZigSubset.SourceClosure.Hex4
import Zjson.Theory.ZigSubset.SourceClosure.Noncharacter
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Exact source pins for the tiny scalar helpers -/

def tinyHelperSourcePins :
    List (String × String × Nat × Nat × String) :=
  [ ("tiny token_end", "python/src/zigolean_tiny_ext.zig", 43, 47,
      "const token_end: [256]bool = blk: {\n" ++
      "    var t: [256]bool = @splat(false);\n" ++
      "    for ([_]u8{ ' ', '\\t', '\\n', '\\r', '{', '}', '[', ']', ',', ':', '\"' }) |c| t[c] = true;\n" ++
      "    break :blk t;\n" ++
      "};")
  , ("tiny isWs", "python/src/zigolean_tiny_ext.zig", 49, 51,
      "inline fn isWs(c: u8) bool {\n" ++
      "    return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t';\n" ++
      "}")
  , ("tiny isDigit", "python/src/zigolean_tiny_ext.zig", 53, 55,
      "inline fn isDigit(c: u8) bool {\n" ++
      "    return c >= '0' and c <= '9';\n" ++
      "}")
  , ("tiny isRunEnd", "python/src/zigolean_tiny_ext.zig", 57, 59,
      "inline fn isRunEnd(c: u8) bool {\n" ++
      "    return token_end[c];\n" ++
      "}")
  , ("tiny isNoncharacter", "python/src/zigolean_tiny_ext.zig", 61, 63,
      "fn isNoncharacter(cp: u32) bool {\n" ++
      "    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;\n" ++
      "}")
  , ("tiny hex_nibble", "python/src/zigolean_tiny_ext.zig", 65, 79,
      "/// A hex digit's value, or `0xFF` when the byte is not one.\n" ++
      "const hex_nibble: [256]u8 = blk: {\n" ++
      "    var t: [256]u8 = @splat(0xFF);\n" ++
      "    var c: usize = 0;\n" ++
      "    while (c < 256) : (c += 1) {\n" ++
      "        const b: u8 = @intCast(c);\n" ++
      "        t[c] = switch (b) {\n" ++
      "            '0'...'9' => b - '0',\n" ++
      "            'a'...'f' => b - 'a' + 10,\n" ++
      "            'A'...'F' => b - 'A' + 10,\n" ++
      "            else => 0xFF,\n" ++
      "        };\n" ++
      "    }\n" ++
      "    break :blk t;\n" ++
      "};")
  , ("tiny hex4At", "python/src/zigolean_tiny_ext.zig", 81, 89,
      "inline fn hex4At(p: [*]const u8) ?u32 {\n" ++
      "    const w = @as(*align(1) const u32, @ptrCast(p)).*;\n" ++
      "    const h0: u32 = hex_nibble[@intCast(w & 0xFF)];\n" ++
      "    const h1: u32 = hex_nibble[@intCast((w >> 8) & 0xFF)];\n" ++
      "    const h2: u32 = hex_nibble[@intCast((w >> 16) & 0xFF)];\n" ++
      "    const h3: u32 = hex_nibble[@intCast(w >> 24)];\n" ++
      "    if ((h0 | h1 | h2 | h3) >= 16) return null;\n" ++
      "    return (h0 << 12) | (h1 << 8) | (h2 << 4) | h3;\n" ++
      "}")
  , ("tiny pow10", "python/src/zigolean_tiny_ext.zig", 91, 97,
      "/// The exact powers of ten a decimal's binary scaling can use, the same table\n" ++
      "/// and the same construction rule as the single pass's number path.\n" ++
      "const pow10 = [_]f64{\n" ++
      "    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,\n" ++
      "    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,\n" ++
      "    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,\n" ++
      "};") ]

private def tinyHelperJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyHelperJoinLines xs

private def tinyHelperSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then
      some (tinyHelperJoinLines seg)
    else none

#eval do
  for entry in tinyHelperSourcePins do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match tinyHelperSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"tiny helper source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"tiny helper source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"tiny helper source slices: {tinyHelperSourcePins.length} rows, all exact inclusive line texts match"

/-! ## Predicate and scalar models -/

/-- The source `isWs` predicate (`zigolean_tiny_ext.zig:49-51`); this is the
same predicate as the literal-pilot helper. -/
def tinyIsWsByte (c : UInt8) : Bool :=
  c == 0x20 || c == 0x0A || c == 0x0D || c == 0x09

theorem tinyIsWsByte_eq (c : UInt8) :
    tinyIsWsByte c = tinyIsWs c := by
  unfold tinyIsWsByte tinyIsWs
  rfl

/-- The source `isDigit` predicate (`zigolean_tiny_ext.zig:53-55`). -/
def tinyIsDigit (c : UInt8) : Bool :=
  decide (0x30 ≤ c) && decide (c ≤ 0x39)

/-- The source `isRunEnd` predicate (`zigolean_tiny_ext.zig:43-47,57-59`). -/
def tinyIsRunEnd (c : UInt8) : Bool :=
  Zjson.ParserProof.ModelFused.isRunEnd c

/-- The source `isNoncharacter` predicate (`zigolean_tiny_ext.zig:61-63`). -/
def tinyIsNoncharacter (cp : Nat) : Bool :=
  (decide (0xFDD0 ≤ cp) && decide (cp ≤ 0xFDEF)) ||
    decide (cp &&& 0xFFFE = 0xFFFE)

theorem tinyIsNoncharacter_eq_IsNoncharacter (cp : Nat) :
    tinyIsNoncharacter cp = LeanLLVM.JSON.IsNoncharacter cp := by
  unfold tinyIsNoncharacter
  exact (isNoncharacter_bridge cp).symm

/-- The source `hex_nibble` table entry as a natural number. -/
def tinyHexNibble (b : UInt8) : Nat := hexNibbleByte b

theorem tinyHexNibble_lt256 (b : UInt8) : tinyHexNibble b < 256 := by
  have hb := b.toNat_lt
  unfold tinyHexNibble hexNibbleByte
  by_cases h1 : 0x30 ≤ b ∧ b ≤ 0x39
  · simp [h1]
    omega
  · simp only [h1, if_false]
    by_cases h2 : 0x61 ≤ b ∧ b ≤ 0x66
    · simp [h2]
      omega
    · simp only [h2, if_false]
      by_cases h3 : 0x41 ≤ b ∧ b ≤ 0x46
      · simp [h3]
        omega
      · simp [h3]

/-- Pure model of `hex4At` over four consecutive bytes `get p`, `get (p+1)`,
`get (p+2)`, `get (p+3)`.  The source reads an unaligned little-endian u32
and indexes the pinned nibble table; the little-endian order is explicit here. -/
def tinyHex4At (get : Nat → UInt8) (p : Nat) : Option Nat :=
  let h0 := tinyHexNibble (get p)
  let h1 := tinyHexNibble (get (p + 1))
  let h2 := tinyHexNibble (get (p + 2))
  let h3 := tinyHexNibble (get (p + 3))
  if (h0 ||| h1 ||| h2 ||| h3) ≥ 16 then none
  else
    some ((h0 <<< 12) ||| (h1 <<< 8) ||| (h2 <<< 4) ||| h3)

/-- The tiny `hex4At` denotation agrees with the shared `hex4Ok`/`hex4Cp`
source expression on any four concrete bytes. -/
theorem tinyHex4At_eq_hex4 (get : Nat → UInt8) (p : Nat)
    (b0 b1 b2 b3 : UInt8)
    (hb0 : get p = b0) (hb1 : get (p + 1) = b1)
    (hb2 : get (p + 2) = b2) (hb3 : get (p + 3) = b3) :
    tinyHex4At get p =
      if hex4Ok b0 b1 b2 b3 then some (hex4Cp b0 b1 b2 b3) else none := by
  dsimp only [tinyHex4At]
  simp only [hb0, hb1, hb2, hb3, tinyHexNibble]
  by_cases h : (hexNibbleByte b0 ||| hexNibbleByte b1 |||
      hexNibbleByte b2 ||| hexNibbleByte b3) ≥ 16
  · have hge : 16 ≤ (hexNibbleByte b0 ||| hexNibbleByte b1 |||
        hexNibbleByte b2 ||| hexNibbleByte b3) := by omega
    have hfalse : hex4Ok b0 b1 b2 b3 = false := by
      unfold hex4Ok
      exact decide_eq_false (by omega)
    simp [hge, hfalse]
  · have hgeFalse : ¬ (16 ≤ (hexNibbleByte b0 ||| hexNibbleByte b1 |||
        hexNibbleByte b2 ||| hexNibbleByte b3)) := by omega
    have hlt : (hexNibbleByte b0 ||| hexNibbleByte b1 |||
        hexNibbleByte b2 ||| hexNibbleByte b3) < 16 := by omega
    have htrue : hex4Ok b0 b1 b2 b3 = true := by
      unfold hex4Ok
      exact decide_eq_true hlt
    have hlt' : (hexNibbleByte b0 ||| (hexNibbleByte b1 |||
        (hexNibbleByte b2 ||| hexNibbleByte b3))) < 16 := by
      simpa [Nat.or_assoc] using hlt
    simp [hgeFalse, hlt', htrue, hex4Cp, Nat.shiftLeft_eq,
      Nat.or_assoc, Nat.or_comm]

theorem tinyHex4At_some_iff (get : Nat → UInt8) (p cp : Nat) :
    tinyHex4At get p = some cp ↔
      (tinyHexNibble (get p) ||| tinyHexNibble (get (p + 1)) |||
        tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3))) < 16 ∧
      cp = ((tinyHexNibble (get p) <<< 12) |||
        (tinyHexNibble (get (p + 1)) <<< 8) |||
        (tinyHexNibble (get (p + 2)) <<< 4) |||
        tinyHexNibble (get (p + 3))) := by
  dsimp only [tinyHex4At]
  by_cases h : (tinyHexNibble (get p) ||| tinyHexNibble (get (p + 1)) |||
      tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3))) ≥ 16
  · have hge : 16 ≤ (tinyHexNibble (get p) ||| tinyHexNibble (get (p + 1)) |||
        tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3))) := by
      omega
    have hlt : ¬ ((tinyHexNibble (get p) ||| tinyHexNibble (get (p + 1)) |||
        tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3))) < 16) := by
      omega
    simp [hge, hlt]
  · have hgeFalse : ¬ (16 ≤ (tinyHexNibble (get p) |||
        tinyHexNibble (get (p + 1)) |||
        tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3)))) := by
      omega
    have hlt : (tinyHexNibble (get p) ||| tinyHexNibble (get (p + 1)) |||
        tinyHexNibble (get (p + 2)) ||| tinyHexNibble (get (p + 3))) < 16 := by
      omega
    simp [hgeFalse, hlt, eq_comm]

/-- The tiny `pow10` table is the exact 23-entry table used by the fused
number path (`1e0` through `1e22`). -/
def tinyPow10 : List Float := pow10FusedFloats

theorem tinyPow10_length : tinyPow10.length = 23 := by
  unfold tinyPow10
  exact pow10Fused_bits_are_ieee.1

theorem tinyPow10_eq_bits :
    tinyPow10 = pow10FusedBits.map
      (fun bits => Float.ofBits (UInt64.ofNat bits)) := by
  unfold tinyPow10
  exact pow10Fused_bits_are_ieee.2.2

/-- The source `pow10[e10]` table lookup with the source's 0..22 domain. -/
def tinyPow10At (e : Nat) : Option Float :=
  match tinyPow10[e]? with
  | some v => some v
  | none => none

theorem tinyPow10At_of_lt {e : Nat} (he : e < 23) :
    tinyPow10At e = some (pow10FusedFloats.getD e 0) := by
  have hlen : pow10FusedFloats.length = 23 := pow10Fused_bits_are_ieee.1
  unfold tinyPow10At tinyPow10
  have hlt : e < pow10FusedFloats.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  simp [List.getD_eq_getElem?_getD, hlt]

/-! ## Non-vacuity witnesses -/

private def tinyByteString (b0 b1 b2 b3 : UInt8) : Nat → UInt8
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => 0

theorem witness_tinyHex4At_accept :
    tinyHex4At (tinyByteString 0x30 0x61 0x46 0x39) 0 = some 0x0AF9 := by
  decide

theorem witness_tinyHex4At_reject :
    tinyHex4At (tinyByteString 0x30 0x78 0x30 0x30) 0 = none := by
  decide

theorem witness_tinyIsNoncharacter_values :
    tinyIsNoncharacter 0xFDD0 = true ∧
      tinyIsNoncharacter 0xFDEF = true ∧
      tinyIsNoncharacter 0x10FFFE = true ∧
      tinyIsNoncharacter 0xFDCF = false ∧
      tinyIsNoncharacter 0x41 = false := by
  decide

theorem witness_tinyPow10_endpoints :
    tinyPow10[0]? = some (Float.ofBits 0x3FF0000000000000) ∧
      tinyPow10[22]? = some (Float.ofBits 0x4480F0CF064DD592) ∧
      tinyPow10.length = 23 := by
  decide

theorem witness_tinyIsDigit_runEnd :
    tinyIsDigit 0x30 = true ∧ tinyIsDigit 0x39 = true ∧
      tinyIsDigit 0x2F = false ∧ tinyIsDigit 0x3A = false ∧
      tinyIsRunEnd 0x20 = true ∧ tinyIsRunEnd 0x22 = true ∧
      tinyIsRunEnd 0x41 = false := by
  decide

#print axioms tinyIsWsByte_eq
#print axioms tinyHexNibble_lt256
#print axioms tinyIsNoncharacter_eq_IsNoncharacter
#print axioms tinyHex4At_eq_hex4
#print axioms tinyHex4At_some_iff
#print axioms tinyPow10_length
#print axioms tinyPow10_eq_bits
#print axioms tinyPow10At_of_lt
#print axioms witness_tinyHex4At_accept
#print axioms witness_tinyHex4At_reject
#print axioms witness_tinyIsNoncharacter_values
#print axioms witness_tinyPow10_endpoints
#print axioms witness_tinyIsDigit_runEnd

end Zjson.MemoryBridge
