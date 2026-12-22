/-
Source-level denotation for the shipped float-key text reformatting
`keyFloatText` (`python/src/zigolean_dumps.zig:271-354`).

The slice is pinned by exact text and SHA-256 digest.  The model keeps the
source algorithm over the scientific renderer's byte spelling: optional minus,
first lowercase `e` split, signed decimal exponent parse, dot-skipped mantissa
digits, the positional branch for `-5 ≤ exp < 16` with its integer `.0` and
leading-zero forms, and the scientific branch with explicit exponent sign and
unpadded magnitude.  The concrete `std.fmt.float.render` scientific renderer
and the corrected shipped source contract are established in
`EncoderFloatRealization` and `EncoderFloatSourceContract`
(`FloatRendererSourceContract`, `zigFloatRendererSourceContract_proved`); this
module proves the source's pure reformatting equals D1's `KeyTextPolicy` text
for every accepted scientific spelling.  `Encoder.Checks` verifies the source
pin anchor and digest shape.
-/
import Zjson.Python.Dumps
import Zjson.Theory.ZigSubset.Encoder.DecimalTextSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Pinned source text -/

/-- Exact text of `keyFloatText`
(`python/src/zigolean_dumps.zig:271-354`),
sha256 `9e886ddeccf1808d4415dcf664d877a73a0bdfff783ff18481a902747158bf06`. -/
private def keyFloatTextSourceTextTail : String :=
  "    var sci_buf: [64]u8 = undefined;\n" ++
  "    const sci = std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch\n" ++
  "        return error.NoMemory;\n" ++
  "    var w: usize = 0;\n" ++
  "    var i: usize = 0;\n" ++
  "    if (sci[0] == '-') {\n" ++
  "        out[w] = '-';\n" ++
  "        w += 1;\n" ++
  "        i = 1;\n" ++
  "    }\n" ++
  "    var e_pos = i;\n" ++
  "    while (sci[e_pos] != 'e') : (e_pos += 1) {}\n" ++
  "    const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;\n" ++
  "\n" ++
  "    var digits: [24]u8 = undefined;\n" ++
  "    var nd: usize = 0;\n" ++
  "    for (sci[i..e_pos]) |ch| {\n" ++
  "        if (ch == '.') continue;\n" ++
  "        digits[nd] = ch;\n" ++
  "        nd += 1;\n" ++
  "    }\n" ++
  "\n" ++
  "    if (exp >= -5 and exp < 16) {\n" ++
  "        if (exp < 0) {\n" ++
  "            out[w] = '0';\n" ++
  "            out[w + 1] = '.';\n" ++
  "            w += 2;\n" ++
  "            var zeros: i32 = -exp - 1;\n" ++
  "            while (zeros > 0) : (zeros -= 1) {\n" ++
  "                out[w] = '0';\n" ++
  "                w += 1;\n" ++
  "            }\n" ++
  "            @memcpy(out[w..][0..nd], digits[0..nd]);\n" ++
  "            w += nd;\n" ++
  "        } else {\n" ++
  "            const int_len: usize = @intCast(exp + 1);\n" ++
  "            if (nd <= int_len) {\n" ++
  "                @memcpy(out[w..][0..nd], digits[0..nd]);\n" ++
  "                w += nd;\n" ++
  "                var zeros = int_len - nd;\n" ++
  "                while (zeros > 0) : (zeros -= 1) {\n" ++
  "                    out[w] = '0';\n" ++
  "                    w += 1;\n" ++
  "                }\n" ++
  "                out[w] = '.';\n" ++
  "                out[w + 1] = '0';\n" ++
  "                w += 2;\n" ++
  "            } else {\n" ++
  "                @memcpy(out[w..][0..int_len], digits[0..int_len]);\n" ++
  "                w += int_len;\n" ++
  "                out[w] = '.';\n" ++
  "                w += 1;\n" ++
  "                const rest = nd - int_len;\n" ++
  "                @memcpy(out[w..][0..rest], digits[int_len..nd]);\n" ++
  "                w += rest;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        out[w] = digits[0];\n" ++
  "        w += 1;\n" ++
  "        if (nd > 1) {\n" ++
  "            out[w] = '.';\n" ++
  "            w += 1;\n" ++
  "            @memcpy(out[w..][0..nd - 1], digits[1..nd]);\n" ++
  "            w += nd - 1;\n" ++
  "        }\n" ++
  "        out[w] = 'e';\n" ++
  "        w += 1;\n" ++
  "        if (exp < 0) {\n" ++
  "            out[w] = '-';\n" ++
  "        } else {\n" ++
  "            out[w] = '+';\n" ++
  "        }\n" ++
  "        w += 1;\n" ++
  "        const magnitude: u32 = if (exp < 0) @intCast(-@as(i64, exp)) else @intCast(exp);\n" ++
  "        var num_buf: [8]u8 = undefined;\n" ++
  "        const num = std.fmt.bufPrint(&num_buf, \"{d}\", .{magnitude}) catch return error.NoMemory;\n" ++
  "        @memcpy(out[w..][0..num.len], num);\n" ++
  "        w += num.len;\n" ++
  "    }\n" ++
  "    return out[0..w];\n" ++
  "}\n"

def keyFloatTextSourceText : String :=
  ("pub fn keyFloatText(out: *[key_text_cap]u8, value: f64) EncodeError![]const u8 {\n" ++
   "    if (!std.math.isFinite(value)) return \"null\";\n") ++
  keyFloatTextSourceTextTail

def keyFloatTextSha256 : String :=
  "9e886ddeccf1808d4415dcf664d877a73a0bdfff783ff18481a902747158bf06"

theorem keyFloatText_pin_shape :
    keyFloatTextSourceText.length > 0 ∧ keyFloatTextSha256.length = 64 := by
  constructor
  · unfold keyFloatTextSourceText
    simp only [String.length_append]
    have h1 : ("pub fn keyFloatText(out: *[key_text_cap]u8, value: f64) EncodeError![]const u8 {\n").length > 0 := by decide
    omega
  · decide

/-! ## Byte-model helpers -/

private theorem data_toList_append (a b : ByteString) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [← ByteString.toList_eq_data_toList (a ++ b), ByteString.toList_append,
    ByteString.toList_eq_data_toList a, ByteString.toList_eq_data_toList b]

private theorem decimalDigitList_digit (m : Nat) :
    ∀ b ∈ decimalDigitList m, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
  intro b hb
  simp only [decimalDigitList, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hd := (Char.isDigit_iff_toNat (c := c)).mp
    (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  obtain ⟨h1, h2⟩ := hd
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  have hcval : c.toNat < 256 := by omega
  have hR : (UInt8.ofNat c.toNat).toNat = c.toNat :=
    UInt8.toNat_ofNat_of_lt' hcval
  have hL30 : (0x30 : UInt8).toNat = 48 := by decide
  have hL39 : (0x39 : UInt8).toNat = 57 := by decide
  constructor
  · rw [UInt8.le_iff_toNat_le, hR, hL30]; omega
  · rw [UInt8.le_iff_toNat_le, hR, hL39]; omega

private theorem decimalDigitList_ne (m : Nat) : decimalDigitList m ≠ [] := by
  intro h
  have h2 := congrArg List.length h
  simp only [decimalDigitList, List.length_map, List.length_nil] at h2
  have hpos := Nat.length_toDigits_pos (b := 10) (n := m)
  omega

private theorem decimalDigitList_no_byte (m : Nat) {x : UInt8} (hx : x ∈ decimalDigitList m) :
    x ≠ 0x2D ∧ x ≠ 0x2E ∧ x ≠ 0x65 ∧ x ≠ 0x45 := by
  have hb := decimalDigitList_digit m x hx
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [UInt8.le_iff_toNat_le, h30] at hb
  rw [UInt8.le_iff_toNat_le, h39] at hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hv : x.toNat = 45 := by rw [h]; exact UInt8.toNat_ofNat_of_lt' (by decide)
    omega
  · intro h
    have hv : x.toNat = 46 := by rw [h]; exact UInt8.toNat_ofNat_of_lt' (by decide)
    omega
  · intro h
    have hv : x.toNat = 101 := by rw [h]; exact UInt8.toNat_ofNat_of_lt' (by decide)
    omega
  · intro h
    have hv : x.toNat = 69 := by rw [h]; exact UInt8.toNat_ofNat_of_lt' (by decide)
    omega

private theorem parseDigits_foldl_digits (l : List UInt8)
    (hdig : ∀ b ∈ l, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39) :
    ∀ v0 n0 : Nat,
      l.foldl (fun acc (b : UInt8) =>
        if 0x30 ≤ b ∧ b ≤ 0x39 then
          match acc with
          | some (v, n) => some (v * 10 + (b.toNat - 0x30), n + 1)
          | none => none
        else none) (some (v0, n0)) =
      some (v0 * 10 ^ l.length + digitsVal l, n0 + l.length) := by
  induction l with
  | nil =>
      intro v0 n0
      simp [digitsVal]
  | cons b t ih =>
      intro v0 n0
      have hb := hdig b (by simp)
      have ht : ∀ x ∈ t, (0x30 : UInt8) ≤ x ∧ x ≤ 0x39 := by
        intro x hx; exact hdig x (by simp [hx])
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (if 0x30 ≤ b ∧ b ≤ 0x39 then
          match (some (v0, n0) : Option (Nat × Nat)) with
          | some (v, n) => some (v * 10 + (b.toNat - 0x30), n + 1)
          | none => none
        else none) =
        some (v0 * 10 + (b.toNat - 0x30), n0 + 1) := by
        rw [if_pos hb]
      rw [hstep]
      rw [ih ht (v0 * 10 + (b.toNat - 0x30)) (n0 + 1)]
      apply congrArg some
      apply Prod.ext
      · rw [digitsVal_cons b t]
        rw [Nat.pow_succ, Nat.mul_comm (10 ^ t.length) 10, Nat.add_mul]
        rw [Nat.mul_assoc v0 10 (10 ^ t.length)]
        rw [Nat.add_assoc]
      · omega

private theorem parseDigits_of_digits (l : List UInt8)
    (hdig : ∀ b ∈ l, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39) :
    parseDigits l = some (digitsVal l, l.length) := by
  unfold parseDigits
  have h := parseDigits_foldl_digits l hdig 0 0
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
  exact h

private theorem parseDigits_decimalDigitList (m : Nat) :
    parseDigits (decimalDigitList m) = some (m, digitCount m) := by
  have h := parseDigits_of_digits (decimalDigitList m) (decimalDigitList_digit m)
  rw [h, digitsVal_decimalDigitList]
  rfl

private theorem parseDigits_single_digit (d : UInt8)
    (hd : (0x30 : UInt8) ≤ d ∧ d ≤ 0x39) :
    parseDigits [d] = some (d.toNat - 0x30, 1) := by
  unfold parseDigits
  simp [hd]

private theorem parseDigits_tail_digits (l : List UInt8)
    (hdig : ∀ b ∈ l, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39) :
    parseDigits l = some (digitsVal l, l.length) :=
  parseDigits_of_digits l hdig

/-! ## `keyFloatText` finite model -/

def keyFloatDefaultBytes : List UInt8 := [0x6E, 0x75, 0x6C, 0x6C]

def keyMantissaBody (m : Nat) : List UInt8 :=
  match decimalDigitList m with
  | [] => []
  | d :: rest => if rest.isEmpty then [d] else d :: 0x2E :: rest

def keyMantissaBytes (neg : Bool) (m : Nat) : List UInt8 :=
  (if neg then [0x2D] else []) ++ keyMantissaBody m

def keyExponentBytes (exp : Int) : List UInt8 :=
  (if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs

/-- A scientific spelling of `±m × 10^exp`: optional `-`, the mantissa digits
with a point after the leading digit when there is more than one digit,
lowercase `e`, and the exponent bytes optionally carrying a leading `+`. -/
def ScientificSpelling (neg : Bool) (m : Nat) (exp : Int) (sci : List UInt8) : Prop :=
  sci = keyMantissaBytes neg m ++ 0x65 :: keyExponentBytes exp ∨
    (0 ≤ exp ∧
      sci = keyMantissaBytes neg m ++ 0x65 :: (0x2B :: keyExponentBytes exp))

def parseNatDigits (l : List UInt8) : Option Nat :=
  if l.isEmpty then none
  else if l.all (fun b => decide ((0x30 : UInt8) ≤ b ∧ b ≤ 0x39)) then
    some (digitsVal l)
  else none

def parseIntSource : List UInt8 → Option Int
  | 0x2D :: ds =>
      match parseNatDigits ds with
      | some n => some (-(n : Int))
      | none => none
  | 0x2B :: ds =>
      match parseNatDigits ds with
      | some n => some (n : Int)
      | none => none
  | l =>
      match parseNatDigits l with
      | some n => some (n : Int)
      | none => none

/-- The source's finite `keyFloatText` reformatting over the scientific
renderer bytes. -/
def keyFloatTextFiniteSource (sci : List UInt8) : Option (List UInt8) :=
  let (neg, rest) :=
    match sci with
    | 0x2D :: t => (true, t)
    | _ => (false, sci)
  let (mant, expPart) := breakOn (fun b => b = 0x65) rest
  match parseIntSource expPart with
  | none => none
  | some exp =>
      let digits := mant.filter (fun b => decide (b ≠ 0x2E))
      let nd := digits.length
      some <|
        (if neg then [0x2D] else []) ++
        (if -5 ≤ exp ∧ exp < 16 then
          if exp < 0 then
            [0x30, 0x2E] ++ List.replicate (Int.toNat (-exp - 1)) 0x30 ++ digits
          else
            let intLen := exp.toNat + 1
            if nd ≤ intLen then
              digits ++ List.replicate (intLen - nd) 0x30 ++ [0x2E, 0x30]
            else
              digits.take intLen ++ [0x2E] ++ digits.drop intLen
        else
          digits.take 1 ++
            (if 1 < nd then [0x2E] ++ digits.drop 1 else []) ++
            [0x65] ++
            (if exp < 0 then [0x2D] ++ decimalDigitList exp.natAbs
             else [0x2B] ++ decimalDigitList exp.toNat))

def keyFloatTextSource (finite : Bool) (sci : List UInt8) :
    Except SourceError (List UInt8) :=
  if finite then
    match keyFloatTextFiniteSource sci with
    | some bytes => .ok bytes
    | none => .error .noMemory
  else
    .ok keyFloatDefaultBytes

theorem keyFloatText_source_nonfinite (sci : List UInt8) :
    keyFloatTextSource false sci = .ok keyFloatDefaultBytes := rfl

/-! ## Parsing facts -/

private theorem parseNatDigits_decimalDigitList (n : Nat) :
    parseNatDigits (decimalDigitList n) = some n := by
  unfold parseNatDigits
  have hne : (decimalDigitList n).isEmpty = false := by
    cases h : decimalDigitList n with
    | nil => exact absurd h (decimalDigitList_ne n)
    | cons b t => simp
  have hall : (decimalDigitList n).all
      (fun b => decide ((0x30 : UInt8) ≤ b ∧ b ≤ 0x39)) = true :=
    List.all_eq_true.mpr (fun b hb => decide_eq_true (decimalDigitList_digit n b hb))
  simp only [hne, hall, Bool.false_eq_true, if_false, if_true,
    digitsVal_decimalDigitList]

private theorem parseIntSource_decimalDigitList (n : Nat) :
    parseIntSource (decimalDigitList n) = some (n : Int) := by
  cases hds : decimalDigitList n with
  | nil => exact absurd hds (decimalDigitList_ne n)
  | cons b t =>
      have hb := decimalDigitList_digit n b (by rw [hds]; simp)
      have hne2D : b ≠ 0x2D := by
        intro h; rw [h] at hb; exact absurd hb.1 (by decide)
      have hne2B : b ≠ 0x2B := by
        intro h; rw [h] at hb; exact absurd hb.1 (by decide)
      have hpn : parseNatDigits (b :: t) = some n := by
        rw [show b :: t = decimalDigitList n from hds.symm]
        exact parseNatDigits_decimalDigitList n
      have hgoal : parseIntSource (b :: t) = some (n : Int) := by
        unfold parseIntSource
        simp [hne2D, hne2B, hpn]
      simpa [hds] using hgoal

private theorem parseIntSource_neg_digits (n : Nat) :
    parseIntSource (0x2D :: decimalDigitList n) = some (-(n : Int)) := by
  simp [parseIntSource, parseNatDigits_decimalDigitList]

private theorem parseIntSource_plus_digits (n : Nat) :
    parseIntSource (0x2B :: decimalDigitList n) = some (n : Int) := by
  simp [parseIntSource, parseNatDigits_decimalDigitList]

private theorem intNegSucc_ofNat (n : Nat) :
    -(Int.ofNat (n + 1)) = Int.negSucc n := by
  rw [Int.negSucc_eq]
  simp

private theorem keyExponentBytes_ofNat (n : Nat) :
    keyExponentBytes (Int.ofNat n) = decimalDigitList n := by
  unfold keyExponentBytes
  simp

private theorem keyExponentBytes_negSucc (n : Nat) :
    keyExponentBytes (Int.negSucc n) = 0x2D :: decimalDigitList (n + 1) := by
  unfold keyExponentBytes
  have h : Int.negSucc n < 0 := by
    rw [Int.negSucc_eq]; omega
  have hnat : (Int.negSucc n).natAbs = n + 1 := by
    rw [Int.negSucc_eq]
    omega
  simp [h, hnat]

private theorem parseIntSource_keyExponentBytes (exp : Int) :
    parseIntSource (keyExponentBytes exp) = some exp := by
  cases exp with
  | ofNat n =>
      rw [keyExponentBytes_ofNat]
      exact parseIntSource_decimalDigitList n
  | negSucc n =>
      rw [keyExponentBytes_negSucc]
      rw [parseIntSource_neg_digits]
      simp only [Option.some.injEq]
      rw [Int.negSucc_eq]
      simp

private theorem parseIntSource_plus_keyExponentBytes (exp : Int) (hnonneg : 0 ≤ exp) :
    parseIntSource (0x2B :: keyExponentBytes exp) = some exp := by
  cases exp with
  | ofNat n =>
      rw [keyExponentBytes_ofNat]
      exact parseIntSource_plus_digits n
  | negSucc n =>
      omega

private theorem breakOn_append_nomatch (p : UInt8 → Bool) :
    ∀ (pre : List UInt8), (∀ b ∈ pre, p b = false) →
      ∀ (x : UInt8), p x = true → ∀ rest : List UInt8,
        breakOn p (pre ++ x :: rest) = (pre, rest) := by
  intro pre
  induction pre with
  | nil => intro _ x hx rest; simp [breakOn, hx]
  | cons a t ih =>
      intro hpre x hx rest
      have ha : p a = false := hpre a (by simp)
      have ht : ∀ b ∈ t, p b = false := fun b hb => hpre b (by simp [hb])
      simp only [List.cons_append, breakOn, ha, Bool.false_eq_true, if_false]
      rw [ih ht x hx rest]

private theorem breakOn_append_nothing (p : UInt8 → Bool) :
    ∀ (l : List UInt8), (∀ b ∈ l, p b = false) → breakOn p l = (l, []) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      have ha : p a = false := h a (by simp)
      have ht : ∀ b ∈ t, p b = false := fun b hb => h b (by simp [hb])
      simp only [breakOn, ha, Bool.false_eq_true, if_false]
      rw [ih ht]

private theorem keyMantissaBody_not_e (m : Nat) :
    ∀ b ∈ keyMantissaBody m, b ≠ 0x65 := by
  intro b hb
  rcases h : decimalDigitList m with _ | ⟨d, rest⟩
  · exact absurd h (decimalDigitList_ne m)
  · cases rest with
    | nil =>
        have hbody : keyMantissaBody m = [d] := by simp [keyMantissaBody, h]
        rw [hbody] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        intro h65
        rw [hb] at h65
        exact (decimalDigitList_no_byte m (x := d) (by rw [h]; simp)).2.2.1 h65
    | cons r rs =>
        have hbody : keyMantissaBody m = d :: 0x2E :: r :: rs := by
          simp [keyMantissaBody, h, List.isEmpty_cons]
        rw [hbody] at hb
        simp only [List.mem_cons] at hb
        rcases hb with hbd | hbdot | hbr | hbrs
        · intro h65
          rw [hbd] at h65
          exact (decimalDigitList_no_byte m (x := d) (by rw [h]; simp)).2.2.1 h65
        · intro h65
          rw [hbdot] at h65
          exact absurd h65 (by decide)
        · intro h65
          rw [hbr] at h65
          exact (decimalDigitList_no_byte m (x := r) (by rw [h]; simp)).2.2.1 h65
        · intro h65
          exact (decimalDigitList_no_byte m (x := b) (by rw [h]; simp [hbrs])).2.2.1 h65

private theorem keyMantissaBody_not_byte (m : Nat) {b : UInt8}
    (hb : b ∈ keyMantissaBody m) : b ≠ 0x65 ∧ b ≠ 0x45 := by
  rcases h : decimalDigitList m with _ | ⟨d, rest⟩
  · exact absurd h (decimalDigitList_ne m)
  · cases rest with
    | nil =>
        have hbody : keyMantissaBody m = [d] := by simp [keyMantissaBody, h]
        rw [hbody] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rw [hb]
        have hx := decimalDigitList_no_byte m (x := d) (by rw [h]; simp)
        exact ⟨hx.2.2.1, hx.2.2.2⟩
    | cons r rs =>
        have hbody : keyMantissaBody m = d :: 0x2E :: r :: rs := by
          simp [keyMantissaBody, h, List.isEmpty_cons]
        rw [hbody] at hb
        simp only [List.mem_cons] at hb
        rcases hb with hbd | hbdot | hbr | hbrs
        · rw [hbd]
          have hx := decimalDigitList_no_byte m (x := d) (by rw [h]; simp)
          exact ⟨hx.2.2.1, hx.2.2.2⟩
        · rw [hbdot]; constructor <;> decide
        · rw [hbr]
          have hx := decimalDigitList_no_byte m (x := r) (by rw [h]; simp)
          exact ⟨hx.2.2.1, hx.2.2.2⟩
        · have hx := decimalDigitList_no_byte m (x := b) (by rw [h]; simp [hbrs])
          exact ⟨hx.2.2.1, hx.2.2.2⟩

private theorem keyMantissaBody_not_exp (m : Nat) :
    ∀ b ∈ keyMantissaBody m,
      (fun b : UInt8 => b = 0x65 || b = 0x45) b = false := by
  intro b hb
  have h := keyMantissaBody_not_byte m hb
  simp [h.1, h.2]

private theorem keyMantissaBytes_not_e (neg : Bool) (m : Nat) :
    ∀ b ∈ keyMantissaBytes neg m, b ≠ 0x65 := by
  intro b hb
  unfold keyMantissaBytes at hb
  cases neg with
  | false =>
      simpa using keyMantissaBody_not_e m b hb
  | true =>
      simp only [ite_true, List.singleton_append, List.mem_cons] at hb
      rcases hb with rfl | hb
      · decide
      · exact keyMantissaBody_not_e m b hb

private theorem keyMantissaBytes_not_exp (neg : Bool) (m : Nat) :
    ∀ b ∈ keyMantissaBytes neg m,
      (fun b : UInt8 => b = 0x65 || b = 0x45) b = false := by
  intro b hb
  unfold keyMantissaBytes at hb
  cases neg with
  | false =>
      have hb' : b ∈ keyMantissaBody m := by simpa using hb
      exact keyMantissaBody_not_exp m b hb'
  | true =>
      simp only [ite_true, List.singleton_append, List.mem_cons] at hb
      rcases hb with rfl | hb
      · decide
      · exact keyMantissaBody_not_exp m b hb

private theorem filter_not_dot_eq_self (l : List UInt8)
    (h : ∀ b ∈ l, b ≠ 0x2E) :
    l.filter (fun b => decide (b ≠ 0x2E)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a ≠ 0x2E := h a (by simp)
      have ht : ∀ b ∈ t, b ≠ 0x2E := by intro b hb; exact h b (by simp [hb])
      have hdec : decide (a ≠ 0x2E) = true := decide_eq_true ha
      simp only [List.filter_cons, hdec, if_true, List.cons.injEq, true_and]
      exact ih ht

private theorem keyMantissaBody_filter_dot (m : Nat) :
    (keyMantissaBody m).filter (fun b => decide (b ≠ 0x2E)) = decimalDigitList m := by
  rcases h : decimalDigitList m with _ | ⟨d, rest⟩
  · exact absurd h (decimalDigitList_ne m)
  · have hd_ne : d ≠ 0x2E :=
      (decimalDigitList_no_byte m (x := d) (by rw [h]; simp)).2.1
    cases rest with
    | nil =>
        have hbody : keyMantissaBody m = [d] := by simp [keyMantissaBody, h]
        rw [hbody]
        have hdec : decide (d ≠ 0x2E) = true := decide_eq_true hd_ne
        simp [List.filter_cons, hdec, h, hd_ne]
    | cons r rs =>
        have hbody : keyMantissaBody m = d :: 0x2E :: r :: rs := by
          simp [keyMantissaBody, h, List.isEmpty_cons]
        have hr_ne : r ≠ 0x2E :=
          (decimalDigitList_no_byte m (x := r) (by rw [h]; simp)).2.1
        have hrest : ∀ b ∈ rs, b ≠ 0x2E := by
          intro b hb
          exact (decimalDigitList_no_byte m (x := b) (by rw [h]; simp [hb])).2.1
        rw [hbody]
        have hdec_d : decide (d ≠ 0x2E) = true := decide_eq_true hd_ne
        have hdec_dot : decide (0x2E ≠ 0x2E) = false := by decide
        have hdec_r : decide (r ≠ 0x2E) = true := decide_eq_true hr_ne
        have hf := filter_not_dot_eq_self rs hrest
        simp only [List.filter_cons, hdec_d, hdec_dot, hdec_r, if_true,
          if_false]
        rw [show rs.filter (fun b => decide (b ≠ 0x2E)) = rs from hf]
        simp [h]

private theorem keyMantissaBody_head (m : Nat) :
    ∃ d t, keyMantissaBody m = d :: t ∧ d ≠ 0x2D := by
  rcases h : decimalDigitList m with _ | ⟨d, rest⟩
  · exact absurd h (decimalDigitList_ne m)
  · have hd_ne : d ≠ 0x2D :=
      (decimalDigitList_no_byte m (x := d) (by rw [h]; simp)).1
    cases rest with
    | nil =>
        exact ⟨d, [], by simp [keyMantissaBody, h], hd_ne⟩
    | cons r rs =>
        exact ⟨d, 0x2E :: r :: rs,
          by simp [keyMantissaBody, h, List.isEmpty_cons], hd_ne⟩

/-! ## `parseDecimal?` / `keyParts?` bridge -/

private theorem parseSign_not_minus (a : UInt8) (rest : List UInt8) (ha : a ≠ 0x2D) :
    parseDecimal?.match_1 (motive := fun _ => Bool × List UInt8)
        (a :: rest) (fun r => (true, r)) (fun _ => (false, a :: rest))
      = (false, a :: rest) := by
  simp [parseDecimal?.match_1, ha]

private theorem parseSign_minus (rest : List UInt8) :
    parseDecimal?.match_1 (motive := fun _ => Bool × List UInt8)
        (0x2D :: rest) (fun r => (true, r)) (fun _ => (false, 0x2D :: rest))
      = (true, rest) := by
  simp [parseDecimal?.match_1]

private def parseExpTail (es : List UInt8) : Int :=
  match es with
  | [] => 0
  | b :: ds =>
      if b = 0x2D then
        match parseDigits ds with
        | some (ev, _) => -(Int.ofNat ev)
        | none => 0
      else if b = 0x2B then
        match parseDigits ds with
        | some (ev, _) => Int.ofNat ev
        | none => 0
      else
        match parseDigits (b :: ds) with
        | some (ev, _) => Int.ofNat ev
        | none => 0

private theorem parseExpTail_digits (n : Nat) :
    parseExpTail (decimalDigitList n) = Int.ofNat n := by
  cases hds : decimalDigitList n with
  | nil => exact absurd hds (decimalDigitList_ne n)
  | cons b t =>
      have hb := decimalDigitList_digit n b (by rw [hds]; simp)
      have hne2D : b ≠ 0x2D := by
        intro h; rw [h] at hb; exact absurd hb.1 (by decide)
      have hne2B : b ≠ 0x2B := by
        intro h; rw [h] at hb; exact absurd hb.1 (by decide)
      have hp : parseDigits (b :: t) = some (n, digitCount n) := by
        rw [show b :: t = decimalDigitList n from hds.symm]
        exact parseDigits_decimalDigitList n
      have hgoal : parseExpTail (b :: t) = Int.ofNat n := by
        simp [parseExpTail, hne2D, hne2B, hp]
      simpa [hds] using hgoal

private theorem parseExpTail_neg_digits (n : Nat) :
    parseExpTail (0x2D :: decimalDigitList n) = -(Int.ofNat n) := by
  simp [parseExpTail, parseDigits_decimalDigitList]

private theorem parseExpTail_plus_digits (n : Nat) :
    parseExpTail (0x2B :: decimalDigitList n) = Int.ofNat n := by
  simp [parseExpTail, parseDigits_decimalDigitList]

private theorem parseExpTail_keyExponentBytes (exp : Int) :
    parseExpTail (keyExponentBytes exp) = exp := by
  cases exp with
  | ofNat n =>
      rw [keyExponentBytes_ofNat]
      exact parseExpTail_digits n
  | negSucc n =>
      rw [keyExponentBytes_negSucc]
      rw [parseExpTail_neg_digits]
      rw [Int.negSucc_eq]
      simp

private theorem parseExpTail_plus_keyExponentBytes (exp : Int) (hnonneg : 0 ≤ exp) :
    parseExpTail (0x2B :: keyExponentBytes exp) = exp := by
  cases exp with
  | ofNat n =>
      rw [keyExponentBytes_ofNat]
      exact parseExpTail_plus_digits n
  | negSucc n => omega

private theorem parseDecimal_exp_add (e0 : Int) (es : List UInt8) :
    (match es with
      | [] => e0
      | 0x2D :: ds =>
          match parseDigits ds with
          | some (ev, _) => e0 - Int.ofNat ev
          | none => e0
      | 0x2B :: ds =>
          match parseDigits ds with
          | some (ev, _) => e0 + Int.ofNat ev
          | none => e0
      | ds =>
          match parseDigits ds with
          | some (ev, _) => e0 + Int.ofNat ev
          | none => e0) = e0 + parseExpTail es := by
  cases es with
  | nil => simp [parseExpTail]
  | cons b rest =>
      by_cases hminus : b = 0x2D
      · subst hminus
        cases hd : parseDigits rest with
        | none =>
            have hpt : parseExpTail (0x2D :: rest) = 0 := by simp [parseExpTail, hd]
            rw [hpt]; simp [hd]
        | some p =>
            obtain ⟨ev, cnt⟩ := p
            have hpt : parseExpTail (0x2D :: rest) = -(Int.ofNat ev) := by
              simp [parseExpTail, hd]
            rw [hpt]
            simp only [hd]
            show e0 - Int.ofNat ev = e0 + -(Int.ofNat ev)
            omega
      · by_cases hplus : b = 0x2B
        · subst hplus
          cases hd : parseDigits rest with
          | none =>
              have hpt : parseExpTail (0x2B :: rest) = 0 := by
                simp [parseExpTail, hd]
              rw [hpt]; simp [hd]
          | some p =>
              obtain ⟨ev, cnt⟩ := p
              have hpt : parseExpTail (0x2B :: rest) = Int.ofNat ev := by
                simp [parseExpTail, hd]
              rw [hpt]
              simp [hd]
        · cases hd : parseDigits (b :: rest) with
          | none =>
              have hpt : parseExpTail (b :: rest) = 0 := by
                simp [parseExpTail, hminus, hplus, hd]
              rw [hpt]; simp [hminus, hplus, hd]
          | some p =>
              obtain ⟨ev, cnt⟩ := p
              have hpt : parseExpTail (b :: rest) = Int.ofNat ev := by
                simp [parseExpTail, hminus, hplus, hd]
              rw [hpt]
              simp [hminus, hplus, hd]

private theorem parseDecimal_exp_zero (es : List UInt8) :
    (match es with
      | [] => (0 : Int)
      | 0x2D :: ds =>
          match parseDigits ds with
          | some (ev, _) => -(Int.ofNat ev)
          | none => (0 : Int)
      | 0x2B :: ds =>
          match parseDigits ds with
          | some (ev, _) => Int.ofNat ev
          | none => (0 : Int)
      | ds =>
          match parseDigits ds with
          | some (ev, _) => Int.ofNat ev
          | none => (0 : Int)) = parseExpTail es := by
  have h := parseDecimal_exp_add 0 es
  simpa using h

private theorem parseDecimal_exp_shift (k : Nat) (es : List UInt8) :
    (match es with
      | [] => -(Int.ofNat k)
      | 0x2D :: ds =>
          match parseDigits ds with
          | some (ev, _) => -(Int.ofNat k) - Int.ofNat ev
          | none => -(Int.ofNat k)
      | 0x2B :: ds =>
          match parseDigits ds with
          | some (ev, _) => -(Int.ofNat k) + Int.ofNat ev
          | none => -(Int.ofNat k)
      | ds =>
          match parseDigits ds with
          | some (ev, _) => -(Int.ofNat k) + Int.ofNat ev
          | none => -(Int.ofNat k)) = parseExpTail es - Int.ofNat k := by
  rw [parseDecimal_exp_add]
  omega

private theorem parseDecimal_keyMantissa_tail (neg : Bool) (m : Nat) (es : List UInt8) :
    parseDecimal? (literal (keyMantissaBytes neg m ++ 0x65 :: es)) =
      some (neg, m, parseExpTail es - Int.ofNat (digitCount m - 1)) := by
  rcases hds : decimalDigitList m with _ | ⟨d, rest⟩
  · exact absurd hds (decimalDigitList_ne m)
  · have hd := decimalDigitList_digit m d (by rw [hds]; simp)
    have hd_ne_dot : d ≠ 0x2E := by
      intro h; rw [h] at hd; exact absurd hd.1 (by decide)
    have hd_ne_minus : d ≠ 0x2D := by
      intro h; rw [h] at hd; exact absurd hd.1 (by decide)
    cases rest with
    | nil =>
        have hbody : keyMantissaBody m = [d] := by simp [keyMantissaBody, hds]
        have hdc : digitCount m = 1 := by simp [digitCount, hds]
        have hm_eq : d.toNat - 0x30 = m := by
          have h := digitsVal_decimalDigitList m
          rw [hds] at h
          simp only [digitsVal, List.foldl_cons, List.foldl_nil,
            Nat.zero_mul, Nat.zero_add] at h
          exact h
        have hbreakDot : breakOn (fun b : UInt8 => b = 0x2E) [d] = ([d], []) := by
          apply breakOn_append_nothing
          intro b hb
          simp at hb
          subst hb
          simp [hd_ne_dot]
        have hbreakE : breakOn (fun b : UInt8 => b = 0x65 || b = 0x45)
            (keyMantissaBody m ++ 0x65 :: es) = (keyMantissaBody m, es) := by
          apply breakOn_append_nomatch
          · exact keyMantissaBody_not_exp m
          · simp
        have hlist_body : keyMantissaBody m ++ 0x65 :: es = d :: (0x65 :: es) := by
          rw [hbody]; rfl
        -- unsigned sign
        have hunsigned : parseDecimal? (literal ([d] ++ 0x65 :: es)) =
            some (false, m, parseExpTail es - Int.ofNat (digitCount m - 1)) := by
          unfold parseDecimal?
          dsimp only [ByteString.data_toList_literal]
          rw [show [d] ++ 0x65 :: es = d :: (0x65 :: es) by rfl]
          rw [parseSign_not_minus d (0x65 :: es) hd_ne_minus]
          simp only [Prod.fst, Prod.snd]
          rw [show d :: (0x65 :: es) = keyMantissaBody m ++ 0x65 :: es from hlist_body.symm]
          rw [hbreakE]
          simp only [Prod.fst, Prod.snd]
          rw [hbody, hbreakDot]
          simp only [Prod.fst, Prod.snd]
          simp [parseDigits_single_digit d hd, hm_eq, hdc]
          exact parseDecimal_exp_zero es
        -- signed sign
        have hsigned : parseDecimal? (literal (0x2D :: ([d] ++ 0x65 :: es))) =
            some (true, m, parseExpTail es - Int.ofNat (digitCount m - 1)) := by
          unfold parseDecimal?
          dsimp only [ByteString.data_toList_literal]
          rw [show 0x2D :: ([d] ++ 0x65 :: es) = 0x2D :: (d :: (0x65 :: es)) by rfl]
          rw [parseSign_minus (d :: (0x65 :: es))]
          simp only [Prod.fst, Prod.snd]
          rw [show d :: (0x65 :: es) = keyMantissaBody m ++ 0x65 :: es from hlist_body.symm]
          rw [hbreakE]
          simp only [Prod.fst, Prod.snd]
          rw [hbody, hbreakDot]
          simp only [Prod.fst, Prod.snd]
          simp [parseDigits_single_digit d hd, hm_eq, hdc]
          exact parseDecimal_exp_zero es
        cases neg with
        | false =>
            simp only [keyMantissaBytes, Bool.false_eq_true, if_false, List.nil_append]
            simpa [hbody] using hunsigned
        | true =>
            simp only [keyMantissaBytes, if_true, List.singleton_append, List.cons_append]
            simpa [hbody] using hsigned
    | cons r rs =>
        have hr := decimalDigitList_digit m r (by rw [hds]; simp)
        have hr_ne_dot : r ≠ 0x2E := by
          intro h; rw [h] at hr; exact absurd hr.1 (by decide)
        have hbody : keyMantissaBody m = d :: 0x2E :: r :: rs := by
          simp [keyMantissaBody, hds, List.isEmpty_cons]
        have hdigits_tail : ∀ b ∈ r :: rs,
            (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
          intro b hb
          exact decimalDigitList_digit m b (by rw [hds]; simp [hb])
        have hbreakDot : breakOn (fun b : UInt8 => b = 0x2E)
            (d :: 0x2E :: r :: rs) = ([d], r :: rs) := by
          have hb := breakOn_append_nomatch (fun b : UInt8 => b = 0x2E)
            [d] (by
              intro b hmem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rw [hmem]; simp [hd_ne_dot])
            0x2E (by simp) (r :: rs)
          simpa using hb
        have hbreakE : breakOn (fun b : UInt8 => b = 0x65 || b = 0x45)
            (keyMantissaBody m ++ 0x65 :: es) = (keyMantissaBody m, es) := by
          apply breakOn_append_nomatch
          · exact keyMantissaBody_not_exp m
          · simp
        have hm_eq : (d.toNat - 0x30) * 10 ^ (r :: rs).length + digitsVal (r :: rs) = m := by
          have h := digitsVal_decimalDigitList m
          rw [hds, digitsVal_cons d (r :: rs)] at h
          exact h
        have hdc : digitCount m - 1 = (r :: rs).length := by
          simp [digitCount, hds]
        have hlist_body : keyMantissaBody m ++ 0x65 :: es =
            d :: ((0x2E :: r :: rs) ++ 0x65 :: es) := by
          rw [hbody]; rfl
        have hd_plus : d :: ((0x2E :: r :: rs) ++ 0x65 :: es) =
            d :: (0x2E :: (r :: rs ++ 0x65 :: es)) := by rfl
        have hunsigned : parseDecimal? (literal ((d :: 0x2E :: r :: rs) ++ 0x65 :: es)) =
            some (false, m, parseExpTail es - Int.ofNat (digitCount m - 1)) := by
          unfold parseDecimal?
          dsimp only [ByteString.data_toList_literal]
          rw [show (d :: 0x2E :: r :: rs) ++ 0x65 :: es =
              d :: ((0x2E :: r :: rs) ++ 0x65 :: es) by rfl]
          rw [parseSign_not_minus d ((0x2E :: r :: rs) ++ 0x65 :: es) hd_ne_minus]
          simp only [Prod.fst, Prod.snd]
          rw [show d :: ((0x2E :: r :: rs) ++ 0x65 :: es) =
              keyMantissaBody m ++ 0x65 :: es by rw [hbody]; rfl]
          rw [hbreakE]
          simp only [Prod.fst, Prod.snd]
          rw [hbody, hbreakDot]
          simp only [Prod.fst, Prod.snd]
          simp [parseDigits_single_digit d hd,
            parseDigits_of_digits (r :: rs) hdigits_tail, hm_eq, hdc]
          refine ⟨by simpa using hm_eq, ?_⟩
          exact parseDecimal_exp_shift (rs.length + 1) es
        have hsigned : parseDecimal? (literal (0x2D :: ((d :: 0x2E :: r :: rs) ++ 0x65 :: es))) =
            some (true, m, parseExpTail es - Int.ofNat (digitCount m - 1)) := by
          unfold parseDecimal?
          dsimp only [ByteString.data_toList_literal]
          rw [show 0x2D :: ((d :: 0x2E :: r :: rs) ++ 0x65 :: es) =
              0x2D :: (d :: ((0x2E :: r :: rs) ++ 0x65 :: es)) by rfl]
          rw [parseSign_minus (d :: ((0x2E :: r :: rs) ++ 0x65 :: es))]
          simp only [Prod.fst, Prod.snd]
          rw [show d :: ((0x2E :: r :: rs) ++ 0x65 :: es) =
              keyMantissaBody m ++ 0x65 :: es by rw [hbody]; rfl]
          rw [hbreakE]
          simp only [Prod.fst, Prod.snd]
          rw [hbody, hbreakDot]
          simp only [Prod.fst, Prod.snd]
          simp [parseDigits_single_digit d hd,
            parseDigits_of_digits (r :: rs) hdigits_tail, hm_eq, hdc]
          refine ⟨by simpa using hm_eq, ?_⟩
          exact parseDecimal_exp_shift (rs.length + 1) es
        cases neg with
        | false =>
            simp only [keyMantissaBytes, Bool.false_eq_true, if_false, List.nil_append]
            rw [hbody]
            simpa [hbody] using hunsigned
        | true =>
            simp only [keyMantissaBytes, if_true, List.singleton_append, List.cons_append]
            rw [hbody]
            simpa [hbody] using hsigned

private theorem keyTextFromParts_data_toList (neg : Bool) (m : Nat) (exp : Int) :
    (keyTextFromParts neg m exp).data.toList =
      (if neg then [0x2D] else []) ++
      (if -5 ≤ exp ∧ exp < 16 then
        (if exp < 0 then
          [0x30, 0x2E] ++ List.replicate (Int.toNat (-exp - 1)) 0x30 ++
            decimalDigitList m
        else
          let e := exp.toNat
          if (decimalDigitList m).length ≤ e + 1 then
            decimalDigitList m ++
              List.replicate (e + 1 - (decimalDigitList m).length) 0x30 ++
              [0x2E, 0x30]
          else
            (decimalDigitList m).take (e + 1) ++ [0x2E] ++
              (decimalDigitList m).drop (e + 1))
      else
        (decimalDigitList m).take 1 ++
          (if 1 < (decimalDigitList m).length then
            [0x2E] ++ (decimalDigitList m).drop 1 else []) ++
          [0x65] ++
          (if exp < 0 then [0x2D] ++ decimalDigitList exp.natAbs
           else [0x2B] ++ decimalDigitList exp.toNat)) := by
  unfold keyTextFromParts
  dsimp only
  cases neg with
  | false =>
      simp only [Bool.false_eq_true, if_false, data_toList_append,
        ByteString.data_toList_literal, ByteString.data_toList_empty,
        List.nil_append]
      by_cases h1 : -5 ≤ exp ∧ exp < 16
      · simp only [if_pos h1]
        by_cases h2 : exp < 0
        · simp only [if_pos h2]
          simp only [data_toList_append, decimalDigits, zeroFill,
            ByteString.data_toList_literal, ByteString.data_toList_empty,
            List.append_assoc, List.nil_append]
        · simp only [if_neg h2]
          by_cases h3 : (decimalDigitList m).length ≤ exp.toNat + 1
          · simp only [if_pos h3]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h3]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
      · simp only [if_neg h1]
        by_cases h2 : exp < 0
        · simp only [if_pos h2]
          by_cases h4 : 1 < (decimalDigitList m).length
          · simp only [if_pos h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
        · simp only [if_neg h2]
          by_cases h4 : 1 < (decimalDigitList m).length
          · simp only [if_pos h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
  | true =>
      simp only [if_true, data_toList_append, ByteString.data_toList_literal,
        ByteString.data_toList_empty, List.nil_append]
      by_cases h1 : -5 ≤ exp ∧ exp < 16
      · simp only [if_pos h1]
        by_cases h2 : exp < 0
        · simp only [if_pos h2]
          simp only [data_toList_append, decimalDigits, zeroFill,
            ByteString.data_toList_literal, ByteString.data_toList_empty,
            List.append_assoc, List.nil_append]
        · simp only [if_neg h2]
          by_cases h3 : (decimalDigitList m).length ≤ exp.toNat + 1
          · simp only [if_pos h3]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h3]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
      · simp only [if_neg h1]
        by_cases h2 : exp < 0
        · simp only [if_pos h2]
          by_cases h4 : 1 < (decimalDigitList m).length
          · simp only [if_pos h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
        · simp only [if_neg h2]
          by_cases h4 : 1 < (decimalDigitList m).length
          · simp only [if_pos h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]
          · simp only [if_neg h4]
            simp only [data_toList_append, decimalDigits, zeroFill,
              ByteString.data_toList_literal, ByteString.data_toList_empty,
              List.append_assoc, List.nil_append]

private theorem keyFloatTextFiniteSource_mantissa (neg : Bool) (m : Nat) (exp : Int)
    (tail : List UInt8) (htail : parseIntSource tail = some exp) :
    keyFloatTextFiniteSource (keyMantissaBytes neg m ++ 0x65 :: tail) =
      some (keyTextFromParts neg m exp).data.toList := by
  obtain ⟨d, t, hbody, hd_minus⟩ := keyMantissaBody_head m
  have hbreakE : breakOn (fun b : UInt8 => b = 0x65)
      (keyMantissaBody m ++ 0x65 :: tail) = (keyMantissaBody m, tail) := by
    apply breakOn_append_nomatch
    · intro b hb
      have h := (keyMantissaBody_not_byte m hb).1
      simp [h]
    · simp
  cases neg with
  | false =>
      have hsrc : keyMantissaBytes false m ++ 0x65 :: tail =
          d :: (t ++ 0x65 :: tail) := by
        simp [keyMantissaBytes, hbody]
      rw [hsrc]
      unfold keyFloatTextFiniteSource
      have hsign : (match (d :: (t ++ 0x65 :: tail)) with
          | 0x2D :: t' => (true, t')
          | _ => (false, d :: (t ++ 0x65 :: tail))) =
          (false, d :: (t ++ 0x65 :: tail)) := by
        simp [hd_minus]
      dsimp only
      rw [hsign]
      dsimp only
      rw [show d :: (t ++ 0x65 :: tail) = keyMantissaBody m ++ 0x65 :: tail by
        rw [hbody]; rfl]
      rw [hbreakE]
      dsimp only
      rw [keyMantissaBody_filter_dot m, htail]
      dsimp only
      rw [keyTextFromParts_data_toList]
  | true =>
      have hsrc : keyMantissaBytes true m ++ 0x65 :: tail =
          0x2D :: (keyMantissaBody m ++ 0x65 :: tail) := by
        simp [keyMantissaBytes]
      rw [hsrc]
      unfold keyFloatTextFiniteSource
      have hsign : (match (0x2D :: (keyMantissaBody m ++ 0x65 :: tail)) with
          | 0x2D :: t' => (true, t')
          | _ => (false, 0x2D :: (keyMantissaBody m ++ 0x65 :: tail))) =
          (true, keyMantissaBody m ++ 0x65 :: tail) := by
        simp
      dsimp only
      rw [hsign]
      dsimp only
      rw [hbreakE]
      dsimp only
      rw [keyMantissaBody_filter_dot m, htail]
      dsimp only
      rw [keyTextFromParts_data_toList]

private theorem keyParts_arith (exp : Int) (m : Nat) (hpos : 1 ≤ digitCount m) :
    (exp - Int.ofNat (digitCount m - 1)) + Int.ofNat (digitCount m) - 1 = exp := by
  cases hd : digitCount m with
  | zero => omega
  | succ n =>
      rw [show n + 1 - 1 = n from Nat.add_sub_cancel n 1]
      have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := by simp
      rw [hcast]
      omega

theorem ScientificSpelling_keyParts {neg : Bool} {m : Nat} {exp : Int}
    {sci : List UInt8} (hsci : ScientificSpelling neg m exp sci) :
    keyParts? (literal sci) = some (neg, m, exp) := by
  have hpos : 1 ≤ digitCount m := by
    have hne : digitCount m ≠ 0 := by
      intro h
      have hlen : (decimalDigitList m).length = 0 := by
        simpa [digitCount] using h
      exact decimalDigitList_ne m (List.eq_nil_of_length_eq_zero hlen)
    exact Nat.pos_of_ne_zero hne
  rcases hsci with hsci | ⟨hnonneg, hsci⟩
  · rw [hsci]
    unfold keyParts?
    rw [parseDecimal_keyMantissa_tail neg m (keyExponentBytes exp)]
    dsimp only
    rw [parseExpTail_keyExponentBytes exp]
    apply congrArg some
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact keyParts_arith exp m hpos
  · rw [hsci]
    unfold keyParts?
    rw [parseDecimal_keyMantissa_tail neg m (0x2B :: keyExponentBytes exp)]
    dsimp only
    rw [parseExpTail_plus_keyExponentBytes exp hnonneg]
    apply congrArg some
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact keyParts_arith exp m hpos

theorem keyFloatText_source_refines {neg : Bool} {m : Nat} {exp : Int}
    {sci : List UInt8} (hsci : ScientificSpelling neg m exp sci) :
    keyFloatTextFiniteSource sci = some (keyTextFromParts neg m exp).data.toList := by
  rcases hsci with hsci | ⟨hnonneg, hsci⟩
  · rw [hsci]
    exact keyFloatTextFiniteSource_mantissa neg m exp (keyExponentBytes exp)
      (parseIntSource_keyExponentBytes exp)
  · rw [hsci]
    exact keyFloatTextFiniteSource_mantissa neg m exp
      (0x2B :: keyExponentBytes exp)
      (parseIntSource_plus_keyExponentBytes exp hnonneg)

theorem keyFloatText_source_refines_keyTextPolicy (r : FloatRenderers)
    (hkey : KeyTextPolicy r) (f : Float) (hfin : Float.isFinite f = true)
    {neg : Bool} {m : Nat} {exp : Int}
    (hsci : ScientificSpelling neg m exp (r.scientific f).data.toList) :
    keyFloatTextFiniteSource (r.scientific f).data.toList =
      some (r.keyText f).data.toList := by
  have href := keyFloatText_source_refines hsci
  have hparts := ScientificSpelling_keyParts hsci
  have hkeyf : r.keyText f = keyTextFromParts neg m exp := by
    rw [hkey f hfin]
    unfold keyTextFromScientific
    have hparts' : keyParts? (r.scientific f) = some (neg, m, exp) := by
      rw [← ByteString.literal_data_toList (r.scientific f)]
      exact hparts
    simp [hparts']
  rw [href, hkeyf]

theorem witness_keyFloatText :
    keyFloatTextFiniteSource
        [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x36] =
        some [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x36] ∧
      keyFloatTextFiniteSource
        [0x31, 0x2E, 0x35, 0x65, 0x2D, 0x35] =
        some [0x30, 0x2E, 0x30, 0x30, 0x30, 0x30, 0x31, 0x35] ∧
      keyFloatTextFiniteSource [0x31, 0x65, 0x31, 0x36] =
        some [0x31, 0x65, 0x2B, 0x31, 0x36] ∧
      keyFloatTextFiniteSource [0x2D, 0x30, 0x65, 0x30] =
        some [0x2D, 0x30, 0x2E, 0x30] ∧
      keyFloatTextSource false [0x31] = .ok keyFloatDefaultBytes := by
  refine ⟨by decide, by decide, by decide, by decide, rfl⟩

#print axioms keyFloatText_pin_shape
#print axioms keyFloatText_source_nonfinite
#print axioms ScientificSpelling_keyParts
#print axioms keyFloatText_source_refines
#print axioms keyFloatText_source_refines_keyTextPolicy
#print axioms witness_keyFloatText

end Zjson.Theory.ZigSubset.Encoder
