/-
Source refinement of the shipped decimal text range checks
`decimalWithin53` and `decimalWithin64` (`python/src/zigolean_dumps.zig:249-264`)
against D1's `intValueInRange` and `intKeyInRange`.

The two source functions treat their argument as bytes: they strip one leading
`-`, compare the body length against a decimal limit literal, and on equal
length use `std.mem.order(u8, body, limit) != .gt`.  This module pins both exact
source slices and their SHA-256 digests, transcribes the byte comparison as a
lexicographic `byteOrder`/`byteLe` on `List UInt8`, and proves that on the
canonical decimal spelling produced by `intText` the results agree with the D1
range predicates.  The `std.mem.order` implementation is modelled as ordinary
unsigned byte lexicographic order; the `@import`/library boundary itself remains
outside Z0 (recorded by `SourceClosure.Walls`).
-/
import Zjson.Theory.ZigSubset.Encoder.IntSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps

/-! ## Pinned source text -/

/-- Exact text of `decimalWithin53` (`python/src/zigolean_dumps.zig:249-254`),
sha256 `4b51aa1eadacc68c72e4b1eb77726a0db33c072a6717ae1c8e346769c8eabb20`. -/
def decimalWithin53SourceText : String :=
  "pub fn decimalWithin53(text: []const u8) bool {\n" ++
  "    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;\n" ++
  "    const limit = \"9007199254740991\";\n" ++
  "    if (body.len != limit.len) return body.len < limit.len;\n" ++
  "    return std.mem.order(u8, body, limit) != .gt;\n" ++
  "}\n"

def decimalWithin53Sha256 : String :=
  "4b51aa1eadacc68c72e4b1eb77726a0db33c072a6717ae1c8e346769c8eabb20"

/-- Exact text of `decimalWithin64` (`python/src/zigolean_dumps.zig:259-264`),
sha256 `7033f368414d4af866308e6c24dca043a586015fc6817af9a754f931223c2bb4`. -/
def decimalWithin64SourceText : String :=
  "pub fn decimalWithin64(text: []const u8, negative: bool) bool {\n" ++
  "    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;\n" ++
  "    const limit = if (negative) \"9223372036854775808\" else \"18446744073709551615\";\n" ++
  "    if (body.len != limit.len) return body.len < limit.len;\n" ++
  "    return std.mem.order(u8, body, limit) != .gt;\n" ++
  "}\n"

def decimalWithin64Sha256 : String :=
  "7033f368414d4af866308e6c24dca043a586015fc6817af9a754f931223c2bb4"

theorem decimalWithin53_pin_shape :
    decimalWithin53SourceText.length > 0 ∧ decimalWithin53Sha256.length = 64 := by
  decide

theorem decimalWithin64_pin_shape :
    decimalWithin64SourceText.length > 0 ∧ decimalWithin64Sha256.length = 64 := by
  decide

/-! ## Byte lexicographic order and the limit literals -/

/-- `std.mem.order(u8, a, b)` over byte lists: unsigned byte order, with a
shorter list below its proper extension. -/
def byteOrder : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      if a < b then .lt else if b < a then .gt else byteOrder as bs

/-- `std.mem.order(u8, a, b) != .gt`. -/
def byteLe (a b : List UInt8) : Bool :=
  byteOrder a b != .gt

theorem byteLe_cons_cons (a b : UInt8) (as bs : List UInt8) :
    byteLe (a :: as) (b :: bs) =
      if a < b then true else if b < a then false else byteLe as bs := by
  have horder : byteOrder (a :: as) (b :: bs) =
      if a < b then .lt else if b < a then .gt else byteOrder as bs := rfl
  change (byteOrder (a :: as) (b :: bs) != .gt) = _
  rw [horder]
  by_cases hlt : a < b
  · simp only [if_pos hlt]
    rfl
  · simp only [if_neg hlt]
    by_cases hgt : b < a
    · simp only [if_pos hgt]
      rfl
    · simp only [if_neg hgt]
      unfold byteLe
      rfl

/-- The canonical `OPT_STRICT_INTEGER` limit text `"9007199254740991"`. -/
def limit53 : List UInt8 :=
  [0x39, 0x30, 0x30, 0x37, 0x31, 0x39, 0x39, 0x32,
   0x35, 0x34, 0x37, 0x34, 0x30, 0x39, 0x39, 0x31]

/-- The negative key limit text `"9223372036854775808"`. -/
def limit64Neg : List UInt8 :=
  [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33, 0x36,
   0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]

/-- The nonnegative key limit text `"18446744073709551615"`. -/
def limit64Pos : List UInt8 :=
  [0x31, 0x38, 0x34, 0x34, 0x36, 0x37, 0x34, 0x34, 0x30, 0x37,
   0x33, 0x37, 0x30, 0x39, 0x35, 0x35, 0x31, 0x36, 0x31, 0x35]

theorem limit53_length : limit53.length = 16 := by decide
theorem limit64Neg_length : limit64Neg.length = 19 := by decide
theorem limit64Pos_length : limit64Pos.length = 20 := by decide

theorem limit53_digits :
    ∀ b ∈ limit53, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by decide
theorem limit64Neg_digits :
    ∀ b ∈ limit64Neg, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by decide
theorem limit64Pos_digits :
    ∀ b ∈ limit64Pos, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by decide

/-! ## The transcribed functions -/

/-- Remove one leading `-` byte, matching the source's
`if (text.len > 0 and text[0] == '-') text[1..] else text`. -/
def stripMinus : List UInt8 → List UInt8
  | 0x2D :: rest => rest
  | l => l

private theorem stripMinus_cons (rest : List UInt8) :
    stripMinus (0x2D :: rest) = rest := rfl

/-- The common body length/lexicographic test against a limit literal. -/
def decimalWithinText (limit text : List UInt8) : Bool :=
  let body := stripMinus text
  if body.length = limit.length then byteLe body limit
  else decide (body.length < limit.length)

/-- The source `decimalWithin53` transcribes to this byte-list function. -/
def decimalWithin53Text (text : List UInt8) : Bool :=
  decimalWithinText limit53 text

/-- The source `decimalWithin64` transcribes to this byte-list function. -/
def decimalWithin64Text (text : List UInt8) (negative : Bool) : Bool :=
  decimalWithinText (if negative then limit64Neg else limit64Pos) text

/-! ## Decimal digits and their numeric value -/

/-- The left-to-right base-10 value of a byte list. -/
def digitsVal (l : List UInt8) : Nat :=
  l.foldl (fun (v : Nat) (b : UInt8) => v * 10 + (b.toNat - 0x30)) 0

private theorem foldl_digitsVal_init (l : List UInt8) (init : Nat) :
    l.foldl (fun (v : Nat) (b : UInt8) => v * 10 + (b.toNat - 0x30)) init =
      init * 10 ^ l.length +
        l.foldl (fun (v : Nat) (b : UInt8) => v * 10 + (b.toNat - 0x30)) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons b t ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (init := init * 10 + (b.toNat - 0x30)),
        ih (init := b.toNat - 0x30), Nat.pow_succ]
      rw [Nat.add_mul, Nat.mul_assoc init 10 (10 ^ t.length),
        Nat.mul_comm (10 ^ t.length) 10]
      ac_rfl

theorem digitsVal_cons (b : UInt8) (t : List UInt8) :
    digitsVal (b :: t) =
      (b.toNat - 0x30) * 10 ^ t.length + digitsVal t := by
  have h := foldl_digitsVal_init t (b.toNat - 0x30)
  have h0 : digitsVal (b :: t) =
      t.foldl (fun (v : Nat) (x : UInt8) => v * 10 + (x.toNat - 0x30))
        (b.toNat - 0x30) := by
    unfold digitsVal
    rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [h0, h]
  rfl

theorem digitsVal_append_singleton (l : List UInt8) (b : UInt8) :
    digitsVal (l ++ [b]) = digitsVal l * 10 + (b.toNat - 0x30) := by
  unfold digitsVal
  rw [List.foldl_append]
  simp

theorem digitsVal_lt_pow (l : List UInt8)
    (hdig : ∀ b ∈ l, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39) :
    digitsVal l < 10 ^ l.length := by
  induction l with
  | nil => simp [digitsVal]
  | cons b t ih =>
      have hb := hdig b (by simp)
      have hbt : ∀ x ∈ t, (0x30 : UInt8) ≤ x ∧ x ≤ 0x39 := by
        intro x hx
        exact hdig x (by simp [hx])
      have hlt := ih hbt
      have hb9 : b.toNat - 0x30 ≤ 9 := by
        have h1 : (0x30 : UInt8).toNat = 48 := by decide
        have h2 : (0x39 : UInt8).toNat = 57 := by decide
        rw [UInt8.le_iff_toNat_le, h1] at hb
        rw [UInt8.le_iff_toNat_le, h2] at hb
        omega
      rw [digitsVal_cons, List.length_cons, Nat.pow_succ]
      have h1 : (b.toNat - 0x30) * 10 ^ t.length + digitsVal t <
          (b.toNat - 0x30) * 10 ^ t.length + 10 ^ t.length :=
        Nat.add_lt_add_left hlt _
      have h2 : (b.toNat - 0x30) * 10 ^ t.length + 10 ^ t.length =
          (b.toNat - 0x30 + 1) * 10 ^ t.length := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (b.toNat - 0x30 + 1) * 10 ^ t.length ≤
          10 * 10 ^ t.length :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : 10 * 10 ^ t.length = 10 ^ t.length * 10 := Nat.mul_comm _ _
      calc
        (b.toNat - 0x30) * 10 ^ t.length + digitsVal t
            < (b.toNat - 0x30) * 10 ^ t.length + 10 ^ t.length := h1
        _ = (b.toNat - 0x30 + 1) * 10 ^ t.length := h2
        _ ≤ 10 * 10 ^ t.length := h3
        _ = 10 ^ t.length * 10 := h4

private theorem uint8_add30_sub (d : Nat) (hd : d < 10) :
    (0x30 + UInt8.ofNat d).toNat - 0x30 = d := by
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  rw [UInt8.toNat_add, h30, UInt8.toNat_ofNat_of_lt' (show d < 256 by omega)]
  rw [Nat.mod_eq_of_lt (show 48 + d < 2 ^ 8 by omega)]
  omega

private theorem digitsVal_decimalDigitList_lt (m : Nat) (hm : m < 10) :
    digitsVal (decimalDigitList m) = m := by
  unfold decimalDigitList
  rw [Nat.toDigits_of_lt_base hm, List.map_cons, List.map_nil]
  have hto := Nat.toNat_digitChar_of_lt_ten hm
  have hbyte : UInt8.ofNat m.digitChar.toNat = 0x30 + UInt8.ofNat m := by
    rw [hto, Nat.add_comm 48 m]
    exact ofNat_add_48 hm
  rw [hbyte]
  simp only [digitsVal, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  exact uint8_add30_sub m hm

/-- The byte-list fold recovers the magnitude of D1's canonical decimal
spelling. -/
theorem digitsVal_decimalDigitList (m : Nat) :
    digitsVal (decimalDigitList m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases hm : m < 10
      · exact digitsVal_decimalDigitList_lt m hm
      · have h10 : 10 ≤ m := by omega
        have hmod : m % 10 < 10 := Nat.mod_lt m (by decide)
        rw [decimalDigitList_step h10, digitsVal_append_singleton]
        rw [uint8_add30_sub (m % 10) hmod]
        rw [ih (m / 10) (Nat.div_lt_self (by omega) (by decide))]
        have hdiv : 10 * (m / 10) + m % 10 = m := Nat.div_add_mod m 10
        omega

private theorem decimalDigitList_digit' (m : Nat) :
    ∀ b ∈ decimalDigitList m, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := by
  intro b hb
  simp only [decimalDigitList, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hdig := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hd := (Char.isDigit_iff_toNat (c := c)).mp hdig
  obtain ⟨h1, h2⟩ := hd
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  have hcval : c.toNat < 256 := by omega
  have hR : (UInt8.ofNat c.toNat).toNat = c.toNat :=
    UInt8.toNat_ofNat_of_lt' hcval
  have hL30 : (0x30 : UInt8).toNat = 48 := by decide
  have hL39 : (0x39 : UInt8).toNat = 57 := by decide
  constructor
  · rw [UInt8.le_iff_toNat_le, hR, hL30]
    omega
  · rw [UInt8.le_iff_toNat_le, hR, hL39]
    omega

private theorem stripMinus_decimalDigitList (m : Nat) :
    stripMinus (decimalDigitList m) = decimalDigitList m := by
  cases h : decimalDigitList m with
  | nil => simp [stripMinus]
  | cons a t =>
      have ha : a ∈ decimalDigitList m := by rw [h]; simp
      have hd := decimalDigitList_digit' m a ha
      have h1 : (0x30 : UInt8).toNat = 48 := by decide
      have h2 : (0x2D : UInt8).toNat = 45 := by decide
      have hne : a ≠ 0x2D := by
        intro heq
        have hle := hd.1
        rw [UInt8.le_iff_toNat_le, h1, heq, h2] at hle
        omega
      simp [stripMinus, hne]

private theorem digits_order_eq (l1 l2 : List UInt8)
    (hd1 : ∀ b ∈ l1, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39)
    (hd2 : ∀ b ∈ l2, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39)
    (hlen : l1.length = l2.length) :
    byteLe l1 l2 = decide (digitsVal l1 ≤ digitsVal l2) := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => simp [byteLe, byteOrder, digitsVal]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : as.length = bs.length := by simpa using hlen
          have hda := hd1 a (by simp)
          have hdb := hd2 b (by simp)
          have hdt1 : ∀ x ∈ as, (0x30 : UInt8) ≤ x ∧ x ≤ 0x39 :=
            fun x hx => hd1 x (by simp [hx])
          have hdt2 : ∀ x ∈ bs, (0x30 : UInt8) ≤ x ∧ x ≤ 0x39 :=
            fun x hx => hd2 x (by simp [hx])
          have hpow1 := digitsVal_lt_pow as hdt1
          have hpow2 := digitsVal_lt_pow bs hdt2
          have digit_sub_lt : ∀ {x y : UInt8},
              (0x30 : UInt8) ≤ x ∧ x ≤ 0x39 →
              (0x30 : UInt8) ≤ y ∧ y ≤ 0x39 → x < y →
                x.toNat - 0x30 < y.toNat - 0x30 := by
            intro x y hx hy hxy
            have hnat : x.toNat < y.toNat := (UInt8.lt_iff_toNat_lt).mp hxy
            have h1 : (0x30 : UInt8).toNat = 48 := by decide
            have h2 : (0x39 : UInt8).toNat = 57 := by decide
            rw [UInt8.le_iff_toNat_le, h1] at hx
            rw [UInt8.le_iff_toNat_le, h2] at hx
            rw [UInt8.le_iff_toNat_le, h1] at hy
            rw [UInt8.le_iff_toNat_le, h2] at hy
            omega
          rw [byteLe_cons_cons]
          by_cases hlt : a < b
          · rw [if_pos hlt]
            have hdigitlt := digit_sub_lt hda hdb hlt
            have ht1 : digitsVal as < 10 ^ bs.length := by
              simpa [hlen'] using hpow1
            have hltVal : digitsVal (a :: as) < digitsVal (b :: bs) := by
              rw [digitsVal_cons a as, digitsVal_cons b bs, hlen']
              have hstep : (a.toNat - 0x30) * 10 ^ bs.length + digitsVal as <
                  ((a.toNat - 0x30) + 1) * 10 ^ bs.length := by
                rw [Nat.add_mul, Nat.one_mul]
                exact Nat.add_lt_add_left ht1 _
              have hle : ((a.toNat - 0x30) + 1) * 10 ^ bs.length ≤
                  (b.toNat - 0x30) * 10 ^ bs.length :=
                Nat.mul_le_mul_right _ (by omega)
              have hle2 : (b.toNat - 0x30) * 10 ^ bs.length ≤
                  (b.toNat - 0x30) * 10 ^ bs.length + digitsVal bs :=
                Nat.le_add_right _ _
              exact Nat.lt_of_lt_of_le hstep (Nat.le_trans hle hle2)
            have hdec : decide (digitsVal (a :: as) ≤ digitsVal (b :: bs)) = true :=
              decide_eq_true (Nat.le_of_lt hltVal)
            rw [hdec]
          · rw [if_neg hlt]
            by_cases hgt : b < a
            · rw [if_pos hgt]
              have hdigitlt := digit_sub_lt hdb hda hgt
              have ht2 : digitsVal bs < 10 ^ as.length := by
                simpa [← hlen'] using hpow2
              have hltVal : digitsVal (b :: bs) < digitsVal (a :: as) := by
                rw [digitsVal_cons a as, digitsVal_cons b bs, hlen']
                have ht2' : digitsVal bs < 10 ^ bs.length := hpow2
                have hstep : (b.toNat - 0x30) * 10 ^ bs.length + digitsVal bs <
                    ((b.toNat - 0x30) + 1) * 10 ^ bs.length := by
                  rw [Nat.add_mul, Nat.one_mul]
                  exact Nat.add_lt_add_left ht2' _
                have hle : ((b.toNat - 0x30) + 1) * 10 ^ bs.length ≤
                    (a.toNat - 0x30) * 10 ^ bs.length :=
                  Nat.mul_le_mul_right _ (by omega)
                have hle2 : (a.toNat - 0x30) * 10 ^ bs.length ≤
                    (a.toNat - 0x30) * 10 ^ bs.length + digitsVal as :=
                  Nat.le_add_right _ _
                exact Nat.lt_of_lt_of_le hstep (Nat.le_trans hle hle2)
              have hnot : ¬ digitsVal (a :: as) ≤ digitsVal (b :: bs) :=
                Nat.not_le.mpr hltVal
              have hdec : decide (digitsVal (a :: as) ≤ digitsVal (b :: bs)) = false :=
                decide_eq_false hnot
              rw [hdec]
            · rw [if_neg hgt]
              have hbeq : a = b := by
                apply UInt8.toNat_inj.mp
                have h1 : ¬ a.toNat < b.toNat :=
                  fun h => hlt ((UInt8.lt_iff_toNat_lt).mpr h)
                have h2 : ¬ b.toNat < a.toNat :=
                  fun h => hgt ((UInt8.lt_iff_toNat_lt).mpr h)
                omega
              have hvalEq : (digitsVal (a :: as) ≤ digitsVal (b :: bs)) ↔
                  (digitsVal as ≤ digitsVal bs) := by
                rw [digitsVal_cons a as, digitsVal_cons b bs, hbeq, hlen']
                exact Nat.add_le_add_iff_left
              rw [ih bs hdt1 hdt2 hlen']
              simp [hvalEq]

private theorem decimalWithinText_decimalDigitList (m : Nat)
    (limit : List UInt8) (bound : Nat)
    (hdig : ∀ b ∈ limit, (0x30 : UInt8) ≤ b ∧ b ≤ 0x39)
    (hval : digitsVal limit = bound)
    (hpos : 0 < limit.length - 1)
    (hlow : 10 ^ (limit.length - 1) ≤ bound)
    (hhigh : bound < 10 ^ limit.length) :
    decimalWithinText limit (decimalDigitList m) = decide (m ≤ bound) := by
  unfold decimalWithinText
  rw [stripMinus_decimalDigitList]
  have hlenBody : (decimalDigitList m).length = (Nat.toDigits 10 m).length := by
    simp [decimalDigitList]
  by_cases hl : (decimalDigitList m).length = limit.length
  · rw [if_pos hl]
    have hle := digits_order_eq (decimalDigitList m) limit
      (decimalDigitList_digit' m) hdig hl
    rw [hle, digitsVal_decimalDigitList, hval]
  · rw [if_neg hl]
    have hposL : 0 < limit.length := by omega
    by_cases hlt : (decimalDigitList m).length < limit.length
    · have hleK : (decimalDigitList m).length ≤ limit.length - 1 := by omega
      have hto : (Nat.toDigits 10 m).length ≤ limit.length - 1 := by
        rw [← hlenBody]; exact hleK
      have hmlt : m < 10 ^ (limit.length - 1) :=
        (Nat.length_toDigits_le_iff (b := 10) (n := m)
          (k := limit.length - 1) (by decide) hpos).mp hto
      have hmle : m ≤ bound := Nat.le_of_lt (Nat.lt_of_lt_of_le hmlt hlow)
      have h1 : decide ((decimalDigitList m).length < limit.length) = true :=
        decide_eq_true hlt
      have h2 : decide (m ≤ bound) = true := decide_eq_true hmle
      rw [h1, h2]
    · have hgt : limit.length < (decimalDigitList m).length := by omega
      have hnotle : ¬ (Nat.toDigits 10 m).length ≤ limit.length := by
        rw [← hlenBody]; omega
      have hnlt : ¬ m < 10 ^ limit.length := by
        intro hmlt
        exact hnotle ((Nat.length_toDigits_le_iff (b := 10) (n := m)
          (k := limit.length) (by decide) hposL).mpr hmlt)
      have hge : 10 ^ limit.length ≤ m := Nat.le_of_not_lt hnlt
      have hgtB : bound < m := Nat.lt_of_lt_of_le hhigh hge
      have hnotB : ¬ m ≤ bound := Nat.not_le.mpr hgtB
      have h1 : decide ((decimalDigitList m).length < limit.length) = false :=
        decide_eq_false (by omega)
      have h2 : decide (m ≤ bound) = false := decide_eq_false hnotB
      rw [h1, h2]

theorem decimalWithin53Text_decimalDigitList (m : Nat) :
    decimalWithin53Text (decimalDigitList m) = decide (m ≤ 9007199254740991) := by
  unfold decimalWithin53Text
  apply decimalWithinText_decimalDigitList m limit53 9007199254740991
  · exact limit53_digits
  · decide
  · rw [limit53_length]; decide
  · rw [limit53_length]; decide
  · rw [limit53_length]; decide

theorem decimalWithin64NegText_decimalDigitList (m : Nat) :
    decimalWithinText limit64Neg (decimalDigitList m) =
      decide (m ≤ 9223372036854775808) := by
  apply decimalWithinText_decimalDigitList m limit64Neg 9223372036854775808
  · exact limit64Neg_digits
  · decide
  · rw [limit64Neg_length]; decide
  · rw [limit64Neg_length]; decide
  · rw [limit64Neg_length]; decide

theorem decimalWithin64PosText_decimalDigitList (m : Nat) :
    decimalWithinText limit64Pos (decimalDigitList m) =
      decide (m ≤ 18446744073709551615) := by
  apply decimalWithinText_decimalDigitList m limit64Pos 18446744073709551615
  · exact limit64Pos_digits
  · decide
  · rw [limit64Pos_length]; decide
  · rw [limit64Pos_length]; decide
  · rw [limit64Pos_length]; decide

/-! ## Relation to D1's integer ranges -/

/-- The canonical signed decimal spelling of an `Int`. -/
def signedDecimalDigits (n : Int) : List UInt8 :=
  if n < 0 then 0x2D :: decimalDigitList n.natAbs else decimalDigitList n.natAbs

private theorem decimalWithin53Text_signed (n : Int) :
    decimalWithin53Text (signedDecimalDigits n) =
      decimalWithin53Text (decimalDigitList n.natAbs) := by
  unfold decimalWithin53Text decimalWithinText
  by_cases hneg : n < 0
  · have hs : signedDecimalDigits n = 0x2D :: decimalDigitList n.natAbs := by
      simp [signedDecimalDigits, hneg]
    rw [hs, stripMinus_cons, stripMinus_decimalDigitList]
  · have hs : signedDecimalDigits n = decimalDigitList n.natAbs := by
      simp [signedDecimalDigits, hneg]
    rw [hs, stripMinus_decimalDigitList]

private theorem decimalWithin64Text_signed_neg (n : Int) (hneg : n < 0) :
    decimalWithin64Text (signedDecimalDigits n) (decide (n < 0)) =
      decimalWithinText limit64Neg (decimalDigitList n.natAbs) := by
  have hs : signedDecimalDigits n = 0x2D :: decimalDigitList n.natAbs := by
    simp [signedDecimalDigits, hneg]
  have hnegb : decide (n < 0) = true := decide_eq_true hneg
  unfold decimalWithin64Text
  rw [hs, hnegb]
  change decimalWithinText limit64Neg (0x2D :: decimalDigitList n.natAbs) =
    decimalWithinText limit64Neg (decimalDigitList n.natAbs)
  unfold decimalWithinText
  rw [stripMinus_cons, stripMinus_decimalDigitList]

private theorem decimalWithin64Text_signed_nonneg (n : Int) (hneg : ¬ n < 0) :
    decimalWithin64Text (signedDecimalDigits n) (decide (n < 0)) =
      decimalWithinText limit64Pos (decimalDigitList n.natAbs) := by
  have hs : signedDecimalDigits n = decimalDigitList n.natAbs := by
    simp [signedDecimalDigits, hneg]
  have hnegb : decide (n < 0) = false := decide_eq_false hneg
  unfold decimalWithin64Text
  rw [hs, hnegb]
  change decimalWithinText limit64Pos (decimalDigitList n.natAbs) =
    decimalWithinText limit64Pos (decimalDigitList n.natAbs)
  rfl

/-- `decimalWithin53` on canonical decimal text is D1's `intValueInRange`. -/
theorem decimalWithin53_refines_intValueInRange (n : Int) :
    decimalWithin53Text (signedDecimalDigits n) = intValueInRange n := by
  rw [decimalWithin53Text_signed, decimalWithin53Text_decimalDigitList]
  rfl

/-- `decimalWithin64` on canonical signed decimal text is D1's
`intKeyInRange`. -/
theorem decimalWithin64_refines_intKeyInRange (n : Int) :
    decimalWithin64Text (signedDecimalDigits n) (decide (n < 0)) =
      intKeyInRange n := by
  unfold intKeyInRange
  by_cases hneg : n < 0
  · rw [decimalWithin64Text_signed_neg n hneg,
      decimalWithin64NegText_decimalDigitList]
    have hnot : ¬ (0 : Int) ≤ n := by omega
    simp [hnot]
  · have hnonneg : (0 : Int) ≤ n := by omega
    rw [decimalWithin64Text_signed_nonneg n hneg,
      decimalWithin64PosText_decimalDigitList]
    simp [hnonneg]

/-! ## Boundary and noncanonical witnesses -/

theorem witness_decimalWithin53_bounds :
    decimalWithin53Text (decimalDigitList 9007199254740991) = true ∧
    decimalWithin53Text (decimalDigitList 9007199254740992) = false ∧
    decimalWithin53Text (0x2D :: decimalDigitList 9007199254740991) = true ∧
    decimalWithin53Text (0x30 :: limit53) = false := by
  decide

theorem witness_decimalWithin64_bounds :
    decimalWithin64Text (decimalDigitList 18446744073709551615) false = true ∧
    decimalWithin64Text (decimalDigitList 18446744073709551616) false = false ∧
    decimalWithin64Text (0x2D :: decimalDigitList 9223372036854775808) true = true ∧
    decimalWithin64Text (0x2D :: decimalDigitList 9223372036854775809) true = false := by
  decide

theorem witness_decimalWithin_signed_zero :
    signedDecimalDigits 0 = decimalDigitList 0 ∧
    signedDecimalDigits (-42) = 0x2D :: decimalDigitList 42 := by
  decide

#print axioms decimalWithin53_pin_shape
#print axioms decimalWithin64_pin_shape
#print axioms byteLe_cons_cons
#print axioms digitsVal_cons
#print axioms digitsVal_append_singleton
#print axioms digitsVal_lt_pow
#print axioms digitsVal_decimalDigitList
#print axioms decimalWithinText_decimalDigitList
#print axioms decimalWithin53Text_decimalDigitList
#print axioms decimalWithin64NegText_decimalDigitList
#print axioms decimalWithin64PosText_decimalDigitList
#print axioms decimalWithin53_refines_intValueInRange
#print axioms decimalWithin64_refines_intKeyInRange
#print axioms witness_decimalWithin53_bounds
#print axioms witness_decimalWithin64_bounds
#print axioms witness_decimalWithin_signed_zero

end Zjson.Theory.ZigSubset.Encoder
