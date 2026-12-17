import LeanLLVM.JSON.Bytes
import LeanLLVM.JSON.Spec
import Zjson.JsonCodec.Value
import Zjson.JsonCodec.Encode
import Zjson.JsonCodec.Decode
import LeanLLVM.JSON.Correct

set_option autoImplicit false

namespace Zjson.JsonCodec

open LeanLLVM.JSON
open ByteString

/-- Canonicalize bytes: decode and re-encode, and leave a refusal untouched. -/
def canonical (bs : Bytes) : Bytes :=
  match decode bs with
  | some v => encode v
  | none => bs

/-- Bytes are canonical when they are the encoding of a canonical value. -/
def CanonicalBytes (bs : Bytes) : Prop :=
  ∃ v : Value, CanonicalValue v ∧ bs = encode v

/-! ### Byte plumbing

The lemmas below are the append, lookup and run facts the strict derivations
need.  Each is stated in the right-associated form the serializer's own
equations produce, so one rewrite normalises a goal.

Lengths are read in the `.size` spelling throughout, because that is the field
`ByteString` carries and the form `omega` sees through. -/

/-- The size of an append is the sum of the sizes. -/
theorem size_append (a b : Bytes) : (a ++ b).size = a.size + b.size :=
  ByteString.length_append a b

/-- The empty byte string has size zero. -/
theorem size_empty : (ByteString.empty : Bytes).size = 0 := ByteString.length_empty

/-- A prefix of an append is the prefix. -/
theorem take_append_self (X rest : Bytes) : (X ++ rest).take X.size = X := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_take, ByteString.toList_append]
  rw [← ByteString.toList_length, List.take_left]

/-- The empty whitespace range at any index. -/
theorem spaceAt_refl (bs : Bytes) (i : Nat) : SpaceAt bs i i :=
  ⟨Nat.le_refl i, by intro k b h1 h2 _; omega⟩

/-- A lookup at the prefix's length reads the first byte after it. -/
theorem getElem?_append_self (P X : Bytes) : (P ++ X)[P.size]? = X[0]? := by
  rw [ByteString.getElem?_append, ite_eq_right (by simp), Nat.sub_self]

/-- A lookup past the prefix is a lookup in the suffix. -/
theorem getElem?_append_add (P X : Bytes) (i : Nat) : (P ++ X)[P.size + i]? = X[i]? := by
  rw [ByteString.getElem?_append, ite_eq_right (by simp),
    show P.size + i - P.size = i by omega]

/-- A drop past the prefix drops in the suffix. -/
theorem drop_append_add (P X : Bytes) (i : Nat) : (P ++ X).drop (P.size + i) = X.drop i := by
  rw [← ByteString.drop_drop]
  exact congrArg (fun t => t.drop i) (ByteString.drop_left P X)

/-- A literal prefix stands at the prefix's length. -/
theorem hasPrefix_literal (P : Bytes) (l : List UInt8) (rest : Bytes) :
    HasPrefix (P ++ (literal l ++ rest)) P.size (literal l) := by
  unfold HasPrefix
  have hd : (P ++ (literal l ++ rest)).drop P.size = literal l ++ rest :=
    ByteString.drop_left P (literal l ++ rest)
  rw [hd]
  exact take_append_self (literal l) rest

/-- The opening byte of a container. -/
theorem getElem?_open_bracket (P : Bytes) (op : UInt8) (Y : Bytes) :
    (P ++ (op +: Y))[P.size]? = some op := by
  rw [getElem?_append_self, ByteString.getElem?_cons_zero]

/-- The byte one past the opening byte. -/
theorem getElem?_second (P : Bytes) (op c : UInt8) (Z : Bytes) :
    (P ++ (op +: (c +: Z)))[P.size + 1]? = some c := by
  rw [getElem?_append_add, ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero]

/-- The closing byte of a container stands directly after its contents. -/
theorem getElem?_close_after (E : Bytes) (close : UInt8) (Z : Bytes) :
    (E ++ (close +: Z))[E.size]? = some close := by
  rw [getElem?_append_self, ByteString.getElem?_cons_zero]

/-- The closing byte of a container read through a prefix. -/
theorem getElem?_close_bracket (P : Bytes) (op : UInt8) (E : Bytes) (close : UInt8)
    (Z : Bytes) : (P ++ (op +: (E ++ (close +: Z))))[P.size + 1 + E.size]? = some close := by
  rw [show P.size + 1 + E.size = P.size + (1 + E.size) by omega,
    getElem?_append_add, show 1 + E.size = E.size + 1 by omega,
    ByteString.getElem?_cons_succ, getElem?_close_after]

/-- The comma after an encoded value. -/
theorem getElem?_comma_after (P : Bytes) (E Y : Bytes) :
    (P ++ (E ++ (0x2C +: Y)))[P.size + E.size]? = some 0x2C := by
  rw [getElem?_append_add, getElem?_append_self, ByteString.getElem?_cons_zero]

/-- The colon after an encoded member name. -/
theorem getElem?_colon_after (A : Bytes) (Y : Bytes) :
    (A ++ (0x3A +: Y))[A.size]? = some 0x3A := by
  rw [getElem?_append_self, ByteString.getElem?_cons_zero]

/-- The element/comma split the list encoding produces. -/
theorem encodeElems_cons_cons (v w : Value) (ws : List Value) :
    encodeElems (v :: w :: ws) = encode v ++ (0x2C +: encodeElems (w :: ws)) := rfl

/-- An empty element list has no bytes. -/
theorem encodeElems_nil : encodeElems ([] : List Value) = ByteString.empty := rfl

/-- A singleton's element bytes are the value's bytes. -/
theorem encodeElems_single (v : Value) : encodeElems [v] = encode v := by
  simp [encodeElems, encodeElemsTail, ByteString.append_empty]

/-- An empty member list has no bytes. -/
theorem encodeMembers_nil : encodeMembers ([] : List (List Nat × Value)) = ByteString.empty := rfl

/-- The member/comma split the object encoding produces. -/
theorem encodeMembers_cons_cons (k : List Nat) (v : Value)
    (m' : List Nat × Value) (ms : List (List Nat × Value)) :
    encodeMembers ((k, v) :: m' :: ms) =
      encodeMembers [(k, v)] ++ (0x2C +: encodeMembers (m' :: ms)) := by
  simp only [encodeMembers, encodeMembersTail, ByteString.append_assoc,
    ByteString.cons_append, ByteString.empty_append]

/-- A singleton member's bytes followed by anything. -/
theorem encodeMembers_single_append (k : List Nat) (v : Value) (Z : Bytes) :
    encodeMembers [(k, v)] ++ Z =
      0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ Z)))) := by
  rw [show encodeMembers [(k, v)] =
      0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ empty)))) from by
    simp [encodeMembers, encodeMembersTail]]
  simp only [ByteString.cons_append, ByteString.append_assoc, ByteString.empty_append]

/-- A number's bytes followed by anything are its lexeme's. -/
theorem encode_number_append (lex : Bytes) (rest : Bytes) :
    encode (.number lex) ++ rest = lex ++ rest := rfl

/-- A string's bytes followed by anything. -/
theorem encode_string_append (cs : List Nat) (rest : Bytes) :
    encode (.string cs) ++ rest = 0x22 +: (encodeChars cs ++ (0x22 +: rest)) := by
  simp only [encode, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

/-- An array's bytes followed by anything. -/
theorem encode_array_append (es : List Value) (rest : Bytes) :
    encode (.array es) ++ rest = 0x5B +: (encodeElems es ++ (0x5D +: rest)) := by
  simp only [encode, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

/-- An object's bytes followed by anything. -/
theorem encode_object_append (ms : List (List Nat × Value)) (rest : Bytes) :
    encode (.object ms) ++ rest = 0x7B +: (encodeMembers ms ++ (0x7D +: rest)) := by
  simp only [encode, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

/-- The append normal form the element/comma split needs. -/
theorem append_comma_shift (P E T Z : Bytes) :
    P ++ ((E ++ (0x2C +: T)) ++ Z) = (P ++ (E ++ (0x2C +: empty))) ++ (T ++ Z) := by
  simp only [ByteString.append_assoc, ByteString.cons_append, ByteString.empty_append]

/-- Pulling a member prefix out of the member list's bytes. -/
theorem member_prefix_shift (P E T Z : Bytes) :
    (P ++ (E ++ (0x2C +: empty))) ++ (T ++ Z) = P ++ (E ++ ((0x2C +: T) ++ Z)) := by
  simp only [ByteString.append_assoc, ByteString.cons_append, ByteString.empty_append]

/-- Pulling the value out of a member's bytes. -/
theorem member_value_shift (P : Bytes) (k : List Nat) (v : Value) (Z : Bytes) :
    P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ Z))))) =
      (P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: empty))))) ++ (encode v ++ Z) := by
  simp only [ByteString.append_assoc, ByteString.cons_append, ByteString.empty_append]

/-! ### Whitespace

A serialized document never begins with a byte RFC 8259 §2 calls whitespace.  The
`skipFrom` calls in the container clauses then leave the position where it was. -/

/-- The whitespace test as the four byte comparisons it is. -/
theorem isSpaceB_eq_false_iff {b : UInt8} :
    IsSpaceB b = false ↔ b ≠ 0x20 ∧ b ≠ 0x09 ∧ b ≠ 0x0A ∧ b ≠ 0x0D := by
  simp only [IsSpaceB, Bool.or_eq_false_iff, decide_eq_false_iff_not, and_assoc]

/-- A leading digit is not whitespace. -/
theorem isSpaceB_false_of_lead {b : UInt8} (h1 : 0x31 ≤ b) :
    IsSpaceB b = false := by
  rw [isSpaceB_eq_false_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
  · rw [heq] at h1; exact absurd h1 (by decide)
  · rw [heq] at h1; exact absurd h1 (by decide)
  · rw [heq] at h1; exact absurd h1 (by decide)
  · rw [heq] at h1; exact absurd h1 (by decide)

/-- `int` begins with `0` or with a digit `1-9`. -/
theorem intPart_head {ip : Bytes} (h : IntPart ip) :
    ∃ c ip', ip = c +: ip' ∧ IsSpaceB c = false := by
  cases h with
  | zero => exact ⟨0x30, empty, rfl, by decide⟩
  | lead h1 h2 hr => exact ⟨_, _, rfl, isSpaceB_false_of_lead h1⟩

/-- An `int` followed by any tail begins with the `int`'s first byte. -/
theorem intPart_append_head {ip : Bytes} (h : IntPart ip) (X : Bytes) :
    ∃ c rest, ip ++ X = c +: rest ∧ IsSpaceB c = false := by
  obtain ⟨c, ip', hc, hns⟩ := intPart_head h
  exact ⟨c, ip' ++ X, by rw [hc, ByteString.cons_append], hns⟩

/-- A number lexeme begins with `-` or a digit, so not with whitespace. -/
theorem rfcNumber_head {lex : Bytes} (h : RfcNumber lex) :
    ∃ c lex', lex = c +: lex' ∧ IsSpaceB c = false := by
  cases h with
  | pos hb =>
      cases hb with
      | plain hi => exact intPart_head hi
      | frac hi hf => exact intPart_append_head hi _
      | exp hi he => exact intPart_append_head hi _
      | fracExp hi hf he =>
          rw [ByteString.append_assoc]
          exact intPart_append_head hi _
  | neg hb => exact ⟨0x2D, _, rfl, by decide⟩

/-- A serialized value begins with a non-whitespace byte. -/
theorem encode_head_not_space (v : Value) (h : Encodable v) :
    ∃ b rest, encode v = b +: rest ∧ IsSpaceB b = false := by
  cases v with
  | null =>
      exact ⟨0x6E, literal [0x75, 0x6C, 0x6C],
        by rw [show encode (Value.null) = literal [0x6E, 0x75, 0x6C, 0x6C] from rfl,
          ByteString.literal_cons], by decide⟩
  | bool b =>
      cases b
      · exact ⟨0x66, literal [0x61, 0x6C, 0x73, 0x65],
          by rw [show encode (.bool false) = literal [0x66, 0x61, 0x6C, 0x73, 0x65] from rfl,
            ByteString.literal_cons], by decide⟩
      · exact ⟨0x74, literal [0x72, 0x75, 0x65],
          by rw [show encode (.bool true) = literal [0x74, 0x72, 0x75, 0x65] from rfl,
            ByteString.literal_cons], by decide⟩
  | string cs => exact ⟨0x22, encodeChars cs ++ (0x22 +: empty), rfl, by decide⟩
  | number lex => exact rfcNumber_head h
  | array es => exact ⟨0x5B, encodeElems es ++ (0x5D +: empty), rfl, by decide⟩
  | object ms => exact ⟨0x7B, encodeMembers ms ++ (0x7D +: empty), rfl, by decide⟩

/-- The element bytes followed by anything begin with a non-whitespace byte. -/
theorem encodeElems_head_not_space (v : Value) (vs : List Value) (hv : Encodable v)
    (Z : Bytes) : ∃ c rest, encodeElems (v :: vs) ++ Z = c +: rest ∧ IsSpaceB c = false := by
  obtain ⟨c, X, hc, hns⟩ := encode_head_not_space v hv
  refine ⟨c, X ++ (encodeElemsTail vs ++ Z), ?_, hns⟩
  rw [show encodeElems (v :: vs) = encode v ++ encodeElemsTail vs from rfl,
    ByteString.append_assoc, hc, ByteString.cons_append]

/-- The member bytes followed by anything begin with a non-whitespace byte. -/
theorem encodeMembers_head_not_space (k : List Nat) (v : Value)
    (ms : List (List Nat × Value)) (Z : Bytes) :
    ∃ c rest, encodeMembers ((k, v) :: ms) ++ Z = c +: rest ∧ IsSpaceB c = false := by
  refine ⟨0x22, (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms)))) ++ Z,
    ?_, by decide⟩
  rw [show encodeMembers ((k, v) :: ms) =
      0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms))))
      from rfl, ByteString.cons_append]

/-- A whitespace run starting at a non-whitespace byte is empty. -/
theorem spaceRun_cons_notSpace {b : UInt8} {X : Bytes} (hns : IsSpaceB b = false) :
    spaceRun (b +: X) = 0 := by
  rw [spaceRun_cons, hns]
  simp

/-- `skipFrom` at a non-whitespace byte does not move. -/
theorem skipFrom_zero_notSpace {c : UInt8} {X : Bytes} (hns : IsSpaceB c = false) :
    skipFrom (c +: X) 0 = 0 := by
  rw [skipFrom_def, ByteString.drop_zero, spaceRun_cons_notSpace hns]

/-- `skipFrom` one past a byte does not move when the next byte is not whitespace. -/
theorem skipFrom_one_notSpace {b c : UInt8} {X : Bytes} (hns : IsSpaceB c = false) :
    skipFrom (b +: (c +: X)) 1 = 1 := by
  rw [skipFrom_def, ByteString.drop_succ_cons, ByteString.drop_zero,
    spaceRun_cons_notSpace hns]

/-- `skipFrom` behind a prefix is the prefix plus the skip in the suffix. -/
theorem skipFrom_append (P Z : Bytes) (i : Nat) :
    skipFrom (P ++ Z) (P.size + i) = P.size + skipFrom Z i := by
  rw [skipFrom_def, skipFrom_def, drop_append_add]
  omega

/-- `skipFrom` at the end of the input stays there. -/
theorem skipFrom_length (bs : Bytes) : skipFrom bs bs.length = bs.length := by
  rw [skipFrom_def, ByteString.drop_length, spaceRun_empty]
  omega

/-! ### Hexadecimal digits

The lowercase hex digits of `uEscape` are the digits `Hex4` reads back: the four
digits of a value below `0x10000` reassemble to it. -/

/-- A hexadecimal digit's value is the digit.  The sixteen cases are enumerated
because the digit's byte is a computed `UInt8.ofNat`. -/
theorem hexVal_hexDigit (n : Nat) (h : n < 16) : HexVal (hexDigit n) = some n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | _ + 16 => omega

/-- Four hex digits of a value below `0x10000` read back as that value. -/
theorem hex4_uEscape (c : Nat) (h : c < 0x10000) :
    Hex4 (hexDigit (c / 0x1000 % 0x10)) (hexDigit (c / 0x100 % 0x10))
      (hexDigit (c / 0x10 % 0x10)) (hexDigit (c % 0x10)) = some c := by
  unfold Hex4
  rw [hexVal_hexDigit _ (by omega), hexVal_hexDigit _ (by omega),
    hexVal_hexDigit _ (by omega), hexVal_hexDigit _ (by omega)]
  simp only [Option.some.injEq]
  omega

/-- `uEscape`'s bytes are the escape's cons chain. -/
theorem uEscape_eq_cons (c : Nat) (rest : Bytes) :
    uEscape c ++ rest =
      0x5C +: 0x75 +: hexDigit (c / 0x1000 % 0x10) +: hexDigit (c / 0x100 % 0x10) +:
        hexDigit (c / 0x10 % 0x10) +: hexDigit (c % 0x10) +: rest := by
  simp only [uEscape, ByteString.literal_cons, ByteString.cons_append]
  rw [show (literal [] : Bytes) = empty from rfl, ByteString.empty_append]

/-! ### String characters

Every code point the policy allows has a strict-mode character derivation for its
canonical escape. -/

/-- One allowed code point's canonical bytes read back as that code point. -/
theorem strChar_escapeChar (c : Nat) (hc : CharAllowed c) (rest : Bytes) :
    StrChar .strict (escapeChar c ++ rest) c rest := by
  unfold escapeChar
  by_cases h1 : c = 0x22
  · rw [ite_eq_left h1, h1]
    simp only [ByteString.literal_cons, ByteString.cons_append]
    exact StrChar.short (by decide)
  · rw [ite_eq_right h1]
    by_cases h2 : c = 0x5C
    · rw [ite_eq_left h2, h2]
      simp only [ByteString.literal_cons, ByteString.cons_append]
      exact StrChar.short (by decide)
    · rw [ite_eq_right h2]
      by_cases h3 : c = 0x08
      · rw [ite_eq_left h3, h3]
        simp only [ByteString.literal_cons, ByteString.cons_append]
        exact StrChar.short (by decide)
      · rw [ite_eq_right h3]
        by_cases h4 : c = 0x0C
        · rw [ite_eq_left h4, h4]
          simp only [ByteString.literal_cons, ByteString.cons_append]
          exact StrChar.short (by decide)
        · rw [ite_eq_right h4]
          by_cases h5 : c = 0x0A
          · rw [ite_eq_left h5, h5]
            simp only [ByteString.literal_cons, ByteString.cons_append]
            exact StrChar.short (by decide)
          · rw [ite_eq_right h5]
            by_cases h6 : c = 0x0D
            · rw [ite_eq_left h6, h6]
              simp only [ByteString.literal_cons, ByteString.cons_append]
              exact StrChar.short (by decide)
            · rw [ite_eq_right h6]
              by_cases h7 : c = 0x09
              · rw [ite_eq_left h7, h7]
                simp only [ByteString.literal_cons, ByteString.cons_append]
                exact StrChar.short (by decide)
              · rw [ite_eq_right h7]
                by_cases h8 : 0x20 ≤ c ∧ c ≤ 0x7E
                · rw [ite_eq_left h8]
                  have hto : (UInt8.ofNat c).toNat = c := by
                    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                  have h128 : (0x80 : UInt8).toNat = 128 := by decide
                  have hchr : StrChar .strict (UInt8.ofNat c +: rest) (UInt8.ofNat c).toNat rest :=
                    StrChar.unescaped (Utf8Char.one (b := UInt8.ofNat c) (by
                        rw [UInt8.lt_iff_toNat_lt, hto, h128]; omega))
                      (by rw [hto]; omega) (by rw [hto]; omega)
                      (by rw [hto]; omega) (by rw [hto]; exact hc)
                  rw [show (literal [UInt8.ofNat c] : Bytes) = UInt8.ofNat c +: empty from rfl,
                    ByteString.cons_append, ByteString.empty_append]
                  simpa [hto] using hchr
                · rw [ite_eq_right h8]
                  by_cases h9 : c ≤ 0xFFFF
                  · rw [ite_eq_left h9]
                    rw [uEscape_eq_cons]
                    exact StrChar.escU (hex4_uEscape c (by omega)) hc.1 hc
                  · rw [ite_eq_right h9]
                    have hcl : c ≤ 0x10FFFF := hc.1.1
                    refine StrChar.escPair (hi := 0xD800 + (c - 0x10000) / 0x400)
                      (lo := 0xDC00 + (c - 0x10000) % 0x400)
                      (hex4_uEscape _ (by omega)) (hex4_uEscape _ (by omega))
                      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_ hc
                    · omega

/-- A code-point list's canonical bytes read back as that list, leaving the
closing quote. -/
theorem strChars_encodeChars (cs : List Nat) (h : ∀ c ∈ cs, CharAllowed c) (rest : Bytes) :
    StrChars .strict (encodeChars cs ++ (0x22 +: rest)) cs rest := by
  induction cs with
  | nil =>
      simp only [encodeChars, ByteString.empty_append]
      exact StrChars.nil
  | cons c cs ih =>
      rw [encodeChars, ByteString.append_assoc]
      exact StrChars.cons (strChar_escapeChar c (h c (by simp)) _)
        (ih (fun c' hc' => h c' (by simp [hc'])))

/-- A string literal's bytes derive as a string in strict mode. -/
theorem stringAt_encode (cs : List Nat) (h : ∀ c ∈ cs, CharAllowed c) (P rest : Bytes) :
    StringAt .strict (P ++ (0x22 +: (encodeChars cs ++ (0x22 +: rest)))) P.size
      (P.size + (2 + (encodeChars cs).size)) cs := by
  refine ⟨?_, rest, ?_, ?_⟩
  · rw [getElem?_append_self, ByteString.getElem?_cons_zero]
  · rw [drop_append_add, ByteString.drop_succ_cons, ByteString.drop_zero]
    exact strChars_encodeChars cs h rest
  · rw [drop_append_add]
    rw [show 2 + (encodeChars cs).size = (encodeChars cs).size + 1 + 1 by omega,
      ByteString.drop_succ_cons, drop_append_add, ByteString.drop_succ_cons,
      ByteString.drop_zero]

/-- The colon of an encoded member, read at the end of its name. -/
theorem getElem?_member_colon (k : List Nat) (v : Value) (P Z : Bytes) :
    (P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ Z))))))[P.size + (2 + (encodeChars k).size)]? =
      some 0x3A := by
  rw [show P.size + (2 + (encodeChars k).size)
        = P.size + (0x22 +: (encodeChars k ++ (0x22 +: empty))).size from by
      simp only [ByteString.size_cons, size_append, size_empty]
      omega]
  rw [show P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ Z)))))
        = P ++ ((0x22 +: (encodeChars k ++ (0x22 +: empty))) ++ (0x3A +: (encode v ++ Z)))
      from by
    simp only [ByteString.append_assoc, ByteString.cons_append,
      ByteString.empty_append]]
  rw [getElem?_append_add, getElem?_colon_after]

/-! ### Encoded sizes -/

/-- The null literal's size. -/
theorem size_encode_null : (encode (Value.null)).size = 4 := by
  rw [show encode (Value.null) = literal [0x6E, 0x75, 0x6C, 0x6C] from rfl]
  simp

/-- `true`'s size. -/
theorem size_encode_true : (encode (.bool true)).size = 4 := by
  rw [show encode (.bool true) = literal [0x74, 0x72, 0x75, 0x65] from rfl]
  simp

/-- `false`'s size. -/
theorem size_encode_false : (encode (.bool false)).size = 5 := by
  rw [show encode (.bool false) = literal [0x66, 0x61, 0x6C, 0x73, 0x65] from rfl]
  simp

/-- A number's size is its lexeme's. -/
theorem size_encode_number (lex : Bytes) : (encode (.number lex)).size = lex.size := rfl

/-- A string's size. -/
theorem size_encode_string (cs : List Nat) :
    (encode (.string cs)).size = 2 + (encodeChars cs).size := by
  rw [show encode (.string cs) = 0x22 +: (encodeChars cs ++ (0x22 +: empty)) from rfl,
    ByteString.size_cons, size_append, ByteString.size_cons, size_empty]
  omega

/-- An array's size. -/
theorem size_encode_array (es : List Value) :
    (encode (.array es)).size = 2 + (encodeElems es).size := by
  rw [show encode (.array es) = 0x5B +: (encodeElems es ++ (0x5D +: empty)) from rfl,
    ByteString.size_cons, size_append, ByteString.size_cons, size_empty]
  omega

/-- An object's size. -/
theorem size_encode_object (ms : List (List Nat × Value)) :
    (encode (.object ms)).size = 2 + (encodeMembers ms).size := by
  rw [show encode (.object ms) = 0x7B +: (encodeMembers ms ++ (0x7D +: empty)) from rfl,
    ByteString.size_cons, size_append, ByteString.size_cons, size_empty]
  omega

/-- An element list's bytes are no longer than its comma-tails. -/
theorem size_encodeElems_le_tail (vs : List Value) :
    (encodeElems vs).size ≤ (encodeElemsTail vs).size := by
  cases vs with
  | nil => simp [encodeElems, encodeElemsTail]
  | cons v vs =>
      rw [show encodeElemsTail (v :: vs) = 0x2C +: encodeElems (v :: vs) from rfl,
        ByteString.size_cons]
      omega

/-- A member list's bytes are no longer than its comma-tails. -/
theorem size_encodeMembers_le_tail (ms : List (List Nat × Value)) :
    (encodeMembers ms).size ≤ (encodeMembersTail ms).size := by
  cases ms with
  | nil => simp [encodeMembers, encodeMembersTail]
  | cons m ms =>
      obtain ⟨k, v⟩ := m
      rw [show encodeMembersTail ((k, v) :: ms) = 0x2C +: encodeMembers ((k, v) :: ms) from rfl,
        ByteString.size_cons]
      omega

/-! ### The character policy from the value predicate

`Encodable` mirrors `Value.charPolicy` clause for clause; the induction is
measured by `sizeOf` so the array and object clauses may descend into their
element lists. -/

/-- Clause transfer over an array's element list: given the value clause below
`n`, every encodable element satisfies the policy. -/
theorem elems_policy_of (n : Nat)
    (H : ∀ (v : Value), sizeOf v < n → Encodable v → Policy v)
    (es : List Value) (hsz : sizeOf es < n + 1) (h : elemsEncodable es) :
    ∀ v ∈ es, Policy v := by
  induction es with
  | nil => intro v hv; simp at hv
  | cons w ws ih =>
      intro v hv
      have h' : Encodable w ∧ elemsEncodable ws := h
      have hsz' : sizeOf ws < n + 1 := by
        have h1 : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
        omega
      rcases List.mem_cons.mp hv with heq | hv''
      · rw [heq]
        exact H w (by
          have h2 : sizeOf w < sizeOf (w :: ws) := List.sizeOf_lt_of_mem (by simp)
          omega) h'.1
      · exact ih hsz' h'.2 v hv''

/-- Clause transfer over an object's member list. -/
theorem members_policy_of (n : Nat)
    (H : ∀ (v : Value), sizeOf v < n → Encodable v → Policy v)
    (ms : List (List Nat × Value)) (hsz : sizeOf ms < n + 1) (h : membersEncodable ms) :
    ∀ m ∈ ms, (∀ c ∈ m.1, CharAllowed c) ∧ Policy m.2 := by
  induction ms with
  | nil => intro m hm; simp at hm
  | cons m' ms' ih =>
      obtain ⟨k', v'⟩ := m'
      intro m hm
      have h' : (∀ c ∈ k', CharAllowed c) ∧ Encodable v' ∧ membersEncodable ms' := h
      have hsz' : sizeOf ms' < n + 1 := by
        have h1 : sizeOf ((k', v') :: ms') = 1 + sizeOf (k', v') + sizeOf ms' := by simp_wf
        omega
      rcases List.mem_cons.mp hm with heq | hm'
      · rw [heq]
        refine ⟨h'.1, ?_⟩
        exact H v' (by
          have h2 : sizeOf v' < sizeOf ((k', v') :: ms') := by
            have h3 : sizeOf v' < sizeOf (k', v') := by
              have h4 : sizeOf (k', v') = 1 + sizeOf k' + sizeOf v' := by simp_wf
              omega
            exact Nat.lt_trans h3 (List.sizeOf_lt_of_mem (by simp))
          omega) h'.2.1
      · exact ih hsz' h'.2.2 m hm'

theorem policy_aux (n : Nat) :
    (∀ (v : Value), sizeOf v < n → Encodable v → Policy v) ∧
    (∀ (es : List Value), sizeOf es < n → elemsEncodable es → ∀ v ∈ es, Policy v) ∧
    (∀ (ms : List (List Nat × Value)), sizeOf ms < n → membersEncodable ms →
        ∀ m ∈ ms, (∀ c ∈ m.1, CharAllowed c) ∧ Policy m.2) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v hv h; exact absurd hv (Nat.not_lt_zero _)
      · intro es hsz h v hv'; exact absurd hsz (Nat.not_lt_zero _)
      · intro ms hsz h m hm; exact absurd hsz (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, ihE, ihM⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro v hv h
        cases v with
        | null => exact charPolicy_null
        | bool b => exact charPolicy_bool b
        | string cs => exact (charPolicy_string cs).mpr h
        | number lex => exact charPolicy_number lex
        | array es =>
            have hs : sizeOf es < n := by
              have h1 : sizeOf (Value.array es) = 1 + sizeOf es := by simp_wf
              omega
            exact (charPolicy_array es).mpr (fun v hv' => ihE es hs h v hv')
        | object ms =>
            have hs : sizeOf ms < n := by
              have h1 : sizeOf (Value.object ms) = 1 + sizeOf ms := by simp_wf
              omega
            exact (charPolicy_object ms).mpr
              ((membersPolicy_iff ms).mpr (fun m hm => ihM ms hs h m hm))
      · intro es hsz h v hv'
        exact elems_policy_of n ihV es hsz h v hv'
      · intro ms hsz h m hm
        exact members_policy_of n ihV ms hsz h m hm

/-- Every encodable value satisfies the character policy. -/
theorem encodable_policy (v : Value) (h : Encodable v) : Policy v :=
  (policy_aux (sizeOf v + 1)).1 v (by omega) h

/-! ### The strict derivation of the canonical document

The four clauses below are mutually recursive: a container's derivation calls the
element list clauses, and those call the value clause on their elements.  The
induction is measured by `sizeOf`, so a call on a subterm lands at a smaller
measure. -/

theorem strict_aux (n : Nat) :
    (∀ (v : Value), sizeOf v < n → Encodable v → ∀ (P rest : Bytes),
        ValueAt .strict (P ++ (encode v ++ rest)) P.size v (P.size + (encode v).size)) ∧
    (∀ (v : Value) (vs : List Value), sizeOf v + 1 + sizeOf vs < n → Encodable v →
        elemsEncodable vs → ∀ (P Z : Bytes),
        Elems .strict (P ++ (encodeElems (v :: vs) ++ Z)) P.size (v :: vs)
          (P.size + (encodeElems (v :: vs)).size)) ∧
    (∀ (m : List Nat × Value) (ms : List (List Nat × Value)), sizeOf m + 1 + sizeOf ms < n →
        membersEncodable (m :: ms) → ∀ (P Z : Bytes),
        Members .strict (P ++ (encodeMembers (m :: ms) ++ Z)) P.size (m :: ms)
          (P.size + (encodeMembers (m :: ms)).size)) ∧
    (∀ (mem : List Nat × Value), sizeOf mem < n → (∀ c ∈ mem.1, CharAllowed c) →
        Encodable mem.2 → ∀ (P Z : Bytes),
        Member .strict (P ++ (encodeMembers [mem] ++ Z)) P.size mem
          (P.size + (encodeMembers [mem]).size)) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv h P rest; exact absurd hv (Nat.not_lt_zero _)
      · intro v vs hs h hv P Z; exact absurd hs (by omega)
      · intro m ms hs h P Z; exact absurd hs (by omega)
      · intro mem hsz hc hv P Z; exact absurd hsz (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, ihE, ihM, ihm⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv h P rest
        cases v with
        | null =>
            have hthis := ValueAt.null (m := .strict) (bs := P ++ (encode (Value.null) ++ rest))
              (i := P.size) (hasPrefix_literal P [0x6E, 0x75, 0x6C, 0x6C] rest)
            simpa [size_encode_null] using hthis
        | bool b =>
            cases b with
            | true =>
                have hthis := ValueAt.true (m := .strict)
                  (bs := P ++ (encode (.bool true) ++ rest))
                  (i := P.size) (hasPrefix_literal P [0x74, 0x72, 0x75, 0x65] rest)
                simpa [size_encode_true] using hthis
            | false =>
                have hthis := ValueAt.false (m := .strict)
                  (bs := P ++ (encode (.bool false) ++ rest))
                  (i := P.size) (hasPrefix_literal P [0x66, 0x61, 0x6C, 0x73, 0x65] rest)
                simpa [size_encode_false] using hthis
        | number lex =>
            have hrn : RfcNumber lex := h
            have hd : (P ++ (lex ++ rest)).drop P.size = lex ++ rest :=
              ByteString.drop_left P (lex ++ rest)
            have hnum : NumberAt (P ++ (lex ++ rest)) P.size (P.size + lex.size) := by
              refine ⟨by omega, ?_⟩
              rw [show P.size + lex.size - P.size = lex.size by omega, hd,
                take_append_self lex rest]
              exact hrn
            have hval : ((P ++ (lex ++ rest)).drop P.size).take (lex.size) = lex := by
              rw [hd]
              exact take_append_self lex rest
            have hthis := ValueAt.number (m := .strict) (bs := P ++ (lex ++ rest))
              (i := P.size) (j := P.size + lex.size) hnum
            rw [show P ++ (encode (.number lex) ++ rest) = P ++ (lex ++ rest) from by
              rw [encode_number_append]]
            rw [show P.size + (encode (.number lex)).size = P.size + lex.size from by
              rw [size_encode_number]]
            simpa [hval] using hthis
        | string cs =>
            have hstr : StringAt .strict (P ++ (encode (.string cs) ++ rest)) P.size
                (P.size + (2 + (encodeChars cs).size)) cs := by
              rw [show P ++ (encode (.string cs) ++ rest)
                    = P ++ (0x22 +: (encodeChars cs ++ (0x22 +: rest))) from by
                rw [encode_string_append]]
              exact stringAt_encode cs h P rest
            have hthis := ValueAt.string (m := .strict)
              (bs := P ++ (encode (.string cs) ++ rest)) hstr
            simpa [size_encode_string] using hthis
        | array es =>
            rw [encode_array_append]
            rw [show P.size + (encode (.array es)).size
                  = (P.size + 1 + (encodeElems es).size) + 1 from by
                rw [size_encode_array] <;> omega]
            have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
              cases es with
              | nil => exact Or.inl rfl
              | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
            rcases hcases with rfl | ⟨v, vs, rfl⟩
            · rw [encodeElems_nil, ByteString.empty_append]
              rw [show (P.size + 1 + (ByteString.empty : Bytes).size) + 1 = (P.size + 1) + 1 by
                rw [size_empty] <;> omega]
              refine ValueAt.array (m := .strict) (i := P.size) (vs := [])
                (k := P.size + 1) ?_ ?_ ?_
              · exact getElem?_open_bracket P 0x5B _
              · rw [skipFrom_append,
                  skipFrom_one_notSpace (b := 0x5B) (by decide : IsSpaceB 0x5D = false)]
                exact ArrBody.empty (getElem?_second P 0x5B 0x5D rest)
              · exact getElem?_second P 0x5B 0x5D rest
            · have hvv : Encodable v := h.1
              have hvs : elemsEncodable vs := h.2
              have hsz : sizeOf v + 1 + sizeOf vs < n := by
                have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
                have h2 : sizeOf (Value.array (v :: vs)) = 1 + sizeOf (v :: vs) := by simp_wf
                omega
              have hskip : skipFrom (P ++ (0x5B +: (encodeElems (v :: vs) ++ (0x5D +: rest))))
                  (P.size + 1) = P.size + 1 := by
                rw [skipFrom_append]
                obtain ⟨c, X, hc, hns⟩ := encodeElems_head_not_space v vs hvv (0x5D +: rest)
                rw [hc, skipFrom_one_notSpace (b := 0x5B) hns]
              refine ValueAt.array (m := .strict) (i := P.size) (vs := v :: vs)
                (k := P.size + 1 + (encodeElems (v :: vs)).size) ?_ ?_ ?_
              · exact getElem?_open_bracket P 0x5B _
              · rw [hskip]
                rw [show P ++ (0x5B +: (encodeElems (v :: vs) ++ (0x5D +: rest)))
                      = (P ++ (0x5B +: empty)) ++
                          (encodeElems (v :: vs) ++ (0x5D +: rest)) from by
                      simp only [ByteString.append_assoc, ByteString.cons_append,
                        ByteString.empty_append]]
                refine ArrBody.elems ?_ ?_
                · rw [show P.size + 1 = (P ++ (0x5B +: empty)).size from by
                      simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
                  exact ihE v vs hsz hvv hvs (P ++ (0x5B +: empty)) (0x5D +: rest)
                · rw [show P.size + 1 = (P ++ (0x5B +: empty)).size from by
                      simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
                  rw [getElem?_append_add, getElem?_close_after]
              · exact getElem?_close_bracket P 0x5B (encodeElems (v :: vs)) 0x5D rest
        | object ms =>
            rw [encode_object_append]
            rw [show P.size + (encode (.object ms)).size
                  = (P.size + 1 + (encodeMembers ms).size) + 1 from by
                rw [size_encode_object] <;> omega]
            have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
              cases ms with
              | nil => exact Or.inl rfl
              | cons a b => exact Or.inr ⟨a, b, rfl⟩
            rcases hcases with rfl | ⟨m', ms', rfl⟩
            · rw [encodeMembers_nil, ByteString.empty_append]
              rw [show (P.size + 1 + (ByteString.empty : Bytes).size) + 1 = (P.size + 1) + 1 by
                rw [size_empty] <;> omega]
              refine ValueAt.object (m := .strict) (i := P.size) (ms := [])
                (k := P.size + 1) ?_ ?_ ?_
              · exact getElem?_open_bracket P 0x7B _
              · rw [skipFrom_append,
                  skipFrom_one_notSpace (b := 0x7B) (by decide : IsSpaceB 0x7D = false)]
                exact ObjBody.empty (getElem?_second P 0x7B 0x7D rest)
              · exact getElem?_second P 0x7B 0x7D rest
            · obtain ⟨k, v⟩ := m'
              have hchars : ∀ c ∈ k, CharAllowed c := h.1
              have hvv : Encodable v := h.2.1
              have hms : membersEncodable ms' := h.2.2
              have hsz : sizeOf (k, v) + 1 + sizeOf ms' < n := by
                have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
                have h2 : sizeOf (Value.object ((k, v) :: ms'))
                    = 1 + sizeOf ((k, v) :: ms') := by simp_wf
                omega
              have hskip : skipFrom (P ++ (0x7B +: (encodeMembers ((k, v) :: ms') ++ (0x7D +: rest))))
                  (P.size + 1) = P.size + 1 := by
                rw [skipFrom_append]
                obtain ⟨c, X, hc, hns⟩ := encodeMembers_head_not_space k v ms' (0x7D +: rest)
                rw [hc, skipFrom_one_notSpace (b := 0x7B) hns]
              refine ValueAt.object (m := .strict) (i := P.size) (ms := (k, v) :: ms')
                (k := P.size + 1 + (encodeMembers ((k, v) :: ms')).size) ?_ ?_ ?_
              · exact getElem?_open_bracket P 0x7B _
              · rw [hskip]
                rw [show P ++ (0x7B +: (encodeMembers ((k, v) :: ms') ++ (0x7D +: rest)))
                      = (P ++ (0x7B +: empty)) ++
                          (encodeMembers ((k, v) :: ms') ++ (0x7D +: rest)) from by
                      simp only [ByteString.append_assoc, ByteString.cons_append,
                        ByteString.empty_append]]
                refine ObjBody.members ?_ ?_
                · rw [show P.size + 1 = (P ++ (0x7B +: empty)).size from by
                      simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
                  exact ihM (k, v) ms' hsz ⟨hchars, hvv, hms⟩ (P ++ (0x7B +: empty))
                    (0x7D +: rest)
                · rw [show P.size + 1 = (P ++ (0x7B +: empty)).size from by
                      simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
                  rw [getElem?_append_add, getElem?_close_after]
              · exact getElem?_close_bracket P 0x7B (encodeMembers ((k, v) :: ms')) 0x7D rest
      · intro v vs hs h hv P Z
        have hcases : vs = [] ∨ ∃ w ws, vs = w :: ws := by
          cases vs with
          | nil => exact Or.inl rfl
          | cons w ws => exact Or.inr ⟨w, ws, rfl⟩
        rcases hcases with rfl | ⟨w, ws, rfl⟩
        · rw [encodeElems_single]
          refine Elems.last (ihV v (by omega) h P Z) (spaceAt_refl _ _)
        · have hw : Encodable w := hv.1
          have hws : elemsEncodable ws := hv.2
          have hszw : sizeOf w + 1 + sizeOf ws < n := by
            have h1 : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
            omega
          rw [show P.size + (encodeElems (v :: w :: ws)).size
                = (P ++ (encode v ++ (0x2C +: empty))).size +
                    (encodeElems (w :: ws)).size from by
              rw [encodeElems_cons_cons]
              simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
          rw [encodeElems_cons_cons]
          rw [append_comma_shift]
          refine Elems.cons (i := P.size) (j1 := P.size + (encode v).size)
            (j2 := P.size + (encode v).size) ?_ (spaceAt_refl _ _) ?_ (spaceAt_refl _ _) ?_
          · rw [show (P ++ (encode v ++ (0x2C +: empty))) ++ (encodeElems (w :: ws) ++ Z)
                  = P ++ (encode v ++ ((0x2C +: encodeElems (w :: ws)) ++ Z)) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            exact ihV v (by omega) h P _
          · rw [show (P ++ (encode v ++ (0x2C +: empty))) ++ (encodeElems (w :: ws) ++ Z)
                  = P ++ (encode v ++ (0x2C +: (encodeElems (w :: ws) ++ Z))) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            rw [getElem?_comma_after]
          · rw [show P.size + (encode v).size + 1
                  = (P ++ (encode v ++ (0x2C +: empty))).size from by
                simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
            exact ihE w ws hszw hw hws (P ++ (encode v ++ (0x2C +: empty))) Z
      · intro m ms hs h P Z
        obtain ⟨k, v⟩ := m
        have hchars : ∀ c ∈ k, CharAllowed c := h.1
        have hv : Encodable v := h.2.1
        have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
          cases ms with
          | nil => exact Or.inl rfl
          | cons a b => exact Or.inr ⟨a, b, rfl⟩
        rcases hcases with rfl | ⟨m', ms', rfl⟩
        · have hsz : sizeOf (k, v) < n := by omega
          exact Members.last (ihm (k, v) hsz hchars hv P Z) (spaceAt_refl _ _)
        · have hms : membersEncodable (m' :: ms') := h.2.2
          have hszm : sizeOf (k, v) < n := by
            have h1 : sizeOf (m' :: ms') = 1 + sizeOf m' + sizeOf ms' := by simp_wf
            omega
          have hszms : sizeOf m' + 1 + sizeOf ms' < n := by
            have h1 : sizeOf (m' :: ms') = 1 + sizeOf m' + sizeOf ms' := by simp_wf
            omega
          rw [show P.size + (encodeMembers ((k, v) :: m' :: ms')).size
                = (P ++ (encodeMembers [(k, v)] ++ (0x2C +: empty))).size +
                    (encodeMembers (m' :: ms')).size from by
              rw [encodeMembers_cons_cons]
              simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
          rw [encodeMembers_cons_cons]
          rw [append_comma_shift]
          refine Members.cons (i := P.size) (j1 := P.size + (encodeMembers [(k, v)]).size)
            (j2 := P.size + (encodeMembers [(k, v)]).size) ?_ (spaceAt_refl _ _) ?_
            (spaceAt_refl _ _) ?_
          · rw [member_prefix_shift]
            exact ihm (k, v) hszm hchars hv P _
          · rw [show (P ++ (encodeMembers [(k, v)] ++ (0x2C +: empty))) ++
                  (encodeMembers (m' :: ms') ++ Z)
                = P ++ (encodeMembers [(k, v)] ++
                    (0x2C +: (encodeMembers (m' :: ms') ++ Z))) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            rw [getElem?_comma_after]
          · rw [show P.size + (encodeMembers [(k, v)]).size + 1
                  = (P ++ (encodeMembers [(k, v)] ++ (0x2C +: empty))).size from by
                simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
            exact ihM m' ms' hszms hms (P ++ (encodeMembers [(k, v)] ++ (0x2C +: empty))) Z
      · intro mem hsz hchars hv P Z
        obtain ⟨k, v⟩ := mem
        have hszv : sizeOf v < n := by
          have h1 : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := by simp_wf
          omega
        rw [encodeMembers_single_append]
        rw [show P.size + (encodeMembers [(k, v)]).size
              = (P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: empty))))).size +
                  (encode v).size from by
            rw [show encodeMembers [(k, v)] =
                0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ empty)))) from by
              simp [encodeMembers, encodeMembersTail]]
            simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
        refine Member.mk (cs := k) (v := v) (i := P.size)
          (j1 := P.size + (2 + (encodeChars k).size))
          (j2 := P.size + (2 + (encodeChars k).size))
          (j3 := P.size + (2 + (encodeChars k).size) + 1) ?_ ?_ ?_ ?_ ?_
        · exact stringAt_encode k hchars P (0x3A +: (encode v ++ Z))
        · exact spaceAt_refl _ _
        · exact getElem?_member_colon k v P Z
        · exact spaceAt_refl _ _
        · rw [member_value_shift]
          rw [show P.size + (2 + (encodeChars k).size) + 1
                = (P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: empty))))).size from by
              simp only [size_append, ByteString.size_cons, size_empty] <;> omega]
          exact ihV v hszv hv
            (P ++ (0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: empty))))) Z

/-- The canonical document derives as a strict JSON text at the top level. -/
theorem valueAt_encode (v : Value) (h : Encodable v) :
    ValueAt .strict (encode v) 0 v (encode v).size := by
  have hv := (strict_aux (sizeOf v + 1)).1 v (by omega) h empty empty
  simpa [size_empty, ByteString.empty_append, ByteString.append_empty] using hv

/-- The canonical document is a strict text for its value. -/
theorem strictText_encode (v : Value) (h : Encodable v) : StrictText (encode v) v := by
  obtain ⟨c, X, hc, hns⟩ := encode_head_not_space v h
  refine ⟨0, (encode v).size, ?_, valueAt_encode v h, skipFrom_length _⟩
  rw [hc, skipFrom_zero_notSpace hns]

/-! ### Depth and token bounds

`parseRef_complete` needs the value's nesting depth and token count to fit the
limits `decode` derives from the input's length.  Both are bounded by the
encoded size, clause for clause. -/

theorem bound_aux (n : Nat) :
    (∀ (v : Value), sizeOf v < n → Encodable v →
        v.depth ≤ (encode v).size ∧ v.tokenCount ≤ (encode v).size) ∧
    (∀ (vs : List Value), sizeOf vs < n → elemsEncodable vs →
        elemsDepth vs ≤ (encodeElemsTail vs).size ∧
          elemsCount vs ≤ (encodeElemsTail vs).size) ∧
    (∀ (ms : List (List Nat × Value)), sizeOf ms < n → membersEncodable ms →
        membersDepth ms ≤ (encodeMembersTail ms).size ∧
          membersCount ms ≤ (encodeMembersTail ms).size) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v hv h; exact absurd hv (Nat.not_lt_zero _)
      · intro vs hsz h; exact absurd hsz (Nat.not_lt_zero _)
      · intro ms hsz h; exact absurd hsz (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, ihE, ihM⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro v hv h
        cases v with
        | null =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · rw [size_encode_null]; simp [Value.tokenCount] <;> omega
        | bool b =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · cases b with
              | true => rw [size_encode_true]; simp [Value.tokenCount] <;> omega
              | false => rw [size_encode_false]; simp [Value.tokenCount] <;> omega
        | string cs =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · rw [size_encode_string]
              simp [Value.tokenCount] <;> omega
        | number lex =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · rw [size_encode_number]
              have hpos : 0 < lex.size := rfcNumber_nonempty h
              show 1 ≤ lex.size
              omega
        | array es =>
            have hs : sizeOf es < n := by
              have h1 : sizeOf (Value.array es) = 1 + sizeOf es := by simp_wf
              omega
            obtain ⟨hd, ht⟩ := ihE es hs h
            refine ⟨?_, ?_⟩
            · rw [size_encode_array]
              have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
                cases es with
                | nil => exact Or.inl rfl
                | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
              rcases hcases with rfl | ⟨v, vs, rfl⟩
              · simp [Value.depth, elemsDepth, encodeElems] <;> omega
              · have h3 : (encodeElemsTail (v :: vs)).size
                    = 1 + (encodeElems (v :: vs)).size := by
                  rw [show encodeElemsTail (v :: vs) = 0x2C +: encodeElems (v :: vs) from rfl,
                    ByteString.size_cons] <;> omega
                have h4 : Value.depth (.array (v :: vs)) = 1 + elemsDepth (v :: vs) := rfl
                rw [h4]; omega
            · rw [size_encode_array]
              have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
                cases es with
                | nil => exact Or.inl rfl
                | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
              rcases hcases with rfl | ⟨v, vs, rfl⟩
              · simp [Value.tokenCount, encodeElems] <;> omega
              · have hvv : Encodable v := h.1
                have hvs : elemsEncodable vs := h.2
                have hszv : sizeOf v < n := by
                  have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
                  have h2 : sizeOf v < sizeOf (v :: vs) := List.sizeOf_lt_of_mem (by simp)
                  omega
                have hszs : sizeOf vs < n := by
                  have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
                  omega
                have hvvb := (ihV v hszv hvv).2
                have hvsb := (ihE vs hszs hvs).2
                have hsplit : (encodeElems (v :: vs)).size
                    = (encode v).size + (encodeElemsTail vs).size := by
                  rw [show encodeElems (v :: vs) = encode v ++ encodeElemsTail vs from rfl,
                    size_append]
                have htc : Value.tokenCount (.array (v :: vs))
                    = 2 + Value.tokenCount v + elemsCount vs := rfl
                rw [htc, hsplit]; omega
        | object ms =>
            have hs : sizeOf ms < n := by
              have h1 : sizeOf (Value.object ms) = 1 + sizeOf ms := by simp_wf
              omega
            obtain ⟨hd, ht⟩ := ihM ms hs h
            refine ⟨?_, ?_⟩
            · rw [size_encode_object]
              have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
                cases ms with
                | nil => exact Or.inl rfl
                | cons a b => exact Or.inr ⟨a, b, rfl⟩
              rcases hcases with rfl | ⟨m', ms', rfl⟩
              · simp [Value.depth, membersDepth, encodeMembers] <;> omega
              · obtain ⟨k, v⟩ := m'
                have h3 : (encodeMembersTail ((k, v) :: ms')).size
                    = 1 + (encodeMembers ((k, v) :: ms')).size := by
                  rw [show encodeMembersTail ((k, v) :: ms')
                      = 0x2C +: encodeMembers ((k, v) :: ms') from rfl, ByteString.size_cons] <;> omega
                have h4 : Value.depth (.object ((k, v) :: ms'))
                    = 1 + membersDepth ((k, v) :: ms') := rfl
                rw [h4]; omega
            · rw [size_encode_object]
              have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
                cases ms with
                | nil => exact Or.inl rfl
                | cons a b => exact Or.inr ⟨a, b, rfl⟩
              rcases hcases with rfl | ⟨m', ms', rfl⟩
              · simp [Value.tokenCount, encodeMembers] <;> omega
              · obtain ⟨k, v⟩ := m'
                have hvv : Encodable v := h.2.1
                have hms : membersEncodable ms' := h.2.2
                have hszv : sizeOf v < n := by
                  have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
                  have h2 : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := by simp_wf
                  have h3 : sizeOf v < sizeOf ((k, v) :: ms') := by
                    have h4 : sizeOf v < sizeOf (k, v) := by omega
                    exact Nat.lt_trans h4 (List.sizeOf_lt_of_mem (show (k, v) ∈ ((k, v) :: ms') from by simp))
                  omega
                have hszms : sizeOf ms' < n := by
                  have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
                  omega
                have hvvb := (ihV v hszv hvv).2
                have hmsb := (ihM ms' hszms hms).2
                have hsplit : (encodeMembers ((k, v) :: ms')).size
                    = (encodeChars k).size +
                        (((encode v).size + (encodeMembersTail ms').size) + 1 + 1) + 1 := by
                  have e : encodeMembers ((k, v) :: ms')
                      = 0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms'))))
                    := rfl
                  rw [e, ByteString.size_cons, size_append, ByteString.size_cons,
                    ByteString.size_cons, size_append]
                have htc : Value.tokenCount (.object ((k, v) :: ms'))
                    = 2 + (Value.tokenCount v + 2) + membersCount ms' := rfl
                rw [htc, hsplit]; omega
      · intro es hsz h
        have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
          cases es with
          | nil => exact Or.inl rfl
          | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
        rcases hcases with rfl | ⟨v, vs, rfl⟩
        · simp [elemsDepth, elemsCount, encodeElemsTail] <;> omega
        · have hvv : Encodable v := h.1
          have hvs : elemsEncodable vs := h.2
          have hszv : sizeOf v < n := by
            have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
            have h2 : sizeOf v < sizeOf (v :: vs) := List.sizeOf_lt_of_mem (by simp)
            omega
          have hszs : sizeOf vs < n := by
            have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
            omega
          obtain ⟨hvd, hvt⟩ := ihV v hszv hvv
          obtain ⟨hsd, hst⟩ := ihE vs hszs hvs
          have h3 : (encodeElemsTail (v :: vs)).size
              = 1 + (encode v).size + (encodeElemsTail vs).size := by
            rw [show encodeElemsTail (v :: vs) = 0x2C +: (encode v ++ encodeElemsTail vs)
              from rfl, ByteString.size_cons, size_append] <;> omega
          refine ⟨?_, ?_⟩
          · have h4 : elemsDepth (v :: vs) = max (Value.depth v) (elemsDepth vs) := rfl
            rw [h4, h3]; omega
          · have h4 : elemsCount (v :: vs) = Value.tokenCount v + 1 + elemsCount vs := rfl
            rw [h4, h3]; omega
      · intro ms hsz h
        have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
          cases ms with
          | nil => exact Or.inl rfl
          | cons a b => exact Or.inr ⟨a, b, rfl⟩
        rcases hcases with rfl | ⟨m', ms', rfl⟩
        · simp [membersDepth, membersCount, encodeMembersTail] <;> omega
        · obtain ⟨k, v⟩ := m'
          have hvv : Encodable v := h.2.1
          have hms : membersEncodable ms' := h.2.2
          have hszv : sizeOf v < n := by
            have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
            have h2 : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := by simp_wf
            have h3 : sizeOf v < sizeOf ((k, v) :: ms') := by
              have h4 : sizeOf v < sizeOf (k, v) := by omega
              exact Nat.lt_trans h4 (List.sizeOf_lt_of_mem (show (k, v) ∈ ((k, v) :: ms') from by simp))
            omega
          have hszms : sizeOf ms' < n := by
            have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
            omega
          obtain ⟨hvd, hvt⟩ := ihV v hszv hvv
          obtain ⟨hmd, hmt⟩ := ihM ms' hszms hms
          have h3 : (encodeMembersTail ((k, v) :: ms')).size
              = 1 + (encodeMembers ((k, v) :: ms')).size := by
            rw [show encodeMembersTail ((k, v) :: ms')
              = 0x2C +: encodeMembers ((k, v) :: ms') from rfl, ByteString.size_cons]
            omega
          have hsplit : (encodeMembers ((k, v) :: ms')).size
              = (encodeChars k).size +
                  (((encode v).size + (encodeMembersTail ms').size) + 1 + 1) + 1 := by
            have e : encodeMembers ((k, v) :: ms')
                = 0x22 +: (encodeChars k ++ (0x22 +: (0x3A +: (encode v ++ encodeMembersTail ms')))) := rfl
            rw [e, ByteString.size_cons, size_append, ByteString.size_cons,
              ByteString.size_cons, size_append]
          refine ⟨?_, ?_⟩
          · have h4 : membersDepth ((k, v) :: ms') = max (Value.depth v) (membersDepth ms') := rfl
            rw [h4, h3, hsplit]; omega
          · have h4 : membersCount ((k, v) :: ms') = Value.tokenCount v + 3 + membersCount ms' := rfl
            rw [h4, h3, hsplit]; omega

/-- The nesting depth of an encodable value fits the encoded length. -/
theorem encode_depth_le_length (v : Value) (h : Encodable v) : v.depth ≤ (encode v).length :=
  (bound_aux (sizeOf v + 1)).1 v (by omega) h |>.1

/-- The token count fits the encoded length. -/
theorem encode_tokenCount_le_length (v : Value) (h : Encodable v) :
    v.tokenCount ≤ (encode v).length :=
  (bound_aux (sizeOf v + 1)).1 v (by omega) h |>.2

/-! ### The four laws -/

/-- The canonical document is valid for its value. -/
theorem encode_valid (v : Value) (h : CanonicalValue v) :
    ValidDocument (encode v) v :=
  (valid_iff_strict (encode v) v).mpr (strictText_encode v h)

/-- Decoding an encoded canonical value returns it. -/
theorem decode_encode (v : Value) (h : CanonicalValue v) :
    decode (encode v) = some v := by
  obtain ⟨t, hok, -, hdec⟩ :=
    parseRef_complete
      ({ maxInput := (encode v).length, maxDepth := (encode v).length,
         maxTokens := (encode v).length } : Limits)
      (encode v) v (encode_valid v h) (Nat.le_refl _) (encode_depth_le_length v h)
      (encode_tokenCount_le_length v h)
  simp only [decode, hok]
  exact hdec

/-- Canonicalization fixes an encoded value. -/
theorem canonical_encode (v : Value) (h : CanonicalValue v) :
    canonical (encode v) = encode v := by
  unfold canonical
  rw [decode_encode v h]

/-- Canonicalization is idempotent on canonical bytes. -/
theorem canonical_idem (bs : Bytes) (h : CanonicalBytes bs) :
    canonical (canonical bs) = canonical bs := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [canonical_encode v hv, canonical_encode v hv]

/-! ### Witnesses

Each law is exercised on a closed instance, so a regression in the statements
shows as a failure of the witness rather than only of the derived forms. -/

/-- A nested array's canonical document is valid. -/
theorem witness_encode_valid :
    ValidDocument (encode (.array [.null, .bool true, .array [.object []]]))
      (.array [.null, .bool true, .array [.object []]]) :=
  encode_valid _ witness_nested

/-- A nested array decodes back from its canonical document. -/
theorem witness_decode_encode :
    decode (encode (.array [.null, .bool true, .array [.object []]])) =
      some (.array [.null, .bool true, .array [.object []]]) :=
  decode_encode _ witness_nested

/-- Canonicalization fixes a nested array's canonical document. -/
theorem witness_canonical_encode :
    canonical (encode (.array [.null, .bool true, .array [.object []]])) =
      encode (.array [.null, .bool true, .array [.object []]]) :=
  canonical_encode _ witness_nested

/-- A number lexeme is canonical bytes. -/
theorem witness_canonicalBytes :
    CanonicalBytes (encode (.number (literal [0x2D, 0x31]))) :=
  ⟨.number (literal [0x2D, 0x31]),
    (show RfcNumber (literal [0x2D, 0x31]) from
      RfcNumber.neg (NumBody.plain (IntPart.lead (b := 0x31) (bs := empty) (by decide)
        (by decide) Digits0.nil))),
    rfl⟩

/-- Canonicalization is idempotent on a number's canonical bytes. -/
theorem witness_canonical_idem :
    canonical (canonical (encode (.number (literal [0x2D, 0x31])))) =
      canonical (encode (.number (literal [0x2D, 0x31]))) :=
  canonical_idem _ witness_canonicalBytes

end Zjson.JsonCodec

#print axioms Zjson.JsonCodec.encode_valid
#print axioms Zjson.JsonCodec.decode_encode
#print axioms Zjson.JsonCodec.canonical_encode
#print axioms Zjson.JsonCodec.canonical_idem
#print axioms Zjson.JsonCodec.witness_encode_valid
#print axioms Zjson.JsonCodec.witness_decode_encode
#print axioms Zjson.JsonCodec.witness_canonical_encode
#print axioms Zjson.JsonCodec.witness_canonicalBytes
#print axioms Zjson.JsonCodec.witness_canonical_idem
