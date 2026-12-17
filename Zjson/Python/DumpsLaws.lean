/-
# Laws over the pure encoder model

The obligations over the tree language.  S1 and S2 are proved: a successful compact
walk writes the shipped encoding of the tree's denotation
(`encodePyValue_eq_encodeShipped`), and that encoding decodes back to the denotation.
The unconditional existential round trip is false — the 1025-deep chain is
`RoundTrips` and is refused at the fixed budget — so S2 is stated for successful walks,
with `s2_depth_counterexample` and `dumps_roundtrip_false` as the refutation.

S8 is proved unconditionally as `S8.float_value_roundtrip`.  Its value-text law is
also available in the conditional form `S8.float_value_roundtrip_of_glue`, over the
interface hypothesis `S8.FloatModelGlue`, which is realized here by the concrete term
`S8.float_model_glue` from `Zjson.Python.FloatGlue`.  The interface is not an axiom.

The models they speak about are in `Zjson.Python.Dumps`.

B1–B4 are the escape-policy bridge (D11): the shipped writer escapes *bytes*, so
E2's `escapeChar` and the model's `escapeCharShipped` agree exactly on code points
`≤ 0x7E`, and the model's byte-level string body is the code-point-level shipped
body.  S1–S8 are the validity, round-trip, refusal and float-renderer obligations
over the tree language; S1 and S2 are stated with `RoundTrips`, not `DumpsOk`,
because the encoder emits noncharacters raw while the reference parser refuses
them.
-/
import Zjson.Python.Dumps
import Zjson.Python.FloatGlue
import Zjson.JsonCodec.Laws

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Zjson.Python.DumpsLaws

open LeanLLVM.JSON
open ByteString
open Zjson.Python
open Zjson.Python.Dumps
open Zjson.JsonCodec

theorem lt_data_append (a b : Bytes) : (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append
theorem literal_append (l1 l2 : List UInt8) :
    literal (l1 ++ l2) = literal l1 ++ literal l2 := by
  apply ByteString.eq_of_data_toList_eq
  simp only [ByteString.data_toList_literal, ByteArray.toList_data_append]
theorem escapeBytes_append (a b : Bytes) :
    escapeBytes (a ++ b) = escapeBytes a ++ escapeBytes b := by
  unfold escapeBytes
  rw [lt_data_append, List.flatMap_append, literal_append]
theorem escapeBytes_empty : escapeBytes (empty : Bytes) = empty := by
  unfold escapeBytes
  rw [ByteString.data_toList_empty]
  rfl



/-! ### The escape bridge -/

/-! #### Byte plumbing -/

theorem bp_lt_data_append (a b : Bytes) : (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

theorem bp_literal_append (l1 l2 : List UInt8) :
    literal (l1 ++ l2) = literal l1 ++ literal l2 := by
  apply ByteString.eq_of_data_toList_eq
  simp only [ByteString.data_toList_literal, ByteArray.toList_data_append]

theorem bp_escapeBytes_append (a b : Bytes) :
    escapeBytes (a ++ b) = escapeBytes a ++ escapeBytes b := by
  unfold escapeBytes
  rw [bp_lt_data_append, List.flatMap_append, bp_literal_append]

theorem bp_escapeBytes_literal (l : List UInt8) :
    escapeBytes (literal l) = literal (l.flatMap (fun b => (escapeByte b).data.toList)) := by
  unfold escapeBytes
  rw [ByteString.data_toList_literal]

theorem bp_escapeBytes_empty : escapeBytes (empty : Bytes) = empty := by
  unfold escapeBytes
  rw [ByteString.data_toList_empty]
  rfl

theorem bp_escapeBytes_single (b : UInt8) : escapeBytes (literal [b]) = escapeByte b := by
  rw [bp_escapeBytes_literal]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ByteString.literal_data_toList _

theorem bp_escapeByte_ofNat_eq (c : Nat) (hc : c ≤ 0x7E) :
    escapeByte (UInt8.ofNat c) = JsonCodec.escapeChar c := by
  have hto : (UInt8.ofNat c).toNat = c := UInt8.toNat_ofNat_of_lt' (by omega : c < 256)
  have hne (n : Nat) (hn : ¬ c = n) (hn256 : n < 256) :
      ¬ (UInt8.ofNat c = (OfNat.ofNat n : UInt8)) := by
    intro hEq
    have h1 := congrArg UInt8.toNat hEq
    rw [hto, UInt8.toNat_ofNat_of_lt (show n < UInt8.size from by omega)] at h1
    exact hn h1
  have hlt' : (UInt8.ofNat c < (0x20 : UInt8)) ↔ c < 0x20 := by
    rw [UInt8.lt_iff_toNat_lt, hto]
    have h32 : (0x20 : UInt8).toNat = 0x20 := by decide
    rw [h32]
  by_cases h22 : c = 0x22
  · subst h22; decide
  by_cases h5c : c = 0x5C
  · subst h5c; decide
  by_cases h08 : c = 0x08
  · subst h08; decide
  by_cases h09 : c = 0x09
  · subst h09; decide
  by_cases h0a : c = 0x0A
  · subst h0a; decide
  by_cases h0c : c = 0x0C
  · subst h0c; decide
  by_cases h0d : c = 0x0D
  · subst h0d; decide
  unfold escapeByte JsonCodec.escapeChar
  rw [if_neg (hne 0x22 h22 (by omega)), if_neg (hne 0x5C h5c (by omega)),
    if_neg (hne 0x08 h08 (by omega)), if_neg (hne 0x09 h09 (by omega)),
    if_neg (hne 0x0A h0a (by omega)), if_neg (hne 0x0C h0c (by omega)),
    if_neg (hne 0x0D h0d (by omega)),
    if_neg h22, if_neg h5c, if_neg h08, if_neg h0c, if_neg h0a, if_neg h0d,
    if_neg h09]

  by_cases h20 : c < 0x20
  · rw [if_pos (hlt'.mpr h20)]
    have hnr : ¬ ((0x20 : Nat) ≤ c ∧ c ≤ 0x7E) := by omega
    rw [if_neg hnr, if_pos (by omega : c ≤ 0xFFFF), hto]
  · rw [if_neg (fun h => h20 (hlt'.mp h))]
    have hge : (0x20 : Nat) ≤ c ∧ c ≤ 0x7E := by omega
    rw [if_pos hge]


/-! #### B1: bytes at or above `0x7F` are copied raw -/

theorem bp_escapeByte_of_ge_7f (b : UInt8) (hb : 0x7F ≤ b.toNat) :
    escapeByte b = literal [b] := by
  have h22 : b ≠ 0x22 := by
    intro h; rw [h] at hb
    have h34 : (0x22 : UInt8).toNat = 34 := by decide
    rw [h34] at hb; omega
  have h5c : b ≠ 0x5C := by
    intro h; rw [h] at hb
    have h92 : (0x5C : UInt8).toNat = 92 := by decide
    rw [h92] at hb; omega
  have h08 : b ≠ 0x08 := by
    intro h; rw [h] at hb
    have h8 : (0x08 : UInt8).toNat = 8 := by decide
    rw [h8] at hb; omega
  have h09 : b ≠ 0x09 := by
    intro h; rw [h] at hb
    have h9 : (0x09 : UInt8).toNat = 9 := by decide
    rw [h9] at hb; omega
  have h0a : b ≠ 0x0A := by
    intro h; rw [h] at hb
    have h10 : (0x0A : UInt8).toNat = 10 := by decide
    rw [h10] at hb; omega
  have h0c : b ≠ 0x0C := by
    intro h; rw [h] at hb
    have h12 : (0x0C : UInt8).toNat = 12 := by decide
    rw [h12] at hb; omega
  have h0d : b ≠ 0x0D := by
    intro h; rw [h] at hb
    have h13 : (0x0D : UInt8).toNat = 13 := by decide
    rw [h13] at hb; omega
  have hlt : ¬ b < 0x20 := by
    rw [UInt8.lt_iff_toNat_lt]
    have h32 : (0x20 : UInt8).toNat = 32 := by decide
    rw [h32]; omega
  unfold escapeByte
  rw [if_neg h22, if_neg h5c, if_neg h08, if_neg h09, if_neg h0a, if_neg h0c,
    if_neg h0d, if_neg hlt]

theorem bp_flatMap_escape_id_of_ge (l : List UInt8) (h : ∀ b ∈ l, 0x7F ≤ b.toNat) :
    l.flatMap (fun b => (escapeByte b).data.toList) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.flatMap_cons]
      rw [bp_escapeByte_of_ge_7f b (h b (by simp))]
      simp only [ByteString.data_toList_literal, List.singleton_append]
      rw [ih (fun b' hb' => h b' (by simp [hb']))]

theorem bp_escapeBytes_literal_all_ge_7f (l : List UInt8) (h : ∀ b ∈ l, 0x7F ≤ b.toNat) :
    escapeBytes (literal l) = literal l := by
  rw [bp_escapeBytes_literal, bp_flatMap_escape_id_of_ge l h]

/-! #### B1: lengths of the two programs above `0x7E` -/

theorem bp_utf8Char_len_1 {c : Nat} (h : c < 0x80) : (utf8Char c).data.toList.length = 1 := by
  unfold utf8Char
  rw [if_pos h]
  rfl

theorem bp_utf8Char_len_2 {c : Nat} (h1 : ¬ c < 0x80) (h2 : c < 0x800) :
    (utf8Char c).data.toList.length = 2 := by
  unfold utf8Char
  rw [if_neg h1, if_pos h2]
  rfl

theorem bp_utf8Char_len_3 {c : Nat} (h1 : ¬ c < 0x80) (h2 : ¬ c < 0x800) (h3 : c < 0x10000) :
    (utf8Char c).data.toList.length = 3 := by
  unfold utf8Char
  rw [if_neg h1, if_neg h2, if_pos h3]
  rfl

theorem bp_utf8Char_len_4 {c : Nat} (h1 : ¬ c < 0x80) (h2 : ¬ c < 0x800)
    (h3 : ¬ c < 0x10000) (h4 : c < 0x110000) :
    (utf8Char c).data.toList.length = 4 := by
  unfold utf8Char
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  rfl

theorem bp_utf8Char_len_repl {c : Nat} (h1 : ¬ c < 0x80) (h2 : ¬ c < 0x800)
    (h3 : ¬ c < 0x10000) (h4 : ¬ c < 0x110000) :
    (utf8Char c).data.toList.length = 3 := by
  unfold utf8Char
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rfl

theorem bp_escapeChar_len_le {c : Nat} (hc : 0x7E < c) (h : c ≤ 0xFFFF) :
    (JsonCodec.escapeChar c).data.toList.length = 6 := by
  have h22 : ¬ c = 0x22 := by omega
  have h5c : ¬ c = 0x5C := by omega
  have h08 : ¬ c = 0x08 := by omega
  have h0c : ¬ c = 0x0C := by omega
  have h0a : ¬ c = 0x0A := by omega
  have h0d : ¬ c = 0x0D := by omega
  have h09 : ¬ c = 0x09 := by omega
  have hr : ¬ (0x20 ≤ c ∧ c ≤ 0x7E) := by omega
  unfold JsonCodec.escapeChar
  rw [if_neg h22, if_neg h5c, if_neg h08, if_neg h0c, if_neg h0a, if_neg h0d,
    if_neg h09, if_neg hr, if_pos h]
  rfl

theorem bp_escapeChar_len_gt {c : Nat} (hc : 0x7E < c) (h : ¬ c ≤ 0xFFFF) :
    (JsonCodec.escapeChar c).data.toList.length = 12 := by
  have h22 : ¬ c = 0x22 := by omega
  have h5c : ¬ c = 0x5C := by omega
  have h08 : ¬ c = 0x08 := by omega
  have h0c : ¬ c = 0x0C := by omega
  have h0a : ¬ c = 0x0A := by omega
  have h0d : ¬ c = 0x0D := by omega
  have h09 : ¬ c = 0x09 := by omega
  have hr : ¬ (0x20 ≤ c ∧ c ≤ 0x7E) := by omega
  unfold JsonCodec.escapeChar
  rw [if_neg h22, if_neg h5c, if_neg h08, if_neg h0c, if_neg h0a, if_neg h0d,
    if_neg h09, if_neg hr, if_neg h]
  rw [bp_lt_data_append, List.length_append]
  rfl

/-! #### B1: the shipped escape is the UTF-8 bytes above `0x7E` -/

theorem bp_escapeCharShipped_eq_utf8Char_of_gt (c : Nat) (hc : 0x7E < c) :
    escapeCharShipped c = utf8Char c := by
  unfold escapeCharShipped
  by_cases h1 : c < 0x80
  · have hc7 : c = 0x7F := by omega
    subst hc7
    have hutf : utf8Char 0x7F = literal [0x7F] := by
      unfold utf8Char
      rw [if_pos (by decide : (0x7F : Nat) < 0x80)]
      rfl
    rw [hutf]
    exact bp_escapeBytes_literal_all_ge_7f [0x7F] (by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      decide)
  · by_cases h2 : c < 0x800
    · have hd : c / 0x40 < 0x20 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40)).mpr (by omega)
      have hm : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
      have hb0 : 0x7F ≤ (UInt8.ofNat (0xC0 + c / 0x40)).toNat := by
        rw [UInt8.toNat_ofNat_of_lt' (by omega : 0xC0 + c / 0x40 < 256)]; omega
      have hb1 : 0x7F ≤ (UInt8.ofNat (0x80 + c % 0x40)).toNat := by
        rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)]; omega

      have hutf : utf8Char c =
          literal [UInt8.ofNat (0xC0 + c / 0x40), UInt8.ofNat (0x80 + c % 0x40)] := by
        unfold utf8Char
        rw [if_neg h1, if_pos h2]
      rw [hutf]
      exact bp_escapeBytes_literal_all_ge_7f _ (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hb0
        · exact hb1)
    · by_cases h3 : c < 0x10000
      · have hd0 : c / 0x1000 < 0x10 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x1000)).mpr (by omega)
        have hm1 : (c / 0x40) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
        have hm2 : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
        have hb0 : 0x7F ≤ (UInt8.ofNat (0xE0 + c / 0x1000)).toNat := by
          rw [UInt8.toNat_ofNat_of_lt' (by omega : 0xE0 + c / 0x1000 < 256)]; omega
        have hb1 : 0x7F ≤ (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat := by
          rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x40) % 0x40 < 256)]; omega
        have hb2 : 0x7F ≤ (UInt8.ofNat (0x80 + c % 0x40)).toNat := by
          rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)]; omega

        have hutf : utf8Char c =
            literal [UInt8.ofNat (0xE0 + c / 0x1000),
              UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
              UInt8.ofNat (0x80 + c % 0x40)] := by
          unfold utf8Char
          rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hutf]
        exact bp_escapeBytes_literal_all_ge_7f _ (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hb0
          · exact hb1
          · exact hb2)
      · by_cases h4 : c < 0x110000
        · have hd0 : c / 0x40000 < 5 :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40000)).mpr (by omega)
          have hm1 : (c / 0x1000) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
          have hm2 : (c / 0x40) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
          have hm3 : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
          have hb0 : 0x7F ≤ (UInt8.ofNat (0xF0 + c / 0x40000)).toNat := by
            rw [UInt8.toNat_ofNat_of_lt' (by omega : 0xF0 + c / 0x40000 < 256)]; omega
          have hb1 : 0x7F ≤ (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat := by
            rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x1000) % 0x40 < 256)]; omega
          have hb2 : 0x7F ≤ (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat := by
            rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x40) % 0x40 < 256)]; omega
          have hb3 : 0x7F ≤ (UInt8.ofNat (0x80 + c % 0x40)).toNat := by
            rw [UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)]; omega

          have hutf : utf8Char c =
              literal [UInt8.ofNat (0xF0 + c / 0x40000),
                UInt8.ofNat (0x80 + (c / 0x1000) % 0x40),
                UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
                UInt8.ofNat (0x80 + c % 0x40)] := by
            unfold utf8Char
            rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          rw [hutf]
          exact bp_escapeBytes_literal_all_ge_7f _ (by
            intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact hb0
            · exact hb1
            · exact hb2
            · exact hb3)
        · have hutf : utf8Char c = literal [0xEF, 0xBF, 0xBD] := by
            unfold utf8Char
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          rw [hutf]
          exact bp_escapeBytes_literal_all_ge_7f _ (by
            intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl
            · decide
            · decide
            · decide)


/-- B1: the two escape policies agree exactly on code points at or below
`0x7E`.  `0x7F` and every scalar above it differ. -/
theorem escapeChar_eq_shipped_iff (c : Nat) :
    JsonCodec.escapeChar c = escapeCharShipped c ↔ c ≤ 0x7E := by
  constructor
  · intro heq
    by_cases hle : c ≤ 0x7E
    · exact hle
    · exfalso
      have hc : 0x7E < c := by omega
      have hsh : escapeCharShipped c = utf8Char c :=
        bp_escapeCharShipped_eq_utf8Char_of_gt c hc
      have hlen : (JsonCodec.escapeChar c).data.toList.length =
          (utf8Char c).data.toList.length :=
        congrArg (fun bs : Bytes => bs.data.toList.length) (heq.trans hsh)
      by_cases h1 : c < 0x80
      · have he := bp_escapeChar_len_le hc (by omega)
        have hu := bp_utf8Char_len_1 h1
        omega
      · by_cases h2 : c < 0x800
        · have he := bp_escapeChar_len_le hc (by omega)
          have hu := bp_utf8Char_len_2 h1 h2
          omega
        · by_cases h3 : c < 0x10000
          · have he := bp_escapeChar_len_le hc (by omega)
            have hu := bp_utf8Char_len_3 h1 h2 h3
            omega
          · by_cases h4 : c < 0x110000
            · have he := bp_escapeChar_len_gt hc (by omega)
              have hu := bp_utf8Char_len_4 h1 h2 h3 h4
              omega
            · have he := bp_escapeChar_len_gt hc (by omega)
              have hu := bp_utf8Char_len_repl h1 h2 h3 h4
              omega
  · intro hc
    have hlt : c < 0x80 := by omega
    have hutf : utf8Char c = literal [UInt8.ofNat c] := by
      unfold utf8Char
      rw [if_pos hlt]
    rw [escapeCharShipped, hutf, bp_escapeBytes_single, bp_escapeByte_ofNat_eq c hc]


mutual
  /-- Every string and member-name code point is `≤ 0x7E`. -/
  def AsciiStrings : Value → Prop
    | .null => True
    | .bool _ => True
    | .string cs => ∀ c ∈ cs, c ≤ 0x7E
    | .number _ => True
    | .array es => asciiElems es
    | .object ms => asciiMembers ms
  termination_by v => sizeOf v
  decreasing_by
    all_goals simp_wf
    all_goals simp +arith

  /-- The array half of `AsciiStrings`. -/
  def asciiElems : List Value → Prop
    | [] => True
    | v :: vs => AsciiStrings v ∧ asciiElems vs
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals simp +arith

  /-- The object half of `AsciiStrings`; member names included. -/
  def asciiMembers : List (List Nat × Value) → Prop
    | [] => True
    | (k, v) :: ms => (∀ c ∈ k, c ≤ 0x7E) ∧ AsciiStrings v ∧ asciiMembers ms
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals simp +arith
end

theorem encodeCharsShipped_eq_encodeChars (cs : List Nat) (h : ∀ c ∈ cs, c ≤ 0x7E) :
    encodeCharsShipped cs = JsonCodec.encodeChars cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : c ≤ 0x7E := h c (by simp)
      have hcs : ∀ c' ∈ cs, c' ≤ 0x7E := fun c' hc' => h c' (by simp [hc'])
      rw [encodeCharsShipped, JsonCodec.encodeChars,
        ← (escapeChar_eq_shipped_iff c).mpr hc, ih hcs]

/-- The five agreement claims at a common size bound. -/
theorem encode_shipped_all (n : Nat) :
    (∀ v : Value, sizeOf v ≤ n → AsciiStrings v →
        encodeShipped v = JsonCodec.encode v) ∧
    (∀ es : List Value, sizeOf es ≤ n → asciiElems es →
        encodeShippedElems es = JsonCodec.encodeElems es) ∧
    (∀ es : List Value, sizeOf es ≤ n → asciiElems es →
        encodeShippedElemsTail es = JsonCodec.encodeElemsTail es) ∧
    (∀ ms : List (List Nat × Value), sizeOf ms ≤ n → asciiMembers ms →
        encodeShippedMembers ms = JsonCodec.encodeMembers ms) ∧
    (∀ ms : List (List Nat × Value), sizeOf ms ≤ n → asciiMembers ms →
        encodeShippedMembersTail ms = JsonCodec.encodeMembersTail ms) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hsz h
      cases v with
      | null => rfl
      | bool b => cases b <;> rfl
      | number lex => rfl
      | string cs =>
          have hcs : ∀ c ∈ cs, c ≤ 0x7E := by simpa only [AsciiStrings] using h
          simp only [encodeShipped, JsonCodec.encode]
          rw [encodeCharsShipped_eq_encodeChars cs hcs]
      | array es =>
          have hes : asciiElems es := by simpa only [AsciiStrings] using h
          have hlt : sizeOf es < n := by
            have h1 : sizeOf es < sizeOf (Value.array es) := by simp_wf
            omega
          obtain ⟨_, ie, _, _, _⟩ := ih (sizeOf es) hlt
          simp only [encodeShipped, JsonCodec.encode]
          rw [ie es (Nat.le_refl _) hes]
      | object ms =>
          have hms : asciiMembers ms := by simpa only [AsciiStrings] using h
          have hlt : sizeOf ms < n := by
            have h1 : sizeOf ms < sizeOf (Value.object ms) := by simp_wf
            omega
          obtain ⟨_, _, _, im, _⟩ := ih (sizeOf ms) hlt
          simp only [encodeShipped, JsonCodec.encode]
          rw [im ms (Nat.le_refl _) hms]
    · intro es hsz h
      cases es with
      | nil => rfl
      | cons v vs =>
          have h' : AsciiStrings v ∧ asciiElems vs := by simpa only [asciiElems] using h
          obtain ⟨hv, hvs⟩ := h'
          have hltv : sizeOf v < n := by
            have h1 : sizeOf v < sizeOf (v :: vs) := by simp_wf; simp +arith
            omega
          have hltvs : sizeOf vs < n := by
            have h1 : sizeOf vs < sizeOf (v :: vs) := by simp_wf; simp +arith
            omega
          obtain ⟨iv, _, _, _, _⟩ := ih (sizeOf v) hltv
          obtain ⟨_, _, it, _, _⟩ := ih (sizeOf vs) hltvs
          simp only [encodeShippedElems, JsonCodec.encodeElems]
          rw [iv v (Nat.le_refl _) hv, it vs (Nat.le_refl _) hvs]
    · intro es hsz h
      cases es with
      | nil => rfl
      | cons v vs =>
          have h' : AsciiStrings v ∧ asciiElems vs := by simpa only [asciiElems] using h
          obtain ⟨hv, hvs⟩ := h'
          have hltv : sizeOf v < n := by
            have h1 : sizeOf v < sizeOf (v :: vs) := by simp_wf; simp +arith
            omega
          have hltvs : sizeOf vs < n := by
            have h1 : sizeOf vs < sizeOf (v :: vs) := by simp_wf; simp +arith
            omega
          obtain ⟨iv, _, _, _, _⟩ := ih (sizeOf v) hltv
          obtain ⟨_, _, it, _, _⟩ := ih (sizeOf vs) hltvs
          simp only [encodeShippedElemsTail, JsonCodec.encodeElemsTail]
          rw [iv v (Nat.le_refl _) hv, it vs (Nat.le_refl _) hvs]
    · intro ms hsz h
      cases ms with
      | nil => rfl
      | cons p ms =>
          obtain ⟨k, v⟩ := p
          have h' : (∀ c ∈ k, c ≤ 0x7E) ∧ AsciiStrings v ∧ asciiMembers ms := by
            simpa only [asciiMembers] using h
          obtain ⟨hk, hv, hms⟩ := h'
          have hltv : sizeOf v < n := by
            have h1 : sizeOf v < sizeOf ((k, v) :: ms) := by simp_wf; simp +arith
            omega
          have hltms : sizeOf ms < n := by
            have h1 : sizeOf ms < sizeOf ((k, v) :: ms) := by simp_wf; simp +arith
            omega
          obtain ⟨iv, _, _, _, _⟩ := ih (sizeOf v) hltv
          obtain ⟨_, _, _, _, imt⟩ := ih (sizeOf ms) hltms
          simp only [encodeShippedMembers, JsonCodec.encodeMembers]
          rw [encodeCharsShipped_eq_encodeChars k hk, iv v (Nat.le_refl _) hv,
            imt ms (Nat.le_refl _) hms]
    · intro ms hsz h
      cases ms with
      | nil => rfl
      | cons p ms =>
          obtain ⟨k, v⟩ := p
          have h' : (∀ c ∈ k, c ≤ 0x7E) ∧ AsciiStrings v ∧ asciiMembers ms := by
            simpa only [asciiMembers] using h
          obtain ⟨hk, hv, hms⟩ := h'
          have hltv : sizeOf v < n := by
            have h1 : sizeOf v < sizeOf ((k, v) :: ms) := by simp_wf; simp +arith
            omega
          have hltms : sizeOf ms < n := by
            have h1 : sizeOf ms < sizeOf ((k, v) :: ms) := by simp_wf; simp +arith
            omega
          obtain ⟨iv, _, _, _, _⟩ := ih (sizeOf v) hltv
          obtain ⟨_, _, _, _, imt⟩ := ih (sizeOf ms) hltms
          simp only [encodeShippedMembersTail, JsonCodec.encodeMembersTail]
          rw [encodeCharsShipped_eq_encodeChars k hk, iv v (Nat.le_refl _) hv,
            imt ms (Nat.le_refl _) hms]


/-- B2: the shipped-policy serializer and E2's serializer agree on ASCII-only
values. -/
theorem encodeShipped_eq_encode (v : Value) (h : AsciiStrings v) :
    encodeShipped v = JsonCodec.encode v :=
  (encode_shipped_all (sizeOf v)).1 v (Nat.le_refl _) h


theorem bp_mod_1000 (c : Nat) :
    c % 0x1000 = ((c / 0x40) % 0x40) * 0x40 + c % 0x40 := by
  have h1 : (c % 0x1000) / 0x40 = (c / 0x40) % 0x40 :=
    Nat.mod_mul_right_div_self c 0x40 0x40
  have h2 : (c % 0x1000) % 0x40 = c % 0x40 :=
    Nat.mod_mod_of_dvd c (by decide : 0x40 ∣ 0x1000)
  have h := Nat.div_add_mod' (c % 0x1000) 0x40
  rw [h1, h2] at h
  exact h.symm

theorem bp_mod_40000 (c : Nat) :
    c % 0x40000 = ((c / 0x1000) % 0x40) * 0x1000
      + (((c / 0x40) % 0x40) * 0x40 + c % 0x40) := by
  have h1 : (c % 0x40000) / 0x1000 = (c / 0x1000) % 0x40 :=
    Nat.mod_mul_right_div_self c 0x1000 0x40
  have h2 : (c % 0x40000) % 0x1000 = c % 0x1000 :=
    Nat.mod_mod_of_dvd c (by decide : 0x1000 ∣ 0x40000)
  have h := Nat.div_add_mod' (c % 0x40000) 0x1000
  rw [h1, h2] at h
  rw [← h, bp_mod_1000 c]

theorem bp_toNat_le_lit (n : Nat) (hn : n < 256) (k : Nat) (hk : k < 256) :
    (UInt8.ofNat n ≤ (OfNat.ofNat k : UInt8)) ↔ n ≤ k := by
  rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat_of_lt' (show n < UInt8.size from by omega),
    UInt8.toNat_ofNat_of_lt (show k < UInt8.size from by omega)]

theorem bp_lit_le_toNat (n : Nat) (hn : n < 256) (k : Nat) (hk : k < 256) :
    ((OfNat.ofNat n : UInt8) ≤ UInt8.ofNat k) ↔ n ≤ k := by
  rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat_of_lt (show n < UInt8.size from by omega),
    UInt8.toNat_ofNat_of_lt' (show k < UInt8.size from by omega)]


/-- B3: the model's raw bytes are the vendor's UTF-8 relation. -/
theorem utf8Char_spec (c : Nat) (hc : IsScalar c) :
    Utf8Char (utf8Char c) c empty := by
  unfold utf8Char
  have hempty : (literal [] : Bytes) = empty := rfl
  by_cases h1 : c < 0x80
  · rw [if_pos h1]
    have hto : (UInt8.ofNat c).toNat = c :=
      UInt8.toNat_ofNat_of_lt' (by omega : c < 256)
    have hlt : (UInt8.ofNat c) < (0x80 : UInt8) := by
      rw [UInt8.lt_iff_toNat_lt, hto, show (0x80 : UInt8).toNat = 0x80 from by decide]
      omega
    simpa only [ByteString.literal_cons, hempty, hto] using
      Utf8Char.one (b := UInt8.ofNat c) (rest := empty) hlt
  · rw [if_neg h1]
    by_cases h2 : c < 0x800
    · rw [if_pos h2]
      have hd2 : 2 ≤ c / 0x40 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 0x40)).mpr (by omega)
      have hd : c / 0x40 < 0x20 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40)).mpr (by omega)
      have hm : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
      have hto0 : (UInt8.ofNat (0xC0 + c / 0x40)).toNat = 0xC0 + c / 0x40 :=
        UInt8.toNat_ofNat_of_lt' (by omega : 0xC0 + c / 0x40 < 256)
      have hto1 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
        UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)
      have h0lo : (0xC2 : UInt8) ≤ UInt8.ofNat (0xC0 + c / 0x40) := by
        rw [bp_lit_le_toNat 0xC2 (by decide) (0xC0 + c / 0x40) (by omega)]
        omega
      have h0hi : UInt8.ofNat (0xC0 + c / 0x40) ≤ (0xDF : UInt8) := by
        rw [bp_toNat_le_lit (0xC0 + c / 0x40) (by omega) 0xDF (by decide)]
        omega
      have h1lo : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c % 0x40) := by
        rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + c % 0x40) (by omega)]
        omega
      have h1hi : UInt8.ofNat (0x80 + c % 0x40) ≤ (0xBF : UInt8) := by
        rw [bp_toNat_le_lit (0x80 + c % 0x40) (by omega) 0xBF (by decide)]
        omega
      have hcp : ((UInt8.ofNat (0xC0 + c / 0x40)).toNat - 0xC0) * 0x40
          + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
        rw [hto0, hto1]
        have hd' := Nat.div_add_mod' c 0x40
        omega
      simpa only [ByteString.literal_cons, hempty, hcp] using
        Utf8Char.two (b0 := UInt8.ofNat (0xC0 + c / 0x40))
          (b1 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
          h0lo h0hi h1lo h1hi
    · rw [if_neg h2]
      by_cases h3 : c < 0x10000
      · rw [if_pos h3]
        have hd0 : c / 0x1000 < 0x10 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x1000)).mpr (by omega)
        have hm1 : (c / 0x40) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
        have hm2 : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
        have hto0 : (UInt8.ofNat (0xE0 + c / 0x1000)).toNat = 0xE0 + c / 0x1000 :=
          UInt8.toNat_ofNat_of_lt' (by omega : 0xE0 + c / 0x1000 < 256)
        have hto1 : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat =
            0x80 + (c / 0x40) % 0x40 :=
          UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x40) % 0x40 < 256)
        have hto2 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
          UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)
        have hdiv := Nat.div_add_mod' c 0x1000
        have hmod := bp_mod_1000 c
        have h2b1 : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x40) % 0x40) := by
          rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + (c / 0x40) % 0x40) (by omega)]
          omega
        have h2b1' : UInt8.ofNat (0x80 + (c / 0x40) % 0x40) ≤ (0xBF : UInt8) := by
          rw [bp_toNat_le_lit (0x80 + (c / 0x40) % 0x40) (by omega) 0xBF (by decide)]
          omega
        have h2b2 : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c % 0x40) := by
          rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + c % 0x40) (by omega)]
          omega
        have h2b2' : UInt8.ofNat (0x80 + c % 0x40) ≤ (0xBF : UInt8) := by
          rw [bp_toNat_le_lit (0x80 + c % 0x40) (by omega) 0xBF (by decide)]
          omega
        by_cases hA : c < 0x1000
        · have hA0 : c / 0x1000 = 0 := Nat.div_eq_of_lt hA
          have hb0 : UInt8.ofNat (0xE0 + c / 0x1000) = (0xE0 : UInt8) := by
            rw [hA0]; rfl
          have hd20 : 0x20 ≤ c / 0x40 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 0x40)).mpr (by omega)
          have hd40 : c / 0x40 < 0x40 :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40)).mpr (by omega)
          have hm1' : (c / 0x40) % 0x40 = c / 0x40 := Nat.mod_eq_of_lt hd40
          have hb1lo : (0xA0 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x40) % 0x40) := by
            rw [bp_lit_le_toNat 0xA0 (by decide) (0x80 + (c / 0x40) % 0x40) (by omega)]
            omega
          have hcp : ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
              + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
            rw [hto1, hto2, hm1']
            have hd' := Nat.div_add_mod' c 0x40
            omega
          rw [hb0]
          simpa only [ByteString.literal_cons, hempty, hcp] using
            Utf8Char.three₀ (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
              (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
              hb1lo h2b1' h2b2 h2b2'
        · by_cases hB : c < 0xD000
          · have hdlo : 1 ≤ c / 0x1000 :=
              (Nat.le_div_iff_mul_le (by decide : 0 < 0x1000)).mpr (by omega)
            have hdhi : c / 0x1000 < 0xD :=
              (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x1000)).mpr (by omega)
            have hb0lo : (0xE1 : UInt8) ≤ UInt8.ofNat (0xE0 + c / 0x1000) := by
              rw [bp_lit_le_toNat 0xE1 (by decide) (0xE0 + c / 0x1000) (by omega)]
              omega
            have hb0hi : UInt8.ofNat (0xE0 + c / 0x1000) ≤ (0xEC : UInt8) := by
              rw [bp_toNat_le_lit (0xE0 + c / 0x1000) (by omega) 0xEC (by decide)]
              omega
            have hcp : ((UInt8.ofNat (0xE0 + c / 0x1000)).toNat - 0xE0) * 0x1000
                + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
              rw [hto0, hto1, hto2]
              omega
            simpa only [ByteString.literal_cons, hempty, hcp] using
              Utf8Char.three₁ (b0 := UInt8.ofNat (0xE0 + c / 0x1000))
                (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                hb0lo hb0hi h2b1 h2b1' h2b2 h2b2'
          · by_cases hC : c < 0xE000
            · have hB' : 0xD000 ≤ c := by omega
              have hc' : c ≤ 0xD7FF := by
                rcases Nat.lt_or_ge c 0xD800 with h | h
                · exact Nat.le_pred_of_lt h
                · exfalso
                  exact hc.2 ⟨h, Nat.le_pred_of_lt hC⟩
              have hb0 : UInt8.ofNat (0xE0 + c / 0x1000) = (0xED : UInt8) := by
                have hd : c / 0x1000 = 0xD :=
                  Nat.div_eq_of_lt_le (by omega : 0xD * 0x1000 ≤ c)
                    (by omega : c < (0xD + 1) * 0x1000)
                rw [hd]; rfl
              have hd340 : 0x340 ≤ c / 0x40 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 0x40)).mpr (by omega)
              have hd35F : c / 0x40 ≤ 0x35F := by
                have h := Nat.div_le_div_right (c := 0x40) hc'
                simpa using h
              have hdt : c / 0x40 = (c / 0x40 - 0x340) + 0x40 * 13 := by omega
              have htlt : c / 0x40 - 0x340 < 0x40 := by omega
              have hm1' : (c / 0x40) % 0x40 = c / 0x40 - 0x340 := by
                rw [hdt, Nat.add_mul_mod_self_left,
                  show (0x40 * 13 : Nat) = 0x340 from by decide, Nat.add_sub_cancel,
                  Nat.mod_eq_of_lt htlt]
              have hb1lo : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x40) % 0x40) := by
                rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + (c / 0x40) % 0x40) (by omega)]
                omega
              have hb1hi : UInt8.ofNat (0x80 + (c / 0x40) % 0x40) ≤ (0x9F : UInt8) := by
                rw [bp_toNat_le_lit (0x80 + (c / 0x40) % 0x40) (by omega) 0x9F (by decide)]
                omega
              have hcp : 0xD000 + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                  + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
                rw [hto1, hto2, hm1']
                have hd' := Nat.div_add_mod' c 0x40
                omega
              rw [hb0]
              simpa only [ByteString.literal_cons, hempty, hcp] using
                Utf8Char.three₂ (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                  (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                  hb1lo hb1hi h2b2 h2b2'
            · have hElow : 0xE000 ≤ c := by omega
              have hdlo : 0xE ≤ c / 0x1000 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 0x1000)).mpr (by omega)
              have hb0lo : (0xEE : UInt8) ≤ UInt8.ofNat (0xE0 + c / 0x1000) := by
                rw [bp_lit_le_toNat 0xEE (by decide) (0xE0 + c / 0x1000) (by omega)]
                omega
              have hb0hi : UInt8.ofNat (0xE0 + c / 0x1000) ≤ (0xEF : UInt8) := by
                rw [bp_toNat_le_lit (0xE0 + c / 0x1000) (by omega) 0xEF (by decide)]
                omega
              have hcp : ((UInt8.ofNat (0xE0 + c / 0x1000)).toNat - 0xE0) * 0x1000
                  + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                  + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
                rw [hto0, hto1, hto2]
                omega
              simpa only [ByteString.literal_cons, hempty, hcp] using
                Utf8Char.three₃ (b0 := UInt8.ofNat (0xE0 + c / 0x1000))
                  (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                  (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                  hb0lo hb0hi h2b1 h2b1' h2b2 h2b2'
      · rw [if_neg h3]
        by_cases h4 : c < 0x110000
        · rw [if_pos h4]
          have hd5 : c / 0x40000 < 5 :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40000)).mpr (by omega)
          have hm1 : (c / 0x1000) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
          have hm2 : (c / 0x40) % 0x40 < 0x40 := Nat.mod_lt _ (by decide : 0 < 0x40)
          have hm3 : c % 0x40 < 0x40 := Nat.mod_lt c (by decide : 0 < 0x40)
          have hto0 : (UInt8.ofNat (0xF0 + c / 0x40000)).toNat = 0xF0 + c / 0x40000 :=
            UInt8.toNat_ofNat_of_lt' (by omega : 0xF0 + c / 0x40000 < 256)
          have hto1 : (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat =
              0x80 + (c / 0x1000) % 0x40 :=
            UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x1000) % 0x40 < 256)
          have hto2 : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat =
              0x80 + (c / 0x40) % 0x40 :=
            UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + (c / 0x40) % 0x40 < 256)
          have hto3 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
            UInt8.toNat_ofNat_of_lt' (by omega : 0x80 + c % 0x40 < 256)
          have hdiv := Nat.div_add_mod' c 0x40000
          have hmod := bp_mod_40000 c
          have h3b1 : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x1000) % 0x40) := by
            rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + (c / 0x1000) % 0x40) (by omega)]
            omega
          have h3b1' : UInt8.ofNat (0x80 + (c / 0x1000) % 0x40) ≤ (0xBF : UInt8) := by
            rw [bp_toNat_le_lit (0x80 + (c / 0x1000) % 0x40) (by omega) 0xBF (by decide)]
            omega
          have h3b2 : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x40) % 0x40) := by
            rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + (c / 0x40) % 0x40) (by omega)]
            omega
          have h3b2' : UInt8.ofNat (0x80 + (c / 0x40) % 0x40) ≤ (0xBF : UInt8) := by
            rw [bp_toNat_le_lit (0x80 + (c / 0x40) % 0x40) (by omega) 0xBF (by decide)]
            omega
          have h3b3 : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c % 0x40) := by
            rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + c % 0x40) (by omega)]
            omega
          have h3b3' : UInt8.ofNat (0x80 + c % 0x40) ≤ (0xBF : UInt8) := by
            rw [bp_toNat_le_lit (0x80 + c % 0x40) (by omega) 0xBF (by decide)]
            omega
          by_cases hA : c < 0x40000
          · have hb0 : UInt8.ofNat (0xF0 + c / 0x40000) = (0xF0 : UInt8) := by
              rw [Nat.div_eq_of_lt hA]; rfl
            have hd10 : 0x10 ≤ c / 0x1000 :=
              (Nat.le_div_iff_mul_le (by decide : 0 < 0x1000)).mpr (by omega)
            have hd40 : c / 0x1000 < 0x40 :=
              (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x1000)).mpr (by omega)
            have hm1' : (c / 0x1000) % 0x40 = c / 0x1000 := Nat.mod_eq_of_lt hd40
            have hb1lo : (0x90 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x1000) % 0x40) := by
              rw [bp_lit_le_toNat 0x90 (by decide) (0x80 + (c / 0x1000) % 0x40) (by omega)]
              omega
            have hcp : ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000
                + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
              rw [hto1, hto2, hto3, hm1']
              have hd' := Nat.div_add_mod' c 0x1000
              omega
            rw [hb0]
            simpa only [ByteString.literal_cons, hempty, hcp] using
              Utf8Char.four₀ (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
                (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                hb1lo h3b1' h3b2 h3b2' h3b3 h3b3'
          · by_cases hB : c < 0x100000
            · have hdlo : 1 ≤ c / 0x40000 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 0x40000)).mpr (by omega)
              have hdhi : c / 0x40000 < 4 :=
                (Nat.div_lt_iff_lt_mul (by decide : 0 < 0x40000)).mpr (by omega)
              have hb0lo : (0xF1 : UInt8) ≤ UInt8.ofNat (0xF0 + c / 0x40000) := by
                rw [bp_lit_le_toNat 0xF1 (by decide) (0xF0 + c / 0x40000) (by omega)]
                omega
              have hb0hi : UInt8.ofNat (0xF0 + c / 0x40000) ≤ (0xF3 : UInt8) := by
                rw [bp_toNat_le_lit (0xF0 + c / 0x40000) (by omega) 0xF3 (by decide)]
                omega
              have hcp : ((UInt8.ofNat (0xF0 + c / 0x40000)).toNat - 0xF0) * 0x40000
                  + ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000
                  + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                  + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
                rw [hto0, hto1, hto2, hto3, Nat.add_sub_cancel_left,
                  Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
                  Nat.add_assoc, Nat.add_assoc, ← bp_mod_40000 c]
                exact Nat.div_add_mod' c 0x40000
              simpa only [ByteString.literal_cons, hempty, hcp] using
                Utf8Char.four₁ (b0 := UInt8.ofNat (0xF0 + c / 0x40000))
                  (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
                  (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                  (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                  hb0lo hb0hi h3b1 h3b1' h3b2 h3b2' h3b3 h3b3'
            · have hClow : 0x100000 ≤ c := by omega
              have hc4 : c ≤ 0x10FFFF := hc.1
              have hd4 : c / 0x40000 = 4 :=
                Nat.div_eq_of_lt_le (by omega : 4 * 0x40000 ≤ c)
                  (by omega : c < (4 + 1) * 0x40000)
              have hb0 : UInt8.ofNat (0xF0 + c / 0x40000) = (0xF4 : UInt8) := by
                rw [hd4]; rfl
              have hd100 : 0x100 ≤ c / 0x1000 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 0x1000)).mpr (by omega)
              have hd10F : c / 0x1000 ≤ 0x10F := by
                have h := Nat.div_le_div_right (c := 0x1000) hc4
                simpa using h
              have hdt : c / 0x1000 = (c / 0x1000 - 0x100) + 0x40 * 4 := by omega
              have htlt : c / 0x1000 - 0x100 < 0x40 := by omega
              have hm1' : (c / 0x1000) % 0x40 = c / 0x1000 - 0x100 := by
                rw [hdt, Nat.add_mul_mod_self_left,
                show (0x40 * 4 : Nat) = 0x100 from by decide, Nat.add_sub_cancel,
                Nat.mod_eq_of_lt htlt]
              have hb1lo : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c / 0x1000) % 0x40) := by
                rw [bp_lit_le_toNat 0x80 (by decide) (0x80 + (c / 0x1000) % 0x40) (by omega)]
                omega
              have hb1hi : UInt8.ofNat (0x80 + (c / 0x1000) % 0x40) ≤ (0x8F : UInt8) := by
                rw [bp_toNat_le_lit (0x80 + (c / 0x1000) % 0x40) (by omega) 0x8F (by decide)]
                omega
              have hcp : 0x100000
                  + ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000
                  + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40
                  + ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
                rw [hto1, hto2, hto3, hm1']
                omega
              rw [hb0]
              simpa only [ByteString.literal_cons, hempty, hcp] using
                Utf8Char.four₂ (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
                  (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                  (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                  hb1lo hb1hi h3b2 h3b2' h3b3 h3b3'
        · rw [if_neg h4]
          exfalso
          have hc4 : c ≤ 0x10FFFF := hc.1
          omega


theorem escapeBytes_utf8Chars (cs : List Nat) (h : ∀ c ∈ cs, IsScalar c) :
    escapeBytes (utf8Chars cs) = encodeCharsShipped cs := by
  induction cs with
  | nil => simp [utf8Chars, encodeCharsShipped, escapeBytes_empty]
  | cons c cs ih =>
      simp only [utf8Chars, encodeCharsShipped, escapeBytes_append]
      rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]
      rfl



namespace S12

/-! ### Byte plumbing

The append and literal facts the shipped-policy derivations need, in the
right-associated forms the serializer's equations produce. -/

theorem lt_data_append (a b : Bytes) : (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

theorem literal_append (l1 l2 : List UInt8) :
    literal (l1 ++ l2) = literal l1 ++ literal l2 := by
  apply ByteString.eq_of_data_toList_eq
  simp only [ByteString.data_toList_literal, ByteArray.toList_data_append]

theorem escapeBytes_append (a b : Bytes) :
    escapeBytes (a ++ b) = escapeBytes a ++ escapeBytes b := by
  unfold escapeBytes
  rw [lt_data_append, List.flatMap_append, literal_append]

theorem escapeBytes_literal (l : List UInt8) :
    escapeBytes (literal l) = literal (l.flatMap (fun b => (escapeByte b).data.toList)) := by
  unfold escapeBytes
  rw [ByteString.data_toList_literal]

theorem escapeBytes_empty : escapeBytes (empty : Bytes) = empty := by
  unfold escapeBytes
  rw [ByteString.data_toList_empty]
  rfl

theorem escapeBytes_single (b : UInt8) : escapeBytes (literal [b]) = escapeByte b := by
  rw [escapeBytes_literal]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ByteString.literal_data_toList _

/-- `UInt8.ofNat` of a small numeral reads back as that numeral. -/
theorem u8_toNat (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- A numeral's `toNat` is the numeral. -/
theorem u8_lit (n : Nat) (hn : n < 256) : (OfNat.ofNat n : UInt8).toNat = n := by
  rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- A byte at or above `0x7F` is copied raw. -/
theorem escapeByte_of_ge_7f (b : UInt8) (hb : 0x7F ≤ b.toNat) : escapeByte b = literal [b] := by
  have h22 : b ≠ 0x22 := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h5c : b ≠ 0x5C := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h08 : b ≠ 0x08 := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h09 : b ≠ 0x09 := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h0a : b ≠ 0x0A := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h0c : b ≠ 0x0C := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h0d : b ≠ 0x0D := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have hlt : ¬ b < 0x20 := by
    intro h
    rw [UInt8.lt_iff_toNat_lt, u8_lit (n := 0x20) (by decide)] at h
    omega
  simp only [escapeByte, if_neg h22, if_neg h5c, if_neg h08, if_neg h09,
    if_neg h0a, if_neg h0c, if_neg h0d, if_neg hlt]

/-- A literal whose bytes are all at or above `0x7F` is its own escape. -/
theorem escapeBytes_literal_all_ge_7f (l : List UInt8) (h : ∀ b ∈ l, 0x7F ≤ b.toNat) :
    escapeBytes (literal l) = literal l := by
  rw [escapeBytes_literal]
  apply congrArg literal
  induction l with
  | nil => rfl
  | cons b bs ih =>
      have hb : 0x7F ≤ b.toNat := h b (by simp)
      have hbs : ∀ b' ∈ bs, 0x7F ≤ b'.toNat := fun b' hb' => h b' (by simp [hb'])
      rw [List.flatMap_cons, ih hbs, escapeByte_of_ge_7f b hb, ByteString.data_toList_literal]
      rfl

/-! ### Byte-level helpers for the escape table -/

/-- `literal` of one byte followed by anything. -/
theorem literal1_append (a : UInt8) (X : Bytes) : literal [a] ++ X = a +: X := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons]

/-- `literal` of two bytes followed by anything. -/
theorem literal2_append (a b : UInt8) (X : Bytes) : literal [a, b] ++ X = a +: b +: X := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons]

/-- `literal` of three bytes followed by anything. -/
theorem literal3_append (a b c : UInt8) (X : Bytes) :
    literal [a, b, c] ++ X = a +: b +: c +: X := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons]

/-- `literal` of four bytes followed by anything. -/
theorem literal4_append (a b c d : UInt8) (X : Bytes) :
    literal [a, b, c, d] ++ X = a +: b +: c +: d +: X := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons]

/-- `literal` of one byte as a cons chain. -/
theorem literal1_cons (a : UInt8) :
    (literal [a] : Bytes) = a +: (empty : Bytes) := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons, ByteString.data_toList_empty]

/-- `literal` of two bytes as a cons chain. -/
theorem literal2_cons (a b : UInt8) :
    (literal [a, b] : Bytes) = a +: b +: (empty : Bytes) := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons, ByteString.data_toList_empty]

/-- `literal` of three bytes as a cons chain. -/
theorem literal3_cons (a b c : UInt8) :
    (literal [a, b, c] : Bytes) = a +: b +: c +: (empty : Bytes) := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons, ByteString.data_toList_empty]

/-- `literal` of four bytes as a cons chain. -/
theorem literal4_cons (a b c d : UInt8) :
    (literal [a, b, c, d] : Bytes) = a +: b +: c +: d +: (empty : Bytes) := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons, ByteString.data_toList_empty]

/-- `literal` of six bytes as a cons chain. -/
theorem literal6_cons (a b c d e f : UInt8) :
    (literal [a, b, c, d, e, f] : Bytes) =
      a +: b +: c +: d +: e +: f +: (empty : Bytes) := by
  apply ByteString.eq_of_data_toList_eq
  simp [ByteString.data_toList_literal, ByteString.data_toList_cons, ByteString.data_toList_empty]

/-- A byte below `0x20`, outside the five short escapes, escapes to its
`\u00xx`. -/
theorem escapeByte_of_lt_20 (b : UInt8) (hb : b.toNat < 0x20)
    (h08 : b ≠ 0x08) (h09 : b ≠ 0x09) (h0a : b ≠ 0x0A) (h0c : b ≠ 0x0C)
    (h0d : b ≠ 0x0D) :
    escapeByte b = JsonCodec.uEscape b.toNat := by
  have h22 : b ≠ 0x22 := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have h5c : b ≠ 0x5C := by intro h; rw [h] at hb; exact absurd hb (by decide)
  have hlt : b < 0x20 := by
    rw [UInt8.lt_iff_toNat_lt, u8_lit (n := 0x20) (by decide)]
    exact hb
  simp only [escapeByte, if_neg h22, if_neg h5c, if_neg h08, if_neg h09,
    if_neg h0a, if_neg h0c, if_neg h0d, if_pos hlt]

/-- A byte at or above `0x20` that is not quote or backslash is copied raw. -/
theorem escapeByte_of_ge_20 (b : UInt8) (hb : ¬ b < 0x20) (h22 : b ≠ 0x22)
    (h5c : b ≠ 0x5C) : escapeByte b = literal [b] := by
  have h08 : b ≠ 0x08 := by intro h; rw [h] at hb; exact hb (by decide)
  have h09 : b ≠ 0x09 := by intro h; rw [h] at hb; exact hb (by decide)
  have h0a : b ≠ 0x0A := by intro h; rw [h] at hb; exact hb (by decide)
  have h0c : b ≠ 0x0C := by intro h; rw [h] at hb; exact hb (by decide)
  have h0d : b ≠ 0x0D := by intro h; rw [h] at hb; exact hb (by decide)
  simp only [escapeByte, if_neg h22, if_neg h5c, if_neg h08, if_neg h09,
    if_neg h0a, if_neg h0c, if_neg h0d, if_neg hb]

theorem escapeByte_ofNat_quote : escapeByte (UInt8.ofNat 0x22) = literal [0x5C, 0x22] := by
  decide

theorem escapeByte_ofNat_backslash : escapeByte (UInt8.ofNat 0x5C) = literal [0x5C, 0x5C] := by
  decide

theorem escapeByte_ofNat_b : escapeByte (UInt8.ofNat 0x08) = literal [0x5C, 0x62] := by
  decide

theorem escapeByte_ofNat_t : escapeByte (UInt8.ofNat 0x09) = literal [0x5C, 0x74] := by
  decide

theorem escapeByte_ofNat_n : escapeByte (UInt8.ofNat 0x0A) = literal [0x5C, 0x6E] := by
  decide

theorem escapeByte_ofNat_f : escapeByte (UInt8.ofNat 0x0C) = literal [0x5C, 0x66] := by
  decide

theorem escapeByte_ofNat_r : escapeByte (UInt8.ofNat 0x0D) = literal [0x5C, 0x72] := by
  decide

/-! ### Arithmetic for the UTF-8 reconstruction -/

/-- `(c / k) * k + c % k = c`, in the multiplication order the derivations use. -/
theorem div_mul_add_mod (c k : Nat) : c / k * k + c % k = c := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod c k

/-- The low twelve bits of `c` from its two low six-bit groups. -/
theorem mod_tail_3 (c : Nat) : (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c % 0x1000 := by
  have h := Nat.mod_mul (a := 0x40) (b := 0x40) (x := c)
  rw [show (0x40 * 0x40 : Nat) = 0x1000 by decide] at h
  omega

/-- The full three-group reconstruction of a code point. -/
theorem full_3 (c : Nat) :
    (c / 0x1000) * 0x1000 + (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  have h1 := mod_tail_3 c
  have h2 : (c / 0x1000) * 0x1000 + c % 0x1000 = c := div_mul_add_mod c 0x1000
  omega

/-- The low sixteen bits of `c` from its two low ten-bit groups. -/
theorem mod_tail_4 (c : Nat) :
    (c / 0x1000 % 0x40) * 0x1000 + c % 0x1000 = c % 0x40000 := by
  have h := Nat.mod_mul (a := 0x1000) (b := 0x40) (x := c)
  rw [show (0x1000 * 0x40 : Nat) = 0x40000 by decide] at h
  omega

/-- The full four-group reconstruction of a code point. -/
theorem full_4 (c : Nat) :
    (c / 0x40000) * 0x40000 + (c / 0x1000 % 0x40) * 0x1000 +
      (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  have h2 := mod_tail_3 c
  have h1 : (c / 0x1000 % 0x40) * 0x1000 + ((c / 0x40 % 0x40) * 0x40 + c % 0x40)
      = c % 0x40000 := by
    rw [h2]
    exact mod_tail_4 c
  have h3 : (c / 0x40000) * 0x40000 + ((c / 0x1000 % 0x40) * 0x1000 +
      ((c / 0x40 % 0x40) * 0x40 + c % 0x40)) = c := by
    rw [h1]
    exact div_mul_add_mod c 0x40000
  simp only [Nat.add_assoc]
  exact h3

/-- The low twelve bits' reconstruction for a code point in `[0xD000, 0xD800)`. -/
theorem half_3 (c : Nat) (h1 : 0xD000 ≤ c) (h2 : c < 0xD800) :
    0xD000 + (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  have h4 : 0xD000 + ((c / 0x40 % 0x40) * 0x40 + c % 0x40) = c := by
    rw [mod_tail_3 c]
    have h : (c / 0x1000) * 0x1000 + c % 0x1000 = c := div_mul_add_mod c 0x1000
    have hq : c / 0x1000 = 0xD :=
      Nat.div_eq_of_lt_le (by omega : 0xD * 0x1000 ≤ c) (by omega : c < (0xD + 1) * 0x1000)
    rw [hq, show 0xD * 0x1000 = 0xD000 by decide] at h
    exact h
  simp only [Nat.add_assoc]
  exact h4

/-- The low sixteen bits' reconstruction for a code point at or above
`0x100000`. -/
theorem half_4 (c : Nat) (h1 : 0x100000 ≤ c) (h2 : c < 0x110000) :
    0x100000 + (c / 0x1000 % 0x40) * 0x1000 + (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  have hA : (c / 0x1000 % 0x40) * 0x1000 + ((c / 0x40 % 0x40) * 0x40 + c % 0x40)
      = c % 0x40000 := by
    rw [mod_tail_3 c]
    exact mod_tail_4 c
  have h4 : 0x100000 + ((c / 0x1000 % 0x40) * 0x1000 +
      ((c / 0x40 % 0x40) * 0x40 + c % 0x40)) = c := by
    rw [hA]
    have h : (c / 0x40000) * 0x40000 + c % 0x40000 = c := div_mul_add_mod c 0x40000
    have hq : c / 0x40000 = 0x4 :=
      Nat.div_eq_of_lt_le (by omega : 0x4 * 0x40000 ≤ c)
        (by omega : c < (0x4 + 1) * 0x40000)
    rw [hq, show 0x4 * 0x40000 = 0x100000 by decide] at h
    exact h
  simp only [Nat.add_assoc]
  exact h4

/-- The two low groups reconstruct a code point below `0x1000`. -/
theorem low_3 (c : Nat) (h : c < 0x1000) :
    (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  rw [mod_tail_3 c, Nat.mod_eq_of_lt (by omega)]

/-- The three low groups reconstruct a code point below `0x40000`. -/
theorem low_4 (c : Nat) (h : c < 0x40000) :
    (c / 0x1000 % 0x40) * 0x1000 + (c / 0x40 % 0x40) * 0x40 + c % 0x40 = c := by
  have hA : (c / 0x1000 % 0x40) * 0x1000 + ((c / 0x40 % 0x40) * 0x40 + c % 0x40)
      = c % 0x40000 := by
    rw [mod_tail_3 c]
    exact mod_tail_4 c
  simp only [Nat.add_assoc]
  rw [hA, Nat.mod_eq_of_lt h]

/-! ### B3: the model's bytes are the vendor's UTF-8 relation -/

/-- RFC 3629 decoding of one character extends to the character followed by a
tail. -/
theorem utf8Char_append {b : Bytes} {c : Nat} {r : Bytes} (h : Utf8Char b c r) (X : Bytes) :
    Utf8Char (b ++ X) c (r ++ X) := by
  cases h with
  | one hb =>
      simpa [ByteString.cons_append] using
        (Utf8Char.one (b := _) (rest := _ ++ X) hb)
  | two h0 h0' h1 h1' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.two (b0 := _) (b1 := _) (rest := _ ++ X) h0 h0' h1 h1')
  | three₀ h1 h1' h2 h2' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.three₀ (b1 := _) (b2 := _) (rest := _ ++ X) h1 h1' h2 h2')
  | three₁ h0 h0' h1 h1' h2 h2' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.three₁ (b0 := _) (b1 := _) (b2 := _) (rest := _ ++ X) h0 h0' h1 h1' h2 h2')
  | three₂ h1 h1' h2 h2' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.three₂ (b1 := _) (b2 := _) (rest := _ ++ X) h1 h1' h2 h2')
  | three₃ h0 h0' h1 h1' h2 h2' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.three₃ (b0 := _) (b1 := _) (b2 := _) (rest := _ ++ X) h0 h0' h1 h1' h2 h2')
  | four₀ h1 h1' h2 h2' h3 h3' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.four₀ (b1 := _) (b2 := _) (b3 := _) (rest := _ ++ X) h1 h1' h2 h2' h3 h3')
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.four₁ (b0 := _) (b1 := _) (b2 := _) (b3 := _) (rest := _ ++ X)
          h0 h0' h1 h1' h2 h2' h3 h3')
  | four₂ h1 h1' h2 h2' h3 h3' =>
      simpa [ByteString.cons_append] using
        (Utf8Char.four₂ (b1 := _) (b2 := _) (b3 := _) (rest := _ ++ X) h1 h1' h2 h2' h3 h3')

/-- B3: `utf8Char` emits exactly the RFC 3629 sequence for a scalar. -/
theorem s12_utf8Char_spec (c : Nat) (hc : IsScalar c) : Utf8Char (utf8Char c) c empty := by
  obtain ⟨hcU, hcsur⟩ := hc
  unfold utf8Char
  by_cases h80 : c < 0x80
  · rw [if_pos h80, literal1_cons]
    have hto : (UInt8.ofNat c).toNat = c := u8_toNat c (by omega)
    have hb : UInt8.ofNat c < 0x80 := by
      rw [UInt8.lt_iff_toNat_lt, u8_lit (n := 0x80) (by decide), hto]
      omega
    have h := Utf8Char.one (b := UInt8.ofNat c) (rest := empty) hb
    rw [hto] at h
    exact h
  · rw [if_neg h80]
    by_cases h800 : c < 0x800
    · rw [if_pos h800, literal2_cons]
      have hb0 : (UInt8.ofNat (0xC0 + c / 0x40)).toNat = 0xC0 + c / 0x40 :=
        u8_toNat (0xC0 + c / 0x40) (by omega)
      have hb1 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
        u8_toNat (0x80 + c % 0x40) (by omega)
      have h := Utf8Char.two (b0 := UInt8.ofNat (0xC0 + c / 0x40))
        (b1 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
        (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xC2) (by decide), hb0]; omega)
        (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xDF) (by decide), hb0]; omega)
        (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb1]; omega)
        (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb1]; omega)
      have hval : ((UInt8.ofNat (0xC0 + c / 0x40)).toNat - 0xC0) * 0x40 +
          ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
        rw [hb0, hb1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        exact div_mul_add_mod c 0x40
      rw [hval] at h
      exact h
    · rw [if_neg h800]
      by_cases h1000 : c < 0x10000
      · rw [if_pos h1000, literal3_cons]
        have hb0 : (UInt8.ofNat (0xE0 + c / 0x1000)).toNat = 0xE0 + c / 0x1000 :=
          u8_toNat (0xE0 + c / 0x1000) (by omega)
        have hb1 : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat = 0x80 + (c / 0x40) % 0x40 :=
          u8_toNat (0x80 + (c / 0x40) % 0x40) (by omega)
        have hb2 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
          u8_toNat (0x80 + c % 0x40) (by omega)
        have hb1lo : 0x80 ≤ (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb1]; omega
        have hb1hi : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) ≤ 0xBF := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb1]; omega
        have hb2lo : 0x80 ≤ (UInt8.ofNat (0x80 + c % 0x40)) := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb2]; omega
        have hb2hi : (UInt8.ofNat (0x80 + c % 0x40)) ≤ 0xBF := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb2]; omega
        have hval3 : ((UInt8.ofNat (0xE0 + c / 0x1000)).toNat - 0xE0) * 0x1000 +
            ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
            ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
          rw [hb0, hb1, hb2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
            Nat.add_sub_cancel_left]
          exact full_3 c
        by_cases hsmall : c < 0x1000
        · have hb0eq : UInt8.ofNat (0xE0 + c / 0x1000) = (0xE0 : UInt8) := by
            rw [show 0xE0 + c / 0x1000 = 0xE0 by omega]
            rfl
          rw [hb0eq]
          have ha0 : 0xA0 ≤ (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) := by
            rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xA0) (by decide), hb1]
            have hm : c / 0x40 % 0x40 = c / 0x40 := Nat.mod_eq_of_lt (by omega)
            omega
          have h := Utf8Char.three₀ (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
            (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty) ha0 hb1hi hb2lo hb2hi
          have hlow : ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
              ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
            rw [hb1, hb2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
            exact low_3 c (by omega)
          rw [hlow] at h
          exact h
        · by_cases hsur : c < 0xD000
          · have h := Utf8Char.three₁ (b0 := UInt8.ofNat (0xE0 + c / 0x1000))
              (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
              (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
              (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xE1) (by decide), hb0]; omega)
              (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xEC) (by decide), hb0]; omega)
              hb1lo hb1hi hb2lo hb2hi
            rw [hval3] at h
            exact h
          · by_cases hd8 : c < 0xD800
            · have hb0eq : UInt8.ofNat (0xE0 + c / 0x1000) = (0xED : UInt8) := by
                rw [show 0xE0 + c / 0x1000 = 0xED by omega]
                rfl
              rw [hb0eq]
              have hb1hi9f : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) ≤ 0x9F := by
                rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x9F) (by decide), hb1]
                have hm : c / 0x40 % 0x40 = c % 0x1000 / 0x40 := by
                  have h := Nat.mod_mul_right_div_self c 0x40 0x40
                  rw [show (0x40 * 0x40 : Nat) = 0x1000 by decide] at h
                  exact h.symm
                have hmod : c % 0x1000 = c - 0xD000 := by
                  have h : (c / 0x1000) * 0x1000 + c % 0x1000 = c :=
                    div_mul_add_mod c 0x1000
                  have hq : c / 0x1000 = 0xD :=
                    Nat.div_eq_of_lt_le (by omega : 0xD * 0x1000 ≤ c)
                      (by omega : c < (0xD + 1) * 0x1000)
                  rw [hq, show 0xD * 0x1000 = 0xD000 by decide] at h
                  omega
                rw [hm, hmod]
                have hc' : c - 0xD000 < 0x800 := by omega
                have hlt : (c - 0xD000) / 0x40 < 0x20 :=
                  Nat.div_lt_of_lt_mul (by
                    rw [show 0x40 * 0x20 = 0x800 by decide]
                    exact hc')
                clear hm hmod hc'
                omega
              have h := Utf8Char.three₂ (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty) hb1lo hb1hi9f hb2lo hb2hi
              have hval2 : 0xD000 + ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
                  ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
                rw [hb1, hb2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                exact half_3 c (by omega) (by omega)
              rw [hval2] at h
              exact h
            · have hex : 0xE000 ≤ c := by omega
              have h := Utf8Char.three₃ (b0 := UInt8.ofNat (0xE0 + c / 0x1000))
                (b1 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
                (b2 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
                (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xEE) (by decide), hb0]; omega)
                (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xEF) (by decide), hb0]; omega)
                hb1lo hb1hi hb2lo hb2hi
              rw [hval3] at h
              exact h
      · rw [if_neg h1000, if_pos (by omega : c < 0x110000), literal4_cons]
        have hb0 : (UInt8.ofNat (0xF0 + c / 0x40000)).toNat = 0xF0 + c / 0x40000 :=
          u8_toNat (0xF0 + c / 0x40000) (by omega)
        have hb1 : (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat = 0x80 + (c / 0x1000) % 0x40 :=
          u8_toNat (0x80 + (c / 0x1000) % 0x40) (by omega)
        have hb2 : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat = 0x80 + (c / 0x40) % 0x40 :=
          u8_toNat (0x80 + (c / 0x40) % 0x40) (by omega)
        have hb3 : (UInt8.ofNat (0x80 + c % 0x40)).toNat = 0x80 + c % 0x40 :=
          u8_toNat (0x80 + c % 0x40) (by omega)
        have hb1lo : 0x80 ≤ (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)) := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb1]; omega
        have hb1hi : (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)) ≤ 0xBF := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb1]; omega
        have hb2lo : 0x80 ≤ (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb2]; omega
        have hb2hi : (UInt8.ofNat (0x80 + (c / 0x40) % 0x40)) ≤ 0xBF := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb2]; omega
        have hb3lo : 0x80 ≤ (UInt8.ofNat (0x80 + c % 0x40)) := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x80) (by decide), hb3]; omega
        have hb3hi : (UInt8.ofNat (0x80 + c % 0x40)) ≤ 0xBF := by
          rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xBF) (by decide), hb3]; omega
        have hval4 : ((UInt8.ofNat (0xF0 + c / 0x40000)).toNat - 0xF0) * 0x40000 +
            ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000 +
            ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
            ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
          rw [hb0, hb1, hb2, hb3, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
            Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          exact full_4 c
        by_cases h4 : c < 0x40000
        · have hb0eq : UInt8.ofNat (0xF0 + c / 0x40000) = (0xF0 : UInt8) := by
            rw [show 0xF0 + c / 0x40000 = 0xF0 by omega]
            rfl
          rw [hb0eq]
          have ha0 : 0x90 ≤ (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)) := by
            rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x90) (by decide), hb1]
            have hm : c / 0x1000 % 0x40 = c / 0x1000 := Nat.mod_eq_of_lt (by omega)
            omega
          have h := Utf8Char.four₀ (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
            (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
            (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
            ha0 hb1hi hb2lo hb2hi hb3lo hb3hi
          have hlow : ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000 +
              ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
              ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
            rw [hb1, hb2, hb3, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
              Nat.add_sub_cancel_left]
            exact low_4 c (by omega)
          rw [hlow] at h
          exact h
        · by_cases h5 : c < 0x100000
          · have h := Utf8Char.four₁ (b0 := UInt8.ofNat (0xF0 + c / 0x40000))
              (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
              (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
              (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
              (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xF1) (by decide), hb0]; omega)
              (by rw [UInt8.le_iff_toNat_le, u8_lit (n := 0xF3) (by decide), hb0]; omega)
              hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi
            rw [hval4] at h
            exact h
          · have hb0eq : UInt8.ofNat (0xF0 + c / 0x40000) = (0xF4 : UInt8) := by
              rw [show 0xF0 + c / 0x40000 = 0xF4 by omega]
              rfl
            rw [hb0eq]
            have hb1hi8f : (UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)) ≤ 0x8F := by
              rw [UInt8.le_iff_toNat_le, u8_lit (n := 0x8F) (by decide), hb1]
              have hm : c / 0x1000 % 0x40 = c % 0x40000 / 0x1000 := by
                have h := Nat.mod_mul_right_div_self c 0x1000 0x40
                rw [show (0x1000 * 0x40 : Nat) = 0x40000 by decide] at h
                exact h.symm
              have hmod : c % 0x40000 = c - 0x100000 := by
                have h : (c / 0x40000) * 0x40000 + c % 0x40000 = c :=
                  div_mul_add_mod c 0x40000
                have hq : c / 0x40000 = 0x4 :=
                  Nat.div_eq_of_lt_le (by omega : 0x4 * 0x40000 ≤ c)
                    (by omega : c < (0x4 + 1) * 0x40000)
                rw [hq, show 0x4 * 0x40000 = 0x100000 by decide] at h
                omega
              rw [hm, hmod]
              have hc' : c - 0x100000 < 0x10000 := by omega
              have hlt : (c - 0x100000) / 0x1000 < 0x10 :=
                Nat.div_lt_of_lt_mul (by
                  rw [show 0x1000 * 0x10 = 0x10000 by decide]
                  exact hc')
              clear hm hmod hc'
              omega
            have h := Utf8Char.four₂ (b1 := UInt8.ofNat (0x80 + (c / 0x1000) % 0x40))
              (b2 := UInt8.ofNat (0x80 + (c / 0x40) % 0x40))
              (b3 := UInt8.ofNat (0x80 + c % 0x40)) (rest := empty)
              hb1lo hb1hi8f hb2lo hb2hi hb3lo hb3hi
            have hval2 : 0x100000 + ((UInt8.ofNat (0x80 + (c / 0x1000) % 0x40)).toNat - 0x80) * 0x1000 +
                ((UInt8.ofNat (0x80 + (c / 0x40) % 0x40)).toNat - 0x80) * 0x40 +
                ((UInt8.ofNat (0x80 + c % 0x40)).toNat - 0x80) = c := by
              rw [hb1, hb2, hb3, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
                Nat.add_sub_cancel_left]
              exact half_4 c (by omega) (by omega)
            rw [hval2] at h
            exact h


/-! ### The shipped escape of a non-ASCII scalar

Every UTF-8 byte of a scalar at or above `0x80` is copied raw by the escape
table, so the model's escape of the character is its UTF-8 sequence. -/

theorem escapeBytes_utf8Char_ge (c : Nat) (h80 : 0x80 ≤ c) (hu : c < 0x110000) :
    escapeBytes (utf8Char c) = utf8Char c := by
  by_cases h2 : c < 0x800
  · rw [show utf8Char c =
        literal [UInt8.ofNat (0xC0 + c / 0x40), UInt8.ofNat (0x80 + c % 0x40)] from by
      unfold utf8Char
      rw [if_neg (by omega), if_pos h2]]
    refine escapeBytes_literal_all_ge_7f _ ?_
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [u8_toNat (0xC0 + c / 0x40) (by omega)]; omega
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [u8_toNat (0x80 + c % 0x40) (by omega)]; omega
    · cases hb
  · by_cases h3 : c < 0x10000
    · rw [show utf8Char c =
          literal [UInt8.ofNat (0xE0 + c / 0x1000),
            UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
            UInt8.ofNat (0x80 + c % 0x40)] from by
        unfold utf8Char
        rw [if_neg (by omega), if_neg (by omega), if_pos h3]]
      refine escapeBytes_literal_all_ge_7f _ ?_
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0xE0 + c / 0x1000) (by omega)]; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0x80 + (c / 0x40) % 0x40) (by omega)]; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0x80 + c % 0x40) (by omega)]; omega
      · cases hb
    · rw [show utf8Char c =
          literal [UInt8.ofNat (0xF0 + c / 0x40000),
            UInt8.ofNat (0x80 + (c / 0x1000) % 0x40),
            UInt8.ofNat (0x80 + (c / 0x40) % 0x40),
            UInt8.ofNat (0x80 + c % 0x40)] from by
        unfold utf8Char
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu]]
      refine escapeBytes_literal_all_ge_7f _ ?_
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0xF0 + c / 0x40000) (by omega)]; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0x80 + (c / 0x1000) % 0x40) (by omega)]; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0x80 + (c / 0x40) % 0x40) (by omega)]; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [u8_toNat (0x80 + c % 0x40) (by omega)]; omega
      · cases hb

/-! ### The shipped character derivation

The shipped writer escapes the UTF-8 *bytes*, so its derivation is the vendor's
`Utf8Char` for every raw character and the escape table's short and `\u00xx`
forms for the ASCII specials. -/

/-- One code point's shipped bytes derive as that code point. -/
theorem strChar_escapeCharShipped (c : Nat) (hc : IsScalar c) (hall : CharAllowed c)
    (rest : Bytes) : StrChar .strict (escapeCharShipped c ++ rest) c rest := by
  obtain ⟨hcU, hcsur⟩ := hc
  unfold escapeCharShipped
  by_cases h80 : c < 0x80
  · have hutf : utf8Char c = literal [UInt8.ofNat c] := by
      unfold utf8Char
      rw [if_pos h80]
    rw [hutf, escapeBytes_single]
    have hto : (UInt8.ofNat c).toNat = c := u8_toNat c (by omega)
    have hneq : ∀ (n : Nat), UInt8.ofNat n = UInt8.ofNat c → n % 256 = c := by
      intro n hn
      have := congrArg UInt8.toNat hn
      rw [UInt8.toNat_ofNat', hto] at this
      exact this
    by_cases hq : c = 0x22
    · rw [hq, escapeByte_ofNat_quote, literal2_append]
      exact StrChar.short (e := 0x22) (c := 0x22) (by decide)
    by_cases hs : c = 0x5C
    · rw [hs, escapeByte_ofNat_backslash, literal2_append]
      exact StrChar.short (e := 0x5C) (c := 0x5C) (by decide)
    by_cases h8 : c = 0x08
    · rw [h8, escapeByte_ofNat_b, literal2_append]
      exact StrChar.short (e := 0x62) (c := 0x08) (by decide)
    by_cases h9 : c = 0x09
    · rw [h9, escapeByte_ofNat_t, literal2_append]
      exact StrChar.short (e := 0x74) (c := 0x09) (by decide)
    by_cases ha : c = 0x0A
    · rw [ha, escapeByte_ofNat_n, literal2_append]
      exact StrChar.short (e := 0x6E) (c := 0x0A) (by decide)
    by_cases hf : c = 0x0C
    · rw [hf, escapeByte_ofNat_f, literal2_append]
      exact StrChar.short (e := 0x66) (c := 0x0C) (by decide)
    by_cases hr : c = 0x0D
    · rw [hr, escapeByte_ofNat_r, literal2_append]
      exact StrChar.short (e := 0x72) (c := 0x0D) (by decide)
    by_cases hlt : c < 0x20
    · have hesc : escapeByte (UInt8.ofNat c) = JsonCodec.uEscape c := by
        rw [escapeByte_of_lt_20 (UInt8.ofNat c) (by rw [hto]; omega)
          (by intro h; exact h8 (by have e := hneq 0x08 h.symm; omega))
          (by intro h; exact h9 (by have e := hneq 0x09 h.symm; omega))
          (by intro h; exact ha (by have e := hneq 0x0A h.symm; omega))
          (by intro h; exact hf (by have e := hneq 0x0C h.symm; omega))
          (by intro h; exact hr (by have e := hneq 0x0D h.symm; omega))]
        rw [hto]
      rw [hesc, JsonCodec.uEscape_eq_cons]
      exact StrChar.escU (JsonCodec.hex4_uEscape c (by omega)) ⟨hcU, hcsur⟩ hall
    · have hge : ¬ (UInt8.ofNat c) < 0x20 := by
        rw [UInt8.lt_iff_toNat_lt, u8_lit (n := 0x20) (by decide), hto]
        omega
      have hb : UInt8.ofNat c < 0x80 := by
        rw [UInt8.lt_iff_toNat_lt, u8_lit (n := 0x80) (by decide), hto]
        omega
      rw [escapeByte_of_ge_20 (UInt8.ofNat c) hge
        (by intro h; exact hq (by have e := hneq 0x22 h.symm; omega))
        (by intro h; exact hs (by have e := hneq 0x5C h.symm; omega)), literal1_append]
      refine StrChar.unescaped ?_ (by omega) hq hs hall
      simpa [hto] using Utf8Char.one (b := UInt8.ofNat c) (rest := rest) hb
  · rw [escapeBytes_utf8Char_ge c (by omega) (by omega)]
    refine StrChar.unescaped ?_ (by omega) (by omega) (by omega) hall
    exact utf8Char_append (s12_utf8Char_spec c ⟨hcU, hcsur⟩) rest

/-- A code-point list's shipped bytes read back as that list. -/
theorem strChars_encodeCharsShipped (cs : List Nat) (h : ∀ c ∈ cs, CharAllowed c)
    (rest : Bytes) :
    StrChars .strict (encodeCharsShipped cs ++ (0x22 +: rest)) cs rest := by
  induction cs with
  | nil =>
      simp only [encodeCharsShipped, ByteString.empty_append]
      exact StrChars.nil
  | cons c cs ih =>
      rw [encodeCharsShipped, ByteString.append_assoc]
      exact StrChars.cons
        (strChar_escapeCharShipped c (h c (by simp)).1 (h c (by simp)) _)
        (ih (fun c' hc' => h c' (by simp [hc'])))

/-- A shipped string literal derives as a string in strict mode. -/
theorem stringAt_encodeShipped (cs : List Nat) (h : ∀ c ∈ cs, CharAllowed c)
    (P rest : Bytes) :
    StringAt .strict (P ++ (0x22 +: (encodeCharsShipped cs ++ (0x22 +: rest)))) P.size
      (P.size + (2 + (encodeCharsShipped cs).size)) cs := by
  refine ⟨?_, rest, ?_, ?_⟩
  · rw [JsonCodec.getElem?_append_self, ByteString.getElem?_cons_zero]
  · rw [JsonCodec.drop_append_add, ByteString.drop_succ_cons, ByteString.drop_zero]
    exact strChars_encodeCharsShipped cs h rest
  · rw [JsonCodec.drop_append_add]
    rw [show 2 + (encodeCharsShipped cs).size = (encodeCharsShipped cs).size + 1 + 1 by omega,
      ByteString.drop_succ_cons, JsonCodec.drop_append_add, ByteString.drop_succ_cons,
      ByteString.drop_zero]

/-- The colon of an encoded member, read at the end of its shipped name. -/
theorem getElem?_member_colon_shipped (k : List Nat) (v : Value) (P Z : Bytes) :
    (P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +:
      (encodeShipped v ++ Z))))))[P.size + (2 + (encodeCharsShipped k).size)]? =
      some 0x3A := by
  rw [show P.size + (2 + (encodeCharsShipped k).size)
        = P.size + (0x22 +: (encodeCharsShipped k ++ (0x22 +: empty))).size from by
      simp only [ByteString.size_cons, JsonCodec.size_append, JsonCodec.size_empty]
      omega]
  rw [show P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +:
        (encodeShipped v ++ Z)))))
        = P ++ ((0x22 +: (encodeCharsShipped k ++ (0x22 +: empty))) ++
            (0x3A +: (encodeShipped v ++ Z))) from by
      simp only [ByteString.append_assoc, ByteString.cons_append,
        ByteString.empty_append]]
  rw [JsonCodec.getElem?_append_add, JsonCodec.getElem?_colon_after]


/-! ### The shipped serializer's structural lemmas -/

theorem encodeShipped_number_append (lex : Bytes) (rest : Bytes) :
    encodeShipped (.number lex) ++ rest = lex ++ rest := rfl

theorem encodeShipped_string_append (cs : List Nat) (rest : Bytes) :
    encodeShipped (.string cs) ++ rest =
      0x22 +: (encodeCharsShipped cs ++ (0x22 +: rest)) := by
  simp only [encodeShipped, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

theorem encodeShipped_array_append (es : List Value) (rest : Bytes) :
    encodeShipped (.array es) ++ rest =
      0x5B +: (encodeShippedElems es ++ (0x5D +: rest)) := by
  simp only [encodeShipped, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

theorem encodeShipped_object_append (ms : List (List Nat × Value)) (rest : Bytes) :
    encodeShipped (.object ms) ++ rest =
      0x7B +: (encodeShippedMembers ms ++ (0x7D +: rest)) := by
  simp only [encodeShipped, ByteString.cons_append, ByteString.append_assoc,
    ByteString.empty_append]

theorem encodeShippedElems_nil :
    encodeShippedElems ([] : List Value) = (ByteString.empty : Bytes) := rfl

theorem encodeShippedElems_cons_cons (v w : Value) (ws : List Value) :
    encodeShippedElems (v :: w :: ws) =
      encodeShipped v ++ (0x2C +: encodeShippedElems (w :: ws)) := rfl

theorem encodeShippedElems_single (v : Value) : encodeShippedElems [v] = encodeShipped v := by
  simp [encodeShippedElems, encodeShippedElemsTail, ByteString.append_empty]

theorem encodeShippedMembers_nil :
    encodeShippedMembers ([] : List (List Nat × Value)) = (ByteString.empty : Bytes) := rfl

theorem encodeShippedMembers_cons_cons (k : List Nat) (v : Value)
    (m' : List Nat × Value) (ms : List (List Nat × Value)) :
    encodeShippedMembers ((k, v) :: m' :: ms) =
      encodeShippedMembers [(k, v)] ++ (0x2C +: encodeShippedMembers (m' :: ms)) := by
  simp only [encodeShippedMembers, encodeShippedMembersTail, ByteString.append_assoc,
    ByteString.cons_append, ByteString.empty_append]

theorem encodeShippedMembers_single_append (k : List Nat) (v : Value) (Z : Bytes) :
    encodeShippedMembers [(k, v)] ++ Z =
      0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ Z)))) := by
  rw [show encodeShippedMembers [(k, v)] =
      0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ empty)))) from by
    simp [encodeShippedMembers, encodeShippedMembersTail]]
  simp only [ByteString.cons_append, ByteString.append_assoc, ByteString.empty_append]

theorem size_encodeShipped_null : (encodeShipped (Value.null)).size = 4 := by
  rw [show encodeShipped (Value.null) = literal [0x6E, 0x75, 0x6C, 0x6C] from rfl]
  simp

theorem size_encodeShipped_true : (encodeShipped (.bool true)).size = 4 := by
  rw [show encodeShipped (.bool true) = literal [0x74, 0x72, 0x75, 0x65] from rfl]
  simp

theorem size_encodeShipped_false : (encodeShipped (.bool false)).size = 5 := by
  rw [show encodeShipped (.bool false) = literal [0x66, 0x61, 0x6C, 0x73, 0x65] from rfl]
  simp

theorem size_encodeShipped_number (lex : Bytes) :
    (encodeShipped (.number lex)).size = lex.size := rfl

theorem size_encodeShipped_string (cs : List Nat) :
    (encodeShipped (.string cs)).size = 2 + (encodeCharsShipped cs).size := by
  rw [show encodeShipped (.string cs) =
      0x22 +: (encodeCharsShipped cs ++ (0x22 +: empty)) from rfl,
    ByteString.size_cons, JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty]
  omega

theorem size_encodeShipped_array (es : List Value) :
    (encodeShipped (.array es)).size = 2 + (encodeShippedElems es).size := by
  rw [show encodeShipped (.array es) =
      0x5B +: (encodeShippedElems es ++ (0x5D +: empty)) from rfl,
    ByteString.size_cons, JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty]
  omega

theorem size_encodeShipped_object (ms : List (List Nat × Value)) :
    (encodeShipped (.object ms)).size = 2 + (encodeShippedMembers ms).size := by
  rw [show encodeShipped (.object ms) =
      0x7B +: (encodeShippedMembers ms ++ (0x7D +: empty)) from rfl,
    ByteString.size_cons, JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty]
  omega

theorem size_encodeShippedElems_le_tail (vs : List Value) :
    (encodeShippedElems vs).size ≤ (encodeShippedElemsTail vs).size := by
  cases vs with
  | nil => simp [encodeShippedElems, encodeShippedElemsTail]
  | cons v vs =>
      rw [show encodeShippedElemsTail (v :: vs) = 0x2C +: encodeShippedElems (v :: vs) from rfl,
        ByteString.size_cons]
      omega

theorem size_encodeShippedMembers_le_tail (ms : List (List Nat × Value)) :
    (encodeShippedMembers ms).size ≤ (encodeShippedMembersTail ms).size := by
  cases ms with
  | nil => simp [encodeShippedMembers, encodeShippedMembersTail]
  | cons m ms =>
      obtain ⟨k, v⟩ := m
      rw [show encodeShippedMembersTail ((k, v) :: ms) =
          0x2C +: encodeShippedMembers ((k, v) :: ms) from rfl, ByteString.size_cons]
      omega

/-- A serialized shipped value begins with a non-whitespace byte. -/
theorem encodeShipped_head_not_space (v : Value) (h : Encodable v) :
    ∃ b rest, encodeShipped v = b +: rest ∧ IsSpaceB b = false := by
  cases v with
  | null =>
      exact ⟨0x6E, literal [0x75, 0x6C, 0x6C],
        by rw [show encodeShipped (Value.null) = literal [0x6E, 0x75, 0x6C, 0x6C] from rfl,
          ByteString.literal_cons], by decide⟩
  | bool b =>
      cases b
      · exact ⟨0x66, literal [0x61, 0x6C, 0x73, 0x65],
          by rw [show encodeShipped (.bool false) = literal [0x66, 0x61, 0x6C, 0x73, 0x65] from rfl,
            ByteString.literal_cons], by decide⟩
      · exact ⟨0x74, literal [0x72, 0x75, 0x65],
          by rw [show encodeShipped (.bool true) = literal [0x74, 0x72, 0x75, 0x65] from rfl,
            ByteString.literal_cons], by decide⟩
  | string cs => exact ⟨0x22, encodeCharsShipped cs ++ (0x22 +: empty), rfl, by decide⟩
  | number lex => exact rfcNumber_head h
  | array es => exact ⟨0x5B, encodeShippedElems es ++ (0x5D +: empty), rfl, by decide⟩
  | object ms => exact ⟨0x7B, encodeShippedMembers ms ++ (0x7D +: empty), rfl, by decide⟩

/-- The shipped element bytes followed by anything begin with a non-whitespace
byte. -/
theorem encodeShippedElems_head_not_space (v : Value) (vs : List Value) (hv : Encodable v)
    (Z : Bytes) :
    ∃ c rest, encodeShippedElems (v :: vs) ++ Z = c +: rest ∧ IsSpaceB c = false := by
  obtain ⟨c, X, hc, hns⟩ := encodeShipped_head_not_space v hv
  refine ⟨c, X ++ (encodeShippedElemsTail vs ++ Z), ?_, hns⟩
  rw [show encodeShippedElems (v :: vs) = encodeShipped v ++ encodeShippedElemsTail vs from rfl,
    ByteString.append_assoc, hc, ByteString.cons_append]

/-- The shipped member bytes followed by anything begin with a non-whitespace
byte. -/
theorem encodeShippedMembers_head_not_space (k : List Nat) (v : Value)
    (ms : List (List Nat × Value)) (Z : Bytes) :
    ∃ c rest, encodeShippedMembers ((k, v) :: ms) ++ Z = c +: rest ∧
      IsSpaceB c = false := by
  refine ⟨0x22, (encodeCharsShipped k ++
      (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms)))) ++ Z, ?_,
    by decide⟩
  rw [show encodeShippedMembers ((k, v) :: ms) =
      0x22 +: (encodeCharsShipped k ++
        (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms)))) from rfl,
    ByteString.cons_append]

/-- Pulling the shipped member value out of the member's bytes. -/
theorem member_value_shift_shipped (P : Bytes) (k : List Nat) (v : Value) (Z : Bytes) :
    P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ Z))))) =
      (P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: empty))))) ++
        (encodeShipped v ++ Z) := by
  simp only [ByteString.append_assoc, ByteString.cons_append, ByteString.empty_append]

theorem strict_aux_shipped (n : Nat) :
    (∀ (v : Value), sizeOf v < n → Encodable v → ∀ (P rest : Bytes),
        ValueAt .strict (P ++ (encodeShipped v ++ rest)) P.size v (P.size + (encodeShipped v).size)) ∧
    (∀ (v : Value) (vs : List Value), sizeOf v + 1 + sizeOf vs < n → Encodable v →
        elemsEncodable vs → ∀ (P Z : Bytes),
        Elems .strict (P ++ (encodeShippedElems (v :: vs) ++ Z)) P.size (v :: vs)
          (P.size + (encodeShippedElems (v :: vs)).size)) ∧
    (∀ (m : List Nat × Value) (ms : List (List Nat × Value)), sizeOf m + 1 + sizeOf ms < n →
        membersEncodable (m :: ms) → ∀ (P Z : Bytes),
        Members .strict (P ++ (encodeShippedMembers (m :: ms) ++ Z)) P.size (m :: ms)
          (P.size + (encodeShippedMembers (m :: ms)).size)) ∧
    (∀ (mem : List Nat × Value), sizeOf mem < n → (∀ c ∈ mem.1, CharAllowed c) →
        Encodable mem.2 → ∀ (P Z : Bytes),
        Member .strict (P ++ (encodeShippedMembers [mem] ++ Z)) P.size mem
          (P.size + (encodeShippedMembers [mem]).size)) := by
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
            have hthis := ValueAt.null (m := .strict) (bs := P ++ (encodeShipped (Value.null) ++ rest))
              (i := P.size) (JsonCodec.hasPrefix_literal P [0x6E, 0x75, 0x6C, 0x6C] rest)
            simpa [size_encodeShipped_null] using hthis
        | bool b =>
            cases b with
            | true =>
                have hthis := ValueAt.true (m := .strict)
                  (bs := P ++ (encodeShipped (.bool true) ++ rest))
                  (i := P.size) (JsonCodec.hasPrefix_literal P [0x74, 0x72, 0x75, 0x65] rest)
                simpa [size_encodeShipped_true] using hthis
            | false =>
                have hthis := ValueAt.false (m := .strict)
                  (bs := P ++ (encodeShipped (.bool false) ++ rest))
                  (i := P.size) (JsonCodec.hasPrefix_literal P [0x66, 0x61, 0x6C, 0x73, 0x65] rest)
                simpa [size_encodeShipped_false] using hthis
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
            rw [show P ++ (encodeShipped (.number lex) ++ rest) = P ++ (lex ++ rest) from by
              rw [encodeShipped_number_append]]
            rw [show P.size + (encodeShipped (.number lex)).size = P.size + lex.size from by
              rw [size_encodeShipped_number]]
            simpa [hval] using hthis
        | string cs =>
            have hstr : StringAt .strict (P ++ (encodeShipped (.string cs) ++ rest)) P.size
                (P.size + (2 + (encodeCharsShipped cs).size)) cs := by
              rw [show P ++ (encodeShipped (.string cs) ++ rest)
                    = P ++ (0x22 +: (encodeCharsShipped cs ++ (0x22 +: rest))) from by
                rw [encodeShipped_string_append]]
              exact stringAt_encodeShipped cs h P rest
            have hthis := ValueAt.string (m := .strict)
              (bs := P ++ (encodeShipped (.string cs) ++ rest)) hstr
            simpa [size_encodeShipped_string] using hthis
        | array es =>
            rw [encodeShipped_array_append]
            rw [show P.size + (encodeShipped (.array es)).size
                  = (P.size + 1 + (encodeShippedElems es).size) + 1 from by
                rw [size_encodeShipped_array] <;> omega]
            have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
              cases es with
              | nil => exact Or.inl rfl
              | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
            rcases hcases with rfl | ⟨v, vs, rfl⟩
            · rw [encodeShippedElems_nil, ByteString.empty_append]
              rw [show (P.size + 1 + (ByteString.empty : Bytes).size) + 1 = (P.size + 1) + 1 by
                rw [JsonCodec.size_empty] <;> omega]
              refine ValueAt.array (m := .strict) (i := P.size) (vs := [])
                (k := P.size + 1) ?_ ?_ ?_
              · exact JsonCodec.getElem?_open_bracket P 0x5B _
              · rw [skipFrom_append,
                  skipFrom_one_notSpace (b := 0x5B) (by decide : IsSpaceB 0x5D = false)]
                exact ArrBody.empty (JsonCodec.getElem?_second P 0x5B 0x5D rest)
              · exact JsonCodec.getElem?_second P 0x5B 0x5D rest
            · have hvv : Encodable v := h.1
              have hvs : elemsEncodable vs := h.2
              have hsz : sizeOf v + 1 + sizeOf vs < n := by
                have h1 : sizeOf (v :: vs) = 1 + sizeOf v + sizeOf vs := by simp_wf
                have h2 : sizeOf (Value.array (v :: vs)) = 1 + sizeOf (v :: vs) := by simp_wf
                omega
              have hskip : skipFrom (P ++ (0x5B +: (encodeShippedElems (v :: vs) ++ (0x5D +: rest))))
                  (P.size + 1) = P.size + 1 := by
                rw [skipFrom_append]
                obtain ⟨c, X, hc, hns⟩ := encodeShippedElems_head_not_space v vs hvv (0x5D +: rest)
                rw [hc, skipFrom_one_notSpace (b := 0x5B) hns]
              refine ValueAt.array (m := .strict) (i := P.size) (vs := v :: vs)
                (k := P.size + 1 + (encodeShippedElems (v :: vs)).size) ?_ ?_ ?_
              · exact JsonCodec.getElem?_open_bracket P 0x5B _
              · rw [hskip]
                rw [show P ++ (0x5B +: (encodeShippedElems (v :: vs) ++ (0x5D +: rest)))
                      = (P ++ (0x5B +: empty)) ++
                          (encodeShippedElems (v :: vs) ++ (0x5D +: rest)) from by
                      simp only [ByteString.append_assoc, ByteString.cons_append,
                        ByteString.empty_append]]
                refine ArrBody.elems ?_ ?_
                · rw [show P.size + 1 = (P ++ (0x5B +: empty)).size from by
                      simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
                  exact ihE v vs hsz hvv hvs (P ++ (0x5B +: empty)) (0x5D +: rest)
                · rw [show P.size + 1 = (P ++ (0x5B +: empty)).size from by
                      simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
                  rw [getElem?_append_add, JsonCodec.getElem?_close_after]
              · exact JsonCodec.getElem?_close_bracket P 0x5B (encodeShippedElems (v :: vs)) 0x5D rest
        | object ms =>
            rw [encodeShipped_object_append]
            rw [show P.size + (encodeShipped (.object ms)).size
                  = (P.size + 1 + (encodeShippedMembers ms).size) + 1 from by
                rw [size_encodeShipped_object] <;> omega]
            have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
              cases ms with
              | nil => exact Or.inl rfl
              | cons a b => exact Or.inr ⟨a, b, rfl⟩
            rcases hcases with rfl | ⟨m', ms', rfl⟩
            · rw [encodeShippedMembers_nil, ByteString.empty_append]
              rw [show (P.size + 1 + (ByteString.empty : Bytes).size) + 1 = (P.size + 1) + 1 by
                rw [JsonCodec.size_empty] <;> omega]
              refine ValueAt.object (m := .strict) (i := P.size) (ms := [])
                (k := P.size + 1) ?_ ?_ ?_
              · exact JsonCodec.getElem?_open_bracket P 0x7B _
              · rw [skipFrom_append,
                  skipFrom_one_notSpace (b := 0x7B) (by decide : IsSpaceB 0x7D = false)]
                exact ObjBody.empty (JsonCodec.getElem?_second P 0x7B 0x7D rest)
              · exact JsonCodec.getElem?_second P 0x7B 0x7D rest
            · obtain ⟨k, v⟩ := m'
              have hchars : ∀ c ∈ k, CharAllowed c := h.1
              have hvv : Encodable v := h.2.1
              have hms : membersEncodable ms' := h.2.2
              have hsz : sizeOf (k, v) + 1 + sizeOf ms' < n := by
                have h1 : sizeOf ((k, v) :: ms') = 1 + sizeOf (k, v) + sizeOf ms' := by simp_wf
                have h2 : sizeOf (Value.object ((k, v) :: ms'))
                    = 1 + sizeOf ((k, v) :: ms') := by simp_wf
                omega
              have hskip : skipFrom (P ++ (0x7B +: (encodeShippedMembers ((k, v) :: ms') ++ (0x7D +: rest))))
                  (P.size + 1) = P.size + 1 := by
                rw [skipFrom_append]
                obtain ⟨c, X, hc, hns⟩ := encodeShippedMembers_head_not_space k v ms' (0x7D +: rest)
                rw [hc, skipFrom_one_notSpace (b := 0x7B) hns]
              refine ValueAt.object (m := .strict) (i := P.size) (ms := (k, v) :: ms')
                (k := P.size + 1 + (encodeShippedMembers ((k, v) :: ms')).size) ?_ ?_ ?_
              · exact JsonCodec.getElem?_open_bracket P 0x7B _
              · rw [hskip]
                rw [show P ++ (0x7B +: (encodeShippedMembers ((k, v) :: ms') ++ (0x7D +: rest)))
                      = (P ++ (0x7B +: empty)) ++
                          (encodeShippedMembers ((k, v) :: ms') ++ (0x7D +: rest)) from by
                      simp only [ByteString.append_assoc, ByteString.cons_append,
                        ByteString.empty_append]]
                refine ObjBody.members ?_ ?_
                · rw [show P.size + 1 = (P ++ (0x7B +: empty)).size from by
                      simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
                  exact ihM (k, v) ms' hsz ⟨hchars, hvv, hms⟩ (P ++ (0x7B +: empty))
                    (0x7D +: rest)
                · rw [show P.size + 1 = (P ++ (0x7B +: empty)).size from by
                      simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
                  rw [getElem?_append_add, JsonCodec.getElem?_close_after]
              · exact JsonCodec.getElem?_close_bracket P 0x7B (encodeShippedMembers ((k, v) :: ms')) 0x7D rest
      · intro v vs hs h hv P Z
        have hcases : vs = [] ∨ ∃ w ws, vs = w :: ws := by
          cases vs with
          | nil => exact Or.inl rfl
          | cons w ws => exact Or.inr ⟨w, ws, rfl⟩
        rcases hcases with rfl | ⟨w, ws, rfl⟩
        · rw [encodeShippedElems_single]
          refine Elems.last (ihV v (by omega) h P Z) (spaceAt_refl _ _)
        · have hw : Encodable w := hv.1
          have hws : elemsEncodable ws := hv.2
          have hszw : sizeOf w + 1 + sizeOf ws < n := by
            have h1 : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
            omega
          rw [show P.size + (encodeShippedElems (v :: w :: ws)).size
                = (P ++ (encodeShipped v ++ (0x2C +: empty))).size +
                    (encodeShippedElems (w :: ws)).size from by
              rw [encodeShippedElems_cons_cons]
              simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
          rw [encodeShippedElems_cons_cons]
          rw [JsonCodec.append_comma_shift]
          refine Elems.cons (i := P.size) (j1 := P.size + (encodeShipped v).size)
            (j2 := P.size + (encodeShipped v).size) ?_ (spaceAt_refl _ _) ?_ (spaceAt_refl _ _) ?_
          · rw [show (P ++ (encodeShipped v ++ (0x2C +: empty))) ++ (encodeShippedElems (w :: ws) ++ Z)
                  = P ++ (encodeShipped v ++ ((0x2C +: encodeShippedElems (w :: ws)) ++ Z)) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            exact ihV v (by omega) h P _
          · rw [show (P ++ (encodeShipped v ++ (0x2C +: empty))) ++ (encodeShippedElems (w :: ws) ++ Z)
                  = P ++ (encodeShipped v ++ (0x2C +: (encodeShippedElems (w :: ws) ++ Z))) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            rw [JsonCodec.getElem?_comma_after]
          · rw [show P.size + (encodeShipped v).size + 1
                  = (P ++ (encodeShipped v ++ (0x2C +: empty))).size from by
                simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
            exact ihE w ws hszw hw hws (P ++ (encodeShipped v ++ (0x2C +: empty))) Z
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
          rw [show P.size + (encodeShippedMembers ((k, v) :: m' :: ms')).size
                = (P ++ (encodeShippedMembers [(k, v)] ++ (0x2C +: empty))).size +
                    (encodeShippedMembers (m' :: ms')).size from by
              rw [encodeShippedMembers_cons_cons]
              simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
          rw [encodeShippedMembers_cons_cons]
          rw [JsonCodec.append_comma_shift]
          refine Members.cons (i := P.size) (j1 := P.size + (encodeShippedMembers [(k, v)]).size)
            (j2 := P.size + (encodeShippedMembers [(k, v)]).size) ?_ (spaceAt_refl _ _) ?_
            (spaceAt_refl _ _) ?_
          · rw [JsonCodec.member_prefix_shift]
            exact ihm (k, v) hszm hchars hv P _
          · rw [show (P ++ (encodeShippedMembers [(k, v)] ++ (0x2C +: empty))) ++
                  (encodeShippedMembers (m' :: ms') ++ Z)
                = P ++ (encodeShippedMembers [(k, v)] ++
                    (0x2C +: (encodeShippedMembers (m' :: ms') ++ Z))) from by
              simp only [ByteString.append_assoc, ByteString.cons_append,
                ByteString.empty_append]]
            rw [JsonCodec.getElem?_comma_after]
          · rw [show P.size + (encodeShippedMembers [(k, v)]).size + 1
                  = (P ++ (encodeShippedMembers [(k, v)] ++ (0x2C +: empty))).size from by
                simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
            exact ihM m' ms' hszms hms (P ++ (encodeShippedMembers [(k, v)] ++ (0x2C +: empty))) Z
      · intro mem hsz hchars hv P Z
        obtain ⟨k, v⟩ := mem
        have hszv : sizeOf v < n := by
          have h1 : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := by simp_wf
          omega
        rw [encodeShippedMembers_single_append]
        rw [show P.size + (encodeShippedMembers [(k, v)]).size
              = (P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: empty))))).size +
                  (encodeShipped v).size from by
            rw [show encodeShippedMembers [(k, v)] =
                0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ empty)))) from by
              simp [encodeShippedMembers, encodeShippedMembersTail]]
            simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
        refine Member.mk (cs := k) (v := v) (i := P.size)
          (j1 := P.size + (2 + (encodeCharsShipped k).size))
          (j2 := P.size + (2 + (encodeCharsShipped k).size))
          (j3 := P.size + (2 + (encodeCharsShipped k).size) + 1) ?_ ?_ ?_ ?_ ?_
        · exact stringAt_encodeShipped k hchars P (0x3A +: (encodeShipped v ++ Z))
        · exact spaceAt_refl _ _
        · exact getElem?_member_colon_shipped k v P Z
        · exact spaceAt_refl _ _
        · rw [member_value_shift_shipped]
          rw [show P.size + (2 + (encodeCharsShipped k).size) + 1
                = (P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: empty))))).size from by
              simp only [JsonCodec.size_append, ByteString.size_cons, JsonCodec.size_empty] <;> omega]
          exact ihV v hszv hv
            (P ++ (0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: empty))))) Z

/-- The canonical document derives as a strict JSON text at the top level. -/
theorem valueAt_encodeShipped (v : Value) (h : Encodable v) :
    ValueAt .strict (encodeShipped v) 0 v (encodeShipped v).size := by
  have hv := (strict_aux_shipped (sizeOf v + 1)).1 v (by omega) h empty empty
  simpa [JsonCodec.size_empty, ByteString.empty_append, ByteString.append_empty] using hv

/-- The canonical document is a strict text for its value. -/
theorem strictText_encodeShipped (v : Value) (h : Encodable v) : StrictText (encodeShipped v) v := by
  obtain ⟨c, X, hc, hns⟩ := encodeShipped_head_not_space v h
  refine ⟨0, (encodeShipped v).size, ?_, valueAt_encodeShipped v h, skipFrom_length _⟩
  rw [hc, skipFrom_zero_notSpace hns]

theorem bound_aux_shipped (n : Nat) :
    (∀ (v : Value), sizeOf v < n → Encodable v →
        v.depth ≤ (encodeShipped v).size ∧ v.tokenCount ≤ (encodeShipped v).size) ∧
    (∀ (vs : List Value), sizeOf vs < n → elemsEncodable vs →
        elemsDepth vs ≤ (encodeShippedElemsTail vs).size ∧
          elemsCount vs ≤ (encodeShippedElemsTail vs).size) ∧
    (∀ (ms : List (List Nat × Value)), sizeOf ms < n → membersEncodable ms →
        membersDepth ms ≤ (encodeShippedMembersTail ms).size ∧
          membersCount ms ≤ (encodeShippedMembersTail ms).size) := by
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
            · rw [size_encodeShipped_null]; simp [Value.tokenCount] <;> omega
        | bool b =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · cases b with
              | true => rw [size_encodeShipped_true]; simp [Value.tokenCount] <;> omega
              | false => rw [size_encodeShipped_false]; simp [Value.tokenCount] <;> omega
        | string cs =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · rw [size_encodeShipped_string]
              simp [Value.tokenCount] <;> omega
        | number lex =>
            refine ⟨?_, ?_⟩
            · simp [Value.depth]
            · rw [size_encodeShipped_number]
              have hpos : 0 < lex.size := rfcNumber_nonempty h
              show 1 ≤ lex.size
              omega
        | array es =>
            have hs : sizeOf es < n := by
              have h1 : sizeOf (Value.array es) = 1 + sizeOf es := by simp_wf
              omega
            obtain ⟨hd, ht⟩ := ihE es hs h
            refine ⟨?_, ?_⟩
            · rw [size_encodeShipped_array]
              have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
                cases es with
                | nil => exact Or.inl rfl
                | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
              rcases hcases with rfl | ⟨v, vs, rfl⟩
              · simp [Value.depth, elemsDepth, encodeShippedElems] <;> omega
              · have h3 : (encodeShippedElemsTail (v :: vs)).size
                    = 1 + (encodeShippedElems (v :: vs)).size := by
                  rw [show encodeShippedElemsTail (v :: vs) = 0x2C +: encodeShippedElems (v :: vs) from rfl,
                    ByteString.size_cons] <;> omega
                have h4 : Value.depth (.array (v :: vs)) = 1 + elemsDepth (v :: vs) := rfl
                rw [h4]; omega
            · rw [size_encodeShipped_array]
              have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
                cases es with
                | nil => exact Or.inl rfl
                | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
              rcases hcases with rfl | ⟨v, vs, rfl⟩
              · simp [Value.tokenCount, encodeShippedElems] <;> omega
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
                have hsplit : (encodeShippedElems (v :: vs)).size
                    = (encodeShipped v).size + (encodeShippedElemsTail vs).size := by
                  rw [show encodeShippedElems (v :: vs) = encodeShipped v ++ encodeShippedElemsTail vs from rfl,
                    JsonCodec.size_append]
                have htc : Value.tokenCount (.array (v :: vs))
                    = 2 + Value.tokenCount v + elemsCount vs := rfl
                rw [htc, hsplit]; omega
        | object ms =>
            have hs : sizeOf ms < n := by
              have h1 : sizeOf (Value.object ms) = 1 + sizeOf ms := by simp_wf
              omega
            obtain ⟨hd, ht⟩ := ihM ms hs h
            refine ⟨?_, ?_⟩
            · rw [size_encodeShipped_object]
              have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
                cases ms with
                | nil => exact Or.inl rfl
                | cons a b => exact Or.inr ⟨a, b, rfl⟩
              rcases hcases with rfl | ⟨m', ms', rfl⟩
              · simp [Value.depth, membersDepth, encodeShippedMembers] <;> omega
              · obtain ⟨k, v⟩ := m'
                have h3 : (encodeShippedMembersTail ((k, v) :: ms')).size
                    = 1 + (encodeShippedMembers ((k, v) :: ms')).size := by
                  rw [show encodeShippedMembersTail ((k, v) :: ms')
                      = 0x2C +: encodeShippedMembers ((k, v) :: ms') from rfl, ByteString.size_cons] <;> omega
                have h4 : Value.depth (.object ((k, v) :: ms'))
                    = 1 + membersDepth ((k, v) :: ms') := rfl
                rw [h4]; omega
            · rw [size_encodeShipped_object]
              have hcases : ms = [] ∨ ∃ m' ms', ms = m' :: ms' := by
                cases ms with
                | nil => exact Or.inl rfl
                | cons a b => exact Or.inr ⟨a, b, rfl⟩
              rcases hcases with rfl | ⟨m', ms', rfl⟩
              · simp [Value.tokenCount, encodeShippedMembers] <;> omega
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
                have hsplit : (encodeShippedMembers ((k, v) :: ms')).size
                    = (encodeCharsShipped k).size +
                        (((encodeShipped v).size + (encodeShippedMembersTail ms').size) + 1 + 1) + 1 := by
                  have e : encodeShippedMembers ((k, v) :: ms')
                      = 0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms'))))
                    := rfl
                  rw [e, ByteString.size_cons, JsonCodec.size_append, ByteString.size_cons,
                    ByteString.size_cons, JsonCodec.size_append]
                have htc : Value.tokenCount (.object ((k, v) :: ms'))
                    = 2 + (Value.tokenCount v + 2) + membersCount ms' := rfl
                rw [htc, hsplit]; omega
      · intro es hsz h
        have hcases : es = [] ∨ ∃ v vs, es = v :: vs := by
          cases es with
          | nil => exact Or.inl rfl
          | cons v vs => exact Or.inr ⟨v, vs, rfl⟩
        rcases hcases with rfl | ⟨v, vs, rfl⟩
        · simp [elemsDepth, elemsCount, encodeShippedElemsTail] <;> omega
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
          have h3 : (encodeShippedElemsTail (v :: vs)).size
              = 1 + (encodeShipped v).size + (encodeShippedElemsTail vs).size := by
            rw [show encodeShippedElemsTail (v :: vs) = 0x2C +: (encodeShipped v ++ encodeShippedElemsTail vs)
              from rfl, ByteString.size_cons, JsonCodec.size_append] <;> omega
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
        · simp [membersDepth, membersCount, encodeShippedMembersTail] <;> omega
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
          have h3 : (encodeShippedMembersTail ((k, v) :: ms')).size
              = 1 + (encodeShippedMembers ((k, v) :: ms')).size := by
            rw [show encodeShippedMembersTail ((k, v) :: ms')
              = 0x2C +: encodeShippedMembers ((k, v) :: ms') from rfl, ByteString.size_cons]
            omega
          have hsplit : (encodeShippedMembers ((k, v) :: ms')).size
              = (encodeCharsShipped k).size +
                  (((encodeShipped v).size + (encodeShippedMembersTail ms').size) + 1 + 1) + 1 := by
            have e : encodeShippedMembers ((k, v) :: ms')
                = 0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +: (encodeShipped v ++ encodeShippedMembersTail ms')))) := rfl
            rw [e, ByteString.size_cons, JsonCodec.size_append, ByteString.size_cons,
              ByteString.size_cons, JsonCodec.size_append]
          refine ⟨?_, ?_⟩
          · have h4 : membersDepth ((k, v) :: ms') = max (Value.depth v) (membersDepth ms') := rfl
            rw [h4, h3, hsplit]; omega
          · have h4 : membersCount ((k, v) :: ms') = Value.tokenCount v + 3 + membersCount ms' := rfl
            rw [h4, h3, hsplit]; omega

/-- The nesting depth of an encodable value fits the encodeShippedd length. -/
theorem encodeShipped_depth_le_length (v : Value) (h : Encodable v) : v.depth ≤ (encodeShipped v).length :=
  (bound_aux_shipped (sizeOf v + 1)).1 v (by omega) h |>.1

/-- The token count fits the encodeShippedd length. -/
theorem encodeShipped_tokenCount_le_length (v : Value) (h : Encodable v) :
    v.tokenCount ≤ (encodeShipped v).length :=
  (bound_aux_shipped (sizeOf v + 1)).1 v (by omega) h |>.2

/-- The shipped document is valid for its value. -/
theorem encodeShipped_valid (v : Value) (h : Encodable v) :
    ValidDocument (encodeShipped v) v :=
  (valid_iff_strict (encodeShipped v) v).mpr (strictText_encodeShipped v h)

/-- Decoding a shipped document returns its encodable value. -/
theorem decode_encodeShipped (v : Value) (h : Encodable v) :
    decode (encodeShipped v) = some v := by
  obtain ⟨t, hok, -, hdec⟩ :=
    parseRef_complete
      ({ maxInput := (encodeShipped v).length, maxDepth := (encodeShipped v).length,
         maxTokens := (encodeShipped v).length } : Limits)
      (encodeShipped v) v (encodeShipped_valid v h) (Nat.le_refl _) (encodeShipped_depth_le_length v h)
      (encodeShipped_tokenCount_le_length v h)
  simp only [decode, hok]
  exact hdec

end S12

/-! #### S3 -/

/-- S3: the D11 byte-level bridge — where strings are ASCII the shipped-policy
canonical form is E2's canonical form. -/
theorem canonicalShipped_eq_canonical_of_ascii (b : Bytes) (v : Value)
    (hd : JsonCodec.decode b = some v) (ha : AsciiStrings v) :
    canonicalShipped b = JsonCodec.canonical b := by
  unfold canonicalShipped JsonCodec.canonical
  rw [hd]
  exact encodeShipped_eq_encode v ha


/-- A successful reference decode is a valid document for the value it returns. -/
theorem decode_valid_document (bs : Bytes) (v : Value)
    (h : JsonCodec.decode bs = some v) : ValidDocument bs v := by
  unfold JsonCodec.decode at h
  split at h
  · rename_i t hparse
    obtain ⟨v', hdec, -, hval⟩ := decodeTape_correct _ bs t hparse
    rw [hdec] at h
    injection h with hv
    subst hv
    exact hval
  · exact absurd h (by simp)

/-- A strict derivation's value is encodable.  The induction is on `sizeOf`, not on
the mutual derivation: the element and member lists recurse with an explicit size
bound, so no elimination over `ValueAt`'s dependent indices is needed. -/
theorem encodable_of_valueAt_strict (n : Nat) :
    ∀ (v : Value), sizeOf v < n → ∀ (bs : Bytes) (i j : Nat),
      ValueAt .strict bs i v j → Encodable v := by
  induction n with
  | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
    intro v hv bs i j h
    cases v with
    | null => trivial
    | bool b => trivial
    | string cs =>
        cases h with
        | string hs => exact stringAt_strict_policy hs
    | number lex =>
        cases h with
        | number hn => exact hn.2
    | array es =>
        have hsize : sizeOf es < n := by
          have h1 : sizeOf (Value.array es) = 1 + sizeOf es := by simp_wf
          omega
        cases h with
        | array hl hb hr =>
            have aux : ∀ (vs : List Value), sizeOf vs ≤ sizeOf es →
                ∀ (i k : Nat), Elems .strict bs i vs k → elemsEncodable vs := by
              intro vs
              induction vs with
              | nil => intro hle i k he; exact True.intro
              | cons w ws ihws =>
                  intro hle i k he
                  cases he with
                  | last hv hw =>
                      have hlt : sizeOf w < sizeOf ([w] : List Value) := by simp_wf; omega
                      have hwlt : sizeOf w < n := by omega
                      exact ⟨ih w hwlt bs i _ hv, True.intro⟩
                  | cons hv hw1 hc hw2 hr =>
                      have hcons : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
                      have hwlt : sizeOf w < n := by omega
                      have hle' : sizeOf ws ≤ sizeOf es := by omega
                      exact ⟨ih w hwlt bs i _ hv, ihws hle' _ _ hr⟩
            cases hb with
            | empty hclose => exact True.intro
            | elems he hclose =>
                exact aux es (by omega) _ _ he
    | object ms =>
        have hsize : sizeOf ms < n := by
          have h1 : sizeOf (Value.object ms) = 1 + sizeOf ms := by simp_wf
          omega
        cases h with
        | object hl hb hr =>
            have auxMem : ∀ (mem : List Nat × Value), sizeOf mem ≤ sizeOf ms →
                ∀ (i j : Nat), Member .strict bs i mem j →
                ((∀ c ∈ mem.1, CharAllowed c) ∧ Encodable mem.2) := by
              intro mem hmem i j hm
              obtain ⟨k, v⟩ := mem
              cases hm with
              | mk hk hw1 hc hw2 hv =>
                  have hv' : sizeOf v < n := by
                    have h2 : sizeOf v < sizeOf ((k, v) : List Nat × Value) := by simp_wf; omega
                    omega
                  exact ⟨stringAt_strict_policy hk, ih v hv' bs _ _ hv⟩
            have auxMs : ∀ (ms' : List (List Nat × Value)), sizeOf ms' ≤ sizeOf ms →
                ∀ (i k : Nat), Members .strict bs i ms' k → membersEncodable ms' := by
              intro ms'
              induction ms' with
              | nil => intro hle i k hm; exact True.intro
              | cons mem rest ihrest =>
                  intro hle i k hm
                  cases hm with
                  | last hmem hw =>
                      have hlt : sizeOf mem < sizeOf ([mem] : List (List Nat × Value)) := by
                        simp_wf; omega
                      have hmem' : sizeOf mem ≤ sizeOf ms := by omega
                      have h' := auxMem mem hmem' i _ hmem
                      exact ⟨h'.1, h'.2, True.intro⟩
                  | cons hmem hw1 hc hw2 hr =>
                      have hcons : sizeOf (mem :: rest) = 1 + sizeOf mem + sizeOf rest := by
                        simp_wf
                      have hmem' : sizeOf mem ≤ sizeOf ms := by omega
                      have hle' : sizeOf rest ≤ sizeOf ms := by omega
                      have h' := auxMem mem hmem' i _ hmem
                      exact ⟨h'.1, h'.2, ihrest hle' _ _ hr⟩
            cases hb with
            | empty hclose => exact True.intro
            | members hm hclose =>
                exact auxMs ms (by omega) _ _ hm

/-- A decodable document's value is encodable. -/
theorem encodable_of_decode (bs : Bytes) (v : Value)
    (h : JsonCodec.decode bs = some v) : Encodable v := by
  obtain ⟨hrfc, hpol⟩ := decode_valid_document bs v h
  obtain ⟨i, j, -, hva, -⟩ := hrfc
  exact encodable_of_valueAt_strict (sizeOf v + 1) v (by omega) bs i j
    (valueAt_rfc_strict bs i v j hva hpol)

/-- S4: canonicalisation is idempotent under the shipped policy. -/
theorem canonicalShipped_stable (b : Bytes) (hb : EncodableBytes b) :
    canonicalShipped (canonicalShipped b) = canonicalShipped b := by
  obtain ⟨v, hv⟩ := hb
  have henc : Encodable v := encodable_of_decode b v hv
  have hdec : JsonCodec.decode (encodeShipped v) = some v :=
    S12.decode_encodeShipped v henc
  unfold canonicalShipped
  simp only [hv, hdec]

/-! ### Refusals -/

namespace S56

/-! ### Containers -/

/-- The node kinds the walk opens (and so charges depth for). -/
def IsContainerObj : Obj → Prop
  | .list _ => True
  | .dict _ => True
  | _ => False

/-- A heap index holding a container node. -/
def Heap.IsContainer (h : Heap) (u : Nat) : Prop :=
  ∃ o, h.get? u = some o ∧ IsContainerObj o

theorem isContainer_iff {h : Heap} {u : Nat} {o : Obj} (hg : h.get? u = some o) :
    Heap.IsContainer h u ↔ IsContainerObj o := by
  constructor
  · rintro ⟨o', hg', hc⟩
    rw [hg] at hg'
    injection hg' with h
    rw [h]
    exact hc
  · intro hc
    exact ⟨o, hg, hc⟩

theorem isContainer_of_list {h : Heap} {u : Nat} {refs : List Nat}
    (hg : h.get? u = some (.list refs)) : Heap.IsContainer h u :=
  ⟨_, hg, trivial⟩

theorem isContainer_of_dict {h : Heap} {u : Nat} {ms : List (Nat × Nat)}
    (hg : h.get? u = some (.dict ms)) : Heap.IsContainer h u :=
  ⟨_, hg, trivial⟩

/-! ### Counted reachability

`Heap.ReachesN h n r t` is `Heap.Reaches` with the number of container steps
recorded, which is what the depth budget counts. -/

inductive Heap.ReachesN (h : Heap) : Nat → Nat → Nat → Prop
  | refl (r : Nat) : Heap.ReachesN h 0 r r
  | list {n r c t : Nat} {refs : List Nat} :
      h.get? r = some (.list refs) → c ∈ refs → Heap.ReachesN h n c t →
      Heap.ReachesN h (n + 1) r t
  | dict {n r c t : Nat} {ms : List (Nat × Nat)} :
      h.get? r = some (.dict ms) → c ∈ ms.map (·.2) → Heap.ReachesN h n c t →
      Heap.ReachesN h (n + 1) r t

theorem reachesN_zero_inv {h : Heap} {r t : Nat} (hp : Heap.ReachesN h 0 r t) : r = t := by
  cases hp
  rfl

theorem reachesN_step_inv {h : Heap} {n r t : Nat} (hp : Heap.ReachesN h (n+1) r t) :
    (∃ refs c, h.get? r = some (.list refs) ∧ c ∈ refs ∧ Heap.ReachesN h n c t) ∨
    (∃ ms c, h.get? r = some (.dict ms) ∧ c ∈ ms.map (·.2) ∧ Heap.ReachesN h n c t) := by
  cases hp with
  | list hg hmem hr => exact Or.inl ⟨_, _, hg, hmem, hr⟩
  | dict hg hmem hr => exact Or.inr ⟨_, _, hg, hmem, hr⟩

theorem reachesN_prefix {h : Heap} {n r t : Nat} (hp : Heap.ReachesN h n r t) :
    ∀ m, m ≤ n → ∃ u, Heap.ReachesN h m r u := by
  induction hp with
  | refl r' =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨r', Heap.ReachesN.refl r'⟩
  | list hg hmem hr ih =>
      intro m hm
      cases m with
      | zero => exact ⟨_, Heap.ReachesN.refl _⟩
      | succ m' =>
          obtain ⟨u, hu⟩ := ih m' (by omega)
          exact ⟨u, Heap.ReachesN.list hg hmem hu⟩
  | dict hg hmem hr ih =>
      intro m hm
      cases m with
      | zero => exact ⟨_, Heap.ReachesN.refl _⟩
      | succ m' =>
          obtain ⟨u, hu⟩ := ih m' (by omega)
          exact ⟨u, Heap.ReachesN.dict hg hmem hu⟩

theorem reachesN_container_at {h : Heap} {n r t : Nat} (hp : Heap.ReachesN h n r t) :
    ∀ m, m < n → ∃ u, Heap.ReachesN h m r u ∧ Heap.IsContainer h u := by
  induction hp with
  | refl r' =>
      intro m hm
      omega
  | list hg hmem hr ih =>
      intro m hm
      cases m with
      | zero => exact ⟨_, Heap.ReachesN.refl _, isContainer_of_list hg⟩
      | succ m' =>
          obtain ⟨u, hu, hc⟩ := ih m' (by omega)
          exact ⟨u, Heap.ReachesN.list hg hmem hu, hc⟩
  | dict hg hmem hr ih =>
      intro m hm
      cases m with
      | zero => exact ⟨_, Heap.ReachesN.refl _, isContainer_of_dict hg⟩
      | succ m' =>
          obtain ⟨u, hu, hc⟩ := ih m' (by omega)
          exact ⟨u, Heap.ReachesN.dict hg hmem hu, hc⟩

theorem reachesN_trans {h : Heap} {n m a b c : Nat}
    (h1 : Heap.ReachesN h n a b) (h2 : Heap.ReachesN h m b c) :
    Heap.ReachesN h (n + m) a c := by
  induction h1 with
  | refl a' =>
      simpa using h2
  | list hg hmem hr ih =>
      have := Heap.ReachesN.list hg hmem (ih h2)
      simpa [Nat.succ_add, Nat.add_assoc] using this
  | dict hg hmem hr ih =>
      have := Heap.ReachesN.dict hg hmem (ih h2)
      simpa [Nat.succ_add, Nat.add_assoc] using this

theorem reaches_toReachesN {h : Heap} {r t : Nat} (hp : Heap.Reaches h r t) :
    ∃ n, Heap.ReachesN h n r t := by
  induction hp with
  | refl r' => exact ⟨0, Heap.ReachesN.refl r'⟩
  | list hg hmem hr ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Heap.ReachesN.list hg hmem hn⟩
  | dict hg hmem hr ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Heap.ReachesN.dict hg hmem hn⟩

/-- A cycle puts a container exactly 1024 container steps below the root. -/
theorem cyclic_container_at_1024 {h : Heap} {root : Nat} (hc : Heap.Cyclic h root) :
    ∃ u, Heap.ReachesN h 1024 root u ∧ Heap.IsContainer h u := by
  rcases hc with ⟨r, refs, hreach, hnode, c, hmem, hback⟩ |
    ⟨r, ms, hreach, hnode, c, hmem, hback⟩
  · obtain ⟨n1, p1⟩ := reaches_toReachesN hreach
    obtain ⟨n2, p2⟩ := reaches_toReachesN hback
    have e : Heap.ReachesN h 1 r c := Heap.ReachesN.list hnode hmem (Heap.ReachesN.refl c)
    have loop : Heap.ReachesN h (1 + n2) r r := reachesN_trans e p2
    have iter : ∀ k : Nat, Heap.ReachesN h (n1 + k * (1 + n2)) root r := by
      intro k
      induction k with
      | zero => simpa using p1
      | succ k ih =>
          have hstep : Heap.ReachesN h (n1 + k * (1 + n2) + (1 + n2)) root r :=
            reachesN_trans ih loop
          simpa [Nat.succ_mul, Nat.add_assoc] using hstep
    have big := iter 1025
    have hlt : 1024 < n1 + 1025 * (1 + n2) := by omega
    exact reachesN_container_at big 1024 hlt
  · obtain ⟨n1, p1⟩ := reaches_toReachesN hreach
    obtain ⟨n2, p2⟩ := reaches_toReachesN hback
    have e : Heap.ReachesN h 1 r c := Heap.ReachesN.dict hnode hmem (Heap.ReachesN.refl c)
    have loop : Heap.ReachesN h (1 + n2) r r := reachesN_trans e p2
    have iter : ∀ k : Nat, Heap.ReachesN h (n1 + k * (1 + n2)) root r := by
      intro k
      induction k with
      | zero => simpa using p1
      | succ k ih =>
          have hstep : Heap.ReachesN h (n1 + k * (1 + n2) + (1 + n2)) root r :=
            reachesN_trans ih loop
          simpa [Nat.succ_mul, Nat.add_assoc] using hstep
    have big := iter 1025
    have hlt : 1024 < n1 + 1025 * (1 + n2) := by omega
    exact reachesN_container_at big 1024 hlt

/-! ### `Except` plumbing -/

theorem except_bind_error {ε α β : Type} (e : ε) (f : α → Except ε β) :
    Except.bind (Except.error e) f = Except.error e := rfl

theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    Except.bind (Except.ok a) f = f a := rfl

theorem ok_bind_inv {α β : Type} {x : Except DumpsError α}
    {f : α → Except DumpsError β} {b : β}
    (h : Except.bind x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e =>
      have h' : Except.bind (Except.error e) f = Except.error e := rfl
      rw [h'] at h
      cases h
  | ok a =>
      have h' : Except.bind (Except.ok a) f = f a := rfl
      rw [h'] at h
      exact ⟨a, rfl, h⟩

theorem encodeItems_singleton_error (item : Nat → Except DumpsError Bytes) (ind : Bool)
    (w c : Nat) (e : DumpsError) (hitem : item c = .error e) :
    encodeItems item ind w [c] = .error e := by
  simp [encodeItems, hitem]
  rfl

theorem encodeArrayBody_singleton_error (item : Nat → Except DumpsError Bytes) (ind : Bool)
    (d c : Nat) (e : DumpsError)
    (hi : encodeItems item ind (2 * d) [c] = .error e) :
    encodeArrayBody item ind d [c] = .error e := by
  simp [encodeArrayBody, hi]

/-! ### Successful walks open every member -/

theorem encodeItemsTail_ok (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (refs : List Nat) (bs : Bytes), encodeItemsTail item ind w refs = .ok bs →
      ∀ c ∈ refs, ∃ bs', item c = .ok bs' := by
  intro refs
  induction refs with
  | nil =>
      intro bs hok c hc
      cases hc
  | cons r rs ih =>
      intro bs hok c hc
      rw [encodeItemsTail] at hok
      obtain ⟨v, hv, hrest⟩ := ok_bind_inv hok
      obtain ⟨rest, htail, _⟩ := ok_bind_inv hrest
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨v, hv⟩
      · exact ih rest htail c hc

theorem encodeItems_ok (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (refs : List Nat) (bs : Bytes), encodeItems item ind w refs = .ok bs →
      ∀ c ∈ refs, ∃ bs', item c = .ok bs' := by
  intro refs
  induction refs with
  | nil =>
      intro bs hok c hc
      cases hc
  | cons r rs ih =>
      intro bs hok c hc
      rw [encodeItems] at hok
      obtain ⟨v, hv, hrest⟩ := ok_bind_inv hok
      obtain ⟨rest, htail, _⟩ := ok_bind_inv hrest
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨v, hv⟩
      · exact encodeItemsTail_ok item ind w rs rest htail c hc

theorem encodeArrayBody_ok (item : Nat → Except DumpsError Bytes) (ind : Bool) (d : Nat) :
    ∀ (refs : List Nat) (bs : Bytes), encodeArrayBody item ind d refs = .ok bs →
      ∀ c ∈ refs, ∃ bs', item c = .ok bs' := by
  intro refs
  cases refs with
  | nil =>
      intro bs hok c hc
      cases hc
  | cons r rs =>
      intro bs hok c hc
      rw [encodeArrayBody] at hok
      cases hi : encodeItems item ind (2 * d) (r :: rs) with
      | error e =>
          rw [hi] at hok
          exact absurd hok (by simp)
      | ok body =>
          exact encodeItems_ok item ind (2 * d) (r :: rs) body hi c hc

theorem encodeMembersPlainTail_ok (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (ms : List (Nat × Nat)) (bs : Bytes),
      encodeMembersPlainTail r o h item ind w ms = .ok bs →
      ∀ (k v : Nat), (k, v) ∈ ms → ∃ bs', item v = .ok bs' := by
  intro ms
  induction ms with
  | nil =>
      intro bs hok k v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok k v hm
      obtain ⟨k0, v0⟩ := hd
      rw [encodeMembersPlainTail] at hok
      obtain ⟨body, hk, hrest⟩ := ok_bind_inv hok
      obtain ⟨val, hv, hrest2⟩ := ok_bind_inv hrest
      obtain ⟨tail, ht, _⟩ := ok_bind_inv hrest2
      rcases List.mem_cons.1 hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := heq
        exact ⟨val, hv⟩
      · exact ih tail ht k v hm

theorem encodeMembersPlain_ok (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (ms : List (Nat × Nat)) (bs : Bytes),
      encodeMembersPlain r o h item ind w ms = .ok bs →
      ∀ (k v : Nat), (k, v) ∈ ms → ∃ bs', item v = .ok bs' := by
  intro ms
  induction ms with
  | nil =>
      intro bs hok k v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok k v hm
      obtain ⟨k0, v0⟩ := hd
      rw [encodeMembersPlain] at hok
      obtain ⟨body, hk, hrest⟩ := ok_bind_inv hok
      obtain ⟨val, hv, hrest2⟩ := ok_bind_inv hrest
      obtain ⟨tail, ht, _⟩ := ok_bind_inv hrest2
      rcases List.mem_cons.1 hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := heq
        exact ⟨val, hv⟩
      · exact encodeMembersPlainTail_ok r o h item ind w rest tail ht k v hm

theorem encodeMembersSortedTail_ok (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (pairs : List (Bytes × Nat)) (bs : Bytes),
      encodeMembersSortedTail r o h item ind w pairs = .ok bs →
      ∀ (body : Bytes) (v : Nat), (body, v) ∈ pairs → ∃ bs', item v = .ok bs' := by
  intro pairs
  induction pairs with
  | nil =>
      intro bs hok body v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok body v hm
      obtain ⟨b0, v0⟩ := hd
      rw [encodeMembersSortedTail] at hok
      obtain ⟨val, hv, hrest⟩ := ok_bind_inv hok
      obtain ⟨tail, ht, _⟩ := ok_bind_inv hrest
      rcases List.mem_cons.1 hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := heq
        exact ⟨val, hv⟩
      · exact ih tail ht body v hm

theorem encodeMembersSorted_ok (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (ind : Bool) (w : Nat) :
    ∀ (pairs : List (Bytes × Nat)) (bs : Bytes),
      encodeMembersSorted r o h item ind w pairs = .ok bs →
      ∀ (body : Bytes) (v : Nat), (body, v) ∈ pairs → ∃ bs', item v = .ok bs' := by
  intro pairs
  induction pairs with
  | nil =>
      intro bs hok body v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok body v hm
      obtain ⟨b0, v0⟩ := hd
      rw [encodeMembersSorted] at hok
      obtain ⟨val, hv, hrest⟩ := ok_bind_inv hok
      obtain ⟨tail, ht, _⟩ := ok_bind_inv hrest
      rcases List.mem_cons.1 hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := heq
        exact ⟨val, hv⟩
      · exact encodeMembersSortedTail_ok r o h item ind w rest tail ht body v hm

theorem collectKeyBodies_ok (r : FloatRenderers) (o : Options) (h : Heap) :
    ∀ (ms : List (Nat × Nat)) (bs : List (Bytes × Nat)),
      collectKeyBodies r o h ms = .ok bs →
      ∀ (k v : Nat), (k, v) ∈ ms → ∃ body, (body, v) ∈ bs := by
  intro ms
  induction ms with
  | nil =>
      intro bs hok k v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok k v hm
      obtain ⟨k0, v0⟩ := hd
      rw [collectKeyBodies] at hok
      obtain ⟨body, hk, hrest⟩ := ok_bind_inv hok
      obtain ⟨restBodies, ht, hok2⟩ := ok_bind_inv hrest
      cases hok2
      rcases List.mem_cons.1 hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := heq
        exact ⟨body, by simp⟩
      · obtain ⟨b, hb⟩ := ih restBodies ht k v hm
        exact ⟨b, by simp [hb]⟩

theorem mem_map_snd {c : Nat} :
    ∀ (ms : List (Nat × Nat)), c ∈ ms.map (·.2) → ∃ k, (k, c) ∈ ms := by
  intro ms
  induction ms with
  | nil =>
      intro h
      cases h
  | cons hd rest ih =>
      obtain ⟨k0, v0⟩ := hd
      intro h
      have h' : c ∈ v0 :: rest.map (·.2) := by simpa using h
      rcases List.mem_cons.1 h' with h | h
      · rcases h with rfl
        exact ⟨k0, by simp⟩
      · obtain ⟨k, hk⟩ := ih h
        exact ⟨k, by simp [hk]⟩

theorem mem_insertSorted_self (z : Bytes × Nat) :
    ∀ (acc : List (Bytes × Nat)), z ∈ insertSorted z acc := by
  intro acc
  induction acc with
  | nil => simp [insertSorted]
  | cons y ys ih =>
      unfold insertSorted
      split
      · exact List.mem_cons.2 (Or.inl rfl)
      · exact List.mem_cons.2 (Or.inr ih)

theorem mem_insertSorted_of_mem {z a : Bytes × Nat} :
    ∀ (acc : List (Bytes × Nat)), a ∈ acc → a ∈ insertSorted z acc := by
  intro acc
  induction acc with
  | nil =>
      intro h
      cases h
  | cons y ys ih =>
      intro h
      unfold insertSorted
      split
      · exact List.mem_cons.2 (Or.inr h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih h))

theorem mem_foldl_insertSorted :
    ∀ (init : List (Bytes × Nat)) (xs : List (Bytes × Nat)) (a : Bytes × Nat),
      a ∈ init ∨ a ∈ xs →
      a ∈ xs.foldl (fun acc x => insertSorted x acc) init := by
  intro init xs
  induction xs generalizing init with
  | nil =>
      intro a h
      simpa using h
  | cons y ys ih =>
      intro a h
      simp only [List.foldl]
      apply ih
      rcases h with h | h
      · exact Or.inl (mem_insertSorted_of_mem init h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (mem_insertSorted_self _ _)
        · exact Or.inr h

theorem mem_sortBodies {a : Bytes × Nat} (xs : List (Bytes × Nat)) (h : a ∈ xs) :
    a ∈ sortBodies xs := by
  simp only [sortBodies]
  exact mem_foldl_insertSorted [] xs a (Or.inr h)

theorem encodeDictBody_ok (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (ind : Bool) (d : Nat) :
    ∀ (ms : List (Nat × Nat)) (bs : Bytes),
      encodeDictBody r o h item ind d ms = .ok bs →
      ∀ (k v : Nat), (k, v) ∈ ms → ∃ bs', item v = .ok bs' := by
  intro ms
  induction ms with
  | nil =>
      intro bs hok k v hm
      cases hm
  | cons hd rest ih =>
      intro bs hok k v hm
      obtain ⟨k0, v0⟩ := hd
      rw [encodeDictBody] at hok
      by_cases hs : o.sortKeys
      · rw [if_pos hs] at hok
        cases hck : collectKeyBodies r o h ((k0, v0) :: rest) with
        | error e =>
            rw [hck] at hok
            exact absurd hok (by simp)
        | ok bodies =>
            rw [hck] at hok
            cases hms : encodeMembersSorted r o h item ind (2 * d) (sortBodies bodies) with
            | error e =>
                simp only [hms] at hok
                exact absurd hok (by simp)
            | ok b =>
                obtain ⟨body, hbody⟩ :=
                  collectKeyBodies_ok r o h ((k0, v0) :: rest) bodies hck k v hm
                exact encodeMembersSorted_ok r o h item ind (2 * d) (sortBodies bodies) b hms
                  body v (mem_sortBodies bodies hbody)
      · rw [if_neg hs] at hok
        cases hmp : encodeMembersPlain r o h item ind (2 * d) ((k0, v0) :: rest) with
        | error e =>
            rw [hmp] at hok
            exact absurd hok (by simp)
        | ok b =>
            exact encodeMembersPlain_ok r o h item ind (2 * d) ((k0, v0) :: rest) b hmp k v hm

/-! ### S5: a successful walk opens no container at its budget -/

theorem encodeRef_ok_no_container (r : FloatRenderers) (o : Options) (h : Heap) :
    ∀ (b : Nat) (A : List Nat) (ref : Nat) (bs : Bytes),
      encodeRef r o h b A ref = .ok bs →
      ∀ t, Heap.ReachesN h b ref t → ¬ Heap.IsContainer h t := by
  intro b
  induction b with
  | zero =>
      intro A ref bs hok t ht
      cases ht
      intro hc
      obtain ⟨node, hg, hncont⟩ := hc
      cases node with
      | list refs => simp [encodeRef, hg] at hok
      | dict ms => simp [encodeRef, hg] at hok
      | null => exact hncont
      | bool bb => exact hncont
      | int n => exact hncont
      | float f => exact hncont
      | str s => exact hncont
      | other tp => exact hncont
  | succ bb ih =>
      intro A ref bs hok t ht
      rcases reachesN_step_inv ht with ⟨refs, c, hgl, hcl, hr⟩ |
        ⟨ms, c, hgl, hcl, hr⟩
      · have harr : encodeArrayBody (fun c => encodeRef r o h bb (ref :: A) c) o.indent2
            (A.length + 1) refs = .ok bs := by
          simp only [encodeRef, hgl] at hok
          split at hok
          · cases hok
          · exact hok
        obtain ⟨bs', hokc⟩ := encodeArrayBody_ok (fun c => encodeRef r o h bb (ref :: A) c)
          o.indent2 (A.length + 1) refs bs harr c hcl
        exact ih (ref :: A) c bs' hokc t hr
      · have hdict : encodeDictBody r o h (fun c => encodeRef r o h bb (ref :: A) c) o.indent2
            (A.length + 1) ms = .ok bs := by
          simp only [encodeRef, hgl] at hok
          split at hok
          · cases hok
          · exact hok
        obtain ⟨k, hk⟩ := mem_map_snd ms hcl
        obtain ⟨bs', hokc⟩ := encodeDictBody_ok r o h (fun c => encodeRef r o h bb (ref :: A) c)
          o.indent2 (A.length + 1) ms bs hdict k c hk
        exact ih (ref :: A) c bs' hokc t hr

/-! ### S6 machinery: chain node lists -/

/-- The single-child list nodes of a chain, root first. -/
def ChainNodesAux : Nat → Nat → Heap → Option (List Nat)
  | 0, _, _ => some []
  | n+1, r, h =>
      match h.get? r with
      | some (.list [c]) => (ChainNodesAux n c h).map (fun l => r :: l)
      | _ => none

theorem ChainNodesAux.succ_eq {h : Heap} {n r c : Nat} (hg : h.get? r = some (.list [c])) :
    ChainNodesAux (n+1) r h = (ChainNodesAux n c h).map (fun l => r :: l) := by
  simp [ChainNodesAux, hg]

theorem listChain_aux_exists {h : Heap} :
    ∀ (n root leaf : Nat), Heap.ListChain h n root leaf →
      ∃ l, ChainNodesAux n root h = some l ∧ l.length = n := by
  intro n root leaf hc
  induction hc with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ hg htail ih =>
      rename_i n' root' child' leaf'
      obtain ⟨l, hl, hlen⟩ := ih
      refine ⟨root' :: l, ?_, ?_⟩
      · rw [ChainNodesAux.succ_eq hg, hl]
        rfl
      · simp [hlen]

theorem listChain_reaches {h : Heap} :
    ∀ (n root leaf : Nat), Heap.ListChain h n root leaf →
      ∀ (l : List Nat), ChainNodesAux n root h = some l →
        ∀ u ∈ l, Heap.Reaches h root u := by
  intro n root leaf hc
  induction hc with
  | zero =>
      intro l hl u hu
      have hnil : l = [] := by
        have h : some ([] : List Nat) = some l := by
          rw [← hl]
          rfl
        injection h with h
        exact h.symm
      subst hnil
      cases hu
  | succ hg htail ih =>
      rename_i n' root' child' leaf'
      intro l hl u hu
      rw [ChainNodesAux.succ_eq hg] at hl
      obtain ⟨l', hl', rfl⟩ : ∃ l', ChainNodesAux n' child' h = some l' ∧ l = root' :: l' := by
        cases h' : ChainNodesAux n' child' h with
        | none =>
            rw [h'] at hl
            cases hl
        | some l' =>
            rw [h'] at hl
            simp only [Option.map_some] at hl
            injection hl with hl
            exact ⟨l', rfl, hl.symm⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Heap.Reaches.refl _
      · exact Heap.Reaches.list hg (by simp) (ih l' hl' u hu)

/-- A repeated node on a list chain is a cycle. -/
theorem cyclic_of_not_nodup {h : Heap} :
    ∀ (n root leaf : Nat), Heap.ListChain h n root leaf →
      ∀ l, ChainNodesAux n root h = some l → ¬ l.Nodup → Heap.Cyclic h root := by
  intro n root leaf hc
  induction hc with
  | zero =>
      intro l hl hnd
      have hnil : l = [] := by
        have h : some ([] : List Nat) = some l := by
          rw [← hl]
          rfl
        injection h with h
        exact h.symm
      subst hnil
      exact absurd List.nodup_nil hnd
  | succ hg htail ih =>
      rename_i n' root' child' leaf'
      intro l hl hnd
      rw [ChainNodesAux.succ_eq hg] at hl
      obtain ⟨l', hl', rfl⟩ : ∃ l', ChainNodesAux n' child' h = some l' ∧ l = root' :: l' := by
        cases h' : ChainNodesAux n' child' h with
        | none =>
            rw [h'] at hl
            cases hl
        | some l' =>
            rw [h'] at hl
            simp only [Option.map_some] at hl
            injection hl with hl
            exact ⟨l', rfl, hl.symm⟩
      have hcases : root' ∈ l' ∨ ¬ l'.Nodup := by
        by_cases h : root' ∈ l'
        · exact Or.inl h
        · exact Or.inr (fun hnd' => hnd (List.nodup_cons.2 ⟨h, hnd'⟩))
      rcases hcases with hmem | hnd'
      · have hreach : Heap.Reaches h child' root' :=
          listChain_reaches n' child' leaf' htail l' hl' root' hmem
        exact Or.inl ⟨root', [child'], Heap.Reaches.refl root', hg, child', by simp, hreach⟩
      · have hcyc := ih l' hl' hnd'
        rcases hcyc with ⟨r', refs, hreach, hnode, c', hmem, hback⟩ |
          ⟨r', ms, hreach, hnode, c', hmem, hback⟩
        · exact Or.inl ⟨r', refs, Heap.Reaches.list hg (by simp) hreach, hnode, c', hmem, hback⟩
        · exact Or.inr ⟨r', ms, Heap.Reaches.list hg (by simp) hreach, hnode, c', hmem, hback⟩

/-- The walk follows a single-child chain and runs out of budget at its end. -/
theorem chain_walk_depth (r : FloatRenderers) (o : Options) (h : Heap) :
    ∀ (n root leaf : Nat), Heap.ListChain h n root leaf →
      ∀ (l : List Nat) (b : Nat) (A : List Nat),
        ChainNodesAux n root h = some l → b + 1 = n → l.Nodup →
        (∀ u ∈ l, u ∉ A) →
        encodeRef r o h b A root = .error .depthExceeded := by
  intro n root leaf hc
  induction hc with
  | zero =>
      intro l b A hl hb hnd hout
      omega
  | succ hg htail ih =>
      rename_i n' root' child' leaf'
      intro l b A hl hb hnd hout
      rw [ChainNodesAux.succ_eq hg] at hl
      obtain ⟨l', hl', hleq⟩ : ∃ l', ChainNodesAux n' child' h = some l' ∧ l = root' :: l' := by
        cases h' : ChainNodesAux n' child' h with
        | none =>
            rw [h'] at hl
            cases hl
        | some l' =>
            rw [h'] at hl
            simp only [Option.map_some] at hl
            injection hl with hl
            exact ⟨l', rfl, hl.symm⟩
      have hb' : b = n' := by omega
      rw [hb']
      cases n' with
      | zero =>
          simp only [encodeRef, hg]
      | succ m =>
          have hrootA : root' ∉ A := by
            have hin : root' ∈ l := by
              rw [hleq]
              exact List.mem_cons_self
            exact hout root' hin
          have hnd' : l'.Nodup := by
            rw [hleq] at hnd
            exact (List.nodup_cons.1 hnd).2
          have hnd2 : ¬ root' ∈ l' := by
            rw [hleq] at hnd
            exact (List.nodup_cons.1 hnd).1
          have hout' : ∀ u ∈ l', u ∉ root' :: A := by
            intro u hu hmem
            rcases List.mem_cons.1 hmem with h | h
            · rw [h] at hu
              exact hnd2 hu
            · have hu' : u ∈ l := by
                rw [hleq]
                exact List.mem_cons_of_mem root' hu
              exact hout u hu' h
          have hih := ih l' m (root' :: A) hl' (by omega) hnd' hout'
          have hi' : encodeItems (fun c => encodeRef r o h m (root' :: A) c) o.indent2
              (2 * (A.length + 1)) [child'] = .error .depthExceeded :=
            encodeItems_singleton_error _ _ _ _ _ hih
          have hab : encodeArrayBody (fun c => encodeRef r o h m (root' :: A) c) o.indent2
              (A.length + 1) [child'] = .error .depthExceeded :=
            encodeArrayBody_singleton_error _ _ _ _ _ hi'
          simp only [encodeRef, hg]
          rw [if_neg hrootA]
          exact hab

end S56


/-- S5: a cyclic document never produces bytes. -/
theorem dumps_no_success_on_cycle (r : FloatRenderers) (o : Options) (h : Heap)
    (root : Nat) (hw : h.WellFormed) (hc : Heap.Cyclic h root) :
    ¬ ∃ bs, encodeGraph r o h root = .ok bs := by
  rintro ⟨bs, hok⟩
  have href : ∃ bs', encodeRef r o h 1024 [] root = .ok bs' := by
    cases he : encodeRef r o h 1024 [] root with
    | error e =>
        simp only [encodeGraph, he] at hok
        simp at hok
    | ok b => exact ⟨b, rfl⟩
  obtain ⟨bs', href'⟩ := href
  obtain ⟨u, hreach, hcont⟩ := S56.cyclic_container_at_1024 hc
  exact (S56.encodeRef_ok_no_container r o h 1024 [] root bs' href') u hreach hcont

/-- S6: the 1025-container chain is refused at the depth limit, before the cycle
scan. -/
theorem dumps_depth_refusal (r : FloatRenderers) (o : Options) (h : Heap)
    (root leaf : Nat) (hw : h.WellFormed) (hn : Heap.ListChain h 1025 root leaf)
    (hnc : ¬ Heap.Cyclic h root) :
    encodeGraph r o h root = .error .depthExceeded := by
  obtain ⟨l, hl, hlen⟩ := S56.listChain_aux_exists 1025 root leaf hn
  have hnd : l.Nodup := by
    by_cases h : l.Nodup
    · exact h
    · exact absurd (S56.cyclic_of_not_nodup 1025 root leaf hn l hl h) hnc
  have hwalk := S56.chain_walk_depth r o h 1025 root leaf hn l 1024 [] hl (by omega) hnd (by simp)
  simp only [encodeGraph, hwalk]

/-- S7: a non-string key without `OPT_NON_STR_KEYS` is refused with the offending
type name, before any value write. -/
theorem dumps_key_refusal (r : FloatRenderers) (o : Options) (h : Heap)
    (ref : Nat) (t : String) (hg : h.get? ref = some (.other t))
    (ho : o.nonStrKeys = false) :
    keyBody r o h ref = .error (.nonStringKey t) := by
  simp [keyBody, hg, ho, Obj.typeName]


/-- The universal shortest-text companion is false: `0` denotes zero in one byte,
while the short form `0e0` is three bytes.  S8 does not use this predicate. -/
theorem float_shortest_zero_false :
    ¬ FloatShortest (shortFormBytes false 0 0) (0.0) := by
  intro h
  have h0 : DecimalModel (literal [0x30]) (0.0) := by
    unfold DecimalModel
    rw [show parseDecimal? (literal [0x30]) = some (false, 0, 0) by decide]
    decide
  have hlen := h (literal [0x30]) h0
  simp [shortFormBytes, decimalDigits, decimalDigitList] at hlen

/-! ### The S8 float interface

The unconditional `float_value_roundtrip` rests on the five `Float.Model` facts
established in `Zjson.Python.FloatGlue`: the canonical `pack`/`unpack` inverse,
its consequences for `abs` and `neg`, the `Float.ofNat` fast-path agreement with
`Float.Model.ofScientific`, and the zero-magnitude split.  The `S8` namespace below
proves every other step, realizes `FloatModelGlue` as `float_model_glue`, and states
both the conditional `float_value_roundtrip_of_glue` and the unconditional
`float_value_roundtrip`. -/

namespace S8

/-! ## Part 1: byte-level parse facts for the short-form text -/

theorem data_toList_append (a b : Bytes) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [← ByteString.toList_eq_data_toList (a ++ b), ByteString.toList_append,
    ByteString.toList_eq_data_toList a, ByteString.toList_eq_data_toList b]

theorem ofNat_char_digit_bounds (c : Char) (h : c.isDigit = true) :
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

theorem decimalDigitList_digit (m : Nat) :
    ∀ b ∈ decimalDigitList m, 0x30 ≤ b ∧ b ≤ 0x39 := by
  intro b hb
  simp only [decimalDigitList, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  exact ofNat_char_digit_bounds c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

theorem decimalDigitList_ne_nil (m : Nat) : decimalDigitList m ≠ [] := by
  simp [decimalDigitList]

theorem decimalDigitList_no_byte (m : Nat) {x : UInt8} (hx : x ∈ decimalDigitList m) :
    x ≠ 0x2D ∧ x ≠ 0x2E ∧ x ≠ 0x65 ∧ x ≠ 0x45 := by
  have hb := decimalDigitList_digit m x hx
  obtain ⟨hb1, hb2⟩ := hb
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [UInt8.le_iff_toNat_le, h30] at hb1
  rw [UInt8.le_iff_toNat_le, h39] at hb2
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

/-- The `parseDigits` fold step. -/
def digitStep : Option (Nat × Nat) → UInt8 → Option (Nat × Nat) := fun acc b =>
  if 0x30 ≤ b ∧ b ≤ 0x39 then
    match acc with
    | some (v, n) => some (v * 10 + (b.toNat - 0x30), n + 1)
    | none => none
  else none

theorem parseDigits_eq_foldl (l : List UInt8) :
    parseDigits l = l.foldl digitStep (some (0, 0)) := rfl

theorem foldl_digitStep_map (l : List Char) (h : ∀ c ∈ l, c.isDigit = true)
    (v n : Nat) :
    (l.map (fun c => UInt8.ofNat c.toNat)).foldl digitStep (some (v, n))
      = some (Nat.ofDigitChars 10 l v, n + l.length) := by
  induction l generalizing v n with
  | nil => simp [Nat.ofDigitChars]
  | cons c t ih =>
    have hc : c.isDigit = true := h c (by simp)
    have ht : ∀ x ∈ t, x.isDigit = true := fun x hx => h x (by simp [hx])
    have hd := (Char.isDigit_iff_toNat (c := c)).mp hc
    obtain ⟨hd1, hd2⟩ := hd
    have h0 : '0'.toNat = 48 := by decide
    have h9 : '9'.toNat = 57 := by decide
    have hcval : c.toNat < 256 := by omega
    have hstep : digitStep (some (v, n)) (UInt8.ofNat c.toNat)
        = some (v * 10 + (c.toNat - 48), n + 1) := by
      unfold digitStep
      have hb := ofNat_char_digit_bounds c hc
      rw [if_pos hb, UInt8.toNat_ofNat_of_lt' hcval]
    rw [List.map_cons, List.foldl_cons, hstep, ih ht]
    simp only [List.length_cons, Nat.ofDigitChars_cons,
      show '0'.toNat = 48 from by decide]
    rw [Nat.mul_comm v 10]
    have hcount : (n + 1) + t.length = n + (t.length + 1) := by omega
    rw [hcount]

theorem parseDigits_decimalDigitList (m : Nat) :
    parseDigits (decimalDigitList m) = some (m, digitCount m) := by
  have hdig : ∀ c ∈ Nat.toDigits 10 m, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  rw [decimalDigitList, parseDigits_eq_foldl]
  have := foldl_digitStep_map (Nat.toDigits 10 m) hdig 0 0
  simpa [Nat.ofDigitChars_ten_toDigits, digitCount, decimalDigitList] using this

theorem digitCount_ne_zero (m : Nat) : digitCount m ≠ 0 := by
  have h : 0 < (decimalDigitList m).length := List.length_pos_iff.mpr (decimalDigitList_ne_nil m)
  simpa [digitCount] using Nat.pos_iff_ne_zero.mp h

/-! ### `breakOn` -/

theorem breakOn_append_nomatch (p : UInt8 → Bool) :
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

theorem breakOn_append_nothing (p : UInt8 → Bool) :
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

/-! ### The short-form text -/

/-- The byte list of the short form `±m e<k>`. -/
def shortFormList (negative : Bool) (m k : Nat) : List UInt8 :=
  (if negative then [0x2D] else []) ++ decimalDigitList m ++ [0x65] ++
    (if k = 0 then [0x30] else [0x2D] ++ decimalDigitList k)

theorem shortFormBytes_data_toList (negative : Bool) (m k : Nat) :
    (shortFormBytes negative m k).data.toList = shortFormList negative m k := by
  cases negative with
  | false =>
    by_cases hk : k = 0
    · subst hk
      simp [shortFormBytes, shortFormList, decimalDigits, data_toList_append,
        ByteString.data_toList_literal, ByteString.data_toList_empty, List.append_assoc]
    · simp [shortFormBytes, shortFormList, decimalDigits, data_toList_append,
        ByteString.data_toList_literal, ByteString.data_toList_empty, List.append_assoc, hk]
  | true =>
    by_cases hk : k = 0
    · subst hk
      simp [shortFormBytes, shortFormList, decimalDigits, data_toList_append,
        ByteString.data_toList_literal, ByteString.data_toList_empty, List.append_assoc]
    · simp [shortFormBytes, shortFormList, decimalDigits, data_toList_append,
        ByteString.data_toList_literal, ByteString.data_toList_empty, List.append_assoc, hk]

private theorem breakOn_notexp (m : Nat) :
    ∀ b ∈ decimalDigitList m, (fun b : UInt8 => b = 0x65 || b = 0x45) b = false := by
  intro b hb
  obtain ⟨h1, h2, h3, h4⟩ := decimalDigitList_no_byte m hb
  simp [h1, h2, h3, h4]

private theorem breakOn_notdot (m : Nat) :
    ∀ b ∈ decimalDigitList m, decide (b = 0x2E) = false := by
  intro b hb
  obtain ⟨h1, h2, h3, h4⟩ := decimalDigitList_no_byte m hb
  simp [h2]

/-- `parseDecimal?`'s leading sign match, on a list whose head is not `-`. -/
theorem parseSign_pair (a : UInt8) (rest : List UInt8) (ha : a ≠ 0x2D) :
    Zjson.Python.Dumps.parseDecimal?.match_1 (motive := fun _ => Bool × List UInt8)
        (a :: rest) (fun r => (true, r)) (fun _ => (false, a :: rest))
      = (false, a :: rest) := by
  simp [Zjson.Python.Dumps.parseDecimal?.match_1, ha]

/-- `parseDecimal?`'s leading sign match, on a list whose head is `-`. -/
theorem parseSign_pair_minus (rest : List UInt8) :
    Zjson.Python.Dumps.parseDecimal?.match_1 (motive := fun _ => Bool × List UInt8)
        (0x2D :: rest) (fun r => (true, r)) (fun _ => (false, 0x2D :: rest))
      = (true, rest) := by
  simp [Zjson.Python.Dumps.parseDecimal?.match_1]

/-- The exponent-value expression `parseDecimal?` computes for an exponent part `es`,
with the (always zero) fraction exponent substituted. -/
def parseExp (es : List UInt8) : Int :=
  match es with
  | [] => -(Int.ofNat 0)
  | 0x2D :: ds =>
      match parseDigits ds with
      | some (ev, _) => -(Int.ofNat 0) - Int.ofNat ev
      | none => -(Int.ofNat 0)
  | 0x2B :: ds =>
      match parseDigits ds with
      | some (ev, _) => -(Int.ofNat 0) + Int.ofNat ev
      | none => -(Int.ofNat 0)
  | ds =>
      match parseDigits ds with
      | some (ev, _) => -(Int.ofNat 0) + Int.ofNat ev
      | none => -(Int.ofNat 0)

/-- The unsigned parse of `digits m ++ e :: es`: the exponent is `parseExp es`. -/
theorem parseDecimal_unsigned_tail (m : Nat) (es : List UInt8) :
    parseDecimal? (literal (decimalDigitList m ++ 0x65 :: es))
      = some (false, m, parseExp es) := by
  obtain ⟨a, t, hcons⟩ := List.exists_cons_of_ne_nil (decimalDigitList_ne_nil m)
  have ha : a ≠ 0x2D := by
    have hx : a ∈ decimalDigitList m := by rw [hcons]; simp
    exact (decimalDigitList_no_byte m hx).1
  have hpre : ∀ b ∈ (a :: t), (fun b : UInt8 => b = 0x65 || b = 0x45) b = false := by
    intro b hb
    have hx : b ∈ decimalDigitList m := by rw [hcons]; exact hb
    exact breakOn_notexp m b hx
  have hpre' : ∀ b ∈ (a :: t), decide (b = 0x2E) = false := by
    intro b hb
    have hx : b ∈ decimalDigitList m := by rw [hcons]; exact hb
    exact breakOn_notdot m b hx
  have hdc : digitCount m ≠ 0 := digitCount_ne_zero m
  have hlist : decimalDigitList m ++ 0x65 :: es = a :: (t ++ 0x65 :: es) := by
    rw [hcons]; rfl
  unfold parseDecimal?
  dsimp only [ByteString.data_toList_literal]
  rw [hlist]
  rw [parseSign_pair a (t ++ 0x65 :: es) ha]
  simp only [Prod.fst, Prod.snd]
  simp only [← List.cons_append]
  rw [breakOn_append_nomatch (fun b : UInt8 => b = 0x65 || b = 0x45)
    (a :: t) hpre 0x65 (by simp) es]
  rw [breakOn_append_nothing (fun b : UInt8 => b = 0x2E) (a :: t) hpre']
  simp only [Prod.fst, Prod.snd]
  rw [← hcons]
  simp [parseDigits_decimalDigitList, hdc, parseExp]
  all_goals rfl

/-- The signed parse of `-digits m ++ e :: es`: the exponent is `parseExp es`. -/
theorem parseDecimal_signed_tail (m : Nat) (es : List UInt8) :
    parseDecimal? (literal (0x2D :: (decimalDigitList m ++ 0x65 :: es)))
      = some (true, m, parseExp es) := by
  obtain ⟨a, t, hcons⟩ := List.exists_cons_of_ne_nil (decimalDigitList_ne_nil m)
  have hpre : ∀ b ∈ (a :: t), (fun b : UInt8 => b = 0x65 || b = 0x45) b = false := by
    intro b hb
    have hx : b ∈ decimalDigitList m := by rw [hcons]; exact hb
    exact breakOn_notexp m b hx
  have hpre' : ∀ b ∈ (a :: t), decide (b = 0x2E) = false := by
    intro b hb
    have hx : b ∈ decimalDigitList m := by rw [hcons]; exact hb
    exact breakOn_notdot m b hx
  have hdc : digitCount m ≠ 0 := digitCount_ne_zero m
  have hlist : decimalDigitList m ++ 0x65 :: es = a :: (t ++ 0x65 :: es) := by
    rw [hcons]; rfl
  unfold parseDecimal?
  dsimp only [ByteString.data_toList_literal]
  rw [hlist]
  rw [parseSign_pair_minus (a :: (t ++ 0x65 :: es))]
  simp only [Prod.fst, Prod.snd]
  simp only [← List.cons_append]
  rw [breakOn_append_nomatch (fun b : UInt8 => b = 0x65 || b = 0x45)
    (a :: t) hpre 0x65 (by simp) es]
  rw [breakOn_append_nothing (fun b : UInt8 => b = 0x2E) (a :: t) hpre']
  simp only [Prod.fst, Prod.snd]
  rw [← hcons]
  simp [parseDigits_decimalDigitList, hdc, parseExp]
  all_goals rfl

theorem parseExp_zero : parseExp [0x30] = 0 := by decide

theorem parseExp_minus (k : Nat) : parseExp (0x2D :: decimalDigitList k) = -(k : Int) := by
  show (match parseDigits (decimalDigitList k) with
    | some (ev, _) => -(Int.ofNat 0) - Int.ofNat ev
    | none => -(Int.ofNat 0)) = -(k : Int)
  rw [parseDigits_decimalDigitList]
  simp

theorem parseDecimal_shortFormList (negative : Bool) (m k : Nat) :
    parseDecimal? (literal (shortFormList negative m k))
      = some (negative, m, -(k : Int)) := by
  cases negative
  · by_cases hk : k = 0
    · subst hk
      simpa [shortFormList, parseExp_zero] using
        parseDecimal_unsigned_tail m [0x30]
    · simpa [shortFormList, hk, parseExp_minus k] using
        parseDecimal_unsigned_tail m (0x2D :: decimalDigitList k)
  · by_cases hk : k = 0
    · subst hk
      simpa [shortFormList, parseExp_zero] using
        parseDecimal_signed_tail m [0x30]
    · simpa [shortFormList, hk, parseExp_minus k] using
        parseDecimal_signed_tail m (0x2D :: decimalDigitList k)

theorem parseDecimal_shortFormBytes (negative : Bool) (m k : Nat) :
    parseDecimal? (shortFormBytes negative m k) = some (negative, m, -(k : Int)) := by
  have h : literal (shortFormList negative m k) = shortFormBytes negative m k := by
    rw [← shortFormBytes_data_toList]
    exact ByteString.literal_data_toList _
  rw [← h, parseDecimal_shortFormList]

/-! ### The two zero texts denote the two zeros -/

theorem decimalModel_shortForm_zero :
    DecimalModel (shortFormBytes false 0 0) (0 : Float) := by
  unfold DecimalModel
  rw [parseDecimal_shortFormBytes]
  decide

theorem decimalModel_shortForm_negZero :
    DecimalModel (shortFormBytes true 0 0) (-0.0) := by
  unfold DecimalModel
  rw [parseDecimal_shortFormBytes]
  decide

/-! ## Part 2: finite-value comparison facts

These are provable from the shipped model: `UnpackedFloat.compare` is total off `NaN`
and antisymmetric, and `lt`/`le` are its `== .lt` and `any isLE` readings. -/

/-- A finite model is not `NaN`. -/
theorem unpack_ne_nan_of_isFinite {a : Float.Model} (h : a.isFinite = true) :
    a.unpack ≠ Float.Model.UnpackedFloat.notANumber := by
  intro hx
  have h2 : a.unpack.isFinite = true := h
  rw [hx] at h2
  simp [Float.Model.UnpackedFloat.isFinite] at h2

/-- `compare` is total on finite models. -/
theorem compare_some_of_finite {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    ∃ o, a.unpack.compare b.unpack = some o := by
  cases hu : a.unpack with
  | notANumber =>
    exfalso
    have ha' := unpack_ne_nan_of_isFinite ha
    rw [hu] at ha'
    exact ha' rfl
  | infinity s1 =>
    cases hv : b.unpack with
    | notANumber =>
      exfalso
      have hb' := unpack_ne_nan_of_isFinite hb
      rw [hv] at hb'
      exact hb' rfl
    | infinity s2 => exact ⟨_, rfl⟩
    | zero s2 => cases s1 <;> exact ⟨_, rfl⟩
    | finite s2 m e h => cases s1 <;> exact ⟨_, rfl⟩
  | zero s1 =>
    cases hv : b.unpack with
    | notANumber =>
      exfalso
      have hb' := unpack_ne_nan_of_isFinite hb
      rw [hv] at hb'
      exact hb' rfl
    | infinity s2 => cases s2 <;> exact ⟨_, rfl⟩
    | zero s2 => exact ⟨_, rfl⟩
    | finite s2 m e h => cases s2 <;> exact ⟨_, rfl⟩
  | finite s1 m1 e1 h1 =>
    cases hv : b.unpack with
    | notANumber =>
      exfalso
      have hb' := unpack_ne_nan_of_isFinite hb
      rw [hv] at hb'
      exact hb' rfl
    | infinity s2 => cases s2 <;> exact ⟨_, rfl⟩
    | zero s2 => cases s1 <;> exact ⟨_, rfl⟩
    | finite s2 m2 e2 h2 => cases s1 <;> cases s2 <;> exact ⟨_, rfl⟩

/-- `Sign.compare` is antisymmetric. -/
theorem sign_compare_swap (s1 s2 : Float.Model.UnpackedFloat.Sign) :
    compare s1 s2 = (compare s2 s1).swap := by
  cases s1 <;> cases s2 <;> rfl

/-- `compare` is antisymmetric. -/
theorem compare_antisym (x y : Float.Model.UnpackedFloat) :
    x.compare y = (y.compare x).map Ordering.swap := by
  cases x with
  | notANumber => cases y <;> rfl
  | infinity s1 =>
    cases y with
    | notANumber => rfl
    | infinity s2 => exact congrArg some (sign_compare_swap s1 s2)
    | zero _ => cases s1 <;> rfl
    | finite _ _ _ _ => cases s1 <;> rfl
  | zero s1 =>
    cases y with
    | notANumber => rfl
    | infinity s2 => cases s2 <;> rfl
    | zero _ => rfl
    | finite s2 m e h => cases s2 <;> rfl
  | finite s1 m1 e1 h1 =>
    cases y with
    | notANumber => rfl
    | infinity s2 => cases s2 <;> rfl
    | zero _ => cases s1 <;> rfl
    | finite s2 m2 e2 h2 =>
      cases s1 <;> cases s2 <;>
        simp only [Float.Model.UnpackedFloat.compare] <;>
        simp [Option.map_some, Ordering.swap_then, Int.compare_swap,
          Nat.compare_swap, Ordering.swap_swap]

/-- On finite models `lt` and `le` are complementary. -/
theorem lt_le_complement {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (a.lt b = true ↔ b.le a = false) := by
  obtain ⟨o, ho⟩ := compare_some_of_finite ha hb
  have hyx : b.unpack.compare a.unpack = some o.swap := by
    rw [compare_antisym, ho]; rfl
  cases o <;>
    simp [Float.Model.lt, Float.Model.le, Float.Model.UnpackedFloat.lt,
      Float.Model.UnpackedFloat.le, ho, hyx]

/-- The `le` reading of a false `lt`. -/
theorem le_of_lt_false {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) (h : a.lt b = false) :
    b.le a = true := by
  by_cases hle : b.le a = true
  · exact hle
  · have hle' : b.le a = false := by
      cases hh : b.le a
      · rfl
      · exact absurd hh hle
    have hcontra := (lt_le_complement ha hb).mpr hle'
    rw [h] at hcontra
    exact absurd hcontra (by decide)

/-- The `lt` reading of a false `le`. -/
theorem lt_of_le_false {a b : Float.Model}
    (ha : a.isFinite = true) (hb : b.isFinite = true) (h : b.le a = false) :
    a.lt b = true :=
  (lt_le_complement ha hb).mpr h

/-! ## Part 3: the `Float.Model` facts consumed by S8

`Float.Model` ships no lemma about its operations: `UnpackedFloat`'s docstring says it
"exists solely for the purpose of supporting `Float.Model`", that "It is not a goal of
this development to ... have any direct lemmas written about it at all", and
`Pack/Lemmas.lean` says "There are only the lemmas required to write down the operations
on `Float.Model` ... There will not be any additional lemmas".  In particular the shipped
API has no round-trip between `pack` and `unpack`, no statement that `unpack` produces
correctly-rounded values, and no statement that the fast path of `Float.ofScientific`
(`m.toUInt64.toFloat * 10^e` for `m < 2^53`) agrees with `Float.Model.ofScientific m 0`.
These are exactly the facts the conditional proof below consumes; each is expected of
the model's intended semantics but is not derivable from the shipped lemma budget. -/
structure FloatModelGlue : Prop where
  /-- `abs` of a finite value is finite.  Needs `pack`/`unpack` round-trip. -/
  abs_isFinite : ∀ f : Float, Float.isFinite f = true → (Float.abs f).toModel.isFinite = true
  /-- `abs` is the identity on finite non-negative values other than `-0.0`.
  Needs `Model.pack (Model.unpack a) = a`. -/
  abs_of_nonneg : ∀ f : Float, Float.isFinite f = true → f ≠ (-0.0) → Float.lt f 0 = false →
    Float.Model.abs f.toModel = f.toModel
  /-- Negating the magnitude of a finite negative value recovers it.
  Needs `Model.unpack (Model.pack x) = x` for the correctly-rounded `x = (unpack f).abs`. -/
  neg_abs_of_neg : ∀ f : Float, Float.isFinite f = true → Float.lt f 0 = true →
    Float.Model.neg (Float.Model.abs f.toModel) = f.toModel
  /-- The model's exact decimal conversion at exponent `0` agrees with the fast-path
  `Float.ofNat m` (`m.toUInt64.toFloat * 1.0` for `m < 2^53`). -/
  ofNat_eq_ofScientific : ∀ m : Nat, (Float.ofNat m).toModel = Float.Model.ofScientific m 0
  /-- A finite value of zero magnitude is one of the two zeros. -/
  abs_eq_zero : ∀ f : Float, Float.isFinite f = true → Float.abs f = 0 →
    f = 0 ∨ f = (-0.0)

/-- The five `Float.Model` facts of `FloatModelGlue`, provided by
`Zjson.Python.FloatGlue`. -/
theorem float_model_glue : FloatModelGlue where
  abs_isFinite := Zjson.Python.FloatGlue.abs_isFinite
  abs_of_nonneg := Zjson.Python.FloatGlue.abs_of_nonneg
  neg_abs_of_neg := Zjson.Python.FloatGlue.neg_abs_of_neg
  ofNat_eq_ofScientific := Zjson.Python.FloatGlue.ofNat_eq_ofScientific
  abs_eq_zero := Zjson.Python.FloatGlue.abs_eq_zero

/-! ## Part 4: the S8 value-text law -/

/-- The least `k` carrying a `ShortRoundTrips` witness in `[1, 9]`, with minimality. -/
theorem exists_least_short (f : Float) :
    (∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m) →
    ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m ∧
      ∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m' := by
  intro hex
  obtain ⟨k₀, m₀, h1₀, h2₀, h3₀⟩ := hex
  have key : ∀ n, (∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m) →
      ∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m ∧
        ∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m' := by
    intro n
    induction n with
    | zero => rintro ⟨k, m, h1, h2, _⟩; exact absurd h2 (by omega)
    | succ n ih =>
      rintro ⟨k, m, h1, h2, h3⟩
      by_cases hlt : ∃ k m, 1 ≤ k ∧ k ≤ n ∧ ShortRoundTrips f k m
      · obtain ⟨k', m', h1', h2', h3', hmin'⟩ := ih hlt
        exact ⟨k', m', h1', Nat.le_succ_of_le h2', h3', hmin'⟩
      · have hlt' : ∀ k m, 1 ≤ k → k ≤ n → ¬ ShortRoundTrips f k m :=
          fun k m h1 h2 h3 => hlt ⟨k, m, h1, h2, h3⟩
        have hkn : ¬ (k ≤ n) := fun hle => hlt ⟨k, m, h1, hle, h3⟩
        have hk : k = n + 1 := by omega
        subst hk
        exact ⟨n + 1, m, h1, h2, h3, fun j m' hj hjlt => hlt' j m' hj (by omega)⟩
  exact key 9 ⟨k₀, m₀, h1₀, h2₀, h3₀⟩

/-! ## Part 4: deterministic short-form selection -/

set_option maxRecDepth 100000

private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  have key : ∀ N, (∃ n ≤ N, P n) →
      ∃ n ≤ N, P n ∧ ∀ m ≤ N, P m → n ≤ m := by
    intro N
    induction N with
    | zero =>
      rintro ⟨n, hn, hP⟩
      have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨0, Nat.le_refl _, hP, fun m hm _ => by omega⟩
    | succ N ih =>
      rintro ⟨n, hn, hP⟩
      by_cases hN : ∃ k ≤ N, P k
      · obtain ⟨k, hkNle, hkP, hkmin⟩ := ih hN
        refine ⟨k, by omega, hkP, ?_⟩
        intro m hm hmP
        by_cases hmN : m ≤ N
        · exact hkmin m hmN hmP
        · omega
      · have hnEq : n = N + 1 := by
          rcases Nat.lt_or_ge n (N + 1) with hlt | hge
          · have hnN : n ≤ N := by omega
            exact absurd ⟨n, hnN, hP⟩ hN
          · omega
        subst hnEq
        refine ⟨N + 1, Nat.le_refl _, hP, ?_⟩
        intro m hm hmP
        have hmN : ¬ m ≤ N := fun hm' => hN ⟨m, hm', hmP⟩
        omega
  rcases h with ⟨n, hn⟩
  obtain ⟨k, _, hkP, hkmin⟩ := key n ⟨n, Nat.le_refl n, hn⟩
  exact ⟨k, hkP, fun m hm => by
    by_cases hmle : m ≤ n
    · exact hkmin m hmle hm
    · omega⟩

theorem shortSelected_unique {f : Float} {k m m' : Nat}
    (h : ShortSelected f k m) (h' : ShortSelected f k m') : m = m' := by
  rcases h with ⟨_, _, hSR, hsel⟩
  rcases h' with ⟨_, _, hSR', hsel'⟩
  rcases hsel with ⟨hok, hmeq⟩ | ⟨hnot, hle⟩
  · rcases hsel' with ⟨hok', hmeq'⟩ | ⟨hnot', _⟩
    · rw [hmeq, hmeq']
    · exact absurd hok hnot'
  · rcases hsel' with ⟨hok', _⟩ | ⟨_, hle'⟩
    · exact absurd hok' hnot
    · exact Nat.le_antisymm (hle m' hSR') (hle' m hSR)

theorem shortSelected_exists {f : Float} {k : Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (h : ∃ m, ShortRoundTrips f k m) : ∃ m, ShortSelected f k m := by
  classical
  by_cases hok : ShortCandidateOk f k
  · have hr : ShortRoundTrips f k (shortCandidateM f k) := by
      unfold ShortRoundTrips shortCandidateM
      rcases hok with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h3, h4, h5⟩
    refine ⟨shortCandidateM f k, hk1, hk9, hr, Or.inl ⟨hok, rfl⟩⟩
  · obtain ⟨m, hm, hmin⟩ := exists_least_nat (P := fun m => ShortRoundTrips f k m) h
    exact ⟨m, hk1, hk9, hm, Or.inr ⟨hok, fun m' hm' => hmin m' hm'⟩⟩

theorem shortIntegerSelected_exists {f : Float}
    (h : ∃ m, Float.abs f = Float.ofNat m) : ∃ m, ShortIntegerSelected f m := by
  obtain ⟨m, hm, hmin⟩ :=
    exists_least_nat (P := fun m => Float.abs f = Float.ofNat m) h
  exact ⟨m, hm, fun m' hm' => hmin m' hm'⟩

theorem shortIntegerSelected_unique {f : Float} {m m' : Nat}
    (h : ShortIntegerSelected f m) (h' : ShortIntegerSelected f m') : m = m' := by
  rcases h with ⟨h1, hmin⟩
  rcases h' with ⟨h2, hmin'⟩
  exact Nat.le_antisymm (hmin m' h2) (hmin' m h1)

theorem shortSelected_at_least {f : Float}
    (h : ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m) :
    ∃ k m, ShortSelected f k m ∧
      ∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m' := by
  let P : Nat → Prop := fun k => 1 ≤ k ∧ k ≤ 9 ∧ ∃ m, ShortRoundTrips f k m
  have hex : ∃ k, P k := by
    rcases h with ⟨k, m, h1, h2, h3⟩
    exact ⟨k, h1, h2, ⟨m, h3⟩⟩
  obtain ⟨k, hkP, hkmin⟩ := exists_least_nat (P := P) hex
  rcases hkP with ⟨hk1, hk9, hm⟩
  obtain ⟨m, hsel⟩ := shortSelected_exists hk1 hk9 hm
  refine ⟨k, m, hsel, ?_⟩
  intro j m' hj1 hjlt hjSR
  have hjP : P j := ⟨hj1, by omega, ⟨m', hjSR⟩⟩
  have hkj : k ≤ j := hkmin j hjP
  omega

private theorem float_lt_false_of_le {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true)
    (h : Float.le b a = true) : Float.lt a b = false := by
  have hla : a.toModel.isFinite = true := ha
  have hlb : b.toModel.isFinite = true := hb
  have hlt : a.toModel.lt b.toModel = false := by
    cases hh : a.toModel.lt b.toModel
    · rfl
    · have hcomp := (lt_le_complement hla hlb).mp hh
      have htrue : b.toModel.le a.toModel = true := h
      rw [hcomp] at htrue
      cases htrue
  exact hlt

private theorem float_le_false_of_lt {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true)
    (h : Float.lt a b = true) : Float.le b a = false := by
  have hla : a.toModel.isFinite = true := ha
  have hlb : b.toModel.isFinite = true := hb
  have hlt : a.toModel.lt b.toModel = true := h
  exact (lt_le_complement hla hlb).mp hlt

noncomputable def shortSelector (f : Float) : Option Bytes := by
  classical
  exact
    if f = 0 then some (shortFormBytes false 0 0)
    else if f = (-0.0) then some (shortFormBytes true 0 0)
    else if hfin : Float.isFinite f = true then
      let a := Float.abs f
      if a = 0 ∨ Float.lt a 1e-9 = true ∨ Float.le 1e15 a = true then none
      else if h : ∃ m, ShortIntegerSelected f m then
        some (shortFormBytes (Float.lt f 0 = true) (Classical.choose h) 0)
      else if h : ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortSelected f k m ∧
          (∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m') then
        let k := Classical.choose h
        let m := Classical.choose (Classical.choose_spec h)
        some (shortFormBytes (Float.lt f 0 = true) m k)
      else none
    else none

private theorem ne_zero_and_negzero_of_le9 {f : Float}
    (h : Float.le 1e-9 (Float.abs f) = true) :
    f ≠ 0 ∧ f ≠ (-0.0) := by
  constructor
  · intro hf
    subst hf
    have hfalso : Float.le 1e-9 (Float.abs (0 : Float)) = false := by decide
    rw [hfalso] at h
    cases h
  · intro hf
    subst hf
    have hfalso : Float.le 1e-9 (Float.abs (-0.0 : Float)) = false := by decide
    rw [hfalso] at h
    cases h

private theorem not_range_disj {f : Float} (hfin : Float.isFinite f = true)
    (hle9 : Float.le 1e-9 (Float.abs f) = true)
    (hlt15 : Float.lt (Float.abs f) 1e15 = true) :
    ¬ (Float.abs f = 0 ∨ Float.lt (Float.abs f) 1e-9 = true ∨
        Float.le 1e15 (Float.abs f) = true) := by
  have habsfin : Float.isFinite (Float.abs f) = true := by
    simpa [Float.isFinite] using float_model_glue.abs_isFinite f hfin
  have h1e9fin : Float.isFinite (1e-9 : Float) = true := by decide
  have h1e15fin : Float.isFinite (1e15 : Float) = true := by decide
  rintro (hz | hlt | hle)
  · rw [hz] at hle9
    have hfalso : Float.le 1e-9 (0 : Float) = false := by decide
    rw [hfalso] at hle9
    cases hle9
  · have hfalse := float_lt_false_of_le habsfin h1e9fin hle9
    rw [hfalse] at hlt
    cases hlt
  · have hfalse := float_le_false_of_lt habsfin h1e15fin hlt15
    rw [hfalse] at hle
    cases hle

theorem shortSelector_satisfies_ShortFormPolicy :
    ShortFormPolicy shortSelector := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [shortSelector]
  · have hne : (-0.0 : Float) ≠ 0 := by decide
    simp [shortSelector, hne]
  · intro f hfin habs hlt
    have hf0 : f ≠ 0 := by
      intro hf; subst hf
      have hfalso : Float.abs (0 : Float) = 0 := by decide
      exact habs hfalso
    have hfneg : f ≠ (-0.0) := by
      intro hf; subst hf
      have hfalso : Float.abs (-0.0 : Float) = 0 := by decide
      exact habs hfalso
    unfold shortSelector
    rw [if_neg hf0, if_neg hfneg, dif_pos hfin]
    dsimp only
    rw [if_pos (Or.inr (Or.inl hlt))]
  · intro f hfin hle
    have hf0 : f ≠ 0 := by
      intro hf; subst hf
      have hfalso : Float.le 1e15 (Float.abs (0 : Float)) = false := by decide
      rw [hfalso] at hle
      cases hle
    have hfneg : f ≠ (-0.0) := by
      intro hf; subst hf
      have hfalso : Float.le 1e15 (Float.abs (-0.0 : Float)) = false := by decide
      rw [hfalso] at hle
      cases hle
    unfold shortSelector
    rw [if_neg hf0, if_neg hfneg, dif_pos hfin]
    dsimp only
    rw [if_pos (Or.inr (Or.inr hle))]
  · intro f m hfin hle9 hlt15 hsel
    have hne := ne_zero_and_negzero_of_le9 hle9
    have hdisj := not_range_disj hfin hle9 hlt15
    have hex : ∃ m, ShortIntegerSelected f m := ⟨m, hsel⟩
    have hchosen : Classical.choose hex = m :=
      shortIntegerSelected_unique (Classical.choose_spec hex) hsel
    unfold shortSelector
    rw [if_neg hne.1, if_neg hne.2, dif_pos hfin]
    dsimp only
    rw [if_neg hdisj, dif_pos hex, hchosen]
  · intro f k m hfin hle9 hlt15 hnof hk1 hk9 hsel hprev
    have hne := ne_zero_and_negzero_of_le9 hle9
    have hdisj := not_range_disj hfin hle9 hlt15
    have hintFalse : ¬ ∃ m, ShortIntegerSelected f m := by
      rintro ⟨m0, hm0, _⟩
      exact hnof m0 hm0
    have hpEx : ∃ k' m', 1 ≤ k' ∧ k' ≤ 9 ∧ ShortSelected f k' m' ∧
        (∀ j m', 1 ≤ j → j < k' → ¬ ShortRoundTrips f j m') :=
      ⟨k, m, hk1, hk9, hsel, hprev⟩
    let k' := Classical.choose hpEx
    let hk'spec := Classical.choose_spec hpEx
    let m' := Classical.choose hk'spec
    have hm'spec := Classical.choose_spec hk'spec
    rcases hm'spec with ⟨hk1', hk9', hsel', hprev'⟩
    have hk' : k' = k := by
      have h1 : ¬ k' < k := by
        intro hlt
        have hSR' : ShortRoundTrips f k' m' := by
          rcases hsel' with ⟨_, _, hSR, _⟩; exact hSR
        exact hprev k' m' hk1' hlt hSR'
      have h2 : ¬ k < k' := by
        intro hgt
        have hSR : ShortRoundTrips f k m := by
          rcases hsel with ⟨_, _, hSR, _⟩; exact hSR
        exact hprev' k m hk1 hgt hSR
      omega
    have hm' : m' = m := by
      subst hk'
      exact shortSelected_unique hsel' hsel
    unfold shortSelector
    rw [if_neg hne.1, if_neg hne.2, dif_pos hfin]
    dsimp only
    rw [if_neg hdisj, dif_neg hintFalse, dif_pos hpEx]
    change some (shortFormBytes (Float.lt f 0 = true) m' k') =
      some (shortFormBytes (Float.lt f 0 = true) m k)
    rw [hk', hm']
  · intro f hfin hle9 hlt15 hnof hnosr
    have hne := ne_zero_and_negzero_of_le9 hle9
    have hdisj := not_range_disj hfin hle9 hlt15
    have hintFalse : ¬ ∃ m, ShortIntegerSelected f m := by
      rintro ⟨m0, hm0, _⟩
      exact hnof m0 hm0
    have hpFalse : ¬ ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortSelected f k m ∧
        (∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m') := by
      rintro ⟨k, m, hk1, hk9, hsel, _⟩
      rcases hsel with ⟨_, _, hSR, _⟩
      exact hnosr k m hk1 hk9 hSR
    unfold shortSelector
    rw [if_neg hne.1, if_neg hne.2, dif_pos hfin]
    dsimp only
    rw [if_neg hdisj, dif_neg hintFalse, dif_neg hpFalse]

theorem shortFormPolicy_satisfiable : ∃ short : Float → Option Bytes, ShortFormPolicy short :=
  ⟨shortSelector, shortSelector_satisfies_ShortFormPolicy⟩

private theorem candidateOk_y1 :
    ShortCandidateOk (Float.ofBits 0x41607c64817d90dc) 9 := by
  have hcand : shortCandidateM (Float.ofBits 0x41607c64817d90dc) 9 = 8643364046577863 := by
    decide
  have hrang : shortCandidateRounded (Float.ofBits 0x41607c64817d90dc) 9 =
      Float.ofBits 4845509363842490567 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrang]; decide
  · rw [hrang]; decide
  · rw [hcand]; decide
  · rw [hcand]; decide
  · rw [hcand]
    unfold DecimalModel
    rw [show parseDecimal? (shortFormBytes false 8643364046577863 9) =
      some (false, 8643364046577863, -(9 : Int)) from by decide]
    show (Float.ofModel
      (Float.Model.ofScientific 8643364046577863 (-(9 : Int)))).toModel =
      (Float.abs (Float.ofBits 0x41607c64817d90dc)).toModel
    decide

theorem witness_shortSelected_y1 :
    ShortSelected (Float.ofBits 0x41607c64817d90dc) 9 8643364046577863 ∧
    ¬ ShortSelected (Float.ofBits 0x41607c64817d90dc) 9 8643364046577864 := by
  have hcand : shortCandidateM (Float.ofBits 0x41607c64817d90dc) 9 = 8643364046577863 := by
    decide
  constructor
  · refine ⟨by decide, by decide, ?_, Or.inl ⟨candidateOk_y1, ?_⟩⟩
    · unfold ShortRoundTrips
      refine ⟨by decide, by decide, ?_⟩
      unfold DecimalModel
      rw [show parseDecimal? (shortFormBytes false 8643364046577863 9) =
        some (false, 8643364046577863, -(9 : Int)) from by decide]
      show (Float.ofModel
        (Float.Model.ofScientific 8643364046577863 (-(9 : Int)))).toModel =
        (Float.abs (Float.ofBits 0x41607c64817d90dc)).toModel
      decide
    · exact hcand.symm
  · intro h
    rcases h with ⟨_, _, _, hsel⟩
    rcases hsel with ⟨hok, hmeq⟩ | ⟨hnot, _⟩
    · have : (8643364046577864 : Nat) = 8643364046577863 := by
        rw [hmeq, hcand]
      exact absurd this (by decide)
    · exact hnot candidateOk_y1

private theorem candidateOk_y2 :
    ShortCandidateOk (Float.ofBits 0x4308fa46d91453be) 1 := by
  have hcand : shortCandidateM (Float.ofBits 0x4308fa46d91453be) 1 = 8788227047123118 := by
    decide
  have hrang : shortCandidateRounded (Float.ofBits 0x4308fa46d91453be) 1 =
      Float.ofBits 4845654226843035822 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrang]; decide
  · rw [hrang]; decide
  · rw [hcand]; decide
  · rw [hcand]; decide
  · rw [hcand]
    unfold DecimalModel
    rw [show parseDecimal? (shortFormBytes false 8788227047123118 1) =
      some (false, 8788227047123118, -(1 : Int)) from by decide]
    show (Float.ofModel
      (Float.Model.ofScientific 8788227047123118 (-(1 : Int)))).toModel =
      (Float.abs (Float.ofBits 0x4308fa46d91453be)).toModel
    decide

theorem witness_shortSelected_y2 :
    ShortSelected (Float.ofBits 0x4308fa46d91453be) 1 8788227047123118 ∧
    ¬ ShortSelected (Float.ofBits 0x4308fa46d91453be) 1 8788227047123117 := by
  have hcand : shortCandidateM (Float.ofBits 0x4308fa46d91453be) 1 = 8788227047123118 := by
    decide
  constructor
  · refine ⟨by decide, by decide, ?_, Or.inl ⟨candidateOk_y2, ?_⟩⟩
    · unfold ShortRoundTrips
      refine ⟨by decide, by decide, ?_⟩
      unfold DecimalModel
      rw [show parseDecimal? (shortFormBytes false 8788227047123118 1) =
        some (false, 8788227047123118, -(1 : Int)) from by decide]
      show (Float.ofModel
        (Float.Model.ofScientific 8788227047123118 (-(1 : Int)))).toModel =
        (Float.abs (Float.ofBits 0x4308fa46d91453be)).toModel
      decide
    · exact hcand.symm
  · intro h
    rcases h with ⟨_, _, _, hsel⟩
    rcases hsel with ⟨hok, hmeq⟩ | ⟨hnot, _⟩
    · have : (8788227047123117 : Nat) = 8788227047123118 := by
        rw [hmeq, hcand]
      exact absurd this (by decide)
    · exact hnot candidateOk_y2

/-- S8's value-text law, conditional on the model facts `Float.Model` does not state
(`FloatModelGlue`). -/
theorem float_value_roundtrip_of_glue (g : FloatModelGlue) (r : FloatRenderers)
    (hp : ValueTextPolicy r) (hs : ShortFormPolicy r.shortForm) (f : Float)
    (hf : Float.isFinite f = true) (hg : DecimalModel (r.scientific f) f) :
    DecimalModel (r.valueText f) f := by
  rw [hp f hf]
  cases hsf : r.shortForm f with
  | none => simpa [hsf] using hg
  | some t =>
    -- The `±m e(-k)` text denotes `f` when the positive text denotes `|f|`.
    have text_of_mag : ∀ (m k : Nat), f ≠ (-0.0) →
        Float.Model.ofScientific m (-(k : Int)) = Float.Model.abs f.toModel →
        DecimalModel (shortFormBytes (Float.lt f 0 = true) m k) f := by
      intro m k hne hX
      cases hneg : Float.lt f 0
      · have hpos : Float.Model.ofScientific m (-(k : Int)) = f.toModel := by
          rw [hX, g.abs_of_nonneg f hf hne hneg]
        unfold DecimalModel
        rw [parseDecimal_shortFormBytes]
        show Float.Model.ofScientific m (-(k : Int)) = f.toModel
        exact hpos
      · have hneg' : Float.Model.neg (Float.Model.ofScientific m (-(k : Int))) = f.toModel := by
          rw [hX, g.neg_abs_of_neg f hf hneg]
        unfold DecimalModel
        rw [parseDecimal_shortFormBytes]
        show Float.Model.neg (Float.Model.ofScientific m (-(k : Int))) = f.toModel
        exact hneg'
    by_cases h0 : f = 0
    · subst h0
      rw [hs.1] at hsf
      injection hsf with ht
      subst ht
      exact decimalModel_shortForm_zero
    by_cases hz : f = (-0.0)
    · subst hz
      rw [hs.2.1] at hsf
      injection hsf with ht
      subst ht
      exact decimalModel_shortForm_negZero
    have habs0 : Float.abs f ≠ 0 := by
      intro h
      rcases g.abs_eq_zero f hf h with h' | h'
      · exact h0 h'
      · exact hz h'
    by_cases hsmall : Float.lt (Float.abs f) 1e-9 = true
    · rw [hs.2.2.1 f hf habs0 hsmall] at hsf
      cases hsf
    by_cases hlarge : Float.le 1e15 (Float.abs f) = true
    · rw [hs.2.2.2.1 f hf hlarge] at hsf
      cases hsf
    have h1e9fin : (1e-9 : Float).toModel.isFinite = true := by decide
    have h1e15fin : (1e15 : Float).toModel.isFinite = true := by decide
    have habsfin : (Float.abs f).toModel.isFinite = true := g.abs_isFinite f hf
    have hlt9 : Float.lt (Float.abs f) 1e-9 = false := by
      cases hh : Float.lt (Float.abs f) 1e-9
      · rfl
      · exact absurd hh hsmall
    have hle9 : Float.le 1e-9 (Float.abs f) = true :=
      le_of_lt_false habsfin h1e9fin hlt9
    have hle15 : Float.le 1e15 (Float.abs f) = false := by
      cases hh : Float.le 1e15 (Float.abs f)
      · rfl
      · exact absurd hh hlarge
    have hlt15 : Float.lt (Float.abs f) 1e15 = true :=
      lt_of_le_false habsfin h1e15fin hle15
    by_cases hint : ∃ m, Float.abs f = Float.ofNat m
    · obtain ⟨m, hselm⟩ := shortIntegerSelected_exists hint
      have hm := hselm.1
      rw [hs.2.2.2.2.1 f m hf hle9 hlt15 hselm] at hsf
      injection hsf with ht
      subst ht
      apply text_of_mag m 0 hz
      have hX : Float.Model.ofScientific m (-(0 : Int)) = Float.Model.abs f.toModel := by
        have hzero : (-(0 : Int)) = 0 := by decide
        rw [hzero, ← g.ofNat_eq_ofScientific m]
        exact (congrArg Float.toModel hm).symm
      exact hX
    · have hnof : ∀ m', Float.abs f ≠ Float.ofNat m' := fun m' h => hint ⟨m', h⟩
      by_cases hex : ∃ k m, 1 ≤ k ∧ k ≤ 9 ∧ ShortRoundTrips f k m
      · obtain ⟨k, m, h1, h2, h3, hmin⟩ := exists_least_short f hex
        obtain ⟨m', hselm⟩ := shortSelected_exists h1 h2 ⟨m, h3⟩
        rw [hs.2.2.2.2.2.1 f k m' hf hle9 hlt15 hnof h1 h2 hselm hmin] at hsf
        injection hsf with ht
        subst ht
        apply text_of_mag m' k hz
        have hSR := hselm.2.2.1
        rcases hSR with ⟨_, _, hSR⟩
        unfold DecimalModel at hSR
        rw [parseDecimal_shortFormBytes] at hSR
        exact hSR
      · have hnone : ∀ k m, 1 ≤ k → k ≤ 9 → ¬ ShortRoundTrips f k m :=
          fun k m h1 h2 h3 => hex ⟨k, m, h1, h2, h3⟩
        rw [hs.2.2.2.2.2.2 f hf hle9 hlt15 hnof hnone] at hsf
        cases hsf

/-- S8: the supplied value text denotes the value. -/
theorem float_value_roundtrip (r : FloatRenderers) (hp : ValueTextPolicy r)
    (hs : ShortFormPolicy r.shortForm) (f : Float) (hf : Float.isFinite f = true)
    (hg : DecimalModel (r.scientific f) f) :
    DecimalModel (r.valueText f) f :=
  float_value_roundtrip_of_glue float_model_glue r hp hs f hf hg

/-! ## Part 5: consistency of the glue

The glue is realized by `float_model_glue`; its fields' antecedents are also
satisfiable at concrete points that the kernel checks by reduction. -/

example : (Float.abs (-2.0)).toModel.isFinite = true := by decide

example : Float.Model.abs (2.0).toModel = (2.0).toModel := by decide

example : Float.Model.abs (0 : Float).toModel = (0 : Float).toModel := by decide

example : Float.Model.neg (Float.Model.abs (-2.0).toModel) = (-2.0).toModel := by decide

example : Float.Model.neg (Float.Model.abs (-0.5).toModel) = (-0.5).toModel := by decide

example : (Float.ofNat 2).toModel = Float.Model.ofScientific 2 0 := by decide

example : (Float.ofNat 9007199254740991).toModel
    = Float.Model.ofScientific 9007199254740991 0 := by decide

example : (-0.0 : Float).toModel = Float.Model.neg (Float.Model.ofNat 0) := by decide

example : Float.isFinite (-0.0) = true ∧ Float.abs (-0.0) = 0 := by decide

end S8

/-! ### The S2 depth counterexample

The unconditional existential round trip quantifies over every `RoundTrips` tree, but
`encodePyValue` walks with a fixed budget of 1024 containers.  The chain below is
`RoundTrips` and reaches the 1025th container at budget 0, so no bytes exist: the
unconditional statement is false.  It is refuted here and replaced by the
success-conditional `dumps_roundtrip` proved at the end of this file.
-/

def deep : Nat → PyValue
  | 0 => .none
  | n + 1 => .list [deep n]

theorem deep_len (N : Nat) : (Heap.ofValue (deep N)).1.nodes.length = N + 1 := by
  induction N with
  | zero => simp [deep, Heap.ofValue, Heap.addValue, Heap.push]
  | succ n ih => simpa [deep, Heap.ofValue, Heap.addValue, Heap.addValues, Heap.push] using ih

theorem deep_root (N : Nat) : (Heap.ofValue (deep N)).2 = N := by
  induction N with
  | zero => simp [deep, Heap.ofValue, Heap.addValue, Heap.push]
  | succ n ih => simpa [deep, Heap.ofValue, Heap.addValue, Heap.addValues, Heap.push] using deep_len n

theorem deep_heap_succ (n : Nat) :
    (Heap.ofValue (deep (n + 1))).1 =
      (Heap.ofValue (deep n)).1.push (.list [(Heap.ofValue (deep n)).2]) := by
  simp [deep, Heap.ofValue, Heap.addValue, Heap.addValues]

theorem get?_push_lt (h : Heap) (o : Obj) (i : Nat) (hi : i < h.nodes.length) :
    (h.push o).get? i = h.get? i := by
  unfold Heap.push Heap.get?
  rw [List.getElem?_append, if_pos hi]

theorem get?_push_eq (h : Heap) (o : Obj) :
    (h.push o).get? h.nodes.length = some o := by
  simp [Heap.push, Heap.get?, List.getElem?_append]

theorem get?_push_gt (h : Heap) (o : Obj) (i : Nat) (hi : h.nodes.length < i) :
    (h.push o).get? i = none := by
  simp only [Heap.push, Heap.get?, List.getElem?_append]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt hi))]
  rw [List.getElem?_eq_none]
  simp
  omega

theorem deep_get (N i : Nat) :
    (Heap.ofValue (deep N)).1.get? i =
      (if i = 0 then some (.null) else if i ≤ N then some (.list [i - 1]) else none) := by
  induction N with
  | zero =>
      have hlen : (Heap.ofValue (deep 0)).1.nodes.length = 1 := deep_len 0
      by_cases hi : i = 0
      · subst i
        simp [deep, Heap.ofValue, Heap.addValue, Heap.get?, Heap.push]
      · have hgt : (Heap.ofValue (deep 0)).1.nodes.length ≤ i := by omega
        rw [Heap.get?, List.getElem?_eq_none (by simpa [Heap.get?] using hgt)]
        simp [hi]
  | succ n ih =>
      rw [deep_heap_succ, deep_root]
      by_cases hi : i < (Heap.ofValue (deep n)).1.nodes.length
      · rw [get?_push_lt _ _ _ hi, ih]
        have hle : i ≤ n := by rw [deep_len] at hi; omega
        by_cases h0 : i = 0 <;> simp [h0, hle] <;> omega
      · by_cases heq : i = (Heap.ofValue (deep n)).1.nodes.length
        · subst i
          rw [get?_push_eq, deep_len]
          simp
        · have hgt : (Heap.ofValue (deep n)).1.nodes.length < i := by omega
          rw [get?_push_gt _ _ _ hgt]
          have hgtn : n + 1 < i := by rw [deep_len] at hgt; omega
          simp [Nat.not_le.mpr (by omega), show i ≠ 0 by omega]

theorem encodeItems_error (item : Nat → Except DumpsError Bytes) (indent : Bool)
    (width r : Nat) (rs : List Nat) (e : DumpsError) (h : item r = .error e) :
    encodeItems item indent width (r :: rs) = .error e := by
  simp only [encodeItems]
  dsimp only [Bind.bind, Except.bind]
  rw [h]

theorem deep_ref_error (N : Nat) : ∀ (b i : Nat) (anc : List Nat),
    1 ≤ i → i ≤ N → b = i - 1 → (∀ a ∈ anc, i < a) →
    encodeRef testRenderers Options.compact (Heap.ofValue (deep N)).1 b anc i =
      .error .depthExceeded := by
  intro b
  induction b with
  | zero =>
      intro i anc hi hiN hb hanc
      have hget : (Heap.ofValue (deep N)).1.get? i = some (.list [i - 1]) := by
        rw [deep_get]
        simp [show i ≠ 0 by omega, hiN]
      simp [encodeRef, hget]
  | succ b ih =>
      intro i anc hi hiN hb hanc
      have hmem : i ∉ anc := by
        intro hm
        exact absurd (hanc i hm) (by omega)
      have hget : (Heap.ofValue (deep N)).1.get? i = some (.list [i - 1]) := by
        rw [deep_get]
        simp [show i ≠ 0 by omega, hiN]
      have hchild : encodeRef testRenderers Options.compact (Heap.ofValue (deep N)).1 b
          (i :: anc) (i - 1) = .error .depthExceeded := by
        apply ih
        · omega
        · omega
        · omega
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · exact Nat.lt_trans (by omega : i - 1 < i) (hanc a ha)
      simp [encodeRef, hget, hmem, encodeArrayBody,
        encodeItems_error _ _ _ _ _ _ hchild]

theorem deep_roundtrips : ∀ n, RoundTrips (deep n) := by
  intro n
  induction n with
  | zero => simp [deep, RoundTrips, TreeOk]
  | succ n ih => simpa [deep, RoundTrips, TreeOk, treeOkList] using ih

theorem s2_depth_counterexample :
    RoundTrips (deep 1025) ∧
      encodePyValue testRenderers Options.compact (deep 1025) = .error .depthExceeded := by
  constructor
  · exact deep_roundtrips 1025
  · have h := deep_ref_error 1025 1024 1025 [] (by omega) (by omega) (by omega) (by simp)
    simp [encodePyValue, encodeGraph, deep_root, h]

/-- The witness renderer's float text is an RFC number; this is the `hv`
hypothesis at `testRenderers` used by the S2 refutation below. -/
theorem rfcNumber_one : RfcNumber (literal [0x31]) :=
  RfcNumber.pos (NumBody.plain (IntPart.lead (b := 0x31) (bs := empty)
    (by decide) (by decide) Digits0.nil))

/-- S2 is false as frozen: the 1025-deep chain is `RoundTrips`, and its walk
refuses at the fixed budget, so the promised output cannot exist. -/
theorem dumps_roundtrip_false :
    ¬ (∀ (r : FloatRenderers) (v : PyValue), RoundTrips v →
        (∀ f, Float.isFinite f = true → RfcNumber (r.valueText f)) →
        ∃ bs : Bytes, encodePyValue r Options.compact v = .ok bs ∧
          JsonCodec.decode bs = some (toJson r v)) := by
  intro h
  have hv : ∀ f, Float.isFinite f = true → RfcNumber (testRenderers.valueText f) :=
    fun f _ => by simpa [testRenderers] using rfcNumber_one
  obtain ⟨bs, hok, -⟩ := h testRenderers (deep 1025) (deep_roundtrips 1025) hv
  have herr := s2_depth_counterexample.2
  rw [herr] at hok
  cases hok


/-! ### `intText` is an RFC number

The integer half of the S1 obligation: the decimal text the walk emits at an
`.int` node is a number lexeme the reference grammar accepts. -/

/-- A byte list all of whose bytes are digits is a `*DIGIT` run. -/
theorem digits0_literal : ∀ (l : List UInt8),
    (∀ b ∈ l, IsDigitB b = true) → Digits0 (literal l)
  | [], _ => Digits0.nil
  | b :: t, h => by
      rw [ByteString.literal_cons]
      exact Digits0.more (h b (by simp))
        (digits0_literal t (fun x hx => h x (by simp [hx])))

/-- A nonzero `Nat`'s decimal expansion begins with a digit in `1`-`9`: the
leading digit's `Nat` value is between `49` and `57`. -/
theorem toDigits_head_digit : ∀ n : Nat, n ≠ 0 →
    ∃ d ds, Nat.toDigits 10 n = d :: ds ∧ 49 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hlt : n < 10
      · rw [Nat.toDigits_of_lt_base (b := 10) hlt]
        refine ⟨n.digitChar, [], rfl, ?_, ?_⟩
        · have := Nat.toNat_digitChar_of_lt_ten hlt
          omega
        · have := Nat.toNat_digitChar_of_lt_ten hlt
          omega
      · have hbase : 10 ≤ n := by omega
        rw [Nat.toDigits_of_base_le (b := 10) (by decide) hbase]
        have hdiv : n / 10 ≠ 0 := by omega
        obtain ⟨d, ds, hd, h1, h2⟩ := ih (n / 10) (by omega) hdiv
        exact ⟨d, ds ++ [Nat.digitChar (n % 10)], by rw [hd, List.cons_append], h1, h2⟩

/-- The decimal digit list of a nonzero `Nat` begins with a byte in `1`-`9`. -/
theorem decimalDigitList_head {n : Nat} (hn : n ≠ 0) :
    ∃ a t, decimalDigitList n = a :: t ∧ 0x31 ≤ a ∧ a ≤ 0x39 := by
  obtain ⟨d, ds, hd, h1, h2⟩ := toDigits_head_digit n hn
  have hdval : d.toNat < 256 := by omega
  refine ⟨UInt8.ofNat d.toNat, ds.map (fun c => UInt8.ofNat c.toNat), ?_, ?_, ?_⟩
  · simp [decimalDigitList, hd]
  · rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat_of_lt' hdval]
    have : (0x31 : UInt8).toNat = 49 := by decide
    omega
  · rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat_of_lt' hdval]
    have : (0x39 : UInt8).toNat = 57 := by decide
    omega

/-- The decimal text of a nonzero `Nat` is an RFC `int`. -/
theorem intPart_decimalDigits (n : Nat) (hn : n ≠ 0) :
    IntPart (literal (decimalDigitList n)) := by
  obtain ⟨a, t, hcons, h1, h2⟩ := decimalDigitList_head hn
  rw [hcons, ByteString.literal_cons]
  refine IntPart.lead h1 h2 ?_
  apply digits0_literal
  intro b hb
  have hmem : b ∈ decimalDigitList n := by
    rw [hcons]
    exact List.mem_cons_of_mem a hb
  obtain ⟨hb1, hb2⟩ := S8.decimalDigitList_digit n b hmem
  simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hb1, hb2⟩

/-- The integer text the walk emits is an RFC number. -/
theorem rfcNumber_intText (n : Int) : RfcNumber (intText n) := by
  by_cases hneg : n < 0
  · rw [intText, ite_eq_left hneg]
    have hne : n.natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      omega
    exact RfcNumber.neg (NumBody.plain (intPart_decimalDigits n.natAbs hne))
  · rw [intText, ite_eq_right hneg]
    by_cases hzero : n = 0
    · subst hzero
      rw [show Int.natAbs (0 : Int) = 0 from rfl]
      have hd0 : decimalDigitList 0 = [0x30] := by
        rw [decimalDigitList, Nat.toDigits_zero 10]
        decide
      have hd : decimalDigits 0 = 0x30 +: empty := by
        rw [decimalDigits, hd0, ByteString.literal_cons]
        rfl
      rw [hd]
      exact RfcNumber.pos (NumBody.plain IntPart.zero)
    · have hne : n.natAbs ≠ 0 := by
        rw [Int.natAbs_ne_zero]
        exact hzero
      exact RfcNumber.pos (NumBody.plain (intPart_decimalDigits n.natAbs hne))

/-! ### The denotation is encodable -/

/-- The `sizeOf` induction underlying `toJson_encodable`.  The list and entry
halves carry an explicit size bound, so the recursion never needs to eliminate
the mutually defined `toJson`/`toJsonList`/`toJsonEntries`. -/
theorem toJson_encodable_aux (n : Nat) :
    ∀ (v : PyValue), sizeOf v < n → ∀ (r : FloatRenderers),
      TreeOk CharAllowed v →
      (∀ f, Float.isFinite f = true → RfcNumber (r.valueText f)) →
      Encodable (toJson r v) := by
  induction n with
  | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
    intro v hv r ht hf
    cases v with
    | none => rw [toJson.eq_1]; trivial
    | bool b => rw [toJson.eq_2]; trivial
    | int k => rw [toJson.eq_3]; exact rfcNumber_intText k
    | float f =>
        rw [TreeOk.eq_4] at ht
        rw [toJson.eq_4]
        exact hf f ht
    | str s =>
        rw [TreeOk.eq_5] at ht
        rw [toJson.eq_5]
        exact ht
    | list xs =>
        rw [TreeOk.eq_6] at ht
        rw [toJson.eq_6]
        have hsize : sizeOf xs < n := by
          have h1 : sizeOf (PyValue.list xs) = 1 + sizeOf xs := by simp_wf
          omega
        have aux : ∀ (vs : List PyValue), sizeOf vs ≤ sizeOf xs →
            treeOkList CharAllowed vs → elemsEncodable (toJsonList r vs) := by
          intro vs
          induction vs with
          | nil => intro hle ht; rw [toJsonList.eq_1]; trivial
          | cons w ws ihws =>
              intro hle ht
              rw [treeOkList.eq_2] at ht
              rw [toJsonList.eq_2]
              have ht' : TreeOk CharAllowed w ∧ treeOkList CharAllowed ws := ht
              have hw : sizeOf w < n := by
                have h1 : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
                omega
              have hle' : sizeOf ws ≤ sizeOf xs := by
                have h1 : sizeOf (w :: ws) = 1 + sizeOf w + sizeOf ws := by simp_wf
                omega
              exact ⟨ih w hw r ht'.1 hf, ihws hle' ht'.2⟩
        exact aux xs (by omega) ht
    | dict d =>
        rw [TreeOk.eq_7] at ht
        rw [toJson.eq_7]
        have hsizeD : sizeOf d < n := by
          have h1 : sizeOf (PyValue.dict d) = 1 + sizeOf d := by simp_wf
          omega
        have hsize : sizeOf d.entries < n := by
          have h2 : sizeOf d.entries ≤ sizeOf d := by cases d; simp_wf
          omega
        have aux : ∀ (es : List (PyStr × PyValue)), sizeOf es ≤ sizeOf d.entries →
            treeOkEntries CharAllowed es → membersEncodable (toJsonEntries r es) := by
          intro es
          induction es with
          | nil => intro hle ht; rw [toJsonEntries.eq_1]; trivial
          | cons mem rest ihrest =>
              intro hle ht
              rw [treeOkEntries.eq_2] at ht
              rw [toJsonEntries.eq_2]
              obtain ⟨k, w⟩ := mem
              have ht' : (∀ c ∈ k.codePoints, CharAllowed c) ∧ TreeOk CharAllowed w ∧
                  treeOkEntries CharAllowed rest := ht
              have hw : sizeOf w < n := by
                have h3 : sizeOf w < sizeOf ((k, w) : PyStr × PyValue) := by simp_wf; omega
                have h4 : sizeOf ((k, w) :: rest) = 1 + sizeOf (k, w) + sizeOf rest := by simp_wf
                omega
              have hle' : sizeOf rest ≤ sizeOf d.entries := by
                have h4 : sizeOf ((k, w) :: rest) = 1 + sizeOf (k, w) + sizeOf rest := by simp_wf
                omega
              exact ⟨ht'.1, ih w hw r ht'.2.1 hf, ihrest hle' ht'.2.2⟩
        exact aux d.entries (by omega) ht

/-- A round-trippable tree's denotation is encodable. -/
theorem toJson_encodable (r : FloatRenderers) (v : PyValue) (hr : RoundTrips v)
    (hv : ∀ f, Float.isFinite f = true → RfcNumber (r.valueText f)) :
    Encodable (toJson r v) :=
  toJson_encodable_aux (sizeOf v + 1) v (by omega) r hr hv

/-! ### The walk realizes the tree denotation -/

/-! ### Heap plumbing -/

theorem o1_get?_append_lt (h : Heap) (extra : List Obj) (i : Nat) (hi : i < h.nodes.length) :
    (⟨h.nodes ++ extra⟩ : Heap).get? i = h.get? i := by
  unfold Heap.get?
  rw [List.getElem?_append, if_pos hi]

theorem o1_nodes_append (l e : List Obj) :
    (⟨l ++ e⟩ : Heap).nodes.length = l.length + e.length := by
  simp

theorem o1_sizeOf_value_list (xs : List PyValue) :
    sizeOf (PyValue.list xs) = 1 + sizeOf xs := by simp_wf

theorem o1_sizeOf_value_dict (d : PyDict) : sizeOf (PyValue.dict d) = 1 + sizeOf d := by
  simp_wf


/-! ### The tree/heap realization predicate

The node at `root` is the tree's node: a scalar node for a scalar, and a
container node whose children realize the elements.  Each child index is smaller
than its parent (the embedding is post-order), and each dict key index carries
the key's string node. -/

mutual
inductive o1Realizes (h : Heap) : PyValue → Nat → Prop where
  | none {r : Nat} (hg : h.get? r = some .null) : o1Realizes h .none r
  | bool {r : Nat} {b : Bool} (hg : h.get? r = some (.bool b)) : o1Realizes h (.bool b) r
  | int {r : Nat} {n : Int} (hg : h.get? r = some (.int n)) : o1Realizes h (.int n) r
  | float {r : Nat} {f : Float} (hg : h.get? r = some (.float f)) :
      o1Realizes h (.float f) r
  | str {r : Nat} {s : PyStr} (hg : h.get? r = some (.str s)) : o1Realizes h (.str s) r
  | list {r : Nat} {refs : List Nat} {xs : List PyValue}
      (hg : h.get? r = some (.list refs)) (hlt : ∀ c ∈ refs, c < r)
      (hxs : o1RealizesList h xs refs) : o1Realizes h (.list xs) r
  | dict {r : Nat} {ms : List (Nat × Nat)} {d : PyDict}
      (hg : h.get? r = some (.dict ms)) (hlt : ∀ m ∈ ms, m.1 < r ∧ m.2 < r)
      (hms : o1RealizesEntries h d.entries ms) : o1Realizes h (.dict d) r

inductive o1RealizesList (h : Heap) : List PyValue → List Nat → Prop where
  | nil : o1RealizesList h [] []
  | cons {x : PyValue} {xs : List PyValue} {c : Nat} {cs : List Nat}
      (hx : o1Realizes h x c) (ht : o1RealizesList h xs cs) :
      o1RealizesList h (x :: xs) (c :: cs)

inductive o1RealizesEntries (h : Heap) : List (PyStr × PyValue) → List (Nat × Nat) → Prop where
  | nil : o1RealizesEntries h [] []
  | cons {k : PyStr} {v : PyValue} {rest : List (PyStr × PyValue)}
      {rk : Nat} {rv : Nat} {rms : List (Nat × Nat)}
      (hk : h.get? rk = some (.str k)) (hv : o1Realizes h v rv)
      (ht : o1RealizesEntries h rest rms) :
      o1RealizesEntries h ((k, v) :: rest) ((rk, rv) :: rms)
end

/-! ### Non-scalar code points -/

theorem o1_nonScalar_none (cs : List Nat) : nonScalar? cs = none ↔ ∀ c ∈ cs, IsScalar c := by
  induction cs with
  | nil => simp [nonScalar?]
  | cons c cs ih =>
      rw [nonScalar?]
      by_cases hc : IsScalar c
      · rw [if_pos hc, ih]
        constructor
        · intro h c' hc'
          rcases List.mem_cons.mp hc' with rfl | h'
          · exact hc
          · exact h c' h'
        · intro h c' hc'
          exact h c' (List.mem_cons_of_mem c hc')
      · rw [if_neg hc]
        constructor
        · intro h; cases h
        · intro h; exact absurd (h c (by simp)) hc

/-! ### Scalar encodings -/

theorem o1_encodeScalar_none (r : FloatRenderers) (bs : Bytes)
    (h : encodeScalar r Options.compact .null = .ok bs) :
    bs = encodeShipped (toJson r .none) := by
  have h2 : encodeScalar r Options.compact .null =
      .ok (literal [0x6E, 0x75, 0x6C, 0x6C]) := rfl
  rw [h2] at h
  rw [← Except.ok.inj h, toJson.eq_1]
  rfl

theorem o1_encodeScalar_bool (r : FloatRenderers) (b : Bool) (bs : Bytes)
    (h : encodeScalar r Options.compact (.bool b) = .ok bs) :
    bs = encodeShipped (toJson r (.bool b)) := by
  cases b with
  | true =>
      have h2 : encodeScalar r Options.compact (.bool true) =
          .ok (literal [0x74, 0x72, 0x75, 0x65]) := rfl
      rw [h2] at h
      rw [← Except.ok.inj h, toJson.eq_2]
      rfl
  | false =>
      have h2 : encodeScalar r Options.compact (.bool false) =
          .ok (literal [0x66, 0x61, 0x6C, 0x73, 0x65]) := rfl
      rw [h2] at h
      rw [← Except.ok.inj h, toJson.eq_2]
      rfl

theorem o1_encodeScalar_int (r : FloatRenderers) (n : Int) (bs : Bytes)
    (h : encodeScalar r Options.compact (.int n) = .ok bs) :
    bs = encodeShipped (toJson r (.int n)) := by
  have h2 : encodeScalar r Options.compact (.int n) = .ok (intText n) := by
    simp [encodeScalar, Options.compact]
  rw [h2] at h
  rw [← Except.ok.inj h, toJson.eq_3]
  rfl

theorem o1_encodeScalar_float (r : FloatRenderers) (f : Float) (bs : Bytes)
    (h : encodeScalar r Options.compact (.float f) = .ok bs) :
    bs = encodeShipped (toJson r (.float f)) := by
  by_cases hf : Float.isFinite f = true
  · have h2 : encodeScalar r Options.compact (.float f) = .ok (r.valueText f) := by
      simp [encodeScalar, hf]
    rw [h2] at h
    rw [← Except.ok.inj h, toJson.eq_4]
    rfl
  · have h2 : encodeScalar r Options.compact (.float f) = .error .nonFiniteFloat := by
      simp [encodeScalar, hf]
    rw [h2] at h
    exact absurd h (by simp)

theorem o1_keyBody_str (r : FloatRenderers) (o : Options) (h : Heap) (k : PyStr) (rk : Nat)
    (body : Bytes) (hg : h.get? rk = some (.str k))
    (hok : keyBody r o h rk = .ok body) :
    body = utf8Chars k.codePoints ∧ nonScalar? k.codePoints = none := by
  unfold keyBody at hok
  rw [hg] at hok
  dsimp only at hok
  cases hq : nonScalar? k.codePoints with
  | some c =>
      rw [hq] at hok
      dsimp only at hok
      cases hok
  | none =>
      refine ⟨?_, rfl⟩
      rw [hq] at hok
      dsimp only at hok
      exact (Except.ok.inj hok).symm

theorem o1_encodeScalar_str (r : FloatRenderers) (s : PyStr) (bs : Bytes)
    (h : encodeScalar r Options.compact (.str s) = .ok bs) :
    bs = encodeShipped (toJson r (.str s)) := by
  cases hq : nonScalar? s.codePoints with
  | none =>
      have h2 : encodeScalar r Options.compact (.str s) =
          .ok (0x22 +: (escapeBytes (utf8Chars s.codePoints) ++ (0x22 +: empty))) := by
        simp [encodeScalar, hq]
      rw [h2] at h
      rw [← Except.ok.inj h, toJson.eq_5,
        escapeBytes_utf8Chars s.codePoints ((o1_nonScalar_none s.codePoints).mp hq)]
      rfl
  | some c =>
      have h2 : encodeScalar r Options.compact (.str s) = .error (.unicodeEncodeError c) := by
        simp [encodeScalar, hq]
      rw [h2] at h
      exact absurd h (by simp)

/-! ### A scalar node is encoded as itself at any budget -/

theorem o1_encodeRef_null (r : FloatRenderers) (o : Options) (h : Heap) (anc : List Nat)
    (root b : Nat) (hg : h.get? root = some .null) :
    encodeRef r o h b anc root = encodeScalar r o .null := by
  cases b with
  | zero => simp only [encodeRef, hg]
  | succ k => simp only [encodeRef, hg]

theorem o1_encodeRef_bool (r : FloatRenderers) (o : Options) (h : Heap) (anc : List Nat)
    (root b : Nat) (bb : Bool) (hg : h.get? root = some (.bool bb)) :
    encodeRef r o h b anc root = encodeScalar r o (.bool bb) := by
  cases b with
  | zero => simp only [encodeRef, hg]
  | succ k => simp only [encodeRef, hg]

theorem o1_encodeRef_int (r : FloatRenderers) (o : Options) (h : Heap) (anc : List Nat)
    (root b : Nat) (n : Int) (hg : h.get? root = some (.int n)) :
    encodeRef r o h b anc root = encodeScalar r o (.int n) := by
  cases b with
  | zero => simp only [encodeRef, hg]
  | succ k => simp only [encodeRef, hg]

theorem o1_encodeRef_float (r : FloatRenderers) (o : Options) (h : Heap) (anc : List Nat)
    (root b : Nat) (f : Float) (hg : h.get? root = some (.float f)) :
    encodeRef r o h b anc root = encodeScalar r o (.float f) := by
  cases b with
  | zero => simp only [encodeRef, hg]
  | succ k => simp only [encodeRef, hg]

theorem o1_encodeRef_str (r : FloatRenderers) (o : Options) (h : Heap) (anc : List Nat)
    (root b : Nat) (s : PyStr) (hg : h.get? root = some (.str s)) :
    encodeRef r o h b anc root = encodeScalar r o (.str s) := by
  cases b with
  | zero => simp only [encodeRef, hg]
  | succ k => simp only [encodeRef, hg]

/-! ### `Except` extraction lemmas for the walk's helpers -/

theorem o1_encodeItems_cons (item : Nat → Except DumpsError Bytes) (w c : Nat)
    (cs : List Nat) (bs : Bytes)
    (hok : encodeItems item false w (c :: cs) = .ok bs) :
    ∃ v rest, item c = .ok v ∧ encodeItemsTail item false w cs = .ok rest ∧
      bs = v ++ rest := by
  rw [encodeItems] at hok
  obtain ⟨v, hv, h1⟩ := S56.ok_bind_inv hok
  obtain ⟨rest, htail, h2⟩ := S56.ok_bind_inv h1
  refine ⟨v, rest, hv, htail, ?_⟩
  have h3 : (ByteString.empty ++ (v ++ rest)) = bs := Except.ok.inj h2
  rw [← h3, ByteString.empty_append]

theorem o1_encodeItemsTail_cons (item : Nat → Except DumpsError Bytes) (w c : Nat)
    (cs : List Nat) (bs : Bytes)
    (hok : encodeItemsTail item false w (c :: cs) = .ok bs) :
    ∃ v rest, item c = .ok v ∧ encodeItemsTail item false w cs = .ok rest ∧
      bs = 0x2C +: (v ++ rest) := by
  rw [encodeItemsTail] at hok
  obtain ⟨v, hv, h1⟩ := S56.ok_bind_inv hok
  obtain ⟨rest, htail, h2⟩ := S56.ok_bind_inv h1
  refine ⟨v, rest, hv, htail, ?_⟩
  have h3 : (0x2C +: (ByteString.empty ++ (v ++ rest))) = bs := Except.ok.inj h2
  rw [← h3, ByteString.empty_append]

theorem o1_encodeMembersPlain_cons (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (w k v : Nat) (rest : List (Nat × Nat))
    (bs : Bytes)
    (hok : encodeMembersPlain r o h item false w ((k, v) :: rest) = .ok bs) :
    ∃ body value tail, keyBody r o h k = .ok body ∧ item v = .ok value ∧
      encodeMembersPlainTail r o h item false w rest = .ok tail ∧
      bs = memberText o body value ++ tail := by
  rw [encodeMembersPlain] at hok
  obtain ⟨body, hb, h1⟩ := S56.ok_bind_inv hok
  obtain ⟨value, hv, h2⟩ := S56.ok_bind_inv h1
  obtain ⟨tail, ht, h3⟩ := S56.ok_bind_inv h2
  refine ⟨body, value, tail, hb, hv, ht, ?_⟩
  have h4 : (ByteString.empty ++ (memberText o body value ++ tail)) = bs :=
    Except.ok.inj h3
  rw [← h4, ByteString.empty_append]

theorem o1_encodeMembersPlainTail_cons (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (w k v : Nat) (rest : List (Nat × Nat))
    (bs : Bytes)
    (hok : encodeMembersPlainTail r o h item false w ((k, v) :: rest) = .ok bs) :
    ∃ body value tail, keyBody r o h k = .ok body ∧ item v = .ok value ∧
      encodeMembersPlainTail r o h item false w rest = .ok tail ∧
      bs = 0x2C +: (memberText o body value ++ tail) := by
  rw [encodeMembersPlainTail] at hok
  obtain ⟨body, hb, h1⟩ := S56.ok_bind_inv hok
  obtain ⟨value, hv, h2⟩ := S56.ok_bind_inv h1
  obtain ⟨tail, ht, h3⟩ := S56.ok_bind_inv h2
  refine ⟨body, value, tail, hb, hv, ht, ?_⟩
  have h4 : (0x2C +: (ByteString.empty ++ (memberText o body value ++ tail))) = bs :=
    Except.ok.inj h3
  rw [← h4, ByteString.empty_append]

theorem o1_encodeArrayBody_cons (item : Nat → Except DumpsError Bytes) (d c : Nat)
    (cs : List Nat) (bs : Bytes)
    (hok : encodeArrayBody item false d (c :: cs) = .ok bs) :
    ∃ body, encodeItems item false (2 * d) (c :: cs) = .ok body ∧
      bs = 0x5B +: (body ++ (empty ++ (0x5D +: empty))) := by
  rw [encodeArrayBody] at hok
  split at hok
  · cases hok
  · rename_i body hbody
    refine ⟨body, hbody, ?_⟩
    have h4 : (0x5B +: (body ++ (empty ++ (0x5D +: empty)))) = bs := by
      have h5 := Except.ok.inj hok
      simpa [Bool.false_eq_true, if_false] using h5
    rw [← h4]

theorem o1_encodeDictBody_cons (r : FloatRenderers) (o : Options) (h : Heap)
    (item : Nat → Except DumpsError Bytes) (d : Nat) (m : Nat × Nat) (ms : List (Nat × Nat))
    (bs : Bytes) (hsort : o.sortKeys = false)
    (hok : encodeDictBody r o h item false d (m :: ms) = .ok bs) :
    ∃ body, encodeMembersPlain r o h item false (2 * d) (m :: ms) = .ok body ∧
      bs = 0x7B +: (body ++ (empty ++ (0x7D +: empty))) := by
  rw [encodeDictBody] at hok
  rw [if_neg (by simp [hsort])] at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i body hbody
    refine ⟨body, hbody, ?_⟩
    have h4 : (0x7B +: (body ++ (empty ++ (0x7D +: empty)))) = bs := by
      have h5 := Except.ok.inj hok
      simpa [Bool.false_eq_true, if_false] using h5
    rw [← h4]

/-! ### Shipped serializer alignments -/

theorem o1_memberText_compact (body value : Bytes) :
    memberText Options.compact body value =
      0x22 +: (escapeBytes body ++ (0x22 +: (literal [0x3A] ++ value))) := rfl

theorem o1_colon_append (value : Bytes) : literal [0x3A] ++ value = 0x3A +: value := by
  rw [ByteString.literal_cons, ByteString.cons_append]
  rfl

theorem o1_shipped_array_nil :
    encodeShipped (Value.array []) = literal [0x5B, 0x5D] := by
  decide

theorem o1_shipped_object_nil :
    encodeShipped (Value.object []) = literal [0x7B, 0x7D] := by
  decide

theorem o1_shipped_array_cons (v : Value) (vs : List Value) :
    encodeShipped (Value.array (v :: vs)) =
      0x5B +: (encodeShipped v ++ (encodeShippedElemsTail vs ++ (0x5D +: empty))) := by
  simp [encodeShipped, encodeShippedElems, ByteString.append_assoc]

theorem o1_shipped_object_cons (k : List Nat) (v : Value) (rest : List (List Nat × Value)) :
    encodeShipped (Value.object ((k, v) :: rest)) =
      0x7B +: ((0x22 +: (encodeCharsShipped k ++ (0x22 +: (0x3A +:
        (encodeShipped v ++ encodeShippedMembersTail rest))))) ++ (0x7D +: empty)) := by
  simp [encodeShipped, encodeShippedMembers]

/-! ### Transport along heap extension -/

theorem o1_extend_list (n : Nat)
    (ihV : ∀ (v : PyValue) (h : Heap) (root : Nat) (extra : List Obj), sizeOf v < n →
      o1Realizes h v root → root < h.nodes.length → o1Realizes ⟨h.nodes ++ extra⟩ v root) :
    ∀ (xs : List PyValue) (refs : List Nat) (h : Heap) (extra : List Obj),
      sizeOf xs < n + 1 → o1RealizesList h xs refs →
      (∀ c ∈ refs, c < h.nodes.length) →
      o1RealizesList ⟨h.nodes ++ extra⟩ xs refs := by
  intro xs
  induction xs with
  | nil =>
      intro refs h extra hsz hf hb
      cases hf with
      | nil => exact o1RealizesList.nil
  | cons a as ih =>
      intro refs h extra hsz hf hb
      cases refs with
      | nil => cases hf
      | cons r rs =>
          cases hf with
          | cons hx ht =>
              have hsize : sizeOf (a :: as) = 1 + sizeOf a + sizeOf as := by simp_wf
              have hsa : sizeOf a < n := by omega
              have hsr : sizeOf as < n + 1 := by omega
              exact o1RealizesList.cons
                (ihV a h r extra hsa hx (hb r (by simp)))
                (ih rs h extra hsr ht (fun c hc => hb c (by simp [hc])))

theorem o1_extend_entries (n : Nat)
    (ihV : ∀ (v : PyValue) (h : Heap) (root : Nat) (extra : List Obj), sizeOf v < n →
      o1Realizes h v root → root < h.nodes.length → o1Realizes ⟨h.nodes ++ extra⟩ v root) :
    ∀ (es : List (PyStr × PyValue)) (ms : List (Nat × Nat)) (h : Heap) (extra : List Obj),
      sizeOf es < n + 1 → o1RealizesEntries h es ms →
      (∀ m ∈ ms, m.1 < h.nodes.length ∧ m.2 < h.nodes.length) →
      o1RealizesEntries ⟨h.nodes ++ extra⟩ es ms := by
  intro es
  induction es with
  | nil =>
      intro ms h extra hsz hf hb
      cases hf with
      | nil => exact o1RealizesEntries.nil
  | cons kv rest ih =>
      intro ms h extra hsz hf hb
      obtain ⟨k, v⟩ := kv
      cases ms with
      | nil => cases hf
      | cons m ms' =>
          obtain ⟨rk, rv⟩ := m
          cases hf with
          | cons hk hv ht =>
              have hc1 : sizeOf ((k, v) :: rest) =
                  1 + sizeOf ((k, v) : PyStr × PyValue) + sizeOf rest := by simp_wf
              have hc2 : sizeOf ((k, v) : PyStr × PyValue) = 1 + sizeOf k + sizeOf v := by
                simp_wf
              have hsv : sizeOf v < n := by omega
              have hsr : sizeOf rest < n + 1 := by omega
              exact o1RealizesEntries.cons
                (by rw [o1_get?_append_lt h extra rk (hb (rk, rv) (by simp)).1]; exact hk)
                (ihV v h rv extra hsv hv (hb (rk, rv) (by simp)).2)
                (ih ms' h extra hsr ht (fun m hm => hb m (by simp [hm])))

theorem o1_extend_aux (n : Nat) :
    (∀ (v : PyValue) (h : Heap) (root : Nat) (extra : List Obj), sizeOf v < n →
      o1Realizes h v root → root < h.nodes.length → o1Realizes ⟨h.nodes ++ extra⟩ v root) ∧
    (∀ (xs : List PyValue) (refs : List Nat) (h : Heap) (extra : List Obj),
      sizeOf xs < n → o1RealizesList h xs refs →
      (∀ c ∈ refs, c < h.nodes.length) →
      o1RealizesList ⟨h.nodes ++ extra⟩ xs refs) ∧
    (∀ (es : List (PyStr × PyValue)) (ms : List (Nat × Nat)) (h : Heap) (extra : List Obj),
      sizeOf es < n → o1RealizesEntries h es ms →
      (∀ m ∈ ms, m.1 < h.nodes.length ∧ m.2 < h.nodes.length) →
      o1RealizesEntries ⟨h.nodes ++ extra⟩ es ms) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v h root extra hv; exact absurd hv (Nat.not_lt_zero _)
      · intro xs refs h extra hv; exact absurd hv (Nat.not_lt_zero _)
      · intro es ms h extra hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, _ihL, _ihE⟩ := ih
      refine ⟨?_, o1_extend_list n ihV, o1_extend_entries n ihV⟩
      · intro v
        cases v with
        | none =>
            intro h root extra hv hr hb
            cases hr with
            | none hg =>
                exact o1Realizes.none (by rw [o1_get?_append_lt h extra root hb, hg])
        | bool b =>
            intro h root extra hv hr hb
            cases hr with
            | bool hg =>
                exact o1Realizes.bool (by rw [o1_get?_append_lt h extra root hb, hg])
        | int nn =>
            intro h root extra hv hr hb
            cases hr with
            | int hg =>
                exact o1Realizes.int (by rw [o1_get?_append_lt h extra root hb, hg])
        | float f =>
            intro h root extra hv hr hb
            cases hr with
            | float hg =>
                exact o1Realizes.float (by rw [o1_get?_append_lt h extra root hb, hg])
        | str s =>
            intro h root extra hv hr hb
            cases hr with
            | str hg =>
                exact o1Realizes.str (by rw [o1_get?_append_lt h extra root hb, hg])
        | list xs =>
            intro h root extra hv hr hb
            cases hr with
            | list hg hlt hf =>
                rename_i refs
                have hsz : sizeOf xs < n := by
                  have h1 : sizeOf (PyValue.list xs) = 1 + sizeOf xs := by simp_wf
                  omega
                exact o1Realizes.list
                  (by rw [o1_get?_append_lt h extra root hb, hg]) hlt
                  (o1_extend_list n ihV xs refs h extra (by omega) hf
                    (fun c hc => Nat.lt_trans (hlt c hc) hb))
        | dict d =>
            intro h root extra hv hr hb
            cases hr with
            | dict hg hlt hf =>
                rename_i ms
                have hsz : sizeOf d.entries < n := by
                  have h1 := o1_sizeOf_value_dict d
                  have h2 : sizeOf d.entries ≤ sizeOf d := sizeOf_entries_le d
                  omega
                exact o1Realizes.dict
                  (by rw [o1_get?_append_lt h extra root hb, hg]) hlt
                  (o1_extend_entries n ihV d.entries ms h extra (by omega) hf
                    (fun m hm => ⟨Nat.lt_trans (hlt m hm).1 hb, Nat.lt_trans (hlt m hm).2 hb⟩))

theorem o1_extend_value (v : PyValue) (h : Heap) (root : Nat) (extra : List Obj)
    (hr : o1Realizes h v root) (hb : root < h.nodes.length) :
    o1Realizes ⟨h.nodes ++ extra⟩ v root :=
  (o1_extend_aux (sizeOf v + 1)).1 v h root extra (Nat.lt_succ_self _) hr hb

theorem o1_extend_list' (xs : List PyValue) (refs : List Nat) (h : Heap) (extra : List Obj)
    (hf : o1RealizesList h xs refs) (hb : ∀ c ∈ refs, c < h.nodes.length) :
    o1RealizesList ⟨h.nodes ++ extra⟩ xs refs :=
  (o1_extend_aux (sizeOf xs + 1)).2.1 xs refs h extra (by omega) hf hb

theorem o1_extend_entries' (es : List (PyStr × PyValue)) (ms : List (Nat × Nat)) (h : Heap)
    (extra : List Obj) (hf : o1RealizesEntries h es ms)
    (hb : ∀ m ∈ ms, m.1 < h.nodes.length ∧ m.2 < h.nodes.length) :
    o1RealizesEntries ⟨h.nodes ++ extra⟩ es ms :=
  (o1_extend_aux (sizeOf es + 1)).2.2 es ms h extra (by omega) hf hb

/-! ### The embedding realizes its tree -/

theorem o1_addValue_aux (n : Nat) :
    (∀ (v : PyValue) (h : Heap), sizeOf v < n →
      ∃ (e : List Obj) (root : Nat),
        Heap.addValue h v = (⟨h.nodes ++ e⟩, root) ∧
        root < (⟨h.nodes ++ e⟩ : Heap).nodes.length ∧
        o1Realizes ⟨h.nodes ++ e⟩ v root) ∧
    (∀ (xs : List PyValue) (h : Heap), sizeOf xs < n →
      ∃ (e : List Obj) (refs : List Nat),
        Heap.addValues h xs = (⟨h.nodes ++ e⟩, refs) ∧
        (∀ c ∈ refs, c < (⟨h.nodes ++ e⟩ : Heap).nodes.length) ∧
        o1RealizesList ⟨h.nodes ++ e⟩ xs refs) ∧
    (∀ (es : List (PyStr × PyValue)) (h : Heap), sizeOf es < n →
      ∃ (e : List Obj) (ms : List (Nat × Nat)),
        Heap.addEntries h es = (⟨h.nodes ++ e⟩, ms) ∧
        (∀ m ∈ ms, m.1 < (⟨h.nodes ++ e⟩ : Heap).nodes.length ∧
          m.2 < (⟨h.nodes ++ e⟩ : Heap).nodes.length) ∧
        o1RealizesEntries ⟨h.nodes ++ e⟩ es ms) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v h hv; exact absurd hv (Nat.not_lt_zero _)
      · intro xs h hv; exact absurd hv (Nat.not_lt_zero _)
      · intro es h hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, ihL, ihE⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro v
        cases v with
        | none =>
            intro h hv
            refine ⟨[Obj.null], h.nodes.length, ?_, ?_, ?_⟩
            · simp [Heap.addValue, Heap.push]
            · simp [Heap.push]
            · exact o1Realizes.none (get?_push_eq h .null)
        | bool b =>
            intro h hv
            refine ⟨[Obj.bool b], h.nodes.length, ?_, ?_, ?_⟩
            · simp [Heap.addValue, Heap.push]
            · simp [Heap.push]
            · exact o1Realizes.bool (get?_push_eq h (.bool b))
        | int nn =>
            intro h hv
            refine ⟨[Obj.int nn], h.nodes.length, ?_, ?_, ?_⟩
            · simp [Heap.addValue, Heap.push]
            · simp [Heap.push]
            · exact o1Realizes.int (get?_push_eq h (.int nn))
        | float f =>
            intro h hv
            refine ⟨[Obj.float f], h.nodes.length, ?_, ?_, ?_⟩
            · simp [Heap.addValue, Heap.push]
            · simp [Heap.push]
            · exact o1Realizes.float (get?_push_eq h (.float f))
        | str s =>
            intro h hv
            refine ⟨[Obj.str s], h.nodes.length, ?_, ?_, ?_⟩
            · simp [Heap.addValue, Heap.push]
            · simp [Heap.push]
            · exact o1Realizes.str (get?_push_eq h (.str s))
        | list xs =>
            intro h hv
            have hsz : sizeOf xs < n := by
              have h1 := o1_sizeOf_value_list xs; omega
            obtain ⟨e1, refs, he1, hb1, hf1⟩ := ihL xs h hsz
            refine ⟨e1 ++ [Obj.list refs], (h.nodes ++ e1).length, ?_, ?_, ?_⟩
            · simp only [Heap.addValue, he1, Heap.push, List.append_assoc]
            · simp only [o1_nodes_append, List.length_append, List.length_cons,
                List.length_nil, List.append_assoc] at *
              omega
            · refine o1Realizes.list ?_ hb1 ?_
              · have hpg := get?_push_eq (⟨h.nodes ++ e1⟩ : Heap) (.list refs)
                simp only [Heap.push] at hpg
                rw [List.append_assoc] at hpg
                exact hpg
              · have htr := o1_extend_list' xs refs ⟨h.nodes ++ e1⟩ [Obj.list refs] hf1 hb1
                simp only [List.append_assoc] at htr
                exact htr
        | dict d =>
            intro h hv
            have hsz : sizeOf d.entries < n := by
              have h1 := o1_sizeOf_value_dict d
              have h2 : sizeOf d.entries ≤ sizeOf d := sizeOf_entries_le d
              omega
            obtain ⟨e1, ms, he1, hb1, hf1⟩ := ihE d.entries h hsz
            refine ⟨e1 ++ [Obj.dict ms], (h.nodes ++ e1).length, ?_, ?_, ?_⟩
            · simp only [Heap.addValue, he1, Heap.push, List.append_assoc]
            · simp only [o1_nodes_append, List.length_append, List.length_cons,
                List.length_nil, List.append_assoc] at *
              omega
            · refine o1Realizes.dict ?_ hb1 ?_
              · have hpg := get?_push_eq (⟨h.nodes ++ e1⟩ : Heap) (.dict ms)
                simp only [Heap.push] at hpg
                rw [List.append_assoc] at hpg
                exact hpg
              · have htr := o1_extend_entries' d.entries ms ⟨h.nodes ++ e1⟩ [Obj.dict ms] hf1 hb1
                simp only [List.append_assoc] at htr
                exact htr
      · intro xs
        cases xs with
        | nil =>
            intro h hv
            refine ⟨[], [], ?_, ?_, ?_⟩
            · simp [Heap.addValues]
            · simp
            · exact o1RealizesList.nil
        | cons a as =>
            intro h hv
            have hsize : sizeOf (a :: as) = 1 + sizeOf a + sizeOf as := by simp_wf
            have hsa : sizeOf a < n := by omega
            have hsr : sizeOf as < n := by omega
            obtain ⟨e1, root, he1, hb1, hf1⟩ := ihV a h hsa
            obtain ⟨e2, refs2, he2, hb2, hf2⟩ := ihL as ⟨h.nodes ++ e1⟩ hsr
            refine ⟨e1 ++ e2, root :: refs2, ?_, ?_, ?_⟩
            · simp only [Heap.addValues, he1, he2, List.append_assoc]
            · have h2root : root < (⟨h.nodes ++ (e1 ++ e2)⟩ : Heap).nodes.length := by
                simp only [o1_nodes_append, List.length_append, List.length_cons,
                  List.length_nil, List.append_assoc] at *
                omega
              have h2mem : ∀ c ∈ refs2,
                  c < (⟨h.nodes ++ (e1 ++ e2)⟩ : Heap).nodes.length := by
                intro c hc
                have h := hb2 c hc
                simp only [o1_nodes_append, List.length_append, List.append_assoc] at h ⊢
                omega
              intro c hc
              rcases List.mem_cons.mp hc with hceq | hmem
              · rw [hceq]; exact h2root
              · exact h2mem c hmem
            · refine o1RealizesList.cons ?_ ?_
              · have htr := o1_extend_value a ⟨h.nodes ++ e1⟩ root e2 hf1 hb1
                simp only [List.append_assoc] at htr
                exact htr
              · simp only [List.append_assoc] at hf2
                exact hf2
      · intro es
        cases es with
        | nil =>
            intro h hv
            refine ⟨[], [], ?_, ?_, ?_⟩
            · simp [Heap.addEntries]
            · simp
            · exact o1RealizesEntries.nil
        | cons kv rest =>
            intro h hv
            obtain ⟨k, v⟩ := kv
            have hc1 : sizeOf ((k, v) :: rest) =
                1 + sizeOf ((k, v) : PyStr × PyValue) + sizeOf rest := by simp_wf
            have hc2 : sizeOf ((k, v) : PyStr × PyValue) = 1 + sizeOf k + sizeOf v := by
              simp_wf
            have hsv : sizeOf v < n := by omega
            have hsr : sizeOf rest < n := by omega
            obtain ⟨e1, rootv, he1, hb1, hf1⟩ := ihV v (h.push (.str k)) hsv
            obtain ⟨e2, ms2, he2, hb2, hf2⟩ := ihE rest ⟨(h.push (.str k)).nodes ++ e1⟩ hsr
            have hpn : (h.push (.str k)).nodes = h.nodes ++ [Obj.str k] := rfl
            refine ⟨[Obj.str k] ++ (e1 ++ e2), (h.nodes.length, rootv) :: ms2, ?_, ?_, ?_⟩
            · rw [Heap.addEntries, he1, he2]
              simp only [Heap.push, List.append_assoc]
            · have hhead1 : h.nodes.length <
                  (⟨h.nodes ++ ([Obj.str k] ++ (e1 ++ e2))⟩ : Heap).nodes.length := by
                simp only [o1_nodes_append, hpn, List.length_append, List.length_cons,
                  List.length_nil, List.append_assoc] at *
                omega
              have hhead2 : rootv <
                  (⟨h.nodes ++ ([Obj.str k] ++ (e1 ++ e2))⟩ : Heap).nodes.length := by
                simp only [o1_nodes_append, hpn, List.length_append, List.length_cons,
                  List.length_nil, List.append_assoc] at *
                omega
              have htail : ∀ m ∈ ms2, m.1 <
                  (⟨h.nodes ++ ([Obj.str k] ++ (e1 ++ e2))⟩ : Heap).nodes.length ∧
                  m.2 < (⟨h.nodes ++ ([Obj.str k] ++ (e1 ++ e2))⟩ : Heap).nodes.length := by
                intro m hm
                have h := hb2 m hm
                simp only [o1_nodes_append, hpn, List.length_append, List.append_assoc] at h ⊢
                omega
              intro m hm
              rcases List.mem_cons.mp hm with hmeq | hmem
              · rw [hmeq]; exact ⟨hhead1, hhead2⟩
              · exact htail m hmem
            · refine o1RealizesEntries.cons ?_ ?_ ?_
              · rw [show (⟨h.nodes ++ ([Obj.str k] ++ (e1 ++ e2))⟩ : Heap) =
                    ⟨(⟨h.nodes ++ [Obj.str k]⟩ : Heap).nodes ++ (e1 ++ e2)⟩ from by
                  simp only [List.append_assoc]]
                rw [o1_get?_append_lt _ _ _ (by
                  simp only [o1_nodes_append, List.length_append, List.length_cons,
                    List.length_nil, List.append_assoc] at *
                  omega)]
                exact get?_push_eq h (.str k)
              · have htr := o1_extend_value v ⟨(h.push (.str k)).nodes ++ e1⟩ rootv e2 hf1 hb1
                simp only [hpn, List.append_assoc] at htr
                exact htr
              · simp only [hpn, List.append_assoc] at hf2
                exact hf2

/-! ### The walk -/

theorem o1_walk_aux (r : FloatRenderers) (n : Nat) :
    (∀ (v : PyValue) (h : Heap) (root : Nat) (anc : List Nat) (b : Nat) (bs : Bytes),
        sizeOf v < n → o1Realizes h v root →
        (∀ a ∈ anc, root < a) → root < h.nodes.length →
        encodeRef r Options.compact h b anc root = .ok bs →
        bs = encodeShipped (toJson r v)) ∧
    (∀ (xs : List PyValue) (refs : List Nat) (h : Heap) (anc : List Nat) (b w : Nat)
        (bs : Bytes),
        sizeOf xs < n → o1RealizesList h xs refs →
        (∀ c ∈ refs, ∀ a ∈ anc, c < a) → (∀ c ∈ refs, c < h.nodes.length) →
        encodeItems (fun c => encodeRef r Options.compact h b anc c) false w refs = .ok bs →
        bs = encodeShippedElems (toJsonList r xs)) ∧
    (∀ (xs : List PyValue) (refs : List Nat) (h : Heap) (anc : List Nat) (b w : Nat)
        (bs : Bytes),
        sizeOf xs < n → o1RealizesList h xs refs →
        (∀ c ∈ refs, ∀ a ∈ anc, c < a) → (∀ c ∈ refs, c < h.nodes.length) →
        encodeItemsTail (fun c => encodeRef r Options.compact h b anc c) false w refs = .ok bs →
        bs = encodeShippedElemsTail (toJsonList r xs)) ∧
    (∀ (es : List (PyStr × PyValue)) (ms : List (Nat × Nat)) (h : Heap) (anc : List Nat)
        (b w : Nat) (bs : Bytes),
        sizeOf es < n → o1RealizesEntries h es ms →
        (∀ m ∈ ms, m.1 < h.nodes.length ∧ m.2 < h.nodes.length) →
        (∀ c ∈ ms.map (·.2), ∀ a ∈ anc, c < a) →
        encodeMembersPlain r Options.compact h
          (fun c => encodeRef r Options.compact h b anc c) false w ms = .ok bs →
        bs = encodeShippedMembers (toJsonEntries r es)) ∧
    (∀ (es : List (PyStr × PyValue)) (ms : List (Nat × Nat)) (h : Heap) (anc : List Nat)
        (b w : Nat) (bs : Bytes),
        sizeOf es < n → o1RealizesEntries h es ms →
        (∀ m ∈ ms, m.1 < h.nodes.length ∧ m.2 < h.nodes.length) →
        (∀ c ∈ ms.map (·.2), ∀ a ∈ anc, c < a) →
        encodeMembersPlainTail r Options.compact h
          (fun c => encodeRef r Options.compact h b anc c) false w ms = .ok bs →
        bs = encodeShippedMembersTail (toJsonEntries r es)) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v h root anc b bs hv; exact absurd hv (Nat.not_lt_zero _)
      · intro xs refs h anc b w bs hv; exact absurd hv (Nat.not_lt_zero _)
      · intro xs refs h anc b w bs hv; exact absurd hv (Nat.not_lt_zero _)
      · intro es ms h anc b w bs hv; exact absurd hv (Nat.not_lt_zero _)
      · intro es ms h anc b w bs hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
      obtain ⟨ihV, ihI, ihIT, ihM, ihMT⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- values
        intro v
        cases v with
        | none =>
            intro h root anc b bs hv hr hanc hlen hok
            cases hr with
            | none hg =>
                rw [o1_encodeRef_null r Options.compact h anc root b hg] at hok
                exact o1_encodeScalar_none r bs hok
        | bool bb =>
            intro h root anc b bs hv hr hanc hlen hok
            cases hr with
            | bool hg =>
                rw [o1_encodeRef_bool r Options.compact h anc root b bb hg] at hok
                exact o1_encodeScalar_bool r bb bs hok
        | int nn =>
            intro h root anc b bs hv hr hanc hlen hok
            cases hr with
            | int hg =>
                rw [o1_encodeRef_int r Options.compact h anc root b nn hg] at hok
                exact o1_encodeScalar_int r nn bs hok
        | float f =>
            intro h root anc b bs hv hr hanc hlen hok
            cases hr with
            | float hg =>
                rw [o1_encodeRef_float r Options.compact h anc root b f hg] at hok
                exact o1_encodeScalar_float r f bs hok
        | str s =>
            intro h root anc b bs hv hr hanc hlen hok
            cases hr with
            | str hg =>
                rw [o1_encodeRef_str r Options.compact h anc root b s hg] at hok
                exact o1_encodeScalar_str r s bs hok
        | list xs =>
            intro h root anc b bs hv hr hanc hlen hok
            have hsz : sizeOf xs < n := by
              have h1 : sizeOf (PyValue.list xs) = 1 + sizeOf xs := by simp_wf
              omega
            cases hr with
            | list hg hlt hf =>
                rename_i refs
                have hmem : root ∉ anc := fun hm => absurd (hanc root hm) (Nat.lt_irrefl root)
                cases b with
                | zero =>
                    simp only [encodeRef, hg] at hok
                    cases hok
                | succ k =>
                    simp only [encodeRef, hg] at hok
                    rw [if_neg hmem] at hok
                    rw [show Options.compact.indent2 = false from rfl] at hok
                    cases refs with
                    | nil =>
                        cases hf with
                        | nil =>
                            have hb0 : bs = literal [0x5B, 0x5D] := by
                              have h6 : encodeArrayBody
                                  (fun c => encodeRef r Options.compact h k (root :: anc) c)
                                  false (anc.length + 1) [] = .ok (literal [0x5B, 0x5D]) :=
                                rfl
                              rw [h6] at hok
                              exact (Except.ok.inj hok).symm
                            rw [hb0, toJson.eq_6, toJsonList.eq_1, o1_shipped_array_nil]
                    | cons c cs =>
                        cases xs with
                        | nil => cases hf
                        | cons x xs' =>
                            cases hf with
                            | cons hx ht =>
                                obtain ⟨body, hbody, hbytes⟩ :=
                                  o1_encodeArrayBody_cons
                                    (fun c => encodeRef r Options.compact h k (root :: anc) c)
                                    (anc.length + 1) c cs bs hok
                                have hanc' : ∀ c' ∈ c :: cs, ∀ a ∈ root :: anc, c' < a := by
                                  intro c' hc' a ha
                                  rcases List.mem_cons.mp ha with rfl | ha
                                  · exact hlt c' hc'
                                  · exact Nat.lt_trans (hlt c' hc') (hanc a ha)
                                have hbb : ∀ c' ∈ c :: cs, c' < h.nodes.length := by
                                  intro c' hc'
                                  exact Nat.lt_trans (hlt c' hc') hlen
                                have hres := ihI (x :: xs') (c :: cs) h (root :: anc) k
                                  (2 * (anc.length + 1)) body hsz
                                  (o1RealizesList.cons hx ht) hanc' hbb hbody
                                rw [hbytes, hres, toJson.eq_6, toJsonList.eq_2,
                                  o1_shipped_array_cons]
                                simp only [ByteString.empty_append, ByteString.append_assoc,
                                  ByteString.cons_append, encodeShippedElems]
        | dict d =>
            obtain ⟨entries⟩ := d
            intro h root anc b bs hv hr hanc hlen hok
            have hsz : sizeOf entries < n := by
              have h1 : sizeOf (PyValue.dict (⟨entries⟩ : PyDict)) =
                  1 + sizeOf (⟨entries⟩ : PyDict) := by simp_wf
              have h2 : sizeOf (⟨entries⟩ : PyDict) = 1 + sizeOf entries := by simp_wf
              omega
            cases hr with
            | dict hg hlt hf =>
                rename_i ms
                have hmem : root ∉ anc := fun hm => absurd (hanc root hm) (Nat.lt_irrefl root)
                cases b with
                | zero =>
                    simp only [encodeRef, hg] at hok
                    cases hok
                | succ kb =>
                    simp only [encodeRef, hg] at hok
                    rw [if_neg hmem] at hok
                    rw [show Options.compact.indent2 = false from rfl] at hok
                    have hsort : Options.compact.sortKeys = false := rfl
                    cases ms with
                    | nil =>
                        cases hf with
                        | nil =>
                            have hb0 : bs = literal [0x7B, 0x7D] := by
                              have h6 : encodeDictBody r Options.compact h
                                  (fun c => encodeRef r Options.compact h kb (root :: anc) c)
                                  false (anc.length + 1) [] = .ok (literal [0x7B, 0x7D]) := rfl
                              rw [h6] at hok
                              exact (Except.ok.inj hok).symm
                            rw [hb0, toJson.eq_7, toJsonEntries.eq_1, o1_shipped_object_nil]
                    | cons m ms' =>
                        obtain ⟨rk, rv⟩ := m
                        cases entries with
                        | nil => cases hf
                        | cons kv rest =>
                          obtain ⟨k, v⟩ := kv
                          cases hf with
                          | cons hk hval ht =>
                            obtain ⟨body, hbody, hbytes⟩ :=
                              o1_encodeDictBody_cons r Options.compact h
                                (fun c => encodeRef r Options.compact h kb (root :: anc) c)
                                (anc.length + 1) (rk, rv) ms' bs hsort hok
                            have hbb : ∀ m ∈ (rk, rv) :: ms',
                                m.1 < h.nodes.length ∧ m.2 < h.nodes.length := by
                              intro m hm
                              rcases List.mem_cons.mp hm with hmeq | hm
                              · rw [hmeq]
                                exact ⟨Nat.lt_trans (hlt (rk, rv) (by simp)).1 hlen,
                                  Nat.lt_trans (hlt (rk, rv) (by simp)).2 hlen⟩
                              · exact ⟨Nat.lt_trans (hlt m (by simp [hm])).1 hlen,
                                  Nat.lt_trans (hlt m (by simp [hm])).2 hlen⟩
                            have hanc' : ∀ c' ∈ ((rk, rv) :: ms').map (·.2),
                                ∀ a ∈ root :: anc, c' < a := by
                              intro c' hc' a ha
                              obtain ⟨mm, hmm, rfl⟩ := List.mem_map.mp hc'
                              rcases List.mem_cons.mp ha with rfl | ha
                              · exact (hlt mm hmm).2
                              · exact Nat.lt_trans (hlt mm hmm).2 (hanc a ha)
                            have hres := ihM ((k, v) :: rest) ((rk, rv) :: ms') h
                              (root :: anc) kb (2 * (anc.length + 1)) body hsz
                              (o1RealizesEntries.cons hk hval ht) hbb hanc' hbody
                            rw [hbytes, hres, toJson.eq_7, toJsonEntries.eq_2,
                              o1_shipped_object_cons]
                            simp only [ByteString.empty_append, ByteString.cons_append,
                              ByteString.append_assoc, encodeShippedMembers]
      · -- items
        intro xs
        cases xs with
        | nil =>
            intro refs h anc b w bs hsz hf hanc hb hok
            cases hf with
            | nil =>
                have hb0 : bs = empty := by
                  have h6 : encodeItems
                      (fun c => encodeRef r Options.compact h b anc c) false w
                      ([] : List Nat) = .ok (empty : Bytes) := rfl
                  rw [h6] at hok
                  exact (Except.ok.inj hok).symm
                rw [hb0, toJsonList.eq_1]
                rfl
        | cons a as =>
            intro refs h anc b w bs hsz hf hanc hb hok
            have hsize : sizeOf (a :: as) = 1 + sizeOf a + sizeOf as := by simp_wf
            have hsa : sizeOf a < n := by omega
            have hsr : sizeOf as < n := by omega
            cases refs with
            | nil => cases hf
            | cons c cs =>
                cases hf with
                | cons hx ht =>
                    obtain ⟨vv, rest, hvv, htail, hbytes⟩ :=
                      o1_encodeItems_cons (fun c => encodeRef r Options.compact h b anc c) w c cs
                        bs hok
                    have hvv' : vv = encodeShipped (toJson r a) :=
                      ihV a h c anc b vv hsa hx (fun x hx' => hanc c (by simp) x hx')
                        (hb c (by simp)) hvv
                    have htail' : rest = encodeShippedElemsTail (toJsonList r as) :=
                      ihIT as cs h anc b w rest hsr ht
                        (fun c' hc' x hx' => hanc c' (by simp [hc']) x hx')
                        (fun c' hc' => hb c' (by simp [hc'])) htail
                    rw [hbytes, hvv', htail', toJsonList.eq_2]
                    rfl
      · -- item tails
        intro xs
        cases xs with
        | nil =>
            intro refs h anc b w bs hsz hf hanc hb hok
            cases hf with
            | nil =>
                have hb0 : bs = empty := by
                  have h6 : encodeItemsTail
                      (fun c => encodeRef r Options.compact h b anc c) false w
                      ([] : List Nat) = .ok (empty : Bytes) := rfl
                  rw [h6] at hok
                  exact (Except.ok.inj hok).symm
                rw [hb0, toJsonList.eq_1]
                rfl
        | cons a as =>
            intro refs h anc b w bs hsz hf hanc hb hok
            have hsize : sizeOf (a :: as) = 1 + sizeOf a + sizeOf as := by simp_wf
            have hsa : sizeOf a < n := by omega
            have hsr : sizeOf as < n := by omega
            cases refs with
            | nil => cases hf
            | cons c cs =>
                cases hf with
                | cons hx ht =>
                    obtain ⟨vv, rest, hvv, htail, hbytes⟩ :=
                      o1_encodeItemsTail_cons (fun c => encodeRef r Options.compact h b anc c) w c
                        cs bs hok
                    have hvv' : vv = encodeShipped (toJson r a) :=
                      ihV a h c anc b vv hsa hx (fun x hx' => hanc c (by simp) x hx')
                        (hb c (by simp)) hvv
                    have htail' : rest = encodeShippedElemsTail (toJsonList r as) :=
                      ihIT as cs h anc b w rest hsr ht
                        (fun c' hc' x hx' => hanc c' (by simp [hc']) x hx')
                        (fun c' hc' => hb c' (by simp [hc'])) htail
                    rw [hbytes, hvv', htail', toJsonList.eq_2]
                    rfl
      · -- members
        intro es
        cases es with
        | nil =>
            intro ms h anc b w bs hsz hf hb hanc hok
            cases hf with
            | nil =>
                have hb0 : bs = empty := by
                  have h6 : encodeMembersPlain r Options.compact h
                      (fun c => encodeRef r Options.compact h b anc c) false w
                      ([] : List (Nat × Nat)) = .ok (empty : Bytes) := rfl
                  rw [h6] at hok
                  exact (Except.ok.inj hok).symm
                rw [hb0, toJsonEntries.eq_1]
                rfl
        | cons kv rest =>
            intro ms h anc b w bs hsz hf hb hanc hok
            obtain ⟨k, v⟩ := kv
            have hc1 : sizeOf ((k, v) :: rest) =
                1 + sizeOf ((k, v) : PyStr × PyValue) + sizeOf rest := by simp_wf
            have hc2 : sizeOf ((k, v) : PyStr × PyValue) = 1 + sizeOf k + sizeOf v := by
              simp_wf
            have hsv : sizeOf v < n := by omega
            have hsr : sizeOf rest < n := by omega
            cases ms with
            | nil => cases hf
            | cons m ms' =>
                obtain ⟨rk, rv⟩ := m
                cases hf with
                | cons hk hval ht =>
                    obtain ⟨body, value, tail, hbody, hvalue, htail, hbytes⟩ :=
                      o1_encodeMembersPlain_cons r Options.compact h
                        (fun c => encodeRef r Options.compact h b anc c) w rk rv ms' bs hok
                    obtain ⟨hbody', hq⟩ := o1_keyBody_str r Options.compact h k rk body hk hbody
                    have hesc : escapeBytes body = encodeCharsShipped k.codePoints := by
                      rw [hbody']
                      exact escapeBytes_utf8Chars k.codePoints
                        (fun c hc => (o1_nonScalar_none k.codePoints).mp hq c hc)
                    have hval' : value = encodeShipped (toJson r v) :=
                      ihV v h rv anc b value hsv hval
                        (fun a ha => hanc rv (by simp) a ha)
                        (hb (rk, rv) (by simp)).2 hvalue
                    have htail' : tail = encodeShippedMembersTail (toJsonEntries r rest) :=
                      ihMT rest ms' h anc b w tail hsr ht
                        (fun m' hm' => hb m' (by simp [hm']))
                        (fun c' hc' a ha => hanc c' (by simp [hc']) a ha) htail
                    rw [hbytes, o1_memberText_compact, hesc, hval', htail', toJsonEntries.eq_2]
                    simp only [ByteString.cons_append, ByteString.append_assoc,
                      o1_colon_append, encodeShippedMembers]
      · -- member tails
        intro es
        cases es with
        | nil =>
            intro ms h anc b w bs hsz hf hb hanc hok
            cases hf with
            | nil =>
                have hb0 : bs = empty := by
                  have h6 : encodeMembersPlainTail r Options.compact h
                      (fun c => encodeRef r Options.compact h b anc c) false w
                      ([] : List (Nat × Nat)) = .ok (empty : Bytes) := rfl
                  rw [h6] at hok
                  exact (Except.ok.inj hok).symm
                rw [hb0, toJsonEntries.eq_1]
                rfl
        | cons kv rest =>
            intro ms h anc b w bs hsz hf hb hanc hok
            obtain ⟨k, v⟩ := kv
            have hc1 : sizeOf ((k, v) :: rest) =
                1 + sizeOf ((k, v) : PyStr × PyValue) + sizeOf rest := by simp_wf
            have hc2 : sizeOf ((k, v) : PyStr × PyValue) = 1 + sizeOf k + sizeOf v := by
              simp_wf
            have hsv : sizeOf v < n := by omega
            have hsr : sizeOf rest < n := by omega
            cases ms with
            | nil => cases hf
            | cons m ms' =>
                obtain ⟨rk, rv⟩ := m
                cases hf with
                | cons hk hval ht =>
                    obtain ⟨body, value, tail, hbody, hvalue, htail, hbytes⟩ :=
                      o1_encodeMembersPlainTail_cons r Options.compact h
                        (fun c => encodeRef r Options.compact h b anc c) w rk rv ms' bs hok
                    obtain ⟨hbody', hq⟩ := o1_keyBody_str r Options.compact h k rk body hk hbody
                    have hesc : escapeBytes body = encodeCharsShipped k.codePoints := by
                      rw [hbody']
                      exact escapeBytes_utf8Chars k.codePoints
                        (fun c hc => (o1_nonScalar_none k.codePoints).mp hq c hc)
                    have hval' : value = encodeShipped (toJson r v) :=
                      ihV v h rv anc b value hsv hval
                        (fun a ha => hanc rv (by simp) a ha)
                        (hb (rk, rv) (by simp)).2 hvalue
                    have htail' : tail = encodeShippedMembersTail (toJsonEntries r rest) :=
                      ihMT rest ms' h anc b w tail hsr ht
                        (fun m' hm' => hb m' (by simp [hm']))
                        (fun c' hc' a ha => hanc c' (by simp [hc']) a ha) htail
                    rw [hbytes, o1_memberText_compact, o1_colon_append, hesc, hval', htail',
                      toJsonEntries.eq_2]
                    simp only [ByteString.cons_append, ByteString.append_assoc,
                      encodeShippedMembersTail]

/-! ### The top-level characterization -/

theorem encodePyValue_eq_encodeShipped (r : FloatRenderers) (v : PyValue) (bs : Bytes)
    (h : encodePyValue r Options.compact v = .ok bs) :
    bs = encodeShipped (toJson r v) := by
  obtain ⟨bs0, h0, hbs⟩ : ∃ bs0 : Bytes,
      encodeRef r Options.compact (Heap.ofValue v).1 1024 [] (Heap.ofValue v).2 = .ok bs0 ∧
      bs = bs0 ++ (if Options.compact.appendNewline then literal [0x0A] else empty) := by
    rw [encodePyValue] at h
    rw [encodeGraph] at h
    split at h
    · rename_i bs0 hok
      exact ⟨bs0, hok, (Except.ok.inj h).symm⟩
    · cases h
  have hbs' : bs = bs0 := by
    rw [hbs, show (if Options.compact.appendNewline then literal [0x0A] else empty)
      = (empty : Bytes) from rfl, ByteString.append_empty]
  obtain ⟨e, root, heq, hbound, hreal⟩ :=
    (o1_addValue_aux (sizeOf v + 1)).1 v ⟨[]⟩ (Nat.lt_succ_self _)
  have hofv : (Heap.ofValue v).1 = (⟨e⟩ : Heap) ∧ (Heap.ofValue v).2 = root := by
    have h1 : Heap.ofValue v = Heap.addValue ⟨[]⟩ v := rfl
    rw [h1, heq]
    exact ⟨rfl, rfl⟩
  obtain ⟨he1, he2⟩ := hofv
  rw [he1, he2] at h0
  have hw := (o1_walk_aux r (sizeOf v + 1)).1 v ⟨e⟩ root [] 1024 bs0
    (Nat.lt_succ_self _) hreal (by simp) hbound h0
  rw [hbs', hw]

/-! ### Validity and round-trip (S1, S2) -/

/-- S1: a successful walk on a `RoundTrips` tree writes a document the reference
parser accepts. -/
theorem dumps_valid (r : FloatRenderers) (v : PyValue) (hr : RoundTrips v)
    (hv : ∀ f, Float.isFinite f = true → RfcNumber (r.valueText f))
    (bs : Bytes) (hbs : encodePyValue r Options.compact v = .ok bs) :
    ∃ j, JsonCodec.decode bs = some j := by
  rw [encodePyValue_eq_encodeShipped r v bs hbs]
  exact ⟨_, S12.decode_encodeShipped (toJson r v) (toJson_encodable r v hr hv)⟩

/-- S2: on a successful compact walk, encode then decode is the identity on the
tree denotation.  The unconditional existential is false: a `RoundTrips` chain deeper
than the budget is refused (`s2_depth_counterexample`, `dumps_roundtrip_false`). -/
theorem dumps_roundtrip (r : FloatRenderers) (v : PyValue) (hr : RoundTrips v)
    (hv : ∀ f, Float.isFinite f = true → RfcNumber (r.valueText f))
    (bs : Bytes) (hbs : encodePyValue r Options.compact v = .ok bs) :
    JsonCodec.decode bs = some (toJson r v) := by
  rw [encodePyValue_eq_encodeShipped r v bs hbs]
  exact S12.decode_encodeShipped (toJson r v) (toJson_encodable r v hr hv)

/-- W1: the compact walk of `.bool true` is the four-byte document `true`. -/
theorem encodePyValue_bool_true :
    encodePyValue testRenderers Options.compact (.bool true) =
      .ok (literal [0x74, 0x72, 0x75, 0x65]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue]
  decide

/-- W2: O1 at the closed instance. -/
example : literal [0x74, 0x72, 0x75, 0x65] =
    encodeShipped (toJson testRenderers (.bool true)) :=
  encodePyValue_eq_encodeShipped testRenderers (.bool true) _
    encodePyValue_bool_true

/-- W3: the container glue, with a two-element list `[true,null]`, no arithmetic. -/
example : encodePyValue testRenderers Options.compact
      (.list [.bool true, .none]) =
    .ok (literal [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x6E, 0x75, 0x6C, 0x6C, 0x5D]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue, Heap.addValues]
  decide

/-- W4: the member glue, a one-member dict `{"a":false}`, no arithmetic. -/
example : encodePyValue testRenderers Options.compact
      (.dict ⟨[(⟨[0x61]⟩, .bool false)]⟩) =
    .ok (literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D]) := by
  simp [encodePyValue, Heap.ofValue, Heap.addValue, Heap.addEntries]
  decide

/-- W5: S1 and S2 at W1; `hv` is `rfcNumber_one`. -/
example : ∃ j, JsonCodec.decode (literal [0x74, 0x72, 0x75, 0x65]) = some j :=
  dumps_valid testRenderers (.bool true) (by unfold RoundTrips; rw [TreeOk.eq_2]; trivial)
    (fun f hf => by simpa [testRenderers] using rfcNumber_one) _
    encodePyValue_bool_true

example : JsonCodec.decode (literal [0x74, 0x72, 0x75, 0x65]) =
    some (toJson testRenderers (.bool true)) :=
  dumps_roundtrip testRenderers (.bool true) (by unfold RoundTrips; rw [TreeOk.eq_2]; trivial)
    (fun f hf => by simpa [testRenderers] using rfcNumber_one) _
    encodePyValue_bool_true

end Zjson.Python.DumpsLaws
