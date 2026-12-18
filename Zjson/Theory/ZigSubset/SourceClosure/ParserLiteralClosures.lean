/-
Source-level closure of the shipped parser literal dispatch and literal word
slices (`python/src/zigolean_fused_ext.zig:992-1036`):

* `Parser.literalAt` selects the literal keyword from the leading byte and
  delegates to `Parser.literalWord` with the keyword bytes, the pinned
  little-endian word and the `dom.cached_*` singleton pointer.
* `Parser.literalWord` checks the literal bytes and token-run boundary in the
  eight-byte word path when the document has eight readable bytes from
  `start`, and otherwise uses the bounded byte loop, returning the cursor after
  the literal and the supplied singleton pointer, or refusing at the first
  differing/missing byte or the non-run-end separator.

The exact source slices are pinned below and checked against the working file.
The surface denotation does not cover the literal word's comptime value
parameters; the extended parser and source encoder cover `inline for`
(`InlineForClosure.lean`), while this module keeps the inspected source
transcription with the same source-pin and non-vacuity discipline as
`Encoder.EscapeSource`.
The masked word compare is proved equivalent to the byte loop, the separator
extraction is proved to be the document byte at `after`, and the characteristic
theorems state the exact reference outcome (first differing/missing byte,
otherwise the run-end check at the cursor after the keyword). The witnesses
cover acceptance, differing bytes, missing bytes and a bad separator on both
paths and the `literalAt` first-byte dispatch.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.Encoder.EscapeSource
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.NumberLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open LeanLLVM.JSON
open Zjson.ParserProof.ModelFused

/-- Exact text of `Parser.literalAt`
(`python/src/zigolean_fused_ext.zig:992-1003`),
sha256 `0f101b178b3a0c395caca4a9dadbba15da8004aeb5de7910773468d91b12eabd`. -/
def literalAtFusedSourceText : String :=
  "    inline fn literalAt(\n" ++
  "        self: *Parser,\n" ++
  "        d: [*]const u8,\n" ++
  "        n: u64,\n" ++
  "        start: u64,\n" ++
  "    ) ScanError!Literal {\n" ++
  "        return switch (d[@intCast(start)]) {\n" ++
  "            't' => literalWord(self, d, n, start, \"true\", 0x65757274, dom.cached_true),\n" ++
  "            'f' => literalWord(self, d, n, start, \"false\", 0x65736C6166, dom.cached_false),\n" ++
  "            else => literalWord(self, d, n, start, \"null\", 0x6C6C756E, dom.cached_none),\n" ++
  "        };\n" ++
  "    }\n"

def literalAtFusedSha256 : String :=
  "0f101b178b3a0c395caca4a9dadbba15da8004aeb5de7910773468d91b12eabd"

/-- Exact text of `Parser.literalWord`
(`python/src/zigolean_fused_ext.zig:1005-1036`),
sha256 `d92f749445bf030a03eb7e0ead8e67a7bbcd9fea6fd0bb2172b7ff68cdec1040`. -/
def literalWordFusedSourceText : String :=
  "    inline fn literalWord(\n" ++
  "        self: *Parser,\n" ++
  "        d: [*]const u8,\n" ++
  "        n: u64,\n" ++
  "        start: u64,\n" ++
  "        comptime text: []const u8,\n" ++
  "        comptime word: u64,\n" ++
  "        obj: *PyObject,\n" ++
  "    ) ScanError!Literal {\n" ++
  "        const ln: u64 = text.len;\n" ++
  "        const after = start + ln;\n" ++
  "        if (start + 8 <= n) {\n" ++
  "            const w = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(start)))).*;\n" ++
  "            const mask: u64 = (@as(u64, 1) << @as(u6, 8 * ln)) - 1;\n" ++
  "            if ((w & mask) != word) {\n" ++
  "                inline for (0..ln) |e| {\n" ++
  "                    if (d[@intCast(start + e)] != text[e])\n" ++
  "                        return self.fail(sink.reason_bad_literal, start + e);\n" ++
  "                }\n" ++
  "            }\n" ++
  "            const sep: u8 = @intCast((w >> @as(u6, 8 * ln)) & 0xFF);\n" ++
  "            if (!isRunEnd(sep)) return self.fail(sink.reason_bad_literal, after);\n" ++
  "        } else {\n" ++
  "            inline for (0..ln) |e| {\n" ++
  "                if (start + e >= n or d[@intCast(start + e)] != text[e])\n" ++
  "                    return self.fail(sink.reason_bad_literal, start + e);\n" ++
  "            }\n" ++
  "            if (after < n and !isRunEnd(d[@intCast(after)]))\n" ++
  "                return self.fail(sink.reason_bad_literal, after);\n" ++
  "        }\n" ++
  "        return .{ .after = after, .obj = obj };\n" ++
  "    }\n"

def literalWordFusedSha256 : String :=
  "d92f749445bf030a03eb7e0ead8e67a7bbcd9fea6fd0bb2172b7ff68cdec1040"

theorem literalSource_pin_shape :
    literalAtFusedSha256.length = 64 ∧
      literalWordFusedSha256.length = 64 := by
  decide

/-! The frozen source slices occur verbatim in the shipped working file. -/
#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  for (name, text) in
      [("Parser.literalAt", literalAtFusedSourceText),
       ("Parser.literalWord", literalWordFusedSourceText)] do
    if text.length == 0 || (src.splitOn text).length ≤ 1 then
      throw (IO.userError s!"parser literal source pin missing: {name}")

/-! ## Source model -/

/-- The eight little-endian bytes of the source's aligned word load at
`start`; the fast branch only reads this word when `start + 8 ≤ bs.size`. -/
def literalWordBytes (bs : Bytes) (start : Nat) : List UInt8 :=
  (List.range 8).map (fun k => (bs[start + k]?).getD 0)

/-- The source's little-endian eight-byte word loaded at `start`. -/
def literalWordAt (bs : Bytes) (start : Nat) : Nat :=
  Zjson.Theory.ZigSubset.Encoder.littleWord (literalWordBytes bs start)

/-- The low `ln`-byte mask for the shipped literal lengths `ln < 8`. -/
def literalMask (ln : Nat) : Nat := 2 ^ (8 * ln) - 1

/-- The separator byte shifted out of the loaded word. -/
def literalSep (w ln : Nat) : Nat := (w >>> (8 * ln)) &&& 0xFF

/-- The literal-word outcome: the cursor and cached singleton on acceptance, or
the refusal offset at `sink.reason_bad_literal`. -/
inductive LiteralOutcome where
  | ok (after obj : Nat)
  | badLiteral (offset : Nat)
deriving Repr, DecidableEq

/-- The source `Parser.literalWord` body at a document byte string whose length
is the parser's `n`.  `text` and `word` are the comptime keyword bytes and
little-endian word; `obj` is the supplied cached singleton pointer token. -/
def literalWordSource (bs : Bytes) (start : Nat) (text : List UInt8)
    (word : Nat) (obj : Nat) : LiteralOutcome :=
  let ln := text.length
  let after := start + ln
  if start + 8 ≤ bs.size then
    let w := literalWordAt bs start
    let sep := literalSep w ln
    if (w &&& literalMask ln) ≠ word then
      match literalCheck bs start 0 text with
      | some off => .badLiteral off
      | none =>
          if Zjson.ParserProof.ModelFused.isRunEnd (UInt8.ofNat sep) then
            .ok after obj
          else .badLiteral after
    else
      if Zjson.ParserProof.ModelFused.isRunEnd (UInt8.ofNat sep) then
        .ok after obj
      else .badLiteral after
  else
    match literalCheck bs start 0 text with
    | some off => .badLiteral off
    | none =>
        if after < bs.size then
          if Zjson.ParserProof.ModelFused.isRunEnd (bs[after]?.getD 0) then
            .ok after obj
          else .badLiteral after
        else .ok after obj

/-- The source `Parser.literalAt` dispatch: `t` and `f` select their keywords,
and the `else` arm selects `null` (so any non-`t`/`f` lead byte starts the
`null` literal check). -/
def literalAtSource (bs : Bytes) (start : Nat)
    (objTrue objFalse objNull : Nat) : LiteralOutcome :=
  if bs[start]? = some 0x74 then
    literalWordSource bs start [0x74, 0x72, 0x75, 0x65] 0x65757274 objTrue
  else if bs[start]? = some 0x66 then
    literalWordSource bs start [0x66, 0x61, 0x6C, 0x73, 0x65]
      0x65736C6166 objFalse
  else
    literalWordSource bs start [0x6E, 0x75, 0x6C, 0x6C] 0x6C6C756E objNull

/-! ## Source branch equations -/

/-- In the eight-byte word path, the source loads the word, checks the masked
prefix against the comptime word, names the first differing byte through
`literalCheck`, and checks the separator at `after`. -/
theorem literalWordSource_fast (bs : Bytes) (start : Nat)
    (text : List UInt8) (word obj : Nat)
    (hfast : start + 8 ≤ bs.size) :
    literalWordSource bs start text word obj =
      let ln := text.length
      let after := start + ln
      let w := literalWordAt bs start
      let sep := literalSep w ln
      if (w &&& literalMask ln) ≠ word then
        match literalCheck bs start 0 text with
        | some off => .badLiteral off
        | none =>
            if Zjson.ParserProof.ModelFused.isRunEnd (UInt8.ofNat sep) then
              .ok after obj
            else .badLiteral after
      else
        if Zjson.ParserProof.ModelFused.isRunEnd (UInt8.ofNat sep) then
          .ok after obj
        else .badLiteral after := by
  unfold literalWordSource
  rw [if_pos hfast]

/-- In the bounded tail path, the source checks each literal byte and then
checks the separator when a byte follows the literal. -/
theorem literalWordSource_slow (bs : Bytes) (start : Nat)
    (text : List UInt8) (word obj : Nat)
    (hslow : ¬ start + 8 ≤ bs.size) :
    literalWordSource bs start text word obj =
      match literalCheck bs start 0 text with
      | some off => .badLiteral off
      | none =>
          if start + text.length < bs.size then
            if Zjson.ParserProof.ModelFused.isRunEnd
                (bs[start + text.length]?.getD 0) then
              .ok (start + text.length) obj
            else .badLiteral (start + text.length)
          else .ok (start + text.length) obj := by
  unfold literalWordSource
  rw [if_neg hslow]

/-- The `literalAt` first-byte cases and the `else` arm selecting `null`. -/
theorem literalAtSource_cases (bs : Bytes) (start : Nat)
    (objTrue objFalse objNull : Nat) :
    (bs[start]? = some 0x74 →
      literalAtSource bs start objTrue objFalse objNull =
        literalWordSource bs start [0x74, 0x72, 0x75, 0x65]
          0x65757274 objTrue) ∧
    (bs[start]? = some 0x66 →
      literalAtSource bs start objTrue objFalse objNull =
        literalWordSource bs start [0x66, 0x61, 0x6C, 0x73, 0x65]
          0x65736C6166 objFalse) ∧
    (∀ b, bs[start]? = some b → b ≠ 0x74 → b ≠ 0x66 →
      literalAtSource bs start objTrue objFalse objNull =
        literalWordSource bs start [0x6E, 0x75, 0x6C, 0x6C]
          0x6C6C756E objNull) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [literalAtSource, h]
  · intro h; simp [literalAtSource, h]
  · intro b hb hbT hbF
    simp [literalAtSource, hb, hbT, hbF]

/-! ## Little-endian word and separator laws -/

private abbrev littleWord := Zjson.Theory.ZigSubset.Encoder.littleWord

private theorem littleWord_nil : littleWord [] = 0 := rfl

private theorem littleWord_cons (b : UInt8) (bs : List UInt8) :
    littleWord (b :: bs) = b.toNat + 256 * littleWord bs := rfl

private theorem literalWordBytes_length (bs : Bytes) (start : Nat) :
    (literalWordBytes bs start).length = 8 := by
  simp [literalWordBytes]

private theorem literalWordBytes_getElem? (bs : Bytes) (start : Nat) {k : Nat}
    (hk : k < 8) :
    (literalWordBytes bs start)[k]? =
      some ((bs[start + k]?).getD 0) := by
  rw [literalWordBytes, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem literalWordBytes_getD (bs : Bytes) (start : Nat) {k : Nat}
    (hk : k < 8) :
    (literalWordBytes bs start).getD k 0 = (bs[start + k]?).getD 0 := by
  rw [List.getD_eq_getElem?_getD, literalWordBytes_getElem? bs start hk]
  rfl

private theorem getElem?_eq_some_getD (bs : Bytes) {i : Nat}
    (hlt : i < bs.size) :
    bs[i]? = some ((bs[i]?).getD 0) := by
  cases h : bs[i]? with
  | some c => simp
  | none =>
      exfalso
      have hdata : bs.data[i]? = none := by
        rw [← ByteString.getElem?_eq_data]; exact h
      have hle : bs.data.size ≤ i := Array.getElem?_eq_none_iff.mp hdata
      rw [ByteString.size_eq_data] at hlt
      omega

/-- The low-`n`-byte remainder of a little-endian word is the word of its first
`n` bytes. -/
private theorem littleWord_take_mod (l : List UInt8) :
    ∀ n, littleWord l % 256 ^ n = littleWord (l.take n) := by
  intro n
  induction n generalizing l with
  | zero => simp [littleWord_nil, Nat.mod_one]
  | succ n ih =>
      cases l with
      | nil => simp [littleWord_nil]
      | cons b bs =>
          simp only [List.take_succ_cons, littleWord_cons]
          rw [show (256 : Nat) ^ (n + 1) = 256 * 256 ^ n by
            rw [Nat.pow_succ, Nat.mul_comm]]
          let x := littleWord bs
          have hb : b.toNat < 256 := by simpa using b.toNat_lt
          have hxlt : x % 256 ^ n < 256 ^ n :=
            Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 256))
          have hmod :
              (b.toNat + 256 * x) % (256 * 256 ^ n) =
                b.toNat + 256 * (x % 256 ^ n) := by
            have hx : x = x % 256 ^ n + 256 ^ n * (x / 256 ^ n) := by
              rw [Nat.mod_add_div x (256 ^ n)]
            have hx' : b.toNat + 256 * x =
                b.toNat + 256 * (x % 256 ^ n + 256 ^ n * (x / 256 ^ n)) :=
              congrArg (fun t => b.toNat + 256 * t) hx
            have hsum : b.toNat + 256 * x =
                (b.toNat + 256 * (x % 256 ^ n)) +
                  (256 * 256 ^ n) * (x / 256 ^ n) := by
              rw [hx', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
            calc
              (b.toNat + 256 * x) % (256 * 256 ^ n)
                  = ((b.toNat + 256 * (x % 256 ^ n)) +
                      (256 * 256 ^ n) * (x / 256 ^ n)) % (256 * 256 ^ n) := by
                        rw [hsum]
              _ = (b.toNat + 256 * (x % 256 ^ n)) % (256 * 256 ^ n) := by
                        rw [Nat.add_mul_mod_self_left]
              _ = b.toNat + 256 * (x % 256 ^ n) := by
                        rw [Nat.mod_eq_of_lt]
                        have h1 : b.toNat + 256 * (x % 256 ^ n) <
                            256 + 256 * (x % 256 ^ n) := by omega
                        have h2 : (256 : Nat) + 256 * (x % 256 ^ n) =
                            256 * (x % 256 ^ n + 1) := by
                          rw [Nat.mul_add, Nat.mul_one,
                            Nat.add_comm 256 (256 * (x % 256 ^ n))]
                        have h3 : (256 : Nat) * (x % 256 ^ n + 1) ≤
                            256 * 256 ^ n :=
                          Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hxlt)
                        omega
          rw [hmod, ih bs]

/-- Two byte lists of the same length with the same little-endian word are
equal. -/
private theorem littleWord_eq_of_eq_length {l1 l2 : List UInt8}
    (hlen : l1.length = l2.length)
    (hw : littleWord l1 = littleWord l2) : l1 = l2 := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < l1.length
  · have hk2 : k < l2.length := by omega
    have hl1 : l1[k]? = some l1[k] := List.getElem?_eq_getElem hk
    have hl2 : l2[k]? = some l2[k] := List.getElem?_eq_getElem hk2
    have hb1 := Zjson.Theory.ZigSubset.Encoder.littleWord_byte l1 hk
    have hb2 := Zjson.Theory.ZigSubset.Encoder.littleWord_byte l2 hk2
    have hgd1 : l1.getD k 0 = l1[k] := by
      rw [List.getD_eq_getElem?_getD, hl1]; rfl
    have hgd2 : l2.getD k 0 = l2[k] := by
      rw [List.getD_eq_getElem?_getD, hl2]; rfl
    have hto : (l1[k]).toNat = (l2[k]).toNat := by
      have h1 : (littleWord l1 / 256 ^ k) % 256 = (l1.getD k 0).toNat := hb1
      have h2 : (littleWord l2 / 256 ^ k) % 256 = (l2.getD k 0).toNat := hb2
      rw [hgd1] at h1
      rw [hgd2] at h2
      rw [← h1, ← h2, hw]
    have heq : l1[k] = l2[k] := UInt8.toNat_inj.mp hto
    rw [hl1, hl2, heq]
  · have hk2 : ¬ k < l2.length := by omega
    rw [List.getElem?_eq_none_iff.mpr (by omega),
      List.getElem?_eq_none_iff.mpr (by omega)]

private theorem literalWordBytes_getElem?_eq_bs (bs : Bytes) (start : Nat)
    {k : Nat} (hk8 : k < 8) (hfast : start + 8 ≤ bs.size) :
    (literalWordBytes bs start)[k]? = bs[start + k]? := by
  rw [literalWordBytes_getElem? bs start hk8]
  have hlt : start + k < bs.size := by omega
  rw [getElem?_eq_some_getD bs hlt]
  simp

/-- The first `text.length` bytes of the loaded word equal `text` exactly when
the byte loop finds no mismatch. -/
private theorem literalWordBytes_take_eq_iff_check_none (bs : Bytes)
    (start : Nat) (text : List UInt8) (hlen : text.length < 8)
    (hfast : start + 8 ≤ bs.size) :
    (literalWordBytes bs start).take text.length = text ↔
      literalCheck bs start 0 text = none := by
  constructor
  · intro htake
    apply Zjson.ParserProof.ModelFused.literalCheck_none_of_getElem? bs start 0 text
    intro k b hk htext
    have hk8 : k < 8 := by omega
    have htk : ((literalWordBytes bs start).take text.length)[k]? = some b := by
      rw [htake]; exact htext
    rw [List.getElem?_take, if_pos hk] at htk
    rw [literalWordBytes_getElem?_eq_bs bs start hk8 hfast] at htk
    simpa using htk
  · intro hcheck
    apply Zjson.ParserProof.ModelFused.list_take_eq_of_getElem?
      (l := literalWordBytes bs start) (x := text) (n := text.length) rfl
    intro k b hk htext
    have hk8 : k < 8 := by omega
    have hbs := Zjson.ParserProof.ModelFused.literalCheck_none_getElem?
      bs start 0 text hcheck k b hk htext
    have hbs' : bs[start + k]? = some b := by simpa using hbs
    rw [literalWordBytes_getElem?_eq_bs bs start hk8 hfast, hbs']

/-- The source fast-path masked word compare succeeds exactly when the byte loop
finds no mismatch, for the shipped admissible literal lengths. -/
private theorem mask_eq_word_iff (bs : Bytes) (start : Nat)
    (text : List UInt8) (word : Nat) (hlen : text.length < 8)
    (hfast : start + 8 ≤ bs.size)
    (hword : word = littleWord text) :
    (literalWordAt bs start &&& literalMask text.length) = word ↔
      literalCheck bs start 0 text = none := by
  unfold literalWordAt literalMask
  rw [Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ (8 * text.length) = 256 ^ text.length by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]]
  rw [littleWord_take_mod (literalWordBytes bs start) text.length]
  constructor
  · intro heq
    apply (literalWordBytes_take_eq_iff_check_none bs start text hlen hfast).mp
    apply littleWord_eq_of_eq_length (l1 := (literalWordBytes bs start).take text.length)
    · rw [List.length_take, literalWordBytes_length]
      simp [Nat.min_eq_left (Nat.le_of_lt hlen)]
    · rw [heq, hword]
  · intro hcheck
    rw [(literalWordBytes_take_eq_iff_check_none bs start text hlen hfast).mpr
      hcheck, hword]

/-- The separator byte extracted from the loaded word is the document byte at
`after` in the fast path. -/
private theorem literalSep_eq_getD (bs : Bytes) (start : Nat) {ln : Nat}
    (hln : ln < 8) (hfast : start + 8 ≤ bs.size) :
    literalSep (literalWordAt bs start) ln = ((bs[start + ln]?).getD 0).toNat := by
  unfold literalSep literalWordAt
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ (8 * ln) = 256 ^ ln by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]]
  rw [show (2 : Nat) ^ 8 = 256 by decide]
  rw [Zjson.Theory.ZigSubset.Encoder.littleWord_byte
    (literalWordBytes bs start) (by simpa [literalWordBytes] using hln)]
  rw [literalWordBytes_getD bs start hln]

/-- In the fast path, with the shipped keyword word, the masked word compare is
exactly the byte-loop check and the result is the reference literal outcome. -/
theorem literalWordSource_fast_characteristic (bs : Bytes) (start : Nat)
    (text : List UInt8) (word obj : Nat)
    (hlen : text.length < 8) (hfast : start + 8 ≤ bs.size)
    (hword : word = littleWord text) :
    literalWordSource bs start text word obj =
      match literalCheck bs start 0 text with
      | some off => .badLiteral off
      | none =>
          if Zjson.ParserProof.ModelFused.isRunEnd
              (bs[start + text.length]?.getD 0) then
            .ok (start + text.length) obj
          else .badLiteral (start + text.length) := by
  rw [literalWordSource_fast _ _ _ _ _ hfast]
  have hmask := mask_eq_word_iff bs start text word hlen hfast hword
  have hsep := literalSep_eq_getD bs start (ln := text.length) hlen hfast
  cases hc : literalCheck bs start 0 text with
  | some off =>
      have hne : (literalWordAt bs start &&& literalMask text.length) ≠ word := by
        intro heq
        have := hmask.mp heq
        rw [hc] at this
        cases this
      simp [hne]
  | none =>
      have heq : (literalWordAt bs start &&& literalMask text.length) = word :=
        hmask.mpr hc
      have hnot : ¬ (literalWordAt bs start &&& literalMask text.length) ≠ word := by
        intro h; exact h heq
      simp [hnot, hsep, UInt8.ofNat_toNat]

/-- The source literal-word result over every admissible document and keyword is
exactly the reference literal outcome: first mismatch/missing byte, otherwise
the run-end check at the cursor after the keyword. -/
theorem literalWordSource_characteristic (bs : Bytes) (start : Nat)
    (text : List UInt8) (word obj : Nat)
    (hlen : text.length < 8) (hword : word = littleWord text) :
    literalWordSource bs start text word obj =
      match literalCheck bs start 0 text with
      | some off => .badLiteral off
      | none =>
          match bs[start + text.length]? with
          | some c =>
              if Zjson.ParserProof.ModelFused.isRunEnd c then
                .ok (start + text.length) obj
              else .badLiteral (start + text.length)
          | none => .ok (start + text.length) obj := by
  by_cases hfast : start + 8 ≤ bs.size
  · rw [literalWordSource_fast_characteristic bs start text word obj hlen hfast hword]
    cases hc : literalCheck bs start 0 text with
    | some off => rfl
    | none =>
        have hlt : start + text.length < bs.size := by omega
        have hsome := getElem?_eq_some_getD bs hlt
        rw [hsome]
        rfl
  · rw [literalWordSource_slow bs start text word obj hfast]
    cases hc : literalCheck bs start 0 text with
    | some off => rfl
    | none =>
        by_cases ha : start + text.length < bs.size
        · have hsome := getElem?_eq_some_getD bs ha
          rw [if_pos ha, hsome]
          rfl
        · have hle : bs.size ≤ start + text.length := by omega
          have hnone : bs[start + text.length]? = none := by
            rw [ByteString.getElem?_eq_data, Array.getElem?_eq_none_iff]
            rwa [← ByteString.size_eq_data]
          rw [if_neg ha, hnone]

/-! ## Non-vacuity witnesses -/

private abbrev trueText : List UInt8 := [0x74, 0x72, 0x75, 0x65]
private abbrev falseText : List UInt8 := [0x66, 0x61, 0x6C, 0x73, 0x65]
private abbrev nullText : List UInt8 := [0x6E, 0x75, 0x6C, 0x6C]

/-- The three call sites' comptime keyword bytes have the shipped lengths and
little-endian words; every length is below the eight-byte word path's u6
shift bound in the valid source parameters. -/
theorem shippedLiteralWords :
    trueText.length = 4 ∧
      Zjson.Theory.ZigSubset.Encoder.littleWord trueText = 0x65757274 ∧
    falseText.length = 5 ∧
      Zjson.Theory.ZigSubset.Encoder.littleWord falseText = 0x65736C6166 ∧
    nullText.length = 4 ∧
      Zjson.Theory.ZigSubset.Encoder.littleWord nullText = 0x6C6C756E ∧
    trueText.length < 8 ∧ falseText.length < 8 ∧ nullText.length < 8 := by
  decide

theorem witness_literalWord_fast_accept :
    literalWordSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20, 0, 0, 0])
        0 trueText 0x65757274 41 = .ok 4 41 := by
  rw [literalWordSource_fast _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_fast_bad_separator :
    literalWordSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x41, 0, 0, 0])
        0 trueText 0x65757274 41 = .badLiteral 4 := by
  rw [literalWordSource_fast _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_fast_mismatch :
    literalWordSource (ByteString.literal [0x74, 0x72, 0x78, 0x65, 0x20, 0, 0, 0])
        0 trueText 0x65757274 41 = .badLiteral 2 := by
  rw [literalWordSource_fast _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_tail_accept_eof :
    literalWordSource (ByteString.literal [0x74, 0x72, 0x75, 0x65])
        0 trueText 0x65757274 41 = .ok 4 41 := by
  rw [literalWordSource_slow _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_tail_accept_separator :
    literalWordSource (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C, 0x2C])
        0 nullText 0x6C6C756E 43 = .ok 4 43 := by
  rw [literalWordSource_slow _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_tail_missing :
    literalWordSource (ByteString.literal [0x74, 0x72])
        0 trueText 0x65757274 41 = .badLiteral 2 := by
  rw [literalWordSource_slow _ _ _ _ _ (by decide)]
  decide

theorem witness_literalWord_tail_bad_separator :
    literalWordSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x41, 0, 0])
        0 trueText 0x65757274 41 = .badLiteral 4 := by
  rw [literalWordSource_slow _ _ _ _ _ (by decide)]
  decide

theorem witness_literalAt_dispatch :
    literalAtSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20])
        0 41 42 43 = .ok 4 41 ∧
    literalAtSource (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65, 0x20])
        0 41 42 43 = .ok 5 42 ∧
    literalAtSource (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C, 0x20])
        0 41 42 43 = .ok 4 43 ∧
    literalAtSource (ByteString.literal [0x78, 0x74, 0x72, 0x75, 0x65])
        0 41 42 43 = .badLiteral 0 := by
  decide

end Zjson.Theory.ZigSubset.SourceClosure
