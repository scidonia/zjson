/-
Source refinement of the shipped option-bit reader
`Options.fromBits` (`python/src/zigolean_dumps.zig:48-64`, method at `55-63`,
sha256 of lines 55-63 `1a826ee8…f5e99c`) against D1's
`Zjson.Python.Dumps.Options.ofBits`.

The adapter's `optionFromObject` (`python/src/zigolean_json_ext.zig:1419-1450`,
sha256 of lines 1419-1450 `06afe391…ee1da42`) converts the Python `option`
argument to a `u64` before calling this function; its `None` / exact-`int` /
negative / non-int rules are a CPython-ABI obligation and are not proved here.
This module proves only the pure source bit reader and its exact option record
correspondence; the five masks are the shipped `OPT_*` values 1, 4, 32, 64 and
1024.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of the `Options.fromBits` method (`zigolean_dumps.zig:55-63`),
sha256 `1a826ee83736ea41b53b32dbaa963b5efb05337e854a93461ed7588a8bf5e99c`. -/
def optionsFromBitsSourceText : String :=
  "    pub fn fromBits(bits: u64) Options {\n" ++
  "        return .{\n" ++
  "            .indent_2 = bits & opt_indent_2 != 0,\n" ++
  "            .non_str_keys = bits & opt_non_str_keys != 0,\n" ++
  "            .sort_keys = bits & opt_sort_keys != 0,\n" ++
  "            .strict_integer = bits & opt_strict_integer != 0,\n" ++
  "            .append_newline = bits & opt_append_newline != 0,\n" ++
  "        };\n" ++
  "    }\n"

/-! ## Source option record -/

/-- The shipped `Options` struct fields, in source order. -/
structure SourceOptions where
  indent2 : Bool := false
  nonStrKeys : Bool := false
  sortKeys : Bool := false
  strictInteger : Bool := false
  appendNewline : Bool := false
deriving DecidableEq, Repr

/-- The five shipped `OPT_*` masks (`zigolean_dumps.zig:41-45`). -/
def optIndent2 : Nat := 1
def optNonStrKeys : Nat := 4
def optSortKeys : Nat := 32
def optStrictInteger : Nat := 64
def optAppendNewline : Nat := 1024

/-- The source `Options.fromBits`: each field is `(bits & mask) != 0`. -/
def SourceOptions.fromBits (bits : Nat) : SourceOptions :=
  { indent2 := (bits &&& optIndent2) != 0
    nonStrKeys := (bits &&& optNonStrKeys) != 0
    sortKeys := (bits &&& optSortKeys) != 0
    strictInteger := (bits &&& optStrictInteger) != 0
    appendNewline := (bits &&& optAppendNewline) != 0 }

/-- The D1 option record corresponding to a source option record. -/
def SourceOptions.toModel (o : SourceOptions) : Zjson.Python.Dumps.Options :=
  { indent2 := o.indent2
    nonStrKeys := o.nonStrKeys
    sortKeys := o.sortKeys
    strictInteger := o.strictInteger
    appendNewline := o.appendNewline }

/-! ## One-bit mask lemma -/

private theorem and_two_pow_eq_if (bits k : Nat) :
    bits &&& 2 ^ k = if bits.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hb : bits.testBit k = true
  · by_cases hik : i = k
    · subst hik
      simp [Nat.testBit_and, hb]
    · have hki : k ≠ i := Ne.symm hik
      simp [Nat.testBit_and, hb, hki]
  · have hb' : bits.testBit k = false := by
      cases h : bits.testBit k <;> simp_all
    by_cases hik : i = k
    · subst hik
      simp [Nat.testBit_and, hb']
    · have hki : k ≠ i := Ne.symm hik
      simp [Nat.testBit_and, hb', hki]

private theorem and_two_pow_ne_zero_iff (bits k : Nat) :
    (bits &&& 2 ^ k) ≠ 0 ↔ bits.testBit k = true := by
  rw [and_two_pow_eq_if bits k]
  by_cases hb : bits.testBit k = true
  · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    simp [hb]
  · have hb' : bits.testBit k = false := by
      cases h : bits.testBit k <;> simp_all
    simp [hb']

private theorem bne_zero_eq_testBit (bits k : Nat) :
    ((bits &&& 2 ^ k) != 0) = bits.testBit k := by
  by_cases hb : bits.testBit k = true
  · have hne : (bits &&& 2 ^ k) ≠ 0 := (and_two_pow_ne_zero_iff bits k).mpr hb
    simp [bne_iff_ne, hb, hne]
  · have hb' : bits.testBit k = false := by
      cases h : bits.testBit k <;> simp_all
    have hz : (bits &&& 2 ^ k) = 0 := by
      rw [and_two_pow_eq_if bits k, hb']
      rfl
    simp [hb', hz]

private theorem optIndent2_eq_pow : optIndent2 = 2 ^ 0 := rfl
private theorem optNonStrKeys_eq_pow : optNonStrKeys = 2 ^ 2 := rfl
private theorem optSortKeys_eq_pow : optSortKeys = 2 ^ 5 := rfl
private theorem optStrictInteger_eq_pow : optStrictInteger = 2 ^ 6 := rfl
private theorem optAppendNewline_eq_pow : optAppendNewline = 2 ^ 10 := rfl

/-- The source bit reader refines D1's `Options.ofBits` for every bit word. -/
theorem sourceOptions_fromBits_refines (bits : Nat) :
    (SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits := by
  have h1 : ((bits &&& optIndent2) != 0) = bits.testBit 0 := by
    rw [optIndent2_eq_pow, bne_zero_eq_testBit]
  have h2 : ((bits &&& optNonStrKeys) != 0) = bits.testBit 2 := by
    rw [optNonStrKeys_eq_pow, bne_zero_eq_testBit]
  have h5 : ((bits &&& optSortKeys) != 0) = bits.testBit 5 := by
    rw [optSortKeys_eq_pow, bne_zero_eq_testBit]
  have h6 : ((bits &&& optStrictInteger) != 0) = bits.testBit 6 := by
    rw [optStrictInteger_eq_pow, bne_zero_eq_testBit]
  have h10 : ((bits &&& optAppendNewline) != 0) = bits.testBit 10 := by
    rw [optAppendNewline_eq_pow, bne_zero_eq_testBit]
  simp [SourceOptions.fromBits, SourceOptions.toModel,
    Zjson.Python.Dumps.Options.ofBits, h1, h2, h5, h6, h10]

/-- Source bit-reader witness matching D1's W1 option witness. -/
theorem witness_sourceOptions_bits :
    (SourceOptions.fromBits 0).indent2 = false ∧
    (SourceOptions.fromBits 65).indent2 = true ∧
    (SourceOptions.fromBits 65).strictInteger = true ∧
    (SourceOptions.fromBits 1024).appendNewline = true ∧
    (SourceOptions.fromBits 16).indent2 = false := by
  decide

#print axioms sourceOptions_fromBits_refines
#print axioms witness_sourceOptions_bits

end Zjson.Theory.ZigSubset.Encoder
