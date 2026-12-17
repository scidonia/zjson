/-
Source denotation of the shipped fused-extension `pow10` table
(`python/src/zigolean_fused_ext.zig:154-158`), the 23-entry exact f64 power-of-ten
lookup table used by the number parser.

The initializer is parsed by `ComptimeTables`' restricted initializer parser
(the slice is pinned in `Encoded.pow10FusedSourceText` and checked by
`Checks.lean`); every `1eK` literal is converted to its exact IEEE-754 binary64
bit pattern by `ComptimeTables`' exact-decimal conversion, evaluated to a
table value, and compared against the recorded `pow10FusedTable`. The bit
patterns are also proved equal to the actual IEEE-754 encodings of the source
float values, giving a non-vacuous source-to-table link.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ComptimeTables

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

/-! ## Recorded f64 table -/

/-- The 23 exact powers of ten in source order as IEEE-754 binary64 bits. -/
def pow10FusedBits : List Nat :=
  [ 0x3FF0000000000000, 0x4024000000000000, 0x4059000000000000,
    0x408F400000000000, 0x40C3880000000000, 0x40F86A0000000000,
    0x412E848000000000, 0x416312D000000000, 0x4197D78400000000,
    0x41CDCD6500000000, 0x4202A05F20000000, 0x42374876E8000000,
    0x426D1A94A2000000, 0x42A2309CE5400000, 0x42D6BCC41E900000,
    0x430C6BF526340000, 0x4341C37937E08000, 0x4376345785D8A000,
    0x43ABC16D674EC800, 0x43E158E460913D00, 0x4415AF1D78B58C40,
    0x444B1AE4D6E2EF50, 0x4480F0CF064DD592 ]

/-- The same values as `Float` literals in source order. -/
def pow10FusedFloats : List Float :=
  [ 1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7,
    1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22 ]

/-- The recorded table data in `TableDecl` form. -/
def pow10FusedTable : TableDecl :=
  { name := "pow10"
    ty := .array 23 .f64
    value := .array (pow10FusedBits.map fun bits => .scalar bits) }

/-- The initializer AST produced from the pinned source slice. -/
def pow10FusedInitItem : CItem :=
  .constExpr "pow10" none
    (.arrayLit (some .f64) (pow10FusedBits.map CExpr.floatLit))

/-! ## Source parsing and evaluation -/

#guard parseCItemSource pow10FusedSourceText == some pow10FusedInitItem

#guard (evalItemVal [] pow10FusedInitItem).bind CVal.toTableVal? ==
  some pow10FusedTable.value

set_option maxHeartbeats 1000000 in
theorem pow10Fused_source_init_denotation :
    (evalItemVal [] pow10FusedInitItem).bind CVal.toTableVal? =
      some pow10FusedTable.value := by
  rfl

/-- The recorded bit patterns are the IEEE-754 binary64 encodings of the
source literals `1e0` through `1e22`. -/
theorem pow10Fused_bits_are_ieee :
    pow10FusedFloats.length = 23 ∧
      pow10FusedBits.length = 23 ∧
      pow10FusedFloats = pow10FusedBits.map
        (fun bits => Float.ofBits (UInt64.ofNat bits)) := by
  decide

/-- Non-vacuity witnesses: the table has 23 entries, its first and last entries
are the exact bit patterns of `1e0` and `1e22`, and the table declaration is
well formed. -/
theorem witness_pow10Fused_table :
    pow10FusedBits.length = 23 ∧
      pow10FusedBits[0]? = some 0x3FF0000000000000 ∧
      pow10FusedBits[22]? = some 0x4480F0CF064DD592 ∧
      pow10FusedTable.wf = true := by
  decide

#print axioms pow10Fused_source_init_denotation
#print axioms pow10Fused_bits_are_ieee
#print axioms witness_pow10Fused_table

end Zjson.Theory.ZigSubset.SourceClosure
