/-
Short-form source observation realization and model arithmetic obligations
for the shipped `writeShortFloat` branch.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatShortResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatModelLemmas
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatLowering
import Zjson.Python.FloatGlue
import Zjson.Python.DumpsLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps

theorem zigShortFormBytes_shortFormObservationRealization
    {ops : FloatPrimitiveOps} (hx3 : FloatX3CompilerBoundary ops) :
    ShortFormObservationRealization (zigShortFormBytes ops) := by
  sorry

theorem float_beq_true_iff_toModel_eq_of_finite {a b : Float}
    (ha : Float.isFinite a = true) (hb : Float.isFinite b = true) :
    (Float.beq a b = true ↔ a.toModel = b.toModel) := by
  sorry

theorem float_ofNat_eq_iff_of_lt_two_pow53 {m m' : Nat}
    (hm : m < 2^53) (hm' : m' < 2^53) :
    Float.ofNat m = Float.ofNat m' ↔ m = m' := by
  sorry

theorem shortRoundToInteger_below_eq_ofNat {x : Float}
    (hfin : Float.isFinite x = true)
    (hlt : Float.lt x 4503599627370496.0 = true)
    (hlo : Float.le (1.0 : Float) (shortRoundToInteger x) = true)
    (hhi : Float.le (shortRoundToInteger x) 9007199254740992.0 = true) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ 2^53 ∧
      shortRoundToInteger x = Float.ofNat m := by
  sorry

theorem float_eq_ofNat_of_range {f : Float}
    (hfin : Float.isFinite f = true)
    (hge : Float.le 4503599627370496.0 f = true)
    (hle : Float.le f 9007199254740992.0 = true) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ 2^53 ∧ f = Float.ofNat m ∧
      (Float.toUInt64 f).toNat = m := by
  sorry

theorem floatShortCandidateIntegrality_proved :
    FloatShortCandidateIntegrality := by
  sorry

theorem floatShortIntegerMatchCompleteness_proved :
    FloatShortIntegerMatchCompleteness := by
  sorry

theorem floatShortSourceHitConverse_proved :
    FloatShortSourceHitConverse := by
  sorry

#print axioms zigShortFormBytes_shortFormObservationRealization
#print axioms float_beq_true_iff_toModel_eq_of_finite
#print axioms float_ofNat_eq_iff_of_lt_two_pow53
#print axioms shortRoundToInteger_below_eq_ofNat
#print axioms float_eq_ofNat_of_range
#print axioms floatShortCandidateIntegrality_proved
#print axioms floatShortIntegerMatchCompleteness_proved
#print axioms floatShortSourceHitConverse_proved

end Zjson.Theory.ZigSubset.Encoder
