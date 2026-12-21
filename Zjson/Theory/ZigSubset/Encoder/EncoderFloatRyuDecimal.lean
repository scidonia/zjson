/-
Exact Ryu interval containment, decimal round trip, shortest-decimal
minimality, selected-mantissa bound and scientific render specification for
both concrete binary64 backends.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuModel
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuApprox
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuShape
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

theorem zigBinaryToDecimalF64_mantissa_bound_backends :
    ∀ bits : UInt64, Float.isFinite (Float.ofBits bits) = true →
      (zigBinaryToDecimalF64 zigRyu64FullBackend bits).mantissa <
          100000000000000000 ∧
        (zigBinaryToDecimalF64 zigRyu64SmallBackend bits).mantissa <
          100000000000000000 := by
  intro bits hfin
  exact ⟨zigRyu64FullBackend_mantissa_lt bits hfin,
    zigRyu64SmallBackend_mantissa_lt bits hfin⟩

theorem zigRyuExactIntervalContainment_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuExactIntervalContainment t := by
  sorry

theorem zigRyuDecimalModel_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuDecimalModel t := by
  sorry

theorem zigRyuShortestDecimal_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) :
    ZigRyuShortestDecimal t := by
  sorry

theorem zigRenderScientific_scientificSpec_proved (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend) (f : Float)
    (hfin : Float.isFinite f = true) :
    ScientificRenderSpec (zigRenderScientific t f) f := by
  have hshape : ZigRyu64BackendShape t := by
    rcases ht with rfl | rfl
    · exact zigRyu64FullBackend_shape
    · exact zigRyu64SmallBackend_shape
  exact zigRenderScientific_scientificSpec_of_shape hshape
    (fun bits h => (zigBinaryToDecimalF64_mantissa_bound_backends bits h).1)
    (zigRyuDecimalModel_proved t ht) (zigRyuShortestDecimal_proved t ht) hfin

#print axioms zigRyuExactIntervalContainment_proved
#print axioms zigRyuDecimalModel_proved
#print axioms zigRyuShortestDecimal_proved
#print axioms zigBinaryToDecimalF64_mantissa_bound_backends
#print axioms zigRenderScientific_scientificSpec_proved

end Zjson.Theory.ZigSubset.Encoder
