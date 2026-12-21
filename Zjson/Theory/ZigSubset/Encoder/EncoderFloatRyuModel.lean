/-
Exact nearest-even model obligation for `Float.Model.ofScientific` over the
finite binary64 range.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuResidual
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuInterval
import Zjson.Python.FloatGlue

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

theorem floatModelOfScientificInterval_proved :
    FloatModelOfScientificInterval := by
  sorry

#print axioms floatModelOfScientificInterval_proved

end Zjson.Theory.ZigSubset.Encoder
