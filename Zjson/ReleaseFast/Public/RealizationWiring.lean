/-
# Realization wiring at the public surface

`NativeObjectRealization` is the environmental assumption that the compiled
producer returns the source adapter's allocation-and-write image at every input.
This module derives its per-input consequence `NativeObjectImage bs`, builds the
reduced `ProducedPremises` and `ReleasePremises` rows from the realization, and
derives the status/output record and the per-input public target without a
separate per-input image or policy hypothesis beyond the realization. The
policy row is the theorem `producedPremises_polRefines`; the consumers
`producedStatusOutput` and `publicTargetAt_of_releasePremises` discharge it
internally.
-/

import Zjson.ReleaseFast.Public.ImageRealization
import Zjson.ReleaseFast.Public.StatusOutput
import Zjson.ReleaseFast.Public.Composition
import Zjson.ReleaseFast.Public.Target

set_option autoImplicit false

open LeanLLVM.JSON
open Zjson.ReleaseFast.Staging

namespace Zjson.ReleaseFast.Public

theorem producedPremises_of_realization (h : NativeObjectRealization) (bs : ByteArray) :
    ProducedPremises bs :=
  { image := NativeObjectImage_of_realization h bs }

theorem releasePremises_of_realization (h : NativeObjectRealization) (bs : ByteArray) :
    ReleasePremises bs :=
  { image := NativeObjectImage_of_realization h bs }

theorem producedStatusOutput_of_realization (h : NativeObjectRealization) (bs : ByteArray) :
    ProducedStatusOutput bs :=
  producedStatusOutput bs (producedPremises_of_realization h bs)

theorem publicTargetAt_of_realization (h : NativeObjectRealization) (bs : ByteArray) :
    publicTargetAt bs :=
  publicTargetAt_of_releasePremises bs (releasePremises_of_realization h bs)

theorem publicTarget_of_realization (h : NativeObjectRealization) : publicTarget :=
  fun bs => publicTargetAt_of_realization h bs

theorem publicTarget_of_realization_statement : NativeObjectRealization → publicTarget :=
  publicTarget_of_realization

/-! ## Checks -/

#check producedPremises_of_realization
#check releasePremises_of_realization
#check producedStatusOutput_of_realization
#check publicTargetAt_of_realization
#check publicTarget_of_realization
#check publicTarget_of_realization_statement

example : NativeObjectRealization → publicTarget := publicTarget_of_realization

#print axioms producedPremises_of_realization
#print axioms releasePremises_of_realization
#print axioms producedStatusOutput_of_realization
#print axioms publicTargetAt_of_realization
#print axioms publicTarget_of_realization
#print axioms publicTarget_of_realization_statement

end Zjson.ReleaseFast.Public
