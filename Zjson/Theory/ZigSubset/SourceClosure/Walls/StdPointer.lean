/-
Std-library, pointer/alignment and control-form source-closure walls. The
shipped slice-for loop is source-encoded and denoted in `SliceForClosure.lean`,
so no control-form wall row remains in this module.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.StdMemOrderClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdAlignStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdMathClosure
import Zjson.Theory.ZigSubset.SourceClosure.CompoundAssignClosure
import Zjson.Theory.ZigSubset.SourceClosure.SliceForClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsStdPointer : List WallRow :=
  []

end Zjson.Theory.ZigSubset.SourceClosure
