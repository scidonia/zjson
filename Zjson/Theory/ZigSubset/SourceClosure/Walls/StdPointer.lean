/-
Std-library, pointer/alignment and control-form source-closure walls.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.StdMemOrderClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdAlignStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdMathClosure
import Zjson.Theory.ZigSubset.SourceClosure.CompoundAssignClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsStdPointer : List WallRow :=
  [ -- G9: slice for, while/switch control flow.
    { kind := .sliceFor
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "for (sci[i..e_pos]) |ch| {"
      status := "wall"
      reason := "slice for-loop is not modeled" } ]

end Zjson.Theory.ZigSubset.SourceClosure
