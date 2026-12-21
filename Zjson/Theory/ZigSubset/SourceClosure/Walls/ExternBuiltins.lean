/-
Extern-boundary source-closure walls. The three pinned wall-row `@memset`/`@memcpy`
call sites are closed by `ExternBuiltinsClosure`. The LLVM UTF-8 helper
(`fused.leanllvm_json_utf8`, X3), allocator (`dumps.malloc`, X5), and CPython
object builder (`fused.zigolean_tiny_materialize`, X4) extern declaration and
call boundary rows are discharged by `ExternalBoundaryDischarge` and removed,
so this manifest family is empty.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ExternBuiltinsClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

def wallRowsExternBuiltins : List WallRow :=
  []

def wallRowSpansExternBuiltins : List WallRowSpan :=
  []

def wallRowFeaturesExternBuiltins : List (String × List String) :=
  []

theorem wallRowsExternBuiltins_empty : wallRowsExternBuiltins = [] := by
  rfl

theorem wallRowSpansExternBuiltins_empty : wallRowSpansExternBuiltins = [] := by
  rfl

theorem wallRowFeaturesExternBuiltins_empty :
    wallRowFeaturesExternBuiltins = [] := by
  rfl

end Zjson.Theory.ZigSubset.SourceClosure
