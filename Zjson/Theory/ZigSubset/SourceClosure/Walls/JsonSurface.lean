/-
JsonSurface extension-surface source-closure walls. The `Buffer.base` slice is
now source-encoded and denoted in `BufferBaseClosure.lean`, the `Buffer.appendByte`
room and ensure paths are source-encoded and proved in `BufferAppendClosure.lean`,
the fused `materialize` adapter slice is source-encoded and denoted in
`MaterializeClosure.lean`, the validUtf8 deferred cleanup and optional
capture are source-encoded and proved in `ValidUtf8CleanupClosure.lean`, and
the errdefer and optional `catch null` forms are source-encoded and proved in
`JsonSurfaceErrorFlowClosure.lean`.  The `Fail!bool` signature and `shortUtf8`
return are source-encoded and denoted in `ValidUtf8FailSigClosure.lean`, the
sink key catch-return with a `*Ctx(S)` receiver is source-encoded and proved
in `SinkKeyCatchPointerClosure.lean`, the `inline for` range loop is
source-encoded and proved in `InlineForClosure.lean`, and the `parser.run`
catch-switch slice is source-encoded and proved in
`ParserRunCatchSwitchClosure.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.BufferAppendClosure
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure
import Zjson.Theory.ZigSubset.SourceClosure.JsonSurfaceErrorFlowClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8FailSigClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkKeyCatchPointerClosure
import Zjson.Theory.ZigSubset.SourceClosure.InlineForClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserRunCatchSwitchClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

/-- The JsonSurface extension-surface wall manifest is empty: the fused
`parser.run` catch-switch slice is source-encoded and denoted in
`ParserRunCatchSwitchClosure.lean`. -/
def wallRowsJsonSurface : List WallRow := []

end Zjson.Theory.ZigSubset.SourceClosure
