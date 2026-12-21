/-
Retained-source evidence for the fused entry-point `materializeInner` wall row.

The existing source closures cover only strict fragments of the `materializeInner`
body (the outcome status store at `:1491`, the parser catch-switch at `:1547-1573`
with parser/UTF-8/reject helpers as externs, and the deferred cleanup pin at `:1478`
which belongs to `validUtf8`).  No full or overlapping `parserSourceSlices` pin
covers `materializeInner`, so the row remains exact in the source wall manifest.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.FusedEntry
import Zjson.ParserProof.FusedRefinement.ParserSourceSlices
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserRunCatchSwitchClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

theorem materializeInner_missing_premise :
    (parserSourceWallsFusedEntry.any (fun w => decide (
      w.symbol = "materializeInner" ∧
      w.source = "python/src/zigolean_fused_ext.zig" ∧
      w.lineAnchor =
        "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {" ∧
      w.startLine = 1490 ∧ w.endLine = 1575 ∧
      w.blocker = "pointerFieldWrite")) = true) ∧
    (Zjson.Theory.ZigSubset.SourceClosure.sinkStatusStoreProgram.externs = [] ∧
      Zjson.Theory.ZigSubset.SourceClosure.sinkStatusStoreFunc.body =
        Zjson.Theory.ZigSubset.SourceClosure.sinkStatusStoreStmt) ∧
    (Zjson.Theory.ZigSubset.SourceClosure.parserRunCatchSwitchExternSigs.map Prod.fst =
      ["run", "isAscii", "validUtf8", "rejectOf"]) ∧
    (Zjson.Theory.ZigSubset.SourceClosure.validUtf8CleanupPins.all
      (fun p => decide (p.startLine = 1478 ∧ p.endLine = 1478)) = true) ∧
    (parserSourceSlices.filter (fun p => decide (
      p.path = "python/src/zigolean_fused_ext.zig" ∧
      p.startLine ≤ 1490 ∧ 1575 ≤ p.endLine))).length = 0 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · decide
  · decide

end Zjson.ParserProof.FusedRefinement
