/-
Exact kernel-checked missing-premise record for the retained
`sink.materializeWith` source wall.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkEntry
import Zjson.ParserProof.FusedRefinement.SinkWalkClosure
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.Theory.ZigSubset.Syntax
import Zjson.Theory.ZigSubset.Semantics

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Theory.ZigSubset

theorem materializeWith_missing_premise :
    (parserSourceWallsSinkEntry.any (fun w => decide (
      w.symbol = "sink.materializeWith" ∧
      w.source = "python/src/zigolean_sink.zig" ∧
      w.lineAnchor =
        "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {" ∧
      w.startLine = 756 ∧ w.endLine = 934 ∧
      w.blocker = "comptimeType")) = true) ∧
    (Zjson.Theory.ZigSubset.SourceClosure.sinkParamTy = .strct "Sink" false []) ∧
    (∀ (f : Func) (p : Param), p ∈ f.params →
      ∃ (sp : Span) (x : LocalId) (ty : Ty), p = ⟨sp, x, ty⟩) ∧
    (∀ k : CastKind, k = .ascribe ∨ k = .intCast ∨ k = .truncate ∨ k = .bitCast ∨
      k = .ptrCast ∨ k = .intFromPtr ∨ k = .alignCast ∨ k = .constCast) ∧
    (Zjson.ParserProof.FusedRefinement.sinkRecursiveClosureSourcePins.all (fun p =>
      decide (p.path = "python/src/zigolean_sink.zig" →
        p.endLine < 756 ∨ 934 < p.startLine)) = true) ∧
    (Zjson.ParserProof.FusedRefinement.sinkWalkClosureSourcePins.all (fun p =>
      decide (p.path = "python/src/zigolean_sink.zig" →
        p.endLine < 756 ∨ 934 < p.startLine)) = true) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro f p _
    cases p with
    | mk sp x ty => exact ⟨sp, x, ty, rfl⟩
  · intro k
    cases k <;> simp
  · decide +kernel
  · decide +kernel

end Zjson.ParserProof.FusedRefinement
