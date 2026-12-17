/-
# C6 performance integration record

C6 is a performance-preservation gate whose evidence is a paired benchmark, not a
kernel theorem.  This module records the integration boundary without turning a
timing observation into a proof:

* the runtime source digests at this base are pinned as data;
* the C6c-measured digests for the dumps, extension, fused parser, sink, DOM and
  tiny-extension sources agree with those digests, so the proof-side integration
  adds no runtime source change;
* the gate status remains `open` because residual above-parity rows are recorded
  in `docs/planning/north-star-performance-gate.md`.

The final integration report cites the remote Python/contract/leak/audit gate
runs separately; no theorem here claims wall-clock parity.
-/
set_option autoImplicit false

namespace Zjson.Integration

/-- Runtime source file with its recorded SHA-256 digest. -/
structure RuntimeSourcePin where
  path : String
  sha256 : String
deriving Repr, DecidableEq

/-- The runtime JSON/parser/encoder/extension source digests at the integration
base.  They were measured with `sha256sum` on the checkout; the two digests
recorded in `docs/planning/north-star-performance-gate.md`
(`zigolean_json_ext.zig`, `zigolean_dumps.zig`) match that document, and the
remaining files are pinned by the existing `FusedRefinement.Inventory` and
`MemoryBridge` source manifests. -/
def runtimeSourcePins : List RuntimeSourcePin :=
  [ ⟨"python/src/zigolean_json_ext.zig",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11"⟩,
    ⟨"python/src/zigolean_dumps.zig",
      "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"⟩,
    ⟨"python/src/zigolean_fused_ext.zig",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae"⟩,
    ⟨"python/src/zigolean_sink.zig",
      "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a"⟩,
    ⟨"python/src/zigolean_dom.zig",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78"⟩,
    ⟨"python/src/zigolean_tiny_ext.zig",
      "4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926"⟩,
    ⟨"python/src/zigolean_dict_ext.zig",
      "eeb0882899b0bc47f071fbf73489b1a8f480c5ec693f5b6e60bd4222c4cefdc3"⟩,
    ⟨"python/src/zigolean_walk.zig",
      "261c27c4f57c5cf71b0e288f5c727044d8b81ce16774017a53bee91d2b1483b5"⟩,
    ⟨"python/src/zigolean_walk_matched.zig",
      "3d2f542f733e26c8afe6650a9df4cbbc556ebe172f9763b9b4d019c1cc038250"⟩ ]

/-- Digest length shape for every runtime pin: each string has exactly 64
characters (the hex alphabet is checked by shell `sha256sum` when measured). -/
theorem runtimeSourcePins_sha_shape :
    runtimeSourcePins.all (fun p => decide (p.sha256.length = 64)) = true := by
  decide

theorem runtimeSourcePins_count : runtimeSourcePins.length = 9 := by decide

/-- The six runtime sources measured by C6c still carry the C6c digests. -/
def c6cMeasuredRuntimeDigests : List (String × String) :=
  [ ("python/src/zigolean_json_ext.zig",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11"),
    ("python/src/zigolean_dumps.zig",
      "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c"),
    ("python/src/zigolean_fused_ext.zig",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae"),
    ("python/src/zigolean_sink.zig",
      "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a"),
    ("python/src/zigolean_dom.zig",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78"),
    ("python/src/zigolean_tiny_ext.zig",
      "4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926") ]

theorem runtimeSourcePins_match_c6c :
    c6cMeasuredRuntimeDigests.all (fun d =>
      runtimeSourcePins.any (fun p => decide (p.path = d.1 ∧ p.sha256 = d.2))) = true := by
  decide

/-- The C6 gate is open; the recorded residual rows are evidence, not a theorem
of parity. -/
inductive PerformanceGateStatus where
  | open
  | closed
deriving DecidableEq, Repr

def performanceGateStatus : PerformanceGateStatus := .open

theorem performanceGateStatus_open :
    performanceGateStatus ≠ .closed := by
  decide

end Zjson.Integration
