# zjson proof waves

> Historical wave record. Current wall counts and closure status are in
> `docs/CLOSURE.md`; all source-wall manifests are now empty.

**Main:** `f278fd5` (combined wall counts: parser 24, Z0 39, builder 12,
raw/C3 5, encoder 14, float 4).

## Wave 2: disjoint wall families

Each lane owns only its listed wall modules. The conductor owns aggregate
counts, `Zjson/Integration/Walls.lean`, `Zjson/Integration/Checks.lean`,
`docs/CLOSURE.md`, `docs/PROOF-DAG.md`, and generated DAG assets.

| Lane | Owned wall modules | Rows | Scope |
|---|---|---:|---|
| W2-ParserA | `ParserProof/FusedRefinement/SourceWalls/FusedEntry.lean`, `SinkEntry.lean` | 6 | fused entry + sink entry source walls |
| W2-ParserB | `ParserProof/FusedRefinement/SourceWalls/ParserMethods.lean` | 11 | parser entry and method source walls |
| W2-ParserC | `ParserProof/FusedRefinement/SourceWalls/SinkWalk.lean` | 7 | sink walk and value-loop source walls |
| W2-Z0A | `Theory/ZigSubset/SourceClosure/Walls/JsonSurface.lean`, `SourceForms.lean` | 18 | JSON-surface and source-form feature walls |
| W2-Z0B | `Theory/ZigSubset/SourceClosure/Walls/StdPointer.lean`, `LayoutAbi.lean`, `ExternBuiltins.lean` | 21 | std/pointer, layout/ABI and extern/builtin walls |

Each lane must:
1. Work from `zjson` main `f278fd5` in its own worktree and remote worker.
2. Prove and remove only rows whose source semantics and non-vacuity witnesses
   are complete; otherwise leave the row exact and record the remaining wall.
3. Keep the statements and pinned implementation source unchanged.
4. Run focused module build, whole-project `lake build`, `scripts/check-lean.sh`,
   SourceClosure/Integration checks, drift, and both review passes on final
   bytes. `zjson` has no z1/z7 scripts; do not import old zigolean scripts.
5. Never run Lean/lake/Zig/Python builds locally.
6. Not edit aggregate counts, integration files, generated DAG assets, or
   commit. The conductor merges the disjoint wall edits and updates counts.

## Following wave

After Wave 2, the next disjoint families are:
- `MemoryBridge/BuilderSourceWalls/DomConstructors.lean`, `FusedExt.lean`,
  `RawPayloadBridge.lean` (builder/raw-payload walls)
- `MemoryBridge/BuilderSourceWalls/DomFused.lean`
- `Encoder/RefinementWalls.lean`
- `Encoder/EncoderFloatBoundary.lean`, `EncoderFloatRealization.lean`
- downstream `Z5-Z8` shipped refinement, memory safety, end-to-end theorems,
  and release verification.
