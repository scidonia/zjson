# zjson proof waves - Wave 3

> Historical wave record. Current wall counts and closure status are in
> `docs/CLOSURE.md`; all source-wall manifests are now empty.

**Baseline:** `8702562` (counts: parser 21, Z0 31, builder/input 7,
raw/C3 5, encoder/CPython 5, float 4).

Each lane owns only its listed wall modules. The conductor owns aggregate
counts, `Zjson/Integration/Walls.lean`, `Zjson/Integration/Checks.lean`,
`docs/CLOSURE.md`, `docs/PROOF-DAG.md`, and generated DAG assets.

| Lane | Owned wall modules / scope | Rows |
|---|---|---:|
| W3-ParserLiteral | `ParserProof/FusedRefinement/SourceWalls/ParserMethods.lean` (`parseLiteral`, `parseLiteralRun` first) | 8 |
| W3-MemoryDom | `MemoryBridge/BuilderSourceWalls/DomFused.lean` (`Fused.deinit`, `Fused.end`, `KeyCache`) | 3 |
| W3-EncoderRest | `Theory/ZigSubset/Encoder/RefinementWalls.lean` (remaining five; target non-float four) | 5 |
| W3-RawC3 | `MemoryBridge/RawPayloadBridge.lean` (5 raw/C3 rows; shared CPython/C3 model changes allowed) | 5 |
| W3-Z0Pointer | `Theory/ZigSubset/SourceClosure/Walls/StdPointer.lean`, `LayoutAbi.lean` | 11 |

Rules:
1. Work only in the lane's own worktree/remote worker; no local Lean/lake/Zig/Python.
2. Prove and remove a row only with complete source semantics, ownership/lifetime
   obligations, and non-vacuity witnesses; otherwise leave the exact wall.
3. Lane-specific proof modules are allowed; minimal shared Z0/CPython support and
   aggregate count edits may be made to keep the branch building. The conductor
   reconciles combined counts.
4. Do not edit another lane's wall modules, `docs/CLOSURE.md`, `docs/PROOF-DAG.md`,
   `docs/PROOF-WAVES*.md`, or generated DAG assets.
5. Run focused + whole `lake build`, `scripts/check-lean.sh`, SourceClosure/Integration
   checks, drift, and both review passes on final bytes. No commit.
