# zjson proof closure DAG

**Status:** proof corpus migrated; all source-wall manifests are closed (0 parser,
0 Z0, 0 builder/input, 0 encoder, 0 raw/C3, 0 float). Z4 has proved the
carrier-only refinement/end-to-end assembly (`ShippedRefinementCarriers`,
`endToEnd_model_assembly`). Wave 1 carrier work is partially landed: P5 added
the source-level parser carrier (`ShippedParserCarrier`, `9688131`) and M5
closed the C3 span slack and exposed `MemoryCarrierComponents` (`95ac9e9`),
while the full-parser Z0 `Program`/`RefinesSource`, N4-IB3 shipped parser
frame, E5 encoder carrier, Z5 unconditional memory safety, the C6 performance
gate and release verification remain open. The zjson proof corpus lives in this
repository; the runtime implementation remains the zigolean library pinned by
`flake.nix`.

## Target

`zjson` ships the Zig JSON implementation and owns the proof corpus that
establishes its JSON codec, CPython boundary, memory safety, and end-to-end
Python behaviour. The proof project imports only proof tooling (Lean/LeanLLVM/
Mathlib and the pinned build toolchain), not another repository's proof corpus.

## DAG

```mermaid
flowchart TD
  Z0["Z0: move proof corpus into zjson"]:::done
  Z1["Z1: toolchain-only proof imports + exact implementation pin"]:::done
  Z2["Z2: parser source walls (0 parser + 0 Z0)"]:::done
  Z3["Z3: memory walls (0 builder/input + 0 raw/C3)"]:::done
  Z4["Z4: encoder/CPython walls (0) + float walls (0)"]:::done

  subgraph W2["Wave 2 lane map (historical)"]
    P2A["W2-ParserA: FusedEntry + SinkEntry (6 rows)"]:::active
    P2B["W2-ParserB: ParserMethods (6 rows remaining)"]:::active
    P2C["W2-ParserC: SinkWalk (7 rows)"]:::active
    Z0A["W2-Z0A: JsonSurface + SourceForms (17 rows remaining)"]:::active
    Z0B["W2-Z0B: StdPointer + LayoutAbi + ExternBuiltins (13 rows remaining)"]:::active
  end

  Z5["Z5: shipped parser/encoder refinement + materialize"]:::blocked
  Z6["Z6: unconditional memory-safety theorem"]:::blocked
  Z7["Z7: end-to-end loads_dumps / dumps_loads + options/adapters"]:::blocked
  Z8["Z8: release wheel/Lean/audit/pin verification"]:::blocked
  X3["X3: Zig compiler / LLVM"]:::external
  X4["X4: CPython interpreter / private ABI"]:::external
  X5["X5: libc / allocator / machine"]:::external

  Z0 --> Z1
  Z1 --> Z2
  Z1 --> Z3
  Z1 --> Z4
  Z2 --> P2A
  Z2 --> P2B
  Z2 --> P2C
  Z2 --> Z0A
  Z2 --> Z0B
  Z2 --> Z5
  Z3 --> Z5
  Z4 --> Z5
  Z5 --> Z6
  Z6 --> Z7
  Z7 --> Z8
  X3 -.-> Z6
  X4 -.-> Z6
  X5 -.-> Z6

  classDef done fill:#173d2b,stroke:#4ade80,color:#e6edf5
  classDef active fill:#3b2f12,stroke:#fbbf24,color:#e6edf5
  classDef blocked fill:#26262e,stroke:#64748b,color:#e6edf5
  classDef external fill:#2b1d3d,stroke:#c084fc,color:#e6edf5
```

## Items

| ID | Requirement | Acceptance |
|---|---|---|
| **Z0** | Move the Lean proof corpus into `zjson` (currently under `zigolean/Zigolean/`), including its proof modules, source-slice metadata, checks, and theorem specifications. | Every proof module referenced by `lean/ZjsonSpec.lean` is a tracked file in `zjson`; no zjson Lean import resolves to a `Zigolean` proof module. |
| **Z1** | Import only proof tooling. Pin Lean 4.35, Zig 0.17.1, LeanLLVM `dcfcb07`, and the pinned Mathlib/lake dependency closure in `zjson`; keep zigolean only as the implementation/library dependency. | `scripts/check-lean.sh` builds zjson-owned modules with tooling-only imports; `flake.lock` records all inputs; source/wheel pins are exact. |
| **Z2** | Close parser source walls: the former 8 parser source walls and 3 Z0 feature walls are now closed and removed with exact anchors, per-row feature census, kernel-checked source proofs and witnesses. | `parserSourceWalls = []` and `wallRows = []`; retired symbols and discharge records retained. |
| **Z3** | Close memory obligations: 0 builder/input source walls remain (the former `zigolean_tiny_materialize` row is closed and removed); complete `MultiSafe`, `InputOps.Admissible`, `ParserAdmissible`, and shipped fault-freedom interfaces. | Memory theorem covers every shipped `loads`/`dumps` path; no UAF, double-free, OOB, or invalid-free path under the stated model. |
| **Z4** | Close encoder/CPython source walls: the former 1 encoder/CPython wall and 3 float-renderer realization walls are now closed; the X3 lowering boundary is discharged. | `r8Walls = []` and `floatRealizationGaps = []`; encoder source semantics/float realization proved with witnesses. |
| **Z5** | Instantiate shipped parser/encoder refinement (`RefinesSource`, `materialize`) and remove the source-transcription-only caveat. | Shipped implementation refines the JSON/CPython models, with exact source hashes in the proof record. |
| **Z6** | Prove unconditional memory safety for shipped `loads`/`dumps` and CPython-facing code. | Kernel-checked no-UAF/double-free/OOB/invalid-free theorem, with only explicitly recorded external assumptions. |
| **Z7** | Assemble end-to-end `loads_dumps` / `dumps_loads` for supported Python values, options, adapters, input types, limits, UTF-8, surrogates, and refusal precedence. | End-to-end theorems are stated over the shipped package, not only the model; no unconditional hole. |
| **Z8** | Release verification: build the wheel from the pinned implementation, run the Lean check, smoke/conformance/audit, and record exact hashes. | Final artifact matches the proved source; no `sorryAx`; allowed axioms only. |
| **X3** | Zig compiler / LLVM correctness or verified translation validation. | External verification or explicit final-theorem assumption. |
| **X4** | CPython interpreter/runtime and private ABI semantics. | External verification or explicit final-theorem assumption. |
| **X5** | libc / allocator / machine semantics. | External verification or explicit final-theorem assumption. |

## Current proof inventory (zigolean `0092d21`)

- Parser source walls: **0**
- Z0 feature walls: **0**
- Builder/input memory walls: **0**
- Raw-payload / C3 walls: **0**
- Encoder/CPython walls: **0**
- Float-renderer realization walls: **0**
- Residual line package: `wallLines.length = 13`; `finalBlockerRows.length = 7`.
- The proof corpus is now tracked under `Zjson/` and checked by `lean/ZjsonSpec.lean`; the implementation pin is `zigolean@0092d2110362f4f168e01266a33868613e96b864`.

## Release rule

No claim of complete correctness or memory safety is made until Z2-Z7 are
closed and Z8 passes on the exact released wheel. X3-X5 remain external unless
separately verified.


## Parallel wave 2 — disjoint wall-family lanes

The remaining walls are independent proof obligations but share aggregate
counts and, for some rows, shared Z0 semantic/encoding support.  The first
parallel wave therefore gives each lane exclusive ownership of its listed
wall module(s) and forbids lane edits to `Integration/Walls.lean`,
`SourceClosure/Walls.lean`, or any other lane's module.  The conductor
integrates removed rows, aggregate counts, and the final whole build.

| Lane | Owned wall module(s) | Upstream dependency |
|---|---|---|
| **Z0-F1** | `SourceClosure/Walls/SourceForms.lean`, `StdPointer.lean` | shared Z0 feature support as needed; report exact shared change |
| **Z0-F2** | `SourceClosure/Walls/JsonSurface.lean`, `ExternBuiltins.lean`, `LayoutAbi.lean` | shared Z0 feature support as needed |
| **P2-A1** | `FusedRefinement/SourceWalls/FusedEntry.lean`, `SinkEntry.lean` | Z0 feature closure |
| **P2-A2** | `FusedRefinement/SourceWalls/SinkWalk.lean`, `ParserMethods.lean` | Z0 feature closure |
| **M2-A1** | `MemoryBridge/BuilderSourceWalls/JsonExt.lean`, `FusedExt.lean` | Z0 feature closure |
| **M2-A2** | `MemoryBridge/BuilderSourceWalls/DomConstructors.lean`, `DomFused.lean` | Z0 feature closure |
| **M2-A3** | `MemoryBridge/C3Walls.lean`, `BoundaryWalls.lean` | C3/CPython boundary contracts |
| **E2-A** | `Theory/ZigSubset/Encoder/RefinementWalls.lean`, `EncoderFloatBoundary.lean`, `EncoderFloatRealization.lean` | float/Ryu boundary |

The DAG transition is: Z0-F1 and Z0-F2 run concurrently with the parser,
memory, and encoder lanes; each lane reports either closed rows with exact
proofs or an exact shared dependency/wall.  Only after the conductor merges
the closed rows and updates the aggregate counts does a lane's reduction count
as landed.  Z5 is enabled when both Z2 and Z4 have no open rows; Z6 requires
Z3 as well.
