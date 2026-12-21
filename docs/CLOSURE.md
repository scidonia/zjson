# zjson proof closure DAG

`zjson` is the distribution front end. The parser, encoder and CPython
implementation live in the pinned `zigolean` library; `zjson` owns the Lean
proof corpus under `Zjson/`. The proof check in `lean/ZjsonSpec.lean` imports
the proved model, encoder, memory-bridge and integration layers from `Zjson/`.

Current implementation pin: `zigolean@0092d2110362f4f168e01266a33868613e96b864`.

## Remaining closure

```mermaid
flowchart TD
  Z0["Z0: zjson proof pin + Lean check up to date"]:::done
  Z1["Z1 / M1d: parser source walls (8 parser, 3 Z0 feature)"]:::active
  Z2["Z2 / M2d: memory source walls (0 builder/input, 0 raw-payload)"]:::done
  Z3["Z3 / C2c: encoder source/CPython wall (1) + float gaps (3)"]:::open
  Z4["Z4 / C4-C5: shipped parser/encoder refinement + end-to-end theorems"]:::blocked
  Z5["Z5: unconditional shipped memory-safety theorem"]:::blocked
  Z6["Z6 / C6: final performance-preservation gate"]:::blocked
  Z7["Z7: release verification (wheel, smoke, Lean, PyPI)"]:::blocked
  X3["X3: Zig compiler / LLVM"]:::external
  X4["X4: CPython interpreter"]:::external
  X5["X5: libc / allocator / machine"]:::external

  Z0 --> Z1
  Z0 --> Z2
  Z0 --> Z3
  Z1 --> Z4
  Z2 --> Z4
  Z3 --> Z4
  Z4 --> Z5
  Z5 --> Z6
  Z6 --> Z7
  X3 -.-> Z5
  X4 -.-> Z5
  X5 -.-> Z5

  classDef done fill:#173d2b,stroke:#4ade80,color:#e6edf5
  classDef active fill:#3b2f12,stroke:#fbbf24,color:#e6edf5
  classDef open fill:#2a2f38,stroke:#94a3b8,color:#e6edf5
  classDef blocked fill:#26262e,stroke:#64748b,color:#e6edf5
  classDef external fill:#2b1d3d,stroke:#c084fc,color:#e6edf5
```

## Item status

| Item | Work | Current state |
|---|---|---|
| **Z0** | Pin zigolean proof revision and check the proved codec/encoder/memory/integration laws in `zjson` | Done in the current change |
| **Z1 / M1d** | Parser source walls and Z0 feature walls: **8 parser**, **3 Z0 feature** rows remain; exact anchors, per-row feature census, kernel-checked manifest counts and missing-premise theorems; the 4 Z0 external-boundary rows are discharged against X3-X5 assumptions | Active — 8 parser + 3 Z0 residual rows |
| **Z2 / M2d** | Memory source walls: **0 builder/input**, **0 raw-payload/C3**; `zigolean_tiny_materialize` is closed and removed (`builderInputWalls = []`, `closedBuilderTinyMaterializeWalls`), with builder/input source semantics, ownership/lifetime proofs and witnesses; `KeyCache`, builder byte/ownership, and raw/C3 residuals closed | Done — 0 builder/input, 0 raw/C3 |
| **Z3 / C2c** | Encoder source and float-renderer realization: **1 encoder/CPython wall** (float-format), **3 float gaps** (`std-scientific-render`, `std-shortest-decimal`, `f64-short-form`); X3 float-lowering boundary discharged; concrete short-form candidate completeness/policy refuted by kernel-checked counterexamples; remaining Ryu/opaque-round/short-form residuals named | Open — 1 encoder wall + 3 float gaps |
| **Z4 / C4-C5** | Instantiate shipped parser/builder refinement and assemble `loads_dumps` / `dumps_loads` | Blocked by Z1 and Z3 (Z2 done) |
| **Z5** | Unconditional memory-safety theorem for shipped `loads`/`dumps`, including no UAF/double-free/OOB/invalid-free | Blocked by Z4; conditional on X3-X5 |
| **Z6 / C6** | Final performance-preservation gate; current `loads` is 53/60 rows at/below orjson, dumps residual rows remain | Blocked by Z5 |
| **Z7** | Build final wheel, smoke test, Lean checks, audit, publish | Blocked by Z6 |
| **X3** | Zig compiler / LLVM correctness or verified translation validation | External; X3 float-lowering boundary row discharged to the named assumption |
| **X4** | CPython interpreter semantics / private ABI assumptions | External |
| **X5** | libc / allocator / machine semantics | External |

Current wall products: parser **8**, Z0 **3**, builder/input **0**, encoder **1**,
raw-payload/C3 **0**, float gaps **3**; `wallLines.length = 24` and
`finalBlockerRows.length = 11` in `Zjson/Integration`.

## Proved now (imported by the zjson Lean check)

- `Zjson.JsonCodec` — `encode_valid`, `decode_encode`, `canonical_encode`,
  `canonical_idem`.
- `Zjson.Python.DumpsLaws` — `dumps_valid`, `dumps_roundtrip`,
  `S8.float_value_roundtrip`.
- `Zjson.Integration.ModelEndToEnd` / `EndToEnd` — model-level
  `loads_dumps` / `dumps_loads` and conditional implementation theorems.
- `Zjson.MemoryBridge.ShippedFaultFreedom` — conditional shipped-path span
  readability, one-release/discharge and fault-freedom laws over the explicit
  `InputOps.Admissible` boundary.
- `Zjson.Integration.Walls` — exact remaining wall package and the theorem
  that the unconditional north-star theorem is not yet closed.

The external boundary X3-X5 remains explicit; the closure DAG does not turn
it into a proved theorem.
