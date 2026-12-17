# zjson proof closure DAG

**Status:** proof corpus migrated; wall closure active. The zjson proof corpus
lives in this repository; the runtime implementation remains the zigolean
library pinned by `flake.nix`.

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
  Z2["Z2: close parser source walls (27) + feature walls (50)"]:::active
  Z3["Z3: close memory walls (21 builder/input + 5 raw/C3)"]:::active
  Z4["Z4: close encoder/CPython walls (22) + float walls (6)"]:::blocked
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
| **Z2** | Close remaining parser source walls: 27 parser walls and 50 Z0 feature walls, including `findClose`, pointer/local-binding cases, and unsupported Zig forms where tractable. | Wall lists shrink with exact proofs or named, non-vacuous walls; no removed row without a theorem. |
| **Z3** | Close memory obligations: 21 builder/input source walls and 5 raw-payload/C3 walls; complete `MultiSafe`, `InputOps.Admissible`, `ParserAdmissible`, and shipped fault-freedom interfaces. | Memory theorem covers every shipped `loads`/`dumps` path; no UAF, double-free, OOB, or invalid-free path under the stated model. |
| **Z4** | Close encoder/CPython source walls: 22 encoder/CPython walls and 6 float-renderer realization walls. | Encoder source semantics/float realization are proved or recorded as exact remaining walls. |
| **Z5** | Instantiate shipped parser/encoder refinement (`RefinesSource`, `materialize`) and remove the source-transcription-only caveat. | Shipped implementation refines the JSON/CPython models, with exact source hashes in the proof record. |
| **Z6** | Prove unconditional memory safety for shipped `loads`/`dumps` and CPython-facing code. | Kernel-checked no-UAF/double-free/OOB/invalid-free theorem, with only explicitly recorded external assumptions. |
| **Z7** | Assemble end-to-end `loads_dumps` / `dumps_loads` for supported Python values, options, adapters, input types, limits, UTF-8, surrogates, and refusal precedence. | End-to-end theorems are stated over the shipped package, not only the model; no unconditional hole. |
| **Z8** | Release verification: build the wheel from the pinned implementation, run the Lean check, smoke/conformance/audit, and record exact hashes. | Final artifact matches the proved source; no `sorryAx`; allowed axioms only. |
| **X3** | Zig compiler / LLVM correctness or verified translation validation. | External verification or explicit final-theorem assumption. |
| **X4** | CPython interpreter/runtime and private ABI semantics. | External verification or explicit final-theorem assumption. |
| **X5** | libc / allocator / machine semantics. | External verification or explicit final-theorem assumption. |

## Current proof inventory (zigolean `0092d21`)

- Parser source walls: **27**
- Z0 feature walls: **50**
- Builder/input memory walls: **21**
- Raw-payload / C3 walls: **5**
- Encoder/CPython walls: **22**
- Float-renderer realization walls: **6**
- The proof corpus is now tracked under `Zjson/` and checked by `lean/ZjsonSpec.lean`; the implementation pin is `zigolean@0092d2110362f4f168e01266a33868613e96b864`.

## Release rule

No claim of complete correctness or memory safety is made until Z2-Z7 are
closed and Z8 passes on the exact released wheel. X3-X5 remain external unless
separately verified.
