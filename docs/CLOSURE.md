# zjson proof closure DAG

`zjson` is the distribution front end. The parser, encoder and CPython
implementation live in the pinned `zigolean` library; `zjson` owns the Lean
proof corpus under `Zjson/`. The proof check in `lean/ZjsonSpec.lean` imports
the proved model, encoder, memory-bridge and integration layers from `Zjson/`.

Current implementation pin: `zigolean@0092d2110362f4f168e01266a33868613e96b864`.

## Closure status

```mermaid
flowchart TD
  Z0["Z0: zjson proof pin + Lean check up to date"]:::done
  Z1["Z1 / M1d: parser source walls (0 parser, 0 Z0 feature)"]:::done
  Z2["Z2 / M2d: memory source walls (0 builder/input, 0 raw-payload)"]:::done
  Z3["Z3 / C2c: encoder source wall (0) + float gaps (0)"]:::done
  P5["P5: source parser carrier (landed, superseded by P6/P25)"]:::done
  M5["M5: C3 span + memory components (landed, superseded by M6/M7)"]:::done
  E5["E5: shipped encoder carrier (done)"]:::done
  P6["P6: outer parser source coverage + materialize frame"]:::done
  M6["M6: CPython/buffer/unicode/dict contracts"]:::done
  P7["P7: direct shipped source-semantics carriers (full Z0 Program/RefinesSource not claimed)"]:::done
  P8["P8-P25: universal tinyAccept agreement + shipped tiny source carrier"]:::done
  M7["M7: shipped parser frame + memory-bridge register"]:::done
  Z4["Z4 / C4-C5: shipped refinement + end-to-end correctness"]:::done
  Z5["Z5: unconditional shipped memory-safety theorem + terminal assembly"]:::done
  Z6["Z6 / C6: performance-preservation gate closed"]:::done
  Z7["Z7: release verification (wheel, smoke, Lean, audit; no publication)"]:::done
  R["Legacy ReleaseFast checks blocked on absent historical artifacts (see RELEASE-VERIFICATION.md)"]:::blocked
  X3["X3: Zig compiler / LLVM"]:::external
  X4["X4: CPython interpreter"]:::external
  X5["X5: libc / allocator / machine"]:::external

  Z0 --> Z1
  Z0 --> Z2
  Z0 --> Z3
  Z1 --> P5
  Z2 --> M5
  Z3 --> E5
  P5 --> P6
  P6 --> P7
  M5 --> M6
  M5 --> M7
  P6 --> M7
  M6 --> M7
  E5 --> Z4
  P7 --> Z4
  P8 --> Z4
  M6 --> Z4
  M7 --> Z4
  Z4 --> Z5
  Z5 --> Z6
  Z6 --> Z7
  X3 -.-> Z5
  X4 -.-> Z5
  X5 -.-> Z5
  Z7 -.-> R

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
| **Z1 / M1d** | Parser source walls and Z0 feature walls: **0 parser**, **0 Z0 feature** rows remain; `parserSourceWalls = []` and `wallRows = []` with exact retired-anchor/feature records and witness proofs in `ParserStringSource`, `ParserNumberSource`, `ParserEntrySource`, `MaterializeInnerSource` and `SinkMaterializeWitnessProof` | Done — 0 parser + 0 Z0 residual rows |
| **Z2 / M2d** | Memory source walls: **0 builder/input**, **0 raw-payload/C3**; `zigolean_tiny_materialize` is closed and removed (`builderInputWalls = []`, `closedBuilderTinyMaterializeWalls`), with builder/input source semantics, ownership/lifetime proofs and witnesses; `KeyCache`, builder byte/ownership, and raw/C3 residuals closed | Done — 0 builder/input, 0 raw/C3 |
| **Z3 / C2c** | Encoder source and float-renderer realization: **0 encoder/CPython walls**, **0 float gaps**; `r8Walls = []` and `floatRealizationGaps = []` with the X3 lowering boundary discharged and the float closure/witness proofs in the encoder closure modules | Done — 0 encoder wall + 0 float gaps |
| **P5** | Full shipped parser source carrier: concrete source/Z0 program and `RefinesSource`/`FuelAdequate` proof, including the shipped value-carrier agreement; closes the generic parser entry wall | Done — source carrier and C15/C17 entry agreement landed at `9688131`; superseded by P6/P25 and the Z4 direct shipped source-semantics carriers |
| **M5** | Shipped memory carriers and memory-bridge closure: `InputOps.Admissible`, `ParserAdmissible`/`MaterializeTransitionAdmissible`, C3/CPython contracts, M2/M3/M4 register and certificate components | Done — C3 span slack closed and `MemoryCarrierComponents` landed at `95ac9e9`; superseded by M6/M7 |
| **E5** | Shipped encoder carrier and CPython float linkage: `DumpsModelImplementation` obligations and `FloatRendererSourceContract` linkage exposed for Z4 | Done — `EncoderCarrier` landed at `6e33e1d`; source-pinned carrier and fresh receipts |
| **P6** | Close outer parser source coverage and materialize frame: universal materialize/tiny/UTF-8, non-refused source errors, fail-path memory and all-cell `MaterializeTransitionAdmissible` frame | Done — all-cell frame, fail-path memory, non-refused error coverage, shipped tiny frame and witness ParserAdmissible landed at `72d0d09`; universal `tinyAccept` agreement completed by P9-P25 and exposed on `ShippedParserCarrier` |
| **M6** | Close CPython/private/buffer/unicode/dict/refcount contract obligations and reconcile reduced-hash/status contracts | Done — CPython/buffer/dict/unicode carriers and reduced-hash/status contracts landed at `fb10ca7`; memory-bridge register reconciled and closed with M7 |
| **P7** | Construct full shipped parser Z0 `Program`/`ExternOracle`/`FusedSourceModel` and prove `RefinesSource`/`FuelAdequate` | Superseded — universal parser source agreement without strictUtf8 and C19 premise removal landed at `cfeea69`; the user-authorized source-semantics boundary replaces the unimplemented Z0 `Program`/`RefinesSource` premise with direct shipped source carriers (P25/Z4), and no Z0 Program/RefinesSource instance is claimed |
| **P8** | Close universal tinyAccept value denotation: source tiny builder value agreement with `ModelFused.tinyAccept` and exposure for Z4 loads | Done — accepted tiny grammar and conditional reduction landed at `75ee3c7`; universal agreement completed and exposed by P25 |
| **P9** | Discharge tiny builder per-value source contract | Done — decomposed into five branches and literal branch landed at `1f1c4e7`; all branches completed by P16/P17/P25 |
| **P10** | Discharge remaining tiny value branches | Done — branch contracts corrected with source bound/fuel adequacy and empty array/object branches landed at `745a5b3`; all branches completed by P16/P17/P25 |
| **P11** | Discharge general tiny value branches | Done — number digit/fraction/exponent source-model scan bridges landed at `323ec8a`; all branches completed by P16/P17/P25 |
| **P12** | Close remaining tiny value branches with Unicode and key-cache surfaces | Done — Unicode trace/steps content and string scan/utf8 bridges landed at `a0f5a40`; all branches completed by P16/P17/P25 |
| **P13** | Discharge tiny string and number value branches | Done — `TinyStringBranch` fully discharged at `b2a8da2`; number/array/object completed by P16/P17/P25 |
| **P14** | Discharge tiny number value branch | Done — number conversion/phase alignment lemmas landed at `6729659`; number branch completed by P16 |
| **P15** | Close tiny number branch finish and dispatch | Done — exponent/lexeme decomposition and float finish source alignment landed at `2696369`; number branch completed by P16 |
| **P16** | Finish tiny number branch connection and dispatch | Done — `TinyNumberBranch` closed end-to-end with string/number carrier integration at `cf01204` |
| **P17** | Discharge tiny array value branch | Done — `TinyArrayBranch` closed over general nonempty `TinyElemsAt` at `cf0b69e` |
| **P18** | Discharge tiny object value branch | Done — key-cache content invariant and branch threading landed at `8f18a84`; object branch completed by P22/P24 |
| **P19** | Discharge tiny object branch with eviction-aware heap preservation | Done — fresh-object helper exposure landed at `3f12584`; eviction-aware transport completed with P20 |
| **P20** | Close tiny object branch with match-style eviction-aware transport | Done — eviction-aware `TinyHeapPreserved` and predicate-restricted transport landed at `d043809`; keyed branch/dict/object loop completed by P22-P24 |
| **P21** | Finish tiny object branch keyed string and dict loop | Done — key-cache store occurrence/deleted-entry lemmas landed at `3950006`; keyed/dict/object loop completed by P22-P24 |
| **P22** | Prove keyed tiny string branch and cacheStore eviction preservation | Done — keyCacheStore/fresh-alloc preservation and keyed `tinyString(true)` branch landed at `5fdddeb`; dict dedup/object loop completed by P23/P24 |
| **P23** | Close tiny object loop and unconditional agreement | Done — dict dedup alignment and object finish call/frame/ownership/denotation helpers landed at `3209de3`; object loop induction closed by P24 |
| **P24** | Close tiny object loop induction and unconditional tiny agreement | Done — outer-loop heap preservation and `tinyValueFuel_object_branch`/members induction landed at `8614075`; unconditional object agreement exposed by P25 |
| **P25** | Expose unconditional shipped tinyAccept agreement | Done — `hobj` removed, nonempty object witnesses added, unconditional `shippedTiny_tinyAccept_agreement` and source entry agreement exposed on `ShippedParserCarrier` at `faa13a8`; no Z0 Program/RefinesSource claimed |
| **M7** | Close shipped materialize/ParserAdmissible frame, N4-IB1/IB3/IB4 and M2/M3/M4 register from P6/M6 | Done — memory bridge closed at `9a30994`; only external N4-CB1 remains, M2/M3 allClosed, M4 external, component certificates exposed |
| **Z4 / C4-C5** | Instantiate shipped parser/builder/encoder refinement from P7/M6/M7/E5 and assemble `loads_dumps` / `dumps_loads` correctness without open wall/carrier premises; decouple correctness from `performanceGateStatus` | Done — source-semantics carrier assembly landed at `42193cc`; end-to-end correctness assembled with no remaining wall/carrier/Z0 premise; decoupled from and consumed by Z5/Z6 |
| **Z5** | Unconditional memory-safety theorem for shipped `loads`/`dumps`, including no UAF/double-free/OOB/invalid-free, in `ShippedMemorySafety`; terminal `FinalNorthStar`/`ZjsonSpec` assembly | Done — unconditional memory safety (`unconditional_shipped_memory_safety`, `unconditional_shipped_correctness_and_memory_safety`) landed at `5402b00`; check-lean builds terminal modules via `5ac3fd6`; conditional only on X3-X5 |
| **Z6 / C6** | Final performance-preservation gate on the pinned shipped source | Done — gate closed at `846ac91` on fresh byte-identical wheel and 29 recorded rows (19 freshly at parity, 7 baseline-identical preserved residuals, 3 baseline-at-parity unmeasured real rows); conductor reconciled Checks/FinalNorthStar/ShippedRefinement at `8d64908` and added Performance/Checks to check-lean at `e3d658d` |
| **Z7** | Build final wheel, smoke test, Lean checks, audit; prepare external publication | Done — fresh 2026-12-26 verification on `zjson-01a28f52`: wheel SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` (Nix and `scripts/build-wheel.sh`), wheel smoke pass, check-lean 407 jobs pass, whole build 789 jobs pass, release record/public-claim checks pass, C6 evidence consistent, runtime pins unchanged; legacy ReleaseFast checks remain blocked on absent historical artifacts recorded in `docs/RELEASE-VERIFICATION.md`; no external publication performed |
| **X3** | Zig compiler / LLVM correctness or verified translation validation | External; X3 float-lowering boundary row discharged to the named assumption |
| **X4** | CPython interpreter semantics / private ABI assumptions | External |
| **X5** | libc / allocator / machine semantics | External |

Current wall products: parser **0**, Z0 **0**, builder/input **0**, encoder **0**,
raw-payload/C3 **0**, float gaps **0**; `wallLines.length = 13` and
`finalBlockerRows.length = 7` in `Zjson/Integration`. The kernel-checked
`performance-c6-gate` row is closed; `FinalNorthStar.finalBlockerRows` still
carries the `release-z7-closure` observation row, and header prose in
`Zjson/Integration/{Checks,EndToEnd,Walls}.lean` still mentions the pre-closure
Z6/Z7 status. Those modules are owned by Z4/Z5, were not edited by Z7, and are
reported to the conductor for reconciliation.

## Proved now (imported by the zjson Lean check)

- `Zjson.JsonCodec` — `encode_valid`, `decode_encode`, `canonical_encode`,
  `canonical_idem`.
- `Zjson.Python.DumpsLaws` — `dumps_valid`, `dumps_roundtrip`,
  `S8.float_value_roundtrip`.
- `Zjson.Integration.ModelEndToEnd` / `EndToEnd` — model-level
  `loads_dumps` / `dumps_loads`, plus the shipped source-semantics correctness
  assembly (`endToEnd_loads_dumps_value`, `endToEnd_loads_dumps_roundtrip`,
  `endToEnd_dumps_loads_canonical`, `endToEnd_correctness`) with no remaining
  wall, carrier or Z0-program premise.
- `Zjson.Integration.ShippedRefinement` — closed
  `ShippedRefinementInterface`/`ShippedRefinementCarriers` from the direct
  shipped source carriers (P5/P7/P25 parser source run agreement and
  unconditional tiny acceptance, P6 materialize frame, M7 memory/CPython bridge
  components, builder/input carriers and the E5 encoder carrier); zero Z0
  Program/RefinesSource claims and zero open source-carrier obligations.
- `Zjson.Integration.ShippedMemorySafety` / `FinalNorthStar` —
  `unconditional_shipped_memory_safety`,
  `unconditional_shipped_correctness_and_memory_safety` and
  `witness_finalNorthStar`, conditional only on the explicit
  `ExternalX3X5Assumptions`; includes no UAF/double-free/OOB/invalid-free,
  allocator/CPython/refcount safety, parser/materialize source safety and the
  shipped loads boundary, with the legacy Z0 premise removed.
- `Zjson.MemoryBridge.ShippedFaultFreedom` — conditional shipped-path span
  readability, one-release/discharge and fault-freedom laws over the explicit
  `InputOps.Admissible` boundary.
- `Zjson.Integration.Performance` / `Checks` — `performanceGateStatus = .closed`,
  nine pinned runtime source digests, 29 recorded C6 rows with count and
  disposition theorems, `witness_performance_gate_closed`, and the integration
  wall/source-boundary witnesses (`wallCounts_closed`, 0 walls, 13 `wallLines`).
- `Zjson.Integration.Walls` — exact all-zero source-wall package
  (`wallCounts_closed`) and the kernel-checked residual wall/external records.

The external boundary X3-X5 remains explicit; the closure DAG does not turn
it into a proved theorem. All reported Lean axioms are within
`{propext, Classical.choice, Quot.sound}`; no `sorry`, `admit`, `native_decide`
or custom axiom is used.
