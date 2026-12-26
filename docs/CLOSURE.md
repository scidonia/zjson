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
  Z1["Z1 / M1d: parser source walls (0 parser, 0 Z0 feature)"]:::done
  Z2["Z2 / M2d: memory source walls (0 builder/input, 0 raw-payload)"]:::done
  Z3["Z3 / C2c: encoder source wall (0) + float gaps (0)"]:::done
  P5["P5: source parser carrier (partial, landed)"]:::active
  M5["M5: C3 span + memory components (partial, landed)"]:::active
  E5["E5: shipped encoder carrier (done)"]:::done
  P6["P6: outer parser source coverage + materialize frame"]:::open
  M6["M6: CPython/buffer/unicode/dict contracts"]:::open
  P7["P7: full parser Z0 program + RefinesSource"]:::blocked
  M7["M7: shipped parser frame + memory bridge"]:::blocked
  Z4["Z4 / C4-C5: shipped refinement + correctness assembly"]:::blocked
  Z5["Z5: unconditional shipped memory-safety theorem"]:::blocked
  Z6["Z6 / C6: final performance + FinalNorthStar assembly"]:::blocked
  Z7["Z7: release verification (wheel, smoke, Lean, PyPI)"]:::blocked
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
  P7 --> Z4
  M6 --> Z4
  M7 --> Z4
  E5 --> Z4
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
| **Z1 / M1d** | Parser source walls and Z0 feature walls: **0 parser**, **0 Z0 feature** rows remain; `parserSourceWalls = []` and `wallRows = []` with exact retired-anchor/feature records and witness proofs in `ParserStringSource`, `ParserNumberSource`, `ParserEntrySource`, `MaterializeInnerSource` and `SinkMaterializeWitnessProof` | Done — 0 parser + 0 Z0 residual rows |
| **Z2 / M2d** | Memory source walls: **0 builder/input**, **0 raw-payload/C3**; `zigolean_tiny_materialize` is closed and removed (`builderInputWalls = []`, `closedBuilderTinyMaterializeWalls`), with builder/input source semantics, ownership/lifetime proofs and witnesses; `KeyCache`, builder byte/ownership, and raw/C3 residuals closed | Done — 0 builder/input, 0 raw/C3 |
| **Z3 / C2c** | Encoder source and float-renderer realization: **0 encoder/CPython walls**, **0 float gaps**; `r8Walls = []` and `floatRealizationGaps = []` with the X3 lowering boundary discharged and the float closure/witness proofs in the encoder closure modules | Done — 0 encoder wall + 0 float gaps |
| **P5** | Full shipped parser source carrier: concrete source/Z0 program and `RefinesSource`/`FuelAdequate` proof, including the shipped value-carrier agreement; closes the generic parser entry wall | Partial — source carrier and C15/C17 entry agreement landed at `9688131`; superseded by P6/P7 |
| **M5** | Shipped memory carriers and memory-bridge closure: `InputOps.Admissible`, `ParserAdmissible`/`MaterializeTransitionAdmissible`, C3/CPython contracts, M2/M3/M4 register and certificate components | Partial — C3 span slack closed and `MemoryCarrierComponents` landed at `95ac9e9`; superseded by M6/M7 |
| **E5** | Shipped encoder carrier and CPython float linkage: `DumpsModelImplementation` obligations and `FloatRendererSourceContract` linkage exposed for Z4 | Done — `EncoderCarrier` landed at `6e33e1d`; source-pinned carrier and fresh receipts |
| **P6** | Close outer parser source coverage and materialize frame: universal materialize/tiny/UTF-8, non-refused source errors, fail-path memory and all-cell `MaterializeTransitionAdmissible` frame | Partial — all-cell frame, fail-path memory, non-refused error coverage, shipped tiny frame and witness ParserAdmissible landed at `72d0d09`; universal tinyAccept value agreement remains (strictUtf8 premise closed by P7) |
| **M6** | Close CPython/private/buffer/unicode/dict/refcount contract obligations and reconcile reduced-hash/status contracts | Partial — CPython/buffer/dict/unicode carriers and reduced-hash/status contracts landed at `fb10ca7`; M7 Register N4-EX2/DO2 reconciliation and canonical receipts remain |
| **P7** | Construct full shipped parser Z0 `Program`/`ExternOracle`/`FusedSourceModel` and prove `RefinesSource`/`FuelAdequate` | Partial — universal parser source agreement without strictUtf8 and C19 premise removal landed at `cfeea69`; full Z0 Program/RefinesSource/FuelAdequate remains |
| **P8** | Close universal tinyAccept value denotation: source tiny builder value agreement with `ModelFused.tinyAccept` and exposure for Z4 loads | Partial — accepted tiny grammar and conditional reduction landed at `75ee3c7`; `TinyValueFuelValueSpec` for five shipped Tiny methods remains open |
| **P9** | Discharge tiny builder per-value source contract | Partial — decomposed into five branches and fully discharged literal branch landed at `1f1c4e7`; string/number/array/object branches remain open |
| **P10** | Discharge remaining tiny value branches | Partial — branch contracts corrected with source bound/fuel adequacy and empty array/object branches discharged at `745a5b3`; general string/number/array/object branches remain open |
| **P11** | Discharge general tiny value branches | Partial — number digit/fraction/exponent source-model scan bridges landed at `323ec8a`; general string/number/array/object branches remain open |
| **P12** | Close remaining tiny value branches with Unicode and key-cache surfaces | Partial — Unicode trace/steps content and string scan/utf8 bridges landed at `a0f5a40`; remaining string assembly/number/array/object branches and preserved scratch helpers remain open |
| **P13** | Discharge tiny string and number value branches | Partial — `TinyStringBranch` fully discharged at `b2a8da2`; `TinyNumberBranch` and array/object branches remain open |
| **P14** | Discharge tiny number value branch | Partial — number conversion/phase alignment lemmas landed at `6729659`; finish/dispatch/witnesses and array/object branches remain open |
| **P15** | Close tiny number branch finish and dispatch | Partial — exponent/lexeme decomposition and float finish source alignment landed at `2696369`; int finish, step connection, dispatch/witnesses and array/object branches remain open |
| **P16** | Finish tiny number branch connection and dispatch | Done — `TinyNumberBranch` closed end-to-end with string/number carrier integration at `cf0124e`; only array/object branches remain |
| **P17** | Discharge tiny array value branch | Done — `TinyArrayBranch` closed over general nonempty `TinyElemsAt` at `cf0b69e`; only `TinyObjectBranch` remains |
| **P18** | Discharge tiny object value branch | Partial — `TinyKeyCacheContent` invariant and branch threading landed at `8f18a84`; object branch blocked by cache-eviction/duplicate-key heap preservation reformulation |
| **P19** | Discharge tiny object branch with eviction-aware heap preservation | Partial — fresh-object helper exposure landed at `3f12584`; eviction-aware transport hit Lean mutual-recursion limitation and was reverted; object branch remains open |
| **P20** | Close tiny object branch with match-style eviction-aware transport | Partial — eviction-aware TinyHeapPreserved and predicate-restricted transport landed at `d043809`; keyed string/dict/object loop remain open |
| **P21** | Finish tiny object branch keyed string and dict loop | Partial — key-cache store occurrence/deleted-entry lemmas landed at `3950006`; keyed string, dict and object loop remain open |
| **P22** | Prove keyed tiny string branch and cacheStore eviction preservation | Done — keyCacheStore/fresh-alloc preservation and keyed `tinyString(true)` branch landed at `5fdddeb`; dict dedup and object loop remain |
| **P23** | Close tiny object loop and unconditional agreement | Partial — dict dedup alignment and object finish call/frame/ownership/denotation helpers landed at `3209de3`; general object loop induction and unconditional agreement remain |
| **P24** | Close tiny object loop induction and unconditional tiny agreement | Partial — outer-loop heap preservation and `tinyValueFuel_object_branch`/members induction landed at `8614075`; hobj removal, object witnesses, and ShippedParserCarrier exposure remain |
| **P25** | Expose unconditional shipped tinyAccept agreement | Done — `hobj` removed, nonempty object witnesses added, unconditional `shippedTiny_tinyAccept_agreement` and source entry agreement exposed on `ShippedParserCarrier` at `faa13a8`; full parser Z0 `Program`/`RefinesSource` remains the only parser gap |
| **M7** | Close shipped materialize/ParserAdmissible frame, N4-IB1/IB3/IB4 and M2/M3/M4 register from P6/M6 | Done — memory bridge closed at `9a30994`; only external N4-CB1 remains, M2/M3 allClosed, M4 external, component certificates exposed |
| **Z4 / C4-C5** | Instantiate shipped parser/builder/encoder refinement from P7/M6/M7/E5 and assemble `loads_dumps` / `dumps_loads` correctness without open wall/carrier premises; decouple correctness from `performanceGateStatus` | Done — source-semantics carrier assembly landed at `42193cc`; end-to-end correctness assembled with no remaining wall/carrier/Z0 premise, Z5 memory-safety certificate and Z6 performance remain explicit |
| **Z5** | Unconditional memory-safety theorem for shipped `loads`/`dumps`, including no UAF/double-free/OOB/invalid-free, in `ShippedMemorySafety`; terminal `FinalNorthStar`/`ZjsonSpec` assembly | Done — unconditional memory safety (`unconditional_shipped_memory_safety`, `unconditional_shipped_correctness_and_memory_safety`) landed at `5402b00`; check-lean builds terminal modules via `5ac3fd6`; conditional only on X3-X5 |
| **Z6 / C6** | Final performance-preservation gate on the pinned shipped source; current backlog remains open with above-parity rows | Done — gate closed at `846ac91` on fresh byte-identical wheel and 29 recorded rows (19 freshly at parity, 7 baseline-identical preserved residuals, 3 baseline-at-parity unmeasured real rows); conductor reconciled Checks/FinalNorthStar/ShippedRefinement at `8d64908` and added Performance/Checks to check-lean at `e3d658d` |
| **Z7** | Build final wheel, smoke test, Lean checks, audit, publish | Blocked by Z6 |
| **X3** | Zig compiler / LLVM correctness or verified translation validation | External; X3 float-lowering boundary row discharged to the named assumption |
| **X4** | CPython interpreter semantics / private ABI assumptions | External |
| **X5** | libc / allocator / machine semantics | External |

Current wall products: parser **0**, Z0 **0**, builder/input **0**, encoder **0**,
raw-payload/C3 **0**, float gaps **0**; `wallLines.length = 13` and
`finalBlockerRows.length = 7` in `Zjson/Integration`.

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
- `Zjson.Integration.Walls` — exact all-zero wall package (`wallCounts_closed`)
  and the theorem that the unconditional north-star theorem is not yet closed.

The external boundary X3-X5 remains explicit; the closure DAG does not turn
it into a proved theorem.
