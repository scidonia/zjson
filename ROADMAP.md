# zjson final north-star closure roadmap

The closeout wave (`dag/zjson-close`, tip `1d9f12a`) closed the tiny builder/input
wall and discharged four Z0 external-boundary rows. The final wave's E4 and P4
branches then closed the remaining encoder/float and parser/Z0 walls, so every
source-wall manifest is empty (parser 0, Z0 0, builder/input 0, encoder 0,
raw/C3 0, float gaps 0). Z4 has proved the carrier-only refinement/end-to-end
slice (`ShippedRefinementCarriers`, `endToEnd_model_assembly`), while the full
shipped refinement remains blocked on a full-parser Z0 `Program`/`RefinesSource`
and shipped parser/memory carrier instances.

The north-star work is now structured into independent prerequisite slices
before the terminal assembly:

- **P5** completes the shipped parser source carrier and the `RefinesSource` /
  `FuelAdequate` proof, including the parser value-carrier agreement.  This is
  the source-level parser proof that P4's closed source-wall manifests left
  without a full-parser program instance.
- **M5** closes the memory bridge: shipped `InputOps.Admissible`,
  `ParserAdmissible` / `MaterializeTransitionAdmissible`, C3 span/provenance,
  CPython private/buffer contracts, the M2/M3/M4 register, and the concrete
  `ShippedMemorySafetyCertificate`.
- **E5** closes the shipped encoder/CPython carrier: `DumpsModelImplementation`
  for compact dumps and the CPython `FloatText` linkage to the proved
  `FloatRendererSourceContract`.

P5, M5, and E5 are independent wave-1 slices. Z4 consumes their interfaces and
assembles the shipped refinement and correctness end-to-end theorems. Z5 then
proves the unconditional shipped memory-safety theorem; Z6 closes the C6
performance gate and the terminal `FinalNorthStar` assembly; Z7 performs release
verification. The source-pin invariant is explicit: Z6 measures the pinned
runtime source and does not silently change runtime source bytes; if a source
optimization is required after the source proofs land, it is a separate
successor item, not a silent edit inside the performance gate.

Every closed row requires complete source semantics, ownership/lifetime obligations
and a non-vacuity witness; a genuinely external row is discharged only by a
kernel-checked theorem tying it to the named X3-X5 assumption, never by assertion.
Every theorem keeps the allowed axiom set (`propext`, `Classical.choice`, `Quot.sound`)
and carries its kernel receipt and `#print axioms` evidence. Within each frontier
wave the conductor merges disjoint item branches, reconciles shared integration
counts and docs, and runs the full collector gate before advancing dependent items.

```json
{
  "version": 2,
  "collector": "dag/zjson-final",
  "base": "9f89ecb8692ab315dec8956030e00c49996ae8bd",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
  "interfaces": [
    {
      "id": "PARSER_CARRIER",
      "name": "full shipped parser source carrier and RefinesSource theorem",
      "owner": "P5",
      "surface": [
        "Zjson/ParserProof/FusedRefinement/Refinement.lean",
        "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
        "Zjson/ParserProof/FusedRefinement/Inventory.lean"
      ]
    },
    {
      "id": "MEMORY_CARRIER",
      "name": "shipped memory-bridge carriers and safety certificate",
      "owner": "M5",
      "surface": [
        "Zjson/MemoryBridge/Register.lean",
        "Zjson/MemoryBridge/ShippedFaultFreedom.lean",
        "Zjson/Integration/Memory.lean"
      ]
    },
    {
      "id": "ENCODER_CARRIER",
      "name": "shipped encoder carrier and CPython float linkage",
      "owner": "E5",
      "surface": [
        "Zjson/CPython/ShippedEncoderClosure.lean",
        "Zjson/Python/Dumps.lean",
        "Zjson/Integration/EncoderClosure.lean"
      ]
    },
    {
      "id": "SHIPPED_REFINEMENT",
      "name": "shipped refinement and end-to-end correctness assembly",
      "owner": "Z4",
      "surface": [
        "Zjson/Integration/ShippedRefinement.lean",
        "Zjson/Integration/EndToEnd.lean"
      ]
    },
    {
      "id": "SHIPPED_MEMORY_SAFETY",
      "name": "unconditional shipped memory-safety theorem",
      "owner": "Z5",
      "surface": [
        "Zjson/Integration/ShippedMemorySafety.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "P4",
      "title": "Close remaining parser and Z0 source walls",
      "outcome": "Every remaining parser source wall (8) and Z0 feature wall (3) is closed and removed with kernel-checked, non-vacuous source semantics and witnesses, except genuinely external rows discharged by kernel-checked theorems tying them to the named X3-X5 external assumption; parserSourceWalls and wallRows are empty and all manifests and integration counts state parser 0 and Z0 0.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls",
        "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/Theory/ZigSubset/SourceClosure/Walls",
        "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean",
        "Zjson/Theory/ZigSubset/SourceClosure/Checks.lean",
        "Zjson/MemoryBridge/DictOwnership.lean",
        "Zjson/Integration/EndToEnd.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p4-parser",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "exact parser and Z0 manifest anchors, counts, and witnesses for every removed row"
      ],
      "commit": "proof: close remaining parser and Z0 walls"
    },
    {
      "id": "E4",
      "title": "Close remaining encoder and float-realization walls",
      "outcome": "The remaining encoder source wall (1) and float-realization gaps (3) are closed and removed with kernel-checked, non-vacuous, axiom-clean proofs, or genuinely external rows are discharged by kernel-checked theorems tying them to the named X3-X5 external assumption; r8Walls and floatRealizationGaps are empty and all manifests and integration counts state encoder 0 and float gaps 0.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/Theory/ZigSubset/Encoder",
        "Zjson/Integration/EncoderClosure.lean",
        "Zjson/Integration/EndToEnd.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/e4-float",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "exact encoder and float-gap manifest anchors, counts, and witnesses for every removed row"
      ],
      "commit": "proof: close remaining encoder and float gaps"
    },
    {
      "id": "P5",
      "title": "Complete full shipped parser source carrier and source refinement",
      "outcome": "The shipped fused parser entry is carried by a concrete source/Z0 program and `RefinesSource` plus `FuelAdequate` are proved for the shipped parser model without the generic entry wall; parser source pins and the shipped value-carrier agreement are exposed from the shipped carrier for Z4's `LoadsModelImplementation` assembly, with no unencoded full-parser obligation remaining.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/ParserProof",
        "Zjson/Theory/ZigSubset/SourceClosure",
        "Zjson/Theory/ZigSubset/Core",
        "Zjson/Theory/ZigSubset/Basic.lean",
        "Zjson/Theory/ZigSubset/Semantics.lean",
        "Zjson/Theory/ZigSubset/Contract.lean",
        "Zjson/Lowering",
        "Zjson/Python/BuilderPath.lean",
        "Zjson/Python/Target.lean",
        "Zjson/Python/Ownership.lean",
        "Zjson/Python/Value.lean",
        "Zjson/Python/Checks.lean",
        "Zjson/Python/ProofChecks.lean",
        "Zjson/Python/SecondClient.lean",
        "Zjson/Python/SecondClientChecks.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4 parser-closure files under Zjson/ParserProof/FusedRefinement; P5 extends the full-parser carrier while keeping P4's closed manifests intact",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p5-parser-carrier",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "non-vacuous witness of `RefinesSource`/`FuelAdequate` and exact source pin/sha256 evidence"
      ],
      "commit": "proof: complete shipped parser source carrier"
    },
    {
      "id": "M5",
      "title": "Instantiate shipped memory carriers and close the memory bridge",
      "outcome": "The shipped memory bridge has no open obligation rows: `InputOps.Admissible`, `ParserAdmissible`/`MaterializeTransitionAdmissible`, C3 span/provenance and CPython private/buffer contracts are instantiated for the shipped loads path, M2/M3/M4 are closed, and the concrete component theorems of `ShippedMemorySafetyCertificate` are proved for the shipped carriers over X3-X5 for Z5's certificate assembly.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/MemoryBridge",
        "Zjson/Theory/ZigSubset/MemoryModel.lean",
        "Zjson/Theory/ZigSubset/Memory.lean",
        "Zjson/Theory/ZigSubset/MemoryModelWitness.lean",
        "Zjson/CPython/Allocator.lean",
        "Zjson/CPython/AllocatorChecks.lean",
        "Zjson/CPython/Api.lean",
        "Zjson/CPython/ApiChecks.lean",
        "Zjson/CPython/BufferProtocol.lean",
        "Zjson/CPython/BufferProtocolChecks.lean",
        "Zjson/CPython/Checks.lean",
        "Zjson/CPython/Contract.lean",
        "Zjson/CPython/ConversionModel.lean",
        "Zjson/CPython/Exception.lean",
        "Zjson/CPython/Heap.lean",
        "Zjson/CPython/Layout.lean",
        "Zjson/CPython/MultiRelease.lean",
        "Zjson/CPython/Multiplicity.lean",
        "Zjson/CPython/MultiplicityChecks.lean",
        "Zjson/CPython/Object.lean",
        "Zjson/CPython/Ownership.lean",
        "Zjson/CPython/Private.lean",
        "Zjson/CPython/PrivateChecks.lean",
        "Zjson/CPython/Refcount.lean",
        "Zjson/CPython/RefcountChecks.lean",
        "Zjson/Integration/Memory.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4 memory-bridge files; M5 closes the remaining memory-bridge obligations without changing P4's closed manifests",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m5-memory-carrier",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "M2/M3/M4 register closure, concrete carrier instances and non-vacuity witnesses"
      ],
      "commit": "proof: instantiate shipped memory carriers and close memory bridge"
    },
    {
      "id": "E5",
      "title": "Instantiate shipped encoder carrier and CPython float linkage",
      "outcome": "The shipped compact dumps implementation is proved to satisfy the `DumpsModelImplementation` obligations; the CPython `FloatText` renderer is linked to the proved `FloatRendererSourceContract` over the pinned Ryu backend/primitive record; the resulting carrier theorems are exposed in owned integration modules so Z4's `ShippedEncoderRefinement` and non-vacuity witness no longer depend on a pure-model placeholder or refuted float wall.",
      "dependsOn": ["E4"],
      "ownedPaths": [
        "Zjson/Theory/ZigSubset/Encoder",
        "Zjson/CPython/AdapterEntryClosure.lean",
        "Zjson/CPython/AdapterRefinement.lean",
        "Zjson/CPython/AdapterSource.lean",
        "Zjson/CPython/AdapterTraversalSource.lean",
        "Zjson/CPython/ContainerCapabilitySource.lean",
        "Zjson/CPython/DictWalkSource.lean",
        "Zjson/CPython/EncoderRefcountSource.lean",
        "Zjson/CPython/KeyBodySource.lean",
        "Zjson/CPython/LayoutSource.lean",
        "Zjson/CPython/Options.lean",
        "Zjson/CPython/OptionsChecks.lean",
        "Zjson/CPython/ProbeSource.lean",
        "Zjson/CPython/PyJson.lean",
        "Zjson/CPython/PyJsonChecks.lean",
        "Zjson/CPython/ShippedEncoderClosure.lean",
        "Zjson/CPython/SinkSource.lean",
        "Zjson/Python/Dumps.lean",
        "Zjson/Python/DumpsLaws.lean",
        "Zjson/Python/FloatGlue.lean",
        "Zjson/Integration/EncoderClosure.lean",
        "Zjson/Integration/EncoderCarrier.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed E4 encoder/float closure files; E5 adds the shipped CPython/encoder carrier and float linkage without weakening E4's closed manifests",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/e5-encoder-carrier",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "non-vacuous `DumpsModelImplementation` and CPython float-linkage witnesses with source pins"
      ],
      "commit": "proof: instantiate shipped encoder carrier and float linkage"
    },
    {
      "id": "Z4",
      "title": "Discharge shipped refinement and end-to-end correctness assembly",
      "outcome": "The shipped parser/builder/encoder carriers from P5/M5/E5 are assembled into `ShippedRefinementInterface` and `EndToEnd` correctness theorems (`loads_dumps`, `dumps_loads`, canonical round-trips) with no open remaining-wall or carrier premise; `ShippedRefinement`, `EndToEnd`, `Walls`, `Checks` and integration counts record the exact result, and `EndToEnd` is decoupled from `performanceGateStatus` so Z6 can own performance status without rewriting Z4 files; Z5 remains the unconditional memory-safety terminal theorem and Z6 the terminal `FinalNorthStar` and performance assembly.",
      "dependsOn": ["P4", "E4", "P5", "M5", "E5"],
      "consumes": ["PARSER_CARRIER", "MEMORY_CARRIER", "ENCODER_CARRIER"],
      "ownedPaths": [
        "Zjson/Integration/EndToEnd.lean",
        "Zjson/Integration/ShippedRefinement.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/PyJsonConstruction.lean",
        "Zjson/Integration/ModelEndToEnd.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4/E4 integration reconciliation and the Z4 carrier-only slice; this item replaces the placeholder carrier witnesses with the shipped P5/M5/E5 interfaces",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z4-assembly",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "shipped refinement instantiation and end-to-end correctness theorem evidence"
      ],
      "commit": "proof: discharge shipped refinement and assemble end-to-end theorems"
    },
    {
      "id": "Z5",
      "title": "Prove unconditional shipped memory safety",
      "outcome": "The unconditional shipped memory-safety theorem for shipped loads/dumps (no UAF/double-free/OOB/invalid-free), conditional only on the explicit X3-X5 external assumptions, is proved in `ShippedMemorySafety` from the Z4 shipped refinement and M5 memory carriers with kernel-checked, non-vacuous, axiom-clean evidence.",
      "dependsOn": ["Z4", "M5"],
      "consumes": ["SHIPPED_REFINEMENT", "MEMORY_CARRIER"],
      "ownedPaths": [
        "Zjson/Integration/ShippedMemorySafety.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits P4/E4/Z4 memory-safety interface files; Z5 closes the memory-safety theorem while Z4 owns refinement correctness and Z6 owns FinalNorthStar",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z5-memory-safety",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional shipped memory-safety theorem and witnesses"
      ],
      "commit": "proof: prove unconditional shipped memory safety"
    },
    {
      "id": "Z6",
      "title": "Close C6 performance-preservation gate and terminal FinalNorthStar assembly",
      "outcome": "Every recorded C6 benchmark row is freshly measured at or below parity on the pinned shipped source or explicitly resolved with recorded evidence; `performanceGateStatus`, `FinalNorthStar`, the C6 documentation and `ZjsonSpec` state the exact terminal result, with no runtime source edit inside this item.",
      "dependsOn": ["Z5"],
      "consumes": ["SHIPPED_MEMORY_SAFETY"],
      "ownedPaths": [
        "Zjson/Integration/Performance.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "lean/ZjsonSpec.lean",
        "Zjson/ReleaseFast",
        "benchmarks",
        "docs/PERFORMANCE.md",
        "docs/planning/north-star-performance-gate.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "branch": "wi/z6-performance",
      "evidence": [
        "fresh remotely measured C6 benchmark evidence on the pinned runtime source",
        "`scripts/check-lean.sh` on the item branch",
        "performance-gate, FinalNorthStar and documentation status consistency",
        "no runtime source-pin change without a recorded successor source-refinement item"
      ],
      "commit": "perf: close C6 performance-preservation gate"
    },
    {
      "id": "Z7",
      "title": "Close release verification",
      "outcome": "Final wheel build, wheel smoke, Lean checks, audit records and release documentation are current and mutually consistent; external publishing is prepared but not performed without explicit user authorization.",
      "dependsOn": ["Z6"],
      "ownedPaths": [
        "scripts",
        "docs/RELEASE-VERIFICATION.md",
        "docs/CLOSURE.md",
        "README.md",
        "assets"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "branch": "wi/z7-release",
      "evidence": [
        "wheel build and smoke check",
        "`scripts/check-lean.sh` on the item branch",
        "release documentation and audit consistency"
      ],
      "commit": "docs: close release verification"
    }
  ]
}
```
