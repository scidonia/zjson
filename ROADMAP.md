# zjson final north-star closure roadmap

The closeout wave (`dag/zjson-close`, tip `1d9f12a`) closed the tiny builder/input
wall and discharged four Z0 external-boundary rows. E4 and P4 then closed the
encoder/float and parser/Z0 source-wall manifests (parser 0, Z0 0, builder/input 0,
encoder 0, raw/C3 0, float gaps 0). The first carrier wave landed:

- **E5** (`999398d`, merged `6e33e1d`): shipped compact-dumps carrier and
  CPython `FloatText`/`FloatRendererSourceContract` linkage in
  `Zjson/Integration/EncoderCarrier.lean`.
- **P5 partial** (`d25cf42`, merged `9688131`): source-level shipped parser
  carrier over `sourceFullInvOps`, C15 contract, source fuel adequacy, and C17
  entry agreement in `ShippedParserCarrier.lean`. The full-parser Z0
  `Program`/`RefinesSource`/`FuelAdequate` instance remains open.
- **M5 partial** (`dfa78e4`/`ad8e66e`/`37f87a2`, merged `95ac9e9`): C3 span
  slack closed, descriptor-aware image input carrier instantiated,
  `MemoryCarrierComponents` exposed, and closed wall rows removed
  (`wallLines.length = 13`). N4-IB3 shipped materialize/ParserAdmissible frame,
  remaining conditional CPython rows, register statuses, and receipts remain.

The next structured split separates the remaining obligations so no item is
blocked by an oversized composite:

- **P6** closes universal outer materialize/tiny/UTF-8 source coverage and the
  shipped materialize all-cell frame/all-cell fail-path obligation.
- **P7** consumes P6 and constructs the full shipped parser Z0
  `Program`/`ExternOracle`/`FusedSourceModel`, proving `RefinesSource` and
  `FuelAdequate`.
- **M6** closes the conditional CPython/private/buffer/unicode/dict/refcount
  contract obligations independently.
- **M7** consumes P6 and M6 to close N4-IB1/IB3/IB4, the shipped
  `MaterializeTransitionAdmissible`/`ParserAdmissible` frame, and the M2/M3/M4
  memory-bridge register, exposing component certificates for Z5.
- **Z4** consumes P6/P7/M6/M7 and E5 to assemble shipped refinement and
  correctness end-to-end theorems. `EndToEnd` is decoupled from
  `performanceGateStatus`.
- **Z5** proves unconditional shipped memory safety in `ShippedMemorySafety`
  and owns terminal `FinalNorthStar`/`ZjsonSpec`, decoupled from performance
  status.
- **Z6** closes the C6 performance gate on the pinned shipped source;
  `Performance.lean` carries the status without runtime source edits.
- **Z7** performs release verification (wheel, smoke, Lean, audit, publish
  preparation).

Every closed row requires complete source semantics, ownership/lifetime
obligations and a non-vacuity witness; a genuinely external row is discharged
only by a kernel-checked theorem tying it to the named X3-X5 assumption, never by
assertion. Every theorem keeps the allowed axiom set (`propext`,
`Classical.choice`, `Quot.sound`) and carries kernel receipt and `#print axioms`
evidence. Within each frontier wave the conductor merges disjoint item branches,
reconciles shared integration counts and docs, and runs the full collector gate
before advancing dependent items.

```json
{
  "version": 2,
  "collector": "dag/zjson-final",
  "base": "dd7cfa3586c098a10e532ff75ac7387d81eed2b4",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
  "interfaces": [
    {
      "id": "OUTER_PARSER_FRAME",
      "name": "outer parser source coverage and all-cell materialize frame",
      "owner": "P6",
      "surface": [
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/MaterializeInnerSource.lean"
      ]
    },
    {
      "id": "CPYTHON_CONTRACT",
      "name": "conditional CPython/buffer/unicode/dict contract closure",
      "owner": "M6",
      "surface": [
        "Zjson/CPython/Private.lean",
        "Zjson/MemoryBridge/C3Model.lean",
        "Zjson/MemoryBridge/UnicodeStorage.lean"
      ]
    },
    {
      "id": "FULL_PARSER_REFINEMENT",
      "name": "full shipped parser Z0 program and RefinesSource/FuelAdequate",
      "owner": "P7",
      "surface": [
        "Zjson/ParserProof/FusedRefinement/Refinement.lean",
        "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
        "Zjson/ParserProof/FusedRefinement/Inventory.lean"
      ]
    },
    {
      "id": "TINY_ACCEPT_AGREEMENT",
      "name": "universal source tiny-builder value agreement with ModelFused.tinyAccept",
      "owner": "P8",
      "surface": [
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean"
      ]
    },
    {
      "id": "MEMORY_BRIDGE_COMPONENTS",
      "name": "shipped parser frame and memory-bridge component certificates",
      "owner": "M7",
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
        "Zjson/Integration/EncoderCarrier.lean"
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
      "name": "unconditional shipped memory-safety theorem and terminal assembly",
      "owner": "Z5",
      "surface": [
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/FinalNorthStar.lean"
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
      "id": "P6",
      "title": "Close outer parser source coverage and materialize frame",
      "outcome": "Universal shipped materialize/tiny/UTF-8 source coverage and non-refused source-error agreement are proved, and the all-cell `MaterializeTransitionAdmissible` frame theorem for the shipped materialize path is exposed for M7; P5's remaining source-level gaps are closed without fabricating a Z0 Program.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4/P5 parser source files; P6 extends materialize/tiny/UTF-8 source coverage and exposes the fail-path frame while keeping P4 manifests intact",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p6-parser-frame",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "universal materialize/tiny/UTF-8 coverage, non-refused error coverage, and all-cell frame theorem"
      ],
      "commit": "proof: close outer parser source coverage and materialize frame"
    },
    {
      "id": "M6",
      "title": "Close CPython/private/buffer/unicode/dict contract obligations",
      "outcome": "Conditional CPython/private/buffer/unicode/dict/refcount obligations are proved or reduced to named X3-X5 external assumptions, and CPython boundary reduced-hash/status contracts are reconciled, providing concrete carrier theorems for M7/Z5.",
      "dependsOn": [],
      "ownedPaths": [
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
        "Zjson/MemoryBridge/BufferGrowth.lean",
        "Zjson/MemoryBridge/BufferTokenProvenance.lean",
        "Zjson/MemoryBridge/BytesSink.lean",
        "Zjson/MemoryBridge/C3Interface.lean",
        "Zjson/MemoryBridge/C3Model.lean",
        "Zjson/MemoryBridge/C3Walls.lean",
        "Zjson/MemoryBridge/DictMultiplicity.lean",
        "Zjson/MemoryBridge/DictOwnership.lean",
        "Zjson/MemoryBridge/DictRefs.lean",
        "Zjson/MemoryBridge/RawPayloadBridge.lean",
        "Zjson/MemoryBridge/UnicodeStorage.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed M5 C3/CPython carrier files; M6 closes conditional CPython/buffer/unicode/dict rows while M7 owns the parser frame and register",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m6-cpython-contracts",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "conditional-row closure and CPython boundary reconciliation evidence"
      ],
      "commit": "proof: close CPython buffer unicode and dict contract obligations"
    },
    {
      "id": "P7",
      "title": "Construct full shipped parser Z0 program and RefinesSource",
      "outcome": "A concrete shipped parser Z0 `Program`, `ExternOracle`, and `FusedSourceModel` are constructed and `RefinesSource` plus `FuelAdequate` are proved, closing the generic parser source/entry wall and exposing the full parser refinement for Z4.",
      "dependsOn": ["P6"],
      "consumes": ["OUTER_PARSER_FRAME"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement",
        "Zjson/Theory/ZigSubset/SourceClosure/Encoding.lean",
        "Zjson/Theory/ZigSubset/SourceClosure/Encoded.lean",
        "Zjson/Lowering"
      ],
      "overlap": "advisory",
      "overlapNote": "shares ParserProof/FusedRefinement with P6; P7 depends on P6 and lands after it, extending the source carrier to the full Z0 program/RefinesSource",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p7-parser-program",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "concrete Z0 program, `RefinesSource` and `FuelAdequate` witnesses"
      ],
      "commit": "proof: construct shipped parser program and RefinesSource"
    },
    {
      "id": "M7",
      "title": "Close shipped parser frame and memory-bridge register",
      "outcome": "The shipped materialize frame (`MaterializeTransitionAdmissible`/`ParserAdmissible`), N4-IB1/IB3/IB4, and M2/M3/M4 register obligations are closed from P6/M6 carriers with no open memory-bridge rows; concrete component certificates are exposed for Z5, with named external X3-X5 boundaries unchanged.",
      "dependsOn": ["P6", "M6"],
      "consumes": ["OUTER_PARSER_FRAME", "CPYTHON_CONTRACT"],
      "ownedPaths": [
        "Zjson/MemoryBridge/InputBuffer.lean",
        "Zjson/MemoryBridge/ParserFrame.lean",
        "Zjson/MemoryBridge/ParserFrameWall.lean",
        "Zjson/MemoryBridge/Register.lean",
        "Zjson/MemoryBridge/ShippedFaultFreedom.lean",
        "Zjson/Integration/Memory.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed M5 memory-bridge files; M7 combines P6/M6 carriers and owns the parser frame and register closure",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m7-memory-bridge",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "N4-IB1/IB3/IB4 and M2/M3/M4 closure with non-vacuity witnesses"
      ],
      "commit": "proof: close shipped parser frame and memory bridge register"
    },
    {
      "id": "P8",
      "title": "Close universal tinyAccept value denotation",
      "outcome": "Universal agreement of the shipped source tiny builder's constructed object value with `ModelFused.tinyAccept` is proved over the accepting domain, and the tiny value denotation is exposed on the source parser carrier for Z4's source-level loads assembly; no Z0 Program is claimed.",
      "dependsOn": ["P6", "P7"],
      "consumes": ["OUTER_PARSER_FRAME", "FULL_PARSER_REFINEMENT"],
      "ownedPaths": [
        "Zjson/MemoryBridge/BuilderSourceWalls",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P6/P7 source-carrier surfaces with the tiny-builder value denotation; P8 depends on P6 and P7 and lands after them",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p8-tiny-accept",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "universal tinyAccept value agreement theorem and non-vacuity witnesses"
      ],
      "commit": "proof: close universal tinyAccept value denotation"
    },
    {
      "id": "P9",
      "title": "Discharge the tiny builder per-value source contract",
      "outcome": "The per-value source contract `TinyValueFuelValueSpec` is discharged for the five shipped Tiny method bodies (literal, string, number, array and object), yielding unconditional `shippedTiny_tinyAccept_agreement` over `ModelFused.tinyAccept` and exposing it on `ShippedParserCarrier`; the theorem covers the whole `tinyAccept` accepting domain and claims no Z0 Program.",
      "dependsOn": ["P8", "P6", "P7"],
      "consumes": ["TINY_ACCEPT_AGREEMENT", "OUTER_PARSER_FRAME", "FULL_PARSER_REFINEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends landed P8 conditional tinyAccept reduction by discharging its per-method value obligation; P8/P6/P7 carriers stay intact",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p9-tiny-value",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete accepting witnesses"
      ],
      "commit": "proof: discharge tiny builder per-value source contract"
    },
    {
      "id": "P10",
      "title": "Discharge remaining tiny value branches",
      "outcome": "The remaining `TinyStringBranch`, `TinyNumberBranch`, `TinyArrayBranch` and `TinyObjectBranch` obligations are proved for the shipped Tiny source methods, so `TinyValueFuelValueSpec` is unconditional on the `tinyAccept` accepting domain, `shippedTiny_tinyAccept_agreement` is exposed on `ShippedParserCarrier`, and no Z0 Program is claimed.",
      "dependsOn": ["P9"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P9 branch decomposition; P9 literal branch and P8/P6/P7 carriers stay intact",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p10-tiny-value-remaining",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete accepting witnesses"
      ],
      "commit": "proof: discharge remaining tiny value branches"
    },
    {
      "id": "P11",
      "title": "Discharge general tiny value branches",
      "outcome": "The general `TinyStringBranch`, `TinyNumberBranch`, `TinyArrayBranch` and `TinyObjectBranch` obligations are proved for the shipped Tiny source methods, yielding unconditional `TinyValueFuelValueSpec`, unconditional `shippedTiny_tinyAccept_agreement` over `ModelFused.tinyAccept`'s accepting domain, and the matching source-carrier exposure on `ShippedParserCarrier`; no Z0 Program is claimed.",
      "dependsOn": ["P10"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P9/P10 branch contracts and empty-container cases; P9/P10 carriers stay intact",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p11-tiny-value-general",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete accepting witnesses"
      ],
      "commit": "proof: discharge general tiny value branches"
    },
    {
      "id": "P12",
      "title": "Close remaining tiny value branches with Unicode and key-cache surfaces",
      "outcome": "The residual `TinyStringBranch`, `TinyNumberBranch`, `TinyArrayBranch` and `TinyObjectBranch` obligations are discharged, including any needed public Unicode source content theorem and key-cache bytes-to-codePoints invariant; `TinyValueFuelValueSpec` and `shippedTiny_tinyAccept_agreement` become unconditional over `ModelFused.tinyAccept`'s accepting domain and exposed on `ShippedParserCarrier`, with no Z0 Program claimed.",
      "dependsOn": ["P11"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/UnicodeSourceContracts.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P11 scan bridges; exposes needed Unicode source content and KeyCache bytes-to-codePoints facts in owned shared files",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p12-tiny-value-closure",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete accepting witnesses"
      ],
      "commit": "proof: close remaining tiny value branches"
    },
    {
      "id": "P13",
      "title": "Discharge tiny string and number value branches",
      "outcome": "`TinyStringBranch` and `TinyNumberBranch` are fully proved for the shipped Tiny source methods, integrating the P12 string scan/Unicode helpers and P11 number scan bridges, including `newAscii`/`newUnicodeKnown` and number object denotations; the remaining array/object branch obligations are isolated with no Z0 Program claimed.",
      "dependsOn": ["P12"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/UnicodeSourceContracts.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P12 string scan bridge and P11 number scan bridge; preserves array/object contracts for successor",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p13-tiny-string-number",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "TinyStringBranch and TinyNumberBranch theorems with concrete witnesses"
      ],
      "commit": "proof: discharge tiny string and number value branches"
    },
    {
      "id": "P14",
      "title": "Discharge tiny number value branch",
      "outcome": "`TinyNumberBranch` is fully proved for the shipped Tiny source number method, including the model `tinyNumber` phase decomposition, accepted-lexeme `parseDecimalLong`/`floatOfDecimalBytes` correctness, signed/unsigned/float object denotations, branch dispatch, and concrete number witnesses; the remaining array/object branch obligations are isolated with no Z0 Program claimed.",
      "dependsOn": ["P13"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/UnicodeSourceContracts.lean",
        "Zjson/MemoryBridge/BuilderByteContracts.lean",
        "Zjson/MemoryBridge/BuilderByteSourceContracts.lean",
        "Zjson/CPython/ConversionModel.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P11 number scan bridges and P13 string branch; leaves array/object contracts for successor",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p14-tiny-number",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "TinyNumberBranch theorem and concrete number witnesses"
      ],
      "commit": "proof: discharge tiny number value branch"
    },
    {
      "id": "P15",
      "title": "Close tiny number branch finish and dispatch",
      "outcome": "The residual `TinyNumberBranch` obligations are fully discharged: exponent phase source alignment, `tinyNumberFinish` and signed/unsigned/float object denotations, model/source tail connection, branch dispatch, and concrete signed/unsigned/float witnesses; `ShippedParserCarrier`/`Axioms` integrate the discharged string and number branches without claiming a Z0 Program.",
      "dependsOn": ["P14"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/UnicodeSourceContracts.lean",
        "Zjson/MemoryBridge/BuilderByteContracts.lean",
        "Zjson/MemoryBridge/BuilderByteSourceContracts.lean",
        "Zjson/CPython/ConversionModel.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserNumberSource.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P14 number alignment; leaves array/object contracts for successor",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p15-tiny-number-finish",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "TinyNumberBranch theorem and concrete number witnesses"
      ],
      "commit": "proof: close tiny number branch finish and dispatch"
    },
    {
      "id": "P16",
      "title": "Finish tiny number branch connection and dispatch",
      "outcome": "`TinyNumberBranch` is closed end-to-end: signed/unsigned finish source alignment, model/source number step connection, `tinyValueFuel_number_dispatch` and `tinyValueFuel_number_branch`, concrete signed/unsigned/float witnesses, and `ShippedParserCarrier`/`Axioms` integration for the discharged string and number branches; no Z0 Program is claimed.",
      "dependsOn": ["P15"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserNumberSource.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyScalarMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/UnicodeSourceContracts.lean",
        "Zjson/MemoryBridge/BuilderByteContracts.lean",
        "Zjson/MemoryBridge/BuilderByteSourceContracts.lean",
        "Zjson/CPython/ConversionModel.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "completes P14/P15 number branch and integrates with P13 discharged string branch",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p16-tiny-number-close",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "TinyNumberBranch theorem and concrete number witnesses"
      ],
      "commit": "proof: close tiny number branch connection and dispatch"
    },
    {
      "id": "P17",
      "title": "Discharge tiny array value branch",
      "outcome": "`TinyArrayBranch` is fully proved for the shipped Tiny source array method over general nonempty `TinyArrBodyAt` derivations, including recursive child value/fuel contracts, heap-cell preservation, list-cell denotation, branch dispatch, and concrete array witnesses; `TinyObjectBranch` remains the only residual tiny-value branch and no Z0 Program is claimed.",
      "dependsOn": ["P16"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P10 empty-array case and P16 combined reduction; preserves P13/P16 string/number carriers",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p17-tiny-array",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "TinyArrayBranch theorem and concrete array witnesses"
      ],
      "commit": "proof: discharge tiny array value branch"
    },
    {
      "id": "P18",
      "title": "Discharge tiny object value branch and expose unconditional tiny agreement",
      "outcome": "`TinyObjectBranch` is fully proved for the shipped Tiny source object method over general `TinyObjBodyAt`/`TinyMembersAt` derivations, including quoted-key string handling, key-cache content invariants, dict-cell dedup/upsert denotation, heap preservation, branch dispatch, and concrete object witnesses; `TinyValueFuelValueSpec` and `shippedTiny_tinyAccept_agreement` become unconditional over `ModelFused.tinyAccept`'s accepting domain and exposed on `ShippedParserCarrier`, with no Z0 Program claimed.",
      "dependsOn": ["P17"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "extends P10 empty-object case and P17 remaining-branch reduction; may expose KeyCache content invariants",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p18-tiny-object",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete object witnesses"
      ],
      "commit": "proof: discharge tiny object value branch and unconditional tiny agreement"
    },
    {
      "id": "P19",
      "title": "Discharge tiny object branch with eviction-aware heap preservation",
      "outcome": "The heap-preservation relation is reformulated to account for reachable key-cache eviction and duplicate-key dict replacement while retaining denotation transport for existing value cells; `TinyObjectBranch` is fully proved over general `TinyObjBodyAt`/`TinyMembersAt`, including quoted-key cache hit/miss, dict dedup/upsert denotation, heap preservation, dispatch, and object witnesses; `TinyValueFuelValueSpec` and `shippedTiny_tinyAccept_agreement` become unconditional and exposed on `ShippedParserCarrier`, with no Z0 Program claimed.",
      "dependsOn": ["P18"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P18 key-cache content invariant and must revise the P17 heap-preservation relation for cache eviction/duplicate replacement",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p19-tiny-object-close",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete object witnesses"
      ],
      "commit": "proof: discharge tiny object branch and unconditional tiny agreement"
    },
    {
      "id": "P20",
      "title": "Close tiny object branch with match-style eviction-aware transport",
      "outcome": "The eviction-aware heap-preservation relation and its `ParserValueDenotes`/`ParserValuesDenote`/`ParserObjectEntriesDenote` transport are proved using a match-style mutual recursion (or explicit recursor), freeing the object branch; keyed `tinyString(true)`, general `TinyObjBodyAt`/`TinyMembersAt` induction, dict dedup/upsert denotation, object witnesses, and unconditional `shippedTiny_tinyAccept_agreement` exposure on `ShippedParserCarrier` are completed with no Z0 Program claimed.",
      "dependsOn": ["P19"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserValueDenotation.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P18/P19 key-cache content and eviction-aware heap preservation; may expose/match ParserValueDenotation transport patterns",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p20-tiny-object-final",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete object witnesses"
      ],
      "commit": "proof: close tiny object branch and unconditional tiny agreement"
    },
    {
      "id": "P21",
      "title": "Finish tiny object branch keyed string and dict loop",
      "outcome": "Keyed `tinyString(true)` cache hit/miss/content and `keyCacheStore` eviction-aware preservation are proved, dict dedup/upsert `ParserObjectEntriesDenote` and duplicate payload survival are proved, and general `TinyObjBodyAt`/`TinyMembersAt` induction for `tinyObjectLoop` closes `TinyObjectBranch` with object witnesses and unconditional `shippedTiny_tinyAccept_agreement` on `ShippedParserCarrier`; no Z0 Program claimed.",
      "dependsOn": ["P20"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserValueDenotation.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P20 eviction-aware heap preservation and cache-id uniqueness; close object branch and unconditional agreement",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p21-tiny-object-finish",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete object witnesses"
      ],
      "commit": "proof: finish tiny object branch and unconditional tiny agreement"
    },
    {
      "id": "P22",
      "title": "Prove keyed tiny string branch and cacheStore eviction preservation",
      "outcome": "`TinyHeapPreserved` is proved for `keyCacheStore` and fresh-alloc-plus-store, and the keyed `tinyString(true)` cache hit/miss branch is fully proved with cache-content/heap preservation and concrete keyed string witnesses; dict dedup/upsert and object loop remain isolated, with no Z0 Program claimed.",
      "dependsOn": ["P21"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserValueDenotation.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "uses P21 keyCacheStore occurrence/deleted-entry lemmas and P20 eviction-aware TinyHeapPreserved",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p22-tiny-keyed-string",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "keyed string branch theorem and concrete witnesses"
      ],
      "commit": "proof: prove keyed tiny string branch and cacheStore preservation"
    },
    {
      "id": "P23",
      "title": "Close tiny object loop and unconditional agreement",
      "outcome": "Dict dedup/upsert `ParserObjectEntriesDenote` and duplicate payload survival are proved, general `TinyObjBodyAt`/`TinyMembersAt` induction closes `tinyObjectLoop`/`TinyObjectBranch` using the P22 keyed string branch, object witnesses are added, `hobj` is removed from the reduction, and unconditional `shippedTiny_tinyAccept_agreement` is exposed on `ShippedParserCarrier`; no Z0 Program claimed.",
      "dependsOn": ["P22"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserValueDenotation.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "consumes P22 keyed string branch and cacheStore preservation; closes final tiny object branch",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p23-tiny-object-loop",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete object witnesses"
      ],
      "commit": "proof: close tiny object loop and unconditional tiny agreement"
    },
    {
      "id": "P24",
      "title": "Close tiny object loop induction and unconditional tiny agreement",
      "outcome": "The general `TinyObjectLoopClaim`/`TinyMembersAt` induction and `TinyObjectBranch` are proved with an outer-loop-base heap-preservation relation that permits duplicate-key value-cell replacement and cache-only duplicate erasure at dictionary finish; object branch/dispatch and concrete nonempty object witnesses are added; `hobj` is removed and unconditional `shippedTiny_tinyAccept_agreement` is exposed on `ShippedParserCarrier`; `Axioms.lean` is updated and whole build, `check-lean.sh`, and axiom census pass with no Z0 Program claimed.",
      "dependsOn": ["P23"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/SourceWalls/ParserValueDenotation.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyContainerMethods.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyHelperDenotations.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyRunClosure.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinySourceBoundary.lean",
        "Zjson/MemoryBridge/BuilderSourceWalls/TinyStringMethods.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/ParserProof/FusedRefinement/KeyCacheSource.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "continues P23 dict dedup/object finish helpers; close final tiny branch and unconditional agreement",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p24-tiny-object-loop-final",
      "evidence": [
        "focused module build and whole-project `lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete nonempty object witnesses"
      ],
      "commit": "proof: close tiny object loop induction and unconditional agreement"
    },
    {
      "id": "P25",
      "title": "Expose unconditional shipped tinyAccept agreement",
      "outcome": "The closed `tinyValueFuel_object_branch` is threaded through the branch reductions so `hobj` is removed from `TinyValueFuelValueSpec_of_remainingBranches`/`_of_containerBranches`, `TinyValueFuelValueSpec` and unconditional `shippedTiny_tinyAccept_agreement` (and source entry agreement) are exposed on `ShippedParserCarrier`, concrete nonempty object accepting witnesses are added, `Axioms.lean` is updated, and focused build, whole build, `check-lean.sh`, and axiom census pass; no Z0 Program claimed.",
      "dependsOn": ["P24"],
      "consumes": ["TINY_ACCEPT_AGREEMENT"],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls/TinyAcceptAgreement.lean",
        "Zjson/ParserProof/FusedRefinement/ShippedParserCarrier.lean",
        "Zjson/ParserProof/FusedRefinement/Axioms.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "threads P24 closed object branch into existing reductions and exposes unconditional shipped agreement",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p25-tiny-agreement-exposure",
      "evidence": [
        "focused module build and whole-project `lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional `shippedTiny_tinyAccept_agreement` and concrete nonempty object witnesses"
      ],
      "commit": "proof: expose unconditional shipped tinyAccept agreement"
    },
    {
      "id": "Z4",
      "title": "Assemble source-semantics shipped refinement and end-to-end correctness",
      "outcome": "The user-authorized source-semantics boundary replaces the unimplemented Z0 `Program`/`RefinesSource` premise with direct shipped source carriers from P5/P6/P7/P8/P9/P10/P11, M7 and E5; `ShippedRefinementInterface` and `EndToEnd` correctness theorems (`loads_dumps`, `dumps_loads`, canonical round-trips) are assembled with no open remaining-wall, carrier, or Z0-program premise; `ShippedRefinement`, `EndToEnd`, `Walls`, `Checks` and integration counts record the exact source-boundary result, and `EndToEnd` is decoupled from `performanceGateStatus`.",
      "dependsOn": ["P6", "P7", "P8", "P9", "P10", "P11", "P12", "P13", "P14", "P15", "P16", "P17", "P18", "P19", "P20", "P21", "P22", "P23", "P24", "P25", "M6", "M7", "E5"],
      "consumes": ["FULL_PARSER_REFINEMENT", "TINY_ACCEPT_AGREEMENT", "CPYTHON_CONTRACT", "MEMORY_BRIDGE_COMPONENTS", "ENCODER_CARRIER"],
      "ownedPaths": [
        "Zjson/Integration/EndToEnd.lean",
        "Zjson/Integration/ShippedRefinement.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/PyJsonConstruction.lean",
        "Zjson/Integration/ModelEndToEnd.lean",
        "Zjson/Integration/SourceCarrier.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4/E4/M5 integration reconciliation; Z4 now uses the user-authorized source-semantics carrier boundary instead of a Z0 Program/RefinesSource instance",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z4-source-assembly",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "shipped refinement instantiation and end-to-end correctness theorem evidence"
      ],
      "commit": "proof: discharge shipped refinement and assemble end-to-end theorems"
    },
    {
      "id": "Z5",
      "title": "Prove unconditional shipped memory safety and terminal assembly",
      "outcome": "The unconditional shipped memory-safety theorem for shipped loads/dumps (no UAF/double-free/OOB/invalid-free), conditional only on the explicit X3-X5 external assumptions, is proved in `ShippedMemorySafety` from the Z4 shipped refinement and M6/M7 memory carriers; `FinalNorthStar` and `ZjsonSpec` state the terminal result, with `FinalNorthStar` decoupled from `performanceGateStatus`.",
      "dependsOn": ["Z4", "M6", "M7"],
      "consumes": ["SHIPPED_REFINEMENT", "CPYTHON_CONTRACT", "MEMORY_BRIDGE_COMPONENTS"],
      "ownedPaths": [
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "lean/ZjsonSpec.lean"
      ],
      "overlap": "advisory",
      "overlapNote": "inherits landed P4/E4/M5/P5 integration files; Z5 owns the memory-safety theorem and terminal FinalNorthStar/ZjsonSpec assembly while Z4 owns refinement correctness and Z6 owns Performance",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z5-memory-safety",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "fresh proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional shipped memory-safety theorem and terminal witness evidence"
      ],
      "commit": "proof: prove unconditional shipped memory safety"
    },
    {
      "id": "Z6",
      "title": "Close C6 performance-preservation gate",
      "outcome": "Every recorded C6 benchmark row is freshly measured at or below parity on the pinned shipped source or explicitly resolved with recorded evidence; `performanceGateStatus`, the C6 documentation and benchmark evidence state the exact result, with no runtime source edit inside this item.",
      "dependsOn": ["Z5"],
      "consumes": ["SHIPPED_MEMORY_SAFETY"],
      "ownedPaths": [
        "Zjson/Integration/Performance.lean",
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
        "performance-gate and documentation status consistency",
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
