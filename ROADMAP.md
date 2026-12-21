# zjson north-star closeout roadmap

Waves 1 and 2 (`dag/zjson-active` tip `59f2a85`, `dag/zjson-northstar` tip
`773d1d2`) completed the lane census work: all 21 remaining wall rows carry
exact anchors, line ranges and feature censuses, but the wall counts are still
parser 8, Z0 7, builder/input 1, encoder 1, raw/C3 0, float 4.  This final DAG
closes those residual walls and the Z4-Z7 closure chain to the north star.

The three wall-closure lanes own their wall-family modules and shared
`Zjson/Integration/` assertion surfaces.  `Z4` runs only after all three wall
lanes merge; `Z5`, `Z6`, and `Z7` follow in dependency order.  Every wall row
is removed only with complete source semantics, ownership/lifetime obligations
and a non-vacuity witness; a row whose obligation is an explicit `X3`-`X5`
external boundary is discharged by a kernel-checked theorem tying it to the
named external assumption, never by an unchecked claim.  Every theorem keeps
the allowed axiom set (`propext`, `Classical.choice`, `Quot.sound`) and carries
its kernel receipt and `#print axioms` evidence.

```json
{
  "version": 2,
  "collector": "dag/zjson-close",
  "base": "773d1d21bca1d2bae62fa9d256d802cd6bed7ef7",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
  "interfaces": [],
  "settlements": [],
  "items": [
    {
      "id": "P3",
      "title": "Close parser and Z0 residual source walls",
      "outcome": "Every remaining parser source wall (8) and Z0 feature/source wall (7) is closed and removed from the manifests with complete source semantics, ownership/lifetime obligations and non-vacuity witnesses, or an explicit X3-X5 external-boundary row is discharged by a kernel-checked theorem tying it to the named external assumption; the parser/Z0 manifests and integration counts state the exact result and no row remains only as census metadata.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/ParserProof/FusedRefinement/SourceWalls",
        "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
        "Zjson/Theory/ZigSubset/SourceClosure/Walls",
        "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/p3-parser",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "removed/changed wall rows with non-vacuity witnesses and exact counts"
      ],
      "commit": "proof: close parser and Z0 residual source walls"
    },
    {
      "id": "M3",
      "title": "Close tiny builder/input residual wall",
      "outcome": "The remaining builder/input wall `zigolean_tiny_materialize` and its 13-feature residual census are closed and removed with complete tiny-builder source semantics, ownership/lifetime obligations and a non-vacuity witness, or explicit X3-X5 external-boundary features are discharged by a kernel-checked theorem tying them to the named external assumptions; the builder/input manifest and integration counts state the exact result.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/MemoryBridge/BuilderSourceWalls",
        "Zjson/MemoryBridge/BuilderSourceWalls.lean",
        "Zjson/MemoryBridge/BuilderSourceContracts.lean",
        "Zjson/MemoryBridge/FusedExtSourceContracts.lean",
        "Zjson/MemoryBridge/TinyCoreClient.lean",
        "Zjson/MemoryBridge/TinyRunCore.lean",
        "Zjson/MemoryBridge/TinySlots.lean",
        "Zjson/MemoryBridge/TinyKeyCache.lean",
        "Zjson/MemoryBridge/TinySourcePilot.lean",
        "Zjson/MemoryBridge/TinyLiteralPilot.lean",
        "Zjson/MemoryBridge/TinyBuilderCore.lean",
        "Zjson/MemoryBridge/R4bChecks.lean",
        "Zjson/MemoryBridge/R4cChecks.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/EndToEnd.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m3-builder",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "removed/changed wall rows with non-vacuity witnesses and exact counts"
      ],
      "commit": "proof: close tiny builder residual wall"
    },
    {
      "id": "E3",
      "title": "Close encoder and float-realization residual walls",
      "outcome": "The remaining encoder source wall (1) and float-realization gaps (4), including the C6/C7 ops-observation bridge residuals, are closed and removed with kernel-checked, non-vacuous, axiom-clean proofs, or explicit X3-X5 external-boundary rows are discharged by kernel-checked theorems tying them to the named external assumptions; the encoder/float manifests and integration counts state the exact result.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/Theory/ZigSubset/Encoder",
        "Zjson/Integration/EncoderClosure.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/e3-encoder",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "removed/changed wall rows with non-vacuity witnesses and exact counts"
      ],
      "commit": "proof: close encoder and float-realization residual walls"
    },
    {
      "id": "Z4",
      "title": "Discharge shipped refinement and end-to-end assembly",
      "outcome": "ShippedRefinementInterface is instantiated from the closed wall manifests and source carriers, the shipped parser/builder/encoder refinement is proved, and loads_dumps/dumps_loads end-to-end theorems are assembled without an open remaining-wall predicate; FinalNorthStar, ShippedRefinement, EndToEnd and integration counts state the exact result.",
      "dependsOn": ["P3", "M3", "E3"],
      "ownedPaths": [
        "Zjson/Integration",
        "Zjson/Python",
        "Zjson/ParserProof",
        "Zjson/MemoryBridge",
        "Zjson/Theory/ZigSubset",
        "lean/ZjsonSpec.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z4-assembly",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "shipped-refinement witnesses and end-to-end theorem statements with no open WallPredicate"
      ],
      "commit": "proof: discharge shipped refinement and assemble end-to-end theorems"
    },
    {
      "id": "Z5",
      "title": "Prove unconditional shipped memory safety",
      "outcome": "The unconditional shipped memory-safety theorem for shipped loads/dumps (no UAF/double-free/OOB/invalid-free), conditional only on the explicit X3-X5 external assumptions, is proved and recorded in FinalNorthStar with kernel-checked, non-vacuous, axiom-clean evidence.",
      "dependsOn": ["Z4"],
      "ownedPaths": [
        "Zjson/Integration",
        "Zjson/MemoryBridge",
        "Zjson/ParserProof",
        "Zjson/Theory/ZigSubset",
        "lean/ZjsonSpec.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/z5-memory-safety",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional memory-safety theorem with non-vacuity witness"
      ],
      "commit": "proof: prove unconditional shipped memory safety"
    },
    {
      "id": "Z6",
      "title": "Close C6 performance-preservation gate",
      "outcome": "Every recorded C6 benchmark row is at or below parity or explicitly resolved with fresh remotely measured evidence; performanceGateStatus and the C6 documentation state the exact result, with no unsupported parity claim.",
      "dependsOn": ["Z5"],
      "ownedPaths": [
        "Zjson/Integration/Performance.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/ReleaseFast",
        "benchmarks",
        "python/src",
        "scripts/build-wheel.sh",
        "scripts/check-wheel.sh",
        "docs/PERFORMANCE.md",
        "docs/planning/north-star-performance-gate.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/z6-performance",
      "evidence": [
        "fresh remotely measured benchmark evidence for every row",
        "updated performanceGateStatus and C6 documentation",
        "build/check verification on final bytes"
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
        "lean/ZjsonSpec.lean",
        "Zjson/Integration",
        "assets"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "branch": "wi/z7-release",
      "evidence": [
        "final wheel build and smoke evidence",
        "final Lean check and axiom audit evidence",
        "updated release/closure documentation"
      ],
      "commit": "docs: close release verification"
    }
  ]
}
```
