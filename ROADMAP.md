# zjson final north-star closure roadmap

The closeout wave (`dag/zjson-close`, tip `1d9f12a`) closed the tiny builder/input
wall and discharged four Z0 external-boundary rows. The final wave's E4 and P4
branches then closed the remaining encoder/float and parser/Z0 walls, so every
source-wall manifest is empty (parser 0, Z0 0, builder/input 0, encoder 0,
raw/C3 0, float gaps 0). Z4 has proved the carrier-only refinement/end-to-end
slice (`ShippedRefinementCarriers`, `endToEnd_model_assembly`), while the full
shipped refinement remains blocked on a full-parser Z0 `Program`/`RefinesSource`
and shipped parser/memory carrier instances. The remaining sequence is Z4 full
shipped refinement/end-to-end assembly, Z5 unconditional shipped memory safety,
Z6 the C6 performance gate, and Z7 release verification.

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
  "base": "1d9f12ac620626ff13adafadf76c0845beb098e6",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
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
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "exact parser and Z0 manifest anchors, counts, and witnesses for every removed row"
      ],
      "branch": "wi/p4-parser",
      "workflow": "lean-proof",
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
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "exact encoder and float-gap manifest anchors, counts, and witnesses for every removed row"
      ],
      "branch": "wi/e4-float",
      "workflow": "lean-proof",
      "commit": "proof: close remaining encoder and float gaps"
    },
    {
      "id": "Z4",
      "title": "Discharge shipped refinement and end-to-end assembly",
      "outcome": "ShippedRefinementInterface is instantiated from the closed wall manifests and source carriers, the shipped parser/builder/encoder refinement is proved, and loads_dumps/dumps_loads end-to-end theorems are assembled without an open remaining-wall predicate; FinalNorthStar, ShippedRefinement, EndToEnd and integration counts state the exact result.",
      "dependsOn": ["P4", "E4"],
      "ownedPaths": [
        "Zjson/Integration",
        "Zjson/Python",
        "Zjson/ParserProof",
        "Zjson/MemoryBridge",
        "Zjson/Theory/ZigSubset",
        "lean/ZjsonSpec.lean"
      ],
      "profile": "Assurance",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "shipped refinement instantiation and end-to-end theorem evidence"
      ],
      "branch": "wi/z4-assembly",
      "workflow": "lean-proof",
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
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "unconditional shipped memory-safety theorem and witnesses"
      ],
      "branch": "wi/z5-memory-safety",
      "workflow": "lean-proof",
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
      "profile": "Standard",
      "evidence": [
        "fresh remotely measured C6 benchmark evidence",
        "`scripts/check-lean.sh` on the item branch",
        "performance-gate documentation and status consistency"
      ],
      "branch": "wi/z6-performance",
      "workflow": "build-first",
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
      "profile": "Standard",
      "evidence": [
        "wheel build and smoke check",
        "`scripts/check-lean.sh` on the item branch",
        "release documentation and audit consistency"
      ],
      "branch": "wi/z7-release",
      "workflow": "build-first",
      "commit": "docs: close release verification"
    }
  ]
}
```
