# zjson north-star proof-lane roadmap

Wave 1 (`dag/zjson-active`, merge tip `59f2a85`) completed items P1, E1 and
M1 with the exact remaining wall rows retained.  This wave targets the
residual wall families that block `docs/CLOSURE.md` items Z4/C4–C5 (shipped
parser/builder refinement and end-to-end assembly) and Z5 (unconditional
shipped memory safety), over the same pinned
`zigolean@0092d2110362f4f168e01266a33868613e96b864` implementation.

Each lane owns only its wall-family modules and new proof modules.  The
shared `Zjson/Integration/` count and assertion surfaces are shared by the
three lanes and are reconciled by the conductor at acceptance; the aggregate
counts stay exact.  Every wall row is removed only with complete source
semantics, ownership/lifetime obligations, and a non-vacuity witness;
otherwise the exact wall row and its source anchor remain.  Every theorem
keeps the allowed axiom set (`propext`, `Classical.choice`, `Quot.sound`) and
carries its kernel receipt and `#print axioms` evidence.  The external
boundary `X3`–`X5` remains explicit.

```json
{
  "version": 2,
  "collector": "dag/zjson-northstar",
  "base": "59f2a854269506a0baaac9b9468569174acd31d8",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
  "interfaces": [],
  "settlements": [],
  "items": [
    {
      "id": "P2",
      "title": "Advance parser and Z0 residual source walls",
      "outcome": "The remaining eight parser source walls (FusedEntry materializeInner, Parser methods, SinkEntry ensureEntryTable globals/function, SinkWalk materializeWith) and seven Z0 feature/source walls are closed with complete source semantics, ownership/lifetime obligations, and non-vacuity witnesses, or each unclosable row is reduced to an exact named residual wall with its source anchor and feature census; the wall manifests and counts state the exact result.",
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
      "branch": "wi/p2-parser",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "wall manifest anchors, exact counts, and non-vacuity witnesses for every removed or changed row"
      ],
      "commit": "proof: advance parser and Z0 residual source walls"
    },
    {
      "id": "M2",
      "title": "Advance the tiny builder/input residual wall",
      "outcome": "The remaining builder/input wall `zigolean_tiny_materialize` and its 19-feature residual census are closed with complete tiny-builder source semantics, ownership and lifetime obligations, and a non-vacuity witness, or the wall is reduced to an exact named residual with its source anchor and feature census; the builder/input manifest and counts state the result with kernel-checked, axiom-clean proofs.",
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
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m2-tiny",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "builder/input wall manifest anchors, exact counts, and non-vacuity witnesses for every removed or changed row"
      ],
      "commit": "proof: advance tiny materialize builder residual"
    },
    {
      "id": "E2",
      "title": "Advance encoder and float realization residual walls",
      "outcome": "The remaining encoder float-format wall and four float-realization gaps (the C1 Ryu interval/round-trip/shortest-decimal residual blockers, short-form observations, and X3 float lowering boundary) are closed with kernel-checked, non-vacuous, axiom-clean proofs, or reduced to exact named residual walls; the encoder wall and float-gap manifests and counts state the result.",
      "dependsOn": [],
      "ownedPaths": [
        "Zjson/Theory/ZigSubset/Encoder",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/e2-float",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "encoder wall and float-gap manifest anchors, exact counts, and non-vacuity witnesses for every removed or changed row"
      ],
      "commit": "proof: advance encoder float realization residuals"
    }
  ]
}
```
