# zjson proof-lane roadmap

The remaining proof closure is split into three independent lane items over
the pinned `zigolean@0092d2110362f4f168e01266a33868613e96b864` implementation.
Each item owns only its wall-family modules and new proof modules; the
integration counts, `Zjson/Integration/`, `docs/CLOSURE.md`,
`docs/PROOF-DAG.md`, generated DAG assets, and `lean/ZjsonSpec.lean` are
updated together after lane manifests change so the aggregate counts stay
exact.

Every wall row is removed only with complete source semantics,
ownership/lifetime obligations, and a non-vacuity witness; otherwise the
exact wall row and its source anchor remain. Every theorem keeps the allowed
axiom set (`propext`, `Classical.choice`, `Quot.sound`) and carries its kernel
receipt and `#print axioms` evidence. The external boundary `X3`–`X5` remains
explicit and is not weakened by these lanes.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "Wall reductions require updating the central integration count assertions so each lane can run the whole-project kernel check before handoff; conductor resolves textual conflicts and re-gates.",
      "changes": [
        {
          "item": "P1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Zjson/ParserProof/FusedRefinement/SourceWalls",
            "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
            "Zjson/Theory/ZigSubset/SourceClosure/Walls",
            "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean"
          ],
          "to": [
            "Zjson/ParserProof/FusedRefinement/SourceWalls",
            "Zjson/ParserProof/FusedRefinement/SourceParser.lean",
            "Zjson/Theory/ZigSubset/SourceClosure/Walls",
            "Zjson/Theory/ZigSubset/SourceClosure/Walls.lean",
            "Zjson/Integration/Walls.lean",
            "Zjson/Integration/Checks.lean",
            "Zjson/Integration/FinalNorthStar.lean",
            "Zjson/Integration/ShippedMemorySafety.lean",
            "Zjson/Integration/ShippedRefinement.lean"
          ]
        },
        {
          "item": "M1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Zjson/MemoryBridge/BuilderSourceWalls",
            "Zjson/MemoryBridge/BuilderSourceWalls.lean",
            "Zjson/MemoryBridge/BuilderSourceContracts.lean",
            "Zjson/MemoryBridge/FusedExtSourceContracts.lean",
            "Zjson/MemoryBridge/TinyCoreClient.lean",
            "Zjson/MemoryBridge/TinyRunCore.lean",
            "Zjson/MemoryBridge/TinySlots.lean",
            "Zjson/MemoryBridge/TinyKeyCache.lean",
            "Zjson/MemoryBridge/TinySourcePilot.lean",
            "Zjson/MemoryBridge/TinyBuilderCore.lean"
          ],
          "to": [
            "Zjson/MemoryBridge/BuilderSourceWalls",
            "Zjson/MemoryBridge/BuilderSourceWalls.lean",
            "Zjson/MemoryBridge/BuilderSourceContracts.lean",
            "Zjson/MemoryBridge/FusedExtSourceContracts.lean",
            "Zjson/MemoryBridge/TinyCoreClient.lean",
            "Zjson/MemoryBridge/TinyRunCore.lean",
            "Zjson/MemoryBridge/TinySlots.lean",
            "Zjson/MemoryBridge/TinyKeyCache.lean",
            "Zjson/MemoryBridge/TinySourcePilot.lean",
            "Zjson/MemoryBridge/TinyBuilderCore.lean",
            "Zjson/Integration/Walls.lean",
            "Zjson/Integration/Checks.lean",
            "Zjson/Integration/FinalNorthStar.lean",
            "Zjson/Integration/ShippedMemorySafety.lean",
            "Zjson/Integration/ShippedRefinement.lean"
          ]
        },
        {
          "item": "E1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Zjson/Theory/ZigSubset/Encoder"
          ],
          "to": [
            "Zjson/Theory/ZigSubset/Encoder",
            "Zjson/Integration/Walls.lean",
            "Zjson/Integration/Checks.lean",
            "Zjson/Integration/FinalNorthStar.lean",
            "Zjson/Integration/ShippedMemorySafety.lean",
            "Zjson/Integration/ShippedRefinement.lean"
          ]
        }
      ]
    }
  ],
  "collector": "dag/zjson-active",
  "base": "2121b37b3ca4a4da04fd756fb027c62404b5aad1",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop --offline -c bash scripts/check-lean.sh",
  "interfaces": [],
  "settlements": [],
  "items": [
    {
      "id": "P1",
      "title": "Close parser and Z0 source walls",
      "outcome": "The eight parser source walls and seven Z0 feature/source walls are closed with kernel-checked, non-vacuous, axiom-clean proofs, or any unclosable row is reduced to an exact named wall with its source anchor and feature census, and the wall manifests and counts state the result.",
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
      "branch": "wi/p1-parser",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "wall manifest anchors, exact counts, and non-vacuity witnesses for every removed row"
      ],
      "commit": "proof: close parser and Z0 source walls"
    },
    {
      "id": "M1",
      "title": "Close the tiny builder/input wall",
      "outcome": "The remaining builder/input source wall `zigolean_tiny_materialize` is closed with complete source semantics, ownership and lifetime obligations, and a non-vacuity witness, or reduced to an exact named wall; the builder/input manifest and residual feature census state the result with kernel-checked, axiom-clean proofs.",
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
        "Zjson/MemoryBridge/TinyBuilderCore.lean",
        "Zjson/Integration/Walls.lean",
        "Zjson/Integration/Checks.lean",
        "Zjson/Integration/FinalNorthStar.lean",
        "Zjson/Integration/ShippedMemorySafety.lean",
        "Zjson/Integration/ShippedRefinement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "branch": "wi/m1-memory",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "builder/input wall manifest anchors, exact counts, and non-vacuity witnesses for every removed row"
      ],
      "commit": "proof: close tiny materialize builder wall"
    },
    {
      "id": "E1",
      "title": "Close encoder source and float realization walls",
      "outcome": "The remaining encoder source/CPython wall and four float-realization gaps are closed with kernel-checked, non-vacuous, axiom-clean proofs, or reduced to exact named residual walls; the encoder wall and float-gap manifests state the result.",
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
      "branch": "wi/e1-encoder",
      "evidence": [
        "focused module build and whole-project `nix develop --offline -c lake build`",
        "`scripts/check-lean.sh` on the item branch",
        "proof receipts and `#print axioms` showing only propext, Classical.choice, Quot.sound",
        "encoder wall and float-gap manifest anchors, exact counts, and non-vacuity witnesses for every removed row"
      ],
      "commit": "proof: close encoder float realization walls"
    }
  ]
}
```
