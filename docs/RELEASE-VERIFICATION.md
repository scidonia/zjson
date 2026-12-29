# Release verification evidence

Observed on **2026-12-26** on the Z7 release-verification tree (branch
`wi/z7-release`, base `ac8e88b3438481a81d1797f8f4e735875a0e7e78`) on the remote
worker `zjson-01a28f52` (`europe-west4-a`, 8 vCPU, AMD EPYC 9B45, Linux 6.18.63
x86_64 NixOS, glibc 2.44, CPython 3.12.16, Zig 0.17.1, Nix 2.34.9). The tree
already carries the merged P25, Z4, Z5 and Z6 work: all source-wall manifests
are empty (parser 0, Z0 0, builder/input 0, encoder 0, raw/C3 0, float 0), Z4
shipped refinement/correctness and Z5 unconditional shipped memory safety are
landed, the C6 performance-preservation gate is **closed** (`846ac91`), the
conductor reconciled the Checks/FinalNorthStar/ShippedRefinement rows
(`8d64908`), and `scripts/check-lean.sh` builds the terminal `Performance` and
`Checks` modules (`e3d658d`). External publishing was prepared but **not
performed**: no PyPI upload, tag, push or publication step was run.

## Verification environment

| Field | Value |
|---|---|
| Worker | `zjson-01a28f52` (GCE, `europe-west4-a`) |
| CPU / OS | AMD EPYC 9B45, 8 vCPU; Linux 6.18.63 x86_64 NixOS, glibc 2.44 |
| Toolchain | CPython 3.12.16, Zig 0.17.1, Nix 2.34.9, Lean/Lake 4.35.0 |
| Implementation pin | `zigolean@0092d2110362f4f168e01266a33868613e96b864` |
| Pinned zigolean tree | `/tmp/zigolean-pin` (exported with `git archive`; worker GitHub fetch timed out — carried from Z6) |
| Remote lane | `/tmp/zjson-lanes/Z7` (synchronized tree without `.git`, with a local `.lake` build cache) |

## Gate results

| Gate | Command | Result |
|---|---|---|
| Release record | `bash Zjson/ReleaseFast/Release/checks/release-record.sh` | pass (`release-record: ok`) |
| Release record contract | `bash Zjson/ReleaseFast/Release/checks/release-record-contract.sh` | pass (`release-record-contract: ok`) |
| Public bridge claim | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim.sh` | pass (`public-bridge-claim: ok`; narrowed to the tracked release record, 35 required literals and 36 forbidden phrases) |
| Public bridge claim contract | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim-contract.sh` | pass (`public-bridge-claim-contract: 72/72 cases ok`) |
| Native memory evidence preflight | `bash Zjson/ReleaseFast/Release/checks/native-memory-evidence.sh --preflight-only` | blocked (exit 2): reports the missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Release/checks/native-memory-harness.c`, pinned 89250da kernel tree at `/tmp/llvm-json`, and historical `cases.tsv` corpus paths; no artifact invented |
| R7 walk benchmark check | `bash Zjson/ReleaseFast/Benchmark/checks/verify.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `perf/run.sh`, `perf/analyze.awk`, `perf/README.md`, `perf/expected/{manifest.tsv,refusals.tsv,summary.tsv}`, `docs/planning/zigolean-json-performance-decision.md`; tracked `expected/` retained |
| V2 end-to-end record check | `bash Zjson/ReleaseFast/Benchmark/checks/verify-e2e.sh` | blocked (exit 1): 3 historical source-identity failures (`e2e-launch.c` absent; recorded `verify-e2e.sh` hash differs; `source-verification/SHA256SUMS` absent); every repository-only derivation and module check passes and 25/25 mutations are refused as required; the no-op control fails only on the same 3 blockers and the frozen-path git check is skipped on the `.git`-less remote copy |
| V2 end-to-end record contract | `bash Zjson/ReleaseFast/Benchmark/contracts/e2e-record-check.sh` | blocked (exit 1): its mutated-summary refusal passes, but the verifier refuses the unmodified record solely on the same 3 historical source-identity failures |
| Differential check | `bash Zjson/ReleaseFast/Differential/checks/verify.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Differential/Driver.c`, pinned 89250da kernel tree, and historical `cases.tsv` corpus paths; recorded `expected/` retained |
| Public differential check | `bash Zjson/ReleaseFast/Differential/checks/verify-public.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Differential/controls/fake_producer.c`, and pinned 89250da kernel tree; recorded `expected-public/` retained |
| Zig entry check | `bash Zjson/ReleaseFast/Differential/checks/verify-zig-entry.sh` | blocked (exit 2): reports the absent historical `Zjson/ReleaseFast/Export/` tree (`tape_native.zig`, `tape_entry.zig`, `tape_flat.zig`, `tape_escape.zig`, `tape_s1.zig`, `tape_utf8.zig`, `tape_helpers.zig`, `tape_fallback.zig`), `source-verification/pin.env`, `source-verification/SHA256SUMS` and pinned 89250da kernel tree |
| Lean check | `PATH=/tmp/bin:$PATH bash scripts/check-lean.sh` | pass (407 jobs, exit 0); builds `JsonCodec.Laws`, `Python.DumpsLaws`, `ModelEndToEnd`, `EndToEnd`, `Walls`, `ShippedFaultFreedom`, `ShippedMemorySafety`, `FinalNorthStar`, `Performance`, `Checks` and runs `lean/ZjsonSpec.lean` |
| Whole-project Lean build | `PATH=/tmp/bin:$PATH lake build` | pass (789 jobs, exit 0) |
| Wheel build (Nix flake) | `nix build --override-input zigolean path:/tmp/zigolean-pin --no-link --print-out-paths .#wheel -L` | pass; `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl`, SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| Wheel build (repository script) | `ZIGOLEAN_ROOT=/tmp/zigolean-pin PYTHON=<nix cp312> ZIGOLEAN_ZIG=<zig-0.17.1> bash scripts/build-wheel.sh` | pass; same wheel name and byte-identical SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| Wheel smoke | `PYTHON=/tmp/z6-bench-venv/bin/python bash scripts/check-wheel.sh <wheel>` | pass (`zjson smoke: PASS`) |
| Runtime source pins | `sha256sum python/src/*.zig` and `sha256sum /tmp/zigolean-pin/python/src/zigolean_walk_matched.zig` | eight pinned files present and matching the `runtimeSourcePins` digests; `python/src/zigolean_walk_matched.zig` absent from the zjson tree and matching only the pinned `ZIGOLEAN_ROOT` (digest `3d2f542f733e26c8afe6650a9df4cbbc556ebe172f9763b9b4d019c1cc038250`) |
| Lean axiom / forbidden-construct audit | `#print axioms` in the check-lean log and whole build; source scan of `Zjson/` and `lean/` | pass: reported axioms are only `propext`, `Classical.choice`, `Quot.sound` (some `open Classical` modules print `Classical.choice` as `choice`; `#print axioms Classical.choice` confirms it is the allowed axiom); no `sorryAx`, `native_decide`/`Lean.ofReduceBool`, tactic `admit`, or custom `axiom` declarations |
| C6 benchmark evidence consistency | `benchmarks/results/zjson-perf-2026-12-26*.json` checked against `Zjson/Integration/Performance.lean` dispositions and `docs/PERFORMANCE.md` | pass: 29 recorded rows (19 freshly at/below parity, 7 resolved baseline-identical residuals, 3 resolved baseline-at-parity unmeasured real rows); all 26 synthetic rows present in all 3 runs; fresh wheel SHA matches baseline; no re-benchmarking performed in Z7 |

Raw result files (fresh Z6 2026-12-26 runs, tracked):

| File | SHA-256 |
|---|---|
| `benchmarks/results/zjson-perf-2026-12-26.json` | `f9449084edf904305c2a4ebb4d217128dea00aa8deba80d8b2b02b96010287b2` |
| `benchmarks/results/zjson-perf-2026-12-26-run2.json` | `e60f6fa66c8a7ae1aac4de9849027a765930412f3fb1c8443ad9f5ea87a22b6d` |
| `benchmarks/results/zjson-perf-2026-12-26-run3.json` | `9c2f9ef7fc5bf5e70771b08105ef9428bd5e165d41f0f20c3a3c9e7e500fab8b` |

The three runs record `reps=7`, wheel SHA-256
`c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`, zjson source
commit `473e82a5c3dc00bb0ced0e12ffba6ea54bcb7b72`, AMD EPYC 9B45, CPython 3.12.16
and orjson 3.13.0. The 2026-12-16 baseline raw JSON remains untracked; its
summary tables are in `docs/PERFORMANCE.md`.

## Release documentation consistency

- `docs/CLOSURE.md` records every proof/verification item through Z7 as landed
  and leaves only the explicit X3-X5 external assumptions (plus the historical
  release-artifact blockers below). The closure DAG asset
  `assets/zjson-proof-dag-dark.{dot,mmd,svg,png}` reflects the same final state.
- `README.md` references only tracked benchmark evidence, states the closed C6
  gate and current Lean check scope, and documents that external publication
  requires explicit authorization.
- `Zjson/Integration/Performance.lean` records `performanceGateStatus := .closed`,
  the nine runtime source pins, the fresh and baseline wheel digests and the
  29-row dispositions; `docs/PERFORMANCE.md` and
  `docs/planning/north-star-performance-gate.md` carry the same numbers.
- `lean/ZjsonSpec.lean` checks the codec, encoder, model/shipped correctness,
  memory-safety bridge, unconditional shipped memory-safety and terminal
  assembly theorems, with the allowed axiom census.
- Cross-scope module header prose in `Zjson/Integration/Checks.lean`,
  `EndToEnd.lean`, `Walls.lean` and the `release-z7-closure` row in
  `FinalNorthStar.lean` were reconciled by the conductor at `55b38ed` after
  Z7 merged to record the closed Z6/Z7 status.

## Check-script repairs

- `Zjson/ReleaseFast/Release/checks/public-bridge-claim.sh` and
  `public-bridge-claim-contract.sh` now target
  `Zjson/ReleaseFast/Release/RELEASE.md` and the `Zjson/` checker path. The
  historical planning/handoff documents
  (`docs/planning/ROADMAP.md`, `docs/planning/zigolean-current-handoff.md`,
  `docs/planning/zigolean-json-proof-handoff-cd76e29.md`) were not carried into
  this repository; the checker is narrowed to the tracked release record and
  does not invent those documents. The handoff self-section literals
  (`## North Star`, `**Soundness.**`, `**Bounded completeness.**`,
  `**Policy/string refinement.**`, `**Trust rows.**`) are therefore not
  verified here.
- `Zjson/ReleaseFast/Release/checks/native-memory-evidence.sh` points its
  tracked corpus/metadata reads at `Zjson/ReleaseFast/Differential/` and
  reports all absent historical prerequisites together before creating work
  directories or sourcing the missing pin file.
- `Zjson/ReleaseFast/Benchmark/checks/verify-e2e.sh` reads
  `Zjson/ReleaseFast/Public/Bench.lean`, maps the recorded
  `Zigolean/ReleaseFast/...` source rows to `Zjson/ReleaseFast/...` and
  verifies the four producer files whose bytes survive, and reports the
  unverifiable historical rows and absent manifest as explicit blockers. Its
  git-freeze list names the surviving `Zjson/` paths instead of the removed
  `perf/`, `source-verification/` and `docs/planning/ROADMAP.md` paths.
- `Zjson/ReleaseFast/Benchmark/checks/verify.sh`,
  `Zjson/ReleaseFast/Differential/checks/verify.sh`,
  `verify-public.sh` and `verify-zig-entry.sh` update their script-relative
  differential paths to `Zjson/ReleaseFast/Differential/` and report the
  exact missing historical prerequisites with exit 2 rather than failing on a
  stale path or fabricating substitutes.

The release record still contains the historical
`Zigolean/ReleaseFast/...` path text that `release-record.sh` asserts as a
literal; it was not rewritten by this pass.

## Remaining blockers (historical artifacts absent from this checkout)

None of these artifacts was fabricated or synthesized; each checker above was
re-run on 2026-12-26 and reports the same exact absent prerequisites:

- `source-verification/pin.env` and `source-verification/SHA256SUMS` (the
  89250da pin environment and kernel source manifest).
- The pinned 89250da kernel tree was not present on the remote worker at the
  configured defaults (`/tmp/llvm-json`, `/tmp/pinned-kernel`). The nix-shell
  `ZIGOLEAN_LEANLLVM_SRC` points at the `dcfcb07` tree, whose `kernel/json`
  hashes differ and which has no `kernel/json/zig/walk_matched.zig`, so it is
  not the recorded R1/R6 tree.
- `Zjson/ReleaseFast/Release/checks/native-memory-harness.c`.
- The removed `perf/` tree: `perf/run.sh`, `perf/analyze.awk`,
  `perf/README.md`, `perf/expected/manifest.tsv`,
  `perf/expected/refusals.tsv`, `perf/expected/summary.tsv`, and
  `docs/planning/zigolean-json-performance-decision.md`.
- `Zjson/ReleaseFast/Differential/Driver.c` and
  `Zjson/ReleaseFast/Differential/controls/fake_producer.c`.
- `Zjson/ReleaseFast/Benchmark/e2e-launch.c` and
  `Zjson/ReleaseFast/Export/*.zig` (the Zig-defined entry tree).
- The tracked differential corpus table retains its historical bytes:
  `Zjson/ReleaseFast/Differential/cases.tsv` names
  `Zigolean/ReleaseFast/Differential/corpus/...` paths and its hash is pinned
  by `expected/metadata.txt`; rewriting those paths would fabricate the
  recorded differential identity.
- `Zjson/ReleaseFast/Benchmark/expected-v2/sources.sha256` pins the historical
  zigolean `verify-e2e.sh` hash and the absent `e2e-launch.c`; the
  path-repaired zjson checker necessarily differs.
- The historical planning/handoff documents named in the public-bridge-claim
  section above.

The runner/build scripts and behavior contracts under
`Zjson/ReleaseFast/Benchmark/` and `Zjson/ReleaseFast/Differential/` still
carry historical `Zigolean/` path constants; they are not exercised while the
prerequisites above are absent.

## Limits

- The remote lane copy is synchronized without `.git` (it carries a separate
  local `.lake` build cache), so git-diff-only checks skip in the remote run
  and the pinned-tree checks are observations of that worker.
- The worker could not fetch the GitHub flake input (download timed out), so the
  pinned `0092d21` zigolean tree was exported locally with `git archive` to
  `/tmp/zigolean-pin` and passed through `--override-input`; the built wheel
  SHA-256 still matches the recorded baseline wheel byte-for-byte.
- The synthetic C6 benchmark runs were not re-executed in Z7; the three tracked
  2026-12-26 runs from Z6 were verified for internal consistency against
  `Zjson/Integration/Performance.lean`, `docs/PERFORMANCE.md` and
  `docs/planning/north-star-performance-gate.md`. The raw 2026-12-16 baseline
  JSON referenced by `docs/PERFORMANCE.md` is not tracked in this checkout.
- Ratios are single-host observations (both AMD EPYC 9B45) and are not a
  universal latency guarantee.
- `Zjson/Integration/FinalNorthStar.lean` records the reconciled
  `release-z7-closure` row and current module comments after conductor commit
  `55b38ed`. The kernel-checked status is current:
  `witness_performance_gate_closed` and the closed `performance-c6-gate` row.
- No external publication (PyPI/Twine upload, tag, push) was performed by Z7.

## First PyPI release (2026-12-29)

PyPI already had an unrelated project named `zjson` (version 1.3.0), so the
distribution was renamed to `scidonia-zjson` while the import package remains
`zjson`. The wheel metadata now includes the README long description, the
Apache-2.0 license expression and embedded `LICENSE`, project URLs, author, and
classifiers. The renamed wheel was built deterministically from source commit
`820eb4e`; rebuilding from the release tree yields the same bytes.

| Field | Value |
|---|---|
| Distribution | `scidonia-zjson` (import package `zjson`) |
| Version | `0.1.0` |
| Wheel | `scidonia_zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` |
| Wheel SHA-256 | `ee456c251ca397f373906ee34679b3eb3e5d60563503bf4eb01565d1bdf1e069` |
| PyPI release | `https://pypi.org/project/scidonia-zjson/0.1.0/` |
| Compiled extension | SHA-256 `a88fcadfa1b20e46920e616225d51c491d72c3ee37097f626729b2089343f069`, byte-identical to the verified pre-rename wheel |
| Wheel smoke | pass (`zjson smoke: PASS`) |
| Metadata validation | `twine check`: `PASSED` |
| PyPI install smoke | pass from a fresh CPython 3.12 virtualenv installed from `https://pypi.org/simple`; `pip show` reports version `0.1.0`, `License-Expression: Apache-2.0`, and `zjson/__init__.py` import |
| PyPI file digest | `ee456c251ca397f373906ee34679b3eb3e5d60563503bf4eb01565d1bdf1e069` (matches the built wheel) |

Only the binary wheel was uploaded; no source distribution is published because
the artifact is an ABI-specific manylinux wheel built from the pinned zigolean
source. Git release tag: `v0.1.0` on the merged `main` branch.
