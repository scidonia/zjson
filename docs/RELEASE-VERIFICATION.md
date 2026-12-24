# Release verification evidence

Observed on baseline `602a698` (2026-12-18) on the remote worker
`zjson-w14-d1-01a23129` (`europe-west2-a`) under `nix develop --offline`.
The release/check script rows below were re-run on this tree; the Lean check,
wheel build, wheel smoke, runtime source pin and synthetic benchmark rows are
carried forward from the earlier `a070b93` observation recorded in this file
and were not re-run by the path-repair pass. These are gate observations, not a
release claim: the baseline proof walls were (parser 8, Z0 7, builder/input 1,
encoder 1, raw/C3 0, float 4); on the current tree every proof-wall manifest
is empty (parser 0, Z0 0, builder/input 0, encoder 0, raw/C3 0, float 0). The C6
performance gate is open (`docs/planning/north-star-performance-gate.md`), and
Z7 still depends on Z4-Z6.

## Gate results

| Gate | Command | Result |
|---|---|---|
| Release record | `bash Zjson/ReleaseFast/Release/checks/release-record.sh` | pass (`release-record: ok`) |
| Release record contract | `bash Zjson/ReleaseFast/Release/checks/release-record-contract.sh` | pass (`release-record-contract: ok`) |
| Public bridge claim | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim.sh` | pass (`public-bridge-claim: ok`; narrowed to the tracked release record, 35 required literals and 36 forbidden phrases) |
| Public bridge claim contract | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim-contract.sh` | pass (`public-bridge-claim-contract: 72/72 cases ok`) |
| Native memory evidence preflight | `bash Zjson/ReleaseFast/Release/checks/native-memory-evidence.sh --preflight-only` | blocked (exit 2): reports the missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Release/checks/native-memory-harness.c`, pinned 89250da kernel tree at `/tmp/llvm-json`, and historical `cases.tsv` corpus paths; no artifact invented |
| R7 walk benchmark check | `bash Zjson/ReleaseFast/Benchmark/checks/verify.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `perf/run.sh`, `perf/analyze.awk`, `perf/README.md`, `perf/expected/{manifest.tsv,refusals.tsv,summary.tsv}`, `docs/planning/zigolean-json-performance-decision.md`; tracked `expected/` retained |
| V2 end-to-end record check | `bash Zjson/ReleaseFast/Benchmark/checks/verify-e2e.sh` | blocked (exit 1): 3 historical source-identity failures (`e2e-launch.c` absent; recorded `verify-e2e.sh` hash is the historical zigolean checker; `source-verification/SHA256SUMS` absent); every repository-only derivation and module check passes and 25/25 mutations are refused as required; the no-op control fails only on the same 3 blockers and the frozen-path git check is skipped on the `.git`-less remote copy |
| V2 end-to-end record contract | `bash Zjson/ReleaseFast/Benchmark/contracts/e2e-record-check.sh` | blocked (exit 1): its mutated-summary refusal passes, but the verifier refuses the unmodified record solely on the same 3 historical source-identity failures |
| Differential check | `bash Zjson/ReleaseFast/Differential/checks/verify.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Differential/Driver.c`, pinned 89250da kernel tree, and historical `cases.tsv` corpus paths; recorded `expected/` retained |
| Public differential check | `bash Zjson/ReleaseFast/Differential/checks/verify-public.sh` | blocked (exit 2): reports missing `source-verification/pin.env`, `source-verification/SHA256SUMS`, `Zjson/ReleaseFast/Differential/controls/fake_producer.c`, and pinned 89250da kernel tree; recorded `expected-public/` retained |
| Zig entry check | `bash Zjson/ReleaseFast/Differential/checks/verify-zig-entry.sh` | blocked (exit 2): reports the absent historical `Zjson/ReleaseFast/Export/` tree (`tape_native.zig`, `tape_entry.zig`, `tape_flat.zig`, `tape_escape.zig`, `tape_s1.zig`, `tape_utf8.zig`, `tape_helpers.zig`, `tape_fallback.zig`), `source-verification/pin.env`, `source-verification/SHA256SUMS` and pinned 89250da kernel tree |
| Lean check (carried from `a070b93`) | `bash scripts/check-lean.sh` | pass (279 jobs, exit 0) |
| Wheel build (carried from `a070b93`) | `bash scripts/build-wheel.sh` | pass; `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl`, SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| Wheel smoke (carried from `a070b93`) | `bash scripts/check-wheel.sh` | pass (`zjson smoke: PASS`) |
| Runtime source pins (carried from `a070b93`) | `sha256sum python/src/*.zig` | eight pinned files present and matching; `python/src/zigolean_walk_matched.zig` absent (matches only the pinned `ZIGOLEAN_ROOT`) |
| Synthetic benchmark audit (carried from `a070b93`) | `benchmarks/bench.py --reps 3` with the built wheel and `orjson 3.13.0` | completed; 17/26 measured synthetic rows above parity, recorded exactly in `docs/planning/north-star-performance-gate.md` |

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

None of these artifacts was fabricated or synthesized:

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

- The remote worktree copy is synchronized without `.git` or `.lake`, so
  git-diff-only checks skip in the remote run and the pinned-tree checks are
  observations of that worker.
- The Lean check and wheel build ran from an offline `nix develop` shell; the
  wheel was built from the repository's pinned `ZIGOLEAN_ROOT` input.
- The synthetic audit ran on an Intel Xeon CPU rather than the baseline's
  AMD EPYC 9B45, so its ratios are observations on that host, not a
  reproduction of the baseline table.
- The raw baseline benchmark JSON referenced by `docs/PERFORMANCE.md` is not
  tracked in this checkout.
- `Zjson/Integration/FinalNorthStar.lean` still records that legacy release
  checks reference the removed trees; that module is outside this change's
  paths. The C6 gate remains open.
