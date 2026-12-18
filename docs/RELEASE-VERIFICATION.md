# Release verification evidence

Observed on baseline `a070b93` (2026-12-18) on the remote worker
`zjson-w14-d1-01a23129` (`europe-west2-a`) under `nix develop --offline`.
These are gate observations, not a release claim: the proof walls remain
(parser 14, Z0 7, builder/input 1, encoder 1, raw/C3 0, float 4), the C6
performance gate is open (`docs/planning/north-star-performance-gate.md`), and
Z7 still depends on Z2-Z6.

## Gate results

| Gate | Command | Result |
|---|---|---|
| Release record | `bash Zjson/ReleaseFast/Release/checks/release-record.sh` | pass (`release-record: ok`) |
| Release record contract | `bash Zjson/ReleaseFast/Release/checks/release-record-contract.sh` | pass (`release-record-contract: ok`, 131 cases) |
| Lean check | `bash scripts/check-lean.sh` | pass (279 jobs, exit 0) |
| Wheel build | `bash scripts/build-wheel.sh` | pass; `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl`, SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| Wheel smoke | `bash scripts/check-wheel.sh` | pass (`zjson smoke: PASS`) |
| Public bridge claim | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim.sh` | fail: still names `Zigolean/ReleaseFast/Release/RELEASE.md` and requires absent `docs/planning/ROADMAP.md`, `docs/planning/zigolean-current-handoff.md`, `docs/planning/zigolean-json-proof-handoff-cd76e29.md` |
| Public bridge claim contract | `bash Zjson/ReleaseFast/Release/checks/public-bridge-claim-contract.sh` | fail: copies from the stale `Zigolean/` checker path and absent planning documents |
| Native memory evidence preflight | `bash Zjson/ReleaseFast/Release/checks/native-memory-evidence.sh --preflight-only` | fail (exit 2): missing `source-verification/pin.env` and the pinned differential tree it names |
| Runtime source pins | `sha256sum python/src/*.zig` | eight pinned files present and matching; `python/src/zigolean_walk_matched.zig` absent (matches only the pinned `ZIGOLEAN_ROOT`) |
| Synthetic benchmark audit | `benchmarks/bench.py --reps 3` with the built wheel and `orjson 3.13.0` | completed; 17/26 measured synthetic rows above parity, recorded exactly in `docs/planning/north-star-performance-gate.md` |

The release-record check reads the tracked release files under
`Zjson/ReleaseFast/`; its record still contains the historical
`Zigolean/ReleaseFast/...` path text that the check asserts as a literal.
The benchmark and differential check scripts under
`Zjson/ReleaseFast/Benchmark/checks/` and
`Zjson/ReleaseFast/Differential/checks/` remain tied to the removed
`Zigolean/`, `source-verification/` and `perf/` trees and were not run as
passing gates.

## Limits

- The Lean check and wheel build ran from an offline `nix develop` shell; the
  wheel was built from the repository's pinned `ZIGOLEAN_ROOT` input.
- The synthetic audit ran on an Intel Xeon CPU rather than the baseline's
  AMD EPYC 9B45, so its ratios are observations on that host, not a
  reproduction of the baseline table.
- The raw baseline benchmark JSON referenced by `docs/PERFORMANCE.md` is not
  tracked in this checkout.
- `Zjson/Integration/FinalNorthStar.lean` blocker rows still state that
  `docs/planning/north-star-performance-gate.md` is absent and that
  `release-record.sh` exits 1; those statements are now stale but the module is
  outside this change's scope.
