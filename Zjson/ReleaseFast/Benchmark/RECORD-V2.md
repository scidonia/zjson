# ReleaseFast end-to-end measurement record (V2)

## Status

Recorded run, captured UTC 2026-12-06T11:58:02Z–12:15:39Z on the
conductor-created replacement worker `v2-public-entry-benchmark-rebuild-01a23129`
(zone `asia-south1-a`). The measured executable is the **rebuilt release
candidate** sha256
`69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2`, not the
original V1 executable. The original V1 executable was not measured. Every
number below comes from this run's `expected-v2/summary.tsv`,
`expected-v2/timings-process.tsv`, `expected-v2/timings-inproc-zig.tsv`,
`expected-v2/equality.tsv` and `expected-v2/metadata.txt`; none is estimated or
carried over from another run or from an aborted capture.

## Measured identity and reconstitution provenance

| role | executable sha256 | Zig archive sha256 | baseline archive sha256 |
|---|---|---|---|
| V1, recorded but **not measured** | `7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b` | `16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3` | `7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09` |
| exact-rebuild attempt at the original source path | `c6581a597ad94111562622e80666bb2611d533e78bafd88885f13bde1b9bfd16` | `16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3` | `7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09` |
| **measured rebuilt release candidate** | `69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2` | `7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9` | `7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09` |

The original ephemeral worker that held the V1 tree was reclaimed by its
maximum-run-duration (`compute.instances.deferredDelete` at
2026-12-06T10:47Z). A clean `87e66e1` checkout was built once with the tracked
`Zigolean/ReleaseFast/Differential/public-build.sh`, the pinned toolchain and
the pinned `89250da` source path. That build reproduced the V1 Zig archive
`16ac36be…`, the V1 baseline archive `7f4fb026…` and `walk_fast.o`
`3c946545…` exactly, but its executable was `c6581a59…`, not `7c1ac599…`. The
remaining difference is therefore in the Lean-linked object set, outside this
item's owned changes. The preserved rebuilt candidate `69712c88…` was then
used under the conductor-authorized substitution: it is labelled a rebuilt
release candidate throughout and is never called V1, and no byte-identity to
V1 is claimed.

### Reconstitution attempts and the measured artifact

Both the exact-rebuild attempt and the measured build ran on the still-live
replacement worker `v2-public-entry-benchmark-rebuild-01a23129`
(`asia-south1-a`). A fixed stale worker name was not usable: the original
`public-entry-dag-e2-e3-proof-builds-01a23129` was reclaimed at 10:47Z.

| attempt | command (cwd `$V1_ROOT`) | result |
|---|---|---|
| exact V1 rebuild at the original source path | `LEAN_LLVM_SRC=$V1_SOURCE_ROOT bash Zigolean/ReleaseFast/Differential/public-build.sh` | Zig archive `16ac36be…`, baseline `7f4fb026…`, `walk_fast.o` `3c946545…` exact; executable `c6581a59…` ≠ `7c1ac599…`; discarded, not measured |
| measured candidate | the same build with the pinned `89250da` tree at the recorded `-I` path, `LEAN_LLVM_SRC=$PINNED_KERNEL` | Zig archive `7aa3cfa7…`, `walk_fast.o` `4369c753…`, executable `69712c88…`; preserved and measured |
| direct Zig probe | `zig build-obj` on the pinned walk source | `88c15c50…`; diagnostic only, never a candidate |

The measured binary came from the second attempt, not from the failed exact
rebuild and not from the direct Zig probe. The failure of the first attempt is
in the Lean-linked object set, outside this item's owned changes; the
`walk_fast.o` difference is path-dependent and recorded above. The capture
wrapper now requires `V2_WORKER` explicitly instead of carrying a stale
default; the recorded run passed
`V2_WORKER=v2-public-entry-benchmark-rebuild-01a23129`.

The differing object is `walk_fast.o`: V1 records `3c946545…`, the measured
candidate's archives carry `4369c753…`. The object is path-dependent, not
nondeterministic: three consecutive builds at the original relative output
path and original source path reproduced `3c946545…`. The other five recorded
objects are identical in both reconstructions:
`tape_native.o 854dbbf3…`, `tape_abi.o c50494e2…`,
`tape_abi_zig.o 835de388…`, `tape_flat_zig.o f29dea1e…`,
`c_helpers.o 0fa48adf…`.

### Pre-timing differential (tracked)

Before any timing, the measured candidate passed the full V1 public-entry
differential through the same file: **45 rows agree, 0 divergences**,
`public.obs` byte-identical to the tracked V1 record
(sha256 `1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c`),
producer control pass, `--control-none` pass, and all ten mutating controls
refused for their named field. The recovered artifact is tracked at
`expected-v2/differential/`:

- `public.obs` — the 45 case observations, `class=agree` and
  `first_diff=none` on every row; `manifest.sha256` verifies it.
- `compare.txt` — `45 rows agree, 0 divergences`.
- `controls-run.txt` — `control-none: ok` and ten `exit 1 field=<intended>`
  lines, one for each mutating control.
- `metadata.txt` — `exe.entry.sha256 69712c88…`, Zig archive
  `7aa3cfa7…`, baseline `7f4fb026…`, `walk_fast.o 4369c753…`, and the pinned
  `89250da` source manifest `2ce7108d…`.
- `run.txt` — the invocation, corpus manifest `890bda80…`, refusal table
  `1ebe601d…`, 45 rows, 0 divergences, and the ordering.
- `coverage.txt`, `controls.txt`, `observations.sha256`, and the artifact-wide
  `manifest.sha256`.

The differential ran at 11:03Z; the pre-run stamp is 11:58:03Z, so it precedes
every timed launch. It was not inside the `-06n` capture bundle; it survived on
the same worker in the differential output directory and was copied back
verbatim. The verifier checks the candidate hash, observation hash, row count,
divergence summary, each intended control field, the corpus identity, and the
ordering against `pre-run.txt`. The previous timing numbers are unchanged.
`differential/metadata.txt` is verbatim build metadata and therefore carries
the pinned source root, as the tracked V1
`Differential/expected-public/metadata.txt` does; the wrapper and this record
use the template variables instead.

The V1 contract scripts
(`contracts/public-executable.sh`, `public-differential.sh`,
`public-fallback.sh`, `public-delivery.sh`) all exit 0 in the V2 worktree; the
executable-identity branch is skipped there because build outputs are absent,
and the rebuilt hashes are recorded here instead.

The V1 link response file is `db09b1df…` (39 lines, one archive token); the C
route substitutes exactly that token with `libnative_tape_baseline.a`. The
in-process driver source is `kernel/json/bench/baseline.c`
(`5b19d65c…`), compiled once against the measured Zig archive; its binary hash
is recorded in `expected-v2/metadata.txt`. The measured host is
`Linux 6.18.64 x86_64`, AMD EPYC 9B45, 16 processors, host digest
`08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302` (reproduced
from the recorded fields). The corpus is the `89250da` pinned-kernel tree's
`probes/bench/flat/corpus` materialization: manifest `890bda80…` (10 valid
documents) and refusal table `1ebe601d…` (18 documents). The worker checkout at
`dcfcb07` is not the corpus source: its refusal table is `b8861c3e…` and lacks
the `utf8-ee-*` rows, so it fails the byte-identity check.

## Protocol

Process level: one process per document per arm, launched by
`e2e-launch.c` (fork/exec, child stdout to `/dev/null`, `CLOCK_MONOTONIC`
around `wait4`, nonzero child exit is a fault). Both arms are pinned with
`taskset -c 0`; one warm-up launch per arm per document, then five rounds of
twenty-one repetitions with the arm order rotated within each repetition. The
timed region is process construction, Lean runtime start, the reference parse,
the native producer call and writing the observation row. A two-second settle
outside the timed region precedes each round.

Equality gate: before timing, both executables run once per document with
stdout captured. For all 28 documents the two rows are byte-identical,
`class=agree`, `first_diff=none`, and the declared outcome and the reference
and native status, error and count agree. The 18 refusal documents are
equality-only: they are never timed, ratioed or aggregated.

In-process level: the pinned `baseline.c` driver is compiled once against the
measured Zig archive and run once per document under `taskset -c 0`, with four
arms (`walk-committed`, `walk-flat`, `native-entry`, `walk-zig`) interleaved in
rotated order, five rounds of twenty-one repetitions. The driver gates
`walk-zig` on exact equality with `walk-flat` before timing. The walk gate is
the `walk-zig` ÷ `walk-flat` pair; the reported supplement is
`native-entry` ÷ `walk-committed` from the same binary. The process and
in-process results are separate MODE blocks and are never combined.

Host quiescence (pre-scoring amendment, recorded in `metadata.txt`): the pre-run
gate requires `load1 <= 1.00` and no build process; per round it requires
`steal_ticks = 0` and at most two runnable tasks from a single consolidated
`/proc/loadavg` + `/proc/stat` probe, with `load1` recorded but not gated. One
1 MB public-runner launch takes about 2.33 s, so the one-minute load average
sits near 1.0 from the measurement itself; `steal` and the runnable-task count
are the direct interference signals. The ROUND rows carry `running=<n>`.

Aborted captures, none of whose timings are used: `v2-capture-2026-12-06`
(wrapper mode parse), `…-06b` (substitution diff check), `…-06c` (object
suffix), `…-06d` (case-table path), `…-06e`/`…-06f` (steal counter misread),
`…-06h` (per-round load gate, pre-amendment), `…-06i` (gate-line alignment),
`…-06j` (harness-helper running count, pre-consolidated probe), `…-06k`
(analyzer running-field index), `…-06m` (in-process `loadavg` parser). `-06m`
has a complete process-level phase; its rows are derivable but the record is
one coherent capture, so they are not published here.

Identity binding: the candidate was built once, hashed before the differential,
used unchanged for the differential and for timing, and re-hashed after the
timed runs. The tracked differential ran at 11:03Z, the pre-run stamp is
11:58:03Z, and `expected-v2/differential/run.txt` records that ordering; the
verifier compares it with `expected-v2/pre-run.txt`. `expected-v2/post-run.txt`
records the pre- and post-timing hashes for the executable, the C route and the
in-process binary, and they are identical. The captured `pre-run.txt` carries
the ordering and gates/cases hashes; the executable/archive hashes, the
differential summary and the identity binding are carried by `metadata.txt`,
`post-run.txt` and `differential/`. No timing was taken from a changed file.

## Equality

`expected-v2/equality.tsv` carries 28 rows. All 28 are byte-identical between
the two executables with `identical=1`, `class=agree`, `first_diff=none`; each
row's declared outcome matches its section (valid `ok`; refusal `ok` for the two
accept rows, `invalid` for the refuse/record rows); reference and native status,
error and count agree. `summary.tsv` reports `EQUALITY process docs=28
identical=28`.

## Results — process mode (end-to-end gate)

Each row is the measured release executable over the C route, in parts per
million; the ratio is the same value as a decimal. Rows are ordered by ppm
descending, then document name ascending.

| document | ppm | ratio | within 1.10 |
|---|---:|---:|---:|
| api-64k.json | 1006644 | 1.006644 | 1 |
| log-64k.json | 1005204 | 1.005204 | 1 |
| escaped-1m.json | 1004678 | 1.004678 | 1 |
| nested-1m.json | 1004428 | 1.004428 | 1 |
| dense-1m.json | 1003585 | 1.003585 | 1 |
| numeric-1m.json | 1002562 | 1.002562 | 1 |
| geo-64k.json | 999771 | 0.999771 | 1 |
| unicode-32k.json | 999224 | 0.999224 | 1 |
| config-16k.json | 998394 | 0.998394 | 1 |
| escaped-32k.json | 994365 | 0.994365 | 1 |

Aggregate: median `1003073` ppm (`1.003073`), worst `api-64k.json` at
`1006644`, minimum `994365`, range `12279`, every row within 1.10
(`within10_all=1`, `within10_median=1`, exceptions `none`); the end-to-end
gate is **pass**. Dispersion: maximum relative MAD `10969` ppm; 5 rounds × 21
repetitions. The process-level time is dominated by process construction, the
Lean runtime start and the 1.4 MB observation-row write; the gate therefore
does not resolve producer-level differences.

## Results — in-process walk (walk gate)

Each row is `walk-zig` over `walk-flat` in parts per million, from the pinned
driver's own PAIR row.

| document | ppm | ratio | within 1.10 |
|---|---:|---:|---:|
| dense-1m.json | 1089313 | 1.089313 | 1 |
| config-16k.json | 990642 | 0.990642 | 1 |
| escaped-32k.json | 987360 | 0.987360 | 1 |
| escaped-1m.json | 968694 | 0.968694 | 1 |
| log-64k.json | 965556 | 0.965556 | 1 |
| unicode-32k.json | 931422 | 0.931422 | 1 |
| nested-1m.json | 875490 | 0.875490 | 1 |
| api-64k.json | 870336 | 0.870336 | 1 |
| numeric-1m.json | 785301 | 0.785301 | 1 |
| geo-64k.json | 731958 | 0.731958 | 1 |

Aggregate: median `948489` ppm (`0.948489`), worst `dense-1m.json` at
`1089313`, minimum `731958`, range `357355`; `within10_median=1`, so the walk
gate is **pass**. Every document is also within 1.10
(`within10_all=1`, exceptions `none`), but the R7 rule requires only the
median, with named exceptions permitted. Dispersion: maximum relative MAD
`13817` ppm; 5 rounds × 21 repetitions.

## Results — reported in-process supplement

`native-entry` over `walk-committed` in the same Zig-linked binary, same
formula; reported, not gated.

| document | ppm | ratio |
|---|---:|---:|
| geo-64k.json | 526035 | 0.526035 |
| escaped-1m.json | 501845 | 0.501845 |
| numeric-1m.json | 481391 | 0.481391 |
| escaped-32k.json | 391548 | 0.391548 |
| dense-1m.json | 373955 | 0.373955 |
| nested-1m.json | 368193 | 0.368193 |
| unicode-32k.json | 327557 | 0.327557 |
| config-16k.json | 303465 | 0.303465 |
| log-64k.json | 300501 | 0.300501 |
| api-64k.json | 286176 | 0.286176 |

Supplement aggregate: median `371074` ppm (`0.371074`), worst
`geo-64k.json` at `526035`, minimum `286176`. This is the producer-sensitive
supplement; it is not an end-to-end gate and is never mixed with the process
block.

## Gates

`e2e-gates.txt` was authored before the first timed launch and is stamped in
`pre-run.txt` and `metadata.txt`. It declares:

- the end-to-end gate at `threshold_ppm=1100000`, numerator the release
  executable, denominator the C-route executable, applied per document **and**
  to the corpus median;
- the walk gate at `threshold_ppm=1100000`, numerator `walk-zig`, denominator
  `walk-flat`, applied to the corpus median with named permitted exceptions
  (the existing R7 rule);
- the equality gate over all 28 documents;
- the aggregation rule, the process and in-process protocols, the identity
  binding (`build=differential=pre-timing=post-timing`), the pre-run and
  per-round quiescence rules, and the 10+18 corpus.

Results derived from the recorded rows: end-to-end **pass** (median
`1.003073`, every row within 1.10); walk **pass** (median `0.948489`, every row
within 1.10, no exceptions). A failing gate would have been recorded as `fail`,
not hidden or retro-edited.

## Non-claims

- no fresh simdjson or yyjson comparison is made or claimed
- the historical C figures keep their original build label and are not reproduced
- no comparison with another host, session, or a third executable build is claimed
- no Lean-model execution, allocation or deployment result is claimed
- the process-level gate does not resolve producer-level differences; the in-process arms are reported separately
- this record is an end-to-end measurement of the named release executable against the named C route, not a theorem and not a publicTarget result

The V1 executable was not measured. The measured identity is the rebuilt
release candidate; the V1 identity is recorded only as provenance.

## Reproduction

The supported check route is the repository-only verifier:

```
bash Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh
bash Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh --controls
```

It needs no network, Lean or Zig; it checks the frozen identity and
declarations, the tracked pre-timing differential artifact, the equality rows,
both timing row sets, re-derives `summary.tsv` with `e2e-analyze.awk`, compares
the two ppm lists in `Public/Bench.lean` with that summary, and refuses each
named mutation. It cannot recompute the observation-row hashes, the nanosecond
values, the built object hashes, the C-route executable, or the `#print axioms`
output from prose; the untracked capture bundle and the worker build log are
the evidence for those layers.

The capture wrapper is the exact recorded procedure, not a general route. It
requires the V1 tree at `$V1_ROOT`, the corpus at `$CORPUS`, the driver source
at `$BASELINE_C`, the pinned kernel tree at `$PINNED_KERNEL`, an explicit
`V2_WORKER`, the pinned toolchain on `PATH`, and an absolute `--out` directory
outside the repository. `V2_WORKER` has no default; the recorded run passed
`v2-public-entry-benchmark-rebuild-01a23129`. The command recorded in
`metadata.txt` is templated with those variables; the raw capture bundle lives
at `$V2_OUT` (untracked) and its listing is `expected-v2/raw-bundle.sha256`.
The candidate record files were copied from `$V2_OUT/expected-v2` into the
tracked `expected-v2/`; the pre-timing differential was copied verbatim from
the worker's differential output directory into
`expected-v2/differential/`.

## Limits

The process-level ratio is overhead-dominated and cannot resolve sub-percent
producer differences; the in-process supplement is the sensitive evidence and
is reported separately. The in-process `native-entry` ÷ `walk-committed` pair
is not independently full-tape-checked inside the driver; the process-level
equality rows for the same archives and limits are the output-identity
evidence, and the driver's own `walk-zig`/`walk-flat` gate is checked. The
measured binary is a rebuilt candidate, not V1. Unmeasured: ReleaseSafe end to
end; any other host, build session or executable hash; simdjson/yyjson
matched-output; refusal timings; Lean-model execution; allocation as a gate;
deployment/default route; cross-host absolute-time comparison; statistical
confidence intervals beyond medians and MAD.

## Known stale claims outside this lane's owned paths

These are preserved unchanged and are stale for their owning items; none is
edited here.

| surface | statement today | disposition |
|---|---|---|
| `Zigolean/ReleaseFast/Public/Delivery.lean:304` | `noEndToEndBenchmark`: "no end-to-end benchmark of the public Lean call is measured" | stale for the E3 surface owner (`docs/planning/ROADMAP.md:1516`); not edited |
| `Zigolean/ReleaseFast/Differential/contracts/public-delivery.sh:69,122` | asserts the Delivery non-claim string and its prose | unchanged; stays true of the unedited module; its owner must revise it when Delivery is retired |
| `Zigolean/ReleaseFast/Release/Claim.lean:8` and `Release/RELEASE.md:71` | the release claim makes no benchmark-entry assertion | unchanged; still true of that claim |
| `Zigolean/ReleaseFast/Release/RELEASE.md:264,322,337` | says the end-to-end benchmark is not done and R7 is lane-scoped | stale after V2; owned by V3 |
| `docs/planning/ROADMAP.md:40,55` | summary says the end-to-end benchmark is not done | stale after V2; V3 owns `docs/planning/ROADMAP.md` |
| `docs/planning/zigolean-current-handoff.md:57-58,144-145,168,187` | says no end-to-end benchmark exists | stale after V2; V3 owns `docs/` |
| `docs/planning/zigolean-json-performance-decision.md:58` | historical decision: no timing claim beyond the producer-only walk | historical at its date; not rewritten |

## Verification

- `bash Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh` — identity,
  tracked pre-timing differential, equality, both row sets, re-derived summary,
  both gate results, module lists, axioms census, historical labels and frozen
  paths; exit 0.
- `bash Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh --controls` — all
  25 named mutations refused on their intended field, including `busy-round`
  (running=3), `quiet-pre` (load1=9.9), the five identity/differential
  mutations, and `no-op` accepted; exit 0.
- `bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh` — the frozen R7 walk
  record still verifies.
- The V1 public-entry differential and its controls were recovered from the
  measured candidate's pre-timing run and tracked (45/0, byte-identical stream,
  10/10 controls on the intended field, ordered before the pre-run stamp).
- The four V1 public contract scripts exit 0 in the V2 worktree.
