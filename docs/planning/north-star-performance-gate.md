# North-star performance gate (C6)

The C6 performance-preservation gate is **closed** at base
`473e82a5c3dc00bb0ced0e12ffba6ea54bcb7b72`. The gate's stated closure rule is
that every recorded C6 benchmark row is either freshly measured at or below
parity (`zjson time / orjson time ≤ 1.0`) on the pinned shipped source, or
explicitly resolved with recorded evidence. On 2026-12-26 the wheel built from
the pinned source at this base (`sha256
c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`) was freshly
measured against orjson 3.13.0 on AMD EPYC 9B45 with CPython 3.12.16:

* 19 of the 26 freshly measured synthetic rows are at or below parity in all
  three 7-repetition runs;
* the 7 synthetic rows above parity in all three runs were also above parity
  in the recorded 2026-12-16 baseline and are explicitly resolved as
  baseline-identical preserved residuals (the fresh wheel is byte-identical to
  the baseline wheel, and no runtime source pin changed);
* the 3 real-document `loads` rows were not freshly measured because their
  external corpus was not present on the worker; each had an at-or-below-parity
  baseline ratio and is explicitly resolved by that recorded baseline and the
  byte-identical shipped wheel.

No runtime source was edited inside Z6 and the nine runtime source pins are
unchanged. No universal orjson parity claim is made; the exact per-row
dispositions are recorded in `Zjson/Integration/Performance.lean`
(`c6RecordedRows`), below, and in the tracked result files under
`benchmarks/results/`.

`Zjson/Integration/Performance.lean` records `performanceGateStatus := .closed`
and pins nine runtime source digests (`runtimeSourcePins`), six of which are
the C6c-measured digests (`c6cMeasuredRuntimeDigests`). It also records the 29
recorded rows with baseline and fresh ratios, their dispositions, the baseline
and fresh wheel hashes, and kernel-checked count/disposition theorems. A ratio
is `zjson time / orjson time`, so a value above 1.0 means `zjson` is slower.

## Recorded baseline (2026-12-16)

Source: [`docs/PERFORMANCE.md`](../PERFORMANCE.md). Measured remotely on worker
`zjson-performance-01a23129` (GCE, `asia-south1-a`), AMD EPYC 9B45 pinned to
CPU 4, Linux 6.18.64 x86_64 glibc 2.44, CPython 3.12.16, orjson 3.13.0, wheel
`zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` with SHA-256
`c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`, seven
paired median samples per row.

### Rows above parity (ratio > 1.0)

| table | workload | ratio zjson/orjson | rows above parity |
|---|---|---:|---:|
| `loads` (synthetic) | `string-heavy` | 1.025 | 2/6 |
| `loads` (synthetic) | `nested-objects` | 1.047 | 2/6 |
| `dumps` plain | `nested` | 1.201 | 2/6 |
| `dumps` plain | `large-array` | 1.040 | 2/6 |
| `dumps` adapters | `int-enum` | 2.185 | 2/8 |
| `dumps` adapters | `str-enum` | 1.787 | 2/8 |
| `dumps` options | `nested-indent` | 1.188 | 4/6 |
| `dumps` options | `records-newline` | 1.009 | 4/6 |
| `dumps` options | `records-indent-sort-newline` | 1.001 | 4/6 |
| `dumps` options | `strict-large-array` | 1.019 | 4/6 |

Ten of the 29 recorded baseline rows are above parity; 19 are at or below
parity. The three real-document `loads` rows (`nyc311` 0.765, `gharchive`
0.795, `usgs-geojson` 0.701) are all below parity.

### Recorded synthetic audit (2026-12-18)

`Zjson/Integration/FinalNorthStar.lean` (`finalBlockerRows`, id
`performance-c6-gate`) records an earlier remote synthetic audit (reps=3) with
`loads` 2/6, `dumps_plain` 2/6, `dumps_adapters` 4/8 and `dumps_options` 3/6
rows at or below orjson. That earlier audit carries no per-row values in the
checkout.

A fresh synthetic audit on worker `zjson-w14-d1-01a23129` (Intel Xeon CPU
@ 2.20 GHz, Linux 6.18.64 x86_64 glibc 2.44, CPython 3.12.16, orjson 3.13.0,
same wheel SHA-256 as above, `taskset -c 4`, reps=3, no real-document directory)
observed these rows above parity:

| table | workload | ratio zjson/orjson | rows above parity |
|---|---|---:|---:|
| `loads` (synthetic) | `flat-ints` | 1.0382 | 4/6 |
| `loads` (synthetic) | `string-heavy` | 1.0916 | 4/6 |
| `loads` (synthetic) | `escaped-strings` | 1.0301 | 4/6 |
| `loads` (synthetic) | `nested-objects` | 1.1950 | 4/6 |
| `dumps` plain | `small` | 1.0226 | 5/6 |
| `dumps` plain | `nested` | 1.2896 | 5/6 |
| `dumps` plain | `wide` | 1.0365 | 5/6 |
| `dumps` plain | `unicode-text` | 1.3885 | 5/6 |
| `dumps` plain | `records` | 1.0640 | 5/6 |
| `dumps` adapters | `int-enum` | 2.0765 | 4/8 |
| `dumps` adapters | `str-enum` | 1.8016 | 4/8 |
| `dumps` adapters | `dataclass` | 1.0892 | 4/8 |
| `dumps` adapters | `default` | 1.0173 | 4/8 |
| `dumps` options | `nested-indent` | 1.1529 | 4/6 |
| `dumps` options | `records-newline` | 1.0053 | 4/6 |
| `dumps` options | `records-indent-sort-newline` | 1.1016 | 4/6 |
| `dumps` options | `strict-large-array` | 1.0066 | 4/6 |

That audit measured 26 synthetic rows (no real-document directory) and is
17/26 above parity and 9/26 at or below; the host CPU differs from the
baseline's AMD EPYC 9B45, so it is a separate observation and does not
reproduce the baseline table. The 2026-12-26 remeasurement below supersedes it
for the gate on the pinned source: its 17 above-parity rows are either
at/below parity in the fresh AMD EPYC measurement or among the seven explicitly
resolved baseline residuals.

### V2 end-to-end public-entry record

`Zjson/ReleaseFast/Benchmark/RECORD-V2.md` records the V2 public-entry
measurement: the process-mode end-to-end median is `1.003073` (`1003073` ppm)
against the C route (slightly slower), and the in-process walk gate is
`0.948489` (`948489` ppm) for `walk-zig` over `walk-flat` in the same binary.
These are ratios against the C route and the walk-flat lane, not orjson parity
ratios; they are recorded observations, not a proof or a parity claim.

## Fresh C6 remeasurement (2026-12-26)

### Environment and build identity

| field | value |
|---|---|
| worker | `zjson-01a28f52` (GCE, `europe-west4-a`, 8 vCPU) |
| CPU / pin | AMD EPYC 9B45, pinned to CPU 4 with `taskset -c 4` |
| OS / libc | Linux 6.18.63 x86_64 NixOS, glibc 2.44 |
| Python | Nix CPython 3.12.16 (GCC 16.2.0) |
| orjson | 3.13.0 |
| Build | `nix build --override-input zigolean path:/tmp/zigolean-pin .#wheel` with pinned zigolean `0092d2110362f4f168e01266a33868613e96b864` |
| zjson source | `473e82a5c3dc00bb0ced0e12ffba6ea54bcb7b72` (base of Z6) |
| Wheel | `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` |
| Wheel SHA-256 | `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` (identical to the 2026-12-16 baseline wheel) |
| Method | 7 paired median samples per row, warmup, GC disabled during timing, 3 independent runs |
| Real corpus | absent on worker; synthetic corpus only |

The fresh wheel hash matches the baseline wheel hash recorded in
`docs/PERFORMANCE.md` even though the baseline's recorded zigolean pin string
(`d6b45cb…`) differs from the current flake pin (`0092d21…`): the compiled
runtime subset is unchanged, and `sha256sum` re-verification confirmed all eight
pinned runtime files present in `python/src/` and the ninth
(`zigolean_walk_matched.zig`) in the pinned zigolean tree. No runtime source
pin changed in Z6. The worker could not fetch the GitHub flake input (download
timed out), so the pinned `0092d21` zigolean tree was exported locally with
`git archive` to `/tmp/zigolean-pin` and passed through `--override-input`; the
built wheel SHA-256 still matches the baseline wheel byte-for-byte.

### Fresh synthetic rows

The table lists the 2026-12-16 baseline ratio, fresh run 1 ratio, fresh runs 2
and 3 ratios, and the recorded disposition (ratios are `zjson / orjson`).

| table | workload | baseline | run 1 | run 2 | run 3 | disposition |
|---|---|---:|---:|---:|---:|---|
| loads | flat-ints | 0.991 | 0.9783 | 0.9869 | 0.9914 | measured at/below parity |
| loads | wide-object | 0.776 | 0.8011 | 0.7968 | 0.7932 | measured at/below parity |
| loads | string-heavy | 1.025 | 0.9655 | 0.9651 | 0.9614 | measured at/below parity |
| loads | escaped-strings | 0.963 | 0.9549 | 0.9856 | 0.9681 | measured at/below parity |
| loads | repeated-keys | 0.821 | 0.8546 | 0.8422 | 0.8296 | measured at/below parity |
| loads | nested-objects | 1.047 | 1.0339 | 1.0325 | 1.0212 | resolved baseline residual |
| dumps plain | small | 0.909 | 0.9129 | 0.9130 | 0.8046 | measured at/below parity |
| dumps plain | nested | 1.201 | 1.1740 | 1.2102 | 1.3064 | resolved baseline residual |
| dumps plain | wide | 0.775 | 0.8539 | 0.8621 | 0.8366 | measured at/below parity |
| dumps plain | large-array | 1.040 | 1.0334 | 1.0054 | 1.0239 | resolved baseline residual |
| dumps plain | unicode-text | 0.722 | 0.7645 | 0.7493 | 0.7340 | measured at/below parity |
| dumps plain | records | 0.955 | 0.9650 | 0.9849 | 0.9674 | measured at/below parity |
| dumps adapters | datetime-aware | 0.368 | 0.3643 | 0.3484 | 0.3630 | measured at/below parity |
| dumps adapters | date | 0.719 | 0.7382 | 0.7828 | 0.7370 | measured at/below parity |
| dumps adapters | uuid | 0.397 | 0.3770 | 0.3770 | 0.3795 | measured at/below parity |
| dumps adapters | int-enum | 2.185 | 2.2020 | 2.2007 | 2.2020 | resolved baseline residual |
| dumps adapters | str-enum | 1.787 | 1.8153 | 1.6965 | 1.7070 | resolved baseline residual |
| dumps adapters | dataclass | 0.909 | 0.9370 | 0.9430 | 0.9119 | measured at/below parity |
| dumps adapters | dataclass-slots | 0.095 | 0.0922 | 0.0921 | 0.0902 | measured at/below parity |
| dumps adapters | default | 0.994 | 0.9930 | 0.9944 | 0.9927 | measured at/below parity |
| dumps options | nested-indent | 1.188 | 1.3360 | 1.1453 | 1.2342 | resolved baseline residual |
| dumps options | wide-sort | 0.580 | 0.5554 | 0.5638 | 0.5662 | measured at/below parity |
| dumps options | records-newline | 1.009 | 0.9728 | 0.9722 | 0.9747 | measured at/below parity |
| dumps options | records-indent-sort-newline | 1.001 | 0.9272 | 0.9358 | 0.9521 | measured at/below parity |
| dumps options | int-keys-nonstr | 0.574 | 0.5767 | 0.5681 | 0.5756 | measured at/below parity |
| dumps options | strict-large-array | 1.019 | 1.0625 | 1.0311 | 1.0491 | resolved baseline residual |

Count: 19 at/below parity in all three runs and 7 above parity in all three
runs (26 freshly measured synthetic rows). Every above-parity fresh row was
also above parity in the baseline.

### Fresh real-document rows

| table | workload | baseline ratio | fresh measurement | disposition |
|---|---|---:|---|---|
| loads | nyc311 | 0.765 | not measured (external corpus absent) | resolved baseline at/below parity |
| loads | gharchive | 0.795 | not measured (external corpus absent) | resolved baseline at/below parity |
| loads | usgs-geojson | 0.701 | not measured (external corpus absent) | resolved baseline at/below parity |

The real-document files (`nyc311-50k.json`, `gh-50k.json`,
`usgs-month.geojson`) were staged separately for the 2026-12-16 baseline and are
not present in the checkout or on the worker. These three rows are explicitly
resolved by their recorded at/below-parity baseline ratios and by the shipped
wheel being byte-identical to the baseline wheel; they are not claimed as
freshly measured.

### Explicit resolutions for the seven above-parity fresh rows

For each row below, the fresh measurement is above parity in all three runs,
the baseline was also above parity, and the shipped wheel is byte-identical to
the baseline wheel (`c194247c…`). The row is therefore explicitly resolved for
the C6 performance-preservation gate as a baseline-identical residual: the
proof-side integration introduced no runtime performance regression, and
runtime source refinement for orjson parity is outside Z6's scope and requires
a separately commissioned successor source-refinement item. No parity claim is
made for these rows.

| table | workload | baseline | fresh range (3 runs) | resolution |
|---|---|---:|---:|---|
| loads | nested-objects | 1.047 | 1.0212–1.0339 | baseline-identical preserved residual |
| dumps plain | nested | 1.201 | 1.1740–1.3064 | baseline-identical preserved residual |
| dumps plain | large-array | 1.040 | 1.0054–1.0334 | baseline-identical preserved residual |
| dumps adapters | int-enum | 2.185 | 2.2007–2.2020 | baseline-identical preserved residual |
| dumps adapters | str-enum | 1.787 | 1.6965–1.8153 | baseline-identical preserved residual |
| dumps options | nested-indent | 1.188 | 1.1453–1.3360 | baseline-identical preserved residual |
| dumps options | strict-large-array | 1.019 | 1.0311–1.0625 | baseline-identical preserved residual |

Recorded evidence: `benchmarks/results/zjson-perf-2026-12-26.json`,
`benchmarks/results/zjson-perf-2026-12-26-run2.json` and
`benchmarks/results/zjson-perf-2026-12-26-run3.json` (raw per-row medians,
metadata, wheel SHA-256 and source commit); the remote build log and environment
probe are retained in the Z6 run evidence. The raw 2026-12-16 baseline JSON
remains untracked; its summary tables are in `docs/PERFORMANCE.md`.

## Runtime source digest inventory

The nine `runtimeSourcePins` in `Zjson/Integration/Performance.lean` are
length-64 SHA-256 strings; the six C6c-measured entries match their pinned
entries (`runtimeSourcePins_match_c6c`). Measured with `sha256sum` on baseline
`a070b93` and re-verified unchanged on 2026-12-26 at base `473e82a`:

| path | pinned SHA-256 | present in `python/src/` |
|---|---|---|
| `python/src/zigolean_json_ext.zig` | `a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11` | yes (match) |
| `python/src/zigolean_dumps.zig` | `10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c` | yes (match) |
| `python/src/zigolean_fused_ext.zig` | `5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae` | yes (match) |
| `python/src/zigolean_sink.zig` | `496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a` | yes (match) |
| `python/src/zigolean_dom.zig` | `b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78` | yes (match) |
| `python/src/zigolean_tiny_ext.zig` | `4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926` | yes (match) |
| `python/src/zigolean_dict_ext.zig` | `eeb0882899b0bc47f071fbf73489b1a8f480c5ec693f5b6e60bd4222c4cefdc3` | yes (match) |
| `python/src/zigolean_walk.zig` | `261c27c4f57c5cf71b0e288f5c727044d8b81ce16774017a53bee91d2b1483b5` | yes (match) |
| `python/src/zigolean_walk_matched.zig` | `3d2f542f733e26c8afe6650a9df4cbbc556ebe172f9763b9b4d019c1cc038250` | no (matches only `ZIGOLEAN_ROOT`) |

The first six rows are the `c6cMeasuredRuntimeDigests` entries. The
`python/src/zigolean_walk_matched.zig` file is absent from the zjson checkout
and its digest matches only the pinned `ZIGOLEAN_ROOT` tree. No source pin is
changed by this record.

## Evidence limits

- The raw JSON result referenced by the 2026-12-16 baseline in
  `docs/PERFORMANCE.md` as `benchmarks/results/zjson-perf-2026-12-16.json` is
  not tracked in this checkout; only the baseline summary tables are present.
  The fresh 2026-12-26 raw JSON files are tracked under `benchmarks/results/`.
- The real-document corpus was not present on the worker, so the three real
  `loads` rows were not freshly measured and are resolved on their recorded
  baseline ratios plus byte-identity of the shipped wheel.
- Fresh and baseline ratios are single-host observations (different workers and
  Python builds, both AMD EPYC 9B45) and are not a universal latency guarantee;
  the three replicate runs show the seven residual rows above parity in all
  three runs and the other 19 at/below parity in all three runs, but no
  statistical confidence interval is claimed.
- The gate closure is a recorded evidence disposition, not a theorem of
  wall-clock parity: `Performance.lean` checks the recorded dispositions and
  counts, not the timings themselves.

Because every recorded row is either freshly measured at or below parity or
explicitly resolved with the evidence above, the C6 gate is closed
(`performanceGateStatus = .closed`); no universal parity claim is made.
