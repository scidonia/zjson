# North-star performance gate (C6)

The C6 performance-preservation gate is **open** at baseline `a070b93`. This
record exists so the gate's evidence and its above-parity rows can be
inspected; it does not close the gate or assert parity.

`Zjson/Integration/Performance.lean` records `performanceGateStatus := .open`
and pins nine runtime source digests (`runtimeSourcePins`), six of which are
the C6c-measured digests (`c6cMeasuredRuntimeDigests`). The gate remains open
until every recorded benchmark row is at or below parity (ratio ≤ 1.0), or each
above-parity row is explicitly resolved. A ratio is `zjson time / orjson
time`, so a value above 1.0 means `zjson` is slower.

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
reproduce the baseline table.

### V2 end-to-end public-entry record

`Zjson/ReleaseFast/Benchmark/RECORD-V2.md` records the V2 public-entry
measurement: the process-mode end-to-end median is `1.003073` (`1003073` ppm)
against the C route (slightly slower), and the in-process walk gate is
`0.948489` (`948489` ppm) for `walk-zig` over `walk-flat` in the same binary.
These are ratios against the C route and the walk-flat lane, not orjson parity
ratios; they are recorded observations, not a proof or a parity claim.

## Runtime source digest inventory

The nine `runtimeSourcePins` in `Zjson/Integration/Performance.lean` are
length-64 SHA-256 strings; the six C6c-measured entries match their pinned
entries (`runtimeSourcePins_match_c6c`). Measured with `sha256sum` on baseline
`a070b93`:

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

- The raw JSON result referenced by `docs/PERFORMANCE.md` and
  `benchmarks/README.md` as `benchmarks/results/zjson-perf-2026-12-16.json` is
  not tracked in this checkout; only the summary tables in
  `docs/PERFORMANCE.md` are present. Raw per-sample timings therefore cannot be
  inspected here.
- The fresh synthetic audit result above is held outside the checkout; only
  the rows above are recorded here.
- Both baseline and audit are single-host observations and are not a universal
  latency guarantee.

Because above-parity rows remain recorded and the raw artifacts are incomplete,
the C6 gate stays open (`performanceGateStatus = .open`); no parity claim is
made.
