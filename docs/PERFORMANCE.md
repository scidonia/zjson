# Performance baseline and C6 gate evidence

The C6 performance-preservation gate is **closed** at base
`473e82a5c3dc00bb0ced0e12ffba6ea54bcb7b72`. The gate's stated closure rule is
that every recorded C6 benchmark row is either freshly measured at or below
parity (`zjson time / orjson time ≤ 1.0`) on the pinned shipped source, or
explicitly resolved with recorded evidence.

A fresh 2026-12-26 remeasurement of the wheel built from the pinned source
(`sha256 c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`,
byte-identical to the 2026-12-16 baseline wheel) measured 19 of 26 synthetic
rows at or below parity in all three runs. The 7 synthetic rows above parity in
all three runs were also above parity in the baseline and are explicitly
resolved as baseline-identical preserved residuals; the 3 real-document rows
(corpus absent on the worker) are explicitly resolved by their at-or-below
parity baseline ratios and the byte-identical shipped wheel. The exact
per-row dispositions and evidence are in
[`docs/planning/north-star-performance-gate.md`](planning/north-star-performance-gate.md)
and the tracked results under [`benchmarks/results/`](../benchmarks/results/).
No runtime source was edited in Z6 and no universal orjson parity claim is
made.

## Fresh C6 remeasurement (2026-12-26)

| Field | Value |
|---|---|
| Worker | `zjson-01a28f52` (GCE, `europe-west4-a`, 8 vCPU) |
| CPU / pin | AMD EPYC 9B45, pinned to CPU 4 with `taskset -c 4` |
| OS / libc | Linux 6.18.63 x86_64 NixOS, glibc 2.44 |
| Python | CPython 3.12.16 (Nix, GCC 16.2.0) |
| orjson | 3.13.0 |
| Build | `nix build --override-input zigolean path:/tmp/zigolean-pin .#wheel` with pinned zigolean `0092d2110362f4f168e01266a33868613e96b864` |
| zjson source | `473e82a5c3dc00bb0ced0e12ffba6ea54bcb7b72` |
| zjson wheel | `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` |
| Wheel SHA-256 | `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| Method | 7 paired median samples per row, warmup, GC disabled during timing, 3 independent runs |
| Real corpus | absent on worker; synthetic corpus only |

The worker could not fetch the GitHub flake input (download timed out), so the
pinned `0092d21` zigolean tree was exported locally with `git archive` to
`/tmp/zigolean-pin` and passed through `--override-input`. Although the
baseline's recorded zigolean pin string is `d6b45cb…`, the rebuilt wheel
SHA-256 is byte-identical to the baseline wheel, and all nine pinned runtime
source digests are unchanged.

Ratios in the table are run 1 of the three runs (`run 2`/`run 3` raw JSON files
are tracked alongside it); disposition is recorded for every row:

| table | workload | baseline | fresh run 1 | runs 2 / 3 | disposition |
|---|---|---:|---:|---:|---|
| loads | flat-ints | 0.991 | 0.9783 | 0.9869 / 0.9914 | at/below parity |
| loads | wide-object | 0.776 | 0.8011 | 0.7968 / 0.7932 | at/below parity |
| loads | string-heavy | 1.025 | 0.9655 | 0.9651 / 0.9614 | at/below parity |
| loads | escaped-strings | 0.963 | 0.9549 | 0.9856 / 0.9681 | at/below parity |
| loads | repeated-keys | 0.821 | 0.8546 | 0.8422 / 0.8296 | at/below parity |
| loads | nested-objects | 1.047 | 1.0339 | 1.0325 / 1.0212 | resolved baseline residual |
| loads | nyc311 | 0.765 | not measured | corpus absent | resolved baseline at/below parity |
| loads | gharchive | 0.795 | not measured | corpus absent | resolved baseline at/below parity |
| loads | usgs-geojson | 0.701 | not measured | corpus absent | resolved baseline at/below parity |
| dumps plain | small | 0.909 | 0.9129 | 0.9130 / 0.8046 | at/below parity |
| dumps plain | nested | 1.201 | 1.1740 | 1.2102 / 1.3064 | resolved baseline residual |
| dumps plain | wide | 0.775 | 0.8539 | 0.8621 / 0.8366 | at/below parity |
| dumps plain | large-array | 1.040 | 1.0334 | 1.0054 / 1.0239 | resolved baseline residual |
| dumps plain | unicode-text | 0.722 | 0.7645 | 0.7493 / 0.7340 | at/below parity |
| dumps plain | records | 0.955 | 0.9650 | 0.9849 / 0.9674 | at/below parity |
| dumps adapters | datetime-aware | 0.368 | 0.3643 | 0.3484 / 0.3630 | at/below parity |
| dumps adapters | date | 0.719 | 0.7382 | 0.7828 / 0.7370 | at/below parity |
| dumps adapters | uuid | 0.397 | 0.3770 | 0.3770 / 0.3795 | at/below parity |
| dumps adapters | int-enum | 2.185 | 2.2020 | 2.2007 / 2.2020 | resolved baseline residual |
| dumps adapters | str-enum | 1.787 | 1.8153 | 1.6965 / 1.7070 | resolved baseline residual |
| dumps adapters | dataclass | 0.909 | 0.9370 | 0.9430 / 0.9119 | at/below parity |
| dumps adapters | dataclass-slots | 0.095 | 0.0922 | 0.0921 / 0.0902 | at/below parity |
| dumps adapters | default | 0.994 | 0.9930 | 0.9944 / 0.9927 | at/below parity |
| dumps options | nested-indent | 1.188 | 1.3360 | 1.1453 / 1.2342 | resolved baseline residual |
| dumps options | wide-sort | 0.580 | 0.5554 | 0.5638 / 0.5662 | at/below parity |
| dumps options | records-newline | 1.009 | 0.9728 | 0.9722 / 0.9747 | at/below parity |
| dumps options | records-indent-sort-newline | 1.001 | 0.9272 | 0.9358 / 0.9521 | at/below parity |
| dumps options | int-keys-nonstr | 0.574 | 0.5767 | 0.5681 / 0.5756 | at/below parity |
| dumps options | strict-large-array | 1.019 | 1.0625 | 1.0311 / 1.0491 | resolved baseline residual |

Counts: 19 at/below parity and 7 above parity in all three fresh runs (26
synthetic rows); the 3 real-document rows were not freshly measured. The seven
above-parity rows were each also above parity at baseline, and the shipped
wheel is byte-identical to the baseline wheel, so they are explicitly resolved
as baseline-identical preserved residuals for the performance-preservation
gate. Runtime source refinement for orjson parity is outside Z6; the gate
closure does not assert parity on those rows.

## Baseline measurement (2026-12-16)

Measured remotely on **2026-12-16** with the installed `zjson` wheel and
`orjson 3.13.0` in the same CPython process.

| Field | Value |
|---|---|
| Worker | `zjson-performance-01a23129` (GCE, `asia-south1-a`, 16 vCPU / 64 GB) |
| CPU / pin | AMD EPYC 9B45, pinned to CPU 4 with `taskset` |
| OS / libc | Linux 6.18.64 x86_64, glibc 2.44 |
| Python | CPython 3.12.16 |
| orjson | 3.13.0 |
| zjson wheel | `zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl` |
| Wheel SHA-256 | `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121` |
| zjson source | `944e16e` before benchmark-harness commit |
| zigolean pin | `d6b45cb807a09419631fb01d061c1da32aee9e48` |
| Method | 7 paired median samples, warmup, GC disabled during timing, same bytes/objects per process |

Ratio convention: **time ratio = zjson time / orjson time**. **< 1 is faster
than orjson**; **> 1 is slower**. MB/s is higher-is-better.

The raw baseline result path referenced as
`benchmarks/results/zjson-perf-2026-12-16.json` is not tracked in this
checkout; the summary tables below are the recorded baseline evidence. The
fresh 2026-12-26 raw results are tracked under `benchmarks/results/`.

## loads

Synthetic documents are generated by `benchmarks/workloads.py`. Real documents
were provided to the runner with `--real-dir` (NYC 311, GHArchive 50k events
wrapped as a JSON array, USGS GeoJSON).

| workload | bytes | zjson MB/s | orjson MB/s | stdlib MB/s | time ratio zjson/orjson | time ratio zjson/stdlib |
|---|---:|---:|---:|---:|---:|---:|
| flat-ints | 588,891 | 320.9 | 318.1 | 142.7 | 0.991 | 0.445 |
| wide-object | 277,781 | 250.6 | 194.5 | 123.6 | 0.776 | 0.493 |
| string-heavy | 368,891 | 679.4 | 696.2 | 207.0 | 1.025 | 0.305 |
| escaped-strings | 444,001 | 1054.7 | 1015.4 | 284.2 | 0.963 | 0.270 |
| repeated-keys | 226,891 | 369.2 | 303.0 | 129.3 | 0.821 | 0.350 |
| nested-objects | 1,231 | 191.4 | 200.5 | 87.5 | 1.047 | 0.457 |
| nyc311 | 73,369,719 | 397.6 | 304.0 | 205.3 | **0.765** | 0.516 |
| gharchive | 153,572,897 | 417.6 | 332.1 | 190.1 | **0.795** | 0.455 |
| usgs-geojson | 7,639,557 | 353.1 | 247.6 | 148.9 | **0.701** | 0.422 |

Result: zjson is faster than orjson on **4/6 synthetic** documents and **3/3
real** documents. The two synthetic rows above parity are close:
`string-heavy` 1.025 and `nested-objects` 1.047.

## dumps: plain values

| workload | zjson ns | orjson ns | stdlib ns | zjson bytes | orjson bytes | time ratio zjson/orjson |
|---|---:|---:|---:|---:|---:|---:|
| small | 210 | 231 | 2,233 | 27 | 27 | **0.909** |
| nested | 2,333 | 1,943 | 21,192 | 1,231 | 1,231 | 1.201 |
| wide | 117,797 | 152,038 | 1,448,562 | 277,781 | 277,781 | **0.775** |
| large-array | 278,918 | 268,232 | 4,109,792 | 588,891 | 588,891 | 1.040 |
| unicode-text | 34,111 | 47,260 | 177,236 | 68,891 | 68,891 | **0.722** |
| records | 304,637 | 318,968 | 3,295,661 | 403,338 | 395,841 | **0.955** |

## dumps: adapters and `default`

| workload | zjson ns | orjson ns | zjson bytes | orjson bytes | time ratio zjson/orjson |
|---|---:|---:|---:|---:|---:|
| datetime-aware | 127,611 | 347,200 | 140,001 | 140,001 | **0.368** |
| date | 32,639 | 45,398 | 65,001 | 65,001 | **0.719** |
| uuid | 53,320 | 134,392 | 195,001 | 195,001 | **0.397** |
| int-enum | 56,825 | 26,009 | 10,001 | 10,001 | 2.185 |
| str-enum | 75,563 | 42,284 | 40,001 | 40,001 | 1.787 |
| dataclass | 209,985 | 231,146 | 97,784 | 97,784 | **0.909** |
| dataclass-slots | 139,078 | 1,466,759 | 97,784 | 97,784 | **0.095** |
| default | 431,216 | 433,970 | 70,001 | 70,001 | **0.994** |

## dumps: options

| workload | zjson ns | orjson ns | zjson bytes | orjson bytes | time ratio zjson/orjson |
|---|---:|---:|---:|---:|---:|
| nested-indent | 1,142 | 961 | 4,264 | 4,264 | 1.188 |
| wide-sort | 105,308 | 181,542 | 62,781 | 62,781 | **0.580** |
| records-newline | 122,865 | 121,772 | 159,339 | 156,342 | 1.009 |
| records-indent-sort-newline | 195,433 | 195,243 | 271,340 | 268,343 | 1.001 |
| int-keys-nonstr | 16,825 | 29,334 | 21,781 | 21,781 | **0.574** |
| strict-large-array | 271,898 | 266,840 | 588,891 | 588,891 | 1.019 |

## Interpretation

- **loads** is at parity or faster overall, with the largest margins on real
  documents and wide/repeated-key objects. `string-heavy` and
  `nested-objects` are within about 2-5% of orjson on this host.
- **dumps plain** is faster on small, wide, unicode, and record workloads; the
  `nested` and `large-array` rows are 1.2× and 1.04× slower.
- **dump adapters** are substantially faster for datetime/date/UUID/dataclass
  (and dataclass slots); `int-enum` and `str-enum` remain slower.
- **options** show the same mixed picture: `wide-sort` and `int-keys-nonstr`
  are faster, while `nested-indent` is 1.19× slower.

These are observations on one remote host and one wheel; they are not a
universal latency guarantee. Re-run the same command on comparable hardware to
regenerate the tables. The benchmark script performs no network access; real
document files were staged separately and are only read as bytes.
