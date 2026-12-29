# zjson benchmarks

`benchmarks/bench.py` measures zjson against orjson and the Python standard
library with paired, same-process timings. The recorded 2026-12-16 baseline
summary is in [`docs/PERFORMANCE.md`](../docs/PERFORMANCE.md); its raw
`benchmarks/results/zjson-perf-2026-12-16.json` path is not tracked in this
checkout.

The fresh 2026-12-26 C6 remeasurement on the pinned shipped wheel is tracked in
[`results/zjson-perf-2026-12-26.json`](results/zjson-perf-2026-12-26.json) with
two replicate runs (`results/zjson-perf-2026-12-26-run2.json`,
`results/zjson-perf-2026-12-26-run3.json`). The C6 performance-preservation
gate is closed on those recorded rows and their dispositions: 19 of 26 synthetic
rows are freshly measured at or below parity, the 7 above-parity rows are
explicitly resolved as baseline-identical preserved residuals (the wheel
SHA-256 `c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`
matches the baseline wheel), and the 3 real-document rows are resolved on their
at-or-below-parity baseline ratios and the byte-identical wheel because the
external real-document corpus was absent on the worker. Exact per-row
dispositions are in
[`docs/planning/north-star-performance-gate.md`](../docs/planning/north-star-performance-gate.md)
and `Zjson/Integration/Performance.lean`. No universal orjson parity claim is
made.

## Run remotely

Build and install the wheel in a remote CPython 3.12 environment, install
`orjson==3.13.0`, pin one CPU, and run:

```bash
taskset -c 4 python benchmarks/bench.py \
  --real-dir /path/to/real-json \
  --reps 7 \
  --wheel /path/to/scidonia_zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl \
  --out benchmarks/results/zjson-perf.json
```

Use `--real-dir` with optional files named `nyc311-50k.json`,
`gh-50k.json`, and `usgs-month.geojson`. If they are absent the script still
runs the generated synthetic corpus. The script performs no network access.

## Multi-parser comparison

`compare_parsers.py` measures `zjson` against `orjson`, `msgspec`,
`pysimdjson`, `ujson`, `python-rapidjson`, and the standard library `json` on
the six synthetic `loads` documents and six plain `dumps` values. Run it in a
CPython 3.12 environment that has those packages and the `scidonia-zjson`
wheel installed, with the CPU pinned and the result written alongside the
tracked C6 results:

```bash
taskset -c 4 python benchmarks/compare_parsers.py \
  --reps 7 \
  --out benchmarks/results/zjson-parser-comparison-2026-12-29.json
```

The `dumps` rows for `ujson`, `python-rapidjson`, and stdlib include UTF-8
encoding so every implementation returns bytes; `pysimdjson` provides `loads`
only. The 2026-12-29 local run on an Intel Core Ultra 7 268V with CPython
3.12.16 is a single-host observation, not a universal parity claim, and is
separate from the C6 gate evidence in `bench.py`. It backs the
`assets/zjson-infographic.{svg,png}` summary; the raw per-workload medians and
package versions are in the JSON result file.

## Workloads

- **loads synthetic**: `flat-ints`, `wide-object`, `string-heavy`,
  `escaped-strings`, `repeated-keys`, `nested-objects`.
- **loads real**: NYC 311 50k objects, GHArchive 50k events as one JSON array,
  USGS GeoJSON.
- **dumps plain**: small, nested, wide, large-array, unicode-text, records.
- **dumps adapters**: datetime-aware, date, UUID, int-enum, str-enum,
  dataclass, dataclass slots, callable `default`.
- **dumps options**: indent, sort keys, newline, non-str keys, strict integer,
  and combined indent+sort+newline.

## Ratio convention

For every row the script stores `orjson_time_ratio = zjson_ns / orjson_ns` and
`stdlib_time_ratio` where stdlib is measured. A value below 1 means zjson is
faster; above 1 means orjson is faster. MB/s columns are higher-is-better.

## Evidence fields

The JSON result records the wheel path and SHA-256, source commit, Python and
orjson versions, CPU model, platform, repetition count, and every raw median
timing/byte count.
