# zjson benchmarks

`benchmarks/bench.py` measures zjson against orjson and the Python standard
library with paired, same-process timings. The recorded baseline is in
[`docs/PERFORMANCE.md`](../docs/PERFORMANCE.md), with raw data in
[`benchmarks/results/zjson-perf-2026-12-16.json`](results/zjson-perf-2026-12-16.json).

## Run remotely

Build and install the wheel in a remote CPython 3.12 environment, install
`orjson==3.13.0`, pin one CPU, and run:

```bash
taskset -c 4 python benchmarks/bench.py \
  --real-dir /path/to/real-json \
  --reps 7 \
  --wheel /path/to/zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl \
  --out benchmarks/results/zjson-perf.json
```

Use `--real-dir` with optional files named `nyc311-50k.json`,
`gh-50k.json`, and `usgs-month.geojson`. If they are absent the script still
runs the generated synthetic corpus. The script performs no network access.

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
