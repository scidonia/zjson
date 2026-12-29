# zjson

**A Zig JSON parser and serializer built to a formal specification.**

`zjson` is the distribution front end for the JSON implementation developed in
[`scidonia/zigolean`](https://github.com/scidonia/zigolean). The parser, direct
CPython object builder, and encoder are written in Zig and pinned to zigolean as
an implementation library. `zjson` owns the Lean proof corpus under `Zjson/`:
the JSON value/codec model, parser and encoder theorems, CPython API and
ownership contracts, and the Lean project files that check the specification.

- PyPI distribution: [`scidonia-zjson`](https://pypi.org/project/scidonia-zjson/)
  (import package `zjson`) — a CPython 3.12 / manylinux x86-64 wheel. The wheel
  is built and smoke-tested in this repository.
- Runtime API: `loads`, `dumps`, `DecodeError`, and the `OPT_*` constants.
- Specification and proof artifacts:
  [`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md) and
  the `Zjson/` proof corpus.
- Performance baseline, C6 gate result and methodology:
  [`docs/PERFORMANCE.md`](https://github.com/scidonia/zjson/blob/main/docs/PERFORMANCE.md).
- Release verification evidence (wheel, smoke, Lean checks, audit, pins):
  [`docs/RELEASE-VERIFICATION.md`](https://github.com/scidonia/zjson/blob/main/docs/RELEASE-VERIFICATION.md).
- Lean check: `scripts/check-lean.sh` builds the zjson-owned codec, encoder,
  memory-bridge, integration, terminal-assembly, performance-gate and checks
  modules and runs
  [`lean/ZjsonSpec.lean`](https://github.com/scidonia/zjson/blob/main/lean/ZjsonSpec.lean).
  All source-wall manifests are closed (0 parser, 0 Z0, 0 builder/input, 0
  encoder, 0 raw/C3, 0 float gaps); the closure status and remaining external
  assumptions are in
  [`docs/CLOSURE.md`](https://github.com/scidonia/zjson/blob/main/docs/CLOSURE.md).

## Install

```bash
pip install scidonia-zjson
```

The distribution is named `scidonia-zjson` because the PyPI project `zjson`
belongs to an unrelated package; the import package is `zjson`. The prebuilt
wheel is for CPython 3.12 on x86-64 Linux (manylinux 2.17).

## Use

```python
import zjson

value = zjson.loads(b'{"name":"zjson","fast":true,"items":[1,2,3]}')
data = zjson.dumps(value)
pretty = zjson.dumps(value, option=zjson.OPT_INDENT_2)
```

`loads(data)` accepts `bytes`, `bytearray`, a C-contiguous `memoryview`, or
`str` and returns Python JSON values. `dumps(obj, /, default=None, option=None)`
returns compact UTF-8 JSON bytes, with options for indentation, sorted keys,
a trailing newline, non-string keys, and strict 53-bit integers. The full
supported policy and refusal rules are in
[`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md).

## Performance

The C6 performance-preservation gate is **closed** on the pinned shipped source
(Z6, `846ac91`). A fresh 2026-12-26 remeasurement with the pinned wheel
(`sha256 c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`,
byte-identical to the 2026-12-16 baseline wheel) ran three independent
7-repetition runs against orjson 3.13.0 on an AMD EPYC 9B45:

- 19 of the 26 freshly measured synthetic rows are at or below parity
  (`zjson time / orjson time ≤ 1.0`) in all three runs;
- the 7 synthetic rows above parity in all three runs were also above parity in
  the baseline and are explicitly resolved as baseline-identical preserved
  residuals;
- the 3 real-document `loads` rows were not freshly measured because the
  external corpus was absent on the worker and are explicitly resolved by their
  at-or-below-parity baseline ratios and the byte-identical shipped wheel.

No universal parity claim is made. The exact per-row dispositions are recorded
in `Zjson/Integration/Performance.lean`,
[`docs/planning/north-star-performance-gate.md`](https://github.com/scidonia/zjson/blob/main/docs/planning/north-star-performance-gate.md)
and the tracked fresh results under
[`benchmarks/results/`](https://github.com/scidonia/zjson/tree/main/benchmarks/results/).

The baseline (2026-12-16) paired-median measurement against **orjson 3.13.0**
and CPython 3.12.16 on an AMD EPYC 9B45 (`taskset -c 4`, 7 paired rounds) is
summarized below; ratio is **zjson time / orjson time** (below 1.0 is faster,
above 1.0 is slower). Raw fresh results are tracked at
[`benchmarks/results/zjson-perf-2026-12-26.json`](https://github.com/scidonia/zjson/blob/main/benchmarks/results/zjson-perf-2026-12-26.json),
[`-run2.json`](https://github.com/scidonia/zjson/blob/main/benchmarks/results/zjson-perf-2026-12-26-run2.json)
and
[`-run3.json`](https://github.com/scidonia/zjson/blob/main/benchmarks/results/zjson-perf-2026-12-26-run3.json);
the 2026-12-16 raw baseline JSON is not tracked in this checkout and its
summary tables are in
[`docs/PERFORMANCE.md`](https://github.com/scidonia/zjson/blob/main/docs/PERFORMANCE.md).

| `loads` workload | zjson MB/s | orjson MB/s | Ratio |
|---|---:|---:|---:|
| flat-ints | 320.9 | 318.1 | 0.991 |
| wide-object | 250.6 | 194.5 | **0.776** |
| string-heavy | 679.4 | 696.2 | 1.025 |
| escaped-strings | 1054.7 | 1015.4 | 0.963 |
| repeated-keys | 369.2 | 303.0 | **0.821** |
| nested-objects | 191.4 | 200.5 | 1.047 |
| NYC 311 (70 MB real) | 397.6 | 304.0 | **0.765** |
| GHArchive (181 MB real) | 417.6 | 332.1 | **0.795** |
| USGS GeoJSON (7.6 MB real) | 353.1 | 247.6 | **0.701** |

`dumps` highlights (same baseline run): plain wide **0.775**, unicode **0.722**,
records **0.955**, nested **1.201**; adapters datetime **0.368**, UUID **0.397**,
dataclass **0.909**, int-enum **2.185**, str-enum **1.787**; options wide-sort
**0.580**, nested-indent **1.188**, strict-large-array **1.019**.

The baseline and fresh runs are single-host observations and are not a claim of
uniform parity on every row. The harness is in
[`benchmarks/`](https://github.com/scidonia/zjson/tree/main/benchmarks/) and is
intended to be run on a remote worker only.

## Build the PyPI wheel

From a checkout of this repository and a checkout of zigolean at the pinned
commit:

```bash
export ZIGOLEAN_ROOT=/path/to/zigolean
scripts/build-wheel.sh
ls dist/zjson-*.whl
```

The script invokes the repository's PEP 517 backend directly with Python 3.12
and Zig 0.17.1. With Nix:

```bash
nix build .#wheel
# -> result/scidonia_zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl
```

Or enter the pinned development shell:

```bash
nix develop
make wheel
```

The wheel is self-contained: it embeds the compiled Zig shared object for the
pinned zigolean source. The source distribution is not built because the wheel
is an ABI-specific manylinux artifact built from the pinned library. The
2026-12-26 release-verification wheel SHA-256 is
`c194247c186387fe022d80d4a45f9f6a4d3e406dadd98b714176eccd1502d121`
(see [`docs/RELEASE-VERIFICATION.md`](https://github.com/scidonia/zjson/blob/main/docs/RELEASE-VERIFICATION.md));
the PyPI distribution rename changes only the distribution metadata and carries
the same compiled extension.

Publish the wheel with Twine:

```bash
twine upload dist/scidonia_zjson-*.whl
```

## Check with Lean

`scripts/check-lean.sh` runs the proof check from this repository:

```bash
scripts/check-lean.sh
```

It builds the codec, encoder, memory-bridge, shipped-refinement/correctness,
terminal-assembly, performance-gate and integration-checks modules in the
zjson-owned Lean project and runs
[`lean/ZjsonSpec.lean`](https://github.com/scidonia/zjson/blob/main/lean/ZjsonSpec.lean),
which verifies the core JSON codec laws, the shipped encoder
round-trip/validity laws, the float-value round-trip law, the memory-safety
bridge laws over their explicit admissibility interfaces, the model-level and
direct shipped source-semantics correctness theorems, and the unconditional
shipped correctness and memory-safety terminal assembly. The closed source-wall
manifests, landed item status and remaining explicit X3-X5 external boundary
are recorded in
[`docs/CLOSURE.md`](https://github.com/scidonia/zjson/blob/main/docs/CLOSURE.md).

The proof modules live in `Zjson/`, imported from zigolean at the pinned
revision `0092d2110362f4f168e01266a33868613e96b864`; the flake input pins that
implementation revision. The repository allows only the `propext`,
`Classical.choice` and `Quot.sound` axioms and uses no `sorry`, `admit` or
`native_decide`.

The Lean check does not claim to prove the CPython interpreter or the Zig
compiler. Those are explicit trusted boundaries in the zjson proof records;
see [`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md#proof-boundary).

## Repository layout

| Path | Purpose |
|---|---|
| `python/zjson_build_backend.py` | PEP 517 wheel builder; compiles zigolean's Zig sources and packages `zjson` |
| `python/src/zjson/__init__.py` | Public package re-exporting `loads`, `dumps`, `DecodeError`, and options |
| `Zjson/` | zjson-owned Lean proof corpus (theorems, source checks, and wall metadata) |
| `lean/ZjsonSpec.lean` | Lean theorem check for the JSON codec, encoder, memory and shipped-correctness laws |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned Lean proof project |
| `docs/SPEC.md` | JSON behaviour, policy, and proof boundary |
| `docs/PERFORMANCE.md` | Baseline and fresh C6 performance evidence against orjson and stdlib |
| `docs/CLOSURE.md` | Proof-closure DAG, item status and wall counts |
| `docs/RELEASE-VERIFICATION.md` | Release-check, wheel, smoke, Lean and audit evidence |
| `benchmarks/` | Reproducible loads/dumps benchmark harness and tracked result JSON |
| `assets/` | Proof-DAG diagrams (`zjson-proof-dag-dark.{dot,mmd,svg,png}`) |
| `flake.nix` | Pinned implementation and Lean tooling inputs, dev shell, and `wheel` package |
| `scripts/` | Wheel build, Lean check, and wheel smoke test drivers |

## License

Apache-2.0. See
[`LICENSE`](https://github.com/scidonia/zjson/blob/main/LICENSE).
