<p align="center">
  <img src="https://raw.githubusercontent.com/scidonia/zjson/main/assets/zjson-banner.png" alt="zjson banner" width="100%">
</p>

# zjson

**A Zig JSON parser and serializer built to a formal specification.**

<p align="center">
  <a href="https://pypi.org/project/scidonia-zjson/"><img src="https://img.shields.io/pypi/v/scidonia-zjson.svg" alt="PyPI version"></a>
  <a href="https://www.python.org/downloads/"><img src="https://img.shields.io/badge/python-3.12-blue.svg" alt="Python 3.12"></a>
  <a href="https://github.com/scidonia/zjson/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-Apache%202.0-blue.svg" alt="Apache 2.0 license"></a>
  <a href="https://github.com/scidonia/zjson/blob/main/docs/CLOSURE.md"><img src="https://img.shields.io/badge/Lean%204-proofs-9f43ff.svg" alt="Lean 4 proofs"></a>
</p>

`zjson` is the Python distribution front end for the JSON implementation
developed in [`scidonia/zigolean`](https://github.com/scidonia/zigolean). The
parser, direct CPython object builder, and encoder are written in Zig and
pinned to zigolean as an implementation library. `zjson` owns the Lean proof
corpus under `Zjson/`: the JSON value/codec model, parser and encoder theorems,
CPython API and ownership contracts, and the Lean project files that check the
specification.

## Highlights

- **Fast** — benchmarked against orjson 3.13.0 on CPython 3.12; see
  [Performance](#performance) for the measured rows and exact parity claims.
- **Formally specified** — the JSON model, parser, encoder, CPython object
  contracts, and memory model are checked in Lean 4 under `Zjson/`, with an
  explicit trusted boundary for the Zig compiler, CPython, and libc; see
  [Formal verification](#formal-verification) for exactly what is proved.
- **Direct CPython materialization** — `loads` parses into Python values
  without a separate intermediate JSON tree; `dumps` writes compact UTF-8 bytes.
- **Self-contained wheel** — the compiled Zig extension is embedded in the
  manylinux wheel with no runtime dependencies.
- **Focused API** — `loads`, `dumps`, `DecodeError`, and `OPT_*` flags for
  indentation, sorted keys, non-string keys, strict integers, and newlines.

## Installation

```bash
pip install scidonia-zjson
```

The distribution is named `scidonia-zjson` because the PyPI project `zjson`
belongs to an unrelated package; the import package is `zjson`.

The prebuilt wheel targets CPython 3.12 on x86-64 Linux (manylinux 2.17).
Other Python versions and platforms require building the extension from the
matching zigolean source.

## Quick start

```python
import zjson

value = zjson.loads(b'{"name":"zjson","fast":true,"items":[1,2,3]}')
# {'name': 'zjson', 'fast': True, 'items': [1, 2, 3]}

data = zjson.dumps(value)
# b'{"name":"zjson","fast":true,"items":[1,2,3]}'

pretty = zjson.dumps(value, option=zjson.OPT_INDENT_2 | zjson.OPT_APPEND_NEWLINE)
```

`loads(data)` accepts `bytes`, `bytearray`, a C-contiguous `memoryview`, or
`str` and returns Python JSON values. Invalid JSON raises `zjson.DecodeError`
(a `ValueError` subclass whose message is `<reason> at byte <offset>`).

`dumps(obj, /, default=None, option=None)` returns compact UTF-8 JSON bytes.
It supports native JSON values plus `datetime`, `date`, `time`, `UUID`, `Enum`,
dataclass instances, and a callable `default` hook for unclaimed objects.

### Options

| Constant | Meaning |
|---|---|
| `OPT_INDENT_2` | Pretty-print with two spaces per level |
| `OPT_NON_STR_KEYS` | Admit `str`, `int`, `float`, `bool`, `None`, date/time, UUID, and enum keys |
| `OPT_SORT_KEYS` | Sort object members by serialized key bytes |
| `OPT_STRICT_INTEGER` | Refuse integer magnitudes above `2**53 - 1` |
| `OPT_APPEND_NEWLINE` | Append one newline after the document |

The full supported grammar, policy, refusal rules, and proof boundary are in
[`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md).

## Performance

![zjson performance versus fast Python JSON parsers and proof summary](https://raw.githubusercontent.com/scidonia/zjson/main/assets/zjson-infographic.png)

The infographic compares a local 2026-12-29 run against `orjson`, `ujson`,
`msgspec`, `pysimdjson`, `python-rapidjson`, and the standard library `json`,
alongside the proved claims. Its raw per-workload medians and methodology are
in
[`benchmarks/results/zjson-parser-comparison-2026-12-29.json`](https://github.com/scidonia/zjson/blob/main/benchmarks/results/zjson-parser-comparison-2026-12-29.json);
it is a single-host observation, separate from the C6 evidence below.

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
[`-run2.json`](https://github.com/scidonia/zjson/blob/main/benchmarks/results/zjson-perf-2026-12-26-run2.json),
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

## Formal verification

### What specification is proved against

The formal specification is the JSON value model, codec, parser and encoder
models, and CPython object/memory contracts pinned from
[`scidonia/zigolean`](https://github.com/scidonia/zigolean) and formalized in
this repository's `Zjson/` proof corpus. [`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md)
states the accepted grammar (strict RFC 8259 JSON plus the documented policy
and refusal rules) and the public `loads`/`dumps` behaviour in prose. The
Lean proofs are relative to this pinned specification; they are not a
mechanized proof of the CPython C implementation or of the Zig compiler.

The proof modules are pinned to zigolean revision
`0092d2110362f4f168e01266a33868613e96b864`, and the Lean check is
[`lean/ZjsonSpec.lean`](https://github.com/scidonia/zjson/blob/main/lean/ZjsonSpec.lean),
built by `scripts/check-lean.sh`.

### What is proved

The kernel-checked Lean development proves:

- **JSON codec laws** — `encode_valid` (canonical values encode to valid JSON),
  `decode_encode` (decode inverts encode), `canonical_encode`, and
  `canonical_idem` (canonicalization is idempotent).
- **Encoder laws** — `dumps_valid` (successful compact encoding produces valid
  JSON), `dumps_roundtrip` (decode recovers the encoded value), and
  `S8.float_value_roundtrip` (finite float value text round-trips).
- **Shipped `loads`/`dumps` correctness** — `endToEnd_loads_dumps_value`,
  `endToEnd_loads_dumps_roundtrip`, `endToEnd_dumps_loads_canonical`, and
  `endToEnd_correctness`: the shipped model `loads`/`dumps` carriers agree on
  value-preserving `loads`-after-`dumps`, round-trip, and canonicalization,
  within the documented 1024-container depth limit. The shipped source
  boundary also carries parser entry agreement and the unconditional P25
  tiny-builder acceptance theorem. These results have no remaining source
  wall, carrier, or Z0-program premise.
- **Shipped memory safety** — `unconditional_shipped_memory_safety` and
  `unconditional_shipped_correctness_and_memory_safety`: conditional only on
  the explicit X3-X5 assumptions, the shipped source `loads`/`dumps` paths
  satisfy allocator/buffer-growth and CPython/refcount safety, the four hazard
  families (no use-after-free, no double-free, no out-of-bounds access, no
  invalid/foreign free), parser/materialize source safety, the shipped `loads`
  boundary, and the E5 encoder carrier. A concrete non-vacuity witness
  instantiates the full claim bundle.
- **Closed source checks** — every source-wall manifest is empty (0 parser,
  0 Z0, 0 builder/input, 0 encoder, 0 raw/C3, 0 float gaps). The check uses
  only the axioms `propext`, `Classical.choice`, and `Quot.sound`, with no
  `sorry`, `admit`, `native_decide`, or custom axiom.

### What is not proved (trusted boundary)

The proofs do not claim to prove the following external systems; they are
recorded as explicit assumptions (`ExternalX3X5Assumptions`) rather than
theorems:

- **X3** — the Zig compiler, LLVM lowering, and generated machine code;
- **X4** — the CPython interpreter, object layout, private ABI, and refcount
  implementation;
- **X5** — the platform allocator, libc, x86-64 machine ABI, and stock Zig
  source transcription.

No full Z0 `Program`/`RefinesSource` instance is claimed: the shipped boundary
uses direct source-semantics carriers (P5/P7/P25) instead, and the source
boundary counts record zero Z0 `Program`/`RefinesSource` claims.

The C6 performance gate is an empirical benchmark record closed on the
recorded rows and dispositions, not a formal theorem. Tests against Python's
`json`, orjson, and the zigolean differential/conformance suites are
supplementary to the Lean specification and do not replace the trusted
boundary.

The closure DAG, landed item status, and the exact wall and external-assumption
records are in
[`docs/CLOSURE.md`](https://github.com/scidonia/zjson/blob/main/docs/CLOSURE.md)
and [`docs/SPEC.md`](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md#proof-boundary).

## Build and test

The wheel is built from this repository and a checkout of zigolean at the
pinned commit:

```bash
export ZIGOLEAN_ROOT=/path/to/zigolean
scripts/build-wheel.sh
ls dist/scidonia_zjson-*.whl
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

Run the wheel smoke check in a throwaway virtualenv:

```bash
scripts/check-wheel.sh
```

The wheel is self-contained: it embeds the compiled Zig shared object for the
pinned zigolean source. No source distribution is built because the wheel is an
ABI-specific manylinux artifact built from the pinned library. The PyPI release
`0.1.0` wheel is
`scidonia_zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl`
(`sha256 ee456c251ca397f373906ee34679b3eb3e5d60563503bf4eb01565d1bdf1e069`);
see
[`docs/RELEASE-VERIFICATION.md`](https://github.com/scidonia/zjson/blob/main/docs/RELEASE-VERIFICATION.md)
for the release evidence.

## Repository layout

| Path | Purpose |
|---|---|
| `python/zjson_build_backend.py` | PEP 517 wheel builder; compiles zigolean's Zig sources and packages `zjson` |
| `python/src/zjson/__init__.py` | Public package re-exporting `loads`, `dumps`, `DecodeError`, and options |
| `Zjson/` | zjson-owned Lean proof corpus (theorems, source checks, and wall metadata) |
| `lean/ZjsonSpec.lean` | Lean theorem check for the JSON codec, encoder, memory, and shipped-correctness laws |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned Lean proof project |
| `docs/SPEC.md` | JSON behaviour, policy, and proof boundary |
| `docs/PERFORMANCE.md` | Baseline and fresh C6 performance evidence against orjson and stdlib |
| `docs/CLOSURE.md` | Proof-closure DAG, item status, and wall counts |
| `docs/RELEASE-VERIFICATION.md` | Release-check, wheel, smoke, Lean, and audit evidence |
| `benchmarks/` | Reproducible loads/dumps benchmark harness, multi-parser comparison, and tracked result JSON |
| `assets/` | Banner, performance/proof infographic, and proof-DAG diagrams (`zjson-proof-dag-dark.{dot,mmd,svg,png}`) |
| `flake.nix` | Pinned implementation and Lean tooling inputs, dev shell, and `wheel` package |
| `scripts/` | Wheel build, Lean check, and wheel smoke test drivers |

## Links

- [PyPI release](https://pypi.org/project/scidonia-zjson/)
- [Specification](https://github.com/scidonia/zjson/blob/main/docs/SPEC.md)
- [Performance evidence](https://github.com/scidonia/zjson/blob/main/docs/PERFORMANCE.md)
- [Performance and proof infographic](https://github.com/scidonia/zjson/blob/main/assets/zjson-infographic.png)
- [Proof closure](https://github.com/scidonia/zjson/blob/main/docs/CLOSURE.md)
- [Release verification](https://github.com/scidonia/zjson/blob/main/docs/RELEASE-VERIFICATION.md)
- [Source repository](https://github.com/scidonia/zjson)

## License

Apache-2.0. See
[`LICENSE`](https://github.com/scidonia/zjson/blob/main/LICENSE).
