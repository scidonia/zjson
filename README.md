# zjson

**A Zig JSON parser and serializer built to a formal specification.**

`zjson` is the distribution front end for the JSON implementation developed in
[`scidonia/zigolean`](https://github.com/scidonia/zigolean). The parser, direct
CPython object builder, and encoder are written in Zig and pinned to zigolean as
an implementation library. `zjson` owns the Lean proof corpus under `Zjson/`:
the JSON value/codec model, parser and encoder theorems, CPython API and
ownership contracts, and the Lean project files that check the specification.

- PyPI distribution: `zjson` — a CPython 3.12 / manylinux x86-64 wheel.
- Runtime API: `loads`, `dumps`, `DecodeError`, and the `OPT_*` constants.
- Specification and proof artifacts: [`docs/SPEC.md`](docs/SPEC.md) and the
  `Zjson/` proof corpus.
- Performance baseline and methodology: [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md).
- Lean check: `scripts/check-lean.sh` builds the zjson-owned codec, encoder,
  memory-bridge and integration-law modules and checks the named theorems.
  Remaining proof walls: [`docs/CLOSURE.md`](docs/CLOSURE.md).

## Install

```bash
pip install zjson
```

The prebuilt wheel is for CPython 3.12 on x86-64 Linux (manylinux 2.17).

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
supported policy and refusal rules are in [`docs/SPEC.md`](docs/SPEC.md).

## Performance

Remote paired-median baseline against **orjson 3.13.0** and CPython 3.12.16 on a
pinned CPU (AMD EPYC 9B45, `taskset -c 4`, 7 paired rounds). Ratio is
**zjson time / orjson time**: below 1.0 is faster, above 1.0 is slower. Raw
numbers and the full tables are in [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md)
and [`benchmarks/results/zjson-perf-2026-12-16.json`](benchmarks/results/zjson-perf-2026-12-16.json).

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

`dumps` highlights (same run): plain wide **0.775**, unicode **0.722**, records
**0.955**, nested **1.201**; adapters datetime **0.368**, UUID **0.397**,
dataclass **0.909**, int-enum **2.185**, str-enum **1.787**; options wide-sort
**0.580**, nested-indent **1.188**, strict-large-array **1.019**.

These are remote measurements on one worker and one CPU; they are not a claim
of uniform parity on every row. The harness is in
[`benchmarks/`](benchmarks/) and is intended to be run on a remote worker only.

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
# -> result/zjson-0.1.0-cp312-cp312-manylinux_2_17_x86_64.whl
```

Or enter the pinned development shell:

```bash
nix develop
make wheel
```

The wheel is self-contained: it embeds the compiled Zig shared object for the
pinned zigolean source. The source distribution is not built because the wheel
is an ABI-specific manylinux artifact built from the pinned library.

Publish the wheel with Twine:

```bash
twine upload dist/zjson-*.whl
```

## Check with Lean

`scripts/check-lean.sh` runs the proof check from this repository:

```bash
scripts/check-lean.sh
```

It builds the codec, encoder, memory-bridge and integration-law modules in
the zjson-owned Lean project and runs [`lean/ZjsonSpec.lean`](lean/ZjsonSpec.lean),
which verifies the core JSON codec laws, the shipped encoder
round-trip/validity laws, the float-value round-trip law, the memory-safety
bridge laws over their explicit admissibility interfaces, and the model-level
end-to-end theorems. The proof modules live in `Zjson/`, imported from zigolean
at the pinned revision `0092d2110362f4f168e01266a33868613e96b864`; the flake
input pins that implementation revision. The remaining source-refinement and
memory walls are listed in [`docs/CLOSURE.md`](docs/CLOSURE.md).

The Lean check does not claim to prove the CPython interpreter or the Zig
compiler. Those are explicit trusted boundaries in the zjson proof records;
see [`docs/SPEC.md`](docs/SPEC.md#proof-boundary).

## Repository layout

| Path | Purpose |
|---|---|
| `python/zjson_build_backend.py` | PEP 517 wheel builder; compiles zigolean's Zig sources and packages `zjson` |
| `python/src/zjson/__init__.py` | Public package re-exporting `loads`, `dumps`, `DecodeError`, and options |
| `Zjson/` | zjson-owned Lean proof corpus (theorems, source checks, and wall metadata) |
| `lean/ZjsonSpec.lean` | Lean theorem check for the JSON codec and encoder laws |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned Lean proof project |
| `docs/SPEC.md` | JSON behaviour, policy, and proof boundary |
| `docs/PERFORMANCE.md` | Remote paired-median baseline against orjson and stdlib |
| `docs/CLOSURE.md` | Remaining proof-closure DAG and wall counts |
| `benchmarks/` | Reproducible loads/dumps benchmark harness and result JSON |
| `flake.nix` | Pinned implementation and Lean tooling inputs, dev shell, and `wheel` package |
| `scripts/` | Wheel build, Lean check, and wheel smoke test drivers |

## License

Apache-2.0. See [`LICENSE`](LICENSE).
