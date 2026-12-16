# zjson

**A Zig JSON parser and serializer built to a formal specification.**

`zjson` is the distribution front end for the JSON implementation developed in
[`scidonia/zigolean`](https://github.com/scidonia/zigolean). The parser, direct
CPython object builder, and encoder are written in Zig and depend on zigolean as
a library: zigolean supplies the JSON value/codec model, parser and encoder
theorems, CPython API and ownership contracts, and the Lean project files that
check the specification.

- PyPI distribution: `zjson` — a CPython 3.12 / manylinux x86-64 wheel.
- Runtime API: `loads`, `dumps`, `DecodeError`, and the `OPT_*` constants.
- Specification and proof artifacts: [`docs/SPEC.md`](docs/SPEC.md) and the
  pinned `zigolean` dependency.
- Performance baseline and methodology: [`docs/PERFORMANCE.md`](docs/PERFORMANCE.md).
- Lean check: `scripts/check-lean.sh` imports the codec and encoder-law modules
  from the pinned zigolean checkout and checks the named theorems.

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

`scripts/check-lean.sh` runs the proof check against the pinned zigolean
checkout:

```bash
export ZIGOLEAN_ROOT=/path/to/zigolean
scripts/check-lean.sh
```

It builds the codec and encoder law modules in the zigolean Lean project and
runs [`lean/ZjsonSpec.lean`](lean/ZjsonSpec.lean), which verifies the core JSON
codec laws, the shipped encoder round-trip/validity laws, and the float-value
round-trip law. The proof modules live in zigolean at the pinned revision
`d6b45cb807a09419631fb01d061c1da32aee9e48`; the flake input pins that
revision.

The Lean check does not claim to prove the CPython interpreter or the Zig
compiler. Those are explicit trusted boundaries in the zigolean proof records;
see [`docs/SPEC.md`](docs/SPEC.md#proof-boundary).

## Repository layout

| Path | Purpose |
|---|---|
| `python/zjson_build_backend.py` | PEP 517 wheel builder; compiles zigolean's Zig sources and packages `zjson` |
| `python/src/zjson/__init__.py` | Public package re-exporting `loads`, `dumps`, `DecodeError`, and options |
| `lean/ZjsonSpec.lean` | Lean theorem check for the JSON codec and encoder laws |
| `docs/SPEC.md` | JSON behaviour, policy, and proof boundary |
| `docs/PERFORMANCE.md` | Remote paired-median baseline against orjson and stdlib |
| `benchmarks/` | Reproducible loads/dumps benchmark harness and result JSON |
| `flake.nix` | Pinned zigolean input, Python/Zig shell, and `wheel` package |
| `scripts/` | Wheel build, Lean check, and wheel smoke test drivers |

## License

Apache-2.0. See [`LICENSE`](LICENSE).
