# zjson specification

`zjson` implements the JSON value model and codec specified by the pinned
[`scidonia/zigolean`](https://github.com/scidonia/zigolean) library. The parser
and serializer are Zig implementations pinned from zigolean; the reference
specification, policies, and Lean proof obligations live in `zjson` under
`Zjson/`.

## Data model

A JSON value is one of:

- `null`
- a boolean (`true` or `false`)
- an integer (`int`, arbitrary precision)
- a floating-point number (`float`, IEEE binary64)
- a string (Unicode scalar values)
- an array (ordered list of values)
- an object (ordered map of string keys to values; duplicate keys use CPython
  `dict` semantics: first insertion position, last decoded value)

## Decoding (`loads`)

`loads(data, /)` accepts exactly one complete UTF-8 JSON document.

Accepted input types:

- `bytes`
- `bytearray`
- C-contiguous `memoryview`
- `str` (encoded with Python's strict UTF-8 codec)

The document is parsed in one pass. There is no representational document-size
limit; memory is the limit. Nesting is limited to 1024 containers; a 1025th
open container is a refusal.

The grammar is strict RFC 8259 JSON: no comments, trailing commas, NaN,
Infinity, or non-standard numeric forms.

Policy:

- Invalid UTF-8, lone escaped surrogates, and raw or escaped noncharacters are
  refused.
- Valid surrogate pairs in `\u` escapes are decoded to one Unicode scalar value.
- Duplicate object keys keep the first insertion order and take the last value.
- Integer syntax yields `int`; fraction or exponent syntax yields `float`.
  Floating conversion matches CPython's own conversion (`-0` is integer zero;
  finite decimal overflow becomes infinity; integer conversion limits are
  CPython's).
- Refusals raise `DecodeError`, a `ValueError` subclass whose message is
  `<reason> at byte <offset>`. Allocation failure raises `MemoryError`.
- `loads` takes exactly one positional argument and no keyword arguments.

## Encoding (`dumps`)

`dumps(obj, /, default=None, option=None)` encodes a supported Python object as
compact UTF-8 JSON bytes.

Native values: `None`, `bool`, `int`, `float`, `str`, `list`, `tuple`, and
`dict` with string keys (or non-string keys under `OPT_NON_STR_KEYS`).

Options are integer bits:

| Constant | Value | Meaning |
|---|---:|---|
| `OPT_INDENT_2` | 1 | Pretty-print with two spaces per level |
| `OPT_NON_STR_KEYS` | 4 | Admit `str`, `int`, `float`, `bool`, `None`, datetime/date/time, UUID, and enum keys |
| `OPT_SORT_KEYS` | 32 | Sort object members by serialized key bytes |
| `OPT_STRICT_INTEGER` | 64 | Refuse integer magnitudes above `2**53 - 1` |
| `OPT_APPEND_NEWLINE` | 1024 | Append one newline after the document |

Built-in adapters: `datetime.datetime`, `datetime.date`, `datetime.time`,
`uuid.UUID`, `enum.Enum`, and dataclass instances. A callable `default` is
called once for an unclaimed object; it is not called for keys. Containers that
can invoke Python are snapshotted so a callback cannot mutate or free an open
container.

Refusals use `TypeError`/`ValueError` with the package's documented wording.
Non-finite floats are refused with `ValueError`. Cycles and nesting deeper than
1024 are refused. The encoder is not a wrapper around another JSON library; it
is written in Zig.

## Proof boundary

The JSON model, codec laws, parser model, refusal classification, CPython
object/ownership/API contracts, encoder model, and memory model are formalized
and checked in Lean in `zjson`'s `Zjson/` proof corpus. The public theorem check
in [`lean/ZjsonSpec.lean`](../lean/ZjsonSpec.lean) names the core codec and
encoder laws.

The following boundaries remain explicit rather than hidden:

- The Zig compiler and generated machine code (the proof corpus checks the Zig
  source semantics and the source-level Z0 model; compiler correctness is
  external).
- The CPython interpreter, object layout, allocator, and libc/machine semantics.
- Remaining source-refinement walls recorded in the proof corpus (see
  `docs/CLOSURE.md`, `docs/PROOF-DAG.md`, and the proof records at the pinned
  revision).

The wheel is tested against Python's `json` module, orjson, and the zigolean
differential/conformance suites; that testing is supplementary to the Lean
specification, not a replacement for the trusted boundaries.

## Compatibility

The manylinux wheel is built for CPython 3.12 on x86-64 Linux and does not
link libpython, Lean, or any legacy C JSON parser. Other Python versions and
platforms require building the extension from the matching zigolean source.
