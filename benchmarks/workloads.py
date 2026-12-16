"""Deterministic benchmark workloads for zjson.

The loads corpus is generated from literals and loops only; the dumps corpus
uses literal values and fixed loops.  Real JSON documents can be supplied
separately with ``--real-dir``; no network access is performed.
"""
from __future__ import annotations

import datetime as _dt
import enum
import uuid
from dataclasses import dataclass
from typing import Any


def _nested(depth: int) -> Any:
    value: Any = {"leaf": [0, 1, 2]}
    for level in range(depth):
        if level % 2 == 0:
            value = {"level": level, "items": [value, level]}
        else:
            value = [value, {"level": level}]
    return value


def _flat_ints() -> bytes:
    return b"[" + b",".join(str(i).encode() for i in range(100_000)) + b"]"


def _wide_object() -> bytes:
    return b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(20_000)) + b"}"


def _string_heavy() -> bytes:
    return b"[" + b",".join(b'"s\\u00e9%d\\t\\n"' % i for i in range(20_000)) + b"]"


def _escaped_strings() -> bytes:
    item = b'"a\\"b\\\\c\\/d\\u00e9\\ud83d\\ude00\\u0000"'
    return b"[" + b",".join([item] * 12_000) + b"]"


def _repeated_keys() -> bytes:
    return b"{" + b",".join(b'"k%d":%d' % (i % 100, i) for i in range(20_000)) + b"}"


def loads_synthetic() -> list[tuple[str, bytes]]:
    return [
        ("flat-ints", _flat_ints()),
        ("wide-object", _wide_object()),
        ("string-heavy", _string_heavy()),
        ("escaped-strings", _escaped_strings()),
        ("repeated-keys", _repeated_keys()),
        ("nested-objects", _json_bytes(_nested(60))),
    ]


def _json_bytes(value: Any) -> bytes:
    # Only used for a literal nested value; stdlib json would be a benchmark
    # target, so keep generation independent of the measured modules.
    import json

    return json.dumps(value, separators=(",", ":")).encode()


class _Colour(enum.Enum):
    RED = 1
    BLUE = "blue"


class _Number(enum.IntEnum):
    TWO = 2


class _Word(enum.StrEnum):
    ALPHA = "alpha"


@dataclass
class _Point:
    x: int
    y: int = 0


@dataclass(slots=True)
class _SlotPoint:
    x: int
    y: int


class _Thing:
    def __init__(self, name: str) -> None:
        self.name = name


def _thing_default(value: Any) -> Any:
    if isinstance(value, _Thing):
        return {"thing": value.name}
    raise TypeError("no default")


def _records() -> list[dict[str, Any]]:
    return [
        {
            "id": i,
            "name": "record-%d" % i,
            "tags": ["alpha", "beta", "gamma"],
            "score": i * 0.25,
        }
        for i in range(5_000)
    ]


def dumps_plain() -> list[tuple[str, Any]]:
    return [
        ("small", {"a": 1, "b": [True, None, "x"]}),
        ("nested", _nested(60)),
        ("wide", {f"k{i}": i for i in range(20_000)}),
        ("large-array", list(range(100_000))),
        ("unicode-text", ["sé\t\n" + str(i) for i in range(5_000)]),
        ("records", _records()),
    ]


def dumps_adapters() -> list[tuple[str, Any, Any]]:
    """Return (name, value, default) rows; default is None when unused."""
    aware = _dt.datetime(2026, 1, 2, 3, 4, 5, tzinfo=_dt.timezone.utc)
    return [
        ("datetime-aware", [aware] * 5_000, None),
        ("date", [_dt.date(2026, 1, 2)] * 5_000, None),
        ("uuid", [uuid.UUID(int=i) for i in range(5_000)], None),
        ("int-enum", [_Number.TWO] * 5_000, None),
        ("str-enum", [_Word.ALPHA] * 5_000, None),
        ("dataclass", [_Point(i, i + 1) for i in range(5_000)], None),
        ("dataclass-slots", [_SlotPoint(i, i + 1) for i in range(5_000)], None),
        ("default", [_Thing("t")] * 5_000, _thing_default),
    ]


def dumps_options() -> list[tuple[str, Any, tuple[str, ...]]]:
    nested = _nested(20)
    wide = {f"k{i}": i for i in range(5_000)}
    records = _records()[:2_000]
    return [
        ("nested-indent", nested, ("OPT_INDENT_2",)),
        ("wide-sort", wide, ("OPT_SORT_KEYS",)),
        ("records-newline", records, ("OPT_APPEND_NEWLINE",)),
        ("records-indent-sort-newline", records, ("OPT_INDENT_2", "OPT_SORT_KEYS", "OPT_APPEND_NEWLINE")),
        ("int-keys-nonstr", {str(i): i for i in range(2_000)}, ("OPT_NON_STR_KEYS",)),
        ("strict-large-array", list(range(100_000)), ("OPT_STRICT_INTEGER",)),
    ]


def load_real(real_dir: str | None) -> list[tuple[str, bytes]]:
    if not real_dir:
        return []
    from pathlib import Path

    root = Path(real_dir)
    names = [
        ("nyc311", "nyc311-50k.json"),
        ("gharchive", "gh-50k.json"),
        ("usgs-geojson", "usgs-month.geojson"),
    ]
    rows = []
    for name, filename in names:
        path = root / filename
        if path.is_file():
            rows.append((name, path.read_bytes()))
    return rows
