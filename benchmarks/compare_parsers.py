#!/usr/bin/env python3
"""Benchmark zjson against other fast Python JSON parsers.

Measures paired, same-process medians for the six synthetic ``loads``
documents and six plain ``dumps`` values from :mod:`workloads`:

* ``loads``: zjson, orjson, msgspec, pysimdjson, ujson, python-rapidjson,
  and the standard library ``json``;
* ``dumps``: zjson, orjson, msgspec, ujson, python-rapidjson, and standard
  library ``json`` (simdjson exposes no dumps implementation).

Requires ``zjson`` (scidonia-zjson), ``orjson``, ``msgspec``, ``ujson``,
``python-rapidjson``, and ``pysimdjson`` in the interpreter running this
script.  The script writes only the requested JSON file and performs no
network access.
"""

from __future__ import annotations

import argparse
import gc
import importlib.metadata
import json
import math
import os
import platform
import statistics
import sys
import time
from pathlib import Path

try:
    from . import workloads
except ImportError:  # direct script execution
    import workloads  # type: ignore

import json as stdlib_json
import msgspec
import orjson
import rapidjson
import simdjson
import ujson
import zjson


def _versions() -> dict[str, str]:
    def version(dist: str) -> str:
        try:
            return importlib.metadata.version(dist)
        except importlib.metadata.PackageNotFoundError:
            return "unknown"

    return {
        "zjson": version("scidonia-zjson"),
        "orjson": version("orjson"),
        "msgspec": version("msgspec"),
        "pysimdjson": version("pysimdjson"),
        "simdjson_library": simdjson.VERSION,
        "ujson": version("ujson"),
        "python_rapidjson": version("python-rapidjson"),
        "stdlib_json": sys.version.split()[0],
    }


def _paired_median(funcs: dict[str, object], reps: int) -> dict[str, int]:
    """Warm each implementation, then take paired medians in alternating order."""
    for fn in funcs.values():
        fn()  # type: ignore[operator]
    samples: dict[str, list[int]] = {name: [] for name in funcs}
    names = list(funcs)
    for r in range(reps):
        order = names if r % 2 == 0 else list(reversed(names))
        for name in order:
            gc.disable()
            try:
                t0 = time.perf_counter_ns()
                funcs[name]()  # type: ignore[operator]
                t1 = time.perf_counter_ns()
            finally:
                gc.enable()
            samples[name].append(t1 - t0)
    return {name: int(statistics.median(v)) for name, v in samples.items()}


def _mbps(nbytes: int, ns: int) -> float:
    return round((nbytes / 1_000_000.0) / (ns / 1_000_000_000.0), 2) if ns else 0.0


def _geomean(values: list[float]) -> float:
    return round(math.exp(sum(math.log(v) for v in values) / len(values)), 2)


def _load_functions() -> dict[str, object]:
    simdjson_parser = simdjson.Parser()
    return {
        "zjson": zjson.loads,
        "orjson": orjson.loads,
        "msgspec": msgspec.json.decode,
        "pysimdjson": lambda data: simdjson_parser.parse(data, True),
        "ujson": ujson.loads,
        "python-rapidjson": rapidjson.loads,
        "stdlib json": stdlib_json.loads,
    }


def _dump_functions() -> dict[str, object]:
    return {
        "zjson": zjson.dumps,
        "orjson": orjson.dumps,
        "msgspec": msgspec.json.encode,
        "ujson": lambda value: ujson.dumps(value).encode(),
        "python-rapidjson": lambda value: rapidjson.dumps(value).encode(),
        "stdlib json": lambda value: stdlib_json.dumps(value, separators=(",", ":")).encode(),
    }


def benchmark(reps: int) -> dict[str, object]:
    loads_funcs = _load_functions()
    loads_rows = []
    for name, doc in workloads.loads_synthetic():
        funcs = {lib: (lambda f=fn, d=doc: f(d)) for lib, fn in loads_funcs.items()}
        ns = _paired_median(funcs, reps)
        row: dict[str, object] = {"workload": name, "bytes": len(doc)}
        for lib, t in ns.items():
            row[lib] = {"ns": t, "mb_s": _mbps(len(doc), t)}
        loads_rows.append(row)

    dumps_funcs = _dump_functions()
    dumps_rows = []
    for name, value in workloads.dumps_plain():
        sizes = {lib: len(fn(value)) for lib, fn in dumps_funcs.items()}  # type: ignore[operator]
        funcs = {lib: (lambda f=fn, v=value: f(v)) for lib, fn in dumps_funcs.items()}
        ns = _paired_median(funcs, reps)
        row = {"workload": name, "bytes": sizes}
        for lib, t in ns.items():
            row[lib] = {"ns": t, "mb_s": _mbps(sizes[lib], t)}
        dumps_rows.append(row)

    summary = {
        "loads": {
            lib: {"geomean_mb_s": _geomean([row[lib]["mb_s"] for row in loads_rows])}
            for lib in loads_funcs
        },
        "dumps": {
            lib: {"geomean_mb_s": _geomean([row[lib]["mb_s"] for row in dumps_rows])}
            for lib in dumps_funcs
        },
    }
    return {
        "date": "2026-12-29",
        "host": {
            "cpu": _cpu_model(),
            "cpus": os.cpu_count(),
            "affinity": sorted(os.sched_getaffinity(0)),
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "glibc": platform.libc_ver()[1],
            "os": platform.system() + " " + platform.release() + " " + platform.machine(),
        },
        "versions": _versions(),
        "method": (
            f"{reps} paired median samples, warmup, GC disabled during timing, same process, "
            "6 synthetic loads and 6 plain dumps; str-returning dumps include UTF-8 encode; "
            "pysimdjson uses Parser.parse(s, True)"
        ),
        "loads": loads_rows,
        "dumps": dumps_rows,
        "summary": summary,
    }


def _cpu_model() -> str:
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reps", type=int, default=7, help="paired repetitions per workload")
    parser.add_argument("--out", required=True, help="JSON result file to write")
    args = parser.parse_args()
    result = benchmark(args.reps)
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()
