#!/usr/bin/env python3
"""Benchmark zjson against orjson and the Python standard library.

All measurements are paired same-process timings over identical values/bytes;
the script only reports observations and writes a JSON result file.  Run it
inside a pinned remote environment (see benchmarks/README.md); it performs no
network access.
"""
from __future__ import annotations

import argparse
import gc
import hashlib
import json
import os
import platform
import statistics
import sys
import time
from pathlib import Path
from typing import Callable, Any

import zjson
import orjson

try:
    from . import workloads
except ImportError:  # direct script execution
    import workloads  # type: ignore


def _cpu_model() -> str:
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


def _sha256(path: str | None) -> str | None:
    if not path:
        return None
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _median_ns(fn: Callable[[], Any], reps: int) -> int:
    # Warm up, then time without GC interference.
    fn()
    samples: list[int] = []
    for _ in range(reps):
        gc.disable()
        try:
            t0 = time.perf_counter_ns()
            fn()
            t1 = time.perf_counter_ns()
        finally:
            gc.enable()
        samples.append(t1 - t0)
    return int(statistics.median(samples))


def _paired_median(funcs: dict[str, Callable[[], Any]], reps: int) -> dict[str, int]:
    """Warm each implementation, then take paired medians in alternating order."""
    for fn in funcs.values():
        fn()
    samples: dict[str, list[int]] = {name: [] for name in funcs}
    names = list(funcs)
    for r in range(reps):
        order = names if r % 2 == 0 else list(reversed(names))
        for name in order:
            gc.disable()
            try:
                t0 = time.perf_counter_ns()
                funcs[name]()
                t1 = time.perf_counter_ns()
            finally:
                gc.enable()
            samples[name].append(t1 - t0)
    return {name: int(statistics.median(v)) for name, v in samples.items()}


def _mbps(nbytes: int, ns: int) -> float:
    return (nbytes / 1_000_000.0) / (ns / 1_000_000_000.0) if ns else 0.0


def bench_loads(real_dir: str | None, reps: int) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    docs = workloads.loads_synthetic() + workloads.load_real(real_dir)
    for name, doc in docs:
        funcs = {
            "zjson": lambda d=doc: zjson.loads(d),
            "orjson": lambda d=doc: orjson.loads(d),
            "stdlib": lambda d=doc: json.loads(d),
        }
        ns = _paired_median(funcs, reps)
        n = len(doc)
        rows.append(
            {
                "name": name,
                "bytes": n,
                "zjson_ns": ns["zjson"],
                "orjson_ns": ns["orjson"],
                "stdlib_ns": ns["stdlib"],
                "zjson_mb_s": round(_mbps(n, ns["zjson"]), 1),
                "orjson_mb_s": round(_mbps(n, ns["orjson"]), 1),
                "stdlib_mb_s": round(_mbps(n, ns["stdlib"]), 1),
                "orjson_time_ratio": round(ns["zjson"] / ns["orjson"], 4),
                "stdlib_time_ratio": round(ns["zjson"] / ns["stdlib"], 4),
            }
        )
    return rows


def _options(mod: Any, names: tuple[str, ...]) -> int:
    value = 0
    for name in names:
        value |= getattr(mod, name)
    return value


def _stdlib_dump_kwargs(names: tuple[str, ...]) -> dict[str, Any]:
    kwargs: dict[str, Any] = {}
    if "OPT_INDENT_2" in names:
        kwargs["indent"] = 2
    if "OPT_SORT_KEYS" in names:
        kwargs["sort_keys"] = True
    return kwargs


def bench_dumps(reps: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    plain: list[dict[str, Any]] = []
    adapters: list[dict[str, Any]] = []
    options: list[dict[str, Any]] = []

    for name, value in workloads.dumps_plain():
        funcs = {
            "zjson": lambda v=value: zjson.dumps(v),
            "orjson": lambda v=value: orjson.dumps(v),
            "stdlib": lambda v=value: json.dumps(v, separators=(",", ":")).encode(),
        }
        ns = _paired_median(funcs, reps)
        zbytes = len(zjson.dumps(value))
        obytes = len(orjson.dumps(value))
        plain.append(
            {
                "name": name,
                "zjson_ns": ns["zjson"],
                "orjson_ns": ns["orjson"],
                "stdlib_ns": ns["stdlib"],
                "zjson_bytes": zbytes,
                "orjson_bytes": obytes,
                "orjson_time_ratio": round(ns["zjson"] / ns["orjson"], 4),
                "stdlib_time_ratio": round(ns["zjson"] / ns["stdlib"], 4),
            }
        )

    for name, value, default in workloads.dumps_adapters():
        if default is None:
            funcs = {
                "zjson": lambda v=value: zjson.dumps(v),
                "orjson": lambda v=value: orjson.dumps(v),
            }
        else:
            funcs = {
                "zjson": lambda v=value, d=default: zjson.dumps(v, default=d),
                "orjson": lambda v=value, d=default: orjson.dumps(v, default=d),
            }
        ns = _paired_median(funcs, reps)
        zbytes = len(funcs["zjson"]())
        obytes = len(funcs["orjson"]())
        adapters.append(
            {
                "name": name,
                "zjson_ns": ns["zjson"],
                "orjson_ns": ns["orjson"],
                "zjson_bytes": zbytes,
                "orjson_bytes": obytes,
                "orjson_time_ratio": round(ns["zjson"] / ns["orjson"], 4),
            }
        )

    for name, value, opt_names in workloads.dumps_options():
        zopt = _options(zjson, opt_names)
        oopt = _options(orjson, opt_names)
        funcs = {
            "zjson": lambda v=value, o=zopt: zjson.dumps(v, option=o),
            "orjson": lambda v=value, o=oopt: orjson.dumps(v, option=o),
        }
        ns = _paired_median(funcs, reps)
        zbytes = len(funcs["zjson"]())
        obytes = len(funcs["orjson"]())
        options.append(
            {
                "name": name,
                "zjson_ns": ns["zjson"],
                "orjson_ns": ns["orjson"],
                "zjson_bytes": zbytes,
                "orjson_bytes": obytes,
                "orjson_time_ratio": round(ns["zjson"] / ns["orjson"], 4),
            }
        )
    return plain, adapters, options


def _print_table(title: str, rows: list[dict[str, Any]], has_stdlib: bool = False) -> None:
    print(f"\n## {title}\n")
    if rows and "bytes" in rows[0]:
        print("| workload | bytes | zjson MB/s | orjson MB/s | stdlib MB/s | zjson/orjson | zjson/stdlib |")
        print("|---|---:|---:|---:|---:|---:|---:|")
        for r in rows:
            print(
                f"| {r['name']} | {r['bytes']} | {r['zjson_mb_s']} | {r['orjson_mb_s']} | "
                f"{r['stdlib_mb_s']} | {r['orjson_time_ratio']} | {r['stdlib_time_ratio']} |"
            )
    else:
        print("| workload | zjson ns | orjson ns | stdlib ns | zjson bytes | orjson bytes | zjson/orjson |")
        print("|---|---:|---:|---:|---:|---:|---:|")
        for r in rows:
            std = r.get("stdlib_ns", "")
            print(
                f"| {r['name']} | {r['zjson_ns']} | {r['orjson_ns']} | {std} | "
                f"{r['zjson_bytes']} | {r['orjson_bytes']} | {r['orjson_time_ratio']} |"
            )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--real-dir", default=None, help="directory with nyc311-50k.json, gh-50k.json, usgs-month.geojson")
    parser.add_argument("--reps", type=int, default=7)
    parser.add_argument("--out", default=None)
    parser.add_argument("--wheel", default=None, help="wheel path used for this run")
    parser.add_argument("--commit", default=None, help="source commit of this run")
    args = parser.parse_args()

    loads = bench_loads(args.real_dir, args.reps)
    dplain, dadapt, doptions = bench_dumps(args.reps)

    result = {
        "meta": {
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu": _cpu_model(),
            "orjson_version": orjson.__version__,
            "zjson_module": zjson.__file__,
            "reps": args.reps,
            "wheel": args.wheel,
            "wheel_sha256": _sha256(args.wheel),
            "commit": args.commit,
            "real_dir": args.real_dir,
        },
        "loads": loads,
        "dumps_plain": dplain,
        "dumps_adapters": dadapt,
        "dumps_options": doptions,
    }
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(result, indent=2) + "\n")

    _print_table("loads", loads, has_stdlib=True)
    _print_table("dumps: plain", dplain, has_stdlib=True)
    _print_table("dumps: adapters", dadapt)
    _print_table("dumps: options", doptions)


if __name__ == "__main__":
    main()
