#!/usr/bin/env python3
"""Fail if a given Lean source changed outside comments and string literals.

Compares the comment/string-stripped text at a base revision (default HEAD)
with the working file, so a comments/docstrings-only delta can be checked
mechanically.  Usage:

    comment_only.py [--base REV] PATH [PATH ...]

Prints `comment-only <path>` per unchanged (code-identical) file and exits 0;
prints a failure and exits 1 when a file's code text differs.
"""
import argparse
import subprocess
import sys


def strip_lean(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def head_source(base: str, path: str):
    try:
        return subprocess.run(
            ["git", "show", f"{base}:{path}"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout
    except subprocess.CalledProcessError:
        return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="HEAD")
    ap.add_argument("paths", nargs="+")
    args = ap.parse_args()

    failed = False
    for path in args.paths:
        old = head_source(args.base, path)
        if old is None:
            print(f"missing at {args.base}: {path}", file=sys.stderr)
            failed = True
            continue
        with open(path, "r", encoding="utf-8") as fh:
            new = fh.read()
        if strip_lean(old) == strip_lean(new):
            print(f"comment-only {path}")
        else:
            print(f"code-changed {path}", file=sys.stderr)
            failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
