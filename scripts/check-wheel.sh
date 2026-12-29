#!/usr/bin/env bash
# Install the latest built wheel in a throwaway venv and run the smoke check.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
PYTHON=${PYTHON:-python3.12}
WHEEL=${1:-"$(ls -t "$ROOT"/dist/scidonia_zjson-*.whl 2>/dev/null | head -n 1)"}

if [ -z "${WHEEL:-}" ] || [ ! -f "$WHEEL" ]; then
  echo "no wheel found; run scripts/build-wheel.sh first" >&2
  exit 1
fi

TMP=$(mktemp -d "${TMPDIR:-/tmp}/zjson-wheel-test.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

"$PYTHON" -m venv "$TMP/venv"
"$TMP/venv/bin/python" -m pip install --quiet --force-reinstall "$WHEEL"
"$TMP/venv/bin/python" "$ROOT/python/checks/smoke.py"
