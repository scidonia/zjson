#!/usr/bin/env bash
# Check the zjson-owned Lean proof corpus from the zjson root.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
SPEC="$ROOT/lean/ZjsonSpec.lean"
MODULES=(
  Zjson.JsonCodec.Laws
  Zjson.Python.DumpsLaws
  Zjson.Integration.ModelEndToEnd
  Zjson.Integration.EndToEnd
  Zjson.Integration.Walls
  Zjson.MemoryBridge.ShippedFaultFreedom
  Zjson.Integration.ShippedMemorySafety
  Zjson.Integration.FinalNorthStar
  Zjson.Integration.Performance
  Zjson.Integration.Checks
)

# A Nix flake input is a read-only store path; copy the zjson project to a
# writable directory so Lake can create .lake/build.
WORK=$ROOT
if [ ! -w "$ROOT" ]; then
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/zjson-lean.XXXXXX")
  trap 'chmod -R u+w "$WORK" 2>/dev/null || true; rm -rf "$WORK"' EXIT
  cp -a "$ROOT/." "$WORK/"
  chmod -R u+w "$WORK"
fi

cd "$WORK"

if command -v lake >/dev/null 2>&1; then
  lake build "${MODULES[@]}"
  lake env lean "$SPEC"
else
  nix develop -c bash -c '
    set -euo pipefail
    lake build "$@"
    lake env lean lean/ZjsonSpec.lean
  ' _ "${MODULES[@]}"
fi
