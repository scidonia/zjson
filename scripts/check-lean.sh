#!/usr/bin/env bash
# Check the zjson JSON codec and encoder laws in the pinned zigolean Lean project.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
ZIGOLEAN_ROOT=${ZIGOLEAN_ROOT:-"$ROOT/../zigolean"}
SPEC="$ROOT/lean/ZjsonSpec.lean"

if [ ! -d "$ZIGOLEAN_ROOT" ]; then
  echo "ZIGOLEAN_ROOT does not exist: $ZIGOLEAN_ROOT" >&2
  exit 1
fi

ZIGOLEAN_ROOT=$(CDPATH= cd -- "$ZIGOLEAN_ROOT" && pwd)

# A Nix flake input is a read-only store path; copy it to a writable directory
# so Lake can create .lake/build.
WORK=$ZIGOLEAN_ROOT
if [ ! -w "$ZIGOLEAN_ROOT" ]; then
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/zjson-zigolean.XXXXXX")
  trap 'chmod -R u+w "$WORK" 2>/dev/null || true; rm -rf "$WORK"' EXIT
  cp -a "$ZIGOLEAN_ROOT/." "$WORK/"
  chmod -R u+w "$WORK"
fi

cd "$WORK"

if [ -n "${ZIGOLEAN_LAKE_PACKAGES:-}" ] && command -v lake >/dev/null 2>&1; then
  lake build Zigolean.JsonCodec.Laws Zigolean.Python.DumpsLaws \
    Zigolean.Integration.ModelEndToEnd Zigolean.Integration.EndToEnd \
    Zigolean.Integration.Walls Zigolean.MemoryBridge.ShippedFaultFreedom
  lake env lean "$SPEC"
else
  nix develop -c bash -c '
    set -euo pipefail
    lake build Zigolean.JsonCodec.Laws Zigolean.Python.DumpsLaws \
    Zigolean.Integration.ModelEndToEnd Zigolean.Integration.EndToEnd \
    Zigolean.Integration.Walls Zigolean.MemoryBridge.ShippedFaultFreedom
    lake env lean "$1"
  ' _ "$SPEC"
fi
