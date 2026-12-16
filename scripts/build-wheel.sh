#!/usr/bin/env bash
# Build the zjson manylinux wheel from the pinned zigolean sources.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
export ZIGOLEAN_ROOT=${ZIGOLEAN_ROOT:-"$ROOT/../zigolean"}
PYTHON=${PYTHON:-python3.12}

if [ ! -d "$ZIGOLEAN_ROOT" ]; then
  echo "ZIGOLEAN_ROOT does not exist: $ZIGOLEAN_ROOT" >&2
  exit 1
fi

mkdir -p "$ROOT/dist"
cd "$ROOT"
exec "$PYTHON" -c '
import sys
sys.path.insert(0, "python")
import zjson_build_backend as backend
print(backend.build_wheel("dist"))
'
