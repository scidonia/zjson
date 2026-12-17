#!/usr/bin/env bash
# The next-load check, driven from outside the module: build the kernel-checked
# declarations and the fixture-to-body check file, run the check file, and scan
# the owned path for `sorry` and `axiom` declarations. The same detector runs on
# two control files first, so a green run shows it would have matched. Exits
# nonzero at the first failure.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
cd "$root"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo '== build'
nix develop --offline -c lake build Zigolean.Lowering.Load.Basic Zigolean.Elab.Node \
  Zigolean.Surface.Fixtures Zigolean.Surface.Parser

echo '== check file'
nix develop --offline -c lake env lean Zigolean/Lowering/Load/checks/NextLoad.lean

# A `sorry` token is delimited by non-identifier characters; an `axiom` is a
# declaration whose first token it is, after an optional `private` or
# `protected`. The same detector runs on two control files first.
hygiene_pattern='(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom([^[:alnum:]_]|$)'
scan_lean() {
  grep -nHE "$hygiene_pattern" "$@" 2>/dev/null || true
}

echo '== hygiene'
hyg="$tmp/hygiene"
mkdir -p "$hyg"
printf '%s\n' 'theorem bad : True := by sorry' > "$hyg/control_sorry.lean"
printf '%s\n' 'axiom bad : False' > "$hyg/control_axiom.lean"
control="$(scan_lean "$hyg"/*.lean)"
control_lines="$(printf '%s\n' "$control" | grep -c . || true)"
if [ -z "$control" ] || [ "$control_lines" -ne 2 ]; then
  echo "hygiene: detector did not match both control files" >&2
  exit 1
fi
echo "hygiene: detector matched its $control_lines control lines"

mapfile -d '' lean_files < <(find Zigolean/Lowering/Load -name '*.lean' -type f -print0 | sort -z)
if [ "${#lean_files[@]}" -eq 0 ]; then
  echo "hygiene: no Lean files found under Zigolean/Lowering/Load" >&2
  exit 1
fi
hits="$(scan_lean "${lean_files[@]}")"
if [ -n "$hits" ]; then
  printf '%s\n' "$hits" >&2
  echo "hygiene: found sorry or axiom in Zigolean/Lowering/Load" >&2
  exit 1
fi
echo "hygiene: ${#lean_files[@]} files scanned, no sorry or axiom"

echo PASS
