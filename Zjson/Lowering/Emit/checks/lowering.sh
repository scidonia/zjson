#!/usr/bin/env bash
# Build the lowering modules, print the demo module, and check the printed IR:
# it assembles, passes LLVM's verifier, and carries none of the forbidden
# tokens. The forbidden-token detector is exercised on a control file first, so
# a scanner that matched nothing could not pass for a clean module.
set -euo pipefail

root="$(git rev-parse --show-toplevel)"
cd "$root"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo '== build'
nix develop --offline -c lake build Zigolean.Lowering.Emit.Checks Zigolean.Lowering.Emit.Driver

echo '== print'
nix develop --offline -c lake env lean --run Zigolean/Lowering/Emit/Driver.lean > "$tmp/demo.ll"
if [ ! -s "$tmp/demo.ll" ]; then
  echo 'the driver printed no IR' >&2
  exit 1
fi

find_llvm() {
  local tool="$1" found
  if command -v "$tool" > /dev/null 2>&1; then
    command -v "$tool"
    return 0
  fi
  found="$(ls -d /nix/store/*-llvm-21.1.8/bin/"$tool" 2> /dev/null | head -n 1 || true)"
  if [ -z "$found" ]; then
    echo "cannot locate $tool" >&2
    return 1
  fi
  printf '%s\n' "$found"
}

llvm_as="$(find_llvm llvm-as)"
llvm_opt="$(find_llvm opt)"
echo "== assemble with $llvm_as"
"$llvm_as" "$tmp/demo.ll" -o "$tmp/demo.bc"

echo "== verify with $llvm_opt"
"$llvm_opt" -passes=verify "$tmp/demo.bc" -o /dev/null

echo '== forbidden tokens'
control="$tmp/control.ll"
printf 'getelementptr inbounds\n' > "$control"
if ! grep -q inbounds "$control"; then
  echo 'detector control failed: the control file does not match inbounds' >&2
  exit 1
fi
for token in inbounds nsw nuw noalias tbaa; do
  if grep -q -- "$token" "$tmp/demo.ll"; then
    echo "forbidden token '$token' in the printed module:" >&2
    grep -n -- "$token" "$tmp/demo.ll" >&2
    exit 1
  fi
done

echo PASS
