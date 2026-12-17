#!/usr/bin/env bash
# The lowering's acceptance check, driven from outside it: the directory's
# scope and imports are pinned, the Lean driver asserts the structural
# promises on the parsed `LLVM.Function` values and the printed text, the
# owned Lean files are scanned for `sorry` and `axiom` declarations, and the
# printed module goes to LLVM's assembler and verifier. Exits nonzero at the
# first failure.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
cd "$root"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo '== scope'
if git rev-parse --git-dir >/dev/null 2>&1 && git rev-parse --verify -q f5388bf^{commit} >/dev/null; then
  changed="$(
    { git diff --name-only f5388bf --
      git status --porcelain -uall | awk '{ sub(/^.../, ""); i = index($0, " -> "); if (i) $0 = substr($0, i + 4); print }'
    } | sort -u
  )"
  outside="$(printf '%s\n' "$changed" | grep -v -e '^$' -e '^Zigolean/Lowering/Emit/' || true)"
  if [ -n "$outside" ]; then
    echo 'changes outside Zigolean/Lowering/Emit/:' >&2
    printf '%s\n' "$outside" >&2
    exit 1
  fi
else
  echo 'scope: no git metadata or base revision in this tree; the check is skipped'
fi

echo '== imports'
bad_import=0
while IFS= read -r file; do
  while IFS= read -r mod; do
    [ -n "$mod" ] || continue
    case "$mod" in
      Zigolean.Core.Basic|Zigolean.Lowering.Emit|Zigolean.Lowering.Emit.*|LeanLLVM.Syntax|LeanLLVM.Printer|LeanLLVM.Parser) ;;
      *)
        echo "$file: import outside the allowlist: $mod" >&2
        bad_import=1
        ;;
    esac
  done < <(sed -n 's/^import[[:space:]]\{1,\}//p' "$file")
done < <(find Zigolean/Lowering/Emit -name '*.lean' -type f | sort)
if [ "$bad_import" -ne 0 ]; then
  exit 1
fi

echo '== build'
nix develop --offline -c lake build Zigolean.Lowering.Emit.Function LeanLLVM.Printer LeanLLVM.Parser

echo '== contract'
nix develop --offline -c lake env lean --run Zigolean/Lowering/Emit/checks/contract.lean > "$tmp/contract.ll"
if [ ! -s "$tmp/contract.ll" ]; then
  echo 'the driver printed no IR' >&2
  exit 1
fi

# A `sorry` token is delimited by non-identifier characters; an `axiom` is a
# declaration whose first token it is, after an optional `private` or
# `protected`. The same detector runs on two control files first, so a green
# run shows it would have matched.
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
  echo 'hygiene: the detector did not match both control files' >&2
  printf '%s\n' "$control" >&2
  exit 1
fi
echo "hygiene: detector matched its $control_lines control lines"

mapfile -d '' lean_files < <(find Zigolean/Lowering/Emit -name '*.lean' -type f -print0 | sort -z)
if [ "${#lean_files[@]}" -eq 0 ]; then
  echo 'hygiene: no .lean files to scan' >&2
  exit 1
fi
hits="$(scan_lean "${lean_files[@]}")"
if [ -n "$hits" ]; then
  echo 'sorry or axiom in the owned Lean files:' >&2
  printf '%s\n' "$hits" >&2
  exit 1
fi
echo "hygiene: ${#lean_files[@]} files scanned, no sorry or axiom"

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
"$llvm_as" "$tmp/contract.ll" -o "$tmp/contract.bc"

echo "== verify with $llvm_opt"
"$llvm_opt" -passes=verify "$tmp/contract.bc" -o /dev/null

echo PASS
