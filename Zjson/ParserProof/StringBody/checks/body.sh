#!/usr/bin/env bash
# Native differential check for the string-body validator.
#
#   bash Zigolean/ParserProof/StringBody/checks/body.sh
#   bash Zigolean/ParserProof/StringBody/checks/body.sh --control
#
# Green mode verifies the pinned Lean-LLVM inputs against
# `Zigolean/Externs/checks/pins.tsv` in place (nothing is copied into the
# repository), builds the Lean row printer, emits the defined-body table,
# compiles `body.c` with the pinned `c_helpers.c`/`escape.c`, and runs the
# harness. It prints the toolchain record and `PASS`, and exits zero only when
# every row's C observation matches both the expected column and the Lean
# model's column.
#
# `--control` mutates one expected cell in a temporary copy of the table (row
# 9's `off`, 2 -> 3) and requires the harness to report `MISMATCH` and exit
# nonzero; a check that accepted the mutated table would be vacuous. The
# control run fails by design, so the green run is re-run separately.
#
# The pinned extraction comes from `source-verification/pin.env` when present
# (`LEAN_LLVM_SRC_DEFAULT`, default `/tmp/llvm-json`); `LEAN_LLVM_SRC`
# overrides it. `CC` overrides the compiler (clang is preferred).
set -uo pipefail

case "${1:-}" in
  --control) mode=control ;;
  "") mode=green ;;
  *) printf 'usage: %s [--control]\n' "$0" >&2; exit 2 ;;
esac

checks="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$checks/../../../.." && pwd)"
cd "$root" || exit 1

fail() { printf 'body: FAIL: %s\n' "$*" >&2; exit 1; }

pins="$root/Zigolean/Externs/checks/pins.tsv"
[ -f "$pins" ] || fail "missing $pins"
[ -f "$checks/body.c" ] || fail "missing $checks/body.c"

if [ -f "$root/source-verification/pin.env" ]; then
  # shellcheck disable=SC1091
  . "$root/source-verification/pin.env"
fi
src="${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}"
[ -d "$src" ] || fail "pinned Lean-LLVM extraction not found: $src (set LEAN_LLVM_SRC)"

# Verify every manifest row in place; a hash that disagrees is refused.
verify_pins() {
  local n=0 bad=0 want path got
  while IFS=$'\t' read -r want path; do
    [ -n "$want" ] || continue
    case "$want" in \#*) continue ;; esac
    n=$((n + 1))
    if [ ! -f "$src/$path" ]; then
      printf 'REJECT pin-mutated %s missing from %s\n' "$path" "$src" >&2
      bad=1
      continue
    fi
    got="$(sha256sum "$src/$path" | cut -d' ' -f1)"
    if [ "$got" != "$want" ]; then
      printf 'REJECT pin-mutated %s expected %s got %s\n' "$path" "$want" "$got" >&2
      bad=1
      continue
    fi
    printf 'pin ok: %s %s\n' "$path" "$want"
  done < "$pins"
  [ "$bad" -eq 0 ] || return 1
  printf 'pins %d/%d ok\n' "$n" "$n"
}

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cc_bin="${CC:-}"
if [ -z "$cc_bin" ]; then
  if command -v clang >/dev/null 2>&1; then
    cc_bin=clang
  elif command -v gcc >/dev/null 2>&1; then
    cc_bin=gcc
  else
    fail "no C compiler (clang, gcc, or CC)"
  fi
fi
command -v "$cc_bin" >/dev/null 2>&1 || fail "compiler not found: $cc_bin"
cflags=(-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I "$src/kernel/json")

verify_pins || fail "pinned inputs do not match pins.tsv"

printf 'lean: %s\n' "$(lean --version | head -n 1)"
printf 'compiler: %s\n' "$("$cc_bin" --version 2>&1 | head -n 1)"
printf 'compiler path: %s\n' "$(command -v "$cc_bin")"
printf 'target: %s\n' "${ZIG_TARGET:-$(uname -m)-linux-gnu}"
printf 'flags: %s\n' "${cflags[*]}"
printf 'source: %s\n' "$src"
printf 'pin commit: %s\n' "${LEAN_LLVM_COMMIT:-unknown}"
printf 'c_helpers sha256: %s\n' \
  "$(sha256sum "$src/kernel/json/zig/c_helpers.c" | cut -d' ' -f1)"

lake build Zigolean.ParserProof.StringBody.checks.Emit > "$tmp/build.log" 2>&1 || {
  cat "$tmp/build.log" >&2
  fail "Lean row printer did not build"
}

lake env lean --run Zigolean/ParserProof/StringBody/checks/Emit.lean > "$tmp/model.tsv" ||
  fail "Lean row printer failed"
[ -s "$tmp/model.tsv" ] || fail "the row printer printed nothing"

"$cc_bin" "${cflags[@]}" -o "$tmp/body" "$checks/body.c" \
  "$src/kernel/json/zig/c_helpers.c" "$src/kernel/json/escape.c" \
  > "$tmp/cc.log" 2>&1 || {
  cat "$tmp/cc.log" >&2
  fail "C build failed"
}
if [ -s "$tmp/cc.log" ]; then cat "$tmp/cc.log"; fi

if [ "$mode" = control ]; then
  # Row 9 (`bad_escape`) expects `off = 2`; the control changes the expected
  # cell to 3 in a temporary copy, so the harness must reject the row.
  awk -F'\t' -v OFS='\t' 'NR == 9 { $8 = "3" } { print }' \
    "$tmp/model.tsv" > "$tmp/control.tsv"
  grep -q '^bad_escape	' "$tmp/control.tsv" || fail "control table lost row 9"
  if "$tmp/body" "$tmp/control.tsv" > "$tmp/control.log" 2>&1; then
    cat "$tmp/control.log"
    fail "mismatch control was accepted (harness exited zero)"
  fi
  cat "$tmp/control.log"
  grep -q '^MISMATCH bad_escape off ' "$tmp/control.log" ||
    fail "control did not report MISMATCH bad_escape off"
  printf 'control: mismatch rejected\n'
  exit 1
fi

"$tmp/body" "$tmp/model.tsv" || fail "native differential rows disagree"
printf 'PASS\n'
