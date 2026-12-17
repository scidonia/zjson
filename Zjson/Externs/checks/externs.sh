#!/usr/bin/env bash
# Native check for the five linked C helpers and their contracts.
#
# Run from the repository root:
#
#   bash Zigolean/Externs/checks/externs.sh
#   bash Zigolean/Externs/checks/externs.sh --control
#
# Green mode verifies every row of `checks/pins.tsv` against the pinned
# Lean-LLVM extraction, compiles `harness.c` with the pinned `c_helpers.c` and
# `escape.c` in place (nothing is copied into the repository), runs the case
# suite, and then exercises both controls: the harness's deliberately wrong
# escaped string_body form must be reported as a MISMATCH, and a manifest with
# one sha256 mutated must be refused.  It prints `PASS` and exits zero only
# when the suite is green and both controls reject.
#
# `--control` runs only the two controls and prints `PASS control`.
#
# The pinned tree comes from `source-verification/pin.env` when present
# (`LEAN_LLVM_SRC_DEFAULT`, default `/tmp/llvm-json`); `LEAN_LLVM_SRC`
# overrides it.  `CC` overrides the compiler (clang is preferred).
set -uo pipefail

mode=green
case "${1:-}" in
  --control) mode=control ;;
  "") ;;
  *) printf 'usage: %s [--control]\n' "$0" >&2; exit 2 ;;
esac

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$root" || exit 1

checks="$root/Zigolean/Externs/checks"
pins="$checks/pins.tsv"
harness_src="$checks/harness.c"

fail() {
  printf 'externs: FAIL: %s\n' "$*" >&2
  exit 1
}

[ -f "$pins" ] || fail "missing $pins"
[ -f "$harness_src" ] || fail "missing $harness_src"

if [ -f "$root/source-verification/pin.env" ]; then
  # shellcheck disable=SC1091
  . "$root/source-verification/pin.env"
fi
src="${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}"
[ -d "$src" ] || fail "pinned Lean-LLVM extraction not found: $src"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# Verify every row in place against the pinned extraction.  A manifest whose
# hash disagrees is refused with `REJECT pin-mutated`; the function's exit
# status is the verdict.
verify_pins() {
  local file="$1" n=0 bad=0 want path got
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
  done < "$file"
  [ "$bad" -eq 0 ] || return 1
  printf 'pins %d/%d ok\n' "$n" "$n"
  return 0
}

# When the Lean pin record exists, every path and sha256 literal of the
# manifest must appear in it; the two cannot drift.  Before it is created the
# cross-check is reported as pending and the rest of the check still runs.
cross_check_basic() {
  local basic="$root/Zigolean/Externs/Basic.lean" n=0 missing=0 want path
  if [ ! -f "$basic" ]; then
    printf 'cross-check Basic.lean: pending (Zigolean/Externs/Basic.lean not present)\n'
    return 0
  fi
  while IFS=$'\t' read -r want path; do
    [ -n "$want" ] || continue
    case "$want" in \#*) continue ;; esac
    n=$((n + 1))
    if ! grep -qF -- "$want" "$basic"; then
      printf 'externs: Basic.lean lacks pin sha256 %s (%s)\n' "$want" "$path" >&2
      missing=1
    fi
    if ! grep -qF -- "$path" "$basic"; then
      printf 'externs: Basic.lean lacks pin path %s\n' "$path" >&2
      missing=1
    fi
  done < "$pins"
  [ "$missing" -eq 0 ] || return 1
  printf 'cross-check Basic.lean: %d/%d rows present\n' "$n" "$n"
  return 0
}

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
cc_version="$("$cc_bin" --version 2>&1 | head -n 1)"

cflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$src/kernel/json")

printf 'compiler: %s\n' "$cc_version"
printf 'compiler path: %s\n' "$(command -v "$cc_bin")"
printf 'target: %s\n' "${ZIG_TARGET:-$(uname -m)-linux-gnu}"
printf 'mode: %s\n' "$mode"
printf 'flags: %s\n' "${cflags[*]}"
printf 'source: %s\n' "$src"
printf 'pin commit: %s\n' "${LEAN_LLVM_COMMIT:-unknown}"

# Build in a temporary directory, straight from the pinned sources.  No pinned
# file is copied into the repository.
build_harness() {
  if ! "$cc_bin" "${cflags[@]}" -o "$tmp/harness" \
      "$harness_src" "$src/kernel/json/zig/c_helpers.c" \
      "$src/kernel/json/escape.c" > "$tmp/build.log" 2>&1; then
    cat "$tmp/build.log" >&2
    fail "C build failed"
  fi
  if [ -s "$tmp/build.log" ]; then
    cat "$tmp/build.log"
  fi
}

run_green() {
  "$tmp/harness" || fail "native case suite report failed assertions"
}

run_mismatch_control() {
  if "$tmp/harness" --control > "$tmp/control.log" 2>&1; then
    cat "$tmp/control.log"
    fail "mismatch control was accepted (harness exited zero)"
  fi
  cat "$tmp/control.log"
  grep -q '^MISMATCH string_body/escaped ' "$tmp/control.log" ||
    fail "mismatch control did not report MISMATCH string_body/escaped"
  printf 'control: mismatch rejected\n'
}

run_pin_control() {
  awk -F'\t' 'BEGIN { done = 0 }
    /^#/ { print; next }
    { if (!done) {
        printf "0000000000000000000000000000000000000000000000000000000000000000\t%s\n", $2;
        done = 1
      } else print }' "$pins" > "$tmp/pins.mutated"
  if verify_pins "$tmp/pins.mutated" > "$tmp/pin-control.log" 2>&1; then
    cat "$tmp/pin-control.log"
    fail "pin control: mutated manifest was accepted"
  fi
  grep -q 'REJECT pin-mutated' "$tmp/pin-control.log" ||
    fail "pin control did not report REJECT pin-mutated"
  printf 'REJECT pin-mutated\n'
}

verify_pins "$pins" || fail "pinned inputs do not match pins.tsv"
cross_check_basic || fail "pins.tsv disagrees with Basic.lean"
build_harness

if [ "$mode" = control ]; then
  run_mismatch_control
  run_pin_control
  printf 'PASS control\n'
  exit 0
fi

run_green
run_mismatch_control
run_pin_control
printf 'PASS\n'
