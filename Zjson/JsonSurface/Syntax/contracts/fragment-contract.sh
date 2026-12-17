#!/usr/bin/env bash
# Behavior contract for the JSON fragment parser.
#
# Builds the library, runs the contract driver as a separate process, and
# compares its whole report byte-for-byte with the pinned block below. The
# expected block is a literal: it is not generated from the fixture arrays.
#
# Usage (from anywhere): bash Zigolean/JsonSurface/Syntax/contracts/fragment-contract.sh
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../.." && pwd)"
cd "$root" || exit 1

fail=0
fail_msg() {
  printf 'FAIL: %s\n' "$1" >&2
  fail=1
}

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cat >"$tmp/expected" <<'EXPECTED'
admit kernelHeader items=5 first=constDecl
admit writerStruct items=1 first=constDecl
admit configStruct items=1 first=constDecl
admit ctxStruct items=1 first=constDecl
admit isWs items=1 first=fnItem
admit numGrammar items=1 first=fnItem
admit walkBodyHeader items=1 first=fnItem
admit comptimeBranch items=1 first=fnItem
admit continueLoop items=1 first=fnItem
admit instanceContainer items=1 first=fnItem
admit matchedRoot items=2 first=constDecl
admit namedStructInit items=1 first=fnItem
admit scalarBranches items=1 first=fnItem
admit typesBeyondRows items=1 first=fnItem
admit nullCompare items=1 first=fnItem
admit sliceRange items=1 first=fnItem
admit callExpr items=1 first=fnItem
admit unaryOps items=1 first=fnItem
admit binaryOps items=1 first=fnItem
admit derefAssign items=1 first=fnItem
admit nestedBlockFixture items=1 first=fnItem
admit topVar items=1 first=varDecl
reject rejectEnum E_ENUM [0,4)
reject rejectUnion E_UNION [0,5)
reject rejectExport E_EXPORT [0,6)
reject rejectNoalias E_NOALIAS [5,12)
reject rejectFor E_FOR [14,17)
reject rejectBreak E_BREAK [14,19)
reject rejectContinue E_CONTINUE [14,22)
reject rejectTry E_TRY [14,17)
reject rejectSwitch E_SWITCH [14,20)
reject rejectCatch E_CATCH [26,31)
reject rejectOrelse E_ORELSE [26,32)
reject rejectDefer E_DEFER [14,19)
reject rejectErrdefer E_ERRDEFER [14,22)
reject rejectAlignCast E_ALIGNCAST [14,24)
reject rejectOptPtr E_OPT_PTR [8,10)
reject rejectOptSlice E_OPT_SLICE [8,10)
reject rejectOptType E_OPT_TYPE [8,9)
reject rejectFloat E_LITERAL [24,27)
reject rejectOperator E_OPERATOR [26,27)
reject rejectBuiltin E_BUILTIN [14,18)
reject rejectChain E_CHAIN [30,31)
census present=31 absent=16
EXPECTED

# 1. The library, including this driver, builds.
if ! nix develop --offline -c lake build; then
  printf 'FAIL: lake build failed\n' >&2
  exit 1
fi

# 2. The driver runs as a separate process. The redirects apply inside the
# dev shell, so the captured streams are the Lean process's own: the shell's
# flake-evaluation warning stays on this script's stderr, not the driver's.
nix develop --offline -c bash -c \
  'lake env lean --run Zigolean/JsonSurface/Syntax/contracts/ParseDriver.lean >"$0" 2>"$1"' \
  "$tmp/stdout" "$tmp/stderr"
status=$?
if [ "$status" -ne 0 ]; then
  fail_msg "driver exited $status"
fi

# 3. Its stderr is empty.
if [ -s "$tmp/stderr" ]; then
  fail_msg "driver wrote to stderr"
  printf '%s\n' '--- driver stderr ---' >&2
  cat "$tmp/stderr" >&2
fi

# 4. Its whole stdout equals the pinned report byte-for-byte.
if ! diff -u "$tmp/expected" "$tmp/stdout" >"$tmp/diff" 2>&1; then
  fail_msg "report does not equal the pinned block"
  cat "$tmp/diff" >&2
fi

# 5. The report has exactly 44 lines.
lines="$(wc -l <"$tmp/stdout")"
if [ "$lines" -ne 44 ]; then
  fail_msg "report has $lines lines, expected 44"
fi

# 6. The census line occurs exactly once and reads the pinned value.
census_count="$(grep -c -x 'census present=31 absent=16' "$tmp/stdout")"
if [ "$census_count" -ne 1 ]; then
  fail_msg "census line occurs $census_count times, expected 1"
fi

# 7. No line is a failure line.
if grep -n -E 'ERROR|UNEXPECTED_OK' "$tmp/stdout" >&2; then
  fail_msg "report contains a failure line"
fi

if [ "$fail" -ne 0 ]; then
  exit 1
fi
exit 0
