#!/usr/bin/env bash
# The repository-only end-to-end verifier accepts the recorded V2 measurement
# record, and refuses a copy whose summary reports the end-to-end gate as
# `pass` while one document's ratio exceeds the declared 1,100,000 ppm
# threshold.
#
#   bash Zigolean/ReleaseFast/Benchmark/contracts/e2e-record-check.sh
#
# The scenario reads the tracked record and the verifier; it writes only to a
# temporary directory and needs no network, Lean, Zig or capture.
#
# Exit: 0 every expectation held; 1 one did not.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
bench=$(cd "$here/.." && pwd)
verifier=$bench/checks/verify-e2e.sh
exp=$bench/expected-v2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/e2e-record-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() { printf 'e2e-record-check: %s\n' "$*" >&2; exit 1; }

[ -f "$verifier" ] || fail "missing checks/verify-e2e.sh"
[ -d "$exp" ] || fail "missing expected-v2/"

# --- one document above the threshold behind a passing gate ----------------
#
# The recorded process block reports every document within 1.10 and the
# end-to-end gate `pass`.  Copying it and raising one DOC row's ppm above
# 1,100,000 while leaving the gate result alone makes the summary claim a
# result its own rows contradict; the verifier must derive that and refuse.

mkdir -p "$tmp/mutated"
cp -a "$exp/." "$tmp/mutated/"
awk 'BEGIN { FS = OFS = "\t"; done = 0 }
    $1 == "MODE" { mode = $2 }
    $1 == "DOC" && mode == "process" && !done {
        $3 = 1150000
        done = 1
    }
    { print }
    END { if (!done) exit 1 }' "$tmp/mutated/summary.tsv" > "$tmp/mutated/summary.tsv.new" ||
    fail "could not raise a process DOC ratio in the copied summary"
mv "$tmp/mutated/summary.tsv.new" "$tmp/mutated/summary.tsv"
grep -q $'^DOC\tapi-64k.json\t1150000\t' "$tmp/mutated/summary.tsv" ||
    fail "the copied summary does not carry the raised api-64k.json ratio"
awk -F'\t' '
    $1 == "AGG" && $2 == "process" {
        for (i = 2; i <= NF; i++) if ($i == "e2e=pass") pass = 1
    }
    END { exit !pass }' "$tmp/mutated/summary.tsv" ||
    fail "the copied summary does not leave the end-to-end gate as pass"

set +e
mutated_err=$(bash "$verifier" --expected "$tmp/mutated" 2>&1 >/dev/null)
mutated_rc=$?
set -e
[ "$mutated_rc" -ne 0 ] ||
    fail "the verifier accepted a summary whose gate passes while api-64k.json is above 1.10"
printf '%s\n' "$mutated_err" |
    grep -qF 'process DOC api-64k.json within10=1 disagrees with ppm=1150000' ||
    fail "the verifier refused the raised ratio without naming the gate derivation on stderr"

# --- the recorded record is accepted and prints both gate results ----------

set +e
recorded=$(bash "$verifier" 2>"$tmp/recorded.err")
recorded_rc=$?
set -e
[ "$recorded_rc" -eq 0 ] ||
    fail "the verifier refused the recorded record (exit $recorded_rc): $(tail -5 "$tmp/recorded.err" | paste -sd ' ' -)"
printf '%s\n' "$recorded" | grep -q 'process gate pass' ||
    fail "the recorded run does not print the end-to-end gate result"
printf '%s\n' "$recorded" | grep -q 'walk gate pass' ||
    fail "the recorded run does not print the walk gate result"

# --- an unmodified copy at another path is accepted ------------------------

mkdir -p "$tmp/recorded"
cp -a "$exp/." "$tmp/recorded/"
set +e
copy_err=$(bash "$verifier" --expected "$tmp/recorded" 2>&1 >/dev/null)
copy_rc=$?
set -e
[ "$copy_rc" -eq 0 ] ||
    fail "the verifier refused an unmodified copy at another path (exit $copy_rc): $(printf '%s' "$copy_err" | tail -5 | paste -sd ' ' -)"

printf 'e2e-record-check: ok; mutated summary refused, recorded record and no-op copy accepted\n'
