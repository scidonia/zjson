#!/usr/bin/env bash
# A clean differential run builds the pinned staging and the stock Zig walk,
# compares them with the Lean model over the tracked corpus, and reports the
# comparison summary and entry-arm coverage the record pins.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/clean-run.sh
#
# The run writes only to a temporary work directory; it never writes
# expected/. The counts in the summary are derived from
# expected/comparisons.tsv, and the arm vocabulary and per-case uniqueness are
# derived from the observed native stream and the tracked case table.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
table=$d/cases.tsv
pins=$d/expected/comparisons.tsv
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-clean-run.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'clean-run: %s\n' "$*" >&2; exit 1; }

if ! R6_OUT=$out bash "$d/run.sh"; then
  fail "the differential run did not complete"
fi

agree=$(awk -F'\t' '!/^#/ && NF && $2 == "agree"' "$pins" | wc -l)
divergences=$(awk -F'\t' '!/^#/ && NF && $2 == "named-divergence"' "$pins" | wc -l)
staged=$(awk -F'\t' '!/^#/ && NF && $2 == "stage-only"' "$pins" | wc -l)
want="compare: $agree agree, $divergences divergences pinned, $staged stage-only"
got=$(grep '^compare:' "$out/compare.txt" | tail -n1)
[ "$got" = "$want" ] || fail "compare summary is '$got', want '$want'"

observed=$(awk -F'\t' -v table="$table" '
  BEGIN {
    while ((getline l < table) > 0) {
      split(l, f, "\t")
      if (f[1] == "" || f[1] ~ /^#/ || f[1] == "name") continue
      want[f[1]] = 1
    }
  }
  $1 != "case" { print "malformed observation line: " $0; bad = 1; next }
  $4 !~ /^arm=(empty|nopol|pol|none)$/ {
    print "case " $2 " has arm field " $4; bad = 1
  }
  { seen[$2]++ }
  END {
    for (n in want)
      if (seen[n] != 1) { print "case " n " appears " seen[n] + 0 " times"; bad = 1 }
    for (n in seen)
      if (!(n in want)) { print "unknown case " n; bad = 1 }
    if (!bad) exit 0
    exit 1
  }' "$out/native.obs") || fail "native observations: ${observed:-do not match the case table}"
[ -z "$observed" ] || fail "native observations: $observed"

arms=$(grep '^coverage arms ' "$out/compare.txt")
[ -n "$arms" ] || fail "the comparison reported no coverage arms line"
for arm in empty nopol pol; do
  n=$(printf '%s\n' "$arms" | sed -n "s/.* $arm=\([0-9][0-9]*\).*/\1/p")
  [ -n "$n" ] && [ "$n" -gt 0 ] || fail "coverage arms reports $arm='$n', want a nonzero count"
done

printf 'clean-run: ok %s; %s\n' "$want" "$arms"
