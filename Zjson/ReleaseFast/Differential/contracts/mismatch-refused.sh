#!/usr/bin/env bash
# The comparator refuses a model observation whose first ordered tape word
# differs from the native walk's, naming the case and the field, while the
# unperturbed stream agrees.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/mismatch-refused.sh
#
# The differential is run into a temporary work directory; the mutated model
# stream is a temporary copy of that run's model.obs.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
table=$d/cases.tsv
name=empty-object
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-mismatch-refused.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'mismatch-refused: %s\n' "$*" >&2; exit 1; }

if ! R6_OUT=$out bash "$d/run.sh"; then
  fail "the differential run did not complete"
fi

# Given: the unperturbed comparison agrees.
if ! R6_OUT=$out bash "$d/compare.sh" > "$out/baseline.txt"; then
  cat "$out/baseline.txt" >&2
  fail "the unperturbed comparison did not agree"
fi

line=$(awk -F'\t' -v n="$name" '$1 == "case" && $2 == n { print; exit }' "$out/model.obs")
[ -n "$line" ] || fail "the model stream has no $name line"

# When: the last hex digit of the first ordered tape word is changed.
mkdir -p "$out/mutated"
if ! awk -F'\t' -v OFS='\t' -v target="$name" '
  BEGIN { hex = "0123456789abcdef" }
  $1 == "case" && $2 == target {
    if ($9 !~ /^words=/) exit 3
    w = substr($9, 7)
    if (w == "") exit 3
    c = index(w, ",")
    first = c ? substr(w, 1, c - 1) : w
    tail = c ? substr(w, c) : ""
    lastc = substr(first, length(first), 1)
    v = index(hex, lastc) - 1
    if (v < 0) exit 4
    newc = substr(hex, ((v + 1) % 16) + 1, 1)
    $9 = "words=" substr(first, 1, length(first) - 1) newc tail
    found = 1
  }
  { print }
  END { if (!found) exit 5 }
' "$out/model.obs" > "$out/mutated/model.obs"; then
  fail "could not change the first $name model word"
fi

set +e
got=$(R6_OUT=$out R6_MODEL=$out/mutated/model.obs bash "$d/compare.sh")
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "the mutated comparison exited $rc, want 1"
[ "$got" = "mismatch case=$name field=words" ] ||
  fail "the mutated comparison printed '$got', want 'mismatch case=$name field=words'"

printf 'mismatch-refused: ok %s\n' "$got"
