#!/usr/bin/env bash
# The model walk consumes the captured staged input: changing the first entry
# word of a case's staging dump changes what the walk reads, is reported as a
# staging divergence at that index, and is echoed in the model observation.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/staged-input-enforced.sh
#
# The differential is run into a temporary work directory; the mutated staging
# dump and the model stream it produces are temporary files.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
table=$d/cases.tsv
name=empty-object
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-staged-input.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'staged-input-enforced: %s\n' "$*" >&2; exit 1; }

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

if ! R6_OUT=$out bash "$d/run.sh"; then
  fail "the differential run did not complete"
fi

# Given: the ordinary model line for the case consumes its captured staging
# without divergence.
line=$(awk -F'\t' -v n="$name" '$1 == "case" && $2 == n { print; exit }' "$out/model.obs")
[ -n "$line" ] || fail "the model stream has no $name line"
[ "$(field_of "$line" stage)" = agree ] ||
  fail "$name ordinary model stage is '$(field_of "$line" stage)', want 'agree'"
[ "$(field_of "$line" stagefirst)" = none ] ||
  fail "$name ordinary stagefirst is '$(field_of "$line" stagefirst)', want 'none'"

dumpline=$(awk -F'\t' -v n="$name" '$1 == "case" && $2 == n { print; exit }' "$out/stage.dump")
[ -n "$dumpline" ] || fail "the staging dump has no $name line"

# When: the first entry word of the case's captured stream is incremented.
mkdir -p "$out/mutated"
if ! awk -F'\t' -v OFS='\t' -v target="$name" '
  BEGIN { hex = "0123456789abcdef" }
  $1 == "case" && $2 == target {
    ep = ""
    for (i = 1; i <= NF; i++) if ($i ~ /^ep=/) ep = substr($i, 4)
    if (ep == "") exit 3
    c = index(ep, ",")
    first = c ? substr(ep, 1, c - 1) : ep
    tail = c ? substr(ep, c) : ""
    v = 0
    for (i = 1; i <= length(first); i++) {
      d = index(hex, substr(first, i, 1)) - 1
      if (d < 0) exit 4
      v = v * 16 + d
    }
    v = (v + 1) % 4294967296
    changed = ""
    for (i = 7; i >= 0; i--) {
      d = int(v / (16 ^ i)) % 16
      changed = changed substr(hex, d + 1, 1)
    }
    for (i = 1; i <= NF; i++) if ($i ~ /^ep=/) $i = "ep=" changed tail
    found = 1
  }
  { print }
  END { if (!found) exit 5 }
' "$out/stage.dump" > "$out/mutated/stage.dump"; then
  fail "could not change the first $name captured entry word"
fi

if ! R6_CASES=$table R6_STAGE=$out/mutated/stage.dump \
      lake env lean --run "$d/ModelRunner.lean" \
      > "$out/mutated/model.obs" 2> "$out/mutated/model.err"; then
  cat "$out/mutated/model.err" >&2
  fail "the model runner failed over the changed staging"
fi

# Then: the walk reports the staging divergence at index zero, and the
# observation carries it.
mline=$(awk -F'\t' -v n="$name" '$1 == "case" && $2 == n { print; exit }' "$out/mutated/model.obs")
[ -n "$mline" ] || fail "the changed-staging model stream has no $name line"
stage_v=$(field_of "$mline" stage)
first_v=$(field_of "$mline" stagefirst)
[ "$stage_v" = diverge ] || fail "$name model stage is '$stage_v', want 'diverge'"
[ "$first_v" = 0 ] || fail "$name stagefirst is '$first_v', want '0'"
grep -Fq "stage-diverge case=$name index=0" "$out/mutated/model.err" ||
  fail "the model run did not report 'stage-diverge case=$name index=0'"

printf 'staged-input-enforced: ok stage=%s stagefirst=%s\n' "$stage_v" "$first_v"
